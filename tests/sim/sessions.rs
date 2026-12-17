// Feature: creusot-distributed-proving, Property 9: Every Escalated_Goal gets a Verdict in bounded time
// P-ID: P1.1.1, P1.1.2, P1.1.7, P1.2.1, P1.2.2, P1.2.3, P1.2.4, P1.2.5, P1.2.7, P1.5.1, P1.5.2, P1.5.6, P1.5.7
// P-ID: P1.5.10, P1.5.11, P1.5.12, P1.5.13, P1.5.14, P1.6.15, P1.7.1, P1.7.2, P1.7.3, P1.7.4, P1.7.5, P2.1.2, P2.1.5

//! Whole Sessions: from the first call of why3find to the final write, on
//! the real shells. `checks.rs` looks at every round of every run of this
//! crate for what the properties above forbid; the tests here make the
//! runs in which that could happen, and show that the checks see it.

use std::collections::{BTreeMap, BTreeSet};

use dp_formats::cluster::{Message, Operation};
use dp_sim::{
    checks::STEP, command_key, operator_key, truth, Call, Cluster, Reply, Setup, Speeds, BEAT, COORDINATOR, FRONT_END,
    MARGIN, OTHER_PROVER, PROVER, SECOND_FRONT_END, SILENCE, WORKERS,
};
use dp_shell::env::{Env, RunSpec};
use dp_testkit::{
    gen::fault_schedule::{fair, network, schedule},
    sim::{Faults, Happened, Node, SimEnv},
};
use proptest::prelude::*;

fn call(at: u64, goal: u64, prover: &str, text: &str, micros: u64) -> Call {
    Call { at, goal, prover: prover.into(), text: text.as_bytes().to_vec(), micros }
}

/// The limit of a certificate's Job: the Front_End gives it at least a
/// second, and no call of these scripts has more.
const CERTIFICATE: u64 = 1_000_000;

/// When every Session on this script has ended.
fn horizon(script: &[Call]) -> u64 {
    // Calls wait for a free slot of the Front_End's machine, which runs two
    // solvers at once, each for at most four times its limit.
    // A certificate takes as long as the proof did, once on the Cluster and
    // once at home.
    let runs: u64 = script.iter().map(|c| 8 * c.micros + 1_000).sum();
    // When the Result of a certificate's Job is lost, the Front_End waits
    // for the deadline of the Job before it runs the producer at home. Every
    // member of a Race (at most two Jobs and the local one) may need that.
    let certificates = script.len() as u64 * 3 * (2 * CERTIFICATE + MARGIN);
    script.iter().map(|c| c.at + 8 * (3 * c.micros + MARGIN)).max().unwrap_or(0) + runs + certificates + 4 * SILENCE
}

/// A Session as why3find makes it: a short first pass over the Goals, and
/// later calls, with one prover or both, on those that it did not prove.
fn session() -> impl Strategy<Value = (Vec<Call>, BTreeSet<usize>)> {
    let answer = || prop::sample::select(vec!["unsat", "unsat", "unknown", "sat"]);
    let time = || 1_000u64..60_000;
    let goal = (any::<bool>(), answer(), time(), prop::option::of((answer(), time())), 20_000u64..80_000);
    prop::collection::vec((0u64..60_000, goal), 1..6).prop_map(|goals| {
        let (mut first, mut later) = (Vec::new(), Vec::new());
        for (goal, (at, (fast, answer, time, other, micros))) in goals.into_iter().enumerate() {
            let goal = goal as u64;
            let text = format!("{answer} {time}");
            if fast {
                first.push(call(at / 4, goal, PROVER, &text, 20_000));
            }
            later.push(call(15_000 + at, goal, PROVER, &text, micros));
            if let Some((answer, time)) = other {
                later.push(call(15_000 + at, goal, OTHER_PROVER, &format!("{answer} {time}"), micros));
            }
        }
        first.sort_by_key(|c| c.at);
        later.sort_by_key(|c| c.at);
        let fast = (0..first.len()).collect();
        first.extend(later);
        (first, fast)
    })
}

/// The options of a Session that change what its calls go through.
fn setup() -> impl Strategy<Value = Setup> {
    let portfolio = prop::sample::select(vec![vec![], vec![], vec![PROVER], vec![PROVER, OTHER_PROVER]]);
    let limit = prop::sample::select(vec![dp_sim::GOAL_LIMIT, 150_000]);
    let budget = prop::sample::select(vec![None, Some(5_000), Some(50_000)]);
    let flags = (any::<bool>(), any::<bool>(), any::<bool>(), any::<bool>(), any::<bool>());
    // The hardness rule, the bound on open Jobs, and the Race deadline.
    let racing = (
        prop::sample::select(vec![0u64, 0, 1, 2]),
        prop::sample::select(vec![usize::MAX, usize::MAX, 1, 2]),
        prop::sample::select(vec![0u64, 0, 60_000]),
    );
    (1u64..3, portfolio, limit, budget, flags, 1_000_000u64..2_000_000, racing).prop_map(
        |(seeds, portfolio, goal_limit, fast_budget, (local_member, cache, unresolved, stop, certify), front_end, (hard_after, max_open, race_limit))| Setup {
            hard_after,
            max_open,
            race_limit,
            seeds: if portfolio.is_empty() { seeds } else { 1 },
            portfolio: portfolio.into_iter().map(String::from).collect(),
            speeds: Speeds { front_end, workers: vec![1_000_000, 3_000_000] },
            local_member,
            cache,
            fallback_unresolved: unresolved,
            stop_on_invalid: stop,
            fast_budget,
            goal_limit,
            certify,
            ..Setup::plain()
        },
    )
}

/// The prints for the prover that the script does not call on a Goal: a
/// Portfolio or a certification may ask for them.
fn with_prints(setup: Setup, script: &[Call]) -> Setup {
    let other_prints = script
        .iter()
        .filter(|c| c.prover == PROVER && !script.iter().any(|d| d.goal == c.goal && d.prover == OTHER_PROVER))
        .map(|c| (c.goal, c.text.clone()))
        .collect();
    Setup { other_prints, ..setup }
}

/// Every call has an answer, and the Session its final write.
fn ended(cluster: &Cluster, script: &[Call]) -> Result<(), TestCaseError> {
    let open: Vec<usize> = (0..script.len())
        .filter(|i| cluster.answer(*i).is_none() && !cluster.front_end.bridge.skipped.contains(i))
        .collect();
    prop_assert!(open.is_empty(), "calls {:?} have no answer", open);
    prop_assert!(cluster.session_ended(), "the Session has not ended");
    prop_assert!(cluster.front_end.bridge.written.is_some());
    Ok(())
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("sim_sessions", 150))]

    /// Normal Sessions, with any options, on a network that delivers.
    #[test]
    fn property_9_normal_sessions_end_with_one_label_for_every_goal(
        seed in any::<u64>(),
        (script, fast) in session(),
        setup in setup(),
    ) {
        let setup = with_prints(Setup { fast, ..setup }, &script);
        let honest = setup.goal_limit == dp_sim::GOAL_LIMIT && setup.race_limit == 0 && setup.portfolio.is_empty() && !setup.local_member && !setup.certify;
        let mut cluster = Cluster::with(seed, Faults::none(), 2, 0, script.clone(), setup);
        cluster.let_why3find_end();
        cluster.run_to_end(horizon(&script));
        ended(&cluster, &script)?;
        prop_assert!(!cluster.front_end.state().fell_back, "the Coordinator was there all the time");
        // Without a limit or a race that changes it, the answer is that of
        // the solver. (The time of a run of the first pass is the budget's.)
        for (i, call) in script.iter().enumerate().filter(|(i, _)| honest && !cluster.front_end.bridge.skipped.contains(i)) {
            let (reply, _) = cluster.answer(i).unwrap();
            // (Unknown: the deadline of its race came before a slow run ended.)
            prop_assert!(reply == truth(call) || matches!(reply, Reply::Timeout | Reply::Valid | Reply::Unknown), "call {}: {:?}", i, reply);
        }
    }

    /// P1.6.1, P1.5.7: the same with crashes, restarts, partitions, loss,
    /// duplicates and delays: the Session ends all the same.
    #[test]
    fn property_9_sessions_end_under_every_fault_schedule(
        seed in any::<u64>(),
        faults in network(),
        (script, fast) in session(),
        setup in setup(),
        schedule in prop_oneof![schedule().boxed(), fair(4, 400_000, 7).boxed()],
    ) {
        let setup = with_prints(Setup { fast, ..setup }, &script);
        let mut cluster = Cluster::with(seed, faults, 3, 0, script.clone(), setup);
        cluster.let_why3find_end();
        cluster.schedule(&schedule);
        cluster.run_to_end(horizon(&script).max(500_000));
        ended(&cluster, &script)?;
    }

    /// P1.5.12, P1.5.13: two Sessions prove the same Goals through one
    /// Coordinator. Neither has a Job of the other cancelled, and every
    /// report goes to the Session whose Job it is on.
    #[test]
    fn property_9_two_sessions_on_one_coordinator_do_not_disturb_each_other(
        seed in any::<u64>(),
        faults in prop_oneof![Just(Faults::none()), network()],
        (script, fast) in session(),
        setup in setup(),
        schedule in prop_oneof![Just(Vec::new()).boxed(), schedule().boxed()],
    ) {
        let setup = with_prints(Setup { fast, second: true, ..setup }, &script);
        let mut cluster = Cluster::with(seed, faults, 3, 0, script.clone(), setup);
        cluster.let_why3find_end();
        cluster.schedule(&schedule);
        // Two Sessions share the Workers.
        cluster.run_to_end(2 * horizon(&script).max(500_000));
        ended(&cluster, &script)?;
        prop_assert!(cluster.second.as_ref().unwrap().bridge.written.is_some());
    }
}

/// Who stands between the Session and the Workers.
#[derive(Clone, Copy, Debug)]
enum Service {
    /// The Coordinator, on a network with faults and with machines that fail.
    Faulty,
    /// The same, until this time; from then on nothing arrives anywhere.
    SilentFrom(u64),
    /// An adversary (`adversary.rs`); the Workers fail as before.
    Adversary,
}

/// When why3find makes each call that follows the Local_Fast_Pass: at its
/// time in the script, but not before the calls in front of it nor before
/// the first pass over its Goal has ended. The first such call on a Goal
/// escalates it.
fn made(cluster: &Cluster, script: &[Call], fast: &BTreeSet<usize>) -> BTreeMap<usize, u64> {
    let mut now = 0;
    let mut out = BTreeMap::new();
    for (i, call) in script.iter().enumerate() {
        now = now.max(call.at);
        if !fast.contains(&i) {
            let first = fast.iter().filter(|f| script[**f].goal == call.goal).filter_map(|f| cluster.answer(*f));
            now = first.map(|(_, at)| at).fold(now, u64::max);
            out.insert(i, now);
        }
    }
    out
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("sim_bounded_verdict", 200))]

    // Property 9 as a whole (P1.5.7, P1.6.1, P1.1.5, P1.6.6). The clock of
    // the Front_End runs (F3); nothing else is assumed of the Coordinator,
    // the network and the Workers. Every Goal has its answer within the
    // limit per Goal of its escalation, the Session ends, and the final
    // write has exactly one label for each Goal.
    #[test]
    fn property_9_bounded_verdict(
        seed in any::<u64>(),
        faults in network(),
        (script, fast) in session(),
        setup in setup(),
        limit in 40_000u64..400_000,
        service in prop_oneof![
            2 => Just(Service::Faulty),
            1 => (0u64..200_000).prop_map(Service::SilentFrom),
            1 => Just(Service::Adversary),
        ],
        schedule in prop_oneof![schedule().boxed(), fair(4, 400_000, 7).boxed()],
    ) {
        let setup = with_prints(Setup { fast: fast.clone(), goal_limit: limit, ..setup }, &script);
        let mut cluster = match service {
            Service::Adversary => Cluster::adversarial(seed, 3, script.clone(), setup),
            _ => Cluster::with(seed, faults, 3, 0, script.clone(), setup),
        };
        cluster.let_why3find_end();
        // Node 0 of a schedule is the Coordinator; an adversary stays.
        let kept = |at: u64, node: u32| match service {
            Service::Faulty => true,
            Service::SilentFrom(from) => at < from,
            Service::Adversary => node != 0,
        };
        let schedule: Vec<_> = schedule.into_iter().filter(|(at, fault)| kept(*at, fault.node())).collect();
        cluster.schedule(&schedule);
        if let Service::SilentFrom(from) = service {
            cluster.run_until(from);
            cluster.world.borrow_mut().faults.loss = 1_000_000;
        }
        cluster.run_to_end(horizon(&script).max(500_000));
        ended(&cluster, &script)?;

        let mut escalated: BTreeMap<u64, u64> = BTreeMap::new();
        for (i, at) in made(&cluster, &script, &fast) {
            // why3find does not make a call on a Goal that the first pass
            // proved.
            let Some((_, answered)) = cluster.answer(i) else { continue };
            // A call that comes when the limit of its Goal has passed is
            // answered at once. (The shells look at the clock once in a
            // while, and at least once in a heartbeat period.)
            let since = *escalated.entry(script[i].goal).or_insert(at);
            let bound = at.max(since + limit) + BEAT;
            prop_assert!(answered <= bound, "call {} on a Goal escalated at {} is answered at {}, limit {}", i, since, answered, limit);
        }
        let goals: BTreeSet<u64> = script.iter().map(|c| c.goal).collect();
        let written = cluster.front_end.bridge.written.as_ref().unwrap();
        prop_assert_eq!(written.values().sum::<u64>(), goals.len() as u64, "{:?}", written);
        prop_assert!(cluster.world.borrow().running(FRONT_END).is_empty(), "a solver of the Session is left");
    }
}

/// The messages of a kind that a node read, with their connections.
fn read(cluster: &Cluster, node: Node, pick: impl Fn(&Message) -> Option<String>) -> Vec<String> {
    let world = cluster.world.borrow();
    let of = |what: &Happened| match what {
        Happened::Read { node: n, message, .. } if *n == node => pick(message),
        _ => None,
    };
    world.log.iter().filter_map(|(_, what)| of(what)).collect()
}

fn cancelled(message: &Message) -> Option<String> {
    if let Message::Cancelled { job_id } = message { Some(job_id.clone()) } else { None }
}

/// P1.5.12, P1.5.13, with the messages counted: both Sessions race three
/// Jobs on the same Goal_Version, and cancel the Jobs of a won race.
#[test]
fn each_of_two_sessions_gets_the_reports_on_its_own_jobs() {
    let script = vec![call(0, 0, PROVER, "unsat 30000", 100_000), call(200_000, 1, PROVER, "unsat 20000", 100_000)];
    // One of the three Workers of each race is fast: the Jobs of the others
    // are cancelled.
    let workers = [1_000_000, 3_000_000, 3_000_000].repeat(2);
    let speeds = Speeds { front_end: 1_000_000, workers };
    let setup = Setup { seeds: 3, second: true, speeds, ..Setup::plain() };
    let mut cluster = Cluster::with(70, Faults::none(), 6, 0, script.clone(), setup);
    cluster.let_why3find_end();
    cluster.run_to_end(horizon(&script));
    assert!(cluster.session_ended());
    let ids = [cluster.front_end.id().to_string(), cluster.second.as_ref().unwrap().id().to_string()];
    assert_ne!(ids[0], ids[1]);
    let reports = read(&cluster, COORDINATOR, cancelled);
    for (id, node) in ids.iter().zip([FRONT_END, SECOND_FRONT_END]) {
        let own: Vec<String> = reports.iter().filter(|job| job.starts_with(id)).cloned().collect();
        assert!(!own.is_empty(), "no Job of Session {id} was cancelled on a Worker: {reports:?}");
        // (The last of them may come after the Session has ended.)
        let got = read(&cluster, node, cancelled);
        assert!(!got.is_empty() && own.starts_with(&got), "the reports for Session {id}: {got:?} of {own:?}");
    }
    let second = cluster.second.as_ref().unwrap();
    assert!((0..script.len()).all(|i| cluster.answer(i).unwrap().0 == Reply::Valid));
    assert!(second.bridge.answers.values().all(|(reply, _)| *reply == Reply::Valid));
}

/// P1.2.1, P1.2.4: what the first pass proves at home is never submitted;
/// what it does not prove is.
#[test]
fn only_what_the_first_pass_does_not_prove_goes_to_the_cluster() {
    let script = vec![
        call(0, 0, PROVER, "unsat 5000", 20_000),
        call(0, 1, PROVER, "unsat 40000", 20_000),
        call(0, 2, PROVER, "unknown 5000", 20_000),
        call(30_000, 0, PROVER, "unsat 5000", 100_000),
        call(30_000, 1, PROVER, "unsat 40000", 100_000),
        call(30_000, 2, PROVER, "unknown 5000", 100_000),
    ];
    let setup = Setup { fast: [0, 1, 2].into(), ..Setup::plain() };
    let mut cluster = Cluster::with(71, Faults::none(), 2, 0, script.clone(), setup);
    cluster.let_why3find_end();
    cluster.run_to_end(horizon(&script));
    assert!(cluster.session_ended());
    assert_eq!(cluster.front_end.bridge.skipped, [3].into());
    let replies: Vec<_> = [0, 1, 2, 4, 5].map(|i| cluster.answer(i).unwrap().0).into();
    assert_eq!(replies, [Reply::Valid, Reply::Timeout, Reply::Unknown, Reply::Valid, Reply::Unknown]);
    let submitted = read(&cluster, COORDINATOR, |m| if let Message::Submit(job) = m { Some(job.goal.clone()) } else { None });
    assert_eq!(submitted, ["sim.mlw:T.G1", "sim.mlw:T.G2"]);
    assert_eq!(cluster.front_end.bridge.written, Some(BTreeMap::from([("proved-standalone".into(), 2), ("unknown".into(), 1)])));
}

/// P1.1.1: Goals that are escalated before the Coordinator has welcomed the
/// Session, and while it is away for less than the silence limit, are
/// submitted once there is a connection.
#[test]
fn goals_escalated_without_a_connection_are_submitted_with_the_next_one() {
    let faults = Faults { loss: 0, duplicate: 0, min_delay: 9_000, max_delay: 10_000 };
    let script = vec![
        call(0, 0, PROVER, "unsat 10000", 200_000),
        call(1_000, 1, PROVER, "unknown 10000", 200_000),
        call(120_000, 2, PROVER, "unsat 10000", 200_000),
    ];
    let mut cluster = Cluster::with(72, faults, 2, 0, script.clone(), Setup::plain());
    cluster.let_why3find_end();
    cluster.run_until(110_000);
    assert_eq!(cluster.front_end.incarnation(), Some(1));
    cluster.crash(COORDINATOR, true);
    cluster.run_until(140_000);
    // The third call was made while nobody was there.
    cluster.start_coordinator();
    cluster.run_to_end(horizon(&script));
    assert_eq!(cluster.front_end.incarnation(), Some(2));
    for (i, call) in script.iter().enumerate() {
        assert_eq!(cluster.answer(i).unwrap().0, truth(call), "call {i}");
    }
    // (A Worker may still be joining then, and the Job be run at home.)
    let submitted = read(&cluster, COORDINATOR, |m| if let Message::Submit(job) = m { Some(job.goal.clone()) } else { None });
    for goal in 0..3 {
        assert!(submitted.contains(&format!("sim.mlw:T.G{goal}")), "G{goal} was not submitted: {submitted:?}");
    }
}

/// P1.5.7: the bound holds whatever the network does: here it loses
/// everything that is sent after the Sessions have joined, or delivers the
/// heartbeats of a Coordinator that has no Worker that answers.
#[test]
fn a_goal_has_its_answer_at_its_limit_whatever_arrives() {
    let limit = 60_000;
    let script = vec![call(5_000, 0, PROVER, "hang", 500_000), call(6_000, 1, PROVER, "unsat 400000", 500_000)];
    for lossy in [true, false] {
        for unresolved in [true, false] {
            let setup = Setup { goal_limit: limit, fallback_unresolved: unresolved, seeds: 2, ..Setup::plain() };
            let mut cluster = Cluster::with(73, Faults::none(), 4, 0, script.clone(), setup);
            cluster.let_why3find_end();
            cluster.run_until(3_000);
            if lossy {
                cluster.world.borrow_mut().faults.loss = 1_000_000;
            }
            cluster.run_until(120_000);
            for (i, call) in script.iter().enumerate() {
                let (reply, at) = cluster.answer(i).unwrap_or_else(|| panic!("call {i} has no answer"));
                assert_eq!(reply, Reply::Unknown);
                assert!(at >= call.at + limit && at < call.at + limit + BEAT, "call {i} at {at}");
            }
            assert!(cluster.session_ended());
            assert!(cluster.world.borrow().running(FRONT_END).is_empty(), "P1.5.14");
        }
    }
}

/// The scenario of `ci/trace-validation`: what `Coordinator.tla` describes
/// and nothing else (one Job for a Goal, no local member, no certification,
/// one Session), through every fault that it has and every command of the
/// operator. Each of these runs has to be a behaviour of it.
#[test]
fn sessions_that_the_specification_describes() {
    for seed in 0..12u64 {
        let faults = match seed % 3 {
            0 => Faults::none(),
            1 => Faults { loss: 30_000, duplicate: 100_000, min_delay: 50, max_delay: 2_000 },
            _ => Faults { loss: 100_000, duplicate: 50_000, min_delay: 50, max_delay: 15_000 },
        };
        let script: Vec<Call> = (0..4)
            .map(|i| call(i * 15_000, i, PROVER, ["unsat 30000", "unknown 20000", "unsat 60000", "hang"][i as usize], 100_000))
            .collect();
        let setup = Setup { kept: true, fallback_unresolved: seed % 2 == 1, ..Setup::plain() };
        let mut cluster = Cluster::with(seed, faults, 3, 0, script.clone(), setup);
        cluster.let_why3find_end();
        cluster.run_until(25_000);
        match seed % 4 {
            0 => {
                cluster.operate(1, Operation::Drain, WORKERS, &command_key());
                cluster.run_until(60_000);
                cluster.operate(2, Operation::Register, WORKERS, &command_key());
            }
            1 => cluster.crash(WORKERS + 1, seed % 8 == 1),
            2 => {
                cluster.revoke(WORKERS + 1, &operator_key());
                cluster.run_until(40_000);
                cluster.operate(1, Operation::Remove, WORKERS + 2, &command_key());
            }
            _ => cluster.world.borrow_mut().isolate(WORKERS),
        }
        cluster.run_until(70_000);
        if seed >= 6 {
            cluster.crash(COORDINATOR, seed % 2 == 0);
            cluster.run_until(90_000);
            cluster.start_coordinator();
        }
        cluster.run_to_end(horizon(&script));
        assert!(cluster.session_ended(), "seed {seed}: the Session has not ended");
    }
}

/// Changes a run in one way, and returns what the checks say of it.
fn said(change: impl Fn(&mut Cluster)) -> String {
    let script = vec![call(0, 0, PROVER, "unsat 60000", 200_000), call(0, 1, PROVER, "unknown 60000", 200_000)];
    let setup = Setup { second: true, ..Setup::plain() };
    let mut cluster = Cluster::with(74, Faults::none(), 4, 0, script, setup);
    cluster.run_until(20_000);
    assert_eq!(cluster.check(), Ok(()), "nothing is wrong yet");
    change(&mut cluster);
    let said = cluster.check().expect_err("the checks see nothing");
    // The run ends here: its remaining rounds would be wrong as well.
    std::mem::forget(cluster);
    said
}

/// A message that the Coordinator sent, changed and sent again.
fn forge(cluster: &Cluster, pick: impl Fn(&Message) -> Option<Message>) {
    let sent = |what: &Happened| match what {
        Happened::Sent { connection, node: COORDINATOR, message, .. } => Some((*connection, pick(message)?)),
        _ => None,
    };
    let (connection, message) = cluster.world.borrow().log.iter().find_map(|(_, what)| sent(what)).expect("a message");
    again(cluster, connection, message);
}

fn again(cluster: &Cluster, connection: usize, message: Message) {
    let now = cluster.now();
    cluster.world.borrow_mut().log.push((now, Happened::Sent { connection, node: COORDINATOR, id: 1 << 20, message }));
}

/// The connection of a node, and a Job that was given to it.
fn given(cluster: &Cluster, worker: Node) -> (usize, Message) {
    let world = cluster.world.borrow();
    let connection = |node| world.log.iter().find_map(|(_, what)| match what {
        Happened::Connected { connection, node: n } if *n == node => Some(*connection),
        _ => None,
    });
    let to = connection(worker).expect("it is connected");
    let assign = world.log.iter().find_map(|(_, what)| match what {
        Happened::Sent { connection, message: message @ Message::Assign { .. }, .. } if *connection == to => Some(message.clone()),
        _ => None,
    });
    (to, assign.expect("it has a Job"))
}

/// The checks are not empty: each of these mistakes, made by hand in a run
/// that has none, is found, under the property that forbids it.
#[test]
fn the_checks_find_what_is_wrong() {
    // Jobs that go to the wrong Worker, or with another limit.
    let wrong = said(|c| {
        let (_, assign) = given(c, WORKERS);
        again(c, given(c, WORKERS + 1).0, assign);
    });
    assert!(wrong.contains("another Worker has it"), "{wrong}");
    let wrong = said(|c| forge(c, |m| match m {
        Message::Assign { job, local_micros, velocity } => {
            Some(Message::Assign { job: job.clone(), local_micros: local_micros + 1, velocity: *velocity })
        }
        _ => None,
    }));
    assert!(wrong.contains("R1.4"), "{wrong}");
    let wrong = said(|c| forge(c, |m| match m {
        Message::Assign { job, local_micros, velocity } => {
            let job = dp_formats::cluster::Job { micros: job.micros + 1, ..job.clone() };
            Some(Message::Assign { job, local_micros: *local_micros, velocity: *velocity })
        }
        _ => None,
    }));
    assert!(wrong.contains("P1.1.2"), "{wrong}");
    // A drained and a revoked Worker that still get Jobs: the operator's
    // message is there, and the Coordinator acts as if it were not.
    for (message, property) in [
        (
            Message::Operator(dp_formats::cluster::SignedCommand::sign(9, Operation::Drain, "w10", &command_key())),
            "P1.7.1",
        ),
        (Message::Revocation(dp_sim::revocation(WORKERS, &operator_key())), "P1.7.5"),
    ] {
        let wrong = said(|c| {
            let (to, assign) = given(c, WORKERS);
            let now = c.now();
            let read = Happened::Read { connection: to, node: COORDINATOR, id: 1 << 21, message: message.clone() };
            c.world.borrow_mut().log.push((now, read));
            again(c, to, assign);
        });
        assert!(wrong.contains(property), "{wrong}");
    }
    // A cancellation that nobody asked for.
    let wrong = said(|c| {
        let (to, assign) = given(c, WORKERS);
        let Message::Assign { job, .. } = assign else { unreachable!() };
        again(c, to, Message::Cancel { job_id: job.job_id });
    });
    assert!(wrong.contains("P1.5.12"), "{wrong}");
    // A report that goes to the other Session.
    let wrong = said(|c| {
        let other = c.second.as_ref().unwrap().id().to_string();
        let job = format!("{}/0/0", c.front_end.id());
        let home = c.world.borrow().log.iter().find_map(|(_, what)| match what {
            Happened::Sent { connection, node: SECOND_FRONT_END, message: Message::FrontEndHello { session }, .. } => {
                assert_eq!(*session, other);
                Some(*connection)
            }
            _ => None,
        });
        // The first Job of the first Session, by its name.
        let job = c.world.borrow().log.iter().find_map(|(_, what)| match what {
            Happened::Sent { node: FRONT_END, message: Message::Submit(j), .. } => Some(j.job_id.clone()),
            _ => None,
        }).unwrap_or(job);
        again(c, home.expect("a hello"), Message::Cancelled { job_id: job });
    });
    assert!(wrong.contains("P1.5.13"), "{wrong}");
    // A Job that a Worker runs, and that the Coordinator did not give it.
    let wrong = said(|c| {
        let (to, _) = given(c, WORKERS);
        let now = c.now();
        let message = Message::Running { job_id: "nobody/0/0".into() };
        c.world.borrow_mut().log.push((now, Happened::Read { connection: to, node: COORDINATOR, id: 1 << 21, message }));
    });
    assert!(wrong.contains("P1.6.14"), "{wrong}");
    // Nobody sends anything for longer than a heartbeat period.
    let wrong = said(|c| c.world.borrow_mut().advance(2 * BEAT));
    assert!(wrong.contains("P1.6.12"), "{wrong}");
    // A solver at home that no call waits for, with a limit of the script
    // and with another one.
    for (micros, property) in [(200_000, "P1.5.14"), (300_000, "P1.2.5")] {
        let wrong = said(|c| {
            let spec = RunSpec::solver("stub %f".into(), b"hang".to_vec(), ".smt2".into(), micros);
            SimEnv::new(&c.world, FRONT_END).start(999, std::path::Path::new("stub"), &spec).unwrap();
        });
        assert!(wrong.contains(property), "{wrong}");
    }
    // A Job that comes twice, or names a Goal with another print.
    let wrong = said(|c| {
        let mut world = c.world.borrow_mut();
        let submit = world.log.iter().find(|(_, w)| {
            matches!(w, Happened::Sent { node: FRONT_END, message: Message::Submit(_), .. })
        });
        let submit = submit.expect("a Job").clone();
        world.log.push(submit);
    });
    assert!(wrong.contains("P1.6.7"), "{wrong}");
    // The rounds of these runs are that close.
    assert!(STEP < BEAT);
}
