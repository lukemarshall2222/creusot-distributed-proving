// Feature: creusot-distributed-proving, Property 10: The Cluster keeps its promises under the fault model
// P-ID: P1.6.4, P1.6.5, P1.6.10, P1.3.4, P1.5.1
//
// The real Coordinator and Worker shells, and a Front_End around the
// dp-core Front_End machine, on a simulated network. Every test is
// deterministic in its seed.

use dp_formats::cluster::{JobKind, Message, Operation, Registry};
use dp_frontend::session::CERT_BASE;
use dp_sim::{command_key, credential, operator_key, revocation, truth, Call, Cluster, Reply, Setup, Speeds, COORDINATOR, MARGIN, OTHER_PROVER, PROVER, SILENCE, WORKERS};
use dp_testkit::sim::{Faults, Happened};
use proptest::prelude::*;

/// A call of the first prover; `numbered` gives each call its own Goal.
fn call(at: u64, text: &str, micros: u64) -> Call {
    Call { at, goal: 0, prover: PROVER.into(), text: text.as_bytes().to_vec(), micros }
}

fn numbered(mut calls: Vec<Call>) -> Vec<Call> {
    for (i, call) in calls.iter_mut().enumerate() {
        call.goal = i as u64;
    }
    calls
}

/// When every call must have its answer: the race deadline of the last
/// call, a local run after a fallback, and the time to notice a silence.
fn horizon(script: &[Call]) -> u64 {
    // Limits scale with the speed of a machine, at most 4 here.
    script.iter().map(|c| c.at + 4 * (3 * c.micros + MARGIN)).max().unwrap_or(0) + 3 * SILENCE
}

/// The answers to a call whose race ended at its deadline before a run did:
/// unresolved where every Job was still open, and failed where the others had
/// ended without a Result (R2.2 criteria 4 and 14).
fn ended_by_faults(reply: Reply) -> bool {
    matches!(reply, Reply::Unknown | Reply::Failed)
}

fn mixed() -> Vec<Call> {
    numbered(vec![
        call(0, "unsat 30000", 100_000),
        call(1_000, "unknown 20000", 100_000),
        call(2_000, "unsat 400000", 100_000), // too slow: a timeout
        call(3_000, "sat 10000", 100_000),
        call(50_000, "unsat 5000", 100_000),
        call(60_000, "hang", 50_000),
    ])
}

#[test]
fn without_faults_every_call_gets_the_true_answer_from_the_cluster() {
    let script = mixed();
    let mut cluster = Cluster::new(1, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(horizon(&script));
    for (rid, call) in script.iter().enumerate() {
        assert_eq!(cluster.answer(rid).unwrap().0, truth(call), "call {rid}");
    }
    assert_eq!(cluster.local_runs(), 0, "nothing ran on the Front_End's machine");
    let world = cluster.world.borrow();
    assert!(world.most_runs.values().all(|n| *n <= 1), "{:?}", world.most_runs);
    assert_eq!(world.started.len(), script.len(), "each Job ran once");
    drop(world);
    assert_eq!(cluster.coordinator.as_ref().unwrap().held(), 0, "the Coordinator holds no finished Job");
}

#[test]
fn the_job_of_a_crashed_worker_goes_to_another_worker() {
    let script = vec![call(0, "unsat 200000", 400_000)];
    let mut cluster = Cluster::new(2, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(50_000);
    assert_eq!(cluster.runners(), vec![WORKERS]);
    cluster.crash(WORKERS, true);
    cluster.run_until(horizon(&script));
    let (reply, at) = cluster.answer(0).unwrap();
    assert_eq!(reply, Reply::Valid);
    // well before the race deadline: the Job was assigned again at once
    assert!(at < 50_000 + 200_000 + 10_000, "answered at {at}");
    assert_eq!(cluster.local_runs(), 0);
    assert_eq!(cluster.runners(), vec![WORKERS, WORKERS + 1]);
}

#[test]
fn the_job_of_a_silent_worker_goes_to_another_worker() {
    let script = vec![call(0, "unsat 200000", 400_000)];
    let mut cluster = Cluster::new(3, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(50_000);
    // Cut off, not closed: only the missing heartbeats show it.
    cluster.world.borrow_mut().isolate(WORKERS);
    cluster.run_until(horizon(&script));
    let (reply, at) = cluster.answer(0).unwrap();
    assert_eq!(reply, Reply::Valid);
    assert!(at > 50_000 + SILENCE && at < 50_000 + 2 * SILENCE + 200_000, "answered at {at}");
    assert_eq!(cluster.local_runs(), 0);
    // The Worker that was cut off stopped its orphaned Job by itself.
    assert_eq!(cluster.workers[&WORKERS].state().running, None);
}

#[test]
fn retries_end_and_the_call_runs_at_home() {
    // One Worker at a time, and each one dies with the Job.
    let script = vec![call(0, "unsat 300000", 400_000)];
    let mut cluster = Cluster::new(4, Faults::none(), 3, 0, script.clone(), 1);
    for (i, at) in [50_000u64, 100_000, 150_000].into_iter().enumerate() {
        cluster.run_until(at);
        cluster.crash(WORKERS + i as u32, true);
    }
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    // No Worker is left: the Coordinator says so, and the call runs locally.
    assert_eq!(cluster.local_runs(), 1);
}

#[test]
fn a_silent_coordinator_sends_the_session_home() {
    let script = mixed();
    let mut cluster = Cluster::new(5, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(10_000);
    cluster.crash(COORDINATOR, false);
    cluster.run_until(horizon(&script));
    for (rid, call) in script.iter().enumerate() {
        assert_eq!(cluster.answer(rid).unwrap().0, truth(call), "call {rid}");
    }
    assert!(!cluster.front_end.state().cluster);
    assert!(cluster.local_runs() > 0);
    // The Workers stopped what they ran for a Coordinator that is gone.
    assert!(cluster.workers.values().all(|w| w.state().running.is_none()));
}

#[test]
fn workers_join_a_restarted_coordinator_again() {
    let mut cluster = Cluster::new(6, Faults::none(), 2, 0, vec![], 1);
    cluster.run_until(10_000);
    cluster.crash(COORDINATOR, false);
    cluster.run_until(10_000 + 2 * SILENCE);
    cluster.start_coordinator();
    cluster.run_until(10_000 + 4 * SILENCE);
    assert!(cluster.workers.values().all(|w| w.connections == 2 && w.state().connected));
    assert_eq!(cluster.coordinator.as_ref().unwrap().state().workers.len(), 2);
}

#[test]
fn a_forging_coordinator_proves_nothing() {
    // Every Result that the Coordinator forwards claims a proof.
    let script = mixed();
    let mut cluster = Cluster::new(7, Faults::none(), 2, 0, script.clone(), 1);
    cluster.world.borrow_mut().forging.insert(COORDINATOR);
    cluster.run_until(horizon(&script));
    for (rid, call) in script.iter().enumerate() {
        let reply = cluster.answer(rid).unwrap().0;
        // Runs that printed `unsat` anyway are forwarded unchanged.
        assert!(reply != Reply::Valid || truth(call) == Reply::Valid, "call {rid}: {reply:?}");
    }
}

#[test]
fn unregistered_workers_prove_nothing() {
    // Both Workers hold other keys than those that the registry lists for
    // them: the Coordinator refuses their hellos, however often they try.
    let script = mixed();
    let mut cluster = Cluster::new(8, Faults::none(), 2, 2, script.clone(), 1);
    cluster.run_until(horizon(&script));
    assert!(cluster.workers.values().all(|w| w.connections > 2));
    assert!(!cluster.runners().iter().any(|node| *node >= WORKERS), "{:?}", cluster.runners());
    let report = cluster.status().expect("a status report");
    assert!(report.workers.iter().all(|w| !w.connected && !w.eligible), "{report:?}");
    // With no eligible Worker the calls run on the Front_End's machine.
    for (rid, call) in script.iter().enumerate() {
        assert_eq!(cluster.answer(rid).unwrap().0, truth(call), "call {rid}");
    }
}

/// R1.3 criterion 7: a registered Worker signs Results whose import-set
/// hash is not the hash of the imports they list. The Results are
/// authentic, and none of them proves anything.
#[test]
fn a_registered_worker_that_lies_about_its_imports_proves_nothing() {
    let script = mixed();
    let mut cluster = Cluster::new(9, Faults::none(), 2, 0, script.clone(), 1);
    for node in [WORKERS, WORKERS + 1] {
        cluster.world.borrow_mut().import_liars.insert(node, dp_sim::worker_key(node));
    }
    cluster.run_until(horizon(&script));
    assert!(script.iter().any(|call| truth(call) == Reply::Valid), "the script has a provable call");
    for rid in 0..script.len() {
        assert!(cluster.answer(rid).is_some_and(|(reply, _)| reply != Reply::Valid), "call {rid}");
    }
}

use dp_testkit::gen::fault_schedule::{network, schedule, Fault};

fn calls() -> impl Strategy<Value = Vec<Call>> {
    let goal = prop_oneof![
        3 => (1_000u64..80_000).prop_map(|t| format!("unsat {t}")),
        2 => (1_000u64..80_000).prop_map(|t| format!("unknown {t}")),
        1 => (1_000u64..80_000).prop_map(|t| format!("sat {t}")),
        1 => Just("hang".to_string()),
    ];
    proptest::collection::vec((0u64..300_000, goal, 20_000u64..100_000), 1..10).prop_map(|mut calls| {
        calls.sort_by_key(|(at, _, _)| *at);
        numbered(calls.into_iter().map(|(at, goal, micros)| call(at, &goal, micros)).collect())
    })
}

/// Runs a Cluster of three Workers under a fault schedule; returns the
/// replies and the largest number of runs that a Worker had at once.
fn run(
    seed: u64,
    faults: Faults,
    script: &[Call],
    schedule: &[(u64, Fault)],
    forging: bool,
    seeds: u64,
    speeds: &Speeds,
    local_member: bool,
) -> (Vec<Option<Reply>>, usize) {
    let setup = Setup { seeds, speeds: speeds.clone(), local_member, ..Setup::plain() };
    let mut cluster = Cluster::with(seed, faults, 3, 0, script.to_vec(), setup);
    if forging {
        cluster.world.borrow_mut().forging.insert(COORDINATOR);
    }
    cluster.let_why3find_end();
    cluster.schedule(schedule);
    cluster.run_to_end(horizon(script).max(400_000) + 3 * SILENCE);
    // P1.6.1: the Session has ended, and `checks.rs` saw one label for
    // every Goal in its final write.
    assert!(cluster.session_ended(), "the Session has not ended");
    let replies = (0..script.len()).map(|rid| cluster.answer(rid).map(|a| a.0)).collect();
    let most = cluster.world.borrow().most_runs.iter().filter(|(n, _)| **n >= WORKERS).map(|(_, m)| *m).max().unwrap_or(0);
    (replies, most)
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("faults", 300))]

    // Crashes, restarts, partitions, loss, duplicates and delays, with an
    // honest or a forging Coordinator: every call is answered, once; no
    // answer says more than an honest run of the call; a Worker runs one
    // Job at a time; and the same seed gives the same run.
    #[test]
    fn a_cluster_under_faults_keeps_its_promises(
        seed in any::<u64>(),
        faults in network(),
        script in calls(),
        schedule in schedule(),
        forging in prop::bool::weighted(0.2),
        seeds in 1u64..4,
        // Machines as fast as the reference machine or slower.
        front_end in 1_000_000u64..3_000_000,
        workers in proptest::collection::vec(1_000_000u64..4_000_000, 3),
        local_member in any::<bool>(),
    ) {
        let speeds = Speeds { front_end, workers };
        let (replies, most) = run(seed, faults, &script, &schedule, forging, seeds, &speeds, local_member);
        for (rid, (reply, call)) in replies.iter().zip(&script).enumerate() {
            let Some(reply) = reply else {
                return Err(TestCaseError::fail(format!("call {rid} was not answered")));
            };
            let honest = truth(call);
            // A race that the faults ended says so; nothing else may differ
            // from the honest answer, and a proof never does.
            prop_assert!(*reply == honest || ended_by_faults(*reply), "call {}: {:?}, honest {:?}", rid, reply, honest);
        }
        prop_assert!(most <= 1, "a Worker had {} runs at once", most);
        let again = run(seed, faults, &script, &schedule, forging, seeds, &speeds, local_member);
        prop_assert_eq!(again.0, replies);
    }
}

// P-ID: P1.4.1, P1.4.6
#[test]
fn machines_of_different_speeds_give_the_same_answers() {
    // A Worker three and a half times slower than the reference machine,
    // one twice as slow, and a Front_End that is slower too. Limits scale
    // with each machine's Calibration, so the answers are those of the
    // reference machine, and the Front_End accepts the scaled limits.
    let mut script = mixed();
    script.pop(); // `hang`, which ends at the deadline of its race
    let speeds = Speeds { front_end: 1_500_000, workers: vec![3_500_000, 2_000_000] };
    let mut cluster = Cluster::with_speeds(9, Faults::none(), 2, 0, script.clone(), 1, speeds);
    cluster.run_until(horizon(&script));
    for (rid, call) in script.iter().enumerate() {
        assert_eq!(cluster.answer(rid).unwrap().0, truth(call), "call {rid}");
    }
    assert_eq!(cluster.local_runs(), 0);
    // The replay fields of a proof carry the Worker's Calibration and the
    // limit that it gives.
    let labels = cluster.front_end.labels();
    let proved: Vec<_> = labels["sim.mlw"].iter().filter(|g| g.proof).collect();
    assert_eq!(proved.len(), 2);
    for goal in proved {
        let replay = &goal.entry.replay[0];
        let velocity = replay.velocity.unwrap();
        assert!(velocity == 3_500_000 || velocity == 2_000_000, "{replay:?}");
        assert_eq!(
            u128::from(replay.local_micros.unwrap()),
            u128::from(replay.reference_micros) * u128::from(velocity) / 1_000_000
        );
    }
}

// P-ID: P7.2.7
#[test]
fn a_proof_and_an_invalid_answer_for_one_goal_are_a_conflict() {
    // One prover answers Invalid on the Goal, another proves it.
    let script = vec![
        Call { at: 0, goal: 0, prover: PROVER.into(), text: b"sat 10000".to_vec(), micros: 100_000 },
        Call { at: 50_000, goal: 0, prover: OTHER_PROVER.into(), text: b"unsat 10000".to_vec(), micros: 100_000 },
        // A Goal without an Invalid answer has no conflict.
        Call { at: 60_000, goal: 1, prover: PROVER.into(), text: b"unsat 10000".to_vec(), micros: 100_000 },
    ];
    let mut cluster = Cluster::new(10, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Unknown);
    assert_eq!(cluster.answer(1).unwrap().0, Reply::Valid);
    let labels = cluster.front_end.labels();
    let goal = |name: &str| labels["sim.mlw"].iter().find(|g| g.name == name).unwrap();
    let conflicted = &goal("G0").entry;
    assert_eq!(conflicted.label, "proved-standalone");
    assert_eq!(conflicted.conflict.len(), 2, "{:?}", conflicted.conflict);
    assert_eq!(conflicted.invalid.len(), 1);
    assert_eq!(conflicted.invalid[0].prover, "stub");
    assert_eq!(conflicted.replay[0].prover, "cvc5");
    assert!(goal("G1").entry.conflict.is_empty() && goal("G1").entry.invalid.is_empty());
}

// P-ID: P2.2.1, P2.2.8
#[test]
fn a_portfolio_races_provers_and_the_first_proof_wins() {
    // The call's prover never answers on these Goals; the other member of
    // the Portfolio proves the first, and neither proves the second.
    let script = numbered(vec![call(0, "hang", 100_000), call(1_000, "unknown 20000", 100_000)]);
    let setup = Setup {
        portfolio: vec![PROVER.into(), OTHER_PROVER.into()],
        other_prints: [(0, b"unsat 10000".to_vec()), (1, b"unknown 30000".to_vec())].into(),
        ..Setup::plain()
    };
    let mut cluster = Cluster::with(11, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    // The first call is proved long before its own prover's limit.
    let (reply, at) = cluster.answer(0).unwrap();
    assert_eq!(reply, Reply::Valid);
    assert!(at < 30_000, "answered at {at}");
    assert_eq!(cluster.answer(1).unwrap().0, Reply::Unknown);
    assert_eq!(cluster.local_runs(), 0);
    // The record names the prover that proved the Goal, not the call's.
    let labels = cluster.front_end.labels();
    let goal = |name: &str| labels["sim.mlw"].iter().find(|g| g.name == name).unwrap();
    assert_eq!(goal("G0").entry.label, "proved-standalone");
    assert_eq!(goal("G0").entry.replay[0].prover, "cvc5");
    assert_eq!(goal("G1").entry.label, "unknown");
    // The loser of the won race was cancelled: the Workers are idle again.
    assert!(cluster.workers.values().all(|w| w.state().running.is_none()));
}

// P-ID: P7.2.7, P2.2.19
#[test]
fn a_conflict_inside_a_race_is_recorded() {
    // One member answers Invalid before the other proves the Goal.
    let script = numbered(vec![call(0, "sat 5000", 100_000)]);
    let setup = Setup {
        portfolio: vec![PROVER.into(), OTHER_PROVER.into()],
        other_prints: [(0, b"unsat 40000".to_vec())].into(),
        ..Setup::plain()
    };
    let mut cluster = Cluster::with(12, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    let labels = cluster.front_end.labels();
    let entry = &labels["sim.mlw"][0].entry;
    assert_eq!(entry.conflict.len(), 2, "{:?}", entry.conflict);
    assert_eq!(entry.invalid[0].prover, "stub");
    assert_eq!(entry.replay[0].prover, "cvc5");
}

// P-ID: P2.2.3, P2.2.10, P2.2.14
#[test]
fn a_race_has_no_more_open_jobs_than_the_option_allows() {
    let script = vec![call(0, "unknown 20000", 100_000)];
    let setup = Setup { seeds: 4, max_open: 2, ..Setup::plain() };
    let mut cluster = Cluster::with(21, Faults::none(), 4, 0, script.clone(), setup);
    let mut most = 0;
    while cluster.answer(0).is_none() && cluster.now() < horizon(&script) {
        cluster.run_until(cluster.now() + 500);
        most = most.max(if cluster.answer(0).is_none() { open(&cluster, 0).len() } else { 0 });
    }
    assert_eq!((most, numbers(&cluster)), (2, ["0", "1", "2", "3"].map(String::from).to_vec()));
    // The second pair ran after the first, though four Workers were there.
    let (reply, at) = cluster.answer(0).unwrap();
    assert!(reply == Reply::Unknown && at > 40_000, "{reply:?} at {at}");
}

// P-ID: P2.2.7
#[test]
fn a_race_ends_at_its_configured_deadline() {
    let script = vec![call(0, "unsat 90000", 100_000)];
    let setup = Setup { race_limit: 40_000, max_open: 1, seeds: 2, ..Setup::plain() };
    let mut cluster = Cluster::with(22, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    let (reply, at) = cluster.answer(0).unwrap();
    // No Job has an outcome: the Goal is unresolved, and nothing runs at
    // home. The Job that was not submitted yet never is.
    assert_eq!(reply, Reply::Unknown);
    assert!((40_000..45_000).contains(&at), "answered at {at}");
    assert_eq!((cluster.local_runs(), numbers(&cluster)), (0, vec!["0".to_string()]));
    assert_eq!(cluster.coordinator.as_ref().unwrap().held(), 0);
    assert!(cluster.workers.values().all(|w| w.state().running.is_none()));
}

// P-ID: P2.2.11
#[test]
fn only_a_hard_goal_races_the_portfolio() {
    // The first pass over G0 reaches its limit; that over G1 gives up.
    let script = vec![
        Call { at: 0, goal: 0, prover: PROVER.into(), text: b"hang".to_vec(), micros: 10_000 },
        Call { at: 0, goal: 1, prover: PROVER.into(), text: b"unknown 1000".to_vec(), micros: 10_000 },
        Call { at: 30_000, goal: 0, prover: PROVER.into(), text: b"hang".to_vec(), micros: 60_000 },
        Call { at: 30_000, goal: 1, prover: PROVER.into(), text: b"unknown 1000".to_vec(), micros: 60_000 },
    ];
    let setup = Setup {
        fast: [0, 1].into(),
        portfolio: vec![PROVER.into(), OTHER_PROVER.into()],
        other_prints: [(0, b"unsat 5000".to_vec()), (1, b"unsat 5000".to_vec())].into(),
        hard_after: 1,
        ..Setup::plain()
    };
    let mut cluster = Cluster::with(23, Faults::none(), 3, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    // G0 is a Hard_Goal, and the other member proves it; G1 is not, and only
    // the prover of the call runs.
    assert_eq!(cluster.answer(2).unwrap().0, Reply::Valid);
    assert_eq!(cluster.answer(3).unwrap().0, Reply::Unknown);
    assert_eq!(submitted(&cluster).len(), 3);
}

// P-ID: P2.2.8, P2.2.19
#[test]
fn a_result_after_the_end_of_its_race_is_labelled_and_kept_and_changes_no_verdict() {
    // Both members answer at about the same time: the Result of the second
    // is on its way when the first proves the Goal. It answers Invalid.
    let script = numbered(vec![call(0, "unsat 20000", 100_000), call(100_000, "unknown 1000", 100_000)]);
    let setup = both(&["sat 20100", "unknown 1000"]);
    let mut cluster = Cluster::with(24, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    let labels = cluster.front_end.labels();
    let entry = &labels["sim.mlw"].iter().find(|g| g.name == "G0").unwrap().entry;
    assert_eq!(entry.label, "proved-standalone");
    assert_eq!(entry.replay[0].prover, "stub");
    // The conflict names both (R7.2 criterion 8).
    let said: Vec<&str> = entry.conflict.iter().map(|c| c.run.prover.as_str()).collect();
    assert_eq!((entry.invalid.len(), said.len()), (1, 2), "{entry:?}");
    assert!(said.contains(&"stub") && said.contains(&"cvc5"));
}

// ---- Races of several members whose Jobs end without a Result that counts
// (R2.2 criteria 4, 24 and 25). `checks.rs` looks at the composition of every
// race, here and in every other scenario (P2.2.3, P2.2.10).

/// A race of both provers on each call; `other` prints the Goals for the
/// second one.
fn both(other: &[&str]) -> Setup {
    Setup {
        portfolio: vec![PROVER.into(), OTHER_PROVER.into()],
        other_prints: other.iter().enumerate().map(|(i, text)| (i as u64, text.as_bytes().to_vec())).collect(),
        ..Setup::plain()
    }
}

/// The Jobs that were submitted, in order.
fn submitted(cluster: &Cluster) -> Vec<String> {
    let world = cluster.world.borrow();
    let jobs = world.log.iter().filter_map(|(_, what)| match what {
        Happened::Sent { message: Message::Submit(job), .. } => Some(job.job_id.clone()),
        _ => None,
    });
    jobs.collect()
}

/// The numbers of the open Jobs of the n-th call that has no answer yet.
fn open(cluster: &Cluster, n: usize) -> Vec<u64> {
    let jobs = &cluster.front_end.state().calls[n].race.jobs;
    (0u64..).zip(jobs).filter(|(_, j)| j.status == dp_core::race::JobStatus::Open).map(|(n, _)| n).collect()
}

/// The number that each of them has in its race.
fn numbers(cluster: &Cluster) -> Vec<String> {
    submitted(cluster).iter().map(|id| id.rsplit_once('/').unwrap().1.to_string()).collect()
}

/// The Front_End reads this message in the Coordinator's name.
fn as_coordinator(cluster: &mut Cluster, message: &Message) {
    use dp_shell::env::Env;
    cluster.unmodelled("a message in the Coordinator's name that it did not send");
    let front_end = cluster.coordinator.as_ref().unwrap().state().front_ends[0].peer;
    dp_testkit::sim::SimEnv::new(&cluster.world, COORDINATOR).send(front_end, message);
}

// P-ID: P2.2.3, P2.2.10
#[test]
fn a_restart_replaces_every_open_job_of_a_race() {
    let script = vec![call(0, "unsat 150000", 400_000)];
    let mut cluster = Cluster::with(13, Faults::none(), 2, 0, script.clone(), both(&["unknown 20000"]));
    // The second member has ended, and the first runs.
    cluster.run_until(40_000);
    assert_eq!(open(&cluster, 0), [0]);
    cluster.crash(COORDINATOR, true);
    cluster.run_until(60_000);
    cluster.start_coordinator();
    cluster.run_until(60_000 + SILENCE);
    // What has ended is not run again (R1.6 criterion 9).
    assert_eq!(open(&cluster, 0), [2]);
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    assert_eq!(cluster.local_runs(), 0);
    assert_eq!(numbers(&cluster), ["0", "1", "2"]);

    // With both members open, both are replaced, in the order of the list.
    let mut cluster = Cluster::with(14, Faults::none(), 2, 0, script.clone(), both(&["unknown 100000"]));
    cluster.run_until(40_000);
    cluster.crash(COORDINATOR, true);
    cluster.run_until(60_000);
    cluster.start_coordinator();
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    assert_eq!(numbers(&cluster), ["0", "1", "2", "3"]);
}

// P-ID: P2.2.10, P1.5.4
#[test]
fn a_job_of_the_moment_before_the_welcome_of_a_restarted_coordinator_is_sent_once() {
    // The Front_End is on a new connection, and has not read the welcome on
    // it, when the call comes: its Job is not sent, and the welcome replaces
    // it. If it were sent, the new Coordinator would have both.
    let mut replaced = 0;
    for at in (60_000..90_000).step_by(250) {
        let script = vec![call(at, "unsat 20000", 100_000)];
        let mut cluster = Cluster::new(19, Faults::none(), 1, 0, script.clone(), 1);
        cluster.run_until(40_000);
        cluster.crash(COORDINATOR, true);
        cluster.run_until(60_000);
        cluster.start_coordinator();
        while cluster.answer(0).is_none() && cluster.now() < horizon(&script) {
            cluster.run_until(cluster.now() + 500);
        }
        assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid, "a call at {at}");
        // The Goal has its Verdict: none of its Jobs stays (P1.5.4).
        cluster.run_until(cluster.now() + 2_000);
        assert_eq!(cluster.coordinator.as_ref().unwrap().held(), 0, "a call at {at}");
        assert!(cluster.workers.values().all(|w| w.state().running.is_none()), "a call at {at}");
        replaced += usize::from(numbers(&cluster) == ["1"]);
        assert!(numbers(&cluster).len() == 1, "a call at {at}");
    }
    assert!(replaced > 0, "no call came in that moment");
}

// P-ID: P2.2.3, P2.2.17
#[test]
fn a_member_that_no_worker_offers_ends_its_job_and_not_the_race() {
    let script = numbered(vec![call(0, "unsat 30000", 100_000), call(1_000, "unknown 30000", 100_000)]);
    let other = ["unsat 5000", "unsat 5000"];
    let setup = Setup { offered: vec![PROVER.into()], ..both(&other) };
    let mut cluster = Cluster::with(15, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(10_000);
    assert!((0..2).all(|call| open(&cluster, call) == [0]), "the second Jobs have ended");
    cluster.run_until(horizon(&script));
    // The member that ran decides, with a proof and without one.
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    assert_eq!(cluster.answer(1).unwrap().0, Reply::Unknown);
    assert_eq!(cluster.local_runs(), 0);
    // The Coordinator was told to drop what nobody can run.
    assert_eq!(cluster.coordinator.as_ref().unwrap().held(), 0);

    // No member can run: the fallback option decides, here the local run.
    let setup = Setup { offered: Vec::new(), ..both(&other) };
    let mut cluster = Cluster::with(16, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    assert_eq!(cluster.answer(1).unwrap().0, Reply::Unknown);
    assert_eq!(cluster.local_runs(), 2);
}

// P-ID: P2.2.3, P2.2.8
#[test]
fn a_cancelled_report_ends_its_job_and_not_the_race() {
    let script = vec![call(0, "unsat 20000", 100_000)];
    let mut cluster = Cluster::with(17, Faults::none(), 2, 0, script.clone(), both(&["unknown 60000"]));
    cluster.run_until(10_000);
    let job_id = submitted(&cluster).remove(0);
    as_coordinator(&mut cluster, &Message::Cancelled { job_id });
    cluster.run_until(15_000);
    assert_eq!(open(&cluster, 0), [1]);
    // The Result of the Job that has ended proves the Goal, and comes while
    // the race goes on: it is for no open Job, so it decides nothing.
    cluster.run_until(50_000);
    assert_eq!(cluster.answer(0), None);
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Unknown);
    assert_eq!(cluster.local_runs(), 0);
}

// P-ID: P2.2.3, P1.7.2
#[test]
fn a_refused_result_ends_its_job_and_not_the_race() {
    let script = vec![call(0, "unsat 20000", 100_000)];
    let mut cluster = Cluster::with(18, Faults::none(), 2, 0, script.clone(), both(&["unsat 60000"]));
    cluster.run_until(5_000);
    // The Front_End alone learns that the first Worker's credential is revoked.
    as_coordinator(&mut cluster, &Message::Revocation(revocation(WORKERS, &operator_key())));
    cluster.run_until(40_000);
    // Its Result was refused, and its Job has ended.
    assert_eq!(cluster.answer(0), None);
    assert_eq!(open(&cluster, 0).len(), 1);
    cluster.run_until(horizon(&script));
    let (reply, at) = cluster.answer(0).unwrap();
    assert_eq!(reply, Reply::Valid);
    assert!(at > 60_000, "answered at {at}");
    let labels = cluster.front_end.labels();
    let replay = &labels["sim.mlw"][0].entry.replay[0];
    assert_eq!(replay.prover, "cvc5");
    assert_eq!(replay.place, dp_formats::proofjson::Place::Worker("w11".into()));
}

// P-ID: P1.2.1 (the option that moves the first pass)
#[test]
fn the_first_pass_runs_on_the_cluster_when_configured() {
    let script = mixed();
    let setup = Setup { first_pass_on_cluster: true, ..Setup::plain() };
    let mut cluster = Cluster::with(13, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    for (rid, call) in script.iter().enumerate() {
        assert_eq!(cluster.answer(rid).unwrap().0, truth(call), "call {rid}");
    }
    assert_eq!(cluster.local_runs(), 0);
    // Without the option, calls of the first pass stay on this machine.
    let setup = Setup { fast: (0..script.len()).collect(), ..Setup::plain() };
    let mut cluster = Cluster::with(13, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.local_runs(), script.len());
}

/// Calls that keep two Workers busy for a while: one every 20 ms, each
/// 30 ms long.
fn steady(n: u64) -> Vec<Call> {
    numbered((0..n).map(|i| call(i * 20_000, "unsat 30000", 200_000)).collect())
}

// P-ID: P1.7.3
#[test]
fn a_drained_worker_ends_its_job_and_gets_no_other() {
    let script = steady(10);
    let mut cluster = Cluster::new(20, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(45_000);
    assert!(cluster.operate(1, Operation::Drain, WORKERS, &command_key()));
    let drained_at = cluster.now();
    cluster.run_until(horizon(&script));
    // Every call is proved, on the Cluster, and nothing was lost.
    for rid in 0..script.len() {
        assert_eq!(cluster.answer(rid).unwrap().0, Reply::Valid, "call {rid}");
    }
    assert_eq!(cluster.local_runs(), 0);
    let world = cluster.world.borrow();
    assert_eq!(world.started.len(), script.len(), "no Job ran twice");
    // After the command the drained Worker started nothing.
    assert!(world.started.iter().all(|(node, at, _)| *node != WORKERS || *at <= drained_at), "{:?}", world.started);
    drop(world);
    // The report says so.
    let report = cluster.status().expect("a status report");
    assert_eq!((report.jobs.len(), report.front_ends, report.registry), (0, 1, Some(1)));
    let state: Vec<_> =
        report.workers.iter().map(|w| (w.worker.as_str(), w.connected, w.eligible, w.drained, w.running)).collect();
    assert_eq!(state, vec![("w10", true, false, true, 0), ("w11", true, true, false, 0)]);
}

// P-ID: P1.7.5
#[test]
fn only_the_operator_commands_and_each_command_once() {
    let script = steady(4);
    let mut cluster = Cluster::new(21, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(10_000);
    // Another key: refused, and nothing changes.
    let stranger = ed25519_dalek::SigningKey::from_bytes(&[9; 32]);
    assert!(!cluster.operate(1, Operation::Remove, WORKERS, &stranger));
    assert_eq!(cluster.coordinator.as_ref().unwrap().state().workers.len(), 2);
    // The signing key signs no commands, and the command key no revocation
    // and no registry.
    assert!(!cluster.operate(1, Operation::Remove, WORKERS, &operator_key()));
    assert!(!cluster.revoke(WORKERS, &command_key()));
    assert!(!cluster.publish(&Registry { version: 2, workers: vec![] }, &command_key()));
    assert_eq!(cluster.coordinator.as_ref().unwrap().state().workers.len(), 2);
    // The operator's command is taken once; the same serial number again,
    // or a smaller one, is not: a recorded command cannot be replayed.
    assert!(cluster.operate(5, Operation::Drain, WORKERS, &command_key()));
    assert!(!cluster.operate(5, Operation::Remove, WORKERS, &command_key()));
    assert!(!cluster.operate(4, Operation::Remove, WORKERS, &command_key()));
    assert_eq!(cluster.coordinator.as_ref().unwrap().state().workers.len(), 2);
    assert!(cluster.operate(6, Operation::Remove, WORKERS + 1, &command_key()));
    cluster.run_until(horizon(&script));
    for rid in 0..script.len() {
        assert_eq!(cluster.answer(rid).unwrap().0, Reply::Valid, "call {rid}");
    }
}

// P-ID: P1.7.6
#[test]
fn a_revoked_worker_is_removed_and_its_results_count_for_nothing() {
    let script = steady(8);
    let mut cluster = Cluster::new(22, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(45_000);
    assert!(cluster.revoke(WORKERS, &operator_key()));
    let revoked_at = cluster.now();
    // The Front_End has the revocation, with the operator's signature.
    assert!(cluster.front_end.revoked().contains("w10"));
    cluster.run_until(horizon(&script));
    for rid in 0..script.len() {
        assert_eq!(cluster.answer(rid).unwrap().0, Reply::Valid, "call {rid}");
    }
    // The revoked Worker keeps trying to join and is turned away: it is
    // not among the Workers, and it ran nothing after the revocation.
    let report = cluster.status().expect("a status report");
    let state: Vec<_> = report.workers.iter().map(|w| (w.worker.as_str(), w.connected, w.eligible, w.revoked)).collect();
    assert_eq!(state, vec![("w10", false, false, true), ("w11", true, true, false)]);
    assert!(cluster.workers[&WORKERS].connections > 1);
    let world = cluster.world.borrow();
    assert!(world.started.iter().all(|(node, at, _)| *node != WORKERS || *at <= revoked_at));
    drop(world);
    // No proof in the record names it for a Job that began after that; and
    // the Job it was running went to the other Worker.
    let labels = cluster.front_end.labels();
    let by_revoked = labels["sim.mlw"]
        .iter()
        .filter(|g| g.entry.replay.iter().any(|r| r.place == dp_formats::proofjson::Place::Worker("w10".into())))
        .count();
    assert!(by_revoked <= 2, "{by_revoked} proofs by the revoked Worker");
}

/// The Front_End does not rely on the Coordinator to enforce a revocation:
/// here the Coordinator goes on giving Jobs to the Worker, and the
/// Front_End alone refuses its Results. A revocation that the operator did
/// not sign changes nothing.
// P-ID: P1.7.6, P1.3.9
#[test]
fn the_front_end_enforces_a_revocation_by_itself() {
    use dp_shell::env::Env;
    use dp_testkit::sim::SimEnv;
    for (signer, proved) in [(operator_key(), false), (ed25519_dalek::SigningKey::from_bytes(&[9; 32]), true)] {
        let script = steady(4);
        let mut cluster = Cluster::new(23, Faults::none(), 1, 0, script.clone(), 1);
        cluster.unmodelled("a message in the Coordinator's name that it did not send");
        cluster.run_until(5_000);
        // The revocation arrives on the Front_End's connection, as if the
        // Coordinator passed it on without acting on it.
        let front_end = cluster.coordinator.as_ref().unwrap().state().front_ends[0].peer;
        SimEnv::new(&cluster.world, COORDINATOR).send(front_end, &Message::Revocation(revocation(WORKERS, &signer)));
        cluster.run_until(horizon(&script));
        assert_eq!(cluster.front_end.revoked().contains("w10"), !proved);
        for rid in 0..script.len() {
            let reply = cluster.answer(rid).unwrap().0;
            assert_eq!(reply == Reply::Valid, proved, "call {rid}: {reply:?}");
        }
        // The Worker did run the Jobs: its Results were refused, not missing.
        assert!(cluster.runners().contains(&WORKERS));
    }
}

/// A Session in which no solver is an Unpatched_Solver, so that every
/// reported proof needs a certificate. The proof producer prints each Goal
/// as the call's prover does.
fn certifying(script: &[Call]) -> Setup {
    Setup {
        certify: true,
        other_prints: script.iter().map(|c| (c.goal, c.text.clone())).collect(),
        ..Setup::plain()
    }
}

fn label_of(cluster: &Cluster, goal: &str) -> String {
    cluster.front_end.labels()["sim.mlw"].iter().find(|g| g.name == goal).unwrap().entry.label.clone()
}

// P-ID: P5.2.1, P5.3.1
#[test]
fn a_worker_produces_the_certificate_and_the_front_end_checks_it() {
    let script = mixed();
    let mut cluster = Cluster::with(30, Faults::none(), 2, 0, script.clone(), certifying(&script));
    cluster.run_until(horizon(&script));
    for (rid, call) in script.iter().enumerate() {
        assert_eq!(cluster.answer(rid).unwrap().0, truth(call), "call {rid}");
    }
    // Proved Goals are certified, with a store entry; nothing is
    // proved-standalone, because no solver is an Unpatched_Solver.
    assert_eq!(label_of(&cluster, "G0"), "certified");
    assert_eq!(label_of(&cluster, "G4"), "certified");
    assert_eq!(label_of(&cluster, "G1"), "unknown");
    let labels = cluster.front_end.labels();
    let certified = labels["sim.mlw"].iter().find(|g| g.name == "G0").unwrap();
    let content = certified.entry.certificate.expect("a certified entry names its certificate");
    // The entry is in the file store of the Front_End's machine, whole.
    let entry = cluster.dir.join(".dp-certs").join(content.to_hex());
    for name in ["goal", "proof", "manifest"] {
        assert!(cluster.file(dp_sim::FRONT_END, entry.join(name)).is_some(), "{name}");
    }
    assert!(!cluster.dir.join(".dp-certs").exists());
    // The Front_End's machine ran only the checker, once per certificate:
    // the proofs were produced by Workers.
    let world = cluster.world.borrow();
    let local: Vec<_> = world.started.iter().filter(|(node, _, _)| *node == dp_sim::FRONT_END).collect();
    assert_eq!(local.len(), 2, "{local:?}");
    assert!(local.iter().all(|(_, _, input)| input.starts_with(b"(step proof-of ")));
}

// P-ID: P5.3.1, P1.3.4
#[test]
fn a_forged_certificate_certifies_nothing() {
    // The Coordinator rewrites every Result, the answers to proof Jobs
    // included: what arrives is not a proof that the checker accepts.
    let script = mixed();
    let mut cluster = Cluster::with(31, Faults::none(), 2, 0, script.clone(), certifying(&script));
    cluster.world.borrow_mut().forging.insert(COORDINATOR);
    cluster.run_until(horizon(&script));
    for rid in 0..script.len() {
        assert!(cluster.answer(rid).is_some_and(|(reply, _)| reply != Reply::Valid), "call {rid}");
    }
    assert!(cluster.front_end.labels()["sim.mlw"].iter().all(|g| !g.proof));
}

/// The requests of a proof-producing run in the log (P5.1.12): the Goals of
/// the proof Jobs that the Front_End submitted, and the inputs of the
/// producer runs that it started on its own machine, both in order.
fn proof_requests(cluster: &Cluster) -> (Vec<String>, Vec<Vec<u8>>) {
    let world = cluster.world.borrow();
    let (mut jobs, mut local) = (Vec::new(), Vec::new());
    for (_, what) in &world.log {
        match what {
            Happened::Sent { node, message: Message::Submit(job), .. }
                if *node == dp_sim::FRONT_END && job.kind == JobKind::Certify =>
            {
                jobs.push(job.goal.clone())
            }
            // A run of certification that does not get a certificate to
            // check is a proof producer.
            Happened::Started { node, run, input, .. }
                if *node == dp_sim::FRONT_END && *run >= CERT_BASE && !input.starts_with(b"(step proof-of ") =>
            {
                local.push(input.clone())
            }
            _ => {}
        }
    }
    (jobs, local)
}

/// The checker runs on the Front_End's machine.
fn checker_runs(cluster: &Cluster) -> usize {
    let world = cluster.world.borrow();
    world.started.iter().filter(|(node, _, input)| *node == dp_sim::FRONT_END && input.starts_with(b"(step proof-of ")).count()
}

/// Three Goals with a text each: two that are proved and one that is not.
fn three() -> Vec<Call> {
    numbered(vec![call(0, "unsat 30000", 100_000), call(1_000, "unknown 20000", 100_000), call(50_000, "unsat 5000", 100_000)])
}

// P-ID: P5.1.12
// While the Session is connected and has not switched to the fallback, the
// one request for the target proof of a Result is a proof Job.
#[test]
fn a_connected_session_asks_the_cluster_once_for_each_target_proof() {
    let script = three();
    let mut cluster = Cluster::with(33, Faults::none(), 2, 0, script.clone(), certifying(&script));
    cluster.run_until(3 * horizon(&script));
    let (jobs, local) = proof_requests(&cluster);
    assert_eq!(jobs, ["sim.mlw:T.G0", "sim.mlw:T.G2"]);
    assert!(local.is_empty(), "{local:?}");
    assert_eq!(checker_runs(&cluster), 2);
    assert_eq!(label_of(&cluster, "G0"), "certified");
    assert_eq!(label_of(&cluster, "G2"), "certified");
}

// P-ID: P5.1.12
// Without a connection the one request is a run on this machine.
#[test]
fn without_a_connection_each_target_proof_is_asked_for_at_home_once() {
    let script = three();
    let mut cluster = Cluster::with(34, Faults::none(), 1, 0, script.clone(), certifying(&script));
    cluster.crash(COORDINATOR, true);
    cluster.run_until(3 * horizon(&script));
    let (jobs, local) = proof_requests(&cluster);
    assert!(jobs.is_empty(), "{jobs:?}");
    // In the order in which the runs of this machine ended.
    let (mut local, mut expected) = (local, vec![b"unsat 30000".to_vec(), b"unsat 5000".to_vec()]);
    local.sort();
    expected.sort();
    assert_eq!(local, expected);
    assert_eq!(checker_runs(&cluster), 2);
    assert_eq!(label_of(&cluster, "G0"), "certified");
    assert_eq!(label_of(&cluster, "G2"), "certified");
}

// P-ID: P5.1.12
// After the switch to the fallback the request is a run on this machine,
// also when the Coordinator is there again.
#[test]
fn after_the_fallback_a_target_proof_is_asked_for_at_home() {
    let script = numbered(vec![call(0, "unknown 20000", 100_000), call(2_000_000, "unsat 7000", 100_000)]);
    let mut cluster = Cluster::with(35, Faults::none(), 1, 0, script.clone(), certifying(&script));
    cluster.run_until(5_000);
    cluster.crash(COORDINATOR, true);
    cluster.run_until(1_000_000);
    cluster.start_coordinator();
    cluster.run_until(3 * horizon(&script));
    assert_eq!(cluster.answer(1).unwrap().0, Reply::Valid);
    let (jobs, local) = proof_requests(&cluster);
    assert!(jobs.is_empty(), "{jobs:?}");
    assert_eq!(local, [b"unsat 7000".to_vec()]);
    assert_eq!(label_of(&cluster, "G1"), "certified");
}

// P-ID: P5.1.12, P5.1.2
// A proof Job that the Cluster does not answer is the one request for its
// Result: the proof is not asked for a second time, and that Result gets no
// certificate (R5.1 criterion 4, a missing proof message).
#[test]
fn a_proof_job_that_is_not_answered_is_not_asked_for_again() {
    let script = numbered(vec![call(0, "unsat 30000", 100_000)]);
    let mut cluster = Cluster::with(32, Faults::none(), 1, 0, script.clone(), certifying(&script));
    // The Coordinator is gone before the proof Job can be answered.
    cluster.run_until(45_000);
    cluster.crash(COORDINATOR, true);
    cluster.run_until(3 * horizon(&script));
    let (jobs, local) = proof_requests(&cluster);
    assert_eq!(jobs, ["sim.mlw:T.G0"]);
    // What this machine was asked for belongs to Results of its own runs:
    // the fallback runs the call here, and that run's proof is a Result of
    // its own.
    let world = cluster.world.borrow();
    let own = world.started.iter().filter(|(node, run, _)| *node == dp_sim::FRONT_END && *run < CERT_BASE).count();
    assert!(local.len() <= own, "{local:?} after {own} runs of this machine");
    assert_eq!(checker_runs(&cluster), local.len());
}

// P-ID: P5.1.12, P1.2.7
// In certify-all mode the proof of the Local_Fast_Pass is certified from
// runs on this machine although the Session is connected, and the proof of
// an Escalated_Goal by a proof Job.
#[test]
fn in_certify_all_mode_a_first_pass_proof_is_asked_for_at_home_and_a_race_proof_on_the_cluster() {
    let script = vec![
        Call { at: 0, goal: 0, prover: PROVER.into(), text: b"unsat 5000".to_vec(), micros: 20_000 },
        // Too slow for the first pass, and proved by a Worker afterwards.
        Call { at: 0, goal: 1, prover: PROVER.into(), text: b"unsat 40000".to_vec(), micros: 20_000 },
        Call { at: 30_000, goal: 1, prover: PROVER.into(), text: b"unsat 40000".to_vec(), micros: 100_000 },
    ];
    let setup = Setup {
        certify_all: true,
        fast: [0, 1].into(),
        other_prints: [(0, b"unsat 5000".to_vec()), (1, b"unsat 40000".to_vec())].into(),
        ..Setup::plain()
    };
    let mut cluster = Cluster::with(36, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(3 * horizon(&script));
    let (jobs, local) = proof_requests(&cluster);
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    assert_eq!(cluster.answer(2).unwrap().0, Reply::Valid);
    assert_eq!(local, [b"unsat 5000".to_vec()]);
    assert_eq!(jobs, ["sim.mlw:T.G1"]);
    assert_eq!(label_of(&cluster, "G0"), "certified");
    assert_eq!(label_of(&cluster, "G1"), "certified");
    // G0 never went to the Cluster (P1.2.7).
    let world = cluster.world.borrow();
    let goals: Vec<&str> = world
        .log
        .iter()
        .filter_map(|(_, what)| match what {
            Happened::Sent { message: Message::Submit(job), .. } => Some(job.goal.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(goals, ["sim.mlw:T.G1", "sim.mlw:T.G1"]);
}

// P-ID: P5.1.12, P5.1.2
// With an empty proof-producer list, or one whose only entries are for a
// format without a checker, no proof is asked for and no checker runs: the
// Results stay without a certificate (R5.1 criterion 4).
#[test]
fn with_an_empty_proof_producer_list_nothing_is_asked_for() {
    use dp_core::fragment::Format;
    for producers in [vec![], vec![dp_frontend::session::Producer { prover: "cvc5".into(), format: Format::Alethe }]] {
        let script = three();
        let mut cluster = Cluster::with(37, Faults::none(), 2, 0, script.clone(), Setup { producers, ..certifying(&script) });
        cluster.run_until(3 * horizon(&script));
        let (jobs, local) = proof_requests(&cluster);
        assert!(jobs.is_empty() && local.is_empty(), "{jobs:?} {local:?}");
        assert_eq!(checker_runs(&cluster), 0);
        for rid in 0..script.len() {
            assert!(cluster.answer(rid).is_some_and(|(reply, _)| reply != Reply::Valid), "call {rid}");
        }
        assert!(cluster.front_end.labels()["sim.mlw"].iter().all(|g| !g.proof));
        assert_eq!(label_of(&cluster, "G0"), "unchecked");
    }
}

/// The Goals of `mixed` in a Session with certification and the
/// Result_Cache, without a Cluster, so that every run and every stored
/// entry is of the Front_End's machine; and what a second Session on the
/// same project does after `between` changed the stores. Returns the
/// Cluster, and the prover inputs that the second Session started.
fn second_session(certify_all: bool, between: impl FnOnce(&mut Cluster)) -> (Cluster, Vec<Vec<u8>>) {
    let script = mixed();
    let setup = Setup { cache: true, certify_all, ..certifying(&script) };
    let mut cluster = Cluster::with(35, Faults::none(), 1, 0, script.clone(), setup);
    cluster.crash(COORDINATOR, true);
    cluster.run_until(horizon(&script) + 3 * SILENCE);
    assert_eq!(label_of(&cluster, "G0"), "certified");
    assert_eq!(label_of(&cluster, "G4"), "certified");
    assert_eq!(label_of(&cluster, "G1"), "unknown");
    let first = cluster.world.borrow().started.len();
    cluster.crash_front_end(true);
    between(&mut cluster);
    cluster.restart_front_end();
    cluster.run_until(2 * (horizon(&script) + 3 * SILENCE));
    let started = cluster.world.borrow().started[first..].iter().map(|(_, _, input)| input.clone()).collect();
    (cluster, started)
}

/// Changes the stored answer of the Result_Cache entries of the Goals
/// that are not proved to Valid: claims of proofs, with the mark local.
/// Returns how many.
fn claim_proofs(cluster: &mut Cluster) -> usize {
    use dp_formats::{cache::Entry, dispatch::DriverAnswer};
    let mut world = cluster.world.borrow_mut();
    let mut claimed = 0;
    for bytes in world.files.values_mut() {
        let Ok(entry) = Entry::decode(bytes, 1 << 20) else { continue };
        if entry.answer != DriverAnswer::Valid {
            *bytes = Entry { answer: DriverAnswer::Valid, ..entry }.encode();
            claimed += 1;
        }
    }
    claimed
}

/// How many of the stored entries of the Result_Cache report a proof.
fn stored_proofs(cluster: &Cluster) -> usize {
    use dp_formats::{cache::Entry, dispatch::DriverAnswer};
    let world = cluster.world.borrow();
    world.files.values().filter(|b| Entry::decode(b, 1 << 20).is_ok_and(|e| e.answer == DriverAnswer::Valid)).count()
}

// P-ID: P7.1.6, P5.5.5
//
// R7.1 criterion 6: a stored proof that needs a certificate is certified
// in the Session that reads it only by a checker run of that Session, on
// the stored certificate. Nothing is proved again and no proof is produced
// again; the checker runs once for each hit, with certify-all on and off.
#[test]
fn a_certified_cache_hit_has_a_checker_run_of_its_own_session() {
    for certify_all in [false, true] {
        let (cluster, started) = second_session(certify_all, |_| {});
        let script = mixed();
        for (rid, call) in script.iter().enumerate() {
            assert_eq!(cluster.answer(rid).unwrap().0, truth(call), "{certify_all}: call {rid}");
        }
        assert_eq!(label_of(&cluster, "G0"), "certified");
        assert_eq!(label_of(&cluster, "G4"), "certified");
        assert_eq!(label_of(&cluster, "G1"), "unknown");
        // Two hits, two checks, and nothing else ran for them.
        let checks = started.iter().filter(|input| input.starts_with(b"(step proof-of ")).count();
        assert_eq!(checks, 2, "{certify_all}: {started:?}");
        assert!(!started.iter().any(|input| input.starts_with(b"unsat ")), "{certify_all}: {started:?}");
        // Each certified entry still names its stored certificate.
        let labels = cluster.front_end.labels();
        for goal in labels["sim.mlw"].iter().filter(|g| g.proof) {
            let content = goal.entry.certificate.expect("a certified entry names its certificate");
            let manifest = cluster.dir.join(".dp-certs").join(content.to_hex()).join("manifest");
            assert!(cluster.file(dp_sim::FRONT_END, manifest).is_some());
        }
    }
}

// P-ID: P5.5.7, P7.1.6
//
// R5.5 criterion 6: in certify-all mode a stored claim of a proof that
// gets no certificate is a miss. The Goal is run as if nothing were
// stored, its label is that of the run, and the entry holds the run's
// answer afterwards. With certify-all off the same claim is a hit with
// the label unchecked (R7.1 criterion 6): no proof either, and no run.
#[test]
fn in_certify_all_mode_a_stored_claim_without_a_certificate_is_a_miss() {
    let script = mixed();
    for certify_all in [true, false] {
        let mut claimed = 0;
        let (cluster, started) = second_session(certify_all, |cluster| claimed = claim_proofs(cluster));
        assert!(claimed >= 3, "{claimed} entries");
        // A claim is a proof only with a certificate, in either mode. The
        // Goal 2 has one: its prover ran out of time on it, the producer
        // has more, and the checker accepts what it gives. So that claim
        // is true, and it is certified as any stored proof is.
        for (rid, call) in script.iter().enumerate() {
            let reply = cluster.answer(rid).unwrap().0;
            assert_eq!(reply == Reply::Valid, call.text.starts_with(b"unsat "), "{certify_all}: call {rid}: {reply:?}");
        }
        for goal in ["G0", "G2", "G4"] {
            assert_eq!(label_of(&cluster, goal), "certified", "{certify_all}: {goal}");
        }
        // The producer was asked for a proof of each claim and had none.
        let produced = |text: &[u8]| started.iter().filter(|input| input.as_slice() == text).count();
        if certify_all {
            // The claim gave the Goal nothing: it ran, and its label and
            // its entry are those of the run.
            assert_eq!(label_of(&cluster, "G1"), "unknown");
            for goal in ["G3", "G5"] {
                assert!(!["unchecked", "certified", "proved-standalone"].contains(&label_of(&cluster, goal).as_str()), "{goal}");
            }
            assert_eq!(produced(b"unknown 20000"), 2, "the producer and the run: {started:?}");
            assert_eq!(stored_proofs(&cluster), 3, "the entries of the Goals with certificates");
        } else {
            assert_eq!(label_of(&cluster, "G1"), "unchecked");
            assert_eq!(produced(b"unknown 20000"), 1, "the producer alone: {started:?}");
            assert_eq!(stored_proofs(&cluster), 2 + claimed);
        }
    }
}

/// The start of the certification of the only Goal of `late_certificate`:
/// its prover has answered by then.
const PROVED_BY: u64 = 60_000;

/// A Session on one Goal with the two deadlines of a certification, in
/// which the producer takes `producer` microseconds and the checker
/// `checker`. Returns the Cluster at the end of the Session.
fn late_certificate(seed: u64, cert_limits: (u64, u64), producer: u64, checker: u64) -> Cluster {
    let script = numbered(vec![call(0, "unsat 30000", 3_000_000)]);
    let mut setup = Setup { cert_limits, ..certifying(&script) };
    setup.other_prints.insert(0, format!("unsat {producer}").into_bytes());
    let mut cluster = Cluster::with(seed, Faults::none(), 2, 0, script.clone(), setup);
    cluster.world.borrow_mut().checker_micros = checker;
    cluster.run_until(horizon(&script));
    cluster
}

// P-ID: P5.1.3, P5.1.10
//
// No proof at the proof deadline, with the producer still running on a
// Worker: the Goal is unchecked and answered then, and the producer is
// stopped (R5.1 criterion 3).
#[test]
fn a_proof_that_misses_the_proof_deadline_leaves_the_goal_unchecked() {
    let limits = (300_000, 200_000);
    let cluster = late_certificate(33, limits, 2_000_000, 2_000);
    let (reply, at) = cluster.answer(0).expect("the Session does not wait for the proof");
    assert_ne!(reply, Reply::Valid);
    assert!((limits.0..limits.0 + PROVED_BY).contains(&at), "answered at {at}");
    assert_eq!(label_of(&cluster, "G0"), "unchecked");
    let world = cluster.world.borrow();
    // The producer ran, on a Worker, and did not run on to its end: the
    // proof of the Goal's own prover is the only run that ended.
    assert!(world.started.iter().any(|(_, _, input)| input == b"unsat 2000000"), "{:?}", world.started);
    let ended = world.log.iter().filter(|(_, what)| matches!(what, Happened::Ended { .. })).count();
    assert_eq!(ended, 1, "the producer was stopped");
    drop(world);
    // With the time that the producer takes, the same Session certifies.
    let control = late_certificate(33, (2_500_000, 200_000), 2_000_000, 2_000);
    assert_eq!(control.answer(0).unwrap().0, Reply::Valid);
    assert_eq!(label_of(&control, "G0"), "certified");
}

// P-ID: P5.1.3, P5.1.10
//
// The proof is in time and the checker is not done at the certification
// deadline: unchecked, whatever the checker would have said (R5.3
// criterion 14). The time between the two deadlines is the checker's: a
// check that ends between them certifies.
#[test]
fn a_check_that_misses_the_certification_deadline_leaves_the_goal_unchecked() {
    let limits = (300_000, 200_000);
    let cluster = late_certificate(34, limits, 100_000, 3_000_000);
    let (reply, at) = cluster.answer(0).expect("the Session does not wait for the checker");
    assert_ne!(reply, Reply::Valid);
    let last = limits.0 + limits.1;
    assert!((last..last + PROVED_BY).contains(&at), "answered at {at}");
    assert_eq!(label_of(&cluster, "G0"), "unchecked");
    let checking = |cluster: &Cluster| {
        let world = cluster.world.borrow();
        world.started.iter().filter(|(_, _, input)| input.starts_with(b"(step proof-of ")).count()
    };
    assert_eq!(checking(&cluster), 1, "the checker had the proof");
    assert!(!cluster.world.borrow().files.keys().any(|(_, path)| path.ends_with("proof")), "nothing is stored");
    // Done after the proof deadline and before the certification deadline.
    let control = late_certificate(34, limits, 100_000, 280_000);
    let (reply, at) = control.answer(0).unwrap();
    assert_eq!(reply, Reply::Valid);
    assert!((limits.0..last + PROVED_BY).contains(&at), "answered at {at}");
    assert_eq!(label_of(&control, "G0"), "certified");
}

// P-ID: P2.2.1
#[test]
fn the_local_member_of_a_race_wins_against_slow_workers() {
    // Workers four times slower than the Front_End's machine.
    let script = numbered(vec![call(0, "unsat 20000", 200_000), call(1_000, "unknown 20000", 200_000)]);
    let setup = Setup {
        local_member: true,
        speeds: Speeds { front_end: 1_000_000, workers: vec![4_000_000] },
        ..Setup::plain()
    };
    let mut cluster = Cluster::with(40, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    // The proof came from this machine, before a Worker could finish.
    let (reply, at) = cluster.answer(0).unwrap();
    assert_eq!(reply, Reply::Valid);
    assert!(at < 40_000, "answered at {at}");
    let labels = cluster.front_end.labels();
    let proved = labels["sim.mlw"].iter().find(|g| g.name == "G0").unwrap();
    assert_eq!(proved.entry.replay[0].place, dp_formats::proofjson::Place::Local);
    assert_eq!(cluster.answer(1).unwrap().0, Reply::Unknown);
    // The Workers' Jobs of the won race were cancelled.
    assert!(cluster.workers.values().all(|w| w.state().running.is_none()));
}

// P-ID: P1.7.6, P1.6.14
#[test]
fn a_restarted_coordinator_remembers_revocations_and_serial_numbers() {
    let mut cluster = Cluster::new(50, Faults::none(), 2, 0, vec![], 1);
    cluster.run_until(10_000);
    assert_eq!(cluster.front_end.incarnation(), Some(1));
    assert!(cluster.revoke(WORKERS, &operator_key()));
    assert!(cluster.operate(2, Operation::Drain, WORKERS + 1, &command_key()));
    assert!(cluster.operate(3, Operation::Register, WORKERS + 1, &command_key()));
    cluster.crash(COORDINATOR, true);
    cluster.run_until(10_000 + SILENCE);
    cluster.start_coordinator();
    cluster.run_until(10_000 + 4 * SILENCE);
    // It is another start of the Coordinator, and it says so.
    let report = cluster.status().expect("a status report");
    assert_eq!(report.incarnation, 2);
    // The revoked Worker is still turned away; the other one joined again.
    let state: Vec<_> = report.workers.iter().map(|w| (w.worker.as_str(), w.connected, w.revoked)).collect();
    assert_eq!(state, vec![("w10", false, true), ("w11", true, false)]);
    // A command that the first start took, or an older one, is not taken
    // again by the second.
    assert!(!cluster.operate(3, Operation::Remove, WORKERS + 1, &command_key()));
    assert!(!cluster.operate(2, Operation::Remove, WORKERS + 1, &command_key()));
    assert!(cluster.operate(4, Operation::Drain, WORKERS + 1, &command_key()));
    // The Front_End's project remembers the revocation too.
    let stored = dp_frontend::revocations::load(&mut dp_testkit::sim::SimEnv::new(&cluster.world, dp_sim::FRONT_END), &cluster.dir);
    assert!(stored.iter().any(|c| c.worker == "w10" && c.verifies(&operator_key().verifying_key())), "{stored:?}");
}

/// R1.6: the Front_End's machine stops in the middle of a Session, with
/// and without its peers noticing, and a new Session starts on the same
/// project. Every call is answered again and truthfully, and what the
/// first Session stored in the Result_Cache is not run again.
#[test]
fn a_front_end_that_crashes_starts_again_and_reuses_what_it_stored() {
    for noticed in [true, false] {
        let script = mixed();
        let setup = Setup { cache: true, ..Setup::plain() };
        let mut cluster = Cluster::with(21, Faults::none(), 2, 0, script.clone(), setup);
        cluster.run_until(45_000);
        let answered: Vec<usize> = (0..script.len()).filter(|rid| cluster.answer(*rid).is_some()).collect();
        assert!(!answered.is_empty() && answered.len() < script.len(), "{answered:?}");
        let before: Vec<(usize, Reply)> = answered.iter().map(|rid| (*rid, cluster.answer(*rid).unwrap().0)).collect();
        let runs = cluster.world.borrow().started.len();
        cluster.crash_front_end(noticed);
        cluster.run_until(60_000);
        cluster.restart_front_end();
        // Nothing of the first Session's memory is there: no answer yet.
        assert!(cluster.answer(script.len() - 1).is_none());
        cluster.run_until(60_000 + horizon(&script));
        for (rid, call) in script.iter().enumerate() {
            let reply = cluster.answer(rid).unwrap_or_else(|| panic!("noticed {noticed}: call {rid} has no answer")).0;
            assert!(reply != Reply::Valid || truth(call) == Reply::Valid, "call {rid}: {reply:?}");
        }
        // The calls that were answered before the crash have the same
        // answers, from the Result_Cache: no solver ran on them again.
        let again: Vec<Vec<u8>> = cluster.world.borrow().started[runs..].iter().map(|(_, _, input)| input.clone()).collect();
        for (rid, reply) in before {
            assert_eq!(cluster.answer(rid).unwrap().0, reply, "call {rid}");
            assert!(!again.contains(&script[rid].text), "noticed {noticed}: call {rid} was run again");
        }
    }
}

/// R7.5 criterion 4: the store is not trusted with the answer of a
/// Worker's Result. An entry holds the Result as the Worker signed it and
/// the answer that the driver read from it; an entry whose answer was
/// changed to a proof is a miss, because the answer is read again from
/// the signed run. Found by the cache canaries of `tests/canaries/`.
#[test]
fn a_stored_worker_result_with_a_changed_answer_is_a_miss() {
    use dp_formats::{
        cache::{Entry, Origin},
        dispatch::DriverAnswer,
        limits,
    };
    let script = mixed();
    let setup = Setup { cache: true, ..Setup::plain() };
    let mut cluster = Cluster::with(23, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    // Every stored Result of a Worker that is no proof now says Valid.
    let mut forged = Vec::new();
    for ((node, path), bytes) in cluster.world.borrow_mut().files.iter_mut() {
        if *node != dp_sim::FRONT_END || !path.display().to_string().contains(".dp-cache/") {
            continue;
        }
        let Ok(entry) = Entry::decode(bytes, limits::CACHE_ENTRY) else { continue };
        if matches!(entry.origin, Origin::Worker(_)) && entry.answer != DriverAnswer::Valid {
            *bytes = Entry { answer: DriverAnswer::Valid, ..entry }.encode();
            forged.push(path.clone());
        }
    }
    assert!(forged.len() >= 2, "{forged:?}");
    let runs = cluster.world.borrow().started.len();
    cluster.crash_front_end(true);
    let restart = cluster.now() + 10_000;
    cluster.run_until(restart);
    cluster.restart_front_end();
    cluster.run_until(restart + horizon(&script));
    let mut unproved_run_again = 0;
    for (rid, call) in script.iter().enumerate() {
        let reply = cluster.answer(rid).unwrap_or_else(|| panic!("call {rid} has no answer")).0;
        assert_eq!(reply == Reply::Valid, truth(call) == Reply::Valid, "call {rid}: {reply:?}");
        // What the forged entries were for ran again; the proofs did not.
        let again = cluster.world.borrow().started[runs..].iter().any(|(_, _, input)| *input == call.text);
        assert_eq!(again, truth(call) != Reply::Valid, "call {rid}");
        unproved_run_again += usize::from(again);
    }
    assert!(unproved_run_again >= forged.len(), "{unproved_run_again} runs for {} forged entries", forged.len());
}

/// The Coordinator's state file and the Front_End's revocations are in
/// the simulated file store of their machines, and nowhere on disk.
#[test]
fn what_the_shells_store_is_in_the_simulated_file_store() {
    let script = mixed();
    let setup = Setup { cache: true, ..Setup::plain() };
    let mut cluster = Cluster::with(22, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    assert!(cluster.revoke(WORKERS, &operator_key()));
    let world = cluster.world.borrow();
    let of = |node: u32| -> Vec<String> {
        world.files.keys().filter(|(n, _)| *n == node).map(|(_, p)| p.display().to_string()).collect()
    };
    assert!(of(COORDINATOR).iter().any(|p| p.ends_with("coordinator.state")), "{:?}", of(COORDINATOR));
    let front_end = of(dp_sim::FRONT_END);
    assert!(front_end.iter().any(|p| p.ends_with(".dp-cache/revocations")), "{front_end:?}");
    // One entry per call that ran to an answer.
    assert!(front_end.iter().filter(|p| p.contains(".dp-cache/") && !p.ends_with("revocations")).count() >= 4, "{front_end:?}");
    assert!(!cluster.dir.join(".dp-cache").exists() && !cluster.dir.join("coordinator.state").exists());
}

/// The local runs of the Front_End's machine on an input, from a point of
/// the list of runs on.
fn local_runs_on(cluster: &Cluster, from: usize, input: &[u8]) -> usize {
    let world = cluster.world.borrow();
    world.started[from..].iter().filter(|(node, _, i)| *node == dp_sim::FRONT_END && i == input).count()
}

// P-ID: P5.4.5, P5.2.3
#[test]
fn a_restarted_front_end_checks_the_stored_certificate_and_produces_none() {
    let script = numbered(vec![call(0, "unsat 30000", 100_000)]);
    let mut cluster = Cluster::with(33, Faults::none(), 1, 0, script.clone(), certifying(&script));
    cluster.run_until(horizon(&script));
    assert_eq!(label_of(&cluster, "G0"), "certified");
    // The machine of the Front_End stops; the Cluster is gone when it is
    // back, so the new Session has only itself and its file store.
    cluster.crash_front_end(true);
    cluster.crash(COORDINATOR, true);
    cluster.crash(WORKERS, true);
    let before = cluster.world.borrow().started.len();
    cluster.restart_front_end();
    cluster.run_until(2 * horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Valid);
    assert_eq!(label_of(&cluster, "G0"), "certified");
    // The solver ran on the print once; the proof producer, which gets
    // the same print, did not run: the certificate came from the store.
    // The checker ran on it again, because the store is not trusted.
    assert_eq!(local_runs_on(&cluster, before, &script[0].text), 1);
    let proof = dp_testkit::sim::scripted_proof(&script[0].text);
    assert_eq!(local_runs_on(&cluster, before, &proof), 1);
}

// P-ID: P5.4.5
#[test]
fn a_stored_certificate_that_was_changed_is_not_used() {
    let script = numbered(vec![call(0, "unsat 30000", 100_000)]);
    let mut cluster = Cluster::with(34, Faults::none(), 1, 0, script.clone(), certifying(&script));
    cluster.run_until(horizon(&script));
    assert_eq!(label_of(&cluster, "G0"), "certified");
    cluster.crash_front_end(true);
    cluster.crash(COORDINATOR, true);
    cluster.crash(WORKERS, true);
    // The proof of the entry is changed while the machine is down.
    {
        let mut world = cluster.world.borrow_mut();
        let proof = world
            .files
            .iter_mut()
            .find(|((node, path), _)| *node == dp_sim::FRONT_END && path.ends_with("proof"))
            .expect("the entry has a proof");
        proof.1.extend_from_slice(b"(step more)\n");
    }
    let before = cluster.world.borrow().started.len();
    cluster.restart_front_end();
    cluster.run_until(2 * horizon(&script));
    // The entry does not match its manifest: the certificate is produced
    // again, here, and that one is checked.
    assert_eq!(label_of(&cluster, "G0"), "certified");
    assert_eq!(local_runs_on(&cluster, before, &script[0].text), 2);
}

/// A complete trace is a file of the simulated machine: every step of each
/// component is in it, in order, and nothing is written to disk. Every message
/// that a step received is one that a step of another component sent (R1.5
/// criterion 10).
// P-ID: P1.5.15
#[test]
fn a_complete_trace_is_a_file_of_the_simulated_machine() {
    let script = steady(6);
    let setup = Setup { traced: true, ..Setup::plain() };
    let mut cluster = Cluster::with(35, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(horizon(&script));
    let traces = cluster.traces();
    // The Front_End, the Coordinator and two Workers.
    assert_eq!(traces.len(), 4);
    let mut sent = std::collections::BTreeSet::new();
    let mut received = Vec::new();
    for (path, trace) in &traces {
        let records = dp_formats::trace::Record::decode_all(trace, 1 << 24).unwrap();
        assert!(records.len() > 20, "{}: {} records", path.display(), records.len());
        assert!(records.iter().map(|r| r.seq).eq(1..=records.len() as u64), "{}", path.display());
        for record in records {
            sent.extend(record.sent.into_iter().map(|m| (record.component.clone(), m.connection, m.id, m.kind, m.about)));
            received.extend(record.received.map(|m| (record.component, m)));
        }
        assert!(!path.exists());
    }
    assert!(received.len() > 100, "{} messages", received.len());
    for (component, m) in received {
        let by_another = sent
            .iter()
            .any(|(from, c, id, kind, about)| {
                *from != component && (c, *id, kind, about) == (&m.connection, m.id, &m.kind, &m.about)
            });
        assert!(by_another, "{component} received {m:?}, which nobody sent");
    }
}

/// The final write of the proof files goes through the file store: a
/// proof file of the simulated machine gets its labels there.
// P-ID: P7.2.6
#[test]
fn a_proof_file_is_rewritten_in_the_file_store() {
    use dp_formats::{hash::Hash, proofjson::DpEntry};
    use dp_frontend::proofs::{self, GoalLabel};
    use dp_shell::store::Files;
    use dp_testkit::sim::{SimEnv, World};
    let world = World::new(1, Faults::none());
    let mut env = SimEnv::new(&world, dp_sim::FRONT_END);
    let entry = |label: &str| DpEntry {
        label: label.into(),
        replay: vec![],
        imports_hash: Hash([0; 32]),
        certificate: None,
        conflict: vec![],
        invalid: vec![],
    };
    let goals = [GoalLabel {
        theory: "T".into(),
        name: "A".into(),
        steps: vec![],
        entry: entry("proved-standalone"),
        proof: true,
    }];
    let path = proofs::proof_file(std::path::Path::new("/project"), "sim.mlw");
    // No file: why3find wrote none, and none is made.
    let report = proofs::rewrite(&mut env, &path, Hash([7; 32]), &goals, &entry("unresolved")).unwrap();
    assert_eq!(report, proofs::Report::default());
    assert!(world.borrow().files.is_empty());
    let file = br#"{ "profile": [], "proofs": { "T": { "A": { "prover": "z3", "time": 0.5 }, "B": null } } }"#;
    env.write_file(&path, file).unwrap();
    let report = proofs::rewrite(&mut env, &path, Hash([7; 32]), &goals, &entry("unresolved")).unwrap();
    assert_eq!(report.labels.get("proved-standalone"), Some(&1));
    let written = String::from_utf8(env.read_file(&path).unwrap()).unwrap();
    assert!(written.contains("dp-lock") && written.contains("\"dp\""), "{written}");
    assert!(!path.exists());
}

// P-ID: P5.3.4, P7.1.3
//
// The checker runs and says no: every producer, on the Workers and at
// home, prints a well-formed proof of another problem. The certificate is
// in the supported fragment, so it reaches the checker, which does not
// accept it; nothing is certified and no call is answered as proved.
// (No test had a checker that rejects inside a Session before 2026-11-26:
// the mutation run of that day showed that `accepted` could be ignored
// there without a test noticing.)
#[test]
fn a_certificate_that_the_checker_rejects_certifies_nothing() {
    let script = mixed();
    let mut cluster = Cluster::with(36, Faults::none(), 2, 0, script.clone(), certifying(&script));
    for node in [dp_sim::FRONT_END, WORKERS, WORKERS + 1] {
        cluster.world.borrow_mut().wrong_proofs.insert(node);
    }
    cluster.run_until(2 * horizon(&script));
    assert!(script.iter().any(|call| truth(call) == Reply::Valid), "the script has a provable call");
    for rid in 0..script.len() {
        assert!(cluster.answer(rid).is_some_and(|(reply, _)| reply != Reply::Valid), "call {rid}");
    }
    let labels = cluster.front_end.labels();
    for g in &labels["sim.mlw"] {
        assert!(!g.proof && g.entry.label != "certified", "{}: {}", g.name, g.entry.label);
    }
    // The checker did run, on the wrong proof, on the Front_End's machine.
    let wrong = dp_testkit::sim::scripted_proof(b"another problem");
    let world = cluster.world.borrow();
    let checked = world.started.iter().filter(|(node, _, input)| *node == dp_sim::FRONT_END && *input == wrong).count();
    assert!(checked >= 1, "the checker never ran on the certificate");
    // With honest producers the same Session certifies (the control).
    drop(world);
    let mut honest = Cluster::with(36, Faults::none(), 2, 0, script.clone(), certifying(&script));
    honest.run_until(2 * horizon(&script));
    assert_eq!(label_of(&honest, "G0"), "certified");
}

// P-ID: P5.3.1, P7.8.5
//
// The checker accepts with steps that it took on trust (it ends normally
// and says `incomplete`): by the outcome-to-label table of the
// TCB_Document that is checked-incomplete, which is no proof. Nothing is
// certified and no call is answered as proved. The certificate is stored,
// as every accepted one (R5.4 criterion 1), but no entry names it.
#[test]
fn a_certificate_that_the_checker_accepts_on_trust_is_checked_incomplete() {
    let script = mixed();
    let mut cluster = Cluster::with(36, Faults::none(), 2, 0, script.clone(), certifying(&script));
    cluster.world.borrow_mut().trusting_checkers.insert(dp_sim::FRONT_END);
    cluster.run_until(2 * horizon(&script));
    assert!(script.iter().any(|call| truth(call) == Reply::Valid), "the script has a provable call");
    for rid in 0..script.len() {
        assert!(cluster.answer(rid).is_some_and(|(reply, _)| reply != Reply::Valid), "call {rid}");
    }
    let labels = cluster.front_end.labels();
    for g in &labels["sim.mlw"] {
        assert!(!g.proof && g.entry.label != "certified", "{}: {}", g.name, g.entry.label);
    }
    assert_eq!(label_of(&cluster, "G0"), "checked-incomplete");
    assert!(labels["sim.mlw"].iter().all(|g| g.entry.certificate.is_none()));
    let store = cluster.dir.join(".dp-certs");
    let world = cluster.world.borrow();
    let proofs = world.files.keys().filter(|(_, path)| path.starts_with(&store) && path.ends_with("proof")).count();
    assert!(proofs > 0, "the accepted certificates are stored");
    // It is not offered to later Sessions as the certificate of the Goal.
    assert!(!world.files.keys().any(|(_, path)| path.starts_with(store.join("by-task"))));
    // With a checker that accepts outright, the same Session certifies
    // (the control is in the test above).
}

// P-ID: P7.10.3
//
// The record file of a Session is raw data of the evaluation: JSON Lines
// in canonical JSON (RFC 8785, design decision D-7; R7.10 criterion 3).
// Every line is the canonical form of an object with the members of a
// record, and the calls that were answered by a run are all there.
#[test]
fn the_record_file_is_canonical_json_lines() {
    use dp_formats::cjson::{self, Json};
    let script = steady(6);
    let mut cluster = Cluster::with(41, Faults::none(), 2, 0, script.clone(), Setup::plain());
    cluster.run_until(horizon(&script));
    let file = cluster.file(dp_sim::FRONT_END, cluster.dir.join(dp_sim::RECORD)).expect("the Session wrote records");
    let records = cjson::parse_lines(&file, 1 << 20).unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&file)));
    assert!(records.len() >= script.len(), "{} records of {} calls", records.len(), script.len());
    for record in &records {
        let Json::Object(members) = record else { panic!("{record:?} is no object") };
        let names: Vec<&str> = members.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(
            names,
            ["file", "goal", "label", "limit_us", "path", "prover", "seed", "step", "task_hash", "theory", "time_us", "where"]
        );
        assert_eq!(record.get("file").and_then(Json::as_str), Some("sim.mlw"));
        assert!(record.get("limit_us").and_then(Json::as_uint).is_some_and(|limit| limit > 0), "{record:?}");
        assert!(record.get("time_us").and_then(Json::as_uint).is_some(), "{record:?}");
        assert_eq!(record.get("task_hash").and_then(Json::as_str).map(str::len), Some(64));
    }
    // What Python's reader of the evaluation scripts takes is the same
    // text: the records are JSON, one on a line.
    assert_eq!(file.iter().filter(|b| **b == b'\n').count(), records.len());
}

// P-ID: P1.6.9
//
// R1.6 criterion 6, with the real shells: under the fallback `unresolved`
// a Front_End that loses its Cluster answers what the Cluster owed it and
// runs nothing itself; under `local`, the same Session proves at home.
#[test]
fn the_fallback_unresolved_runs_nothing_at_home() {
    let script = steady(6);
    for unresolved in [true, false] {
        let setup = Setup { fallback_unresolved: unresolved, ..Setup::plain() };
        let mut cluster = Cluster::with(40, Faults::none(), 1, 0, script.clone(), setup);
        // The Coordinator is gone before the first call is made.
        cluster.crash(COORDINATOR, true);
        cluster.run_until(horizon(&script) + 3 * SILENCE);
        for (rid, call) in script.iter().enumerate() {
            let reply = cluster.answer(rid).unwrap_or_else(|| panic!("call {rid} has no answer")).0;
            if unresolved {
                assert!(reply != Reply::Valid, "call {rid}: {reply:?}");
            } else {
                assert_eq!(reply, truth(call), "call {rid}");
            }
        }
        assert_eq!(cluster.local_runs() == 0, unresolved, "{} local runs", cluster.local_runs());
        assert_eq!(cluster.front_end.labels()["sim.mlw"].iter().any(|g| g.proof), !unresolved);
        // The same when the Coordinator is not there as a Session starts
        // (R1.1 criterion 5): the new Session cannot connect.
        cluster.crash_front_end(true);
        cluster.restart_front_end();
        let before = cluster.local_runs();
        cluster.run_until(2 * (horizon(&script) + 3 * SILENCE));
        for rid in 0..script.len() {
            let reply = cluster.answer(rid).unwrap_or_else(|| panic!("call {rid} has no answer in the second Session")).0;
            assert_eq!(reply != Reply::Valid, unresolved, "second Session, call {rid}: {reply:?}");
        }
        assert_eq!(cluster.local_runs() == before, unresolved);
    }
}

// P-ID: P1.2.6
//
// R1.2 criterion 6: no run of the first pass gets more time than the
// Local_Fast_Pass budget, whatever limit why3find asks for; without a
// budget the call has the limit that it asked for.
#[test]
fn the_fast_pass_budget_is_the_limit_of_the_first_pass() {
    // A proof that takes 30 ms, asked for with a limit of 100 ms.
    let script = numbered(vec![call(0, "unsat 30000", 100_000)]);
    for (budget, expected) in [(Some(20_000), Reply::Timeout), (Some(50_000), Reply::Valid), (None, Reply::Valid)] {
        // The first pass on the Cluster: the Job carries the budget too.
        let setup = Setup { first_pass_on_cluster: true, fast_budget: budget, ..Setup::plain() };
        let mut cluster = Cluster::with(41, Faults::none(), 1, 0, script.clone(), setup);
        cluster.run_until(horizon(&script));
        let (reply, at) = cluster.answer(0).unwrap();
        assert_eq!(reply, expected, "budget {budget:?}");
        if budget == Some(20_000) {
            // Answered when the budget was spent, not when the limit was.
            assert!(at < 60_000, "answered at {at}");
        }
    }
}

// R1.6 criterion 18: the heartbeat period and the largest delay of a
// message in this fault model together are below every silence limit that
// the simulated Cluster uses (the Coordinator's for Workers and for
// Front_Ends, and the Front_End's and the Workers' for the Coordinator,
// which are one value here).
#[test]
fn the_heartbeat_margin_of_the_simulated_cluster_holds() {
    use dp_testkit::gen::fault_schedule::MAX_DELAY;
    assert!(dp_sim::BEAT + MAX_DELAY < SILENCE, "{} + {MAX_DELAY} < {SILENCE}", dp_sim::BEAT);
    // And it is a configuration that the programs accept: two heartbeats
    // fit into the silence limit.
    assert!(2 * dp_sim::BEAT <= SILENCE);
}

// P-ID: P1.6.7
//
// R1.6 criterion 9: the Front_End notices that the Coordinator is
// gone, connects again when it is back, learns that it is another start of
// the Coordinator, and submits the Jobs that it still needs once more.
#[test]
fn a_front_end_joins_a_restarted_coordinator_again() {
    let script = numbered(vec![call(0, "unsat 150000", 400_000), call(500_000, "unsat 20000", 100_000)]);
    let mut cluster = Cluster::new(60, Faults::none(), 1, 0, script.clone(), 1);
    cluster.run_until(40_000);
    assert_eq!(cluster.front_end.incarnation(), Some(1));
    cluster.crash(COORDINATOR, true);
    cluster.run_until(60_000);
    cluster.start_coordinator();
    cluster.run_until(60_000 + SILENCE);
    assert_eq!(cluster.front_end.incarnation(), Some(2));
    assert!(cluster.front_end.state().cluster);
    assert_eq!(cluster.coordinator.as_ref().unwrap().state().front_ends.len(), 1);
    cluster.run_until(horizon(&script));
    for rid in 0..script.len() {
        assert_eq!(cluster.answer(rid).unwrap().0, Reply::Valid, "call {rid}");
    }
    // The call that comes after the restart runs on the Cluster.
    assert_eq!(*cluster.runners().last().unwrap(), WORKERS);
    assert_eq!(cluster.coordinator.as_ref().unwrap().held(), 0);
}

// P-ID: P1.5.8
//
// R1.5 criteria 9 and 17: the per-Goal time limit. The call would have its
// answer long after it; at the limit it is answered, as unresolved because nothing
// is known, and its Job is cancelled.
#[test]
fn a_goal_is_answered_at_its_time_limit() {
    let script = numbered(vec![call(0, "hang", 2_000_000), call(1_000, "unsat 20000", 100_000)]);
    let setup = Setup { goal_limit: 300_000, ..Setup::plain() };
    let mut cluster = Cluster::with(61, Faults::none(), 2, 0, script.clone(), setup);
    cluster.run_until(290_000);
    assert!(cluster.answer(0).is_none());
    cluster.run_until(350_000);
    let (reply, at) = cluster.answer(0).expect("an answer at the limit");
    assert_eq!(reply, Reply::Unknown);
    assert!((300_000..350_000).contains(&at), "answered at {at}");
    assert_eq!(cluster.answer(1).unwrap().0, Reply::Valid);
    assert!(cluster.workers.values().all(|w| w.state().running.is_none()));
}

// P-ID: P1.1.10
//
// R1.1 criterion 10: the Jobs name the Printed_Goal by its Task_Hash, and
// the Coordinator holds it once for all the Jobs that name it, for as long
// as one of them is held.
#[test]
fn the_coordinator_holds_a_printed_goal_once_and_not_longer_than_its_jobs() {
    let script = vec![call(0, "unknown 100000", 400_000)];
    let mut cluster = Cluster::new(62, Faults::none(), 1, 0, script.clone(), 3);
    cluster.run_until(50_000);
    let coordinator = cluster.coordinator.as_ref().unwrap();
    assert_eq!((coordinator.held(), coordinator.blobs()), (3, 1));
    cluster.run_until(horizon(&script));
    assert_eq!(cluster.answer(0).unwrap().0, Reply::Unknown);
    let coordinator = cluster.coordinator.as_ref().unwrap();
    assert_eq!((coordinator.held(), coordinator.blobs()), (0, 0));
}

/// A Printed_Goal that the network lost is asked for again: with every
/// fourth message lost, calls are still answered by runs on Workers.
// P-ID: P1.1.10
#[test]
fn a_lost_printed_goal_is_asked_for_again() {
    let faults = Faults { loss: 250_000, duplicate: 0, min_delay: 50, max_delay: 1_000 };
    let mut on_workers = 0;
    for seed in 0..10 {
        let script = steady(4);
        let mut cluster = Cluster::new(seed, faults.clone(), 2, 0, script.clone(), 1);
        cluster.run_until(horizon(&script));
        for (rid, call) in script.iter().enumerate() {
            let reply = cluster.answer(rid).unwrap_or_else(|| panic!("seed {seed}: call {rid} has no answer")).0;
            assert!(reply == truth(call) || ended_by_faults(reply), "seed {seed}: call {rid}: {reply:?}");
        }
        on_workers += cluster.runners().iter().filter(|node| **node >= WORKERS).count();
    }
    assert!(on_workers >= 20, "{on_workers} runs on Workers");
}

// P-ID: P1.7.1, P1.7.6
//
// R1.7 criteria 1, 4 and 7: a newer registry replaces the one in use, at
// the Coordinator and at the Front_End, and the connections of Workers
// that it does not list end. An older one, or one that another key signed,
// changes nothing, and a Coordinator that starts again has the newest.
#[test]
fn a_newer_registry_replaces_the_one_in_use() {
    let script = numbered((0..3).map(|i| call(200_000 * (i + 1), "unsat 30000", 100_000)).collect());
    let mut cluster = Cluster::new(63, Faults::none(), 2, 0, script.clone(), 1);
    cluster.run_until(20_000);
    let only = |version, node: u32| Registry { version, workers: vec![(format!("w{node}"), credential(node))] };
    let stranger = ed25519_dalek::SigningKey::from_bytes(&[9; 32]);
    assert!(!cluster.publish(&only(2, WORKERS + 1), &stranger));
    assert!(!cluster.publish(&only(1, WORKERS + 1), &operator_key()));
    assert_eq!(cluster.status().unwrap().workers.len(), 2);
    assert!(cluster.publish(&only(2, WORKERS + 1), &operator_key()));
    assert_eq!(cluster.front_end.registry(), Some(2));
    let names = |cluster: &mut Cluster| -> (Option<u64>, Vec<(String, bool)>) {
        let report = cluster.status().expect("a status report");
        (report.registry, report.workers.into_iter().map(|w| (w.worker, w.connected)).collect())
    };
    assert_eq!(names(&mut cluster), (Some(2), vec![("w11".to_string(), true)]));
    // The operator starts the Coordinator again with the old file: what it
    // kept is newer.
    cluster.crash(COORDINATOR, true);
    cluster.run_until(80_000);
    cluster.start_coordinator();
    cluster.run_until(80_000 + SILENCE);
    assert_eq!(names(&mut cluster), (Some(2), vec![("w11".to_string(), true)]));
    cluster.run_until(horizon(&script));
    for rid in 0..script.len() {
        assert_eq!(cluster.answer(rid).unwrap().0, Reply::Valid, "call {rid}");
    }
    // Only the Worker that the new registry lists ran them.
    assert!(cluster.runners().iter().all(|node| *node == WORKERS + 1), "{:?}", cluster.runners());
}
