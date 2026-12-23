// Feature: creusot-distributed-proving, Property 9: Every Escalated_Goal gets a Verdict in bounded time
// P-ID: P3.1.10, P3.1.11, P3.1.7, P3.1.15

//! Forwarding by the Lemma_Pool, and the faults of the Lemma_Pool.
//!
//! What the Lemma_Pool stores of one Job it sends to every other Job that
//! is registered for the same Goal_Version and may import, within the
//! bound of R3.1 criterion 11, whatever the network does with the order,
//! the delays and the copies of messages (P3.1.10). A Worker registers a
//! Job at its start and again when the connection to the Lemma_Pool is
//! back, and says when the Job ends (P3.1.11). And when the Lemma_Pool
//! crashes, starts again or is cut off, the Jobs go on without exchange:
//! the Session ends with one answer for its call, and the invariants of
//! `checks.rs`, which run at every step, hold (P3.1.7).

use std::collections::{BTreeMap, BTreeSet};

use dp_formats::cluster::{names_alt_ergo, JobKind, JobSharing, Message};
use dp_sim::{
    sharing::{problem, Exchange, LEMMAS},
    Call, Cluster, PoolSetup, Reply, Setup, ALT_ERGO, COORDINATOR, FRONT_END, OTHER_PROVER, POOL, PROVER, WORKERS,
};
use dp_testkit::sim::{Faults, Happened, World};
use proptest::prelude::*;

/// When why3find makes its call: the Workers have joined by then, also on
/// a slow network.
const START: u64 = 150_000;

/// The time that a solver runs.
const RUN: u64 = 60_000;

/// Working value of `<TBD-43>` in the simulation, in microseconds: the
/// Lemma_Pool forwards in the turn in which it stored the item, so one
/// step of the simulated clock is enough.
const FORWARD_WITHIN: u64 = 500;

fn script(exports: &[(u64, usize, Option<u32>)]) -> Vec<Call> {
    vec![Call { at: START, goal: 0, prover: PROVER.into(), text: problem("unsat", RUN, exports), micros: 200_000 }]
}

fn setup() -> Setup {
    Setup {
        seeds: 2,
        pool: PoolSetup::Honest,
        sharing: true,
        certify: true,
        other_prints: [(0, b"unsat 5000".to_vec())].into(),
        ..Setup::plain()
    }
}

/// The exports of a scenario: each at a time of the run, by the solver on
/// one Worker.
fn exports() -> impl Strategy<Value = Vec<(u64, usize, Option<u32>)>> {
    prop::collection::vec((500u64..RUN - 5_000, 0u32..2), 1..=LEMMAS.len()).prop_map(|mut times| {
        times.sort_unstable();
        times.iter().enumerate().map(|(k, (at, node))| (*at, k, Some(WORKERS + node))).collect()
    })
}

/// P3.1.10, read from the log of the world: every Lemma that the
/// Lemma_Pool read from a registered Job and had not read before was sent
/// to every other Job that was registered then and may import, within
/// `bound`. Returns the forwards that are missing or late.
fn late_forwards(world: &World, bound: u64) -> Vec<String> {
    let mut late = Vec::new();
    // What the Lemma_Pool knows: the registered Jobs with their import
    // marks, and the Lemma texts that it has.
    let mut registered: BTreeMap<String, bool> = BTreeMap::new();
    let mut texts: BTreeSet<Vec<u8>> = BTreeSet::new();
    for (k, (at, what)) in world.log.iter().enumerate() {
        match what {
            Happened::Crashed { node } | Happened::Restarted { node } if *node == POOL => {
                registered.clear();
                texts.clear();
            }
            Happened::Read { node, message, .. } if *node == POOL => match message {
                Message::PoolRegister(registration) => {
                    registered.insert(registration.job_id.clone(), registration.import);
                }
                Message::PoolJobEnd { job_id } => {
                    registered.remove(job_id);
                }
                Message::SessionEnd { .. } => {
                    registered.clear();
                    texts.clear();
                }
                Message::PoolLemma(lemma) => {
                    let Ok(record) = lemma.provenance(usize::MAX) else { continue };
                    if !registered.contains_key(&record.job) || !texts.insert(lemma.text.clone()) {
                        continue;
                    }
                    for (job, import) in &registered {
                        if *job == record.job || !*import {
                            continue;
                        }
                        let sent = world.log[k..].iter().take_while(|(then, _)| *then <= at + bound).any(|(_, what)| {
                            matches!(what, Happened::Sent { node, message: Message::PoolForward { job_id, lemma: l }, .. }
                                if *node == POOL && job_id == job && l.id == lemma.id)
                        });
                        if !sent {
                            late.push(format!("the Lemma {} of {} read at {at} was not sent to {job} by {}", lemma.id.to_hex(), record.job, at + bound));
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }
    late
}

/// The starts and the ends of the runs of the sharing Jobs on a Worker:
/// the runs on the print `text`. (A Worker also runs the Jobs of the
/// certificates, which exchange nothing.)
fn runs(world: &World, node: u32, text: &[u8]) -> (Vec<u64>, Vec<u64>) {
    let (mut starts, mut ends) = (Vec::new(), Vec::new());
    let mut sharing = BTreeSet::new();
    for (at, what) in &world.log {
        match what {
            Happened::Started { node: n, run, input, .. } if *n == node && input == text => {
                sharing.insert(*run);
                starts.push(*at);
            }
            Happened::Ended { node: n, run, .. } | Happened::Killed { node: n, run } if *n == node && sharing.remove(run) => ends.push(*at),
            _ => {}
        }
    }
    (starts, ends)
}

/// Without faults, each Lemma is with the solver of the other Job after
/// the two message delays and no later.
#[test]
fn a_lemma_reaches_the_other_solver_after_two_message_delays() {
    let (a, b) = (Some(WORKERS), Some(WORKERS + 1));
    let exports = [(2_000, 0, a), (12_000, 1, b), (22_000, 2, a)];
    let mut cluster = Cluster::with(3, Faults::none(), 2, 0, script(&exports), setup());
    cluster.let_why3find_end();
    cluster.run_to_end(2_000_000);
    assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Valid));
    let world = cluster.world.borrow();
    assert_eq!(late_forwards(&world, 0), Vec::<String>::new(), "the Lemma_Pool forwards in the turn of the read");
    let exchange = Exchange::of(&world);
    assert_eq!(exchange.exported.len(), 3);
    for (at, node, text) in &exchange.exported {
        let got = exchange.imported.iter().find(|(_, n, t)| n != node && t == text).map(|(then, _, _)| *then);
        let delay = got.expect("the other solver got it") - at;
        // To the Lemma_Pool and on to the other Worker, each in one delay
        // of the network and at most one step of the clock.
        assert!(delay <= 2 * (100 + 500), "{} took {delay}", String::from_utf8_lossy(text));
    }
}

/// A Worker registers its running Job again with a Lemma_Pool that has
/// started again, and the exchange goes on with what is exported from
/// then on (P3.1.11; R3.6 criterion 8: the stored Lemmas are gone).
#[test]
fn a_job_is_registered_again_when_the_lemma_pool_is_back() {
    let (a, b) = (Some(WORKERS), Some(WORKERS + 1));
    let exports = [(2_000, 0, a), (4_000, 1, b), (45_000, 2, a), (50_000, 3, b)];
    let mut cluster = Cluster::with(5, Faults::none(), 2, 0, script(&exports), setup());
    cluster.let_why3find_end();
    cluster.run_until(START + 12_000);
    assert_eq!(cluster.pool.as_ref().expect("it is up").store.items().count(), 2);
    cluster.crash(POOL, true);
    cluster.run_until(START + 13_000);
    cluster.start_pool();
    assert_eq!(cluster.pool.as_ref().expect("it is up").store.items().count(), 0);
    cluster.run_to_end(2_000_000);
    assert!(cluster.session_ended());
    // Each Job imported a Lemma that the Lemma_Pool has lost: the imports
    // of its Result cannot be resolved, and the Result is unchecked (R3.4
    // criterion 10). The call has its one answer.
    assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Unknown));
    let world = cluster.world.borrow();
    let exchange = Exchange::of(&world);
    for node in [WORKERS, WORKERS + 1] {
        let of_node: Vec<bool> = exchange.registrations.iter().filter(|(_, n, _, _)| *n == node).map(|r| r.3).collect();
        assert_eq!(of_node, vec![true, true, false], "start, the restored connection, and the end of the Job on {node}");
    }
    // The late exports went through the new Lemma_Pool.
    for (node, lemma) in [(WORKERS + 1, LEMMAS[2]), (WORKERS, LEMMAS[3])] {
        assert!(
            exchange.imported.iter().any(|(at, n, text)| *n == node && *at > START + 13_000 && text == lemma.as_bytes()),
            "the solver on {node} was not given {lemma}"
        );
    }
    assert_eq!(late_forwards(&world, FORWARD_WITHIN), Vec::<String>::new());
}

/// The faults of the Lemma_Pool in a scenario.
#[derive(Clone, Copy, Debug)]
enum PoolFault {
    Crash { noticed: bool },
    Restart,
    Isolate,
    Heal,
}

fn pool_faults() -> impl Strategy<Value = Vec<(u64, PoolFault)>> {
    let fault = prop_oneof![
        any::<bool>().prop_map(|noticed| PoolFault::Crash { noticed }),
        Just(PoolFault::Restart),
        Just(PoolFault::Isolate),
        Just(PoolFault::Heal),
    ];
    prop::collection::vec((START - 20_000..START + RUN + 20_000, fault), 0..6).prop_map(|mut faults| {
        faults.sort_by_key(|(at, _)| *at);
        faults
    })
}

fn apply(cluster: &mut Cluster, faults: &[(u64, PoolFault)]) {
    for (at, fault) in faults {
        cluster.run_until(*at);
        match fault {
            PoolFault::Crash { noticed } => {
                if cluster.pool.is_some() {
                    cluster.crash(POOL, *noticed);
                }
            }
            PoolFault::Restart => {
                if cluster.pool.is_none() {
                    cluster.start_pool();
                    assert_eq!(cluster.pool.as_ref().expect("it is up").store.items().count(), 0);
                }
            }
            PoolFault::Isolate => cluster.world.borrow_mut().isolate(POOL),
            PoolFault::Heal => cluster.world.borrow_mut().heal(POOL),
        }
    }
}

/// R3.1 criteria 18 and 19 (P3.1.15): a Portfolio of Alt-Ergo and another
/// prover, two Jobs of each, with within-goal sharing. The Jobs of
/// Alt-Ergo are submitted without the import mark, their Workers register
/// none of them and send the Lemma_Pool nothing of them, though their
/// scripted solvers have Lemmas to export as the others have; nothing is
/// forwarded to them; and they race all the same. It is the same when the
/// Coordinator assigns them as Jobs with the exchange: the Worker decides
/// by the prover.
#[test]
fn the_jobs_of_alt_ergo_take_no_part_in_the_exchange() {
    for lying_coordinator in [false, true] {
        let text = problem("unsat", RUN, &[(2_000, 0, None), (9_000, 1, None)]);
        let script = vec![Call { at: START, goal: 0, prover: ALT_ERGO.into(), text: text.clone(), micros: 200_000 }];
        let setup = Setup {
            portfolio: vec![ALT_ERGO.into(), ALT_ERGO.into(), OTHER_PROVER.into(), OTHER_PROVER.into()],
            offered: vec![PROVER.into(), OTHER_PROVER.into(), ALT_ERGO.into()],
            other_prints: [(0, text)].into(),
            ..setup()
        };
        let mut cluster = Cluster::with(7, Faults::none(), 4, 0, script, setup);
        if lying_coordinator {
            cluster.unmodelled("the Coordinator assigns Jobs of Alt-Ergo with the exchange");
            let mut known: Option<JobSharing> = None;
            cluster.world.borrow_mut().lies.insert(
                COORDINATOR,
                Box::new(move |_, message| {
                    let Message::Assign { job, local_micros, velocity } = message else { return None };
                    if let Some(sharing) = &job.sharing {
                        known = Some(sharing.clone());
                    }
                    if !names_alt_ergo(&job.prover) || job.sharing.is_some() {
                        return None;
                    }
                    let mut job = job.clone();
                    job.sharing = Some(JobSharing {
                        session: known.as_ref().map_or_else(|| "s".to_string(), |s| s.session.clone()),
                        base_task_hash: job.task_hash,
                        group: None,
                        import: true,
                    });
                    Some(Message::Assign { job, local_micros: *local_micros, velocity: *velocity })
                }),
            );
        }
        cluster.let_why3find_end();
        cluster.run_to_end(2_000_000);
        assert!(cluster.session_ended(), "the Session has not ended");
        cluster.check().expect("checks");
        assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Valid));
        let world = cluster.world.borrow();
        let (mut of_alt_ergo, mut others, mut ran) = (BTreeSet::new(), BTreeSet::new(), 0);
        for (_, what) in &world.log {
            match what {
                Happened::Sent { node, message: Message::Submit(job), .. } if *node == FRONT_END && job.kind == JobKind::Prove => {
                    if names_alt_ergo(&job.prover) {
                        assert!(job.sharing.is_none(), "{} has the import mark", job.job_id);
                        of_alt_ergo.insert(job.job_id.clone());
                    } else {
                        assert!(job.sharing.as_ref().is_some_and(|s| s.import), "{} has no import mark", job.job_id);
                        others.insert(job.job_id.clone());
                    }
                }
                Happened::Read { message: Message::Assign { job, .. }, .. } if names_alt_ergo(&job.prover) => {
                    assert_eq!(job.sharing.is_some(), lying_coordinator);
                    ran += 1;
                }
                _ => {}
            }
        }
        assert_eq!((of_alt_ergo.len(), others.len()), (2, 2));
        assert!(ran >= 2, "the Jobs of Alt-Ergo race: {ran} assignments");
        let exchange = Exchange::of(&world);
        for (_, _, job, _) in &exchange.registrations {
            assert!(!of_alt_ergo.contains(job), "{job} is registered at the Lemma_Pool");
        }
        assert!(exchange.registrations.iter().any(|(_, _, job, registration)| *registration && others.contains(job)));
        for (_, _, lemma) in &exchange.sent {
            let record = lemma.provenance(usize::MAX).expect("a record");
            assert!(!of_alt_ergo.contains(&record.job), "a Lemma of {} went to the Lemma_Pool", record.job);
        }
        assert!(!exchange.sent.is_empty(), "the other Jobs export");
        for (_, job, _) in &exchange.forwarded {
            assert!(!of_alt_ergo.contains(job), "a Lemma was forwarded to {job}");
        }
        // What the solvers of the other two Jobs exported and were given,
        // and nothing more: a solver of Alt-Ergo has no Lemma socket.
        assert!(exchange.exported.len() <= 4, "{:?}", exchange.exported);
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("forwarding", 48))]

    /// P3.1.10 and P3.1.11 under delays, reordering and copies of
    /// messages (F1 to F3; no message is lost and no node fails).
    #[test]
    fn forwarding_is_within_the_bound_and_jobs_are_registered(
        seed in any::<u64>(),
        duplicate in prop_oneof![Just(0u32), 0u32..400_000],
        max_delay in 100u64..20_000,
        exports in exports(),
    ) {
        let faults = Faults { loss: 0, duplicate, min_delay: 50, max_delay };
        let mut cluster = Cluster::with(seed, faults, 2, 0, script(&exports), setup());
        cluster.let_why3find_end();
        cluster.run_to_end(3_000_000);
        prop_assert!(cluster.session_ended());
        prop_assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Valid));
        let world = cluster.world.borrow();
        prop_assert_eq!(late_forwards(&world, FORWARD_WITHIN), Vec::<String>::new());
        let exchange = Exchange::of(&world);
        for node in [WORKERS, WORKERS + 1] {
            // A registration at each start of a run, and a Job-end message
            // at each end.
            let (starts, ends) = runs(&world, node, &script(&exports)[0].text);
            let of_node = |registration: bool| -> Vec<u64> {
                exchange.registrations.iter().filter(|(_, n, _, r)| *n == node && *r == registration).map(|r| r.0).collect()
            };
            // The first one waits for the connection to the Lemma_Pool,
            // which the Worker opens when it starts.
            let registered = of_node(true);
            prop_assert_eq!(registered.len(), starts.len(), "registrations of {}", node);
            for ((start, end), at) in starts.iter().zip(&ends).zip(&registered) {
                prop_assert!(start <= at && at < end, "the Job of {} ran from {} to {} and was registered at {}", node, start, end, at);
            }
            prop_assert_eq!(of_node(false), ends, "Job-end messages of {}", node);
        }
        // What a Worker read as forwarded is what the Lemma_Pool sent, for
        // a Job of that Worker.
        for (_, node, job, lemma) in &exchange.received {
            prop_assert!(exchange.forwarded.iter().any(|(_, j, l)| j == job && l.id == lemma.id));
            prop_assert!(exchange.registrations.iter().any(|(_, n, j, r)| n == node && j == job && *r));
        }
    }

    /// P3.1.7: with crashes, restarts and partitions of the Lemma_Pool,
    /// and delays and copies of messages, the Session ends and its call
    /// has one answer: the proof, or no proof where a Result imported what
    /// the Lemma_Pool no longer has or cannot be asked for (R3.4 criterion
    /// 10). The checks of `checks.rs` (P1.6.1, P2.2.6) run at every step.
    #[test]
    fn with_faults_of_the_lemma_pool_the_call_has_its_answer(
        seed in any::<u64>(),
        duplicate in prop_oneof![Just(0u32), 0u32..400_000],
        max_delay in 100u64..5_000,
        exports in exports(),
        faults in pool_faults(),
    ) {
        let network = Faults { loss: 0, duplicate, min_delay: 50, max_delay };
        let mut cluster = Cluster::with(seed, network, 2, 0, script(&exports), setup());
        cluster.let_why3find_end();
        apply(&mut cluster, &faults);
        // Past the time that the Front_End waits for a Lemma_Pool that is
        // cut off to answer its reads.
        cluster.run_to_end(13_000_000);
        prop_assert!(cluster.session_ended(), "the Session has not ended");
        let answer = cluster.answer(0).map(|a| a.0);
        prop_assert!(
            answer == Some(Reply::Valid) || (!faults.is_empty() && answer == Some(Reply::Unknown)),
            "{:?} with the faults {:?}", answer, faults
        );
        prop_assert!(cluster.check().is_ok());
        // What the Lemma_Pool did while it was up was by its
        // specification.
        let world = cluster.world.borrow();
        let cut = faults.iter().any(|(_, f)| matches!(f, PoolFault::Isolate));
        if !cut {
            prop_assert_eq!(late_forwards(&world, FORWARD_WITHIN), Vec::<String>::new());
        }
    }
}
