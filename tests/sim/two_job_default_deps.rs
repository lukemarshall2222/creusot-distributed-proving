// Feature: creusot-distributed-proving, Property 21: The pending queue is bounded and drains
// P-ID: P3.1.14, P3.1.11, P3.1.8

//! Two Jobs of one Goal_Version on one print exchange Lemmas with the
//! default Dependency_Set (R3.2 criterion 2): the used Lemmas of a Lemma
//! are all that its Job got before it exported. Whatever the network does
//! with the order, the delays and the copies of messages, and however
//! often the Lemma_Pool starts again, neither Job rejects a Lemma for the
//! used-Lemma order: what a Lemma of the one Job used are exports of the
//! other, which has them from the moment it exported them. This holds for
//! Jobs that run once; a Job that the Coordinator assigns a second time
//! starts with nothing exported, and holds such a Lemma until it has
//! exported the used Lemmas again.
//!
//! The real shells of the Coordinator, the Workers, the Lemma_Pool and the
//! Front_End run here, with scripted solvers that write to their Lemma
//! sockets.

use dp_canon::{canonicalize, Input};
use dp_sim::{
    sharing::{problem, Exchange, LEMMAS},
    Call, Cluster, PoolSetup, Reply, Setup, POOL, PROVER, WORKERS,
};
use dp_testkit::sim::{Faults, Happened};
use proptest::prelude::*;

/// When why3find makes its call.
const START: u64 = 150_000;

/// One call whose race has two Jobs of the same prover on the same print.
/// Their solvers export at these times and answer at the end.
fn script(exports: &[(u64, usize, Option<u32>)]) -> Vec<Call> {
    // The call is made when the Workers have joined, also on a slow network.
    vec![Call { at: START, goal: 0, prover: PROVER.into(), text: problem("unsat", 60_000, exports), micros: 200_000 }]
}

/// Two Jobs for each call, the Lemma_Pool, the within-goal sharing option,
/// and certification: the Result of a Job that may import is no proof
/// before its certificate is checked (R3.1 criterion 5).
fn setup() -> Setup {
    Setup {
        seeds: 2,
        pool: PoolSetup::Honest,
        sharing: true,
        certify: true,
        // The print of the Goal for the proof producer, whose scripted
        // proof is of one line.
        other_prints: [(0, b"unsat 5000".to_vec())].into(),
        ..Setup::plain()
    }
}

/// The rejections for the used-Lemma order that the Workers logged, held
/// or not.
fn order_rejections(cluster: &Cluster) -> Vec<String> {
    cluster
        .workers
        .values()
        .flat_map(|w| w.exchange_log.iter())
        .filter(|line| line.contains("used-Lemma order") || line.contains("UsedLemmaOrder"))
        .cloned()
        .collect()
}

/// The solver runs that were started on a node.
fn runs(cluster: &Cluster, node: u32) -> usize {
    cluster.world.borrow().log.iter().filter(|(_, what)| matches!(what, Happened::Started { node: n, .. } if *n == node)).count()
}

#[test]
fn the_print_of_the_scenario_is_a_problem() {
    let print = problem("unsat", 1, &[(1, 0, None)]);
    let map = canonicalize(&Input { print: &print, partitions: &[], goal_path: "g0", driver_hash: b"d", pipeline_hash: b"" })
        .expect("the Canonicalizer reads the print");
    assert_eq!(map.vocabulary.len(), 3, "p, q and r");
    assert_eq!(map.assertions.len(), 3, "two hypotheses and the goal: {:?}", map.assertions);
}

/// Without faults: each Job gets every Lemma of the other, in the names of
/// its own print, and none of its own.
#[test]
fn two_jobs_exchange_their_lemmas() {
    // The solver on the one Worker exports the first and the third Lemma,
    // the one on the other the second and the fourth.
    let (a, b) = (Some(WORKERS), Some(WORKERS + 1));
    let exports = [(2_000, 0, a), (12_000, 1, b), (22_000, 2, a), (32_000, 3, b)];
    let mut cluster = Cluster::with(7, Faults::none(), 2, 0, script(&exports), setup());
    cluster.let_why3find_end();
    cluster.run_to_end(2_000_000);
    assert!(cluster.session_ended());
    assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Valid));
    let exchange = Exchange::of(&cluster.world.borrow());
    // Both Workers ran a Job, and each solver exported twice.
    assert_eq!(exchange.exported.len(), 4, "{:?}", exchange.exported);
    assert_eq!(exchange.stored.len(), 4, "every export passed the filters and reached the Lemma_Pool");
    // Each Lemma went to the other Job and to no other.
    assert_eq!(exchange.forwarded.len(), 4);
    for (node, lemmas) in [(WORKERS, [LEMMAS[1], LEMMAS[3]]), (WORKERS + 1, [LEMMAS[0], LEMMAS[2]])] {
        let got: Vec<String> =
            exchange.imported.iter().filter(|(_, n, _)| *n == node).map(|(_, _, text)| String::from_utf8_lossy(text).into_owned()).collect();
        assert_eq!(got, lemmas.to_vec(), "what the solver on {node} was given");
    }
    // The second Lemma of a Job used the first one of the other (R3.2
    // criterion 2): its record says so.
    let used: Vec<usize> = exchange
        .stored
        .iter()
        .map(|(_, m)| m.provenance(usize::MAX).expect("a record").used.len())
        .collect();
    assert_eq!(used, vec![0, 1, 1, 2], "the used Lemmas of the four exports, in the order of export");
    assert_eq!(order_rejections(&cluster), Vec::<String>::new());
    // P3.1.11: a registration at the start of each Job, and its end.
    for node in [WORKERS, WORKERS + 1] {
        let of_node: Vec<bool> = exchange.registrations.iter().filter(|(_, n, _, _)| *n == node).map(|r| r.3).collect();
        assert_eq!(of_node, vec![true, false], "registration and Job-end of {node}");
    }
    // The Session ended at the Lemma_Pool, which holds nothing of it.
    assert_eq!(exchange.session_ends.len(), 1);
    assert_eq!(cluster.pool.as_ref().expect("it is up").store.items().count(), 0);
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("two_job_default_deps", 48))]

    /// P3.1.14: under reordering, delays, copies and restarts of the
    /// Lemma_Pool, no Lemma is rejected for the used-Lemma order.
    #[test]
    fn no_lemma_is_rejected_for_the_used_lemma_order(
        seed in any::<u64>(),
        duplicate in prop_oneof![Just(0u32), 0u32..400_000],
        max_delay in 100u64..20_000,
        times in prop::collection::vec((500u64..50_000, prop::option::of(0u32..2)), 1..7),
        restarts in prop::collection::vec((START..START + 70_000, any::<bool>()), 0..3),
    ) {
        let mut times = times;
        times.sort_unstable();
        // Each export is of the solver on one Worker, or of both.
        let exports: Vec<(u64, usize, Option<u32>)> =
            times.iter().enumerate().map(|(k, (at, node))| (*at, k, node.map(|n| WORKERS + n))).collect();
        let faults = Faults { loss: 0, duplicate, min_delay: 50, max_delay };
        let mut cluster = Cluster::with(seed, faults, 2, 0, script(&exports), setup());
        cluster.let_why3find_end();
        let mut restarts = restarts;
        restarts.sort_unstable();
        let restarted = !restarts.is_empty();
        for (at, noticed) in restarts {
            cluster.run_until(at);
            cluster.crash(POOL, noticed);
            cluster.run_until(at + 300);
            cluster.start_pool();
        }
        // Long enough for the Front_End to give up the reads of a
        // Lemma_Pool that went away without a sign.
        cluster.run_to_end(13_000_000);
        prop_assert!(cluster.session_ended());
        // A Lemma_Pool that started again has lost its Lemmas: a Result
        // that imported one of them cannot have its imports resolved, and
        // is unchecked (R3.4 criterion 10).
        let answer = cluster.answer(0).map(|a| a.0);
        prop_assert!(answer == Some(Reply::Valid) || (restarted && answer == Some(Reply::Unknown)), "{:?}", answer);
        // P3.1.14 is about two Jobs that each run once. When the network
        // lets the Coordinator read a Worker's `Idle` before its Result,
        // the Job is assigned again, and the new run may get a Lemma whose
        // used Lemmas are exports of the run before: that Lemma is held
        // until the new run has exported them again (R3.1 criterion 16).
        let rerun: Vec<u32> = [WORKERS, WORKERS + 1].into_iter().filter(|node| runs(&cluster, *node) > 1).collect();
        for line in order_rejections(&cluster) {
            prop_assert!(
                rerun.iter().any(|node| cluster.workers[node].exchange_log.contains(&line)),
                "a Job that ran once has {:?}", line
            );
        }
        // What a solver got is a Lemma of the other Job, once (P3.1.8 with
        // criterion 8), in the names of its print.
        let exchange = Exchange::of(&cluster.world.borrow());
        // The import list of a Result names each Lemma once, and only
        // Lemmas that a Worker sent to the Lemma_Pool (R3.1 criterion 4).
        for (node, imports) in &exchange.results {
            let mut once = imports.clone();
            once.sort();
            once.dedup();
            prop_assert_eq!(once.len(), imports.len(), "a Result of {} lists a Lemma twice", node);
            for id in imports {
                prop_assert!(exchange.sent.iter().any(|(_, n, m)| n != node && m.id == *id), "a Result of {} lists a Lemma that no other Worker sent", node);
            }
        }
        for node in [WORKERS, WORKERS + 1] {
            let got: Vec<&Vec<u8>> = exchange.imported.iter().filter(|(_, n, _)| *n == node).map(|(_, _, text)| text).collect();
            for text in &got {
                prop_assert!(LEMMAS.iter().any(|l| l.as_bytes() == text.as_slice()), "the solver on {} got {:?}", node, String::from_utf8_lossy(text));
            }
            let own = exchange.exported.iter().filter(|(_, n, _)| *n == node).count();
            let other = exchange.exported.iter().filter(|(_, n, _)| *n != node).count();
            prop_assert!(got.len() <= other, "{} imports of {} exports of the other Job ({} of its own)", got.len(), other, own);

        }
    }
}
