// Feature: creusot-distributed-proving, Property 2: Only bound, authentic, submitted Results are accepted
// P-ID: P1.3.3, P1.3.9, P7.1.4 (an adversarial Coordinator gets no proof label for what is not proved)
// P-ID: P1.4.4, P1.5.7, P1.7.2

//! The real shells of the Front_End and of the Workers with an adversarial
//! Coordinator between them (`adversary.rs`), on the simulated network.
//!
//! Whatever the adversary does, a call is answered Valid only if the
//! solver's honest answer on the call's own Printed_Goal is a proof, and
//! no registry and no revocation that the operator did not sign is taken.

use std::collections::BTreeMap;

use dp_core::calibration;
use dp_formats::cache::{Entry, Origin};
use dp_sim::{truth, Call, Cluster, Reply, Setup, BEAT, FRONT_END, MARGIN, PROVER, SILENCE};
use proptest::prelude::*;

fn call(at: u64, goal: u64, text: &str, micros: u64) -> Call {
    Call { at, goal, prover: PROVER.into(), text: text.as_bytes().to_vec(), micros }
}

/// Calls of which about half are provable, so that a Result moved from
/// one Job to another, or a Job run on the goal of another, would often
/// give a proof where there is none.
fn script(extra: &[(u64, bool)]) -> Vec<Call> {
    let mut calls = vec![
        call(0, 0, "unsat 30000", 100_000),
        call(1_000, 1, "unknown 20000", 100_000),
        call(2_000, 2, "sat 10000", 100_000),
        call(3_000, 3, "unsat 5000", 100_000),
        call(4_000, 4, "unknown 8000", 100_000),
        call(40_000, 5, "unsat 12000", 100_000),
        call(41_000, 6, "hang", 50_000),
        call(42_000, 7, "unknown 3000", 100_000),
    ];
    for (i, (at, provable)) in extra.iter().enumerate() {
        let text = if *provable { format!("unsat {}", 4_000 + 1_000 * i) } else { format!("unknown {}", 4_000 + 1_000 * i) };
        calls.push(call(60_000 + at, 8 + i as u64, &text, 100_000));
    }
    calls
}

fn horizon(script: &[Call]) -> u64 {
    script.iter().map(|c| c.at + 4 * (3 * c.micros + MARGIN)).max().unwrap_or(0) + 3 * SILENCE
}

/// Runs a Session against the adversary and checks every reply. Returns
/// the number of calls answered Valid, the number of Results of Workers
/// that the Session stored, and what the adversary did.
fn run(seed: u64, script: &[Call], setup: Setup) -> (usize, usize, BTreeMap<&'static str, u64>) {
    let (limit, home) = (setup.goal_limit, setup.speeds.front_end);
    let mut cluster = Cluster::adversarial(seed, 2, script.to_vec(), setup);
    cluster.let_why3find_end();
    cluster.run_to_end(horizon(script));
    // P1.5.7: whatever it does, the Session ends, and each call has its
    // answer within the limit of its Goal.
    assert!(cluster.session_ended(), "seed {seed}: the Session has not ended");
    for (rid, call) in script.iter().enumerate() {
        let (_, at) = cluster.answer(rid).expect("the Session has ended");
        assert!(at <= call.at + limit.saturating_add(BEAT), "seed {seed}: call {rid} is answered at {at}");
    }
    let stored = limits_of_the_stored(&cluster, script, home);
    let mut proved = 0;
    for (rid, call) in script.iter().enumerate() {
        if let Some((reply, _)) = cluster.answer(rid) {
            assert!(
                reply != Reply::Valid || truth(call) == Reply::Valid,
                "seed {seed}: call {rid} ({:?}) was answered Valid",
                String::from_utf8_lossy(&call.text)
            );
            proved += usize::from(reply == Reply::Valid);
        }
    }
    // P1.3.9: no revocation without the operator's signature.
    assert!(cluster.front_end.revoked().is_empty(), "seed {seed}: {:?}", cluster.front_end.revoked());
    // Nor a registry: the one of the project's configuration is in use.
    assert_eq!(cluster.front_end.registry(), Some(1), "seed {seed}");
    let did = cluster.adversary.as_ref().unwrap().did.clone();
    (proved, stored, did)
}

/// P1.4.4: every Result in the Result_Cache ran with the limit of the call
/// on its Goal, scaled with the Calibration of the machine that ran it. The
/// adversary gave Workers Jobs with other limits, and what came back from
/// those is not there. Returns the number of entries of Workers.
fn limits_of_the_stored(cluster: &Cluster, script: &[Call], home: u64) -> usize {
    let world = cluster.world.borrow();
    let mut of_workers = 0;
    for ((node, path), bytes) in &world.files {
        let Ok(entry) = Entry::decode(bytes, 1 << 20) else { continue };
        assert_eq!(*node, FRONT_END);
        let reference = match &entry.origin {
            Origin::Worker(signed) => {
                of_workers += 1;
                assert_eq!((signed.fields.velocity, signed.fields.local_micros), (entry.velocity, entry.local_micros));
                signed.fields.reference_micros
            }
            Origin::Local { .. } => {
                assert_eq!(entry.velocity, home);
                entry.local_micros * 1_000_000 / home
            }
        };
        assert!(script.iter().any(|c| c.micros == reference), "{}: the limit {reference}", path.display());
        assert_eq!(entry.local_micros, calibration::scale(reference, entry.velocity), "{}", path.display());
    }
    of_workers
}

/// The adversary does every one of its things, and honest assignments
/// still prove: the property below is not about a Cluster that does
/// nothing.
#[test]
fn the_adversary_tries_everything_and_proves_only_what_is_provable() {
    let script = script(&[(0, true), (500, false), (900, true), (1_300, false)]);
    let mut total: BTreeMap<&'static str, u64> = BTreeMap::new();
    let (mut proved, mut stored) = (0, 0);
    for seed in 0..60 {
        let (p, s, did) = run(seed, &script, options(seed));
        proved += p;
        stored += s;
        for (what, n) in did {
            *total.entry(what).or_insert(0) += n;
        }
    }
    for what in [
        "assigned honestly",
        "assigned with another goal",
        "assigned with another time limit",
        "assigned with another reference limit",
        "answered as a registered Worker",
        "answered as an invented Worker",
        "reported as failed",
        "withheld",
        "forwarded",
        "forwarded twice",
        "forwarded with a changed answer",
        "forwarded under another Job",
        "replayed",
        "dropped",
        "sent another Printed_Goal",
        "sent a revocation of its own",
        "sent a registry of its own",
        "said that it is another start",
        "sent a Worker any message",
        "sent the Front_End any message",
    ] {
        assert!(total.get(what).copied().unwrap_or(0) > 0, "the adversary never {what}: {total:?}");
    }
    assert!(proved > 0, "no call was proved in any Session: {total:?}");
    assert!(stored > 0, "no Result of a Worker was stored in any Session: {total:?}");
}

/// The options of a Session that decide what the adversary can make it do:
/// with a Result_Cache, with a limit for every Goal that is below that of
/// a race, and with either fallback.
fn options(n: u64) -> Setup {
    Setup {
        cache: n % 2 == 0,
        goal_limit: if n % 3 == 0 { 120_000 } else { dp_sim::GOAL_LIMIT },
        fallback_unresolved: n % 5 == 0,
        seeds: 1 + n % 2,
        ..Setup::plain()
    }
}

/// P1.5.7 with a Coordinator that welcomes everyone and then says nothing:
/// the Front_End leaves it after the silence limit, and every call has its
/// answer, from this machine or as unresolved.
#[test]
fn a_silent_coordinator_holds_no_session_up() {
    let script = script(&[]);
    for unresolved in [false, true] {
        let setup = Setup { fallback_unresolved: unresolved, ..Setup::plain() };
        let mut cluster = Cluster::adversarial(1, 2, script.clone(), setup);
        cluster.adversary.as_mut().unwrap().silent = true;
        cluster.let_why3find_end();
        cluster.run_to_end(horizon(&script));
        assert!(cluster.session_ended() && cluster.front_end.state().fell_back);
        for (rid, call) in script.iter().enumerate() {
            let (reply, at) = cluster.answer(rid).expect("the Session has ended");
            assert_eq!(reply, if unresolved { Reply::Unknown } else { truth(call) }, "call {rid}");
            assert!(!unresolved || at <= call.at + SILENCE + BEAT, "call {rid} at {at}");
        }
        assert_eq!(cluster.local_runs() == 0, unresolved);
    }
}

/// P1.6.13: the adversary reports a Job as ended right after it has passed
/// on the Worker's Result. The Result came first and counts, and the checks
/// of every round (`checks.rs`) do not take that for a report that the
/// Session ignored. (Found by `sched/sim-nightly`.)
#[test]
fn a_report_that_follows_the_result_of_its_job_changes_nothing() {
    for (seed, extra, n) in [
        (18241116093848402958, vec![(210, true), (8_376, false), (14_956, true), (1_558, false), (2_627, false)], 764963303571314),
        (15406228317868420695, vec![(16_019, true), (4_338, true), (10_104, false), (6_235, true), (17_223, true)], 5625232058967950),
        (7981614941798324350, vec![(10_864, true), (13_376, true), (15_804, false), (2_641, false), (19_233, true)], 4541590837676960),
    ] {
        run(seed, &script(&extra), options(n));
    }
}

/// `sched/sim-nightly` runs more schedules: DP_SIM_CASES.
fn cases() -> u32 {
    std::env::var("DP_SIM_CASES").ok().and_then(|v| v.parse().ok()).unwrap_or(60)
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("adversarial_coordinator", cases()))]

    /// P1.3.3: for any schedule of the adversary and any calls, the calls
    /// answered Valid are among those whose own Printed_Goal is provable.
    #[test]
    fn no_schedule_of_the_adversary_proves_what_is_not_provable(
        seed in any::<u64>(),
        extra in prop::collection::vec((0u64..20_000, any::<bool>()), 0..8),
        options_of in any::<u64>(),
    ) {
        run(seed, &script(&extra), options(options_of));
    }
}
