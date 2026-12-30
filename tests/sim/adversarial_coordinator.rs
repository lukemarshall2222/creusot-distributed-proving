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
use dp_sim::{adversary::ADDED_ASSUMPTION, truth, Call, Cluster, Reply, Setup, BEAT, FRONT_END, MARGIN, OTHER_PROVER, PROVER, SILENCE};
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
    let (proved, stored, did, _) = session(seed, script, setup, None);
    (proved, stored, did)
}

/// The same, with the Cluster as the Session left it. `checker` is the
/// time that a checker run takes, if it is not the usual one.
fn session(seed: u64, script: &[Call], setup: Setup, checker: Option<u64>) -> (usize, usize, BTreeMap<&'static str, u64>, Cluster) {
    let (limit, home) = (setup.goal_limit, setup.speeds.front_end);
    // A certification starts when its Goal is proved and has its own two
    // deadlines (R5.1 criterion 3): with them, the answer comes that much
    // later at most; without them, the Goal's limit does not bound it.
    let certifying = setup.certify || setup.certify_all;
    let allowed = match setup.cert_limits {
        _ if !certifying => Some(limit),
        (0, _) | (_, 0) => None,
        (proof, check) => Some(limit.saturating_add(proof + check)),
    };
    let mut cluster = Cluster::adversarial(seed, 2, script.to_vec(), setup);
    if let Some(micros) = checker {
        cluster.world.borrow_mut().checker_micros = micros;
    }
    cluster.let_why3find_end();
    // The producers and the checker run after the provers.
    cluster.run_to_end(if certifying { 3 * horizon(script) } else { horizon(script) });
    // P1.5.7: whatever it does, the Session ends, and each call has its
    // answer within the limit of its Goal.
    assert!(cluster.session_ended(), "seed {seed}: the Session has not ended");
    for (rid, call) in script.iter().enumerate() {
        let (_, at) = cluster.answer(rid).expect("the Session has ended");
        assert!(allowed.is_none_or(|limit| at <= call.at + limit.saturating_add(BEAT)), "seed {seed}: call {rid} is answered at {at}");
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
    (proved, stored, did, cluster)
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
                // A Result for a Partition says nothing of the Goal_Version
                // and is not stored for it.
                assert_eq!(signed.fields.partition, None, "{}", path.display());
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
        "assigned with another extension",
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

/// Property 1 on the certified route (R7.1 criteria 3 and 4, R5.3 criterion
/// 17, R5.5): with certification on, certify-all on and off, and with
/// deadlines of certification that a slow producer or a slow checker
/// misses, the adversary gets no proof label for what is not proved, and
/// what is proved has its label by the route that the configuration
/// allows. A call is answered Valid only for a Goal with a proof label;
/// where no solver is an Unpatched_Solver, and in certify-all mode, every
/// proof label is certified and names a stored certificate with its
/// checker run; a certification that misses a deadline leaves unchecked.
// P-ID: P7.1.1, P7.1.3, P5.1.6, P5.3.6, P5.5.1, P5.5.2
#[test]
fn with_certification_every_proof_label_has_its_route() {
    let script = script(&[(0, true), (500, false), (900, true)]);
    // No Unpatched_Solver; certify-all with Unpatched_Solvers; both.
    for (certify, certify_all) in [(true, false), (false, true), (true, true)] {
        let (mut certified, mut unchecked, mut standalone) = (0, 0, 0);
        let mut total: BTreeMap<&'static str, u64> = BTreeMap::new();
        for seed in 0..cases().min(40) as u64 {
            // Without deadlines, with deadlines that an honest run meets,
            // and with a checker that is not done at the deadline of
            // certification.
            let (cert_limits, checker) = match seed % 4 {
                0 => ((0, 0), None),
                1 | 2 => ((600_000, 300_000), None),
                _ => ((300_000, 100_000), Some(3_000_000)),
            };
            let setup = Setup {
                certify,
                certify_all,
                cert_limits,
                // The proof producer prints each Goal as the call's prover does.
                other_prints: script.iter().map(|c| (c.goal, c.text.clone())).collect(),
                // A stored proof label is the subject of the cache tests.
                cache: false,
                ..options(seed)
            };
            let (_, _, did, cluster) = session(seed, &script, setup, checker);
            for (what, n) in did {
                *total.entry(what).or_insert(0) += n;
            }
            let labels = cluster.front_end.labels();
            for (rid, call) in script.iter().enumerate() {
                let goal = labels["sim.mlw"].iter().find(|g| g.name == format!("G{}", call.goal)).expect("every Goal of the script has its label");
                let label = goal.entry.label.as_str();
                let valid = cluster.answer(rid).is_some_and(|(reply, _)| reply == Reply::Valid);
                // A proof answer and a proof label go together, and only
                // for what the solver proves.
                assert_eq!(valid, goal.proof, "seed {seed}: call {rid} is answered {valid} and labelled {label}");
                assert_eq!(goal.proof, matches!(label, "certified" | "proved-standalone"), "seed {seed}: {label}");
                assert!(!goal.proof || truth(call) == Reply::Valid, "seed {seed}: {label} for call {rid}");
                match label {
                    "certified" => {
                        certified += 1;
                        // R5.4 criterion 3: the entry is stored, whole,
                        // with the run of the pinned checker.
                        let content = goal.entry.certificate.expect("a certified entry names its certificate");
                        let entry = cluster.dir.join(".dp-certs").join(content.to_hex());
                        let check = cluster.file(FRONT_END, entry.join("check")).expect("the checker run of the entry");
                        let check = dp_formats::sexp::parse(&check, 1 << 20).expect("a checker-output record");
                        let outcome = check.as_list().and_then(|fields| fields.last()).and_then(|o| o.as_str().map(str::to_string));
                        assert_eq!(outcome.as_deref(), Some(dp_formats::tcb::ACCEPT), "seed {seed}: the record of the checker run");
                        assert!(cluster.file(FRONT_END, entry.join("manifest")).is_some());
                        // The checker that missed its deadline certified nothing.
                        assert!(checker.is_none(), "seed {seed}: certified with a checker that is too slow");
                    }
                    "proved-standalone" => {
                        standalone += 1;
                        assert!(!certify && !certify_all, "seed {seed}: proved-standalone where every proof needs a certificate");
                    }
                    other => {
                        assert!(goal.entry.certificate.is_none(), "seed {seed}: {other} names a certificate");
                        unchecked += usize::from(other == "unchecked");
                    }
                }
            }
        }
        // Both ends are reached: certificates of honest runs, and reported
        // proofs that stay unchecked, by the adversary's doing or by a
        // deadline.
        assert!(certified > 0 && unchecked > 0, "({certify}, {certify_all}): {certified} certified, {unchecked} unchecked: {total:?}");
        assert_eq!(standalone, 0);
    }
}

/// A Printed_Goal with a literal to split on, `(p n)`, and the script of
/// the simulated solver: on the whole problem, on the problem of each of
/// the two Partitions, and on problems that only the adversary makes: with
/// the assumption that it adds, and with the assumption of the second
/// Partition negated.
fn partitioned(n: u64, whole: &str, positive: &str, negative: &str, added: &str, swapped: &str) -> String {
    format!(
        ";sim {whole}\n;sim-if {ADDED_ASSUMPTION} {added}\n;sim-if (not (not (p {n}))) {swapped}\n;sim-if (p {n}) {positive}\n\
         ;sim-if (not (p {n})) {negative}\n(declare-fun p (Int) Bool)\n(declare-fun q (Int) Bool)\n(assert (or (p {n}) (q {n})))\n(check-sat)\n"
    )
}

// P-ID: P3.5.3, P3.5.8 (the Partition part of Property 3), P3.5.4
//
// With the `partitioning` option, a Race also has Jobs for the Partitions
// of its Goal_Version. The adversary assigns such Jobs with problems that
// have one Partition_Assumption more, one less or one negated, as
// Partitions that the tree does not have, and under another Driver, and
// Jobs for a whole Goal_Version as Partitions; Workers run what they are
// given and sign it. No such Result is taken for its Job: a Goal whose
// Partitions no solver proves, and that the adversary's problems "prove",
// has no reported proof; and no Goal is proved by the Result of one
// Partition, nor by Results for all of them without their certificate.
#[test]
fn a_result_for_a_partition_is_bound_to_the_recorded_tree() {
    const NO: &str = "unknown 4000";
    // (the script of the Goal, whether an honest Job reports a proof of a Partition)
    let goals: Vec<(String, bool)> = vec![
        // One Partition is proved, and the other is not: a canary.
        (partitioned(0, "unknown 6000", "unsat 3000", NO, "unsat 2000", NO), true),
        // Both are, and the simulated proofs do not compose: unchecked.
        (partitioned(1, "unknown 6000", "unsat 3000", "unsat 5000", "unsat 2000", "unsat 2000"), true),
        // The whole Goal_Version is proved, late and early.
        (partitioned(2, "unsat 30000", NO, NO, "unsat 2000", "unsat 2000"), false),
        (partitioned(3, "unsat 5000", "unsat 2000", NO, "unsat 2000", NO), true),
        // Nothing is proved but what the adversary makes of the problems:
        // with its own assumption, and with a swapped one.
        (partitioned(4, NO, NO, NO, "unsat 2000", NO), false),
        (partitioned(5, "sat 3000", NO, NO, NO, "unsat 2000"), false),
        (partitioned(6, NO, NO, NO, "unsat 1000", "unsat 1000"), false),
    ];
    let script: Vec<Call> = goals.iter().enumerate().map(|(i, (text, _))| call(20_000 * i as u64, i as u64, text, 100_000)).collect();
    let (mut proved_all, mut reported, mut total) = (0, 0, BTreeMap::<&'static str, u64>::new());
    for seed in 0..cases().min(60) as u64 {
        let setup = Setup {
            certify: true,
            partitioning: Some(1),
            portfolio: vec![OTHER_PROVER.into()],
            // The proof producer's prover prints each Goal as the call's does.
            other_prints: script.iter().map(|c| (c.goal, c.text.clone())).collect(),
            cert_limits: if seed % 2 == 0 { (0, 0) } else { (600_000, 300_000) },
            cache: seed % 3 == 0,
            ..Setup::plain()
        };
        let (proved, _, did, cluster) = session(seed, &script, setup, None);
        proved_all += proved;
        for (what, n) in did {
            *total.entry(what).or_insert(0) += n;
        }
        let labels = cluster.front_end.labels();
        for (rid, (call, (_, honest_leaf_proof))) in script.iter().zip(&goals).enumerate() {
            let goal = labels["sim.mlw"].iter().find(|g| g.name == format!("G{}", call.goal)).expect("every Goal of the script has its label");
            let label = goal.entry.label.as_str();
            // A proof label only for what the solver proves of the whole
            // Goal_Version, and then by its own certificate: the leaf
            // proofs of the simulation make no certificate.
            assert_eq!(goal.proof, matches!(label, "certified" | "proved-standalone"), "seed {seed}: {label}");
            assert!(!goal.proof || truth(call) == Reply::Valid, "seed {seed}: {label} for call {rid}");
            assert!(label != "proved-standalone", "seed {seed}: call {rid}");
            assert!(goal.entry.tree.is_none() || !goal.proof, "seed {seed}: call {rid} is proved by its Partitions");
            // P3.5.3, P3.5.8: where no honest run reports a proof, of the
            // Goal_Version or of a Partition, no proof is reported: the
            // Results of what the adversary had the Workers run are not
            // taken for the Jobs.
            if truth(call) != Reply::Valid && !honest_leaf_proof {
                assert!(label != "unchecked", "seed {seed}: call {rid} has a reported proof: {:?}", goal.entry);
            }
            reported += usize::from(label == "unchecked");
        }
    }
    // The adversary did each thing, honest Jobs still proved what is
    // provable, and honest Results for Partitions were taken.
    for what in [
        "assigned a Partition with an added Partition_Assumption",
        "assigned a Partition with a dropped Partition_Assumption",
        "assigned a Partition with a swapped Partition_Assumption",
        "assigned as an unknown Partition",
        "assigned a Partition under another Driver",
        "assigned a whole Goal_Version as a Partition",
    ] {
        assert!(total.get(what).copied().unwrap_or(0) > 0, "the adversary never {what}: {total:?}");
    }
    assert!(proved_all > 0, "nothing was proved: {total:?}");
    assert!(reported > 0, "no Result for a Partition was taken: {total:?}");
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
