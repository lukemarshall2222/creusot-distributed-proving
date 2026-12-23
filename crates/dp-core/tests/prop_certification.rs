// Feature: creusot-distributed-proving, Property 23: A Result without its proofs, its check or its storage in time is unchecked
// Feature: creusot-distributed-proving, Property 17: The checked problems are built from local data only
// P-ID: P5.1.2, P5.1.3, P5.1.4, P5.1.5, P5.1.6, P5.1.7, P5.1.8, P5.1.9, P5.1.10, P5.1.11, P5.3.1

//! The decisions of certification (R5.1): which Results need it, the import
//! closure and the certification obligation, the extended problem and the
//! Lemma problems, the leaf-Result set, and the two deadlines, the last also
//! in whole Sessions of the Front_End machine.
//!
//! Every expectation is computed here a second time, with sets and with
//! times as 128-bit numbers.

use std::collections::{BTreeMap, BTreeSet};

use dp_core::{
    certification::{
        cert_start, deadlines, extended_problem, import_closure, leaf_select, leaves_start, lemma_problem, may_certify,
        missed, needs_cert, oblig, Assertion, Deadlines, Element, Kind, LeafResult, Limits, Overdue, Tree,
    },
    frontend::{self, Config, Effect, FrontEnd, Input, Pass, Place, Reply, Run, State},
    labels::{Outcome, ProverAnswer},
    machine::{LogEntry, Machine},
    race::HardnessRule,
    verdict::{label, label_from_checker_output, CheckFacts, Context, Hash, Label, ResultFields, UnpatchedSolver},
};
use dp_testkit::gen::{
    checker_tuple,
    session_events::{evidence, full_session},
};
use proptest::{prelude::*, test_runner::TestCaseError};

fn h(n: u64) -> Hash {
    Hash { w0: n, w1: 0, w2: 0, w3: 0 }
}

// ---- The imports and the problems ------------------------------------------

/// Elements with few identifiers, so that edges and cycles are frequent and
/// some identifiers are missing. An identifier comes at most once.
fn pool() -> impl Strategy<Value = Vec<Element>> {
    let element = (
        prop::bool::weighted(0.7),
        0u64..14,
        prop::collection::vec(0u64..5, 0..3),
        prop::collection::vec(0u64..8, 0..3),
    );
    prop::collection::vec(prop::option::weighted(0.85, element), 8).prop_shuffle().prop_map(|elements| {
        elements
            .into_iter()
            .enumerate()
            .filter_map(|(id, element)| {
                let (lemma, text, deps, used) = element?;
                let kind = if lemma { Kind::Lemma } else { Kind::Hint };
                Some(Element { id: id as u64, kind, text, deps, used, names: vec![] })
            })
            .collect()
    })
}

fn assertions() -> impl Strategy<Value = Vec<Assertion>> {
    prop::collection::vec((0u64..5, 0u64..14), 0..5)
        .prop_map(|all| all.into_iter().map(|(name, text)| Assertion { name, text }).collect())
}

fn set(s: &[u64]) -> BTreeSet<u64> {
    s.iter().copied().collect()
}

/// `closure_U(roots)` as a fixed point, and those of it that are missing.
fn expected_closure(roots: &BTreeSet<u64>, pool: &BTreeMap<u64, &Element>) -> (BTreeSet<u64>, BTreeSet<u64>) {
    let mut all = roots.clone();
    loop {
        let more: BTreeSet<u64> = all
            .iter()
            .filter_map(|id| pool.get(id))
            // Only a Lemma has edges.
            .filter(|e| e.kind == Kind::Lemma)
            .flat_map(|e| e.used.iter().copied())
            .collect();
        let before = all.len();
        all.extend(more);
        if all.len() == before {
            break;
        }
    }
    let missing = all.iter().filter(|id| !pool.contains_key(id)).copied().collect();
    (all, missing)
}

fn check_closure(
    got: Result<Vec<u64>, u64>,
    roots: &BTreeSet<u64>,
    by_id: &BTreeMap<u64, &Element>,
) -> Result<Option<BTreeSet<u64>>, TestCaseError> {
    let (all, missing) = expected_closure(roots, by_id);
    match got {
        Ok(ids) => {
            prop_assert!(missing.is_empty(), "{missing:?} are missing");
            prop_assert_eq!(set(&ids).len(), ids.len(), "an identifier came twice");
            prop_assert_eq!(set(&ids), all.clone());
            Ok(Some(all))
        }
        Err(id) => {
            prop_assert!(missing.contains(&id), "{id} is not missing");
            Ok(None)
        }
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("property_17", 4000))]

    /// Property 17, the part of R5.1: the extended problem of a Result is
    /// made of the assertions of the local print, the Partition_Assumptions
    /// of the recorded tree, the imported Lemma texts and the recomputed
    /// instances, and of nothing else; and the Lemma problem of a Lemma of
    /// the obligation, of the assertions that its Dependency_Set names, its
    /// used Lemmas and instances, and its negation. The obligation is the
    /// closure of the imports that the target proof uses.
    #[test]
    fn property_17_problems_from_local_data(
        pool in pool(),
        imports in prop::collection::vec(0u64..8, 0..4),
        open in prop::collection::vec(0u64..14, 0..8),
        local in assertions(),
        assumed in assertions(),
        other in (0u64..8, 0u64..14),
    ) {
        let by_id: BTreeMap<u64, &Element> = pool.iter().map(|e| (e.id, e)).collect();
        let closure = check_closure(import_closure(&imports, &pool), &set(&imports), &by_id)?;

        // P5.1.7.
        let matched: BTreeSet<u64> = imports
            .iter()
            .copied()
            .filter(|id| by_id.get(id).is_some_and(|e| open.contains(&e.text)))
            .collect();
        let obligation = check_closure(oblig(&imports, &pool, &open), &matched, &by_id)?;
        if let Some(closure) = &closure {
            // What has no missing import has none in its obligation either.
            let obligation = obligation.as_ref().expect("a part of the import closure");
            prop_assert!(obligation.is_subset(closure));
        }

        // P5.1.4.
        let texts = |s: &[Assertion]| -> BTreeSet<u64> { s.iter().map(|a| a.text).collect() };
        match extended_problem(&local, &assumed, &imports, &pool) {
            Ok(problem) => {
                let mut expected = texts(&local);
                expected.extend(texts(&assumed));
                expected.extend(imports.iter().map(|id| by_id[id].text));
                prop_assert_eq!(set(&problem), expected);
            }
            Err(id) => prop_assert!(imports.contains(&id) && !by_id.contains_key(&id)),
        }

        // P5.1.9, for every Lemma that has a problem.
        for e in pool.iter().filter(|e| e.kind == Kind::Lemma) {
            match lemma_problem(&local, &assumed, &pool, e.id) {
                Ok(problem) => {
                    prop_assert_eq!(problem.negated, e.text);
                    let mut expected: BTreeSet<u64> =
                        local.iter().chain(&assumed).filter(|a| e.deps.contains(&a.name)).map(|a| a.text).collect();
                    expected.extend(e.used.iter().map(|id| by_id[id].text));
                    prop_assert_eq!(set(&problem.assertions), expected);
                }
                Err(id) => prop_assert!(e.used.contains(&id) && !by_id.contains_key(&id)),
            }
        }
        // An element that is not imported, and that no import uses, is in
        // none of this: what else the pool says changes nothing.
        if let Some(closure) = closure.filter(|closure| !closure.contains(&other.0)) {
            let mut changed: Vec<Element> = pool.iter().filter(|e| e.id != other.0).cloned().collect();
            changed.insert(0, Element { id: other.0, kind: Kind::Lemma, text: other.1, deps: vec![0], used: vec![1], names: vec![] });
            prop_assert_eq!(import_closure(&imports, &changed), import_closure(&imports, &pool));
            prop_assert_eq!(oblig(&imports, &changed, &open), oblig(&imports, &pool, &open));
            prop_assert_eq!(
                extended_problem(&local, &assumed, &imports, &changed),
                extended_problem(&local, &assumed, &imports, &pool)
            );
            for id in closure.into_iter().filter(|id| by_id[id].kind == Kind::Lemma) {
                prop_assert_eq!(
                    lemma_problem(&local, &assumed, &changed, id),
                    lemma_problem(&local, &assumed, &pool, id)
                );
            }
        }
    }
}

// ---- The deadlines -----------------------------------------------------------

const NEVER: u128 = u64::MAX as u128;

/// The two deadlines of a certification that starts at `start`.
fn expected_deadlines(start: u64, limits: Limits) -> (u128, u128) {
    let after = |at: u128, limit: u64| if limit == 0 { NEVER } else { (at + limit as u128).min(NEVER) };
    let proof = after(start as u128, limits.proof);
    (proof, after(proof, limits.check))
}

fn limits() -> impl Strategy<Value = Limits> {
    let limit = || prop_oneof![1 => Just(0u64), 8 => 1u64..15];
    (limit(), limit()).prop_map(|(proof, check)| Limits { proof, check })
}

fn config(limits: Limits, seeds: u64, certify_all: bool, local_racer: bool, policies: (bool, bool)) -> Config {
    Config { partitioning: false,
        local_jobs: 2,
        seeds,
        portfolio: 0,
        hardness: HardnessRule::EveryEscalated,
        max_open: usize::MAX,
        race_limit: 0,
        fast_remote: false,
        job_margin: 5,
        goal_limit: 0,
        local_racer,
        certify: true,
        cert_limits: limits,
        silence_limit: 0,
        beat_period: u64::MAX,
        certify_all,
        fallback_unresolved: policies.0,
        stop_on_invalid: policies.1,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
        empty_imports_hash: h(0),
        sharing: false,
    }
}

/// The input at another time.
fn at(input: Input, now: u64) -> Input {
    let mut input = input;
    match &mut input {
        Input::SessionStart { now: t, .. }
        | Input::GoalAnnounced { now: t, .. }
        | Input::ProverCall { now: t, .. }
        | Input::PrintFacts { now: t, .. }
        | Input::Partitions { now: t, .. }
        | Input::CacheHit { now: t, .. }
        | Input::LocalRun { now: t, .. }
        | Input::RemoteResult { now: t, .. }
        | Input::JobNotRun { now: t, .. }
        | Input::NoEligibleWorker { now: t, .. }
        | Input::CancelCall { now: t, .. }
        | Input::ClusterJoined { now: t, .. }
        | Input::ClusterLost { now: t }
        | Input::ClusterHeard { now: t }
        | Input::Proof { now: t, .. }
        | Input::Certificate { now: t, .. }
        | Input::Tick { now: t }
        | Input::Why3findDone { now: t } => *t = now,
    }
    input
}

/// A certification as this test follows it.
#[derive(Clone, Copy, Debug)]
struct Going {
    run: Run,
    proof: u128,
    label: u128,
    proved: bool,
}

/// What the Sessions reached, so that a generator that stopped reaching it
/// shows.
#[derive(Default, Debug)]
struct Seen {
    asked: u64,
    checked: u64,
    late_proofs: u64,
    certified: u64,
    late_certificates: u64,
    proof_deadline: u64,
    label_deadline: u64,
    of_past: u64,
    not_asked: u64,
}

/// Runs a Session whose clock goes on by `gaps`, with a tick before every
/// input, as the shell gives one at each turn, and follows its
/// certifications.
fn check_session(inputs: &[Input], gaps: &[u64], cfg: &Config) -> Result<Seen, TestCaseError> {
    let mut state: State = FrontEnd::init(cfg);
    let mut going: BTreeMap<u64, Going> = BTreeMap::new();
    let mut seen = Seen::default();
    let mut now = 0u64;
    let ticked = inputs.iter().enumerate().flat_map(|(k, input)| {
        let gap = gaps[k % gaps.len()];
        // Without a gap the input comes before the tick of its time.
        let tick = Input::Tick { now: 0 };
        if gap % 2 == 0 { vec![(gap, *input), (0, tick)] } else { vec![(gap, tick), (0, *input)] }
    });
    for (gap, input) in ticked {
        now += gap;
        let input = at(input, now);
        let before = state.clone();
        let out = frontend::step(state, input);
        state = out.state;
        let race_deadline = |rid: u64| {
            before.calls.iter().find(|c| c.rid == rid && c.place == Place::Remote).map(|c| c.race.deadline)
        };
        for effect in &out.effects {
            match effect {
                Effect::Certify { rid, run, .. } => {
                    // P5.1.5: a Result of a Race starts at its deadline at
                    // the latest.
                    let start = match run {
                        Run::Own => now,
                        Run::Job(_) => now.min(race_deadline(*rid).expect("a Job of a Race")),
                    };
                    let (proof, label) = expected_deadlines(start, cfg.cert_limits);
                    prop_assert!((now as u128) < proof, "P5.1.8: certified after its deadline");
                    prop_assert!(!going.contains_key(rid), "two certifications of one call");
                    going.insert(*rid, Going { run: *run, proof, label, proved: false });
                    seen.asked += 1;
                }
                Effect::Check { rid, run } => {
                    // Criterion 6: only with proofs that came in time.
                    prop_assert!(matches!(input, Input::Proof { rid: r, run: u, .. } if r == *rid && u == *run), "checked on {:?}", input);
                    let cert = going.get_mut(rid).expect("a certification that goes on");
                    prop_assert!(!cert.proved && cert.run == *run && now as u128 <= cert.proof);
                    cert.proved = true;
                    seen.checked += 1;
                }
                Effect::CancelCertificate { rid, run } => {
                    let cert = going.remove(rid).expect("a certification that goes on");
                    prop_assert_eq!(cert.run, *run);
                }
                _ => {}
            }
        }
        for entry in &out.log {
            match entry {
                LogEntry::Uncertified { call, run, why, late } => {
                    // P5.1.10: at a deadline the certification was stopped in
                    // this step, and its Results are unchecked.
                    let stopped = out.effects.contains(&Effect::CancelCertificate { rid: *call, run: *run });
                    prop_assert!(stopped, "P5.1.10: {:?}", out.effects);
                    seen.of_past += u64::from(*late);
                    match why {
                        Overdue::Proof => seen.proof_deadline += 1,
                        Overdue::Label => seen.label_deadline += 1,
                    }
                }
                LogEntry::Late { label: Label::NonProof(Outcome::Unchecked), .. }
                    if matches!(input, Input::RemoteResult { .. }) =>
                {
                    // P5.1.8: accepted after its Race ended.
                    prop_assert!(out.effects.is_empty());
                    seen.not_asked += 1;
                }
                _ => {}
            }
        }
        if let Input::Certificate { rid, run, facts, .. } = input {
            let all = checker_tuple::bits(facts).iter().all(|b| *b);
            match going.get(&rid).copied().filter(|cert| cert.run == run) {
                Some(cert) if out.log != [LogEntry::Discarded] => {
                    // P5.3.1 and P5.1.2.
                    let certifies = cert.proved && all && now as u128 <= cert.label;
                    let valid = out.effects.contains(&Effect::Answer { rid, reply: Reply::Valid });
                    let late = matches!(out.log[..], [LogEntry::Late { .. }]);
                    match out.log[0] {
                        LogEntry::Late { label, .. } => prop_assert_eq!(label == Label::Certified, certifies),
                        _ => prop_assert_eq!(valid, certifies),
                    }
                    prop_assert!(!late || !valid);
                    seen.certified += u64::from(certifies);
                    seen.late_certificates += u64::from(now as u128 > cert.label);
                    going.remove(&rid);
                }
                _ => prop_assert_eq!(&out.log, &vec![LogEntry::Discarded]),
            }
        }
        if let Input::Proof { rid, run, .. } = input {
            let running = before.phase == frontend::Phase::Running;
            if running && going.get(&rid).is_some_and(|c| c.run == run && !c.proved) {
                prop_assert!(now as u128 > going[&rid].proof, "proofs in time were not taken");
                seen.late_proofs += 1;
            }
        }
        // The machine has the same certifications, with the same deadlines.
        let held: BTreeMap<u64, _> =
            state.calls.iter().chain(&state.past).filter_map(|c| Some((c.rid, c.cert?))).collect();
        if state.phase != frontend::Phase::Finished {
            prop_assert_eq!(held.len(), going.len(), "{:?} and {:?}", held, going);
            for (rid, cert) in &held {
                let expected = going[rid];
                prop_assert_eq!((cert.run, cert.proved), (expected.run, expected.proved));
                prop_assert_eq!((cert.by.proof as u128, cert.by.label as u128), (expected.proof, expected.label));
                // P5.1.3: after the tick nothing awaits its label past its
                // certification deadline, nor its proofs past the other.
                if matches!(input, Input::Tick { .. }) && expected.label < NEVER {
                    prop_assert!((now as u128) < expected.label, "a Result awaits certification after its deadline");
                    prop_assert!(expected.proved || (now as u128) < expected.proof);
                }
            }
        }
    }
    Ok(seen)
}

fn leaf() -> impl Strategy<Value = (usize, LeafResult)> {
    let hash = || prop_oneof![6 => Just(h(1)), 1 => Just(h(2))];
    (0usize..4, 0u64..40, prop::bool::weighted(0.8), hash(), hash()).prop_map(|(leaf, accepted, proof, driver, pipeline)| {
        (leaf, LeafResult { result: 0, accepted, proof, driver, pipeline })
    })
}

fn context(certify_all: bool, import_mark: bool) -> Context {
    Context {
        certify_all,
        import_mark,
        local_task_hash: h(7),
        task_count: 1,
        empty_imports_hash: h(0),
        local_binary_mismatch: false,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("property_23", 2000))]

    /// Property 23: a Result that needs certification and whose proofs are
    /// missing at its proof deadline, that has an import which cannot be
    /// resolved, that the checker did not accept or whose certificate is not
    /// stored by the certification deadline, or that comes after its Race or
    /// its deadline, is labelled unchecked, at that deadline at the latest.
    #[test]
    fn property_23_missing_late_unstored_unchecked(
        inputs in full_session(),
        gaps in prop::collection::vec(0u64..6, 1..20),
        limits in limits(),
        options in (1u64..4, any::<bool>(), any::<bool>(), any::<(bool, bool)>()),
        facts in checker_tuple::facts(),
        times in (0u64..40, 0u64..40, prop::option::of(0u64..40)),
        big in (any::<u64>(), any::<u64>(), any::<u64>(), any::<u64>()),
        flags in (any::<bool>(), any::<bool>()),
        (e, import_mark) in (evidence(), any::<bool>()),
        results in prop::collection::vec(leaf(), 0..12),
    ) {
        // Which Results need certification, and what `label` gives them.
        let ctx = context(flags.0, import_mark);
        let fields: ResultFields = e.fields;
        let dependent = import_mark || fields.imports != 0 || fields.imports_hash != h(0)
            || !(fields.prover == 1 && fields.version == 1 && fields.binary_hash == h(1));
        let needs = fields.answer == ProverAnswer::Valid && (dependent || fields.partition || flags.0);
        prop_assert_eq!(needs_cert(fields, &ctx), needs);
        if needs {
            prop_assert_eq!(label(fields, &ctx), Label::NonProof(Outcome::Unchecked));
        }

        // The label of a checker run (P5.3.1), with storage and time.
        let (now, deadline, race) = times;
        let [produced, checker, signature, bound, accepted, complete, stored, listed, assumptions, fragment] =
            checker_tuple::bits(facts);
        let bind = checker && signature && bound && listed && assumptions && fragment;
        let checked = produced && bind && accepted && stored && now <= deadline;
        let expected = match (checked, complete) {
            (true, true) => Label::Certified,
            (true, false) => Label::NonProof(Outcome::CheckedIncomplete),
            (false, _) => Label::NonProof(Outcome::Unchecked),
        };
        prop_assert_eq!(label_from_checker_output(facts, now, deadline), expected);
        let unstored = CheckFacts { stored: false, ..facts };
        prop_assert_eq!(label_from_checker_output(unstored, now, deadline), Label::NonProof(Outcome::Unchecked));

        // Starts and deadlines (P5.1.3, P5.1.5), also near the largest time.
        for (accepted, race, limits) in
            [(now, race, limits), (big.0, flags.1.then_some(big.1), Limits { proof: big.2, check: big.3 })]
        {
            let start = cert_start(accepted, race);
            prop_assert_eq!(start, race.map_or(accepted, |d| d.min(accepted)));
            let by = deadlines(start, limits);
            prop_assert_eq!((by.proof as u128, by.label as u128), expected_deadlines(start, limits));
        }
        let by: Deadlines = deadlines(deadline, limits);
        for ended in [false, true] {
            for going in [false, true] {
                let may = may_certify(ended, going, by, now);
                // P5.1.8.
                prop_assert!(!(may && (ended || now > by.label)));
                prop_assert_eq!(may, !ended && now <= by.label && (going || now < by.proof));
            }
        }
        for proved in [false, true] {
            let expected = if !proved && now >= by.proof {
                Some(Overdue::Proof)
            } else if now >= by.label {
                Some(Overdue::Label)
            } else {
                None
            };
            prop_assert_eq!(missed(by, proved, now), expected);
        }

        // The leaf-Result set (P5.1.11) and its start.
        let tree = Tree { driver: h(1), pipeline: h(1) };
        let mut held = vec![None; 3];
        let mut first: BTreeMap<usize, LeafResult> = BTreeMap::new();
        for (n, (leaf, result)) in results.iter().enumerate() {
            let result = LeafResult { result: n as u64, ..*result };
            held = leaf_select(tree, held, *leaf, result);
            if *leaf < 3 && result.proof && result.driver == h(1) && result.pipeline == h(1) {
                first.entry(*leaf).or_insert(result);
            }
            prop_assert_eq!(&held, &(0..3).map(|leaf| first.get(&leaf).copied()).collect::<Vec<_>>());
        }
        let last = (first.len() == 3).then(|| first.values().map(|r| r.accepted).max().unwrap());
        prop_assert_eq!(leaves_start(&held, deadline), last.map_or(deadline, |last| last.min(deadline)));

        // Whole Sessions.
        let (seeds, certify_all, local_racer, policies) = options;
        check_session(&inputs, &gaps, &config(limits, seeds, certify_all, local_racer, policies))?;
    }
}

/// The generated Sessions reach every case that the property is about.
#[test]
fn the_generated_sessions_reach_every_deadline() {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let mut all = Seen::default();
    let strategy = (full_session(), prop::collection::vec(0u64..4, 1..20), limits(), any::<(bool, bool)>());
    for _ in 0..6000 {
        let (inputs, gaps, limits, (certify_all, racer)) = strategy.new_tree(&mut runner).unwrap().current();
        let seen = check_session(&inputs, &gaps, &config(limits, 2, certify_all, racer, (false, false))).unwrap();
        all.asked += seen.asked;
        all.checked += seen.checked;
        all.late_proofs += seen.late_proofs;
        all.certified += seen.certified;
        all.late_certificates += seen.late_certificates;
        all.proof_deadline += seen.proof_deadline;
        all.label_deadline += seen.label_deadline;
        all.of_past += seen.of_past;
        all.not_asked += seen.not_asked;
    }
    let reached = [
        all.asked, all.checked, all.late_proofs, all.certified, all.late_certificates, all.proof_deadline,
        all.label_deadline, all.not_asked,
    ];
    assert!(reached.iter().all(|n| *n > 0), "{all:?}");
}

// ---- Single cases --------------------------------------------------------------

/// A call on this machine whose run reported a proof at 10, with the limits
/// 5 and 3.
fn awaiting() -> State {
    let mut state = FrontEnd::init(&config(Limits { proof: 5, check: 3 }, 1, true, false, (false, false)));
    let fields = ResultFields {
        answer: ProverAnswer::Valid,
        task_hash: h(7),
        partition: false,
        imports: 0,
        imports_hash: h(0),
        prover: 1,
        version: 1,
        binary_hash: h(1),
    };
    let evidence = frontend::Evidence { fields, local_task_hash: h(7), task_count: 1, binary_mismatch: false, unmarked: false };
    for input in [
        Input::SessionStart { now: 0, cluster: false },
        Input::GoalAnnounced { now: 0, goal: 5 },
        Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
        Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        Input::LocalRun { now: 10, rid: 9, evidence },
    ] {
        state = frontend::step(state, input).state;
    }
    state
}

/// A Race of three Jobs on one call, submitted at 0 with the deadline 13,
/// with the limits 5 and 3.
fn racing() -> State {
    let mut state = FrontEnd::init(&config(Limits { proof: 5, check: 3 }, 3, true, false, (false, false)));
    for input in [
        Input::SessionStart { now: 0, cluster: true },
        Input::GoalAnnounced { now: 0, goal: 5 },
        Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
        Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
    ] {
        state = frontend::step(state, input).state;
    }
    assert_eq!(state.calls[0].race.deadline, 13);
    state
}

/// The Result of a Job of that Race reports a proof.
fn reported(now: u64, seed: u64) -> Input {
    let fields = ResultFields {
        answer: ProverAnswer::Valid,
        task_hash: h(7),
        partition: false,
        imports: 0,
        imports_hash: h(0),
        prover: 1,
        version: 1,
        binary_hash: h(1),
    };
    Input::RemoteResult {
        now,
        rid: 9,
        seed,
        prover: 1,
        evidence: frontend::Evidence { fields, local_task_hash: h(7), task_count: 1, binary_mismatch: false, unmarked: false },
        signature_valid: true,
        registered: true,
        revoked: false,
        velocity: 1_000_000,
        reference_micros: 4,
        local_micros: 4,
        imports_consistent: true,
    }
}

// P-ID: P5.1.5, P5.1.8
#[test]
fn the_certification_of_a_race_result_starts_at_the_race_deadline_at_the_latest() {
    let run = Run::Job(0);
    let certify = |run| Effect::Certify { rid: 9, run, local: false };
    // The first Result awaits its certificate, so the Race goes on past its
    // deadline, and a second one joins the certification of the Goal.
    let out = frontend::step(racing(), reported(10, 0));
    assert_eq!(out.effects, vec![certify(run)]);
    let by = out.state.calls[0].cert.unwrap().by;
    assert_eq!((by.proof, by.label), (15, 18));
    let state = frontend::step(out.state, Input::Tick { now: 13 }).state;
    let out = frontend::step(state, reported(14, 1));
    assert!(out.effects.is_empty() && out.state.calls[0].cert.unwrap().by == by);
    // Both are unchecked at the deadline, and the Race has ended.
    let out = frontend::step(out.state, Input::Tick { now: 15 });
    let answer = Effect::Answer { rid: 9, reply: Reply::Unknown };
    assert_eq!(out.effects[0], Effect::CancelCertificate { rid: 9, run });
    assert_eq!(out.effects.last(), Some(&answer));
    // The third comes after the end of the Race: nobody certifies it.
    let out = frontend::step(out.state, reported(16, 2));
    assert!(out.effects.is_empty() && out.state.calls.is_empty());

    // The local clock was late: a Result at 14 of a Race with the deadline
    // 13 has its proofs by 18, and one at 18 gets no certification at all.
    let out = frontend::step(racing(), reported(14, 0));
    assert!(!out.effects.contains(&certify(run)) || out.state.calls[0].cert.unwrap().by.proof == 18);
    let out = frontend::step(racing(), reported(18, 0));
    assert!(!out.effects.contains(&certify(run)), "{:?}", out.effects);
}

// P-ID: P5.1.3, P5.1.10
#[test]
fn a_certification_that_outlives_its_race_keeps_its_deadlines() {
    let run = Run::Job(0);
    let state = frontend::step(racing(), reported(10, 0)).state;
    // The Session falls back: the call runs here, and the Result keeps its
    // certification for the log.
    let state = frontend::step(state, Input::ClusterLost { now: 11 }).state;
    assert_eq!(state.past.len(), 1);
    let out = frontend::step(state.clone(), Input::Tick { now: 15 });
    assert_eq!(out.effects, vec![Effect::CancelCertificate { rid: 9, run }]);
    assert_eq!(out.log, vec![LogEntry::Uncertified { call: 9, run, why: Overdue::Proof, late: true }]);
    assert!(out.state.past.iter().all(|c| c.cert.is_none()) && out.state.calls == state.calls);
    // With its proofs in time it has until the certification deadline.
    let proved = frontend::step(state, Input::Proof { now: 12, rid: 9, run });
    assert_eq!(proved.effects, vec![Effect::Check { rid: 9, run }]);
    let out = frontend::step(proved.state, Input::Tick { now: 17 });
    assert!(out.effects.is_empty() && out.state.past.len() == 1);
    let out = frontend::step(out.state, Input::Tick { now: 18 });
    assert_eq!(out.log, vec![LogEntry::Uncertified { call: 9, run, why: Overdue::Label, late: true }]);
}

const ALL: CheckFacts = CheckFacts {
    produced: true,
    checker_pinned: true,
    signature_pinned: true,
    bound_to_local_print: true,
    accepted: true,
    complete: true,
    stored: true,
    options_listed: true,
    assumptions_asserted: true,
    in_fragment: true,
};

// P-ID: P5.1.2, P5.1.10
#[test]
fn proofs_that_are_missing_at_the_proof_deadline_leave_the_result_unchecked() {
    let run = Run::Own;
    let out = frontend::step(awaiting(), Input::Tick { now: 14 });
    assert!(out.effects.is_empty() && out.log.is_empty());
    let out = frontend::step(out.state, Input::Tick { now: 15 });
    let answer = Effect::Answer { rid: 9, reply: Reply::Unknown };
    assert_eq!(out.effects, vec![Effect::CancelCertificate { rid: 9, run }, answer]);
    assert_eq!(out.log, vec![LogEntry::Uncertified { call: 9, run, why: Overdue::Proof, late: false }]);
    // What comes after it changes nothing, and no checker runs.
    for input in [Input::Proof { now: 16, rid: 9, run }, Input::Certificate { now: 16, rid: 9, run, facts: ALL }] {
        let late = frontend::step(out.state.clone(), input);
        assert!(late.effects.is_empty() && late.state == out.state);
    }
    // A proof that comes before the tick, and after the deadline.
    let late = frontend::step(awaiting(), Input::Proof { now: 16, rid: 9, run });
    assert!(late.effects.is_empty() && late.state == awaiting());
}

// P-ID: P5.1.3, P5.3.1
#[test]
fn a_certificate_counts_until_the_certification_deadline() {
    let run = Run::Own;
    // Proofs at the proof deadline are in time.
    let proved = frontend::step(awaiting(), Input::Proof { now: 15, rid: 9, run });
    assert_eq!(proved.effects, vec![Effect::Check { rid: 9, run }]);
    let out = frontend::step(proved.state, Input::Tick { now: 17 });
    assert!(out.effects.is_empty());
    for (now, reply) in [(18, Reply::Valid), (19, Reply::Unknown)] {
        let out = frontend::step(out.state.clone(), Input::Certificate { now, rid: 9, run, facts: ALL });
        assert_eq!(out.effects, vec![Effect::Answer { rid: 9, reply }], "at {now}");
    }
    let out = frontend::step(out.state, Input::Tick { now: 18 });
    let answer = Effect::Answer { rid: 9, reply: Reply::Unknown };
    assert_eq!(out.effects, vec![Effect::CancelCertificate { rid: 9, run }, answer]);
    assert_eq!(out.log, vec![LogEntry::Uncertified { call: 9, run, why: Overdue::Label, late: false }]);
}

// P-ID: P5.1.7
#[test]
fn a_hint_has_no_edges_and_a_lemma_that_the_proof_does_not_use_is_no_obligation() {
    let element = |id, kind, text, used: &[u64]| Element { id, kind, text, deps: vec![], used: used.to_vec(), names: vec![] };
    let pool = [
        element(1, Kind::Lemma, 11, &[2]),
        element(2, Kind::Lemma, 12, &[1]),
        // Its used Lemma is missing, which a hint may have.
        element(3, Kind::Hint, 13, &[99]),
        element(4, Kind::Lemma, 14, &[]),
    ];
    assert_eq!(import_closure(&[1, 3, 4], &pool), Ok(vec![1, 3, 4, 2]));
    assert_eq!(oblig(&[1, 3, 4], &pool, &[11, 13]), Ok(vec![1, 3, 2]));
    assert_eq!(oblig(&[1, 3, 4], &pool, &[]), Ok(vec![]));
    assert_eq!(import_closure(&[4, 5], &pool), Err(5));
}
