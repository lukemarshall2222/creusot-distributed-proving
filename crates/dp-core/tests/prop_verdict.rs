// Feature: creusot-distributed-proving, Property 1: Proof labels come only from the two routes
// Feature: creusot-distributed-proving, Property 3: The label of a Result is decided by its facts alone
// Feature: creusot-distributed-proving, Property 27: Checker outcomes map to labels by one exact rule
// Feature: creusot-distributed-proving, Property 30: proof.json and the Creusot_CLI report labels faithfully
// P-ID: P7.1.1, P7.1.3, P7.1.5, P7.1.6, P5.3.1, P5.3.2, P5.3.4, P5.3.5, P5.3.6, P5.3.11, P5.3.12, P7.2.3, P7.2.4, P7.2.6, P7.2.7, P7.2.8, P7.12.2

//! Tests of the Verdict_Recorder's decision functions (`verdict.rs`,
//! `labels.rs`). Where the inputs are few, every combination is tried; the
//! contracts that Creusot proves are stated here again as executable
//! checks, so that a change of a function and of its contract together is
//! still caught.

use dp_core::{
    labels::{classify, most_informative, Outcome, ProverAnswer},
    verdict::{
        cache_label, conflict, decode_label, final_label, label, label_from_checker_output, CheckFacts, Context, Hash,
        Label, ResultFields, UnpatchedSolver,
    },
};
use proptest::prelude::*;

const ANSWERS: [ProverAnswer; 8] = [
    ProverAnswer::Valid,
    ProverAnswer::Invalid,
    ProverAnswer::Timeout,
    ProverAnswer::OutOfMemory,
    ProverAnswer::StepLimitExceeded,
    ProverAnswer::Unknown,
    ProverAnswer::Failure,
    ProverAnswer::HighFailure,
];

const OUTCOMES: [Outcome; 8] = [
    Outcome::StandaloneInvalid,
    Outcome::CheckedIncomplete,
    Outcome::Unchecked,
    Outcome::DependentInvalid,
    Outcome::Timeout,
    Outcome::Unknown,
    Outcome::Failed,
    Outcome::Unresolved,
];

fn h(n: u64) -> Hash {
    Hash { w0: n, w1: 0, w2: 0, w3: 0 }
}

/// A Result and its context from nine conditions, each true when it is as
/// R7.1 criterion 2 needs it for proved-standalone.
fn case(answer: ProverAnswer, bits: u32) -> (ResultFields, Context) {
    let bit = |i: u32| bits & (1 << i) != 0;
    let fields = ResultFields {
        answer,
        task_hash: h(if bit(0) { 7 } else { 8 }),
        partition: !bit(1),
        imports: u64::from(!bit(2)),
        imports_hash: h(if bit(3) { 0 } else { 5 }),
        prover: 1,
        version: if bit(4) { 1 } else { 2 },
        binary_hash: h(if bit(5) { 1 } else { 9 }),
    };
    let ctx = Context {
        certify_all: !bit(6),
        import_mark: !bit(7),
        local_task_hash: h(7),
        task_count: 1,
        empty_imports_hash: h(0),
        local_binary_mismatch: !bit(8),
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
    };
    (fields, ctx)
}

#[test]
fn proved_standalone_needs_every_condition_and_a_proof() {
    let all = (1 << 9) - 1;
    for answer in ANSWERS {
        for bits in 0..=all {
            let (fields, ctx) = case(answer, bits);
            let got = label(fields, &ctx);
            let standalone = answer == ProverAnswer::Valid && bits == all;
            assert_eq!(got == Label::ProvedStandalone, standalone, "{answer:?} {bits:09b}");
            // This function never gives certified.
            assert_ne!(got, Label::Certified);
            // A reported proof that is not standalone needs certification.
            if answer == ProverAnswer::Valid && !standalone {
                assert_eq!(got, Label::NonProof(Outcome::Unchecked), "{bits:09b}");
            }
            // A stored entry is labelled as the same Result would be now.
            assert_eq!(cache_label(fields, &ctx), got);
        }
    }
    // More than one task, or none: no print to be bound to.
    for task_count in [0, 2] {
        let (fields, mut ctx) = case(ProverAnswer::Valid, all);
        ctx.task_count = task_count;
        assert_eq!(label(fields, &ctx), Label::NonProof(Outcome::Unchecked));
    }
    // A solver that the Lock_File does not pin at all.
    let (fields, mut ctx) = case(ProverAnswer::Valid, all);
    ctx.unpatched.clear();
    assert_eq!(label(fields, &ctx), Label::NonProof(Outcome::Unchecked));
}

#[test]
fn an_answer_that_is_no_proof_gets_its_classification() {
    for answer in ANSWERS {
        for dependent in [false, true] {
            let expected = match answer {
                ProverAnswer::Valid => None,
                ProverAnswer::Invalid if dependent => Some(Outcome::DependentInvalid),
                ProverAnswer::Invalid => Some(Outcome::StandaloneInvalid),
                ProverAnswer::Timeout => Some(Outcome::Timeout),
                ProverAnswer::OutOfMemory | ProverAnswer::StepLimitExceeded | ProverAnswer::Unknown => {
                    Some(Outcome::Unknown)
                }
                ProverAnswer::Failure | ProverAnswer::HighFailure => Some(Outcome::Failed),
            };
            assert_eq!(classify(answer, dependent), expected);
        }
    }
    // Through `label`: an Invalid answer of an Unpatched_Solver is
    // standalone, any other Invalid answer is dependent.
    let all = (1 << 9) - 1;
    let (fields, ctx) = case(ProverAnswer::Invalid, all);
    assert_eq!(label(fields, &ctx), Label::NonProof(Outcome::StandaloneInvalid));
    let (fields, ctx) = case(ProverAnswer::Invalid, all & !(1 << 5));
    assert_eq!(label(fields, &ctx), Label::NonProof(Outcome::DependentInvalid));
}

#[test]
fn certified_needs_every_fact_of_the_check() {
    for bits in 0u32..(1 << 12) {
        let bit = |i: u32| bits & (1 << i) != 0;
        let facts = CheckFacts {
            produced: bit(0),
            checker_pinned: bit(1),
            signature_pinned: bit(2),
            bound_to_local_print: bit(3),
            accepted: bit(4),
            complete: bit(5),
            stored: bit(6),
            options_listed: bit(8),
            assumptions_asserted: bit(9),
            in_fragment: bit(10),
            no_hole: bit(11),
        };
        // The last fact: the outcome and the storage came by the deadline.
        let in_time = bit(7);
        let got = label_from_checker_output(facts, if in_time { 5 } else { 6 }, 5);
        assert_eq!(got == Label::Certified, bits == (1 << 12) - 1, "{bits:012b}");
        assert_ne!(got, Label::ProvedStandalone);
        // P5.3.1: every binding check, an acceptance, the storage, in time.
        let bind = bit(1) && bit(2) && bit(3) && bit(8) && bit(9) && bit(10) && bit(11);
        let checked = bit(0) && bind && bit(4) && bit(6) && in_time;
        if got != Label::Certified {
            let expected = if checked { Outcome::CheckedIncomplete } else { Outcome::Unchecked };
            assert_eq!(got, Label::NonProof(expected), "{bits:08b}");
        }
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("property_27", 4000))]

    // Feature: creusot-distributed-proving, Property 27: Checker outcomes map to labels by one exact rule
    /// P5.3.1 with its consequences, over the tuples of a checker run and
    /// any two times, also near the largest: `label(r)` is certified
    /// exactly when the outcome is an acceptance without trusted steps,
    /// every binding check passes, and the outcome and the storage came
    /// by the certification deadline; checked-incomplete exactly when the
    /// same holds of an acceptance with trusted steps; unchecked
    /// otherwise; and never proved-standalone.
    #[test]
    fn property_27_checker_outcome_rule(
        facts in dp_testkit::gen::checker_tuple::facts(),
        times in prop_oneof![(0u64..6, 0u64..6), (any::<u64>(), any::<u64>()), (u64::MAX - 2..=u64::MAX, u64::MAX - 2..=u64::MAX)],
        fail in 0usize..11,
    ) {
        let (at, deadline) = times;
        let [produced, checker, signature, bound, accepted, complete, stored, options, assumptions, fragment, hole] =
            dp_testkit::gen::checker_tuple::bits(facts);
        // bind(r): the binary, the signature files, the input, the option
        // list, the assumptions, the fragment and the holes.
        let bind = checker && signature && bound && options && assumptions && fragment && hole;
        let in_time = at <= deadline;
        let expected = if produced && accepted && bind && stored && in_time {
            if complete { Label::Certified } else { Label::NonProof(Outcome::CheckedIncomplete) }
        } else {
            Label::NonProof(Outcome::Unchecked)
        };
        let got = label_from_checker_output(facts, at, deadline);
        // P5.3.5: one of the three labels, and the one of the rule.
        prop_assert_eq!(got, expected);
        prop_assert_eq!(got == Label::Certified, certifying(&facts) && in_time);
        // P5.3.2 and P5.3.6: without an acceptance there is no proof label.
        if !accepted {
            prop_assert_eq!(got, Label::NonProof(Outcome::Unchecked));
        }
        // P5.3.4, P5.3.11, P5.3.12 and criteria 7, 8, 9, 13, 14, 15, 18 and
        // 19: any one failing fact gives unchecked, whatever the others
        // are, except that a certificate with trusted steps alone gives
        // checked-incomplete.
        let mut one = CheckFacts {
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
            no_hole: true,
        };
        prop_assert_eq!(label_from_checker_output(one, at, at), Label::Certified);
        let failed: &mut bool = match fail {
            0 => &mut one.produced,
            1 => &mut one.checker_pinned,
            2 => &mut one.signature_pinned,
            3 => &mut one.bound_to_local_print,
            4 => &mut one.accepted,
            5 => &mut one.complete,
            6 => &mut one.stored,
            7 => &mut one.options_listed,
            8 => &mut one.assumptions_asserted,
            9 => &mut one.in_fragment,
            _ => &mut one.no_hole,
        };
        *failed = false;
        let alone = if fail == 5 { Outcome::CheckedIncomplete } else { Outcome::Unchecked };
        prop_assert_eq!(label_from_checker_output(one, at, at), Label::NonProof(alone));
        // The deadline is the last instant that is in time.
        if at < u64::MAX {
            prop_assert_eq!(label_from_checker_output(one, at + 1, at), Label::NonProof(Outcome::Unchecked));
        }
        // And with that fact failing in the generated tuple, never a
        // proof label and, but for the trusted steps, unchecked.
        let mut with = facts;
        let failed: &mut bool = match fail {
            0 => &mut with.produced,
            1 => &mut with.checker_pinned,
            2 => &mut with.signature_pinned,
            3 => &mut with.bound_to_local_print,
            4 => &mut with.accepted,
            5 => &mut with.complete,
            6 => &mut with.stored,
            7 => &mut with.options_listed,
            8 => &mut with.assumptions_asserted,
            9 => &mut with.in_fragment,
            _ => &mut with.no_hole,
        };
        *failed = false;
        let label = label_from_checker_output(with, at, deadline);
        prop_assert!(matches!(label, Label::NonProof(Outcome::Unchecked | Outcome::CheckedIncomplete)));
        if fail != 5 {
            prop_assert_eq!(label, Label::NonProof(Outcome::Unchecked));
        }
    }
}

#[test]
fn the_information_order_is_total_and_as_documented() {
    for (i, a) in OUTCOMES.iter().enumerate() {
        assert_eq!(a.rank_u8() as usize, i, "{a:?}");
    }
}

#[test]
fn label_names_other_than_the_two_proof_labels_are_no_proof() {
    let (proved, certified) = (b"proved-standalone".as_slice(), b"certified".as_slice());
    assert_eq!(decode_label(proved, proved, certified), Label::ProvedStandalone);
    assert_eq!(decode_label(certified, proved, certified), Label::Certified);
    for name in [&b""[..], b"proved", b"proved-standalone ", b"Certified", b"certifiedx", b"proved-with-lemmas", b"unknown"] {
        assert_eq!(decode_label(name, proved, certified), Label::NonProof(Outcome::Unresolved), "{name:?}");
    }
}

#[test]
fn a_conflict_is_a_proof_label_with_an_invalid_answer() {
    for invalid in [0, 1, 5] {
        assert_eq!(conflict(Label::ProvedStandalone, invalid), invalid > 0);
        assert_eq!(conflict(Label::Certified, invalid), invalid > 0);
        for o in OUTCOMES {
            assert!(!conflict(Label::NonProof(o), invalid));
        }
    }
}

fn outcome() -> impl Strategy<Value = Outcome> {
    (0usize..8).prop_map(|i| OUTCOMES[i])
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_verdict", 300))]

    /// R7.2 criterion 5: the most informative outcome is the one of the
    /// smallest rank, and unresolved when there is none.
    #[test]
    fn the_most_informative_outcome_is_the_minimum(outcomes in prop::collection::vec(outcome(), 0..12)) {
        let best = most_informative(&outcomes);
        match outcomes.iter().map(|o| o.rank_u8()).min() {
            None => prop_assert_eq!(best, Outcome::Unresolved),
            Some(least) => {
                prop_assert_eq!(best.rank_u8(), least);
                prop_assert!(outcomes.contains(&best));
            }
        }
        // A recorded Verdict wins; without one the label is no proof.
        prop_assert_eq!(final_label(Some(Label::Certified), &outcomes), Label::Certified);
        prop_assert_eq!(final_label(None, &outcomes), Label::NonProof(best));
    }
}

// ---- Property 30, the label functions (P7.2.4, P7.2.6, P7.2.7) --------------

fn answer() -> impl Strategy<Value = ProverAnswer> {
    (0usize..8).prop_map(|i| ANSWERS[i])
}

/// What unmodified why3find makes of a prover answer, transcribed from the
/// pinned why3find (89dd8721, `src/runner.ml`, the match on `pr.pr_answer`
/// of a finished prover):
///
/// ```text
/// | Valid -> Result.Valid
/// | Timeout -> Result.Timeout
/// | Invalid | Unknown _ | OutOfMemory | StepLimitExceeded -> Result.Unknown
/// | Failure _ | HighFailure _ -> Result.Failed
/// ```
fn why3find_result(answer: ProverAnswer) -> frontend::Reply {
    match answer {
        ProverAnswer::Valid => frontend::Reply::Valid,
        ProverAnswer::Timeout => frontend::Reply::Timeout,
        ProverAnswer::Invalid
        | ProverAnswer::Unknown
        | ProverAnswer::OutOfMemory
        | ProverAnswer::StepLimitExceeded => frontend::Reply::Unknown,
        ProverAnswer::Failure | ProverAnswer::HighFailure => frontend::Reply::Failed,
    }
}

// P-ID: P7.2.6
#[test]
fn every_other_answer_maps_as_why3find_maps_it() {
    for a in ANSWERS {
        for dependent in [false, true] {
            match classify(a, dependent) {
                // A reported proof has no classification: its label decides.
                None => assert_eq!(a, ProverAnswer::Valid),
                Some(outcome) => {
                    // What why3find is told is what it would have made of
                    // the answer itself.
                    assert_eq!(frontend::reply_of(outcome), why3find_result(a), "{a:?}");
                    if a != ProverAnswer::Invalid {
                        // Failed, unknown or timeout, whatever else is
                        // known of the run.
                        assert!(matches!(outcome, Outcome::Failed | Outcome::Unknown | Outcome::Timeout), "{a:?}");
                        assert_eq!(classify(a, !dependent), Some(outcome));
                    }
                }
            }
        }
    }
    // No outcome is told to why3find as a proof.
    for o in OUTCOMES {
        assert_ne!(frontend::reply_of(o), frontend::Reply::Valid, "{o:?}");
    }
    // Through `label`, with every condition of proved-standalone met or
    // not: an answer that is no proof is labelled with its classification.
    for a in ANSWERS.into_iter().filter(|a| *a != ProverAnswer::Valid) {
        for bits in [0, (1 << 9) - 1, 0b1_0101_0101] {
            let (fields, ctx) = case(a, bits);
            let Label::NonProof(outcome) = label(fields, &ctx) else { panic!("{a:?} was labelled as a proof") };
            assert_eq!(frontend::reply_of(outcome), why3find_result(a), "{a:?} {bits:b}");
        }
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_verdict_labels", 500))]

    /// P7.2.4: `most_informative` is a function of the multiset of its
    /// outcomes, and of the set: the order and the number of times an
    /// outcome occurs do not matter.
    #[test]
    fn the_most_informative_outcome_does_not_depend_on_the_order(
        outcomes in prop::collection::vec(outcome(), 0..12),
        order in prop::collection::vec(any::<u64>(), 12),
        again in prop::collection::vec(any::<prop::sample::Index>(), 0..6),
    ) {
        let best = most_informative(&outcomes);
        // Any permutation: sorted by keys that have nothing to do with the outcomes.
        let mut keyed: Vec<(u64, Outcome)> = order.iter().copied().zip(outcomes.iter().copied()).collect();
        keyed.sort_by_key(|(key, _)| *key);
        let permuted: Vec<Outcome> = keyed.into_iter().map(|(_, o)| o).collect();
        prop_assert_eq!(most_informative(&permuted), best);
        let mut reversed = outcomes.clone();
        reversed.reverse();
        prop_assert_eq!(most_informative(&reversed), best);
        // Outcomes that occur again change nothing.
        let mut more = outcomes.clone();
        if !outcomes.is_empty() {
            for index in &again {
                more.insert(index.index(more.len() + 1), outcomes[index.index(outcomes.len())]);
            }
        }
        prop_assert_eq!(most_informative(&more), best);
        // The empty multiset, and the single outcome.
        prop_assert_eq!(most_informative(&[]), Outcome::Unresolved);
        if let Some(first) = outcomes.first() {
            prop_assert_eq!(most_informative(&[*first]), *first);
        }
    }

    /// The minimum of a union is the minimum of the minima: a further run
    /// never makes the outcome of a Goal less informative.
    #[test]
    fn a_further_outcome_never_makes_the_result_less_informative(
        a in prop::collection::vec(outcome(), 0..8), b in prop::collection::vec(outcome(), 0..8),
    ) {
        let both: Vec<Outcome> = a.iter().chain(&b).copied().collect();
        let (best_a, best_b, best) = (most_informative(&a), most_informative(&b), most_informative(&both));
        prop_assert_eq!(best.rank_u8(), best_a.rank_u8().min(best_b.rank_u8()));
        prop_assert!(best.rank_u8() <= best_a.rank_u8());
        prop_assert_eq!(best, most_informative(&[best_a, best_b]));
    }

    /// P7.2.6 with P7.2.4: the outcome of a Goal whose runs gave these
    /// answers is the minimum of their classifications, and an answer that
    /// is neither Valid nor Invalid contributes failed, unknown or timeout.
    #[test]
    fn the_outcome_of_a_goal_is_the_minimum_of_its_classified_answers(
        answers in prop::collection::vec((answer(), any::<bool>()), 0..10),
    ) {
        let outcomes: Vec<Outcome> = answers.iter().filter_map(|(a, dependent)| classify(*a, *dependent)).collect();
        let best = most_informative(&outcomes);
        let expected = answers
            .iter()
            .filter(|(a, _)| *a != ProverAnswer::Valid)
            .map(|(a, dependent)| match a {
                ProverAnswer::Invalid if *dependent => 3,
                ProverAnswer::Invalid => 0,
                ProverAnswer::Timeout => 4,
                ProverAnswer::Failure | ProverAnswer::HighFailure => 6,
                _ => 5,
            })
            .min()
            .unwrap_or(7);
        prop_assert_eq!(best.rank_u8(), expected);
    }

    /// P7.2.7, for the functions: a label that was read from a file is no
    /// input of a recorded label. `decode_label` is for the replay tool;
    /// whatever it reads, the label of a Result and the label of a Goal at
    /// the end of a Session are what they are without it.
    #[test]
    fn a_label_read_from_a_file_is_no_input_of_a_recorded_label(
        name in prop_oneof![Just("proved-standalone".to_string()), Just("certified".to_string()), "[a-z-]{0,20}"],
        e in evidence(),
        outcomes in prop::collection::vec(outcome(), 0..6),
        all in any::<bool>(),
    ) {
        let read = decode_label(name.as_bytes(), b"proved-standalone", b"certified");
        // Only the two exact names read as proof labels.
        prop_assert_eq!(read == Label::ProvedStandalone, name == "proved-standalone");
        prop_assert_eq!(read == Label::Certified, name == "certified");
        // The functions that give recorded labels take no label: their
        // inputs are the Result, the context and the outcomes of the runs.
        let fresh = label(e.fields, &context_of(&e, all));
        prop_assert_eq!(fresh == Label::ProvedStandalone, meets_criterion_2(&e, all));
        // Without a Verdict recorded in this Session, a Goal has no proof
        // label at its end, whatever a file said of it.
        let last = final_label(None, &outcomes);
        prop_assert!(!matches!(last, Label::ProvedStandalone | Label::Certified));
    }
}

// ---- Property 1, as a whole -------------------------------------------------

use dp_core::{
    frontend::{self, Effect, Evidence, FrontEnd, Input, Place, Reply},
    machine::Machine,
};
use dp_testkit::gen::session_events::{check_facts, evidence, full_session};

/// R7.1 criterion 2, restated without dp-core, for the context of the
/// generated evidence: the pinned solver is prover 1, version 1, with the
/// binary hash h(1); the hash of the empty import set is h(0).
fn meets_criterion_2(e: &Evidence, certify_all: bool) -> bool {
    !certify_all
        && e.fields.answer == ProverAnswer::Valid
        && e.fields.task_hash == e.local_task_hash
        && e.task_count == 1
        && !e.fields.partition
        && e.fields.imports == 0
        && e.fields.imports_hash == h(0)
        && e.fields.prover == 1
        && e.fields.version == 1
        && e.fields.binary_hash == h(1)
        && !e.binary_mismatch
}

/// R7.1 criterion 3 and R5.3 criterion 17, restated: every fact of the check.
fn certifying(f: &CheckFacts) -> bool {
    f.produced
        && f.checker_pinned
        && f.signature_pinned
        && f.bound_to_local_print
        && f.accepted
        && f.complete
        && f.stored
        && f.options_listed
        && f.assumptions_asserted
        && f.in_fragment
        && f.no_hole
}

fn session_config(
    certify: bool,
    certify_all: bool,
    local_jobs: u64,
    seeds: u64,
    policies: (bool, bool),
    limits: (u64, u64),
) -> frontend::Config {
    frontend::Config {
        local_jobs,
        seeds, portfolio: 0, hardness: dp_core::race::HardnessRule::EveryEscalated, max_open: usize::MAX, race_limit: 0,
        fast_remote: false,
        certify,
        cert_limits: dp_core::certification::Limits { proof: limits.0, check: limits.1 },
        local_racer: false,
        job_margin: 10,
        goal_limit: 0,
        silence_limit: 0,
        beat_period: u64::MAX,
        certify_all,
        fallback_unresolved: policies.0,
        stop_on_invalid: policies.1,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
        empty_imports_hash: h(0),
    }
}

fn context_of(e: &Evidence, certify_all: bool) -> Context {
    Context {
        certify_all,
        import_mark: false,
        local_task_hash: e.local_task_hash,
        task_count: e.task_count,
        empty_imports_hash: h(0),
        local_binary_mismatch: e.binary_mismatch,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
    }
}

/// What the routes of a Session's proof labels were.
#[derive(Default, Debug)]
struct Routes {
    standalone_local: u64,
    standalone_remote: u64,
    standalone_cache: u64,
    certified: u64,
    /// A reported proof that was sent for its certificate.
    sent_to_certify: u64,
    /// A checker run that certified nothing.
    not_certified: u64,
    /// A certification that the machine gave up at one of its deadlines
    /// (R5.1 criteria 3 and 6, R5.3 criterion 6).
    late: u64,
}

/// Runs a Session and checks, at every step, that a proof label has one of
/// the two routes behind it. Returns the routes that were taken.
fn check_session(
    inputs: &[Input],
    certify: bool,
    certify_all: bool,
    local_jobs: u64,
    seeds: u64,
    // The fallback `unresolved` and the invalid-answer policy `stop`.
    policies: (bool, bool),
    // The time limits of a certification (R5.1): from its start to the
    // proof deadline, and from there to the certification deadline; zero
    // is no limit.
    limits: (u64, u64),
) -> Result<Routes, TestCaseError> {
    let cfg = session_config(certify, certify_all, local_jobs, seeds, policies, limits);
    let mut state = FrontEnd::init(&cfg);
    let mut routes = Routes::default();
    for input in inputs {
        let before = state.clone();
        let out = frontend::step(state, *input);
        state = out.state;
        // The Verdicts that this step recorded.
        let new: Vec<_> = state.verdicts.entries.iter().filter(|v| !before.verdicts.entries.contains(v)).copied().collect();
        prop_assert!(new.len() <= 1, "one step recorded {} Verdicts", new.len());
        // Every Verdict that was there is there, unchanged.
        for v in &before.verdicts.entries {
            prop_assert!(state.verdicts.entries.contains(v), "a Verdict changed or was lost: {:?}", v);
        }
        let valid: Vec<u64> = out
            .effects
            .iter()
            .filter_map(|e| match e {
                Effect::Answer { rid, reply: Reply::Valid } => Some(*rid),
                _ => None,
            })
            .collect();
        prop_assert!(valid.len() <= 1);
        let place = |rid: u64| before.calls.iter().find(|c| c.rid == rid).map(|c| c.place);
        let goal = |rid: u64| before.calls.iter().find(|c| c.rid == rid).map(|c| c.goal);
        let cert = |rid: u64| before.calls.iter().find(|c| c.rid == rid).and_then(|c| c.cert);

        for verdict in &new {
            match verdict.label {
                // Route (a): a Result that meets every condition of
                // criterion 2, received in this step.
                Label::ProvedStandalone => {
                    prop_assert!(!certify_all, "proved-standalone with certify-all on");
                    let (rid, e) = match input {
                        Input::LocalRun { rid, evidence, .. } => {
                            routes.standalone_local += 1;
                            (*rid, evidence)
                        }
                        Input::RemoteResult { rid, evidence, signature_valid, registered, revoked, imports_consistent, .. } => {
                            prop_assert!(*signature_valid && *registered && !*revoked && *imports_consistent, "a Result that is not authentic proved: {:?}", input);
                            prop_assert_eq!(place(*rid), Some(Place::Remote));
                            routes.standalone_remote += 1;
                            (*rid, evidence)
                        }
                        Input::CacheHit { rid, evidence, remote, .. } => {
                            if let Some(f) = remote {
                                prop_assert!(
                                    f.signature_valid && f.registered && !f.revoked && f.submitted && f.limits_consistent && f.imports_consistent,
                                    "a stored Result that is not authentic proved: {:?}", f
                                );
                            }
                            prop_assert_eq!(place(*rid), Some(Place::Printing));
                            routes.standalone_cache += 1;
                            (*rid, evidence)
                        }
                        other => return Err(TestCaseError::fail(format!("proved-standalone recorded on {other:?}"))),
                    };
                    prop_assert!(meets_criterion_2(e, certify_all), "proved-standalone without criterion 2: {:?}", e);
                    prop_assert_eq!(goal(rid), Some(verdict.goal), "the Verdict is of another Goal than the call's");
                    prop_assert_eq!(&valid, &vec![rid]);
                }
                // Route (b): a checker run of this step with every fact,
                // on a call that was waiting for its certificate.
                Label::Certified => {
                    prop_assert!(certify, "certified with certification off");
                    let Input::Certificate { now, rid, run, facts } = input else {
                        return Err(TestCaseError::fail(format!("certified recorded on {input:?}")));
                    };
                    prop_assert!(certifying(facts), "certified without every fact of the check: {:?}", facts);
                    // R5.3 criterion 17: by the certification deadline.
                    prop_assert!(cert(*rid).is_some_and(|c| *now <= c.by.label), "certified after the certification deadline");
                    prop_assert!(matches!(place(*rid), Some(Place::Certifying | Place::Remote)));
                    prop_assert!(cert(*rid).is_some_and(|c| c.run == *run && c.proved));
                    prop_assert_eq!(goal(*rid), Some(verdict.goal));
                    prop_assert_eq!(&valid, &vec![*rid]);
                    routes.certified += 1;
                }
                Label::NonProof(_) => return Err(TestCaseError::fail("a Verdict without a proof label was recorded")),
            }
        }
        // why3find is told `valid` only for a Goal with a proof-labelled
        // Verdict, recorded now or before.
        for rid in &valid {
            let goal = goal(*rid).expect("an answered call was open");
            prop_assert!(
                state.verdicts.entries.iter().any(|v| v.goal == goal && matches!(v.label, Label::ProvedStandalone | Label::Certified)),
                "a valid answer without a proof-labelled Verdict"
            );
        }
        // A Result that needs certification gets nothing but certified,
        // checked-incomplete or unchecked (R7.1 criterion 4): the checker
        // run that does not certify answers with no proof.
        if let Input::Certificate { now, rid, run, facts } = input {
            // (A Session that has ended discards everything, a checker
            // run that was still under way included.)
            let late = matches!(out.log[..], [dp_core::machine::LogEntry::Late { .. }]);
            if late {
                // Of a Race that has ended: for the log only.
                prop_assert!(new.is_empty() && valid.is_empty() && out.effects.is_empty());
                prop_assert!(before.past.iter().any(|c| c.rid == *rid && c.cert.is_some_and(|c| c.run == *run)));
            } else if out.action == dp_core::trace::TlaAction::Certificate {
                let cert = cert(*rid).expect("a certification that went on");
                prop_assert_eq!(cert.run, *run);
                // Only with proofs that came in time, and with the
                // checker's outcome by the certification deadline.
                let in_time = *now <= cert.by.label;
                let certifies = certifying(facts) && cert.proved && in_time;
                prop_assert_eq!(valid.contains(rid), certifies);
                if !certifies {
                    prop_assert!(new.is_empty());
                    routes.not_certified += 1;
                }
            } else {
                prop_assert!(new.is_empty() && valid.is_empty(), "a checker run for a call that awaits none had an effect");
            }
        }
        // A certification that is given up at a deadline gives no label
        // and no proof answer in that step.
        let overdue = out.log.iter().filter(|l| matches!(l, dp_core::machine::LogEntry::Uncertified { .. })).count() as u64;
        if overdue > 0 {
            prop_assert!(new.is_empty() && valid.is_empty(), "a deadline of certification gave a proof label");
        }
        routes.late += overdue;
        let asked = out.effects.iter().filter(|e| matches!(e, Effect::Certify { .. })).count() as u64;
        routes.sent_to_certify += asked;
        // Certification is asked for only where it is on.
        prop_assert!(certify || asked == 0, "a certificate was asked for with certification off");
    }
    // With certify-all on every proof label is certified; in the legacy
    // configuration (certification off) every proof label is
    // proved-standalone (P7.12.2).
    for v in &state.verdicts.entries {
        prop_assert!(!certify_all || v.label == Label::Certified, "certify-all: {:?}", v);
        prop_assert!(certify || v.label == Label::ProvedStandalone, "legacy: {:?}", v);
    }
    Ok(routes)
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("property_1", 1500))]

    /// Property 1: proof labels come only from the two routes. For any
    /// Session with a Result_Cache and certification on or off, certify-all
    /// on or off: proved-standalone exactly from a Result that meets every
    /// condition of R7.1 criterion 2; certified only from a checker run
    /// with every fact of the check; a Result that needs certification gets
    /// certified, checked-incomplete or unchecked; with certify-all every
    /// proof label is certified; in the legacy configuration every proof
    /// label is proved-standalone.
    #[test]
    fn property_1_proof_label_routes(
        inputs in full_session(),
        certify in any::<bool>(),
        certify_all in any::<bool>(),
        local_jobs in 0u64..3,
        seeds in 0u64..4,
        e in evidence(),
        facts in check_facts(),
        policies in any::<(bool, bool)>(),
        limits in prop_oneof![Just((0u64, 0u64)), (0u64..6, 0u64..6), (0u64..40, 0u64..40)],
    ) {
        // The labelling functions, on any Result and any checker run.
        for all in [false, true] {
            let got = label(e.fields, &context_of(&e, all));
            prop_assert_eq!(got == Label::ProvedStandalone, meets_criterion_2(&e, all), "{:?}", e);
            prop_assert!(got != Label::Certified);
            prop_assert_eq!(cache_label(e.fields, &context_of(&e, all)), got);
            if e.fields.answer == ProverAnswer::Valid && got != Label::ProvedStandalone {
                // A reported proof that is not proved-standalone needs its certificate.
                prop_assert_eq!(got, Label::NonProof(Outcome::Unchecked));
            }
        }
        let checked = label_from_checker_output(facts, e.task_count, 1);
        prop_assert_eq!(checked == Label::Certified, certifying(&facts) && e.task_count <= 1);
        prop_assert!(matches!(
            checked,
            Label::Certified | Label::NonProof(Outcome::CheckedIncomplete) | Label::NonProof(Outcome::Unchecked)
        ));
        // A Session. Certify-all needs certification to be on (validate_config).
        let certify = certify || certify_all;
        check_session(&inputs, certify, certify_all, local_jobs, seeds, policies, limits)?;
    }
}

/// The umbrella test reaches what it is about: over a fixed set of
/// generated Sessions, each route to a proof label is taken, in each
/// configuration that allows it, and checker runs that certify nothing occur.
#[test]
fn the_generated_sessions_take_every_route() {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let mut legacy = Routes::default();
    let mut certifying_sessions = Routes::default();
    let mut all = Routes::default();
    let mut delayed = Routes::default();
    let add = |total: &mut Routes, r: Routes| {
        total.standalone_local += r.standalone_local;
        total.standalone_remote += r.standalone_remote;
        total.standalone_cache += r.standalone_cache;
        total.certified += r.certified;
        total.sent_to_certify += r.sent_to_certify;
        total.not_certified += r.not_certified;
    };
    for i in 0..1500u64 {
        let inputs = full_session().new_tree(&mut runner).unwrap().current();
        let (local_jobs, seeds) = (1 + i % 2, 1 + i % 3);
        let policies = (i % 5 == 0, i % 7 == 0);
        add(&mut legacy, check_session(&inputs, false, false, local_jobs, seeds, policies, (0, 0)).unwrap());
        add(&mut certifying_sessions, check_session(&inputs, true, false, local_jobs, seeds, policies, (0, 0)).unwrap());
        add(&mut all, check_session(&inputs, true, true, local_jobs, seeds, policies, (0, 0)).unwrap());
        // The same Sessions with deadlines of certification, certify-all
        // off and on: delays take proof labels away and give none.
        for (certify_all, limits) in [(false, (3 + i % 9, 2 + i % 5)), (true, (2 + i % 7, 1 + i % 4))] {
            let with = check_session(&inputs, true, certify_all, local_jobs, seeds, policies, limits).unwrap();
            delayed.certified += with.certified;
            delayed.late += with.late;
            delayed.not_certified += with.not_certified;
            delayed.sent_to_certify += with.sent_to_certify;
        }
    }
    if std::env::var_os("DP_SHOW_ROUTES").is_some() {
        eprintln!("legacy {legacy:?}\ncertifying {certifying_sessions:?}\ncertify-all {all:?}");
    }
    // Legacy: all three sources of proved-standalone, and no certificate.
    assert!(legacy.standalone_local > 20 && legacy.standalone_remote > 5 && legacy.standalone_cache > 5, "{legacy:?}");
    assert_eq!((legacy.certified, legacy.sent_to_certify), (0, 0), "{legacy:?}");
    // Certification on: both routes, and checker runs that do not certify.
    let c = &certifying_sessions;
    assert!(c.standalone_local > 20 && c.certified > 5 && c.sent_to_certify > c.certified && c.not_certified > 0, "{c:?}");
    // Certify-all: the second route alone.
    assert_eq!((all.standalone_local, all.standalone_remote, all.standalone_cache), (0, 0, 0), "{all:?}");
    assert!(all.certified > 20 && all.not_certified > 0, "{all:?}");
    // With deadlines: some certifications still end in time, some are
    // given up at a deadline and give no label, and no more is certified
    // than without deadlines.
    assert!(delayed.certified > 5 && delayed.late > 0, "{delayed:?}");
    assert!(delayed.certified < certifying_sessions.certified + all.certified, "{delayed:?}");
}
