// Feature: creusot-distributed-proving, Property 6: Easy goals stay local
// P-ID: P1.2.1, P1.2.2, P1.2.3, P1.2.4, P1.2.5, P1.2.7

//! Tests of escalation (R1.2): the decision functions of `escalation.rs`
//! against their definitions, and the Front_End machine over generated
//! Sessions, watched from outside by its inputs and effects.
//!
//! The Result_Cache is looked up per prover call, so the machine learns of
//! an entry when the call that finds it arrives: P1.2.3 and case (a) of
//! P1.2.4 are checked from the hit on.

use std::collections::{BTreeMap, BTreeSet};

use dp_core::{
    escalation::{cache_excludes, escalate, FastRun, Route},
    frontend::{self, of_strategy, Config, Effect, FrontEnd, Input, Pass, Place, Reply, Run, StrategyStep},
    labels::{Outcome, ProverAnswer},
    machine::{LogEntry, Machine},
    verdict::{Label, UnpatchedSolver},
};
use dp_testkit::gen::session_events::{check_facts, evidence, full_session, h, strategy_session};
use proptest::{prelude::*, test_runner::TestCaseError};

const LABELS: [Label; 7] = [
    Label::ProvedStandalone,
    Label::Certified,
    Label::NonProof(Outcome::StandaloneInvalid),
    Label::NonProof(Outcome::CheckedIncomplete),
    Label::NonProof(Outcome::Unchecked),
    Label::NonProof(Outcome::Timeout),
    Label::NonProof(Outcome::Failed),
];

fn is_proof(label: Label) -> bool {
    matches!(label, Label::ProvedStandalone | Label::Certified)
}

fn labels() -> impl Strategy<Value = Vec<Label>> {
    // Proof labels are rare, so that the other answer occurs too.
    let one = prop_oneof![1 => 0usize..2, 5 => 2usize..7].prop_map(|k| LABELS[k]);
    proptest::collection::vec(one, 0..6)
}

fn runs() -> impl Strategy<Value = Vec<FastRun>> {
    let one = prop_oneof![
        1 => Just(FastRun::Running),
        1 => Just(FastRun::Certifying),
        1 => (0usize..2).prop_map(|k| FastRun::Ended(LABELS[k])),
        8 => (2usize..7).prop_map(|k| FastRun::Ended(LABELS[k])),
    ];
    proptest::collection::vec(one, 0..6)
}

/// The route of a Goal, from the text of R1.2.
fn expected_route(cached: bool, runs: &[FastRun]) -> Route {
    let proved = runs.iter().any(|r| matches!(r, FastRun::Ended(l) if is_proof(*l)));
    let going_on = runs.iter().any(|r| matches!(r, FastRun::Running | FastRun::Certifying));
    match (cached, proved, going_on) {
        (true, _, _) => Route::Cached,
        (false, true, _) => Route::Kept,
        (false, false, true) => Route::Open,
        (false, false, false) => Route::Escalated,
    }
}

const STEPS: [StrategyStep; 4] =
    [StrategyStep::Fast, StrategyStep::Parallel, StrategyStep::ParallelLong, StrategyStep::Replay];

/// The limits of the calls of a strategy under a budget (P1.2.5).
fn check_limits(budget: Option<u64>, micros: u64) -> Result<(), TestCaseError> {
    for step in STEPS {
        let (pass, limit) = of_strategy(step, budget, micros);
        prop_assert_eq!(pass == Pass::Fast, step == StrategyStep::Fast);
        let expected = match (step, budget) {
            (StrategyStep::Fast, Some(b)) => micros.min(b),
            _ => micros,
        };
        prop_assert_eq!(limit, expected);
    }
    Ok(())
}

#[derive(Clone, Copy, Debug)]
struct Options {
    certify: bool,
    certify_all: bool,
    local_jobs: u64,
    seeds: u64,
    local_racer: bool,
    fallback_unresolved: bool,
}

fn options() -> impl Strategy<Value = Options> {
    (0u8..3, 0u64..3, 0u64..3, any::<bool>(), any::<bool>()).prop_map(
        |(certification, local_jobs, seeds, local_racer, fallback_unresolved)| Options {
            // Certify-all needs certification (validate_config).
            certify: certification > 0,
            certify_all: certification > 1,
            local_jobs,
            seeds,
            local_racer,
            fallback_unresolved,
        },
    )
}

fn config(o: Options) -> Config {
    Config { partitioning: false,
        local_jobs: o.local_jobs,
        seeds: o.seeds, portfolio: 0, hardness: dp_core::race::HardnessRule::EveryEscalated, max_open: usize::MAX, race_limit: 0,
        fast_remote: false,
        job_margin: 10,
        goal_limit: 0,
        cert_limits: dp_core::certification::Limits { proof: 0, check: 0 },
        local_racer: o.local_racer,
        certify: o.certify,
        silence_limit: 0,
        beat_period: u64::MAX,
        certify_all: o.certify_all,
        fallback_unresolved: o.fallback_unresolved,
        stop_on_invalid: false,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
        empty_imports_hash: h(0),
        sharing: false,
    }
}

/// What a Session did, so that a test can see that it did something.
#[derive(Default, Debug)]
struct Seen {
    kept_standalone: u64,
    kept_certified: u64,
    cached: u64,
    submitted: u64,
    /// Goals submitted after a fast run reported a proof that its checker
    /// run did not certify.
    uncertified_then_submitted: u64,
    /// Calls after the Local_Fast_Pass that ran here although there was a
    /// Cluster, because their Goal was not escalated.
    held_back: u64,
}

/// Runs a Session and checks P1.2.1 to P1.2.4 and P1.2.7 at every step.
fn check_session(inputs: &[Input], o: Options) -> Result<Seen, TestCaseError> {
    let mut state = FrontEnd::init(&config(o));
    let mut seen = Seen::default();
    // The calls that are open: their Goal, and whether they belong to the
    // Local_Fast_Pass, which a call for a Goal that left the machine does
    // not.
    let mut open: BTreeMap<u64, (u64, bool)> = BTreeMap::new();
    let mut cached: BTreeSet<u64> = BTreeSet::new();
    let mut kept: BTreeSet<u64> = BTreeSet::new();
    let mut submitted: BTreeSet<u64> = BTreeSet::new();
    // Fast runs that reported a proof and wait for the checker.
    let mut reported: BTreeSet<u64> = BTreeSet::new();
    let mut uncertified: BTreeSet<u64> = BTreeSet::new();
    for input in inputs {
        let before = state.clone();
        let out = frontend::step(state, *input);
        state = out.state;

        if let Input::ProverCall { rid, goal, pass, .. } = input {
            if out.effects.contains(&Effect::Print { rid: *rid }) {
                let fast = *pass == Pass::Fast && !before.routes.escalated.contains(goal);
                open.insert(*rid, (*goal, fast));
                // The fast pass of an escalated Goal has ended: nothing of
                // the Goal belongs to it any more.
                let pass = state.calls.iter().find(|c| c.rid == *rid).map(|c| c.pass);
                prop_assert_eq!(pass, Some(if fast { Pass::Fast } else { Pass::Later }));
            }
        }
        // With certify-all an accepted fast run that reports a proof is
        // certified here, at once (P1.2.7).
        if let (Input::LocalRun { rid, evidence, .. }, Some((_, true))) =
            (input, input_call(input).and_then(|r| open.get(&r)))
        {
            let accepted = out.log.iter().any(|l| matches!(l, LogEntry::Lost { .. } | LogEntry::Proved { .. }));
            if o.certify_all && accepted && evidence.fields.answer == ProverAnswer::Valid {
                prop_assert!(
                    out.effects.contains(&Effect::Certify { rid: *rid, run: Run::Own, local: true }),
                    "a reported proof of the fast pass was not certified here: {:?}", out.effects
                );
                reported.insert(*rid);
            }
        }
        if let Input::Certificate { rid, .. } = input {
            if reported.remove(rid) {
                if let Some((goal, _)) = open.get(rid) {
                    uncertified.insert(*goal);
                }
            }
        }

        for effect in &out.effects {
            match effect {
                Effect::Submit { rid, .. } | Effect::Certify { rid, local: false, .. } => {
                    let (goal, fast) = open[rid];
                    prop_assert!(!fast, "a call of the fast pass left the machine");
                    prop_assert!(!kept.contains(&goal), "P1.2.1: goal {} was proved by its fast pass", goal);
                    prop_assert!(!cached.contains(&goal), "P1.2.3: goal {} was proved by the cache", goal);
                    prop_assert!(
                        !open.iter().any(|(_, (g, fast))| *g == goal && *fast),
                        "P1.2.2: the fast pass of goal {} has not ended", goal
                    );
                    if submitted.insert(goal) {
                        seen.submitted += 1;
                        seen.uncertified_then_submitted += u64::from(uncertified.contains(&goal));
                    }
                }
                Effect::StartLocal { rid } => {
                    let (goal, fast) = open[rid];
                    let was_queued = before.calls.iter().any(|c| c.rid == *rid && c.place == Place::Queued);
                    prop_assert!(
                        !fast || was_queued || !cached.contains(&goal),
                        "P1.2.3: a fast pass started for goal {}, which the cache proved", goal
                    );
                    seen.held_back += u64::from(!fast && state.cluster && !state.routes.escalated.contains(&goal));
                }
                _ => {}
            }
        }
        for effect in &out.effects {
            let Effect::Answer { rid, reply } = effect else { continue };
            let (goal, fast) = open.remove(rid).expect("an answer to an open call");
            reported.remove(rid);
            if *reply != Reply::Valid {
                continue;
            }
            match input {
                Input::CacheHit { .. } if !kept.contains(&goal) && !before.routes.escalated.contains(&goal) => {
                    seen.cached += u64::from(cached.insert(goal));
                }
                Input::LocalRun { .. } | Input::Certificate { .. } if fast => {
                    // The other half of P1.2.1: what was submitted before.
                    prop_assert!(!submitted.contains(&goal), "P1.2.1: goal {} had been submitted", goal);
                    if !cached.contains(&goal) && kept.insert(goal) {
                        match input {
                            Input::LocalRun { .. } => seen.kept_standalone += 1,
                            _ => seen.kept_certified += 1,
                        }
                    }
                }
                _ => {}
            }
        }

        // P1.2.4: the machine's routes are those that were seen, no Goal
        // has two, and a route that is settled stays.
        let routes = &state.routes;
        prop_assert!(routes.cached.iter().eq(cached.iter()), "{:?} but {:?}", routes.cached, cached);
        prop_assert!(routes.kept.iter().eq(kept.iter()), "{:?} but {:?}", routes.kept, kept);
        prop_assert!(submitted.iter().all(|g| routes.escalated.contains(g)));
        prop_assert!(before.routes.escalated.iter().all(|g| routes.escalated.contains(g)));
        for goal in &state.goals {
            let count = [&routes.cached, &routes.kept, &routes.escalated].iter().filter(|r| r.contains(goal)).count();
            prop_assert!(count <= 1, "goal {} has {} routes", goal, count);
            // A Goal has its route once a later pass asks for it and its
            // fast pass has ended.
            if let Input::PrintFacts { rid, task_count: 1, .. } = input {
                let later = before.calls.iter().any(|c| {
                    c.rid == *rid && c.goal == *goal && c.pass == Pass::Later && c.place == Place::Printing
                });
                let pass_open = before.calls.iter().any(|c| c.goal == *goal && c.pass == Pass::Fast);
                if later && !pass_open && before.phase == frontend::Phase::Running {
                    prop_assert_eq!(count, 1, "goal {} has no route", goal);
                }
            }
        }
    }
    Ok(seen)
}

/// The call that an input is about, for the inputs that end a run.
fn input_call(input: &Input) -> Option<u64> {
    match input {
        Input::LocalRun { rid, .. } => Some(*rid),
        _ => None,
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_escalation", 2000))]

    // P-ID: P1.2.1, P1.2.2, P1.2.4, P1.2.7
    #[test]
    fn the_route_is_the_one_that_the_requirement_gives(cached in any::<bool>(), runs in runs()) {
        prop_assert_eq!(escalate(cached, &runs), expected_route(cached, &runs), "{:?}", runs);
    }

    // P-ID: P1.2.3
    #[test]
    fn the_cache_excludes_exactly_with_a_proof_label(labels in labels()) {
        prop_assert_eq!(cache_excludes(&labels), labels.iter().any(|l| is_proof(*l)));
    }

    // P-ID: P1.2.5
    #[test]
    fn no_limit_of_the_fast_pass_is_above_the_budget(budget in prop::option::of(0u64..20), micros in 0u64..20) {
        check_limits(budget, micros)?;
    }

    // P-ID: P1.2.1, P1.2.2, P1.2.3, P1.2.4, P1.2.7
    #[test]
    fn sessions_with_inputs_in_any_order_escalate_as_required(inputs in full_session(), o in options()) {
        check_session(&inputs, o)?;
    }

    // P-ID: P1.2.1, P1.2.2, P1.2.3, P1.2.4, P1.2.7
    #[test]
    fn sessions_of_the_strategy_escalate_as_required(inputs in strategy_session(), o in options()) {
        check_session(&inputs, o)?;
    }

    /// Property 6: easy goals stay local. For any Session, with certify-all
    /// on or off: a Goal that the Local_Fast_Pass or the Result_Cache
    /// proves is never submitted; every other Goal is submitted only after
    /// its Local_Fast_Pass ended and its reported proofs were certified on
    /// this machine and labelled; a Goal has one route; and no call of the
    /// Local_Fast_Pass has a limit above the budget.
    #[test]
    fn property_6_easy_goals_stay_local(
        strategy in strategy_session(),
        any_order in full_session(),
        o in options(),
        (cached, runs) in (any::<bool>(), runs()),
        (budget, micros) in (prop::option::of(any::<u64>()), any::<u64>()),
        e in evidence(),
        facts in check_facts(),
    ) {
        prop_assert_eq!(escalate(cached, &runs), expected_route(cached, &runs));
        check_limits(budget, micros)?;
        check_session(&strategy, o)?;
        check_session(&any_order, o)?;
        // One Goal, one fast run, then a call of the parallel pass: it is
        // submitted exactly if the run did not prove the Goal.
        let call = |rid, pass| Input::ProverCall { now: 0, rid, goal: 1, prover: 1, pass, micros: 5 };
        let print = |rid| Input::PrintFacts { now: 0, rid, task_count: 1 };
        let cfg = config(Options { local_jobs: 1, seeds: 1, ..o });
        let mut state = FrontEnd::init(&cfg);
        let mut effects = Vec::new();
        let mut proved = false;
        for input in [
            Input::SessionStart { now: 0, cluster: true },
            Input::GoalAnnounced { now: 0, goal: 1 },
            call(1, Pass::Fast), print(1),
            Input::LocalRun { now: 0, rid: 1, evidence: e },
            Input::Proof { now: 0, rid: 1, run: Run::Own },
            Input::Certificate { now: 0, rid: 1, run: Run::Own, facts },
            call(2, Pass::Later), print(2),
        ] {
            let out = frontend::step(state, input);
            state = out.state;
            effects = out.effects;
            proved |= effects.contains(&Effect::Answer { rid: 1, reply: Reply::Valid });
        }
        prop_assert_eq!(effects.contains(&submit(2)), !proved);
        prop_assert_eq!(effects.contains(&Effect::StartLocal { rid: 2 }), proved || o.local_racer);
    }
}

/// The generated Sessions reach what the properties are about.
#[test]
fn the_generated_sessions_take_every_route() {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let mut totals = [Seen::default(), Seen::default()];
    for i in 0..600u64 {
        let inputs = strategy_session().new_tree(&mut runner).unwrap().current();
        for (total, certify_all) in totals.iter_mut().zip([false, true]) {
            let o = Options {
                certify: certify_all, certify_all, local_jobs: 2, seeds: 1 + i % 2,
                local_racer: false, fallback_unresolved: i % 2 == 0,
            };
            let seen = check_session(&inputs, o).unwrap();
            total.kept_standalone += seen.kept_standalone;
            total.kept_certified += seen.kept_certified;
            total.cached += seen.cached;
            total.submitted += seen.submitted;
            total.uncertified_then_submitted += seen.uncertified_then_submitted;
            total.held_back += seen.held_back;
        }
    }
    let [plain, all] = &totals;
    assert!(plain.kept_standalone > 50 && plain.cached > 10 && plain.submitted > 50 && plain.held_back > 50, "{plain:?}");
    assert_eq!(plain.kept_certified, 0, "{plain:?}");
    assert!(all.kept_certified > 50 && all.submitted > 50 && all.uncertified_then_submitted > 10, "{all:?}");
    assert_eq!(all.kept_standalone, 0, "{all:?}");
}

/// With `fast_remote` the project has no Local_Fast_Pass: the calls of
/// why3find's first pass go to the Cluster too.
#[test]
fn a_project_without_a_local_fast_pass_escalates_at_once() {
    let mut cfg = config(Options {
        certify: false, certify_all: false, local_jobs: 1, seeds: 1, local_racer: false, fallback_unresolved: false,
    });
    cfg.fast_remote = true;
    let mut state = FrontEnd::init(&cfg);
    let mut effects = Vec::new();
    for input in [
        Input::SessionStart { now: 0, cluster: true },
        Input::GoalAnnounced { now: 0, goal: 1 },
        Input::ProverCall { now: 0, rid: 1, goal: 1, prover: 1, pass: Pass::Fast, micros: 5 },
        Input::PrintFacts { now: 0, rid: 1, task_count: 1 },
    ] {
        let out = frontend::step(state, input);
        state = out.state;
        effects = out.effects;
    }
    assert_eq!(effects, vec![submit(1)]);
}

/// The first Job of the race of a call, when there is no Portfolio.
fn submit(rid: u64) -> Effect {
    Effect::Submit { rid, seed: 0, config: 0, hard: false }
}

// ---- The Local_Fast_Pass in certify-all mode (R1.2 criteria 8 and 9, P1.2.7)

use dp_core::verdict::{CheckFacts, ResultFields};

/// A proof of the Goal as printed here, by the Unpatched_Solver 1.
fn fast_proof(answer: ProverAnswer) -> frontend::Evidence {
    let fields = ResultFields {
        answer,
        task_hash: h(7),
        partition: false,
        imports: 0,
        imports_hash: h(0),
        prover: 1,
        version: 1,
        binary_hash: h(1),
    };
    frontend::Evidence { fields, local_task_hash: h(7), task_count: 1, binary_mismatch: false, unmarked: false }
}

const CHECKED: CheckFacts = CheckFacts {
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

/// A certify-all Session with a Cluster in which the first pass ran the
/// call 1 on the Goal 1 with this answer, and every effect up to there.
fn after_the_fast_run(answer: ProverAnswer) -> (frontend::State, Vec<Effect>) {
    let cfg = config(Options {
        certify: true, certify_all: true, local_jobs: 1, seeds: 1, local_racer: false, fallback_unresolved: false,
    });
    let mut state = FrontEnd::init(&cfg);
    let mut effects = Vec::new();
    for input in [
        Input::SessionStart { now: 0, cluster: true },
        Input::GoalAnnounced { now: 0, goal: 1 },
        Input::ProverCall { now: 0, rid: 1, goal: 1, prover: 1, pass: Pass::Fast, micros: 5 },
        Input::PrintFacts { now: 0, rid: 1, task_count: 1 },
        Input::LocalRun { now: 3, rid: 1, evidence: fast_proof(answer) },
    ] {
        let out = frontend::step(state, input);
        state = out.state;
        effects.extend(out.effects);
    }
    (state, effects)
}

/// What a call of a later pass on the Goal 1 does: the effects of its
/// print.
fn later_call(state: frontend::State) -> Vec<Effect> {
    let called = frontend::step(state, Input::ProverCall { now: 20, rid: 2, goal: 1, prover: 1, pass: Pass::Later, micros: 5 });
    frontend::step(called.state, Input::PrintFacts { now: 20, rid: 2, task_count: 1 }).effects
}

/// R1.2 criterion 8, P1.2.7: in certify-all mode a proof of the
/// Local_Fast_Pass is certified on this machine before anything of its
/// Goal is submitted, and with the label certified the Goal stays here:
/// what a later pass asks for it runs here too, with a Cluster there.
// P-ID: P1.2.7
#[test]
fn in_certify_all_mode_a_fast_pass_proof_that_is_certified_here_keeps_its_goal_local() {
    let (state, effects) = after_the_fast_run(ProverAnswer::Valid);
    // The certificate is asked for on this machine, and nothing is
    // submitted and nothing answered meanwhile.
    assert_eq!(effects, vec![Effect::Print { rid: 1 }, Effect::StartLocal { rid: 1 }, Effect::Certify { rid: 1, run: Run::Own, local: true }]);
    assert!(state.verdicts.entries.is_empty() && state.routes.escalated.is_empty());
    let proved = frontend::step(state, Input::Proof { now: 4, rid: 1, run: Run::Own });
    assert_eq!(proved.effects, vec![Effect::Check { rid: 1, run: Run::Own }]);
    let out = frontend::step(proved.state, Input::Certificate { now: 5, rid: 1, run: Run::Own, facts: CHECKED });
    assert_eq!(out.effects, vec![Effect::Answer { rid: 1, reply: Reply::Valid }]);
    assert_eq!(out.log, vec![LogEntry::Certified { call: 1 }]);
    assert_eq!(out.state.verdicts.entries[0].label, Label::Certified);
    assert_eq!((out.state.routes.kept.clone(), out.state.routes.escalated.clone()), (vec![1], vec![]));
    // The Goal is never submitted in this Session.
    let later = later_call(out.state);
    assert!(!later.iter().any(|e| matches!(e, Effect::Submit { .. })), "{later:?}");
}

/// R1.2 criterion 9, P1.2.7: the Goal escalates only when every proof of
/// its Local_Fast_Pass ended unchecked or checked-incomplete, and when
/// there was none. Each way in which the certification gives no label
/// certified: a fact of the check that fails (unchecked), an acceptance
/// with steps taken on trust (checked-incomplete), and no proof from the
/// producer. Nothing of the Goal is submitted before that label.
// P-ID: P1.2.7, P1.2.2
#[test]
fn in_certify_all_mode_only_unchecked_and_checked_incomplete_fast_pass_proofs_escalate() {
    let one_fails = |k: usize| {
        let mut bits = [true; 10];
        bits[k] = false;
        let [produced, checker_pinned, signature_pinned, bound_to_local_print, accepted, complete, stored, options_listed, assumptions_asserted, in_fragment] =
            bits;
        CheckFacts {
            produced,
            checker_pinned,
            signature_pinned,
            bound_to_local_print,
            accepted,
            complete,
            stored,
            options_listed,
            assumptions_asserted,
            in_fragment,
        }
    };
    let mut outcomes = BTreeSet::new();
    for k in 0..10 {
        let (state, _) = after_the_fast_run(ProverAnswer::Valid);
        let proved = frontend::step(state, Input::Proof { now: 4, rid: 1, run: Run::Own }).state;
        let out = frontend::step(proved, Input::Certificate { now: 5, rid: 1, run: Run::Own, facts: one_fails(k) });
        // No proof answer, no Verdict, and nothing submitted by this step.
        assert_eq!(out.effects, vec![Effect::Answer { rid: 1, reply: Reply::Unknown }], "fact {k}");
        let [LogEntry::Lost { call: 1, outcome }] = out.log[..] else { panic!("fact {k}: {:?}", out.log) };
        assert!(matches!(outcome, Outcome::Unchecked | Outcome::CheckedIncomplete), "fact {k}: {outcome:?}");
        outcomes.insert(format!("{outcome:?}"));
        assert!(out.state.verdicts.entries.is_empty() && out.state.routes.kept.is_empty(), "fact {k}");
        // The Goal is an Escalated_Goal from the next pass on.
        assert_eq!(later_call(out.state), vec![submit(2)], "fact {k}");
    }
    assert_eq!(outcomes.len(), 2, "{outcomes:?}");
    // The producer has no proof: the shell reports a check with no fact.
    let (state, _) = after_the_fast_run(ProverAnswer::Valid);
    let none = CheckFacts { produced: false, accepted: false, complete: false, stored: false, ..CHECKED };
    let out = frontend::step(state, Input::Certificate { now: 4, rid: 1, run: Run::Own, facts: none });
    assert_eq!(out.effects, vec![Effect::Answer { rid: 1, reply: Reply::Unknown }]);
    assert_eq!(later_call(out.state), vec![submit(2)]);
    // No proof in the first pass at all: escalated, whatever the outcome.
    for (answer, reply) in [(ProverAnswer::Unknown, Reply::Unknown), (ProverAnswer::Timeout, Reply::Timeout)] {
        let (state, effects) = after_the_fast_run(answer);
        assert_eq!(effects, vec![Effect::Print { rid: 1 }, Effect::StartLocal { rid: 1 }, Effect::Answer { rid: 1, reply }]);
        assert_eq!(later_call(state), vec![submit(2)], "{answer:?}");
    }
}
