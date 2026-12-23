// Feature: creusot-distributed-proving, Property 1: Proof labels come only from the two routes
// Feature: creusot-distributed-proving, Property 4: Discards are no-ops and handlers are idempotent
// P-ID: P7.1.1, P7.1.3, P1.5.1, P1.5.6, P1.3.2, P1.3.4, P1.3.6, P7.3.1

//! Property tests of the Front_End machine over generated event sequences.
//! The machine is pure, so a whole Session is a fold over its inputs.

use std::collections::{BTreeMap, BTreeSet};

use dp_core::{
    frontend::{step, Call, Config, Effect, Evidence, FrontEnd, Input, Pass, Phase, Racer, Reply, Run, State},
    labels::{Outcome, ProverAnswer},
    machine::{LogEntry, Machine},
    race::{HardnessRule, JobStatus},
    trace::TlaAction,
    verdict::{Label, ResultFields, UnpatchedSolver},
};
use proptest::prelude::*;

use dp_testkit::gen::session_events::{evidence, h, session};

/// The pinned solver: prover 1, version 1, binary hash h(1).
fn config(local_jobs: u64, seeds: u64) -> Config {
    Config { partitioning: false,
        local_jobs,
        seeds, portfolio: 0, hardness: dp_core::race::HardnessRule::EveryEscalated, max_open: usize::MAX, race_limit: 0,
        fast_remote: false,
        certify: false,
        local_racer: false,
        job_margin: 10,
        goal_limit: 0,
        cert_limits: dp_core::certification::Limits { proof: 0, check: 0 },
        silence_limit: 0,
        beat_period: u64::MAX,
        certify_all: false,
        fallback_unresolved: false,
        stop_on_invalid: false,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
        empty_imports_hash: h(0),
        sharing: false,
    }
}

/// The Job number `seed` of a call, whose list is its prover's seeds: no
/// Job is replaced, so each number is that of its entry.
fn submit(rid: u64, seed: u64) -> Effect {
    Effect::Submit { rid, seed, config: seed, hard: false }
}

/// The numbers of the open Jobs of a call.
fn open_jobs(call: &Call) -> Vec<u64> {
    let open = |(_, j): &(usize, &dp_core::race::RaceJob)| j.status == JobStatus::Open;
    call.race.jobs.iter().enumerate().filter(open).map(|(n, _)| n as u64).collect()
}

/// R7.1 criterion 2, restated independently of dp-core, for the context that
/// `config` and the evidence give.
fn standalone(e: &Evidence) -> bool {
    e.fields.answer == ProverAnswer::Valid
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

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_frontend", 2000))]

    #[test]
    fn a_session_keeps_its_promises(
        inputs in session(),
        local_jobs in 0u64..3,
        seeds in 0u64..4,
        local_racer in any::<bool>(),
        fast_remote in any::<bool>(),
        goal_limit in prop_oneof![Just(0u64), 1u64..40],
    ) {
        let mut cfg = config(local_jobs, seeds);
        cfg.goal_limit = goal_limit;
        cfg.local_racer = local_racer;
        cfg.fast_remote = fast_remote;
        let mut state: State = FrontEnd::init(&cfg);
        let mut answered: BTreeSet<u64> = BTreeSet::new();
        let mut open: BTreeSet<u64> = BTreeSet::new();          // calls made and not yet answered
        let mut local: BTreeSet<u64> = BTreeSet::new();         // calls with a local solver
        let mut goal_of: BTreeMap<u64, u64> = BTreeMap::new();

        for input in inputs {
            let before = state.clone();
            // Determinism (P7.3.1).
            let again = step(state.clone(), input);
            let out = step(state, input);
            prop_assert_eq!(&out.state, &again.state);
            prop_assert_eq!(&out.effects, &again.effects);
            prop_assert_eq!(out.action, again.action);

            // A discard is a no-op (P1.5.6); a finished Session discards everything.
            if out.action == TlaAction::Discard {
                prop_assert_eq!(&out.state, &before);
                prop_assert!(out.effects.is_empty());
            }
            if before.phase == Phase::Finished {
                prop_assert_eq!(out.action, TlaAction::Discard);
            }

            // A Result that is not authentic, or not for the Job as it was
            // submitted, changes nothing: its Job stays open for another one
            // (R1.3 criteria 4 and 6, P1.3.2).
            if let Input::RemoteResult { rid, prover, signature_valid, registered, revoked, .. } = input {
                let submitted = before.calls.iter().chain(&before.past).any(|c| c.rid == rid && c.prover == prover);
                if !(signature_valid && registered && submitted) {
                    prop_assert_eq!(out.action, TlaAction::Discard);
                }
                // One of a revoked Worker proves nothing (P1.7.2).
                if revoked {
                    prop_assert_eq!(&out.state.verdicts, &before.verdicts);
                }
            }

            // A local run that ended holds no solver slot any more, whether
            // it was a call's own run or the local member of its race.
            if let Input::LocalRun { rid, .. } = input {
                if out.action != TlaAction::Discard {
                    prop_assert!(local.remove(&rid), "a local run ended that was not started: {}", rid);
                }
            }
            if let Input::ProverCall { rid, goal, .. } = input {
                if out.action != TlaAction::Discard {
                    open.insert(rid);
                    answered.remove(&rid); // the identifier is in use again
                    goal_of.insert(rid, goal);
                }
            }

            let mut proved_now = Vec::new();
            for effect in &out.effects {
                match *effect {
                    Effect::Answer { rid, reply } => {
                        // Each call is answered once, and only if it is open.
                        prop_assert!(open.remove(&rid), "answer for a call that is not open: {rid}");
                        prop_assert!(answered.insert(rid));
                        local.remove(&rid);
                        if reply == Reply::Valid {
                            proved_now.push(rid);
                        }
                    }
                    Effect::StartLocal { rid } => {
                        prop_assert!(open.contains(&rid));
                        prop_assert!(local.insert(rid));
                    }
                    // Certification is off in these Sessions.
                    Effect::Certify { .. } | Effect::Check { .. } | Effect::CancelCertificate { .. } => prop_assert!(false, "certification is off"),
                    // Only a Session on the Cluster talks to the Coordinator.
                    Effect::Beat | Effect::LeaveCluster => prop_assert!(before.cluster),
                    Effect::CancelLocal { rid } => {
                        prop_assert!(local.remove(&rid), "a local run was cancelled that does not run: {}", rid);
                    }
                    Effect::Submit { .. } => {
                        // Jobs go to the Cluster only while the Session uses it.
                        prop_assert!(before.cluster);
                    }
                    Effect::Print { rid } => prop_assert!(open.contains(&rid)),
                    Effect::CancelJob { .. } => {}
                    // Partitioning is off in these Sessions (P3.5.10).
                    Effect::Split { .. } => prop_assert!(false, "partitioning is off"),
                }
            }
            // Never more local solvers than configured.
            prop_assert!(local.len() as u64 <= local_jobs.max(0));

            // A Valid reply comes only from a run that meets every condition
            // of R7.1 criterion 2 and, from the Cluster, from an authentic
            // Result for an open Job of that call and its prover (P7.1.1,
            // P7.1.3, P1.3.2, P1.3.4, P1.3.6).
            for rid in proved_now {
                match input {
                    Input::LocalRun { rid: r, evidence, .. } => {
                        prop_assert_eq!(r, rid);
                        prop_assert!(standalone(&evidence));
                    }
                    Input::RemoteResult { rid: r, seed, prover, evidence, signature_valid, registered, revoked, velocity, reference_micros, local_micros, imports_consistent, .. } => {
                        prop_assert_eq!(r, rid);
                        prop_assert!(standalone(&evidence));
                        prop_assert!(signature_valid && registered && !revoked);
                        // the import-set hash is the recomputed one (P1.3.7)
                        prop_assert!(imports_consistent);
                        let call = before.calls.iter().find(|c| c.rid == rid).unwrap();
                        prop_assert!(open_jobs(call).contains(&seed));
                        prop_assert_eq!(call.prover, prover);
                        // it names the reference limit of the call, and the
                        // limit that the Worker ran with is the one that
                        // its Calibration gives (P1.4.6)
                        prop_assert_eq!(reference_micros, call.micros);
                        prop_assert_eq!(u128::from(local_micros), u128::from(call.micros) * u128::from(velocity) / 1_000_000);
                    }
                    other => prop_assert!(false, "Valid reply on {other:?}"),
                }
                // The Goal of a proved call has a proof-labelled Verdict.
                let goal = goal_of[&rid];
                prop_assert!(out.state.verdicts.entries.iter().any(|v| v.goal == goal && v.label == Label::ProvedStandalone));
            }

            // Verdicts and Goals only grow, and a Verdict never changes
            // (P1.5.1); at most one Verdict per Goal.
            for v in &before.verdicts.entries {
                prop_assert!(out.state.verdicts.entries.contains(v));
            }
            for g in &before.goals {
                prop_assert!(out.state.goals.contains(g));
            }
            let goals: BTreeSet<u64> = out.state.verdicts.entries.iter().map(|v| v.goal).collect();
            prop_assert_eq!(goals.len(), out.state.verdicts.entries.len());
            // The machine's view of open calls is the one the effects imply.
            let calls: BTreeSet<u64> = out.state.calls.iter().map(|c| c.rid).collect();
            prop_assert_eq!(&calls, &open);

            state = out.state;
        }
    }

    /// Without a failing condition, a run is proved: the fail-safe rule does
    /// not swallow real proofs (P7.1.5).
    #[test]
    fn a_standalone_local_run_is_proved(e in evidence(), goal in 0u64..4, rid in 0u64..6) {
        let mut state = FrontEnd::init(&config(1, 1));
        for input in [
            Input::SessionStart { now: 0, cluster: false },
            Input::GoalAnnounced { now: 0, goal },
            Input::ProverCall { now: 0, rid, goal, prover: 1, pass: Pass::Fast, micros: 5 },
            Input::PrintFacts { now: 0, rid, task_count: 1 },
        ] {
            state = step(state, input).state;
        }
        let out = step(state, Input::LocalRun { now: 1, rid, evidence: e });
        let valid = out.effects.contains(&Effect::Answer { rid, reply: Reply::Valid });
        prop_assert_eq!(valid, standalone(&e));
    }
}

fn run(state: State, inputs: &[Input]) -> (State, Vec<Effect>) {
    let mut state = state;
    let mut effects = Vec::new();
    for input in inputs {
        let out = step(state, *input);
        state = out.state;
        effects.extend(out.effects);
    }
    (state, effects)
}

fn good() -> Evidence {
    Evidence {
        fields: ResultFields {
            answer: ProverAnswer::Valid,
            task_hash: h(7),
            partition: false,
            imports: 0,
            imports_hash: h(0),
            prover: 1,
            version: 1,
            binary_hash: h(1),
        },
        local_task_hash: h(7),
        task_count: 1,
        binary_mismatch: false, unmarked: false,
    }
}

/// A call of prover 1 on the Cluster, with a race of three seeds.
fn racing() -> State {
    let (state, effects) = run(
        FrontEnd::init(&config(1, 3)),
        &[
            Input::SessionStart { now: 0, cluster: true },
            Input::GoalAnnounced { now: 0, goal: 5 },
            Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
            Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        ],
    );
    assert_eq!(
        effects,
        vec![
            Effect::Print { rid: 9 },
            submit(9, 0),
            submit(9, 1),
            submit(9, 2),
        ]
    );
    state
}

fn result(seed: u64, evidence: Evidence, authentic: bool) -> Input {
    Input::RemoteResult {
        now: 1, rid: 9, seed, prover: 1, evidence, signature_valid: authentic, registered: true, revoked: false,
        velocity: 1_000_000, reference_micros: 4, local_micros: 4, imports_consistent: true,
    }
}

fn unknown() -> Evidence {
    let mut e = good();
    e.fields.answer = ProverAnswer::Unknown;
    e
}

#[test]
fn a_race_is_won_by_its_first_proof_and_cancels_the_rest() {
    let (state, effects) = run(racing(), &[result(1, unknown(), true), result(2, good(), true)]);
    assert_eq!(
        effects,
        vec![Effect::CancelJob { rid: 9, seed: 0 }, Effect::Answer { rid: 9, reply: Reply::Valid }]
    );
    assert!(state.calls.is_empty());
    assert_eq!(state.verdicts.entries.len(), 1);
    // A Result of the ended race is labelled and logged, and changes no
    // Verdict (R2.2 criterion 18); the same one again is nothing.
    for (late, label) in [
        (good(), Label::ProvedStandalone),
        (invalid(), Label::NonProof(Outcome::StandaloneInvalid)),
        (unknown(), Label::NonProof(Outcome::Unknown)),
    ] {
        let out = step(state.clone(), result(0, late, true));
        assert_eq!(out.log, vec![LogEntry::Late { call: 9, label }]);
        assert!(out.effects.is_empty() && out.state.past.is_empty());
        assert_eq!(out.state.verdicts, state.verdicts);
        assert_eq!(step(out.state, result(0, late, true)).action, TlaAction::Discard);
    }
    // One that nobody signed for is not (R1.3).
    assert_eq!(step(state.clone(), result(0, good(), false)).action, TlaAction::Discard);
    // Nor is one of the Job whose Result was taken before.
    assert_eq!(step(state, result(1, good(), true)).action, TlaAction::Discard);
}

#[test]
fn a_result_that_is_not_authentic_leaves_its_job_open() {
    let before = racing();
    for forged in [
        result(0, good(), false),
        Input::RemoteResult { now: 1, rid: 9, seed: 0, prover: 1, evidence: good(), signature_valid: true, registered: false, revoked: false, velocity: 1_000_000, reference_micros: 4, local_micros: 4, imports_consistent: true },
        // A revoked Worker does not vouch for another prover either.
        Input::RemoteResult { now: 1, rid: 9, seed: 0, prover: 2, evidence: good(), signature_valid: true, registered: true, revoked: true, velocity: 1_000_000, reference_micros: 4, local_micros: 4, imports_consistent: true },
        // Signed and registered, but for a prover that the call did not
        // submit: it is for no Job of this Session (R1.3 criterion 6).
        Input::RemoteResult { now: 1, rid: 9, seed: 0, prover: 2, evidence: good(), signature_valid: true, registered: true, revoked: false, velocity: 1_000_000, reference_micros: 4, local_micros: 4, imports_consistent: true },
    ] {
        let out = step(before.clone(), forged);
        assert_eq!(out.action, TlaAction::Discard);
        assert_eq!(out.state, before);
    }
    // The authentic Result for the same Job is still taken.
    let (_, effects) = run(before, &[result(0, good(), false), result(0, good(), true)]);
    assert!(effects.contains(&Effect::Answer { rid: 9, reply: Reply::Valid }));
}

#[test]
fn an_authentic_result_that_is_refused_ends_its_job_and_proves_nothing() {
    // Signed by a Worker that the operator has revoked since: the
    // Coordinator is done with the Job, so nobody else would end it.
    let revoked = Input::RemoteResult {
        now: 1, rid: 9, seed: 0, prover: 1, evidence: good(), signature_valid: true, registered: true, revoked: true,
        velocity: 1_000_000, reference_micros: 4, local_micros: 4, imports_consistent: true,
    };
    // Signed and registered, but run with a limit that the Worker's
    // Calibration does not give for the call's reference limit.
    let wrong_limit = Input::RemoteResult {
        now: 1, rid: 9, seed: 0, prover: 1, evidence: good(), signature_valid: true, registered: true, revoked: false,
        velocity: 2_000_000, reference_micros: 4, local_micros: 4, imports_consistent: true,
    };
    // Signed and registered, but with an import-set hash that is not the
    // hash of the imports it lists (R1.3 criterion 7).
    let wrong_imports = Input::RemoteResult {
        now: 1, rid: 9, seed: 0, prover: 1, evidence: good(), signature_valid: true, registered: true, revoked: false,
        velocity: 1_000_000, reference_micros: 4, local_micros: 4, imports_consistent: false,
    };
    // Signed and registered, but run on another Printed_Goal.
    let mut other_task = good();
    other_task.fields.task_hash = h(8);
    for input in [revoked, wrong_limit, wrong_imports, result(0, other_task, true)] {
        let (state, effects) = run(racing(), &[input, result(1, unknown(), true), result(2, unknown(), true)]);
        assert_eq!(effects, vec![Effect::Answer { rid: 9, reply: Reply::Unknown }]);
        assert!(state.verdicts.entries.is_empty());
    }
}

#[test]
fn a_lost_race_gets_its_most_informative_outcome() {
    let mut timeout = good();
    timeout.fields.answer = ProverAnswer::Timeout;
    let mut failed = good();
    failed.fields.answer = ProverAnswer::HighFailure;
    let (state, effects) =
        run(racing(), &[result(0, failed, true), result(1, timeout, true), result(2, failed, true)]);
    // timeout is more informative than failed (R7.2)
    assert_eq!(effects, vec![Effect::Answer { rid: 9, reply: Reply::Timeout }]);
    assert!(state.calls.is_empty() && state.verdicts.entries.is_empty());
}

#[test]
fn a_call_that_the_cluster_did_not_run_runs_locally() {
    let not_run = |seed| Input::JobNotRun { now: 1, rid: 9, seed };
    let (state, effects) = run(racing(), &[not_run(0), not_run(1), not_run(2)]);
    assert_eq!(effects, vec![Effect::StartLocal { rid: 9 }]);
    let (_, effects) = run(state, &[Input::LocalRun { now: 2, rid: 9, evidence: good() }]);
    assert_eq!(effects, vec![Effect::Answer { rid: 9, reply: Reply::Valid }]);
}

#[test]
fn a_race_ends_at_its_deadline_and_the_fallback_moves_calls_home() {
    // deadline = 0 + 2 * 4 + margin 10
    let (state, effects) = run(racing(), &[Input::Tick { now: 17 }]);
    assert!(effects.is_empty() && state.calls.len() == 1);
    let (state, effects) = run(state, &[Input::Tick { now: 18 }]);
    assert_eq!(
        effects,
        vec![
            Effect::CancelJob { rid: 9, seed: 0 },
            Effect::CancelJob { rid: 9, seed: 1 },
            Effect::CancelJob { rid: 9, seed: 2 },
            // No Job has an outcome: unresolved (R2.2 criterion 14).
            Effect::Answer { rid: 9, reply: Reply::Unknown },
        ]
    );
    assert!(state.calls.is_empty());

    let (state, effects) = run(racing(), &[Input::ClusterLost { now: 1 }]);
    assert_eq!(effects, vec![Effect::StartLocal { rid: 9 }]);
    assert!(!state.cluster);
    // Results of the lost Cluster no longer count.
    assert_eq!(step(state, result(0, good(), true)).action, TlaAction::Discard);
}

#[test]
fn local_solvers_are_limited_and_queued_calls_start_in_order() {
    let call = |rid| {
        [
            Input::ProverCall { now: 0, rid, goal: 5, prover: 1, pass: Pass::Fast, micros: 4 },
            Input::PrintFacts { now: 0, rid, task_count: 1 },
        ]
    };
    let mut inputs = vec![Input::SessionStart { now: 0, cluster: false }, Input::GoalAnnounced { now: 0, goal: 5 }];
    for rid in [1, 2, 3] {
        inputs.extend(call(rid));
    }
    let (state, effects) = run(FrontEnd::init(&config(1, 1)), &inputs);
    assert_eq!(effects.iter().filter(|e| matches!(e, Effect::StartLocal { .. })).count(), 1);
    assert!(effects.contains(&Effect::StartLocal { rid: 1 }));
    // Cancelling the running call frees the slot for the oldest queued one.
    let (state, effects) = run(state, &[Input::CancelCall { now: 1, rid: 1 }]);
    assert_eq!(
        effects,
        vec![
            Effect::CancelLocal { rid: 1 },
            Effect::StartLocal { rid: 2 },
            Effect::Answer { rid: 1, reply: Reply::NoResult },
        ]
    );
    let (_, effects) = run(state, &[Input::LocalRun { now: 2, rid: 2, evidence: unknown() }]);
    assert_eq!(effects, vec![Effect::StartLocal { rid: 3 }, Effect::Answer { rid: 2, reply: Reply::Unknown }]);
}

// P-ID: P1.6.4
#[test]
fn a_silent_coordinator_is_a_lost_cluster() {
    let mut cfg = config(1, 1);
    cfg.silence_limit = 10;
    cfg.beat_period = 4;
    let mut state = FrontEnd::init(&cfg);
    let mut all = Vec::new();
    for input in [
        Input::SessionStart { now: 0, cluster: true },
        Input::GoalAnnounced { now: 0, goal: 5 },
        Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 100 },
        Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        // heartbeats go out while the Coordinator is heard from
        Input::Tick { now: 4 },
        Input::ClusterHeard { now: 8 },
        Input::Tick { now: 18 },
        // silence: the call moves home, the connection is closed
        Input::Tick { now: 19 },
        // and nothing more is sent to the Cluster
        Input::Tick { now: 40 },
    ] {
        let out = step(state, input);
        state = out.state;
        all.push(out.effects);
    }
    assert_eq!(all[3], vec![submit(9, 0)]);
    assert_eq!(all[4], vec![Effect::Beat]);
    assert_eq!(all[6], vec![Effect::Beat]);
    assert_eq!(all[7], vec![Effect::LeaveCluster, Effect::StartLocal { rid: 9 }]);
    assert_eq!(all[8], vec![]);
    assert!(!state.cluster);
}

// P-ID: P2.2.1
#[test]
fn the_first_pass_races_on_the_cluster_when_configured() {
    let mut cfg = config(1, 3);
    cfg.fast_remote = true;
    let mut state = FrontEnd::init(&cfg);
    let mut all = Vec::new();
    for input in [
        Input::SessionStart { now: 0, cluster: true },
        Input::GoalAnnounced { now: 0, goal: 5 },
        Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Fast, micros: 4 },
        Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
    ] {
        let out = step(state, input);
        state = out.state;
        all.push(out.effects);
    }
    assert_eq!(
        all[3],
        vec![submit(9, 0), submit(9, 1), submit(9, 2)]
    );
    // Without a Cluster the same configuration runs the pass locally.
    let mut state = FrontEnd::init(&cfg);
    let mut last = Vec::new();
    for input in [
        Input::SessionStart { now: 0, cluster: false },
        Input::GoalAnnounced { now: 0, goal: 5 },
        Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Fast, micros: 4 },
        Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
    ] {
        let out = step(state, input);
        state = out.state;
        last = out.effects;
    }
    assert_eq!(last, vec![Effect::StartLocal { rid: 9 }]);
}

fn facts(all: bool) -> dp_core::verdict::CheckFacts {
    dp_core::verdict::CheckFacts {
        produced: all,
        checker_pinned: all,
        signature_pinned: all,
        bound_to_local_print: all,
        accepted: all,
        complete: all,
        stored: all,
        options_listed: all,
        assumptions_asserted: all,
        in_fragment: all,
    }
}

/// A local run that reports a proof with a binary that is not an
/// Unpatched_Solver: with certification on, the call waits for a certificate.
fn certifying() -> State {
    let mut cfg = config(1, 1);
    cfg.certify = true;
    let mut state = FrontEnd::init(&cfg);
    let mut unpinned = good();
    unpinned.fields.binary_hash = h(9);
    let mut last = Vec::new();
    for input in [
        Input::SessionStart { now: 0, cluster: false },
        Input::GoalAnnounced { now: 0, goal: 5 },
        Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
        Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        Input::LocalRun { now: 1, rid: 9, evidence: unpinned },
    ] {
        let out = step(state, input);
        state = out.state;
        last = out.effects;
    }
    assert_eq!(last, vec![Effect::Certify { rid: 9, run: Run::Own, local: false }]);
    state
}

// P-ID: P7.1.1 (b), P5.3.1
#[test]
fn a_checked_certificate_gives_the_label_certified() {
    let checked = Input::Certificate { now: 2, rid: 9, run: Run::Own, facts: facts(true) };
    let out = step(certifying(), Input::Proof { now: 2, rid: 9, run: Run::Own });
    assert_eq!(out.effects, vec![Effect::Check { rid: 9, run: Run::Own }]);
    let out = step(out.state, checked);
    assert_eq!(out.effects, vec![Effect::Answer { rid: 9, reply: Reply::Valid }]);
    assert_eq!(out.state.verdicts.entries, vec![dp_core::verdict::Verdict { goal: 5, label: Label::Certified }]);
}

// P-ID: P5.3.1
#[test]
fn every_fact_is_needed_for_the_label_certified() {
    use dp_core::verdict::label_from_checker_output;
    for missing in 0..10 {
        let mut f = facts(true);
        match missing {
            0 => f.produced = false,
            1 => f.checker_pinned = false,
            2 => f.signature_pinned = false,
            3 => f.bound_to_local_print = false,
            4 => f.accepted = false,
            5 => f.complete = false,
            6 => f.stored = false,
            7 => f.options_listed = false,
            8 => f.assumptions_asserted = false,
            _ => f.in_fragment = false,
        }
        assert_ne!(label_from_checker_output(f, 0, 0), Label::Certified, "fact {missing}");
        let state = step(certifying(), Input::Proof { now: 2, rid: 9, run: Run::Own }).state;
        let out = step(state, Input::Certificate { now: 2, rid: 9, run: Run::Own, facts: f });
        assert_eq!(out.effects, vec![Effect::Answer { rid: 9, reply: Reply::Unknown }], "fact {missing}");
        assert!(out.state.verdicts.entries.is_empty(), "fact {missing}");
    }
    // Nor does a certificate count whose proofs the machine never took.
    let out = step(certifying(), Input::Certificate { now: 2, rid: 9, run: Run::Own, facts: facts(true) });
    assert_eq!(out.effects, vec![Effect::Answer { rid: 9, reply: Reply::Unknown }]);
    // A certificate for a call that is not waiting for one changes nothing.
    let out = step(certifying(), Input::Certificate { now: 2, rid: 8, run: Run::Own, facts: facts(true) });
    assert!(out.effects.is_empty() && out.state.verdicts.entries.is_empty());
}

// P-ID: P5.1.1
#[test]
fn without_certification_an_unpinned_proof_is_unchecked() {
    let mut state = FrontEnd::init(&config(1, 1));
    let mut unpinned = good();
    unpinned.fields.binary_hash = h(9);
    let mut last = Vec::new();
    for input in [
        Input::SessionStart { now: 0, cluster: false },
        Input::GoalAnnounced { now: 0, goal: 5 },
        Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
        Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        Input::LocalRun { now: 1, rid: 9, evidence: unpinned },
    ] {
        let out = step(state, input);
        state = out.state;
        last = out.effects;
    }
    assert_eq!(last, vec![Effect::Answer { rid: 9, reply: Reply::Unknown }]);
}

// P-ID: P2.2.1, P2.2.8
#[test]
fn the_local_member_of_a_race_can_win_it_or_lose_it() {
    let mut cfg = config(1, 2);
    cfg.local_racer = true;
    let racing = |cfg: &Config| {
        let mut state = FrontEnd::init(cfg);
        let mut last = Vec::new();
        for input in [
            Input::SessionStart { now: 0, cluster: true },
            Input::GoalAnnounced { now: 0, goal: 5 },
            Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
            Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        ] {
            let out = step(state, input);
            state = out.state;
            last = out.effects;
        }
        assert_eq!(
            last,
            vec![submit(9, 0), submit(9, 1), Effect::StartLocal { rid: 9 }]
        );
        state
    };
    // The local member proves the Goal first: the Jobs are cancelled.
    let out = step(racing(&cfg), Input::LocalRun { now: 1, rid: 9, evidence: good() });
    assert_eq!(
        out.effects,
        vec![
            Effect::CancelJob { rid: 9, seed: 0 },
            Effect::CancelJob { rid: 9, seed: 1 },
            Effect::Answer { rid: 9, reply: Reply::Valid },
        ]
    );
    assert_eq!(out.state.local_running, 0);
    // A Job proves it first: the local member is stopped and its slot freed.
    let out = step(racing(&cfg), result(1, good(), true));
    assert_eq!(
        out.effects,
        vec![
            Effect::CancelJob { rid: 9, seed: 0 },
            Effect::CancelLocal { rid: 9 },
            Effect::Answer { rid: 9, reply: Reply::Valid },
        ]
    );
    assert_eq!(out.state.local_running, 0);
    // Nobody proves it: the call is answered when the last member ends,
    // whichever that is.
    let (state, effects) = run(racing(&cfg), &[result(0, unknown(), true), result(1, unknown(), true)]);
    assert!(effects.is_empty(), "the local member still runs: {effects:?}");
    let out = step(state, Input::LocalRun { now: 3, rid: 9, evidence: unknown() });
    assert_eq!(out.effects, vec![Effect::Answer { rid: 9, reply: Reply::Unknown }]);
    // The Cluster is lost: the local member goes on as the call's own run.
    let out = step(racing(&cfg), Input::ClusterLost { now: 2 });
    assert!(out.effects.is_empty(), "{:?}", out.effects);
    let out = step(out.state, Input::LocalRun { now: 3, rid: 9, evidence: good() });
    assert_eq!(out.effects, vec![Effect::Answer { rid: 9, reply: Reply::Valid }]);
}

/// `racing`, with a changed configuration.
fn racing_with(change: impl Fn(&mut Config)) -> State {
    let mut cfg = config(1, 3);
    change(&mut cfg);
    let (state, _) = run(
        FrontEnd::init(&cfg),
        &[
            Input::SessionStart { now: 0, cluster: true },
            Input::GoalAnnounced { now: 0, goal: 5 },
            Input::GoalAnnounced { now: 0, goal: 6 },
            Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
            Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        ],
    );
    state
}

fn invalid() -> Evidence {
    let mut e = good();
    e.fields.answer = ProverAnswer::Invalid;
    e
}

fn timeout() -> Evidence {
    let mut e = good();
    e.fields.answer = ProverAnswer::Timeout;
    e
}

// P-ID: P1.6.9
//
// R1.6 criterion 6: with the fallback `unresolved`, a call that the lost
// Cluster was answering gets the most informative outcome of its race so
// far, and nothing of it runs on this machine; and a later call that the
// Cluster would have answered is unresolved at once.
#[test]
fn the_fallback_unresolved_answers_and_runs_nothing() {
    let unresolved = |c: &mut Config| c.fallback_unresolved = true;
    // Nothing came back yet: unresolved, which why3find hears as unknown.
    for lost in [Input::ClusterLost { now: 1 }] {
        let (state, effects) = run(racing_with(unresolved), &[lost]);
        assert_eq!(effects, vec![Effect::Answer { rid: 9, reply: Reply::Unknown }]);
        assert!(state.calls.is_empty() && !state.cluster && state.fell_back && state.verdicts.entries.is_empty());
    }
    // One Job timed out before: the most informative outcome is timeout.
    let (state, effects) = run(racing_with(unresolved), &[result(1, timeout(), true), Input::ClusterLost { now: 2 }]);
    assert_eq!(effects, vec![Effect::Answer { rid: 9, reply: Reply::Timeout }]);
    // A silent Coordinator is a lost Cluster in the same way.
    let silent = |c: &mut Config| {
        c.fallback_unresolved = true;
        c.silence_limit = 5;
        c.beat_period = 2;
    };
    let (_, effects) = run(racing_with(silent), &[Input::Tick { now: 6 }]);
    assert_eq!(effects, vec![Effect::LeaveCluster, Effect::Answer { rid: 9, reply: Reply::Unknown }]);
    // After the switch: a call of a later pass is answered and not run;
    // a call of the first pass, which is local anyway, runs.
    let (state, effects) = run(
        state,
        &[
            Input::ProverCall { now: 3, rid: 10, goal: 6, prover: 1, pass: Pass::Later, micros: 4 },
            Input::PrintFacts { now: 3, rid: 10, task_count: 1 },
            Input::GoalAnnounced { now: 3, goal: 7 },
            Input::ProverCall { now: 3, rid: 11, goal: 7, prover: 1, pass: Pass::Fast, micros: 4 },
            Input::PrintFacts { now: 3, rid: 11, task_count: 1 },
        ],
    );
    assert_eq!(
        effects,
        vec![
            Effect::Print { rid: 10 },
            Effect::Answer { rid: 10, reply: Reply::Unknown },
            Effect::Print { rid: 11 },
            Effect::StartLocal { rid: 11 },
        ]
    );
    assert_eq!(state.calls.len(), 1);
    // A cached proof still answers such a call: it is a Verdict.
    let (state, effects) = run(
        state,
        &[
            Input::ProverCall { now: 4, rid: 12, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
            Input::CacheHit { now: 4, rid: 12, evidence: good(), remote: None },
        ],
    );
    assert_eq!(effects, vec![Effect::Print { rid: 12 }, Effect::Answer { rid: 12, reply: Reply::Valid }]);
    assert_eq!(state.verdicts.entries.len(), 1);
    // The fallback `local`, the default, runs the call here instead.
    let (_, effects) = run(racing_with(|_| {}), &[Input::ClusterLost { now: 1 }]);
    assert_eq!(effects, vec![Effect::StartLocal { rid: 9 }]);
    // A Session that never had a Cluster did not fall back: its calls run.
    let mut cfg = config(1, 1);
    cfg.fallback_unresolved = true;
    let (state, effects) = run(
        FrontEnd::init(&cfg),
        &[
            Input::SessionStart { now: 0, cluster: false },
            Input::GoalAnnounced { now: 0, goal: 5 },
            Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
            Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        ],
    );
    assert_eq!(effects, vec![Effect::Print { rid: 9 }, Effect::StartLocal { rid: 9 }]);
    assert!(!state.fell_back);
}

// P-ID: P2.2.13
//
// R2.2 criterion 16: with the invalid-answer policy `stop`, an accepted
// Invalid answer of an Unpatched_Solver ends the race without a winner.
#[test]
fn the_policy_stop_ends_a_race_at_an_invalid_answer() {
    let stop = |c: &mut Config| c.stop_on_invalid = true;
    let (state, effects) = run(racing_with(stop), &[result(1, invalid(), true)]);
    assert_eq!(
        effects,
        vec![
            Effect::CancelJob { rid: 9, seed: 0 },
            Effect::CancelJob { rid: 9, seed: 2 },
            Effect::Answer { rid: 9, reply: Reply::Unknown },
        ]
    );
    assert!(state.calls.is_empty() && state.verdicts.entries.is_empty());
    // What the other Jobs still send is of an ended race.
    let late = step(state, result(0, good(), true));
    assert_eq!(late.log, vec![LogEntry::Late { call: 9, label: Label::ProvedStandalone }]);
    assert!(late.effects.is_empty() && late.state.verdicts.entries.is_empty());
    // The policy `continue`, the default: the race goes on and can be won.
    let (state, effects) = run(racing_with(|_| {}), &[result(1, invalid(), true)]);
    assert!(effects.is_empty() && state.calls.len() == 1);
    let (_, effects) = run(state, &[result(0, good(), true)]);
    assert_eq!(effects, vec![Effect::CancelJob { rid: 9, seed: 2 }, Effect::Answer { rid: 9, reply: Reply::Valid }]);
    // Under `stop`: an Invalid answer that is lemma-dependent (here, of a
    // binary that is not pinned) does not stop the race, an answer that is
    // not accepted does not, and neither does one that is not Invalid.
    let mut dependent = invalid();
    dependent.fields.binary_hash = h(9);
    for other in [result(1, dependent, true), result(1, invalid(), false), result(1, unknown(), true), result(1, timeout(), true)] {
        let (state, effects) = run(racing_with(stop), &[other]);
        assert!(effects.is_empty() && state.calls.len() == 1, "{other:?}");
    }
    // The local member of a race is stopped with it.
    let with_member = |c: &mut Config| {
        c.stop_on_invalid = true;
        c.local_racer = true;
    };
    let (state, effects) = run(racing_with(with_member), &[result(2, invalid(), true)]);
    assert_eq!(
        effects,
        vec![
            Effect::CancelJob { rid: 9, seed: 0 },
            Effect::CancelJob { rid: 9, seed: 1 },
            Effect::CancelLocal { rid: 9 },
            Effect::Answer { rid: 9, reply: Reply::Unknown },
        ]
    );
    assert_eq!(state.local_running, 0);
    // A call that is no race is not ended by this rule: its one run ended.
    let mut cfg = config(1, 1);
    cfg.stop_on_invalid = true;
    let (_, effects) = run(
        FrontEnd::init(&cfg),
        &[
            Input::SessionStart { now: 0, cluster: false },
            Input::GoalAnnounced { now: 0, goal: 5 },
            Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
            Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
            Input::LocalRun { now: 1, rid: 9, evidence: invalid() },
        ],
    );
    assert_eq!(effects, vec![Effect::Print { rid: 9 }, Effect::StartLocal { rid: 9 }, Effect::Answer { rid: 9, reply: Reply::Unknown }]);
}

// P-ID: P1.6.7
//
// R1.6 criterion 9: a Coordinator that starts again has forgotten every Job.
// Each open Job gets one replacement of the same member of the race, under a
// number that no other Job has.
#[test]
fn a_new_start_of_the_coordinator_replaces_every_open_job() {
    let joined = |connection, incarnation| Input::ClusterJoined { now: 1, connection, incarnation };
    // The welcome on the first connection changes nothing: the Coordinator
    // has the Jobs. Nor does the same welcome again.
    let (state, effects) = run(racing(), &[joined(0, 4), joined(0, 4), result(1, unknown(), true)]);
    assert!(effects.is_empty() && open_jobs(&state.calls[0]) == vec![0, 2]);
    let restarted = [joined(0, 5), joined(1, 4), joined(1, 5)];
    for again in restarted {
        let (state, effects) = run(state.clone(), &[again, again]);
        // The entries 0 and 2 of the list again.
        assert_eq!(
            effects,
            vec![
                Effect::Submit { rid: 9, seed: 3, config: 0, hard: false },
                Effect::Submit { rid: 9, seed: 4, config: 2, hard: false },
            ]
        );
        assert_eq!(state.calls[0].race.deadline, racing().calls[0].race.deadline, "the deadline of the race stays");
        // A Result for a Job that was replaced is for no open Job, and the
        // race is won by a replacement.
        assert_eq!(step(state.clone(), result(0, good(), true)).action, TlaAction::Discard);
        let (state, effects) = run(state, &[result(3, good(), true)]);
        assert_eq!(effects, vec![Effect::CancelJob { rid: 9, seed: 4 }, Effect::Answer { rid: 9, reply: Reply::Valid }]);
        assert!(state.calls.is_empty());
    }
    // A connection that closed before any welcome: what went out on it is
    // gone as well.
    let (_, effects) = run(racing(), &[joined(1, 4)]);
    assert_eq!(effects.len(), 3);
    // After the fallback nothing is replaced.
    let (state, _) = run(racing(), &[joined(0, 4), Input::ClusterLost { now: 2 }]);
    let late = step(state.clone(), joined(1, 5));
    assert!(late.action == TlaAction::Discard && late.state == state);
}

// P-ID: P1.5.8
//
// R1.5 criterion 9: an Escalated_Goal has its answer at its deadline, which
// nothing moves, whatever runs for it and wherever.
#[test]
fn an_escalated_goal_has_its_answer_at_its_deadline() {
    let limited = |c: &mut Config| {
        c.goal_limit = 8;
        c.job_margin = 1_000;
    };
    let (state, effects) = run(racing_with(limited), &[result(1, timeout(), true), Input::Tick { now: 7 }]);
    assert!(effects.is_empty());
    let cancels = [Effect::CancelJob { rid: 9, seed: 0 }, Effect::CancelJob { rid: 9, seed: 2 }];
    // The most informative outcome of the race so far.
    let (state, effects) = run(state, &[Input::Tick { now: 8 }]);
    assert_eq!(effects, [&cancels[..], &[Effect::Answer { rid: 9, reply: Reply::Timeout }]].concat());
    assert!(state.calls.is_empty() && state.verdicts.entries.is_empty());
    // A later call on the Goal is answered, and not run.
    let later = [
        Input::ProverCall { now: 9, rid: 10, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
        Input::PrintFacts { now: 9, rid: 10, task_count: 1 },
    ];
    let (state, effects) = run(state, &later);
    assert_eq!(effects, vec![Effect::Print { rid: 10 }, Effect::Answer { rid: 10, reply: Reply::Unknown }]);
    // Another Goal has its own deadline.
    let (_, effects) = run(
        state,
        &[
            Input::GoalAnnounced { now: 9, goal: 6 },
            Input::ProverCall { now: 9, rid: 11, goal: 6, prover: 1, pass: Pass::Later, micros: 4 },
            Input::PrintFacts { now: 9, rid: 11, task_count: 1 },
            Input::Tick { now: 16 },
        ],
    );
    assert_eq!(effects.iter().filter(|e| matches!(e, Effect::Submit { .. })).count(), 3);
    assert!(!effects.iter().any(|e| matches!(e, Effect::Answer { .. })));
    // A local run that took over after the fallback ends at the deadline too.
    let (_, effects) = run(racing_with(limited), &[Input::ClusterLost { now: 2 }, Input::Tick { now: 8 }]);
    assert_eq!(
        effects,
        vec![
            Effect::StartLocal { rid: 9 },
            Effect::CancelLocal { rid: 9 },
            Effect::Answer { rid: 9, reply: Reply::Unknown },
        ]
    );
    // Zero: no such bound.
    let (state, _) = run(racing_with(|c| c.job_margin = 1_000), &[Input::Tick { now: 900 }]);
    assert_eq!(state.calls.len(), 1);
}

/// A reported proof of a binary that is not an Unpatched_Solver.
fn unpinned() -> Evidence {
    let mut e = good();
    e.fields.binary_hash = h(9);
    e
}

// P-ID: P2.2.3, P2.2.7, P2.2.10, P2.2.14
//
// No more Jobs of a Race are open than the bound allows, and the next one in
// the order of the list goes out as soon as one ends.
#[test]
fn a_race_submits_its_jobs_in_order_and_within_the_bound() {
    let bounded = |c: &mut Config| c.max_open = 2;
    let state = racing_with(bounded);
    assert_eq!(open_jobs(&state.calls[0]), vec![0, 1]);
    for ended in [result(1, unknown(), true), Input::JobNotRun { now: 1, rid: 9, seed: 1 }] {
        let (state, effects) = run(state.clone(), &[ended]);
        assert_eq!(effects, vec![submit(9, 2)]);
        assert_eq!(open_jobs(&state.calls[0]), vec![0, 2]);
    }
    // A new start of the Coordinator: the replacements come in the place of
    // what they replace, before the entry that was not submitted yet.
    let joined = |incarnation| Input::ClusterJoined { now: 1, connection: 0, incarnation };
    let (restarted, effects) = run(state.clone(), &[joined(1), joined(2)]);
    let again = |seed, config| Effect::Submit { rid: 9, seed, config, hard: false };
    assert_eq!(effects, vec![again(3, 0), again(4, 1)]);
    let (_, effects) = run(restarted, &[result(3, unknown(), true)]);
    assert_eq!(effects, vec![submit(9, 2)]);
    // Nothing is submitted once the deadline has passed, at 2 * 4 + 10.
    let mut late = result(1, unknown(), true);
    if let Input::RemoteResult { now, .. } = &mut late {
        *now = 18;
    }
    let (state, effects) = run(state, &[late]);
    assert_eq!(effects, vec![Effect::CancelJob { rid: 9, seed: 0 }, Effect::Answer { rid: 9, reply: Reply::Unknown }]);
    assert!(state.calls.is_empty());
    // A configured Race deadline takes the place of that one.
    let limited = |c: &mut Config| c.race_limit = 3;
    let (state, effects) = run(racing_with(limited), &[Input::Tick { now: 2 }]);
    assert!(effects.is_empty());
    let (_, effects) = run(state, &[Input::Tick { now: 3 }]);
    assert_eq!(effects.len(), 4);
}

// P-ID: P2.2.11
//
// A Goal is classified once, when it is escalated, with the configured rule;
// a Hard_Goal races the Portfolio, every other Goal the derived list.
#[test]
fn a_goal_is_classified_when_it_is_escalated() {
    let session = |portfolio: u64, hardness: HardnessRule, cluster: bool, timeouts: u64| {
        let mut cfg = config(1, 1);
        (cfg.portfolio, cfg.hardness) = (portfolio, hardness);
        let mut inputs = vec![Input::SessionStart { now: 0, cluster }, Input::GoalAnnounced { now: 0, goal: 5 }];
        for rid in 0..2 {
            inputs.extend([
                Input::ProverCall { now: 0, rid, goal: 5, prover: 1, pass: Pass::Fast, micros: 4 },
                Input::PrintFacts { now: 0, rid, task_count: 1 },
                Input::LocalRun { now: 0, rid, evidence: if rid < timeouts { timeout() } else { unknown() } },
            ]);
        }
        for rid in 2..4 {
            inputs.extend([
                Input::ProverCall { now: 0, rid, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
                Input::PrintFacts { now: 0, rid, task_count: 1 },
            ]);
        }
        let mut state = FrontEnd::init(&cfg);
        let (mut classified, mut submitted) = (Vec::new(), Vec::new());
        for input in inputs {
            let out = step(state, input);
            state = out.state;
            classified.extend(out.log.into_iter().filter(|l| matches!(l, LogEntry::Classified { .. })));
            submitted.extend(out.effects.into_iter().filter_map(|e| match e {
                Effect::Submit { rid, config, hard, .. } => Some((rid, config, hard)),
                _ => None,
            }));
        }
        (classified, submitted)
    };
    let of_portfolio = vec![(2, 0, true), (2, 1, true), (3, 0, true), (3, 1, true)];
    let derived = vec![(2, 0, false), (3, 0, false)];
    let two = HardnessRule::FastTimeouts { at_least: 2 };
    for (rule, timeouts, hard) in [(HardnessRule::EveryEscalated, 0, true), (two, 2, true), (two, 1, false), (two, 0, false)] {
        let (classified, submitted) = session(2, rule, true, timeouts);
        assert_eq!(classified, vec![LogEntry::Classified { goal: 5, hard }], "{rule:?} {timeouts}");
        assert_eq!(submitted, if hard { of_portfolio.clone() } else { derived.clone() }, "{rule:?} {timeouts}");
    }
    // Without portfolio racing, and without a Cluster, there is no class.
    assert_eq!(session(0, HardnessRule::EveryEscalated, true, 2), (vec![], derived));
    assert_eq!(session(2, HardnessRule::EveryEscalated, false, 2), (vec![], vec![]));
}

// P-ID: P2.2.2, P2.2.5, P2.2.15, P2.2.16, P2.2.19
//
// A Race waits for the certificate of a Result that reports a proof, and goes
// on meanwhile: whichever proof label comes first wins.
#[test]
fn a_race_waits_for_certificates_and_goes_on_meanwhile() {
    let certifying = |c: &mut Config| c.certify = true;
    let checked = |run, all| Input::Certificate { now: 2, rid: 9, run, facts: facts(all) };
    let proof = |run| Input::Proof { now: 1, rid: 9, run };
    let certify = |run| Effect::Certify { rid: 9, run, local: false };
    let valid = Effect::Answer { rid: 9, reply: Reply::Valid };
    let (state, effects) = run(racing_with(certifying), &[result(1, unpinned(), true)]);
    assert_eq!(effects, vec![certify(Run::Job(1))]);
    assert_eq!(open_jobs(&state.calls[0]), vec![0, 2]);
    // Its proofs come in time, and go to the checker.
    let (state, effects) = run(state, &[proof(Run::Job(1))]);
    assert_eq!(effects, vec![Effect::Check { rid: 9, run: Run::Job(1) }]);

    // The certificate is checked: the Race is won, and the rest cancelled.
    let (won, effects) = run(state.clone(), &[checked(Run::Job(1), true)]);
    let cancels = [Effect::CancelJob { rid: 9, seed: 0 }, Effect::CancelJob { rid: 9, seed: 2 }];
    assert_eq!(effects, [&cancels[..], &[valid]].concat());
    assert_eq!(won.verdicts.entries[0].label, Label::Certified);
    // A late Result that reports a proof is unchecked, and nobody certifies it.
    let late = step(won, result(0, unpinned(), true));
    assert_eq!(late.log, vec![LogEntry::Late { call: 9, label: Label::NonProof(Outcome::Unchecked) }]);
    assert!(late.effects.is_empty());

    // Another Job is proved-standalone first: the certification is stopped.
    let (_, effects) = run(state.clone(), &[result(0, good(), true)]);
    assert_eq!(
        effects,
        vec![Effect::CancelJob { rid: 9, seed: 2 }, Effect::CancelCertificate { rid: 9, run: Run::Job(1) }, valid]
    );

    // All Jobs have ended, and the Race has not: it waits. A second reported
    // proof joins the certification of the Goal. Without a proof label the
    // Race is lost with the most informative outcome.
    let (waits, effects) = run(state.clone(), &[result(0, unpinned(), true), result(2, timeout(), true)]);
    assert!(effects.is_empty() && waits.calls.len() == 1);
    // Also after the deadline, with nothing left to cancel.
    let (waits, effects) = run(waits, &[Input::Tick { now: 30 }, Input::Tick { now: 31 }]);
    assert!(effects.is_empty() && waits.calls.len() == 1);
    for (all, reply) in [(true, Reply::Valid), (false, Reply::Unknown)] {
        let (state, effects) = run(waits.clone(), &[checked(Run::Job(1), all)]);
        assert_eq!(effects, vec![Effect::Answer { rid: 9, reply }]);
        assert!(state.calls.is_empty() && state.past.is_empty());
    }
    // The certificate of another run is not this one's.
    for other in [Run::Own, Run::Job(0)] {
        assert_eq!(step(waits.clone(), checked(other, true)).action, TlaAction::Discard);
    }

    // At the deadline the open Jobs are cancelled once, and the Race waits.
    let (_, effects) = run(state.clone(), &[Input::Tick { now: 18 }, Input::Tick { now: 19 }]);
    assert_eq!(effects, cancels);
    // A Result that comes after it still wins (R2.2 criterion 8).
    let (_, effects) = run(state.clone(), &[Input::Tick { now: 18 }, result(0, good(), true)]);
    assert_eq!(effects.last(), Some(&valid));

    // R2.2 criterion 23: the Race ends with the fallback, and the label of
    // the certificate is for the log only. The call runs at home.
    let (home, effects) = run(state.clone(), &[Input::ClusterLost { now: 2 }]);
    assert_eq!(effects, vec![Effect::StartLocal { rid: 9 }]);
    let late = step(home.clone(), checked(Run::Job(1), true));
    assert_eq!(late.log, vec![LogEntry::Late { call: 9, label: Label::Certified }]);
    assert!(late.effects.is_empty() && late.state.verdicts.entries.is_empty() && late.state.calls == home.calls);
    // The run at home reports a proof as well: it gets its own certificate.
    let (_, effects) = run(home, &[Input::LocalRun { now: 3, rid: 9, evidence: unpinned() }, proof(Run::Own), checked(Run::Own, true)]);
    assert_eq!(effects, vec![certify(Run::Own), Effect::Check { rid: 9, run: Run::Own }, valid]);
    // The policy `stop` ends the Race in the same way.
    let stopping = |c: &mut Config| (c.certify, c.stop_on_invalid) = (true, true);
    let (state, effects) =
        run(racing_with(stopping), &[result(1, unpinned(), true), proof(Run::Job(1)), result(0, invalid(), true)]);
    assert_eq!(effects[2..], [Effect::CancelJob { rid: 9, seed: 2 }, Effect::Answer { rid: 9, reply: Reply::Unknown }]);
    assert_eq!(step(state, checked(Run::Job(1), true)).log, vec![LogEntry::Late { call: 9, label: Label::Certified }]);
    // why3find withdraws the call: nothing waits for the certificate.
    let (_, effects) = run(racing_with(certifying), &[result(1, unpinned(), true), Input::CancelCall { now: 2, rid: 9 }]);
    assert!(effects.contains(&Effect::CancelCertificate { rid: 9, run: Run::Job(1) }));
}

// P-ID: P2.2.2, P2.2.5
#[test]
fn the_local_member_of_a_race_can_await_a_certificate() {
    let member = |c: &mut Config| (c.certify, c.local_racer, c.seeds) = (true, true, 1);
    let checked = |all| Input::Certificate { now: 2, rid: 9, run: Run::Own, facts: facts(all) };
    let reported = Input::LocalRun { now: 1, rid: 9, evidence: unpinned() };
    let (state, effects) = run(racing_with(member), &[reported]);
    assert_eq!(effects, vec![Effect::Certify { rid: 9, run: Run::Own, local: false }]);
    assert_eq!((state.calls[0].racer, state.local_running), (Racer::Awaiting, 0));
    let (state, effects) = run(state, &[Input::Proof { now: 1, rid: 9, run: Run::Own }]);
    assert_eq!(effects, vec![Effect::Check { rid: 9, run: Run::Own }]);
    // The Race is lost, and the call waits for the certificate.
    let (waits, effects) = run(state.clone(), &[result(0, timeout(), true)]);
    assert!(effects.is_empty() && waits.calls.len() == 1);
    let (_, effects) = run(waits.clone(), &[checked(true)]);
    assert_eq!(effects, vec![Effect::Answer { rid: 9, reply: Reply::Valid }]);
    let (_, effects) = run(waits, &[checked(false)]);
    assert_eq!(effects, vec![Effect::Answer { rid: 9, reply: Reply::Unknown }]);
    // After the fallback the call waits for it as for that of its own run.
    let (state, effects) = run(state, &[Input::ClusterLost { now: 2 }, checked(true)]);
    assert_eq!(effects, vec![Effect::Answer { rid: 9, reply: Reply::Valid }]);
    assert!(state.calls.is_empty());
}

// ---- Partitions (R3.5) ---------------------------------------------------------

/// The Race of a call on a Hard_Goal, in a Session that certifies, with a
/// Portfolio of one entry and the `partitioning` option as given; and what
/// opening it did.
fn hard_race(partitioning: bool) -> (State, Vec<Effect>) {
    let mut cfg = config(1, 1);
    (cfg.portfolio, cfg.certify, cfg.partitioning) = (1, true, partitioning);
    opened(&cfg)
}

/// A Session with one call on the Cluster, and what the machine did once
/// the call was printed.
fn opened(cfg: &Config) -> (State, Vec<Effect>) {
    let (state, effects) = run(
        FrontEnd::init(cfg),
        &[
            Input::SessionStart { now: 0, cluster: true },
            Input::GoalAnnounced { now: 0, goal: 5 },
            Input::ProverCall { now: 0, rid: 9, goal: 5, prover: 1, pass: Pass::Later, micros: 4 },
            Input::PrintFacts { now: 0, rid: 9, task_count: 1 },
        ],
    );
    (state, effects.into_iter().filter(|e| *e != Effect::Print { rid: 9 }).collect())
}

/// The shell recorded a Partition tree with `leaves` leaves, whose Driver
/// hash is h(3) and whose pipeline hash is h(4), and the entry 0 of the
/// Portfolio prints with these Driver and pipeline hashes.
fn partitions(leaves: u64, driver: u64, pipeline: u64) -> Input {
    let tree = dp_core::certification::Tree { driver: h(3), pipeline: h(4) };
    Input::Partitions { now: 0, rid: 9, leaves, config: 0, tree, driver: h(driver), pipeline: h(pipeline) }
}

fn leaf_of(state: &State) -> Vec<u64> {
    state.calls[0].race.jobs.iter().map(|j| j.partition).collect()
}

// P-ID: P3.5.10, P3.5.8
//
// R3.5 criteria 9 and 10: only with the option on is a Goal split, and then
// the Jobs for the Partitions are made for an entry of the Portfolio whose
// print has the Driver hash and the pipeline hash of the recorded tree.
#[test]
fn a_goal_is_split_only_where_partitioning_is_on() {
    let whole = Effect::Submit { rid: 9, seed: 0, config: 0, hard: true };
    // Off, which is also what an option that is not set gives: the Race is
    // as it always was, nothing asks for a split, and a tree that the
    // shell reports all the same makes no Job.
    let (off, effects) = hard_race(false);
    assert_eq!(effects, vec![whole]);
    let out = step(off.clone(), partitions(2, 3, 4));
    assert!(out.effects.is_empty() && out.state == off, "{:?}", out.effects);
    // On: the shell is asked to split the Goal of the Race.
    let (on, effects) = hard_race(true);
    assert_eq!(effects, vec![whole, Effect::Split { rid: 9 }]);
    assert_eq!(leaf_of(&on), [0]);
    // The Jobs for the two Partitions join the Race and are submitted.
    let (split, effects) = run(on.clone(), &[partitions(2, 3, 4)]);
    let leaf = |seed| Effect::Submit { rid: 9, seed, config: 0, hard: true };
    assert_eq!(effects, vec![leaf(1), leaf(2)]);
    assert_eq!(leaf_of(&split), [0, 1, 2]);
    // Once for an entry.
    let (again, effects) = run(split.clone(), &[partitions(2, 3, 4)]);
    assert!(effects.is_empty() && again == split);
    // Another Driver, another pipeline, a tree without a split, an entry
    // that the Portfolio does not have, a call that is not there: no Job.
    let other_call = Input::Partitions { now: 0, rid: 8, leaves: 2, config: 0, tree: dp_core::certification::Tree { driver: h(3), pipeline: h(4) }, driver: h(3), pipeline: h(4) };
    let other_entry = Input::Partitions { now: 0, rid: 9, leaves: 2, config: 1, tree: dp_core::certification::Tree { driver: h(3), pipeline: h(4) }, driver: h(3), pipeline: h(4) };
    for input in [partitions(2, 8, 4), partitions(2, 3, 8), partitions(1, 3, 4), other_entry, other_call] {
        let (state, effects) = run(on.clone(), &[input]);
        assert!(effects.is_empty() && state == on, "{input:?}");
    }
    // A Goal that is not a Hard_Goal is not split: without a Portfolio
    // there is none.
    let mut cfg = config(1, 1);
    (cfg.certify, cfg.partitioning) = (true, true);
    let (_, effects) = opened(&cfg);
    assert_eq!(effects, vec![submit(9, 0)]);
}

// P-ID: P3.5.5, P3.5.4, P3.5.2
//
// R3.5 criteria 2, 6, 7 and 8 at the machine: a Result for a Partition wins
// nothing alone, though it would be proved-standalone for the whole
// Goal_Version; the complete leaf-Result set gets one certification, and
// its certificate ends the Race with the Verdict certified; any other end
// of that certification leaves its Results unchecked and the Race going.
#[test]
fn a_partitioned_goal_is_proved_by_its_certified_leaf_set_only() {
    let (state, _) = hard_race(true);
    let (split, _) = run(state, &[partitions(2, 3, 4)]);
    let set = Run::Job(1);
    // One leaf Result: no answer, no certification.
    let out = step(split.clone(), result(1, good(), true));
    assert!(out.effects.is_empty(), "{:?}", out.effects);
    assert_eq!(out.log, vec![LogEntry::Lost { call: 9, outcome: Outcome::Unchecked }]);
    assert_eq!(out.state.calls[0].race.jobs[1].status, JobStatus::Awaiting);
    let one = out.state;
    // The other: the set is complete, and its certification starts.
    let (both, effects) = run(one.clone(), &[result(2, good(), true)]);
    assert_eq!(effects, vec![Effect::Certify { rid: 9, run: set, local: false }]);
    let (proved, effects) = run(both.clone(), &[Input::Proof { now: 1, rid: 9, run: set }]);
    assert_eq!(effects, vec![Effect::Check { rid: 9, run: set }]);
    // The checker accepts the Composed_Certificate: certified, and the
    // Job for the whole Goal_Version is cancelled.
    let out = step(proved.clone(), Input::Certificate { now: 2, rid: 9, run: set, facts: facts(true) });
    assert_eq!(out.effects, vec![Effect::CancelJob { rid: 9, seed: 0 }, Effect::Answer { rid: 9, reply: Reply::Valid }]);
    assert_eq!(out.log, vec![LogEntry::Certified { call: 9 }]);
    assert_eq!(dp_core::frontend::verdict_of(&out.state.verdicts, 5).map(|v| v.label), Some(Label::Certified));
    // It does not: no proof label from that certificate (criterion 6), and
    // the Race goes on with the Job for the whole Goal_Version.
    let out = step(proved.clone(), Input::Certificate { now: 2, rid: 9, run: set, facts: facts(false) });
    assert!(out.effects.is_empty(), "{:?}", out.effects);
    assert!(out.state.verdicts.entries.is_empty());
    let jobs = &out.state.calls[0].race.jobs;
    assert_eq!(jobs[0].status, JobStatus::Open);
    assert!(jobs[1..].iter().all(|j| matches!(j.status, JobStatus::Ended(Label::NonProof(_)))), "{jobs:?}");
    // The whole-Goal_Version Result wins with its own label meanwhile.
    let out = step(both, result(0, good(), true));
    assert!(out.effects.contains(&Effect::Answer { rid: 9, reply: Reply::Valid }), "{:?}", out.effects);
    assert_eq!(out.log, vec![LogEntry::Proved { call: 9 }]);
    assert_eq!(dp_core::frontend::verdict_of(&out.state.verdicts, 5).map(|v| v.label), Some(Label::ProvedStandalone));

    // P3.5.2: a set that lacks a leaf is certified at the end of the Race
    // at the latest, so that its Result gets its label, and whatever the
    // shell says of the checker then, it is no proof.
    let (lacking, effects) = run(one, &[Input::JobNotRun { now: 1, rid: 9, seed: 2 }]);
    assert_eq!(effects, vec![Effect::Certify { rid: 9, run: set, local: false }]);
    let (lacking, _) = run(lacking, &[Input::Proof { now: 1, rid: 9, run: set }]);
    let out = step(lacking, Input::Certificate { now: 2, rid: 9, run: set, facts: facts(true) });
    assert!(!out.effects.contains(&Effect::Answer { rid: 9, reply: Reply::Valid }), "{:?}", out.effects);
    assert!(out.state.verdicts.entries.is_empty());
    assert_eq!(out.log, vec![LogEntry::Lost { call: 9, outcome: Outcome::Unchecked }]);
}
