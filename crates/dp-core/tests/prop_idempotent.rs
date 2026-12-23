// Feature: creusot-distributed-proving, Property 4: Discards are no-ops and handlers are idempotent
// P-ID: P1.3.4, P1.6.2, P1.7.7, P1.7.8

//! What arrives more than once at the Coordinator, its operator handler and
//! the Verdict_Recorder does what it does once (R1.6 criteria 11 and 13,
//! R1.7 criteria 3, 5, 10 and 11), and what is discarded changes nothing.
//! The Worker's part is `prop_cancel.rs`.

use dp_core::{
    coord::{self, Coordinator, Effect, Input, State},
    frontend::{self, FrontEnd},
    labels::Outcome,
    machine::{LogEntry, Machine},
    race::JobStatus,
    trace::TlaAction,
    verdict::{Label, UnpatchedSolver},
};
use dp_testkit::gen::{
    coordinator_ops::{message_of, moves, Player},
    session_events::{full_session, h},
};
use proptest::{prelude::*, strategy::ValueTree};

fn coordinator() -> State {
    Coordinator::init(&coord::Config {
        silence_limit: 100, front_end_silence: 100, beat_period: 20, retries: 2, serial: 0, incarnation: 1, registry: Vec::new(),
    })
}

fn front_end(racer: bool, certify: bool) -> frontend::State {
    FrontEnd::init(&frontend::Config { partitioning: false,
        local_jobs: 1, seeds: 3, portfolio: 0, hardness: dp_core::race::HardnessRule::EveryEscalated, max_open: usize::MAX, race_limit: 0, fast_remote: false, job_margin: 10, goal_limit: 0, cert_limits: dp_core::certification::Limits { proof: 0, check: 0 }, local_racer: racer, certify, silence_limit: 0,
        beat_period: u64::MAX, certify_all: false, fallback_unresolved: false, stop_on_invalid: false,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
        empty_imports_hash: h(0),
        sharing: false,
    })
}

/// The connection on which the input arrived is there after the step: one
/// that the Coordinator closed brings nothing more.
fn still_open(effects: &[Effect], input: &Input) -> bool {
    let peer = match input {
        Input::WorkerHello { peer, .. } => *peer,
        _ => return true,
    };
    !effects.contains(&Effect::Drop { peer })
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_idempotent", 1000))]

    /// P1.6.2 for the Coordinator: any input again, and again, after any run.
    /// P1.7.7 and P1.7.8 are the case of an operator command.
    #[test]
    fn the_coordinator_takes_every_input_once(run in moves(), copies in 1usize..4) {
        let (mut state, mut player) = (coordinator(), Player::default());
        for m in run {
            let Some(input) = player.next(&state, m) else { continue };
            let before = state.clone();
            let first = coord::step(state, input.clone());
            if let Input::Operator { .. } = &input {
                if first.action == TlaAction::Discard {
                    prop_assert_eq!(&first.state, &before);
                }
            }
            state = first.state;
            if !still_open(&first.effects, &input) {
                continue;
            }
            let revocation = matches!(input, Input::Operator { operation: coord::Operation::Revoke, .. });
            for _ in 0..copies {
                let again = coord::step(state.clone(), input.clone());
                prop_assert_eq!(&again.state, &state, "{:?} changes something each time", input);
                // Nor is anything sent because of it, but for the answer to
                // whoever asks.
                let silent = again.effects.iter().all(|e| match e {
                    // A revocation has no serial number: it is taken again,
                    // and the Front_Ends hear of it again.
                    Effect::OperatorReply { taken, .. } => !taken || revocation,
                    Effect::Announce { .. } => revocation,
                    Effect::Report { .. } => matches!(input, Input::Status { .. }),
                    _ => false,
                });
                prop_assert!(silent, "{:?} twice: {:?}", input, again.effects);
            }
            // Of two messages with one identifier the first wins: another
            // message with this one's identifier is not looked at.
            if let Some(&mut msg) = message_of(&mut input.clone()) {
                let (now, peer) = (0, peer_of(&input));
                let running = state.workers.iter().find(|w| w.peer == peer).and_then(|w| w.busy.as_ref()).map(|j| j.id);
                let queued = state.queue.iter().find(|j| j.front_end == peer).map(|j| j.id);
                let others = [
                    running.map(|job| Input::Failed { now, peer, msg, job }),
                    queued.map(|job| Input::Cancel { now, peer, msg, job }),
                ];
                for other in others.into_iter().flatten() {
                    let out = coord::step(state.clone(), other);
                    prop_assert!(out.effects.is_empty());
                    prop_assert_eq!(&out.state, &state);
                }
            }
        }
    }

    /// P1.6.2 and P1.3.4 for the Verdict_Recorder, and the rest of the
    /// Front_End: any input again after any Session, and no trace of what is
    /// discarded but one log entry.
    #[test]
    fn the_front_end_takes_every_input_once(
        inputs in full_session(), racer in any::<bool>(), certify in any::<bool>(), copies in 1usize..4,
    ) {
        let mut state = front_end(racer, certify);
        for input in inputs {
            let before = state.clone();
            let first = frontend::step(state, input);
            if first.action == TlaAction::Discard {
                prop_assert_eq!(&first.state, &before);
                prop_assert!(first.effects.is_empty() && first.log == vec![LogEntry::Discarded]);
            }
            // A Result that is refused, and that ends its Job all the same
            // (R2.2 criterion 24), does nothing but that.
            if let (frontend::Input::RemoteResult { now, rid, seed, .. }, [LogEntry::Rejected { .. }]) = (input, &first.log[..]) {
                let mut wanted = before.clone();
                let Some(call) = wanted.calls.iter_mut().find(|c| c.rid == rid && c.place == frontend::Place::Remote) else {
                    // Of a Race that has ended.
                    prop_assert_eq!(&first.state.calls, &before.calls);
                    prop_assert!(first.effects.is_empty() && first.state.verdicts == before.verdicts);
                    state = first.state;
                    continue;
                };
                call.race.jobs[seed as usize].status = JobStatus::Ended(Label::NonProof(Outcome::Failed));
                call.answered = true;
                // At the deadline the race ends with it.
                if now < call.race.deadline && call.race.jobs.iter().any(|j| j.status == JobStatus::Open) {
                    prop_assert_eq!(&first.state, &wanted);
                    prop_assert!(first.effects.is_empty());
                }
                prop_assert_eq!(&first.state.verdicts, &before.verdicts);
            }
            state = first.state;
            for _ in 0..copies {
                let again = frontend::step(state.clone(), input);
                prop_assert_eq!(&again.state, &state, "{:?} changes something each time", input);
                prop_assert!(again.effects.is_empty(), "{:?} twice: {:?}", input, again.effects);
            }
        }
    }
}

fn peer_of(input: &Input) -> u64 {
    match input {
        Input::FrontEndHello { peer, .. }
        | Input::WorkerHello { peer, .. }
        | Input::Operator { peer, .. }
        | Input::Status { peer, .. }
        | Input::Submit { peer, .. }
        | Input::Cancel { peer, .. }
        | Input::Result { peer, .. }
        | Input::Failed { peer, .. }
        | Input::Heartbeat { peer, .. }
        | Input::Running { peer, .. }
        | Input::WorkerIdle { peer, .. }
        | Input::Disconnected { peer, .. } => *peer,
        Input::Registry { .. } | Input::Tick { .. } => 0,
    }
}

/// The Sessions refuse Results that end a Job while others are open, and
/// Results that end none.
#[test]
fn the_generated_sessions_refuse_both_kinds_of_results() {
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let (mut ended, mut ignored) = (0, 0);
    for _ in 0..600 {
        let mut state = front_end(false, true);
        for input in full_session().new_tree(&mut runner).unwrap().current() {
            let open = |s: &frontend::State| s.calls.iter().flat_map(|c| &c.race.jobs).filter(|j| j.status == JobStatus::Open).count();
            let before = open(&state);
            let out = frontend::step(state, input);
            state = out.state;
            if matches!(input, frontend::Input::RemoteResult { .. }) && before > 0 {
                ended += usize::from(matches!(out.log[..], [LogEntry::Rejected { .. }]));
                ignored += usize::from(out.action == TlaAction::Discard);
            }
        }
    }
    assert!(ended > 50 && ignored > 50, "{ended} {ignored}");
}
