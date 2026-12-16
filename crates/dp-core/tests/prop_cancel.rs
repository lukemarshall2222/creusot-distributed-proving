// Feature: creusot-distributed-proving, Property 4: Discards are no-ops and handlers are idempotent
// P-ID: P1.5.8, P1.5.9, P1.6.2

//! The Worker machine (R1.5 criteria 5 and 6, R1.6 criterion 12), over
//! generated runs of it: a cancellation stops exactly the Job that it names
//! and is always answered, a Job that is not running leaves the Worker as it
//! is, and a message that arrives twice does what it does once. How soon the
//! processes of a stopped Job are gone is `tests/integration/cluster/`.

use std::collections::BTreeSet;

use dp_core::{
    machine::{LogEntry, Machine},
    trace::TlaAction,
    worker::{on_assign, on_cancel, on_exit, step, Config, Effect, Input, State, Worker},
};
use dp_testkit::gen::worker_ops;
use proptest::{prelude::*, strategy::ValueTree};

fn init() -> State {
    Worker::init(&Config { silence_limit: 100, beat_period: 20 })
}

/// The state without what every message changes: that it was seen, and when.
fn rest(s: &State) -> State {
    State { heard: 0, seen: init().seen, ..s.clone() }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_cancel", 2000))]

    #[test]
    fn a_cancellation_stops_the_job_that_it_names_and_is_answered(run in worker_ops::run()) {
        let mut state = init();
        // The messages of this connection that arrived.
        let mut arrived: BTreeSet<u64> = BTreeSet::new();
        for input in run {
            let before = state.clone();
            let out = step(state, input);
            state = out.state.clone();

            let message = worker_ops::message_of(&mut input.clone()).copied();
            let copy = message.is_some_and(|msg| before.connected && !arrived.insert(msg));
            if matches!(input, Input::Connected { .. }) {
                arrived.clear();
            }
            if copy || (message.is_some() && !before.connected) {
                // P1.6.2, and nobody to hear: nothing happens.
                prop_assert_eq!(out.action, TlaAction::Discard);
                prop_assert_eq!(&state, &before);
                prop_assert!(out.effects.is_empty() && out.log == vec![LogEntry::Discarded]);
                continue;
            }
            match input {
                Input::Cancel { job, .. } if before.running == Some(job) => {
                    // P1.5.8: first the process tree, then the report; and
                    // no Result of it any more.
                    prop_assert_eq!(&out.effects, &vec![Effect::Kill { job }, Effect::SendCancelled { job }]);
                    prop_assert_eq!(state.running, None);
                    let late = step(state.clone(), Input::SolverExit { now: 0, job });
                    prop_assert!(late.effects.is_empty() && late.state == state);
                }
                Input::Cancel { job, .. } => {
                    // P1.5.9.
                    prop_assert_eq!(&out.effects, &vec![Effect::SendNotRunning { job }]);
                    prop_assert_eq!(rest(&state), rest(&before));
                }
                _ => {
                    let reports = out.effects.iter().any(|e| matches!(e, Effect::SendCancelled { .. } | Effect::SendNotRunning { .. }));
                    prop_assert!(!reports, "nobody cancelled: {:?}", out.effects);
                }
            }
            // One Job at a time: what ran and runs no more was stopped or is
            // reported, and what runs now was started.
            if before.running != state.running {
                if let Some(job) = before.running {
                    let ended = [Effect::Kill { job }, Effect::SendResult { job }, Effect::SendFailed { job }];
                    prop_assert!(out.effects.iter().any(|e| ended.contains(e)));
                }
                if let Some(job) = state.running {
                    prop_assert!(out.effects.contains(&Effect::Start { job }), "{:?}", out.effects);
                }
            }
        }
    }

    /// The same for the functions alone, from any Job that runs.
    #[test]
    fn the_functions_of_the_worker_do_what_they_say(running in prop::option::of(0u64..3), job in 0u64..3) {
        let start = State { connected: true, running, ..init() };
        let mut s = start.clone();
        let effects = on_cancel(&mut s, job);
        if running == Some(job) {
            prop_assert_eq!(effects, vec![Effect::Kill { job }, Effect::SendCancelled { job }]);
            prop_assert_eq!(&s, &State { running: None, ..start.clone() });
        } else {
            prop_assert_eq!(effects, vec![Effect::SendNotRunning { job }]);
            prop_assert_eq!(&s, &start);
        }
        // The same cancellation again finds nothing to stop.
        let once = s.clone();
        prop_assert_eq!(on_cancel(&mut s, job), vec![Effect::SendNotRunning { job }]);
        prop_assert_eq!(&s, &once);

        let mut s = start.clone();
        let effects = on_assign(&mut s, job);
        let mut wanted: Vec<Effect> = running.iter().filter(|old| **old != job).map(|old| Effect::Kill { job: *old }).collect();
        if running != Some(job) {
            wanted.push(Effect::Start { job });
        }
        prop_assert_eq!(effects, wanted);
        prop_assert_eq!(s.running, Some(job));
        prop_assert!(on_assign(&mut s, job).is_empty(), "the same assignment again");

        let mut s = start.clone();
        prop_assert_eq!(on_exit(&mut s, job), running == Some(job));
        prop_assert_eq!(s.running, running.filter(|r| *r != job));
    }
}

/// The generated runs cancel running Jobs, other Jobs, and twice.
#[test]
fn the_generated_runs_reach_every_case() {
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let (mut stopped, mut not_running, mut discarded) = (0, 0, 0);
    for _ in 0..200 {
        let mut state = init();
        for input in worker_ops::run().new_tree(&mut runner).unwrap().current() {
            let out = step(state, input);
            state = out.state;
            stopped += out.effects.iter().filter(|e| matches!(e, Effect::SendCancelled { .. })).count();
            not_running += out.effects.iter().filter(|e| matches!(e, Effect::SendNotRunning { .. })).count();
            discarded += usize::from(out.action == TlaAction::Discard);
        }
    }
    assert!(stopped > 100 && not_running > 100 && discarded > 100, "{stopped} {not_running} {discarded}");
}
