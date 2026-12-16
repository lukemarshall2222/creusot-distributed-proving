//! `arb_worker_ops`: inputs of the Worker machine (Properties 4 and 11):
//! connections that come and go, assignments and cancellations of a few
//! Jobs, the ends of their solvers, time, and copies of messages.

use dp_core::worker::Input;
use proptest::prelude::*;

/// One input. The Jobs are 0 to 2, so that a cancellation often names the
/// Job that runs, and often another one. `msg` is set by `run`.
pub fn input() -> impl Strategy<Value = Input> {
    let job = 0u64..3;
    let (now, msg) = (0, 0);
    prop_oneof![
        2 => Just(Input::Connected { now }),
        6 => job.clone().prop_map(move |job| Input::Assign { now, msg, job }),
        6 => job.clone().prop_map(move |job| Input::Cancel { now, msg, job }),
        2 => Just(Input::Heartbeat { now, msg }),
        3 => job.clone().prop_map(move |job| Input::SolverExit { now, job }),
        1 => job.prop_map(move |job| Input::StartFailed { now, job }),
        1 => Just(Input::Disconnected { now }),
        3 => Just(Input::Tick { now }),
    ]
}

/// A run of a Worker that connects first. Every message has an identifier of
/// its own, except for the copies.
pub fn run() -> impl Strategy<Value = Vec<Input>> {
    let step = (0u64..15, input(), prop::option::weighted(0.15, any::<prop::sample::Index>()));
    prop::collection::vec(step, 1..60).prop_map(|steps| {
        let (mut now, mut all, mut sent) = (0, vec![Input::Connected { now: 0 }], Vec::new());
        for (wait, mut input, copy) in steps {
            now += wait;
            if let (Some(which), false) = (copy, sent.is_empty()) {
                input = sent[which.index(sent.len())];
            } else if let Some(msg) = message_of(&mut input) {
                *msg = sent.len() as u64;
                sent.push(input);
            }
            *now_of(&mut input) = now;
            all.push(input);
        }
        all
    })
}

/// The identifier of an input that is a message of the Coordinator.
pub fn message_of(input: &mut Input) -> Option<&mut u64> {
    match input {
        Input::Assign { msg, .. } | Input::Cancel { msg, .. } | Input::Heartbeat { msg, .. } => Some(msg),
        _ => None,
    }
}

fn now_of(input: &mut Input) -> &mut u64 {
    match input {
        Input::Connected { now }
        | Input::Assign { now, .. }
        | Input::Cancel { now, .. }
        | Input::Heartbeat { now, .. }
        | Input::SolverExit { now, .. }
        | Input::StartFailed { now, .. }
        | Input::Disconnected { now }
        | Input::Tick { now } => now,
    }
}
