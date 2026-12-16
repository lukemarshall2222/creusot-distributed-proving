//! `arb_coordinator_ops`: inputs of the Coordinator machine (Properties 4
//! and 8): Workers and Front_Ends that join, with offers of every kind of
//! Calibration and binary; submissions, cancellations, Results, failures,
//! heartbeats, disconnections and time; operator commands with and without
//! the operator's signature and with fresh and old serial numbers; and
//! copies of earlier messages.
//!
//! The pinned solver binaries are `h(1)` and `h(2)`, of two platforms;
//! `h(3)` is listed for no Job.

use dp_core::{
    coord::{Input, Offer, Operation},
    verdict::Hash,
};
use proptest::prelude::*;

use super::session_events::h;

/// The peer that sends operator commands.
pub const OPERATOR: u64 = 99;

/// The offer of one prover: mostly one that a Job can be assigned with.
pub fn offer() -> impl Strategy<Value = Offer> {
    let velocity = prop_oneof![
        5 => Just(Some(1_000_000u64)),
        2 => (1u64..5_000_000).prop_map(Some),
        1 => any::<u64>().prop_map(Some),
        1 => Just(Some(0)),
        1 => Just(None),
    ];
    (1u64..3, prop_oneof![4 => Just(1u64), 2 => Just(2u64), 1 => Just(3u64)], velocity)
        .prop_map(|(prover, binary, velocity)| Offer { prover, binary: h(binary), velocity })
}

/// The binaries that the Lock_File of a Job lists for its prover.
pub fn listed() -> impl Strategy<Value = Vec<Hash>> {
    prop_oneof![3 => Just(vec![h(1), h(2)]), 2 => Just(vec![h(1)]), 1 => Just(vec![h(2)]), 1 => Just(vec![])]
}

/// Front_Ends are the peers 1 and 2. The Worker identities are 0 to 3, and
/// the Worker `w` connects as the peer `10 + w` or `20 + w`.
pub fn input() -> impl Strategy<Value = Input> {
    input_of(any::<u64>())
}

fn input_of(msg: impl Strategy<Value = u64> + Clone + 'static) -> impl Strategy<Value = Input> {
    let identity = 0u64..4;
    let worker = (0u64..4, prop::bool::weighted(0.2)).prop_map(|(w, again)| if again { 20 + w } else { 10 + w });
    let front_end = 1u64..3;
    let job = 0u64..20;
    let now = Just(5u64);
    prop_oneof![
        2 => (now, front_end.clone(), msg.clone()).prop_map(|(now, peer, msg)| Input::FrontEndHello { now, peer, msg }),
        5 => (now, identity.clone(), prop::bool::weighted(0.2), msg.clone(), prop::collection::vec(offer(), 0..4),
              prop::bool::weighted(0.95))
            .prop_map(|(now, worker, again, msg, offers, registered)| Input::WorkerHello {
                now, peer: if again { 20 } else { 10 } + worker, msg, worker, offers, registered,
            }),
        8 => (now, front_end.clone(), msg.clone(), job.clone(), 1u64..3, listed(), prop_oneof![3 => 1u64..10_000, 1 => any::<u64>()])
            .prop_map(|(now, peer, msg, job, prover, listed, micros)| Input::Submit { now, peer, msg, job, prover, listed, micros }),
        2 => (now, front_end, msg.clone(), job.clone()).prop_map(|(now, peer, msg, job)| Input::Cancel { now, peer, msg, job }),
        3 => (now, worker.clone(), msg.clone(), job.clone()).prop_map(|(now, peer, msg, job)| Input::Result { now, peer, msg, job }),
        3 => (now, worker.clone(), msg.clone(), job.clone()).prop_map(|(now, peer, msg, job)| Input::Failed { now, peer, msg, job }),
        1 => (now, worker.clone(), msg.clone()).prop_map(|(now, peer, msg)| Input::Heartbeat { now, peer, msg }),
        2 => (now, worker.clone(), msg.clone(), prop::option::of(job))
            .prop_map(|(now, peer, msg, job)| Input::Running { now, peer, msg, job }),
        2 => (now, worker.clone(), msg).prop_map(|(now, peer, msg)| Input::WorkerIdle { now, peer, msg }),
        1 => (now, prop_oneof![4 => worker, 1 => 1u64..3]).prop_map(|(now, peer)| Input::Disconnected { now, peer }),
        1 => prop_oneof![8 => Just(5u64), 1 => Just(2_000_000u64)].prop_map(|now| Input::Tick { now }),
        6 => (
            now,
            prop::bool::weighted(0.8),
            0u64..12,
            prop_oneof![Just(Operation::Register), Just(Operation::Drain), Just(Operation::Remove), Just(Operation::Revoke)],
            identity,
            prop::bool::weighted(0.85),
        )
            .prop_map(|(now, authentic, serial, operation, worker, registered)| Input::Operator {
                now, peer: OPERATOR, authentic, serial, operation, worker, registered,
            }),
    ]
}

/// The message identifier of an input that is a message of a joined peer.
pub fn message_of(input: &mut Input) -> Option<&mut u64> {
    match input {
        Input::FrontEndHello { msg, .. }
        | Input::WorkerHello { msg, .. }
        | Input::Submit { msg, .. }
        | Input::Cancel { msg, .. }
        | Input::Result { msg, .. }
        | Input::Failed { msg, .. }
        | Input::Heartbeat { msg, .. }
        | Input::Running { msg, .. }
        | Input::WorkerIdle { msg, .. } => Some(msg),
        Input::Operator { .. } | Input::Status { .. } | Input::Disconnected { .. } | Input::Tick { .. } => None,
    }
}

/// A run of the Coordinator: two Front_Ends and the Workers join, and then
/// anything happens. Every message has an identifier of its own, except for
/// the copies, which are delivered some time after the first.
pub fn run() -> impl Strategy<Value = Vec<Input>> {
    (
        prop::collection::vec(prop::collection::vec(offer(), 1..4), 3),
        prop::collection::vec((input_of(Just(0)), prop::option::weighted(0.1, any::<prop::sample::Index>())), 1..80),
    )
        .prop_map(|(joining, rest)| {
            let mut all: Vec<Input> = (1..3).map(|peer| Input::FrontEndHello { now: 5, peer, msg: 0 }).collect();
            all.extend(joining.into_iter().zip(0u64..).map(|(offers, worker)| Input::WorkerHello {
                now: 5, peer: 10 + worker, msg: 0, worker, offers, registered: true,
            }));
            for (mut input, copy) in rest {
                let next = all.len() as u64;
                if let Some(msg) = message_of(&mut input) {
                    *msg = next;
                }
                all.push(match copy {
                    Some(index) => all[index.index(all.len())].clone(),
                    None => input,
                });
            }
            all
        })
}
