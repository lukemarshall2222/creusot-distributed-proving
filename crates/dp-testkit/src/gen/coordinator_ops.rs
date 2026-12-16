//! `arb_coordinator_ops`: inputs of the Coordinator machine (Properties 4
//! and 8): Workers and Front_Ends that join, with offers of every kind of
//! Calibration and binary; submissions, cancellations, Results, failures,
//! heartbeats, disconnections and time; operator commands with and without
//! the operator's signature and with fresh and old serial numbers; other
//! Worker registries; and
//! copies of earlier messages.
//!
//! The pinned solver binaries are `h(1)` and `h(2)`, of two platforms;
//! `h(3)` is listed for no Job.

use dp_core::{
    coord::{Input, Listed, Offer, Operation, State},
    verdict::Hash,
};
use proptest::{prelude::*, sample::Index};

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
        1 => (now, registry()).prop_map(|(now, listed)| Input::Registry { now, listed }),
    ]
}

/// What a Worker registry lists: most of the identities, some of them with
/// a revoked credential.
pub fn registry() -> impl Strategy<Value = Vec<Listed>> {
    prop::collection::vec((prop::bool::weighted(0.8), (prop::bool::weighted(0.15), prop::bool::weighted(0.05))), 4).prop_map(|all| {
        all.into_iter().zip(0u64..).filter(|((there, _), _)| *there).map(|((_, (revoked, drained)), worker)| Listed { worker, revoked, drained }).collect()
    })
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
        Input::Operator { .. } | Input::Registry { .. } | Input::Status { .. } | Input::Disconnected { .. } | Input::Tick { .. } => None,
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

/// A move of a run that is played against the machine: what happens depends
/// on the state that it meets, because inputs with numbers chosen before the
/// run seldom name a Job that a Worker runs at that moment.
#[derive(Clone, Debug)]
pub enum Move {
    /// An input chosen without a look at the state.
    Any(Input),
    /// A busy Worker ends its Job, with a Result or without one.
    End { which: Index, result: bool },
    /// The Front_End of a Job that is held cancels it.
    Cancel { which: Index },
    /// A Worker reports a Job that it was told to stop.
    Stopped { which: Index, result: bool },
    /// A Worker says that it runs its Job.
    Runs { which: Index },
    /// A Worker says that it runs nothing.
    Idles { which: Index },
    /// The Worker of some connection connects again on another one.
    Reconnect { which: Index, offers: Vec<Offer> },
    /// The connection of a busy Worker closes, or the operator removes,
    /// revokes or drains that Worker.
    Lose { which: Index, how: u8 },
    /// A peer sends a heartbeat.
    Beat { which: Index },
    /// A message that was sent before arrives once more.
    Copy { which: Index },
    /// The clock of the Coordinator.
    Tick,
}

/// A run: moves, and how much time passes before each.
pub fn moves() -> impl Strategy<Value = Vec<(u64, Move)>> {
    let which = any::<Index>;
    let one = prop_oneof![
        8 => input_of(Just(0)).prop_map(Move::Any),
        6 => (which(), prop::bool::weighted(0.3)).prop_map(|(which, result)| Move::End { which, result }),
        2 => which().prop_map(|which| Move::Cancel { which }),
        2 => (which(), prop::bool::weighted(0.3)).prop_map(|(which, result)| Move::Stopped { which, result }),
        1 => which().prop_map(|which| Move::Runs { which }),
        1 => which().prop_map(|which| Move::Idles { which }),
        1 => (which(), prop::collection::vec(offer(), 1..4)).prop_map(|(which, offers)| Move::Reconnect { which, offers }),
        2 => (which(), 0u8..5).prop_map(|(which, how)| Move::Lose { which, how }),
        9 => which().prop_map(|which| Move::Beat { which }),
        2 => which().prop_map(|which| Move::Copy { which }),
        3 => Just(Move::Tick),
    ];
    let joining = (prop::collection::vec(prop::collection::vec(offer(), 1..4), 3)).prop_map(|joining| {
        let hello = |peer| (0, Move::Any(Input::FrontEndHello { now: 0, peer, msg: 0 }));
        let mut all = vec![hello(1), hello(2)];
        all.extend(joining.into_iter().zip(0u64..).map(|(offers, worker)| {
            (0, Move::Any(Input::WorkerHello { now: 0, peer: 10 + worker, msg: 0, worker, offers, registered: true }))
        }));
        all
    });
    (joining, prop::collection::vec((prop_oneof![19 => 0u64..3, 1 => 60u64..110], one), 1..90)).prop_map(|(mut all, rest)| {
        all.extend(rest);
        all
    })
}

/// Turns moves into inputs. Every message gets an identifier of its own, and
/// every new connection of a Worker a number that was not used before.
#[derive(Default)]
pub struct Player {
    now: u64,
    sent: Vec<Input>,
    connections: u64,
}

impl Player {
    /// The messages that were sent so far.
    pub fn sent(&self) -> &[Input] {
        &self.sent
    }

    /// The input that the move is in this state, if it is one.
    pub fn next(&mut self, state: &State, (wait, m): (u64, Move)) -> Option<Input> {
        fn some<'a, T>(which: &Index, from: Vec<&'a T>) -> Option<&'a T> {
            (!from.is_empty()).then(|| from[which.index(from.len())])
        }
        self.now += wait;
        let now = self.now;
        let msg = self.sent.len() as u64;
        let workers = || state.workers.iter();
        let mut input = match m {
            Move::Copy { which } => {
                let mut copy = some(&which, self.sent.iter().collect())?.clone();
                *now_of(&mut copy) = now;
                return Some(copy);
            }
            Move::Any(input) => input,
            Move::Tick => Input::Tick { now },
            Move::End { which, result } => {
                let w = some(&which, workers().filter(|w| w.busy.is_some()).collect())?;
                let (peer, job) = (w.peer, w.busy.as_ref()?.id);
                if result { Input::Result { now, peer, msg, job } } else { Input::Failed { now, peer, msg, job } }
            }
            Move::Cancel { which } => {
                let held = state.queue.iter().chain(workers().filter_map(|w| w.busy.as_ref())).collect();
                let j = some(&which, held)?;
                Input::Cancel { now, peer: j.front_end, msg, job: j.id }
            }
            Move::Stopped { which, result } => {
                let w = some(&which, workers().filter(|w| !w.stopping.is_empty()).collect())?;
                let (peer, job) = (w.peer, w.stopping[0].job);
                if result { Input::Result { now, peer, msg, job } } else { Input::Failed { now, peer, msg, job } }
            }
            Move::Runs { which } => {
                let w = some(&which, workers().collect())?;
                Input::Running { now, peer: w.peer, msg, job: w.busy.as_ref().map(|j| j.id) }
            }
            Move::Lose { which, how } => {
                let w = some(&which, workers().filter(|w| w.busy.is_some()).collect())?;
                let operation = match how {
                    0 | 1 => return Some(Input::Disconnected { now, peer: w.peer }),
                    2 => Operation::Remove,
                    3 => Operation::Revoke,
                    _ => Operation::Drain,
                };
                let serial = state.serial + 1;
                Input::Operator { now, peer: OPERATOR, authentic: true, serial, operation, worker: w.id, registered: true }
            }
            Move::Beat { which } => {
                let peers: Vec<u64> = workers().map(|w| w.peer).chain(state.front_ends.iter().map(|f| f.peer)).collect();
                Input::Heartbeat { now, peer: *some(&which, peers.iter().collect())?, msg }
            }
            Move::Idles { which } => Input::WorkerIdle { now, peer: some(&which, workers().collect())?.peer, msg },
            Move::Reconnect { which, offers } => {
                let worker = some(&which, workers().collect())?.id;
                self.connections += 1;
                Input::WorkerHello { now, peer: 1000 + self.connections, msg, worker, offers, registered: true }
            }
        };
        *now_of(&mut input) = now;
        if let Some(m) = message_of(&mut input) {
            *m = msg;
            self.sent.push(input.clone());
        }
        Some(input)
    }
}

/// When the input arrives.
fn now_of(input: &mut Input) -> &mut u64 {
    match input {
        Input::FrontEndHello { now, .. }
        | Input::WorkerHello { now, .. }
        | Input::Operator { now, .. }
        | Input::Registry { now, .. }
        | Input::Status { now, .. }
        | Input::Submit { now, .. }
        | Input::Cancel { now, .. }
        | Input::Result { now, .. }
        | Input::Failed { now, .. }
        | Input::Heartbeat { now, .. }
        | Input::Running { now, .. }
        | Input::WorkerIdle { now, .. }
        | Input::Disconnected { now, .. }
        | Input::Tick { now } => now,
    }
}
