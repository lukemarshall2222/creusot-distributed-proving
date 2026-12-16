// Feature: creusot-distributed-proving, Property 8: Only the operator commands, and each command once
// P-ID: P1.7.1, P1.7.2, P1.7.3, P1.7.4, P1.7.5, P1.7.6, P1.7.7, P1.7.8, P1.7.9

//! Tests of the operator commands of the Coordinator machine (R1.7), over
//! generated runs of it:
//!
//! - a command is taken exactly when it carries the operator's signature
//!   and a serial number larger than every one taken before, and names a
//!   registered Worker; a revocation needs no serial number; the reply
//!   says which;
//! - a command that is not taken changes nothing;
//! - a drained Worker gets no new Job until it is registered again, also
//!   when it connects again;
//! - a removed or revoked Worker is gone, its connection is closed, and a
//!   revocation is announced to every Front_End;
//! - a Worker that is revoked or not registered does not join;
//! - another Worker registry disconnects exactly the Workers that it does
//!   not list and those whose credential is revoked, and ends no drain of
//!   a Worker that it lists;
//! - the status report is the state.

use std::collections::{BTreeMap, BTreeSet};

use dp_core::{
    coord::{apply_operator, eligible, status, step, Config, Coordinator, Effect, Entry, Input, Operation, State},
    machine::Machine,
    trace::TlaAction,
};
use dp_testkit::gen::coordinator_ops::run;
use proptest::prelude::*;

fn config(serial: u64) -> Config {
    Config { silence_limit: 1_000_000, front_end_silence: 1_000_000, beat_period: 1_000_000, retries: 2, serial, incarnation: 4, registry: Vec::new() }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_operator", 1000))]

    #[test]
    fn only_the_operator_commands_and_each_command_once(start in 0u64..4, inputs in run()) {
        let mut state: State = Coordinator::init(&config(start));
        prop_assert_eq!(state.serial, start);
        // The Workers that are drained, each with the Job that it ran when
        // it was drained: that one ends normally, and may be sent to it
        // again if it says that it runs nothing.
        let mut drained: BTreeMap<u64, Option<u64>> = BTreeMap::new();
        let mut revoked: BTreeSet<u64> = BTreeSet::new();
        for input in inputs {
            let before = state.clone();
            let out = step(state, input.clone());
            state = out.state;
            // The serial number of the last command taken never goes back.
            prop_assert!(state.serial >= before.serial);
            let identity = |peer: u64| state.workers.iter().find(|w| w.peer == peer).map(|w| w.id);

            if let Input::Operator { peer, authentic, serial, operation, worker, registered, .. } = input {
                let taken = authentic && registered && (serial > before.serial || operation == Operation::Revoke);
                let replies: Vec<Effect> =
                    out.effects.iter().filter(|e| matches!(e, Effect::OperatorReply { .. })).cloned().collect();
                prop_assert_eq!(replies, vec![Effect::OperatorReply { peer, serial, taken }]);
                if !taken {
                    // P1.7.7: nothing changes.
                    prop_assert_eq!(&state, &before);
                    prop_assert_eq!(out.effects.len(), 1);
                    prop_assert_eq!(out.action, TlaAction::Discard);
                    continue;
                }
                prop_assert_eq!(state.serial, if operation == Operation::Revoke { before.serial } else { serial });
                let old = before.workers.iter().find(|w| w.id == worker);
                match operation {
                    Operation::Register => {
                        drained.remove(&worker);
                    }
                    Operation::Drain => {
                        let running = old.and_then(|w| w.busy.as_ref()).map(|j| j.id);
                        drained.entry(worker).or_insert(running);
                    }
                    Operation::Remove | Operation::Revoke => {
                        prop_assert!(!state.workers.iter().any(|w| w.id == worker), "the Worker is still there");
                        if let Some(old) = old {
                            let closed = out.effects.contains(&Effect::Drop { peer: old.peer });
                            prop_assert!(closed);
                        }
                    }
                }
                if operation == Operation::Revoke {
                    revoked.insert(worker);
                }
                // P1.7.4: draining takes no connection and no Job away.
                if matches!(operation, Operation::Drain | Operation::Register) {
                    let closed = out.effects.iter().any(|e| matches!(e, Effect::Drop { .. } | Effect::CancelAt { .. }));
                    prop_assert!(!closed);
                    for w in before.workers.iter().filter(|w| w.busy.is_some()) {
                        prop_assert!(state.workers.iter().any(|k| k.peer == w.peer && k.busy == w.busy));
                    }
                }
                // A revocation reaches every Front_End, also when the
                // Worker is not connected; nothing else is announced.
                let announced: Vec<u64> = out.effects.iter()
                    .filter_map(|e| match e { Effect::Announce { front_end } => Some(*front_end), _ => None })
                    .collect();
                let front_ends: Vec<u64> = before.front_ends.iter().map(|f| f.peer).collect();
                prop_assert_eq!(announced, if operation == Operation::Revoke { front_ends } else { Vec::new() });
            } else if let Input::Registry { listed, .. } = &input {
                prop_assert_eq!(state.serial, before.serial);
                drained.retain(|w, _| listed.iter().any(|l| l.worker == *w));
                // A Worker that is new here may have been drained under
                // another credential.
                for l in listed.iter().filter(|l| l.drained && !before.registry.iter().any(|e| e.worker == l.worker)) {
                    drained.insert(l.worker, None);
                }
                revoked = listed.iter().filter(|l| l.revoked).map(|l| l.worker).collect();
                let known: Vec<(u64, bool)> = state.registry.iter().map(|e| (e.worker, e.revoked)).collect();
                prop_assert_eq!(known, listed.iter().map(|l| (l.worker, l.revoked)).collect::<Vec<_>>());
                let stays = |w: u64| listed.iter().any(|l| l.worker == w && !l.revoked);
                for w in &before.workers {
                    let here = state.workers.iter().any(|k| k.peer == w.peer);
                    prop_assert_eq!(here, stays(w.id), "Worker {}", w.id);
                    let closed = out.effects.contains(&Effect::Drop { peer: w.peer });
                    prop_assert_eq!(closed, !here);
                }
                let commands = out.effects.iter().any(|e| matches!(e, Effect::Announce { .. } | Effect::OperatorReply { .. }));
                prop_assert!(!commands);
            } else {
                // No other input takes a command or announces one, nor does
                // it change who is drained or revoked.
                prop_assert_eq!(state.serial, before.serial, "{:?}", input);
                let commands = out.effects.iter().any(|e| matches!(e, Effect::Announce { .. } | Effect::OperatorReply { .. }));
                prop_assert!(!commands);
            }
            // P1.7.9: whoever is not registered, or revoked, does not join.
            if let Input::WorkerHello { peer, worker, registered, .. } = &input {
                if (!registered || revoked.contains(worker)) && out.action != TlaAction::Discard {
                    prop_assert!(identity(*peer).is_none(), "a Worker joined that may not");
                    let closed = out.effects.contains(&Effect::Drop { peer: *peer });
                    prop_assert!(closed);
                }
            }

            // P1.7.1: a drained Worker gets no new Job, whatever the input,
            // and whatever connection it has.
            for effect in &out.effects {
                if let Effect::Assign { worker, job, .. } = effect {
                    let id = identity(*worker).expect("a Job goes to a connected Worker");
                    if let Some(running) = drained.get(&id) {
                        prop_assert_eq!(*running, Some(*job), "a new Job for the drained Worker {}", id);
                    }
                }
            }
            for (worker, running) in drained.iter_mut() {
                let now = state.workers.iter().find(|w| w.id == *worker).and_then(|w| w.busy.as_ref()).map(|j| j.id);
                prop_assert!(now.is_none() || now == *running, "the drained Worker {} has the Job {:?}", worker, now);
                *running = now;
            }

            // P1.7.3: the eligible Workers are the connected ones that are
            // neither drained nor revoked.
            for w in &state.workers {
                prop_assert!(!revoked.contains(&w.id), "a revoked Worker is connected");
                prop_assert_eq!(eligible(&state.registry, w), !drained.contains_key(&w.id));
            }
            // One connection for each Worker, and one entry.
            let connected: BTreeSet<u64> = state.workers.iter().map(|w| w.id).collect();
            prop_assert_eq!(connected.len(), state.workers.len());
            let known: BTreeSet<u64> = state.registry.iter().map(|e| e.worker).collect();
            prop_assert_eq!(known.len(), state.registry.len());

            // P1.7.6: the report has exactly the Jobs and the Workers.
            let report = status(&state);
            prop_assert_eq!(report.incarnation, 4);
            prop_assert_eq!(report.front_ends, state.front_ends.len());
            let queued = state.queue.iter().map(|j| (j.id, j.front_end, None));
            let running = state.workers.iter().filter_map(|w| w.busy.as_ref().map(|j| (j.id, j.front_end, Some(w.id))));
            prop_assert!(report.jobs.iter().map(|j| (j.job, j.front_end, j.worker)).eq(queued.chain(running)));
            for (reported, job) in report.jobs.iter().zip(&state.queue) {
                // Whoever waits with no Worker for it was told so.
                prop_assert_eq!(reported.no_eligible, job.reported);
            }
            prop_assert!(report.workers.iter().map(|w| w.worker).eq(state.registry.iter().map(|e| e.worker)));
            for w in &report.workers {
                let here = state.workers.iter().find(|k| k.id == w.worker);
                prop_assert_eq!(w.connected, here.is_some());
                prop_assert_eq!(w.eligible, here.is_some() && !drained.contains_key(&w.worker));
                prop_assert_eq!(w.drained, drained.contains_key(&w.worker));
                prop_assert_eq!(w.revoked, revoked.contains(&w.worker));
                prop_assert_eq!(w.job, here.and_then(|k| k.busy.as_ref()).map(|j| j.id));
                prop_assert_eq!(&w.offers, &here.map(|k| k.offers.clone()).unwrap_or_default());
            }
        }
    }

    /// P1.7.8: a command that is delivered twice does what it does once. A
    /// revocation is taken again, and changes nothing more.
    #[test]
    fn a_command_is_idempotent(
        inputs in run(),
        worker in 0u64..5,
        operation in prop::sample::select(vec![Operation::Register, Operation::Drain, Operation::Remove, Operation::Revoke]),
    ) {
        let mut state: State = Coordinator::init(&config(0));
        for input in inputs {
            state = step(state, input).state;
        }
        let mut effects = Vec::new();
        let serial = state.serial + 1;
        prop_assert!(apply_operator(&mut state, true, serial, operation, worker, true, &mut effects));
        let once = state.clone();
        effects.clear();
        prop_assert_eq!(
            apply_operator(&mut state, true, serial, operation, worker, true, &mut effects),
            operation == Operation::Revoke,
        );
        prop_assert!(state == once && effects.is_empty());
        // Nor does the same command with a new number change more.
        prop_assert!(apply_operator(&mut state, true, once.serial + 1, operation, worker, true, &mut effects));
        prop_assert!(effects.is_empty());
        prop_assert_eq!(&state.registry, &once.registry);
        prop_assert_eq!(&state.workers, &once.workers);
        prop_assert_eq!(&state.queue, &once.queue);
    }
}

/// A Coordinator that starts again keeps the serial number, the drains and
/// the revocations that it was started with.
#[test]
fn a_restart_keeps_what_the_operator_said() {
    let mut cfg = config(7);
    cfg.registry = vec![Entry { worker: 1, drained: true, revoked: false }, Entry { worker: 2, drained: false, revoked: true }];
    let state: State = Coordinator::init(&cfg);
    let command = |serial| Input::Operator {
        now: 1, peer: 99, authentic: true, serial, operation: Operation::Drain, worker: 3, registered: true,
    };
    for serial in [0, 6, 7] {
        let out = step(state.clone(), command(serial));
        assert_eq!(out.effects, vec![Effect::OperatorReply { peer: 99, serial, taken: false }]);
        assert_eq!(out.state, state);
    }
    let out = step(state.clone(), command(8));
    assert_eq!(out.effects, vec![Effect::OperatorReply { peer: 99, serial: 8, taken: true }]);
    assert_eq!(out.state.serial, 8);
    let hello = |peer, worker| Input::WorkerHello { now: 1, peer, msg: 0, worker, offers: Vec::new(), registered: true };
    let state = step(step(state, hello(11, 1)).state, hello(12, 2)).state;
    assert_eq!(state.workers.iter().map(|w| w.id).collect::<Vec<_>>(), vec![1]);
    assert!(!eligible(&state.registry, &state.workers[0]));
}
