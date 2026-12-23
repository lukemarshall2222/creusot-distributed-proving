// Feature: creusot-distributed-proving, Property 8: Coordinator protocol safety
// P-ID: P1.1.2, P1.1.7, P1.1.10, P1.4.1, P1.4.2, P1.4.6, P1.5.1, P1.5.6, P1.5.13, P1.6.4, P1.6.5, P1.6.10, P1.6.11, P1.6.14, P1.7.1, P1.7.3, P1.7.4, P1.7.5, P1.7.9

//! Assignment by the Coordinator machine (R1.1), and the umbrella test of
//! Property 8 over generated runs of the Coordinator and of the Front_End.
//!
//! `Model` keeps what the requirements say from the inputs alone: who is
//! connected with which offer, whom the operator drained or revoked, which
//! Jobs were submitted and how often each was assigned. Every step of the
//! machine is checked against it.

use std::collections::{BTreeMap, BTreeSet};

use dp_core::{
    calibration::scale,
    coord::{self, step, Attempt, Config, Coordinator, Effect, Failure, Input, Job, Offer, Operation, State},
    frontend::{self, FrontEnd},
    machine::{Machine, Step},
    trace::TlaAction,
    verdict::Hash,
};
use dp_formats::lockfile::LockFile;
use dp_testkit::gen::{
    coordinator_ops::{moves, Move, Player},
    session_events::{full_session, h},
};
use proptest::{prelude::*, strategy::ValueTree, test_runner::TestCaseError};

const SILENCE: u64 = 100;
const RETRIES: u64 = 2;

fn init() -> State {
    Coordinator::init(&Config {
        silence_limit: SILENCE, front_end_silence: SILENCE, beat_period: 20, retries: RETRIES, serial: 0, incarnation: 1, registry: Vec::new(),
    })
}

/// A Job as its Front_End submitted it.
#[derive(Clone, Debug)]
struct Submitted {
    prover: u64,
    listed: Vec<Hash>,
    micros: u64,
    assignments: u64,
}

/// What a run did, so that a test can see that it did something.
#[derive(Default, Debug)]
struct Seen {
    assigned: u64,
    reassigned: u64,
    failed: BTreeMap<String, u64>,
    given_up: u64,
    cancelled: u64,
    stopped_reports: u64,
    orphans: u64,
    sessions_dropped: u64,
    waiting: u64,
}

#[derive(Default)]
struct Model {
    /// The identity and the last offer of each connection.
    workers: BTreeMap<u64, (u64, Vec<Offer>)>,
    drained: BTreeSet<u64>,
    revoked: BTreeSet<u64>,
    /// When each connection was last heard from.
    heard: BTreeMap<u64, u64>,
    jobs: BTreeMap<(u64, u64), Submitted>,
    seen: Seen,
}

fn key(job: &Job) -> (u64, u64) {
    (job.front_end, job.id)
}

/// The Jobs that the Coordinator holds for a Worker or gave to one.
fn held(s: &State) -> BTreeMap<(u64, u64), Option<u64>> {
    let running = s.workers.iter().filter_map(|w| w.busy.as_ref().map(|j| (key(j), Some(w.peer))));
    s.queue.iter().map(|j| (key(j), None)).chain(running).collect()
}

impl Model {
    /// The Calibration with which the Worker may run the Job, from the text
    /// of R1.1 criterion 4, R1.4 criterion 3 and R1.7 criterion 2.
    fn may_run(&self, peer: u64, job: &Submitted) -> Option<u64> {
        let (identity, offers) = self.workers.get(&peer)?;
        if self.drained.contains(identity) || self.revoked.contains(identity) {
            return None;
        }
        self.offered(offers, job)
    }

    fn offered(&self, offers: &[Offer], job: &Submitted) -> Option<u64> {
        offers
            .iter()
            .filter(|o| o.prover == job.prover && job.listed.contains(&o.binary))
            .find_map(|o| o.velocity.filter(|v| *v > 0))
    }

    /// Checks one step of the Coordinator.
    fn observe(&mut self, before: &State, input: &Input, out: &Step<State, Effect>) -> Result<(), TestCaseError> {
        let after = &out.state;
        let has = |e: &Effect| out.effects.contains(e);
        if out.action == TlaAction::Discard {
            // Only the deduplication and the last sign of life may change.
            prop_assert_eq!(held(before), held(after));
            prop_assert!(!out.effects.iter().any(|e| !matches!(e, Effect::OperatorReply { .. })), "{:?}", out.effects);
        }

        // Why the assignment of a Worker that is there no more has failed.
        let mut reasons: BTreeMap<u64, Failure> = BTreeMap::new();
        match input {
            Input::WorkerHello { now: t, peer, worker, offers, .. } => {
                if out.action == TlaAction::WorkerJoined {
                    // P1.7.9: a revoked Worker does not join.
                    prop_assert!(!self.revoked.contains(worker));
                    for (old, (identity, _)) in &self.workers {
                        if identity == worker && old != peer {
                            reasons.insert(*old, Failure::Reconnected);
                        }
                    }
                    self.workers.retain(|old, (identity, _)| identity != worker || old == peer);
                    self.workers.insert(*peer, (*worker, offers.clone()));
                    self.heard.insert(*peer, *t);
                } else if out.action == TlaAction::PeerLost && self.workers.remove(peer).is_some() {
                    let other = before.workers.iter().any(|w| w.peer == *peer && w.id != *worker);
                    let refused = matches!(input, Input::WorkerHello { registered: false, .. }) || self.revoked.contains(worker);
                    reasons.insert(*peer, if refused || !other { Failure::Revoked } else { Failure::Disconnected });
                }
            }
            Input::FrontEndHello { now: t, peer, .. } => {
                if out.action == TlaAction::FrontEndJoined {
                    self.heard.insert(*peer, *t);
                }
            }
            Input::Submit { peer, job, prover, listed, micros, .. } => {
                if out.action == TlaAction::Submit {
                    self.jobs.insert((*peer, *job), Submitted {
                        prover: *prover, listed: listed.clone(), micros: *micros, assignments: 0,
                    });
                }
            }
            Input::Operator { worker, operation, .. } if out.action == TlaAction::Operator => {
                let connection = self.workers.iter().find(|(_, (identity, _))| identity == worker).map(|(p, _)| *p);
                match operation {
                    Operation::Register => {
                        self.drained.remove(worker);
                    }
                    Operation::Drain => {
                        self.drained.insert(*worker);
                        // P1.7.4: it keeps the Job that it runs.
                        prop_assert!(held(before).iter().all(|(j, at)| at.is_none() || held(after).get(j) == Some(at)));
                    }
                    Operation::Remove | Operation::Revoke => {
                        if *operation == Operation::Revoke {
                            self.revoked.insert(*worker);
                        }
                        if let Some(peer) = connection {
                            self.workers.remove(&peer);
                            let revoked = *operation == Operation::Revoke;
                            reasons.insert(peer, if revoked { Failure::Revoked } else { Failure::Removed });
                        }
                    }
                }
            }
            // P1.7.1, P1.7.5: the Workers that the registry does not list, and
            // those with a revoked credential, are gone.
            Input::Registry { listed, .. } => {
                self.drained.retain(|w| listed.iter().any(|l| l.worker == *w));
                let known = |w: u64| before.registry.iter().any(|e| e.worker == w);
                self.drained.extend(listed.iter().filter(|l| l.drained && !known(l.worker)).map(|l| l.worker));
                self.revoked = listed.iter().filter(|l| l.revoked).map(|l| l.worker).collect();
                for (peer, (identity, _)) in self.workers.clone() {
                    let reason = match listed.iter().find(|l| l.worker == identity) {
                        None => Failure::Removed,
                        Some(l) if l.revoked => Failure::Revoked,
                        Some(_) => continue,
                    };
                    self.workers.remove(&peer);
                    reasons.insert(peer, reason);
                    prop_assert!(has(&Effect::Drop { peer }), "its connection is open");
                }
            }
            Input::Failed { peer, .. } if out.action == TlaAction::JobNotRun => {
                reasons.insert(*peer, Failure::NotRun);
            }
            Input::Disconnected { peer, .. } => {
                if self.workers.remove(peer).is_some() {
                    reasons.insert(*peer, Failure::Disconnected);
                }
            }
            Input::Tick { now: t } => {
                // P1.6.5: exactly the Workers that were silent for too long
                // are gone.
                let silent = |peer: &u64| t.saturating_sub(self.heard[peer]) > SILENCE;
                for peer in self.workers.keys().copied().filter(silent).collect::<Vec<_>>() {
                    self.workers.remove(&peer);
                    reasons.insert(peer, Failure::HeartbeatTimeout);
                    prop_assert!(has(&Effect::Drop { peer }), "its connection is open");
                }
                // So are the silent Front_Ends (R1.6 criterion 16).
                let stay: BTreeSet<u64> = before.front_ends.iter().map(|f| f.peer).filter(|p| !silent(p)).collect();
                prop_assert_eq!(after.front_ends.iter().map(|f| f.peer).collect::<BTreeSet<_>>(), stay);
            }
            _ => {}
        }
        // Every message that is taken is a sign of life of its peer.
        if let Some((t, peer)) = message(input) {
            let joined = after.workers.iter().any(|w| w.peer == peer) || after.front_ends.iter().any(|f| f.peer == peer);
            if joined && before != after {
                self.heard.insert(peer, t);
            }
        }

        // P1.7.3 and P1.6.10: the connected Workers, one connection each.
        let connected: BTreeMap<u64, u64> = self.workers.iter().map(|(p, (w, _))| (*p, *w)).collect();
        prop_assert_eq!(after.workers.iter().map(|w| (w.peer, w.id)).collect::<BTreeMap<_, _>>(), connected);
        for w in &after.workers {
            let eligible = !self.drained.contains(&w.id) && !self.revoked.contains(&w.id);
            prop_assert_eq!(coord::eligible(&after.registry, w), eligible);
        }

        // Each Job that was held is held still, or there is a reason for it
        // not to be; and no Job is in two places.
        let (was, is) = (held(before), held(after));
        prop_assert_eq!(is.len(), after.queue.len() + after.workers.iter().filter(|w| w.busy.is_some()).count());
        for ((front_end, job), at) in &was {
            let id = (*front_end, *job);
            let gone = !is.contains_key(&id);
            let left = at.is_some_and(|peer| is.get(&id) != Some(&Some(peer)) || reasons.contains_key(&peer));
            let owner_here = after.front_ends.iter().any(|f| f.peer == *front_end);
            let cancels = out.action == TlaAction::CancelCall
                && matches!(input, Input::Cancel { peer, job: j, .. } if (*peer, *j) == id);
            if !owner_here || cancels {
                // P1.5.10: a cancellation reaches the queue and the Worker.
                prop_assert!(gone, "{:?} is held after its Session gave it up", id);
                if let Some(peer) = at {
                    prop_assert!(has(&Effect::CancelAt { worker: *peer, job: *job }) || reasons.contains_key(peer), "the Worker was not told");
                    self.seen.cancelled += 1;
                }
                continue;
            }
            let forwarded = has(&Effect::Forward { front_end: *front_end, job: *job });
            if forwarded {
                let by = matches!(input, Input::Result { peer, job: j, .. } if Some(*peer) == *at && j == job);
                prop_assert!(gone && by, "a Result that its Worker did not send was forwarded");
                continue;
            }
            match at {
                Some(peer) if left => {
                    // P1.6.5, P1.6.11, P1.7.5: the assignment failed, with its
                    // reason; the Job waits again or is given up.
                    let Some(reason) = reasons.get(peer) else {
                        return Err(TestCaseError::fail(format!("{id:?} left its Worker {peer} for no reason")));
                    };
                    *self.seen.failed.entry(format!("{reason:?}")).or_default() += 1;
                    let worker = before.workers.iter().find(|w| w.peer == *peer).expect("it ran the Job").id;
                    let mut failed =
                        before.workers.iter().find(|w| w.peer == *peer).and_then(|w| w.busy.as_ref()).unwrap().failed.clone();
                    failed.push(Attempt { worker, reason: *reason });
                    if failed.len() as u64 <= RETRIES {
                        prop_assert!(!gone, "{:?} was given up after {} assignments", id, failed.len());
                        let job = after.queue.iter().chain(after.workers.iter().filter_map(|w| w.busy.as_ref()));
                        prop_assert_eq!(&job.into_iter().find(|j| key(j) == id).unwrap().failed, &failed);
                    } else {
                        prop_assert!(gone && has(&Effect::Fail { front_end: *front_end, job: *job, failed }), "no report of the failure");
                        self.seen.given_up += 1;
                    }
                }
                _ => prop_assert!(!gone, "{:?} was lost by {:?}", id, input),
            }
        }
        // Nothing is held that nobody submitted, or for nobody.
        for (id, _) in &is {
            let submits = matches!(input, Input::Submit { peer, job, .. } if (*peer, *job) == *id);
            prop_assert!(was.contains_key(id) || submits);
            prop_assert!(after.front_ends.iter().any(|f| f.peer == id.0), "an orphaned Job");
        }

        for effect in &out.effects {
            match effect {
                Effect::Assign { worker, job, local_micros, velocity } => {
                    let runs = after.workers.iter().find(|w| w.peer == *worker).and_then(|w| w.busy.as_ref());
                    let runs = runs.expect("the Worker of an assignment is connected and has the Job");
                    prop_assert_eq!(runs.id, *job);
                    let id = key(runs);
                    let again = was.get(&id) == Some(&Some(*worker)) && !reasons.contains_key(worker);
                    let submitted = self.jobs[&id].clone();
                    // P1.1.2: the Job is the one submitted.
                    prop_assert_eq!((runs.prover, &runs.listed, runs.micros), (submitted.prover, &submitted.listed, submitted.micros));
                    let with = if again {
                        // It is sent again to the Worker that has it, which
                        // may be drained since (P1.7.4).
                        self.offered(&self.workers[worker].1, &submitted)
                    } else {
                        // P1.6.4: once, and once for each failure.
                        let n = self.jobs.get_mut(&id).unwrap();
                        n.assignments += 1;
                        prop_assert!(n.assignments <= 1 + RETRIES, "{:?} was assigned {} times", id, n.assignments);
                        self.seen.assigned += 1;
                        self.seen.reassigned += u64::from(n.assignments > 1);
                        // P1.1.2, P1.4.2, P1.7.1.
                        self.may_run(*worker, &submitted)
                    };
                    prop_assert_eq!(with, Some(*velocity), "{:?} went to a Worker that may not run it", id);
                    // P1.4.1.
                    prop_assert_eq!(*local_micros, scale(submitted.micros, *velocity));
                }
                // P1.5.12: the report of a Job that was stopped goes to the
                // Session that submitted it.
                Effect::Cancelled { front_end, job } => {
                    let from = match input { Input::Failed { peer, .. } => *peer, _ => u64::MAX };
                    let stopping = before.workers.iter().find(|w| w.peer == from).map(|w| w.stopping.clone()).unwrap_or_default();
                    prop_assert!(stopping.iter().any(|s| s.job == *job && s.front_end == *front_end));
                    self.seen.stopped_reports += 1;
                }
                _ => {}
            }
        }
        // P1.6.14: a Job that a Worker runs without the Coordinator's word is
        // cancelled, and no other.
        if let Input::Running { peer, job, .. } = input {
            if out.action != TlaAction::Discard {
                let runs = before.workers.iter().find(|w| w.peer == *peer).and_then(|w| w.busy.as_ref()).map(|j| j.id);
                let orphan = job.is_none() || runs != *job;
                prop_assert_eq!(has(&Effect::CancelReported { worker: *peer }), orphan);
                self.seen.orphans += u64::from(orphan);
            }
        }
        if after.front_ends.len() < before.front_ends.len() {
            self.seen.sessions_dropped += 1;
        }

        // P1.1.7 and P1.4.6: a Job waits with a report exactly if nobody may
        // run it, and it does not wait while an idle Worker may.
        for job in &after.queue {
            let submitted = &self.jobs[&key(job)];
            let able: Vec<&coord::Worker> =
                after.workers.iter().filter(|w| self.may_run(w.peer, submitted).is_some()).collect();
            prop_assert_eq!(job.reported, able.is_empty(), "{:?}", key(job));
            prop_assert!(able.iter().all(|w| w.busy.is_some()), "{:?} waits for an idle Worker", key(job));
            let told = before.queue.iter().any(|j| key(j) == key(job) && j.reported);
            if job.reported {
                prop_assert!(told || has(&Effect::NoEligible { front_end: job.front_end, job: job.id }), "no report");
                self.seen.waiting += 1;
            }
        }
        Ok(())
    }
}

/// When a message of a peer arrived, and from whom.
fn message(input: &Input) -> Option<(u64, u64)> {
    match input {
        Input::FrontEndHello { now, peer, .. }
        | Input::WorkerHello { now, peer, .. }
        | Input::Submit { now, peer, .. }
        | Input::Cancel { now, peer, .. }
        | Input::Result { now, peer, .. }
        | Input::Failed { now, peer, .. }
        | Input::Heartbeat { now, peer, .. }
        | Input::Running { now, peer, .. }
        | Input::WorkerIdle { now, peer, .. } => Some((*now, *peer)),
        _ => None,
    }
}

/// Plays a run of the Coordinator and checks every step.
fn check_run(run: Vec<(u64, Move)>) -> Result<Seen, TestCaseError> {
    let (mut state, mut model, mut player) = (init(), Model::default(), Player::default());
    for m in run {
        let Some(input) = player.next(&state, m) else { continue };
        let before = state.clone();
        let out = step(state, input.clone());
        model.observe(&before, &input, &out)?;
        state = out.state;
    }
    Ok(model.seen)
}

/// P1.5.1, P1.5.6 and P1.5.13 on a run of the Front_End: a Goal has at most
/// one Verdict, a Verdict never changes, and whatever why3find is told to be
/// valid has one.
fn check_session(inputs: &[frontend::Input], racer: bool, certify: bool) -> Result<u64, TestCaseError> {
    let mut state = FrontEnd::init(&frontend::Config { partitioning: false,
        local_jobs: 1, seeds: 2, portfolio: 0, hardness: dp_core::race::HardnessRule::EveryEscalated, max_open: usize::MAX, race_limit: 0, fast_remote: false, job_margin: 10, goal_limit: 0, cert_limits: dp_core::certification::Limits { proof: 0, check: 0 }, local_racer: racer, certify, silence_limit: 0,
        beat_period: u64::MAX, certify_all: false, fallback_unresolved: false, stop_on_invalid: false,
        unpatched: vec![dp_core::verdict::UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
        empty_imports_hash: h(0),
        sharing: false,
    });
    for input in inputs {
        let before = state.clone();
        let out = frontend::step(state, *input);
        state = out.state;
        let goals: BTreeSet<u64> = state.verdicts.entries.iter().map(|v| v.goal).collect();
        prop_assert_eq!(goals.len(), state.verdicts.entries.len(), "a Goal has two Verdicts");
        for v in &before.verdicts.entries {
            prop_assert!(state.verdicts.entries.contains(v), "{:?} changed", v);
        }
        for effect in &out.effects {
            if let frontend::Effect::Answer { rid, reply: frontend::Reply::Valid } = effect {
                let goal = before.calls.iter().find(|c| c.rid == *rid).expect("an open call").goal;
                prop_assert!(goals.contains(&goal), "a proof without a Verdict");
            }
        }
    }
    Ok(state.verdicts.entries.len() as u64)
}

/// A Lock_File with two provers of two versions, each with solver binaries
/// for some platforms, and what it lists.
fn lock_file() -> impl Strategy<Value = (LockFile, Vec<Vec<u64>>)> {
    prop::collection::vec(prop::collection::btree_set(1u64..7, 0..4), 4).prop_map(|entries| {
        let mut text = String::new();
        for (which, binaries) in entries.iter().enumerate().filter(|(_, b)| !b.is_empty()) {
            let (prover, version) = name(which);
            let platforms: Vec<String> = binaries
                .iter()
                .enumerate()
                .map(|(p, n)| {
                    let hash = file_hash(*n).to_hex();
                    format!("[[tool.platform]]\nplatform = \"p{p}\"\nhash = \"sha256:{hash}\"\nupstream = {{ tag = \"t\" }}\n")
                })
                .collect();
            text += &format!(
                "[[tool]]\nname = \"{prover}-{version}\"\nversion = \"{version}\"\nkind = \"unpatched-solver\"\nprover = \"{prover}\"\n{}",
                platforms.concat()
            );
        }
        let lock = LockFile::parse_lenient(&text).unwrap_or_else(|e| panic!("{e:?}\n{text}"));
        (lock, entries.into_iter().map(|b| b.into_iter().collect()).collect())
    })
}

/// The Solver_Configuration `which`: a prover and its version.
fn name(which: usize) -> (&'static str, &'static str) {
    [("z3", "4.13"), ("z3", "4.14"), ("cvc5", "1.2"), ("cvc5", "1.3")][which]
}

fn file_hash(n: u64) -> dp_formats::hash::Hash {
    dp_formats::hash::Hash([n as u8; 32])
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_assign", 1000))]

    // P-ID: P1.1.2, P1.1.7, P1.1.10
    /// A Job goes to a Worker that has any of the binaries that the Lock_File
    /// lists for its prover and version, whatever the platform, and to no
    /// other; without such a Worker it waits and is reported.
    #[test]
    fn any_listed_platform_will_do_and_nothing_else(
        (lock, entries) in lock_file(),
        offers in prop::collection::vec((0usize..4, 1u64..8), 0..5),
        wanted in 0usize..4,
    ) {
        let (prover, version) = name(wanted);
        let listed = lock.listed(prover, version);
        // P1.1.10: one hash for each platform of this entry.
        prop_assert_eq!(
            listed.iter().copied().collect::<BTreeSet<_>>(),
            entries[wanted].iter().map(|n| file_hash(*n)).collect::<BTreeSet<_>>()
        );
        let core = |n: u64| dp_frontend::accept::core_hash(file_hash(n));
        let mut state = step(init(), Input::FrontEndHello { now: 0, peer: 1, msg: 0 }).state;
        for (w, (which, binary)) in (0u64..).zip(&offers) {
            let offer = Offer { prover: *which as u64, binary: core(*binary), velocity: Some(2_000_000) };
            state = step(state, Input::WorkerHello { now: 0, peer: 10 + w, msg: 0, worker: w, offers: vec![offer], registered: true }).state;
        }
        let out = step(state, Input::Submit {
            now: 0, peer: 1, msg: 1, job: 5, prover: wanted as u64,
            listed: listed.into_iter().map(dp_frontend::accept::core_hash).collect(), micros: 10,
        });
        let able = offers.iter().position(|(which, binary)| *which == wanted && entries[wanted].contains(binary));
        match able {
            // The first one in joining order.
            Some(w) => {
                prop_assert_eq!(out.effects, vec![Effect::Assign { worker: 10 + w as u64, job: 5, local_micros: 20, velocity: 2_000_000 }]);
                prop_assert!(out.state.queue.is_empty());
            }
            None => {
                prop_assert_eq!(out.effects, vec![Effect::NoEligible { front_end: 1, job: 5 }]);
                prop_assert_eq!(out.state.queue.len(), 1);
                // It is not forgotten: the first Worker that can run it gets it.
                if let Some(binary) = entries[wanted].last() {
                    let offer = Offer { prover: wanted as u64, binary: core(*binary), velocity: Some(1) };
                    let out = step(out.state, Input::WorkerHello { now: 1, peer: 50, msg: 0, worker: 50, offers: vec![offer], registered: true });
                    let assigned = out.effects.iter().any(|e| matches!(e, Effect::Assign { worker: 50, job: 5, .. }));
                    prop_assert!(assigned);
                }
            }
        }
    }

    /// The umbrella of Property 8: every step of a run of the Coordinator and
    /// of a Session keeps what the property states.
    #[test]
    fn property_8_coordinator_safety(
        run in moves(), session in full_session(), racer in any::<bool>(), certify in any::<bool>(),
    ) {
        check_run(run)?;
        check_session(&session, racer, certify)?;
    }
}

/// The generated runs reach every case that the property is about.
#[test]
fn the_generated_runs_reach_every_case() {
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let mut total = Seen::default();
    let mut verdicts = 0;
    for _ in 0..1000 {
        let seen = check_run(moves().new_tree(&mut runner).unwrap().current()).unwrap();
        total.assigned += seen.assigned;
        total.reassigned += seen.reassigned;
        total.given_up += seen.given_up;
        total.cancelled += seen.cancelled;
        total.stopped_reports += seen.stopped_reports;
        total.orphans += seen.orphans;
        total.sessions_dropped += seen.sessions_dropped;
        total.waiting += seen.waiting;
        for (reason, n) in seen.failed {
            *total.failed.entry(reason).or_default() += n;
        }
        verdicts += check_session(&full_session().new_tree(&mut runner).unwrap().current(), true, true).unwrap();
    }
    for reason in ["HeartbeatTimeout", "Reconnected", "Disconnected", "Revoked", "Removed", "NotRun"] {
        assert!(total.failed.get(reason).is_some_and(|n| *n >= 10), "{reason}: {total:?}");
    }
    let least = [
        total.assigned, total.reassigned, total.given_up, total.cancelled, total.stopped_reports, total.orphans,
        total.sessions_dropped, total.waiting, verdicts,
    ];
    assert!(least.iter().all(|n| *n >= 20), "{total:?} {verdicts}");
}
