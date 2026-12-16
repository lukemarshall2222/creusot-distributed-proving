//! The Coordinator machine (design C5): queueing, assignment with
//! Calibration-scaled limits, cancellation, heartbeats, operator commands
//! and status, and the handling of lost Workers and Front_Ends.
//!
//! The Coordinator is untrusted: it affects when and where a Job runs,
//! never a label. A Result passes through it unread; the shell keeps the
//! bytes and this machine says where they go.
//!
//! Identifiers are numbers that the shell assigns. A peer is a connection,
//! and a Worker identity outlives its connections. A Job identifier names
//! one Job of one Front_End connection. A message identifier numbers the
//! messages of a connection: one that was processed is discarded without a
//! change (R1.6 criterion 11), also when its first copy was refused. Times
//! are microseconds on the shell's clock.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

use crate::{
    calibration::{calibration_ok, scale},
    dedup::{nothing_seen, see, was_seen, MessageId, Seen},
    machine::{LogEntry, Machine, Step},
    trace::TlaAction,
    verdict::{same_hash, Hash},
};

pub type Time = u64;
pub type Peer = u64;
pub type WorkerId = u64;
pub type JobId = u64;
/// A prover with its pinned version.
pub type ProverId = u64;

/// One prover that a Worker offers (R1.1 criterion 3).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Offer {
    pub prover: ProverId,
    /// The hash of the solver binary that the Worker has for it.
    pub binary: Hash,
    /// Its Calibration on that Worker: local time over reference time, in
    /// millionths.
    pub velocity: Option<u64>,
}

/// Why an assignment of a Job ended without a Result (R1.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Failure {
    /// The Worker was silent for too long (R1.6 criterion 1).
    HeartbeatTimeout,
    /// The Worker connected again (R1.6 criterion 10).
    Reconnected,
    /// The connection of the Worker closed.
    Disconnected,
    /// The operator revoked the Worker's credential (R1.7 criterion 5).
    Revoked,
    /// The operator removed the Worker.
    Removed,
    /// The Worker reported that it did not run the Job to its end.
    NotRun,
}

/// An assignment that failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Attempt {
    pub worker: WorkerId,
    pub reason: Failure,
}

/// A Job that the Coordinator holds.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Job {
    pub id: JobId,
    pub front_end: Peer,
    pub prover: ProverId,
    /// The solver binaries that the Lock_File lists for the prover, one for
    /// each platform: a Worker may run any of them (R1.1 criterion 11).
    pub listed: Vec<Hash>,
    /// The reference time limit.
    pub micros: u64,
    /// The assignments of it that failed, in order.
    pub failed: Vec<Attempt>,
    /// The Front_End was told that no Worker is eligible for it.
    pub reported: bool,
}

/// A Job that a Worker was told to stop and has not reported as ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Stopping {
    pub job: JobId,
    pub front_end: Peer,
}

/// A connected Worker.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Worker {
    pub peer: Peer,
    pub id: WorkerId,
    pub offers: Vec<Offer>,
    /// The Job that it runs.
    pub busy: Option<Job>,
    pub stopping: Vec<Stopping>,
    /// When the Coordinator last heard from it.
    pub heard: Time,
    pub seen: Seen,
}

#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct FrontEnd {
    pub peer: Peer,
    pub heard: Time,
    pub seen: Seen,
}

/// A credential that a Worker registry lists, with whether the operator
/// revoked it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Listed {
    pub worker: WorkerId,
    pub revoked: bool,
    /// The identity was drained while it had another credential.
    pub drained: bool,
}

/// A registered Worker identity, connected or not.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Entry {
    pub worker: WorkerId,
    /// The operator drained it since it was registered (R1.7 criterion 3):
    /// it gets no new Job, also after it connected again.
    pub drained: bool,
    /// The operator revoked its credential: it does not connect.
    pub revoked: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Config {
    /// A Worker that is silent for longer than this is lost (R1.6 criterion
    /// 1), and a Front_End that is silent for longer than the second (R1.6
    /// criterion 16).
    pub silence_limit: Time,
    pub front_end_silence: Time,
    /// How often the Coordinator sends a heartbeat to every peer.
    pub beat_period: Time,
    /// How many times a Job is given to a Worker again after an assignment
    /// of it failed, before the Job fails (R1.6 criteria 2 and 3).
    pub retries: u64,
    /// The largest serial number of an operator command that an earlier
    /// start of this Coordinator took: none of those is taken again.
    pub serial: u64,
    /// Which start of the Coordinator this is. Whoever joins is told, so a
    /// peer can tell that what it submitted before is gone (R1.6 criterion
    /// 9).
    pub incarnation: u64,
    /// The Workers of the registry that is held at the start, with what an
    /// earlier start knew of them: without it a restart would end a drain
    /// and forget a revocation.
    pub registry: Vec<Entry>,
}

#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct State {
    pub config: Config,
    pub registry: Vec<Entry>,
    pub front_ends: Vec<FrontEnd>,
    /// In the order in which they joined.
    pub workers: Vec<Worker>,
    /// Jobs waiting for a Worker, oldest first.
    pub queue: Vec<Job>,
    /// When the last heartbeats were sent.
    pub beat: Time,
    /// The largest serial number of an operator command that was taken.
    pub serial: u64,
}

/// `msg` is the identifier of the message among those of its peer.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub enum Input {
    FrontEndHello { now: Time, peer: Peer, msg: MessageId },
    /// `registered`: the identity is registered, and the credential of the
    /// connection is the registered one.
    WorkerHello { now: Time, peer: Peer, msg: MessageId, worker: WorkerId, offers: Vec<Offer>, registered: bool },
    /// A command with the operator's name on it, or a revocation.
    /// `authentic`: it carries the signature of the key that such a command
    /// needs. `registered`: the identity that it names is registered, for a
    /// revocation with the credential that it names.
    Operator {
        now: Time,
        peer: Peer,
        authentic: bool,
        serial: u64,
        operation: Operation,
        worker: WorkerId,
        registered: bool,
    },
    /// A Worker registry that the operator signed is in use from now on: the
    /// credentials that it lists (R1.7 criterion 1).
    Registry { now: Time, listed: Vec<Listed> },
    /// Someone asks for the state of the Cluster.
    Status { now: Time, peer: Peer },
    Submit { now: Time, peer: Peer, msg: MessageId, job: JobId, prover: ProverId, listed: Vec<Hash>, micros: u64 },
    Cancel { now: Time, peer: Peer, msg: MessageId, job: JobId },
    /// A Worker's Result for a Job. The shell holds the message.
    Result { now: Time, peer: Peer, msg: MessageId, job: JobId },
    /// A Worker did not run a Job to its end, or stopped it as it was told.
    Failed { now: Time, peer: Peer, msg: MessageId, job: JobId },
    Heartbeat { now: Time, peer: Peer, msg: MessageId },
    /// A Worker says that it runs a Job; `None` for one that the shell
    /// knows no number of.
    Running { now: Time, peer: Peer, msg: MessageId, job: Option<JobId> },
    /// A Worker says that it runs nothing.
    WorkerIdle { now: Time, peer: Peer, msg: MessageId },
    Disconnected { now: Time, peer: Peer },
    Tick { now: Time },
}

/// What the operator tells the Coordinator about a Worker.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Operation {
    /// Takes the registered identity into service again, which ends its
    /// drain (OQ-N32). It does not lift a revocation, which is of a
    /// credential.
    Register,
    Drain,
    Remove,
    /// The revocation of a credential. It is signed for itself and holds for
    /// ever, so it has no serial number.
    Revoke,
}

#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub enum Effect {
    /// Tell a peer that joined which start of the Coordinator this is.
    Welcome { peer: Peer, incarnation: u64 },
    /// Send the Job to the Worker with this local time limit.
    Assign { worker: Peer, job: JobId, local_micros: u64, velocity: u64 },
    /// Tell the Worker to stop the Job.
    CancelAt { worker: Peer, job: JobId },
    /// Tell the Worker to stop the Job that it just said it runs.
    CancelReported { worker: Peer },
    /// Send the Result that just arrived to the Front_End, unchanged.
    Forward { front_end: Peer, job: JobId },
    /// Tell the Front_End that the Job ended without a Result, with the
    /// reason of each assignment.
    Fail { front_end: Peer, job: JobId, failed: Vec<Attempt> },
    /// Tell the Front_End that no Worker is eligible for the Job, which
    /// stays in the queue.
    NoEligible { front_end: Peer, job: JobId },
    /// Tell the Front_End that a Worker stopped the Job that the Front_End
    /// cancelled.
    Cancelled { front_end: Peer, job: JobId },
    /// Send a heartbeat.
    Beat { peer: Peer },
    /// Close the connection of a peer that is taken as lost.
    Drop { peer: Peer },
    /// The Job is gone from the Coordinator: the shell forgets its bytes.
    Forget { front_end: Peer, job: JobId },
    /// Tell the sender of an operator command whether it was taken.
    OperatorReply { peer: Peer, serial: u64, taken: bool },
    /// Send the revocation that was just taken to a Front_End, as signed.
    Announce { front_end: Peer },
    /// Send a status report.
    Report { peer: Peer },
}

#[ensures(match result {
    Some(k) => k@ < workers@.len() && workers[k@].peer == peer,
    None => true,
})]
fn find_worker(workers: &Vec<Worker>, peer: Peer) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= workers@.len())]
    while k < workers.len() {
        if workers[k].peer == peer {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// The connection of the Worker `id`, if it is connected.
#[ensures(match result {
    Some(k) => k@ < workers@.len() && workers[k@].id == id,
    None => forall<i> 0 <= i && i < workers@.len() ==> workers[i].id != id,
})]
fn find_identity(workers: &Vec<Worker>, id: WorkerId) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= workers@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> workers[i].id != id)]
    while k < workers.len() {
        if workers[k].id == id {
            return Some(k);
        }
        k += 1;
    }
    None
}

#[ensures(match result {
    Some(k) => k@ < front_ends@.len() && front_ends[k@].peer == peer,
    None => true,
})]
fn find_front_end(front_ends: &Vec<FrontEnd>, peer: Peer) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= front_ends@.len())]
    while k < front_ends.len() {
        if front_ends[k].peer == peer {
            return Some(k);
        }
        k += 1;
    }
    None
}

#[ensures(match result {
    Some(k) => k@ < queue@.len() && queue[k@].front_end == front_end && queue[k@].id == job,
    None => true,
})]
fn find_queued(queue: &Vec<Job>, front_end: Peer, job: JobId) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= queue@.len())]
    while k < queue.len() {
        if queue[k].front_end == front_end && queue[k].id == job {
            return Some(k);
        }
        k += 1;
    }
    None
}

#[ensures(match result {
    Some(k) => k@ < stopping@.len() && stopping[k@].job == job,
    None => true,
})]
fn find_stopping(stopping: &Vec<Stopping>, job: JobId) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= stopping@.len())]
    while k < stopping.len() {
        if stopping[k].job == job {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// What the Coordinator knows of a Worker identity: nothing, for one that
/// was never registered.
#[ensures(match result {
    Some(k) => k@ < registry@.len() && registry[k@].worker == worker,
    None => forall<i> 0 <= i && i < registry@.len() ==> registry[i].worker != worker,
})]
fn find_entry(registry: &Vec<Entry>, worker: WorkerId) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= registry@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> registry[i].worker != worker)]
    while k < registry.len() {
        if registry[k].worker == worker {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// The registry has an entry of the Worker that is neither drained nor
/// revoked.
#[logic(open)]
pub fn in_service(registry: Seq<Entry>, worker: WorkerId) -> bool {
    pearlite! { exists<i> 0 <= i && i < registry.len() && registry[i].worker == worker
        && !registry[i].drained && !registry[i].revoked }
}

/// A connected Worker is eligible (R1.7 criterion 2): it is registered, its
/// credential is not revoked, and the operator has not drained it. One that
/// had a heartbeat timeout is not connected any more.
#[ensures(result ==> in_service(registry@, worker.id))]
pub fn eligible(registry: &Vec<Entry>, worker: &Worker) -> bool {
    match find_entry(registry, worker.id) {
        Some(k) => !registry[k].drained && !registry[k].revoked,
        None => false,
    }
}

/// The binary is listed.
#[ensures(result == exists<i> 0 <= i && i < listed@.len() && listed[i] == binary)]
fn is_listed(listed: &Vec<Hash>, binary: Hash) -> bool {
    let mut k = 0;
    #[invariant(k@ <= listed@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> listed[i] != binary)]
    while k < listed.len() {
        if same_hash(listed[k], binary) {
            return true;
        }
        k += 1;
    }
    false
}

/// The Worker offers the Job's prover with a listed binary and this
/// Calibration, which is positive (R1.1 criterion 4, R1.4 criterion 3).
#[logic(open)]
pub fn offers(worker: Worker, job: Job, velocity: u64) -> bool {
    pearlite! { velocity@ > 0 && exists<i> 0 <= i && i < worker.offers@.len()
        && worker.offers[i].prover == job.prover
        && worker.offers[i].velocity == Some(velocity)
        && exists<h> 0 <= h && h < job.listed@.len() && job.listed[h] == worker.offers[i].binary }
}

/// The Calibration with which the Worker can run the Job.
#[ensures(match result {
    Some(v) => offers(*worker, *job, v),
    None => true,
})]
fn can_run(worker: &Worker, job: &Job) -> Option<u64> {
    let mut k = 0;
    #[invariant(k@ <= worker.offers@.len())]
    while k < worker.offers.len() {
        let offer = worker.offers[k];
        if offer.prover == job.prover && calibration_ok(offer.velocity) && is_listed(&job.listed, offer.binary) {
            return offer.velocity;
        }
        k += 1;
    }
    None
}

/// An assignment of the Job to this Worker failed.
#[ensures(true)]
fn tried(job: &Job, worker: WorkerId) -> bool {
    let mut k = 0;
    #[invariant(k@ <= job.failed@.len())]
    while k < job.failed.len() {
        if job.failed[k].worker == worker {
            return true;
        }
        k += 1;
    }
    false
}

/// What the Workers can do for a Job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Pick {
    /// This Worker is idle and can run the Job with this Calibration.
    Idle { index: usize, velocity: u64 },
    /// Some eligible Worker can run the Job, and every such Worker is busy.
    Busy,
    /// No eligible Worker can run the Job.
    Nobody,
}

/// The Worker for a Job: an idle one that is eligible and can run it, the
/// first in joining order. One on which an assignment of the Job failed is
/// taken only if no other is idle.
#[ensures(match result {
    Pick::Idle { index, velocity } => index@ < workers@.len()
        && workers[index@].busy == None
        && in_service(registry@, workers[index@].id)
        && offers(workers[index@], *job, velocity),
    _ => true,
})]
pub fn pick(workers: &Vec<Worker>, registry: &Vec<Entry>, job: &Job) -> Pick {
    let mut best = Pick::Nobody;
    let mut k = 0;
    #[invariant(k@ <= workers@.len())]
    #[invariant(match best {
        Pick::Idle { index, velocity } => index@ < workers@.len()
            && workers[index@].busy == None
            && in_service(registry@, workers[index@].id)
            && offers(workers[index@], *job, velocity),
        _ => true,
    })]
    while k < workers.len() {
        if eligible(registry, &workers[k]) {
            match can_run(&workers[k], job) {
                Some(velocity) => {
                    if workers[k].busy.is_none() {
                        let found = Pick::Idle { index: k, velocity };
                        if !tried(job, workers[k].id) {
                            return found;
                        }
                        match best {
                            Pick::Idle { .. } => {}
                            _ => best = found,
                        }
                    } else {
                        match best {
                            Pick::Nobody => best = Pick::Busy,
                            _ => {}
                        }
                    }
                }
                None => {}
            }
        }
        k += 1;
    }
    best
}

/// The local time limit of an assignment (R1.4 criterion 1).
#[ensures(result@ == crate::calibration::scaled(job.micros@, velocity@))]
pub fn local_limit(job: &Job, velocity: u64) -> u64 {
    scale(job.micros, velocity)
}

/// Gives queued Jobs to idle Workers, oldest Job first. A Job that no
/// eligible Worker can run stays in the queue, and its Front_End is told
/// once for each time that this becomes so (R1.1 criterion 7, R1.4
/// criterion 4).
#[ensures((^s).registry == s.registry && (^s).front_ends == s.front_ends && (^s).config == s.config)]
#[ensures((^s).workers@.len() == s.workers@.len() && (^s).serial == s.serial)]
pub fn assign(s: &mut State, effects: &mut Vec<Effect>) {
    let _old = snapshot! { *s };
    let mut i = 0;
    #[invariant(i@ <= s.queue@.len())]
    #[invariant(s.registry == _old.registry && s.front_ends == _old.front_ends && s.config == _old.config)]
    #[invariant(s.workers@.len() == _old.workers@.len() && s.serial == _old.serial)]
    while i < s.queue.len() {
        match pick(&s.workers, &s.registry, &s.queue[i]) {
            Pick::Idle { index, velocity } => {
                let mut job = s.queue.remove(i);
                job.reported = false;
                effects.push(Effect::Assign {
                    worker: s.workers[index].peer,
                    job: job.id,
                    local_micros: local_limit(&job, velocity),
                    velocity,
                });
                s.workers[index].busy = Some(job);
            }
            Pick::Nobody => {
                if !s.queue[i].reported {
                    s.queue[i].reported = true;
                    effects.push(Effect::NoEligible { front_end: s.queue[i].front_end, job: s.queue[i].id });
                }
                i += 1;
            }
            Pick::Busy => {
                s.queue[i].reported = false;
                i += 1;
            }
        }
    }
}

/// An assignment of the Job failed. The Job goes back to the head of the
/// queue, or, after `retries` further assignments, fails with the reason of
/// each (R1.6 criteria 2 and 3).
#[ensures((^s).registry == s.registry && (^s).front_ends == s.front_ends && (^s).config == s.config)]
#[ensures((^s).workers == s.workers && (^s).serial == s.serial)]
pub fn on_failed(s: &mut State, job: Job, worker: WorkerId, reason: Failure, effects: &mut Vec<Effect>) {
    let mut job = job;
    job.failed.push(Attempt { worker, reason });
    if job.failed.len() as u64 <= s.config.retries {
        job.reported = false;
        s.queue.insert(0, job);
    } else {
        let (front_end, id) = (job.front_end, job.id);
        effects.push(Effect::Fail { front_end, job: id, failed: job.failed });
        effects.push(Effect::Forget { front_end, job: id });
    }
}

/// The shell forgets the Jobs that a Worker was told to stop.
#[ensures(true)]
fn forget_stopping(stopping: &Vec<Stopping>, effects: &mut Vec<Effect>) {
    let mut k = 0;
    #[invariant(k@ <= stopping@.len())]
    while k < stopping.len() {
        effects.push(Effect::Forget { front_end: stopping[k].front_end, job: stopping[k].job });
        k += 1;
    }
}

/// The Worker at `k` is lost: its assignment failed.
#[requires(k@ < s.workers@.len())]
#[ensures((^s).workers@ == s.workers@.removed(k@))]
#[ensures((^s).registry == s.registry && (^s).front_ends == s.front_ends && (^s).config == s.config)]
#[ensures((^s).serial == s.serial)]
fn lose_worker(s: &mut State, k: usize, reason: Failure, effects: &mut Vec<Effect>) {
    let worker = s.workers.remove(k);
    forget_stopping(&worker.stopping, effects);
    match worker.busy {
        Some(job) => on_failed(s, job, worker.id, reason, effects),
        None => {}
    }
}

/// The Worker at `k` was silent for too long (R1.6 criterion 1): it is not
/// eligible any more, its Job failed, and its connection is closed, so that
/// a Worker that is only slow finds out and joins again.
#[requires(k@ < s.workers@.len())]
#[ensures((^s).workers@ == s.workers@.removed(k@))]
#[ensures((^s).registry == s.registry && (^s).front_ends == s.front_ends && (^s).config == s.config)]
#[ensures((^s).serial == s.serial)]
pub fn on_heartbeat_timeout(s: &mut State, k: usize, effects: &mut Vec<Effect>) {
    effects.push(Effect::Drop { peer: s.workers[k].peer });
    lose_worker(s, k, Failure::HeartbeatTimeout, effects);
}

/// The Front_End `peer` cancels its Job (R1.5 criterion 4): it leaves the
/// queue, and a Worker that runs it is told to stop. The Worker's report
/// that it did goes to the Front_End.
#[ensures((^s).registry == s.registry && (^s).front_ends == s.front_ends && (^s).config == s.config)]
#[ensures((^s).workers@.len() == s.workers@.len() && (^s).serial == s.serial)]
pub fn cancel(s: &mut State, peer: Peer, job: JobId, effects: &mut Vec<Effect>) {
    match find_queued(&s.queue, peer, job) {
        Some(k) => {
            s.queue.remove(k);
            effects.push(Effect::Forget { front_end: peer, job });
        }
        None => {}
    }
    let _old = snapshot! { *s };
    let mut w = 0;
    #[invariant(w@ <= s.workers@.len())]
    #[invariant(s.registry == _old.registry && s.front_ends == _old.front_ends && s.config == _old.config)]
    #[invariant(s.workers@.len() == _old.workers@.len() && s.serial == _old.serial)]
    while w < s.workers.len() {
        let runs = match &s.workers[w].busy {
            Some(running) => running.front_end == peer && running.id == job,
            None => false,
        };
        if runs {
            effects.push(Effect::CancelAt { worker: s.workers[w].peer, job });
            s.workers[w].busy = None;
            s.workers[w].stopping.push(Stopping { job, front_end: peer });
        }
        w += 1;
    }
}

/// The Worker at `k` says that it runs a Job. One that the Coordinator does
/// not have it run is stopped: a Job that was cancelled, whose cancellation
/// is sent again (R1.5 criterion 7), or one that nobody waits for (R1.6
/// criterion 17).
#[requires(k@ < workers@.len())]
#[ensures(true)]
pub fn orphan_cancel(workers: &Vec<Worker>, k: usize, job: Option<JobId>, effects: &mut Vec<Effect>) {
    let assigned = match (&workers[k].busy, job) {
        (Some(running), Some(job)) => running.id == job,
        _ => false,
    };
    if !assigned {
        effects.push(Effect::CancelReported { worker: workers[k].peer });
    }
}

/// The Session of the Front_End at `k` is gone: its queued Jobs go, and its
/// running Jobs are cancelled (R1.5 criterion 15, R1.6 criterion 16). Nobody
/// waits for a report of them.
#[requires(k@ < s.front_ends@.len())]
#[ensures((^s).front_ends@ == s.front_ends@.removed(k@))]
#[ensures((^s).registry == s.registry && (^s).config == s.config && (^s).serial == s.serial)]
#[ensures((^s).workers@.len() == s.workers@.len())]
pub fn drop_session(s: &mut State, k: usize, effects: &mut Vec<Effect>) {
    let peer = s.front_ends.remove(k).peer;
    let _old = snapshot! { *s };
    let mut i = 0;
    #[invariant(i@ <= s.queue@.len())]
    #[invariant(s.registry == _old.registry && s.front_ends == _old.front_ends && s.config == _old.config)]
    #[invariant(s.workers == _old.workers && s.serial == _old.serial)]
    while i < s.queue.len() {
        if s.queue[i].front_end == peer {
            let job = s.queue.remove(i);
            effects.push(Effect::Forget { front_end: peer, job: job.id });
        } else {
            i += 1;
        }
    }
    let mut w = 0;
    #[invariant(w@ <= s.workers@.len())]
    #[invariant(s.registry == _old.registry && s.front_ends == _old.front_ends && s.config == _old.config)]
    #[invariant(s.workers@.len() == _old.workers@.len() && s.serial == _old.serial)]
    while w < s.workers.len() {
        let running = match &s.workers[w].busy {
            Some(job) => if job.front_end == peer { Some(job.id) } else { None },
            None => None,
        };
        match running {
            Some(job) => {
                effects.push(Effect::CancelAt { worker: s.workers[w].peer, job });
                effects.push(Effect::Forget { front_end: peer, job });
                s.workers[w].busy = None;
            }
            None => {}
        }
        let mut i = 0;
        #[invariant(w@ < s.workers@.len() && i@ <= s.workers[w@].stopping@.len())]
        #[invariant(s.registry == _old.registry && s.front_ends == _old.front_ends && s.config == _old.config)]
        #[invariant(s.workers@.len() == _old.workers@.len() && s.serial == _old.serial)]
        while i < s.workers[w].stopping.len() {
            if s.workers[w].stopping[i].front_end == peer {
                let stopping = s.workers[w].stopping.remove(i);
                effects.push(Effect::Forget { front_end: peer, job: stopping.job });
            } else {
                i += 1;
            }
        }
        w += 1;
    }
}

/// Whether a peer last heard at `heard` is silent for too long at `now`.
fn silent(limit: Time, heard: Time, now: Time) -> bool {
    now > heard && now - heard > limit
}

/// The Worker at `k` runs `job`: marks it idle and returns the Job. The
/// Worker handles what it is sent in order, so it has also stopped every Job
/// that it was told to stop before.
#[requires(k@ < s.workers@.len())]
#[ensures((^s).workers@.len() == s.workers@.len())]
#[ensures((^s).registry == s.registry && (^s).front_ends == s.front_ends && (^s).config == s.config)]
#[ensures((^s).serial == s.serial)]
#[ensures(match result {
    Some(j) => j.id == job && s.workers[k@].busy == Some(j),
    None => true,
})]
fn finish(s: &mut State, k: usize, job: JobId, effects: &mut Vec<Effect>) -> Option<Job> {
    let runs = match &s.workers[k].busy {
        Some(running) => running.id == job,
        None => false,
    };
    if !runs {
        return None;
    }
    forget_stopping(&s.workers[k].stopping, effects);
    s.workers[k].stopping = Vec::new();
    s.workers[k].busy.take()
}

/// The Worker at `k` ended a Job that it was told to stop.
#[requires(k@ < s.workers@.len())]
#[ensures((^s).workers@.len() == s.workers@.len())]
#[ensures((^s).registry == s.registry && (^s).front_ends == s.front_ends && (^s).config == s.config)]
#[ensures((^s).serial == s.serial && (^s).queue == s.queue)]
fn stopped(s: &mut State, k: usize, job: JobId) -> Option<Stopping> {
    match find_stopping(&s.workers[k].stopping, job) {
        Some(i) => Some(s.workers[k].stopping.remove(i)),
        None => None,
    }
}

/// What the Coordinator knows of the Worker identities after a command about
/// `worker`.
#[ensures(operation == Operation::Drain || operation == Operation::Revoke
    ==> !in_service(result@, worker))]
#[ensures(forall<other> other != worker
    ==> in_service(result@, other) == in_service(registry@, other))]
fn commanded(registry: Vec<Entry>, operation: Operation, worker: WorkerId) -> Vec<Entry> {
    let _old = snapshot! { registry };
    let mut registry = registry;
    let mut found = false;
    let mut k = 0;
    #[invariant(k@ <= registry@.len() && registry@.len() == _old@.len())]
    #[invariant(forall<i> k@ <= i && i < registry@.len() ==> registry[i] == _old[i])]
    #[invariant(forall<i> 0 <= i && i < k@ ==> registry[i].worker == _old[i].worker)]
    #[invariant(forall<i> 0 <= i && i < k@ && _old[i].worker != worker ==> registry[i] == _old[i])]
    #[invariant(forall<i> 0 <= i && i < k@ && _old[i].worker == worker ==> match operation {
        Operation::Drain => registry[i].drained,
        Operation::Revoke => registry[i].revoked,
        _ => true,
    })]
    while k < registry.len() {
        let entry = registry[k];
        if entry.worker == worker {
            found = true;
            registry[k] = match operation {
                Operation::Register => Entry { drained: false, ..entry },
                Operation::Drain => Entry { drained: true, ..entry },
                Operation::Remove => entry,
                Operation::Revoke => Entry { revoked: true, ..entry },
            };
        }
        k += 1;
    }
    let _all = snapshot! { registry };
    proof_assert! { forall<other> other != worker
        ==> in_service(registry@, other) == in_service(_old@, other) };
    if !found {
        let drained = match operation {
            Operation::Drain => true,
            _ => false,
        };
        let revoked = match operation {
            Operation::Revoke => true,
            _ => false,
        };
        registry.push(Entry { worker, drained, revoked });
        proof_assert! { forall<i> 0 <= i && i < _all@.len() ==> registry[i] == _all[i] };
    }
    registry
}

/// An operator command (R1.7 criteria 3 to 5, 10 and 11). It is taken only
/// with the operator's signature, for a registered Worker, and with a serial
/// number above every one taken so far, unless it is a revocation, which
/// changes nothing when it comes again; any other command changes nothing.
/// Returns whether it was taken.
///
/// A drained Worker keeps the Job that it runs. A removed Worker loses its
/// connection, and may connect again; a revoked one may not.
#[ensures(result == (authentic && registered && (serial@ > s.serial@ || operation == Operation::Revoke)))]
#[ensures(!result ==> ^s == *s)]
#[ensures(result ==> (^s).serial == if operation == Operation::Revoke { s.serial } else { serial })]
#[ensures(result && (operation == Operation::Drain || operation == Operation::Revoke)
    ==> !in_service((^s).registry@, worker))]
#[ensures(forall<other> other != worker
    ==> in_service((^s).registry@, other) == in_service(s.registry@, other))]
#[ensures((^s).front_ends == s.front_ends && (^s).config == s.config)]
pub fn apply_operator(
    s: &mut State,
    authentic: bool,
    serial: u64,
    operation: Operation,
    worker: WorkerId,
    registered: bool,
    effects: &mut Vec<Effect>,
) -> bool {
    let revokes = match operation {
        Operation::Revoke => true,
        _ => false,
    };
    if !authentic || !registered || !(serial > s.serial || revokes) {
        return false;
    }
    if !revokes {
        s.serial = serial;
    }
    let registry = core::mem::replace(&mut s.registry, Vec::new());
    s.registry = commanded(registry, operation, worker);
    let reason = match operation {
        Operation::Remove => Failure::Removed,
        Operation::Revoke => Failure::Revoked,
        _ => return true,
    };
    match find_identity(&s.workers, worker) {
        Some(k) => {
            effects.push(Effect::Drop { peer: s.workers[k].peer });
            lose_worker(s, k, reason, effects);
        }
        None => {}
    }
    true
}

/// The registry has an entry of the Worker that is not revoked: it may be
/// connected.
#[logic(open)]
pub fn admitted(registry: Seq<Entry>, worker: WorkerId) -> bool {
    pearlite! { exists<i> 0 <= i && i < registry.len() && registry[i].worker == worker && !registry[i].revoked }
}

/// The Workers that a registry lists, with the drains that hold for them. A
/// Worker that it does not list is forgotten, and with it its drain.
#[ensures(result@.len() == listed@.len())]
#[ensures(forall<i> 0 <= i && i < listed@.len() ==> result[i].worker == listed[i].worker
    && result[i].revoked == listed[i].revoked)]
fn entries(registry: &Vec<Entry>, listed: &Vec<Listed>) -> Vec<Entry> {
    let mut all: Vec<Entry> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= listed@.len() && all@.len() == k@)]
    #[invariant(forall<i> 0 <= i && i < k@ ==> all[i].worker == listed[i].worker
        && all[i].revoked == listed[i].revoked)]
    while k < listed.len() {
        let Listed { worker, revoked, drained } = listed[k];
        let drained = match find_entry(registry, worker) {
            Some(e) => registry[e].drained,
            None => drained,
        };
        all.push(Entry { worker, drained, revoked });
        k += 1;
    }
    all
}

/// Another Worker registry is in use (R1.7 criteria 1, 2 and 7). A connected
/// Worker that it does not list, or whose credential is revoked, loses its
/// connection; a drain of a listed Worker holds on.
#[ensures((^s).registry@.len() == listed@.len())]
#[ensures(forall<i> 0 <= i && i < listed@.len() ==> (^s).registry[i].worker == listed[i].worker
    && (^s).registry[i].revoked == listed[i].revoked)]
#[ensures(forall<w> 0 <= w && w < (^s).workers@.len() ==> admitted((^s).registry@, (^s).workers[w].id))]
#[ensures((^s).front_ends == s.front_ends && (^s).config == s.config && (^s).serial == s.serial)]
fn on_registry(s: &mut State, listed: &Vec<Listed>, effects: &mut Vec<Effect>) {
    s.registry = entries(&s.registry, listed);
    let _old = snapshot! { *s };
    let mut w = 0;
    #[invariant(w@ <= s.workers@.len())]
    #[invariant(s.registry == _old.registry && s.front_ends == _old.front_ends)]
    #[invariant(s.config == _old.config && s.serial == _old.serial)]
    #[invariant(forall<i> 0 <= i && i < w@ ==> admitted(s.registry@, s.workers[i].id))]
    while w < s.workers.len() {
        let reason = match find_entry(&s.registry, s.workers[w].id) {
            Some(k) => if s.registry[k].revoked { Some(Failure::Revoked) } else { None },
            None => Some(Failure::Removed),
        };
        match reason {
            Some(reason) => {
                effects.push(Effect::Drop { peer: s.workers[w].peer });
                lose_worker(s, w, reason, effects);
            }
            None => w += 1,
        }
    }
}

/// One Worker identity in a status report (R1.7 criterion 8).
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct WorkerReport {
    pub worker: WorkerId,
    pub connected: bool,
    pub eligible: bool,
    pub drained: bool,
    pub revoked: bool,
    /// The Job that it runs.
    pub job: Option<JobId>,
    pub offers: Vec<Offer>,
}

/// One Job in a status report (R1.7 criterion 9).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct JobReport {
    pub job: JobId,
    pub front_end: Peer,
    pub prover: ProverId,
    /// The Worker that runs it; `None` for a queued Job.
    pub worker: Option<WorkerId>,
    /// It is queued, and no eligible Worker can run it.
    pub no_eligible: bool,
}

/// The state of the Cluster, as the operator sees it.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Report {
    pub incarnation: u64,
    /// Every registered Worker.
    pub workers: Vec<WorkerReport>,
    /// The queued Jobs, oldest first, and then the running ones.
    pub jobs: Vec<JobReport>,
    pub front_ends: usize,
}

/// The status report (R1.7 criteria 8 and 9).
#[ensures(result.incarnation == s.config.incarnation && result.front_ends@ == s.front_ends@.len())]
#[ensures(result.workers@.len() == s.registry@.len())]
#[ensures(forall<i> 0 <= i && i < s.registry@.len() ==> result.workers[i].worker == s.registry[i].worker
    && result.workers[i].drained == s.registry[i].drained
    && result.workers[i].revoked == s.registry[i].revoked)]
#[ensures(forall<i> 0 <= i && i < s.registry@.len() && !result.workers[i].connected
    ==> forall<w> 0 <= w && w < s.workers@.len() ==> s.workers[w].id != s.registry[i].worker)]
#[ensures(result.jobs@.len() >= s.queue@.len())]
#[ensures(forall<i> 0 <= i && i < s.queue@.len()
    ==> result.jobs[i].job == s.queue[i].id && result.jobs[i].worker == None)]
pub fn status(s: &State) -> Report {
    let mut workers: Vec<WorkerReport> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= s.registry@.len() && workers@.len() == k@)]
    #[invariant(forall<i> 0 <= i && i < k@ ==> workers[i].worker == s.registry[i].worker
        && workers[i].drained == s.registry[i].drained
        && workers[i].revoked == s.registry[i].revoked)]
    #[invariant(forall<i> 0 <= i && i < k@ && !workers[i].connected
        ==> forall<w> 0 <= w && w < s.workers@.len() ==> s.workers[w].id != s.registry[i].worker)]
    while k < s.registry.len() {
        let Entry { worker, drained, revoked } = s.registry[k];
        workers.push(match find_identity(&s.workers, worker) {
            Some(w) => WorkerReport {
                worker,
                connected: true,
                eligible: eligible(&s.registry, &s.workers[w]),
                drained,
                revoked,
                job: match &s.workers[w].busy {
                    Some(job) => Some(job.id),
                    None => None,
                },
                offers: s.workers[w].offers.clone(),
            },
            None => WorkerReport {
                worker, connected: false, eligible: false, drained, revoked, job: None, offers: Vec::new(),
            },
        });
        k += 1;
    }
    let mut jobs: Vec<JobReport> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= s.queue@.len() && jobs@.len() == k@)]
    #[invariant(forall<i> 0 <= i && i < k@ ==> jobs[i].job == s.queue[i].id && jobs[i].worker == None)]
    while k < s.queue.len() {
        let job = &s.queue[k];
        let no_eligible = match pick(&s.workers, &s.registry, job) {
            Pick::Nobody => true,
            _ => false,
        };
        jobs.push(JobReport { job: job.id, front_end: job.front_end, prover: job.prover, worker: None, no_eligible });
        k += 1;
    }
    let mut k = 0;
    #[invariant(k@ <= s.workers@.len() && jobs@.len() >= s.queue@.len())]
    #[invariant(forall<i> 0 <= i && i < s.queue@.len() ==> jobs[i].job == s.queue[i].id && jobs[i].worker == None)]
    while k < s.workers.len() {
        match &s.workers[k].busy {
            Some(job) => jobs.push(JobReport {
                job: job.id,
                front_end: job.front_end,
                prover: job.prover,
                worker: Some(s.workers[k].id),
                no_eligible: false,
            }),
            None => {}
        }
        k += 1;
    }
    Report { incarnation: s.config.incarnation, workers, jobs, front_ends: s.front_ends.len() }
}

/// A message arrived from a peer that joined. Returns false for one that was
/// processed before, or that comes from nobody who joined: it changes
/// nothing (R1.6 criterion 11).
#[ensures(!result ==> ^s == *s)]
#[ensures((^s).registry == s.registry && (^s).queue == s.queue && (^s).config == s.config)]
#[ensures((^s).serial == s.serial && (^s).workers@.len() == s.workers@.len())]
fn received(s: &mut State, peer: Peer, msg: MessageId, now: Time) -> bool {
    match find_worker(&s.workers, peer) {
        Some(k) => {
            if was_seen(&s.workers[k].seen, msg) {
                return false;
            }
            let seen = core::mem::replace(&mut s.workers[k].seen, nothing_seen());
            s.workers[k].seen = see(seen, msg);
            s.workers[k].heard = now;
            true
        }
        None => match find_front_end(&s.front_ends, peer) {
            Some(k) => {
                if was_seen(&s.front_ends[k].seen, msg) {
                    return false;
                }
                let seen = core::mem::replace(&mut s.front_ends[k].seen, nothing_seen());
                s.front_ends[k].seen = see(seen, msg);
                s.front_ends[k].heard = now;
                true
            }
            None => false,
        },
    }
}

#[ensures(result.state == state && result.effects == effects && result.action == action)]
fn done(state: State, effects: Vec<Effect>, action: TlaAction) -> Step<State, Effect> {
    Step { state, effects, action, log: Vec::new() }
}

#[ensures(result.effects@.len() == 0 && result.state == state)]
fn discard(state: State) -> Step<State, Effect> {
    let mut log = Vec::new();
    log.push(LogEntry::Discarded);
    Step { state, effects: Vec::new(), action: TlaAction::Discard, log }
}

/// The Coordinator holds the Job: queued, running, or being stopped.
#[ensures(true)]
fn holds(s: &State, front_end: Peer, job: JobId) -> bool {
    if find_queued(&s.queue, front_end, job).is_some() {
        return true;
    }
    let mut w = 0;
    #[invariant(w@ <= s.workers@.len())]
    while w < s.workers.len() {
        match &s.workers[w].busy {
            Some(running) => {
                if running.front_end == front_end && running.id == job {
                    return true;
                }
            }
            None => {}
        }
        match find_stopping(&s.workers[w].stopping, job) {
            Some(i) => {
                if s.workers[w].stopping[i].front_end == front_end {
                    return true;
                }
            }
            None => {}
        }
        w += 1;
    }
    false
}

/// A Worker says hello (R1.1 criterion 3, R1.6 criterion 10, R1.7 criteria 1
/// and 7). One whose identity is not registered, or whose credential is
/// revoked, does not join, and nothing of its offer is kept. A connected
/// Worker that says hello again on its connection replaces its offer; on
/// another one, its old connection is closed and its assignment failed.
#[ensures(true)]
fn worker_hello(
    s: &mut State,
    now: Time,
    peer: Peer,
    msg: MessageId,
    worker: WorkerId,
    offers: Vec<Offer>,
    registered: bool,
    effects: &mut Vec<Effect>,
) -> TlaAction {
    let revoked = match find_entry(&s.registry, worker) {
        Some(k) => s.registry[k].revoked,
        None => false,
    };
    if !registered || revoked {
        effects.push(Effect::Drop { peer });
        match find_worker(&s.workers, peer) {
            Some(k) => lose_worker(s, k, Failure::Revoked, effects),
            None => {}
        }
        return TlaAction::PeerLost;
    }
    if find_entry(&s.registry, worker).is_none() {
        s.registry.push(Entry { worker, drained: false, revoked: false });
    }
    match find_worker(&s.workers, peer) {
        Some(k) => {
            if s.workers[k].id == worker {
                s.workers[k].offers = offers;
                return TlaAction::WorkerJoined;
            }
            // The connection now speaks for another Worker.
            effects.push(Effect::Drop { peer });
            lose_worker(s, k, Failure::Disconnected, effects);
            return TlaAction::PeerLost;
        }
        None => {}
    }
    match find_identity(&s.workers, worker) {
        Some(k) => {
            effects.push(Effect::Drop { peer: s.workers[k].peer });
            lose_worker(s, k, Failure::Reconnected, effects);
        }
        None => {}
    }
    s.workers.push(Worker {
        peer,
        id: worker,
        offers,
        busy: None,
        stopping: Vec::new(),
        heard: now,
        seen: see(nothing_seen(), msg),
    });
    effects.push(Effect::Welcome { peer, incarnation: s.config.incarnation });
    TlaAction::WorkerJoined
}

/// One step of the Coordinator.
#[ensures(true)]
pub fn step(state: State, input: Input) -> Step<State, Effect> {
    let mut s = state;
    let mut effects = Vec::new();
    let action = match input {
        Input::FrontEndHello { now, peer, msg } => {
            if find_worker(&s.workers, peer).is_some() {
                // The message is processed all the same.
                received(&mut s, peer, msg, now);
                return discard(s);
            }
            if find_front_end(&s.front_ends, peer).is_some() {
                // It joined already, and has not heard of it.
                if !received(&mut s, peer, msg, now) {
                    return discard(s);
                }
                effects.push(Effect::Welcome { peer, incarnation: s.config.incarnation });
                return done(s, effects, TlaAction::Heartbeat);
            }
            s.front_ends.push(FrontEnd { peer, heard: now, seen: see(nothing_seen(), msg) });
            effects.push(Effect::Welcome { peer, incarnation: s.config.incarnation });
            TlaAction::FrontEndJoined
        }
        Input::WorkerHello { now, peer, msg, worker, offers, registered } => {
            if find_front_end(&s.front_ends, peer).is_some() {
                received(&mut s, peer, msg, now);
                return discard(s);
            }
            if find_worker(&s.workers, peer).is_some() && !received(&mut s, peer, msg, now) {
                return discard(s);
            }
            worker_hello(&mut s, now, peer, msg, worker, offers, registered, &mut effects)
        }
        Input::Submit { now, peer, msg, job, prover, listed, micros } => {
            // Only a Front_End submits, and a Job is held once.
            if !received(&mut s, peer, msg, now) || find_front_end(&s.front_ends, peer).is_none() {
                return discard(s);
            }
            if holds(&s, peer, job) {
                return discard(s);
            }
            s.queue.push(Job { id: job, front_end: peer, prover, listed, micros, failed: Vec::new(), reported: false });
            TlaAction::Submit
        }
        Input::Cancel { now, peer, msg, job } => {
            if !received(&mut s, peer, msg, now) || find_front_end(&s.front_ends, peer).is_none() {
                return discard(s);
            }
            cancel(&mut s, peer, job, &mut effects);
            TlaAction::CancelCall
        }
        // A Result is forwarded only from the Worker that runs the Job, to
        // the Front_End that submitted it.
        Input::Result { now, peer, msg, job } => {
            if !received(&mut s, peer, msg, now) {
                return discard(s);
            }
            let k = match find_worker(&s.workers, peer) {
                Some(k) => k,
                None => return discard(s),
            };
            match finish(&mut s, k, job, &mut effects) {
                Some(running) => {
                    effects.push(Effect::Forward { front_end: running.front_end, job });
                    effects.push(Effect::Forget { front_end: running.front_end, job });
                    TlaAction::Forward
                }
                // The run ended before the cancellation reached it: nobody
                // waits for the Result any more.
                None => match stopped(&mut s, k, job) {
                    Some(stopping) => {
                        effects.push(Effect::Forget { front_end: stopping.front_end, job });
                        TlaAction::Heartbeat
                    }
                    None => return discard(s),
                },
            }
        }
        Input::Failed { now, peer, msg, job } => {
            if !received(&mut s, peer, msg, now) {
                return discard(s);
            }
            let k = match find_worker(&s.workers, peer) {
                Some(k) => k,
                None => return discard(s),
            };
            let worker = s.workers[k].id;
            match finish(&mut s, k, job, &mut effects) {
                Some(running) => {
                    on_failed(&mut s, running, worker, Failure::NotRun, &mut effects);
                    TlaAction::JobNotRun
                }
                // The cancelled report (R1.5 criterion 15).
                None => match stopped(&mut s, k, job) {
                    Some(stopping) => {
                        effects.push(Effect::Cancelled { front_end: stopping.front_end, job });
                        effects.push(Effect::Forget { front_end: stopping.front_end, job });
                        TlaAction::ForwardCancelled
                    }
                    None => return discard(s),
                },
            }
        }
        Input::Heartbeat { now, peer, msg } => {
            if !received(&mut s, peer, msg, now) {
                return discard(s);
            }
            TlaAction::Heartbeat
        }
        Input::Running { now, peer, msg, job } => {
            if !received(&mut s, peer, msg, now) {
                return discard(s);
            }
            match find_worker(&s.workers, peer) {
                Some(k) => orphan_cancel(&s.workers, k, job, &mut effects),
                None => {}
            }
            TlaAction::Heartbeat
        }
        // The Worker runs nothing, and the Coordinator has a Job for it:
        // the assignment or the Job's end was lost on the way. The Job is
        // assigned again; a Worker that runs it already ignores that.
        Input::WorkerIdle { now, peer, msg } => {
            if !received(&mut s, peer, msg, now) {
                return discard(s);
            }
            match find_worker(&s.workers, peer) {
                Some(k) => match &s.workers[k].busy {
                    Some(job) => match can_run(&s.workers[k], job) {
                        Some(velocity) => effects.push(Effect::Assign {
                            worker: peer,
                            job: job.id,
                            local_micros: local_limit(job, velocity),
                            velocity,
                        }),
                        None => {}
                    },
                    None => {}
                },
                None => {}
            }
            TlaAction::Heartbeat
        }
        Input::Registry { listed, .. } => {
            on_registry(&mut s, &listed, &mut effects);
            TlaAction::Registry
        }
        Input::Status { peer, .. } => {
            effects.push(Effect::Report { peer });
            return done(s, effects, TlaAction::Heartbeat);
        }
        Input::Operator { peer, authentic, serial, operation, worker, registered, .. } => {
            // The reply comes first: the shell keeps a command that was
            // taken before it carries out what it does.
            let mut applied = Vec::new();
            let taken = apply_operator(&mut s, authentic, serial, operation, worker, registered, &mut applied);
            effects.push(Effect::OperatorReply { peer, serial, taken });
            if !taken {
                return done(s, effects, TlaAction::Discard);
            }
            #[invariant(true)]
            while applied.len() > 0 {
                effects.push(applied.remove(0));
            }
            match operation {
                // Every Front_End learns of a revocation, whether the
                // Worker is connected or not.
                Operation::Revoke => {
                    let mut f = 0;
                    #[invariant(f@ <= s.front_ends@.len())]
                    while f < s.front_ends.len() {
                        effects.push(Effect::Announce { front_end: s.front_ends[f].peer });
                        f += 1;
                    }
                }
                _ => {}
            }
            TlaAction::Operator
        }
        Input::Disconnected { peer, .. } => {
            match find_worker(&s.workers, peer) {
                Some(k) => lose_worker(&mut s, k, Failure::Disconnected, &mut effects),
                None => {}
            }
            match find_front_end(&s.front_ends, peer) {
                Some(k) => drop_session(&mut s, k, &mut effects),
                None => {}
            }
            TlaAction::PeerLost
        }
        Input::Tick { now } => {
            tick(&mut s, now, &mut effects);
            TlaAction::Tick
        }
    };
    assign(&mut s, &mut effects);
    done(s, effects, action)
}

/// The time is `now`: silent peers are lost, and heartbeats are sent when
/// they are due (R1.6 criteria 1, 16 and 19).
#[ensures(true)]
fn tick(s: &mut State, now: Time, effects: &mut Vec<Effect>) {
    let limit = s.config.silence_limit;
    let front_end_limit = s.config.front_end_silence;
    let mut w = 0;
    #[invariant(w@ <= s.workers@.len())]
    while w < s.workers.len() {
        if silent(limit, s.workers[w].heard, now) {
            on_heartbeat_timeout(s, w, effects);
        } else {
            w += 1;
        }
    }
    let mut f = 0;
    #[invariant(f@ <= s.front_ends@.len())]
    while f < s.front_ends.len() {
        if silent(front_end_limit, s.front_ends[f].heard, now) {
            effects.push(Effect::Drop { peer: s.front_ends[f].peer });
            drop_session(s, f, effects);
        } else {
            f += 1;
        }
    }
    if now >= s.beat && now - s.beat >= s.config.beat_period {
        s.beat = now;
        let mut w = 0;
        #[invariant(w@ <= s.workers@.len())]
        while w < s.workers.len() {
            effects.push(Effect::Beat { peer: s.workers[w].peer });
            w += 1;
        }
        let mut f = 0;
        #[invariant(f@ <= s.front_ends@.len())]
        while f < s.front_ends.len() {
            effects.push(Effect::Beat { peer: s.front_ends[f].peer });
            f += 1;
        }
    }
}

/// The Coordinator machine.
pub struct Coordinator;

impl Machine for Coordinator {
    type Config = Config;
    type State = State;
    type Input = Input;
    type Effect = Effect;

    fn init(cfg: &Config) -> State {
        State {
            config: cfg.clone(),
            registry: cfg.registry.clone(),
            front_ends: Vec::new(),
            workers: Vec::new(),
            queue: Vec::new(),
            beat: 0,
            serial: cfg.serial,
        }
    }

    fn step(s: State, i: Input) -> Step<State, Effect> {
        step(s, i)
    }
}
