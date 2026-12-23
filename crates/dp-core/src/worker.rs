//! The Worker machine (design C6): which Job a Worker runs, when it stops
//! it, and what it tells the Coordinator.
//!
//! A Worker runs one Job at a time. The Coordinator is the only assigner, so
//! a new assignment replaces the running Job: a cancellation that was lost
//! on the way does no harm. A Worker that does not hear from the Coordinator
//! stops its Job and connects again (R1.5 criterion 15, R1.6).
//!
//! A message identifier numbers the messages of the Coordinator on one
//! connection: one that was processed is discarded without a change (R1.6
//! criterion 12).

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

use crate::{
    admission::{admit, Decision, Lemma, Reason, Target, View},
    certification::contains,
    dedup::{nothing_seen, see, was_seen, MessageId, Seen},
    machine::{LogEntry, Machine, Step},
    trace::TlaAction,
};

pub type Time = u64;
pub type JobId = u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Config {
    /// Without a message from the Coordinator for longer than this, the
    /// Worker takes the connection as lost.
    pub silence_limit: Time,
    /// How often the Worker sends a heartbeat.
    pub beat_period: Time,
}

#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct State {
    pub config: Config,
    /// Whether the Worker has a connection on which it said hello.
    pub connected: bool,
    /// The Job whose solver runs.
    pub running: Option<JobId>,
    /// When the Coordinator was last heard from.
    pub heard: Time,
    /// When the last heartbeat was sent.
    pub beat: Time,
    /// The messages of this connection that were processed.
    pub seen: Seen,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Input {
    /// The connection is up and the offer was sent.
    Connected { now: Time },
    Assign { now: Time, msg: MessageId, job: JobId },
    Cancel { now: Time, msg: MessageId, job: JobId },
    /// Any other message: the Coordinator is alive.
    Heartbeat { now: Time, msg: MessageId },
    /// The solver of the Job ended, by itself or at its time limit.
    SolverExit { now: Time, job: JobId },
    /// The shell could not start the solver of the Job.
    StartFailed { now: Time, job: JobId },
    Disconnected { now: Time },
    Tick { now: Time },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Effect {
    /// Start the solver of the Job.
    Start { job: JobId },
    /// End the process tree of the Job's solver; no Result is sent for it.
    Kill { job: JobId },
    /// Sign and send the Result of the run that just ended.
    SendResult { job: JobId },
    /// Tell the Coordinator that the solver of the Job could not be started.
    SendFailed { job: JobId },
    /// Tell the Coordinator that the Job was stopped as it was told (R1.5
    /// criterion 5).
    SendCancelled { job: JobId },
    /// Tell the Coordinator that the Job that it cancelled does not run here
    /// (R1.5 criterion 6).
    SendNotRunning { job: JobId },
    /// Send a heartbeat that says whether a Job runs.
    Beat { idle: bool },
    /// Close the connection and connect again.
    Reconnect,
}

/// The effects of a step stop a Job only if it ran before the step, start a
/// Job only if it runs after it, and report the end of a Job only if it ran
/// before and does not run any more.
#[logic(open)]
pub fn consistent(before: State, after: State, effects: Seq<Effect>) -> bool {
    pearlite! {
        forall<i> 0 <= i && i < effects.len() ==> match effects[i] {
            Effect::Start { job } => after.running == Some(job),
            Effect::Kill { job } => before.running == Some(job) && after.running != Some(job),
            Effect::SendResult { job } | Effect::SendFailed { job } | Effect::SendCancelled { job } =>
                before.running == Some(job) && after.running == None,
            Effect::SendNotRunning { job } => before.running != Some(job) && after.running == before.running,
            _ => true,
        }
    }
}

/// The Coordinator assigns a Job: its solver starts, and a Job that still
/// ran is stopped. The same assignment again changes nothing.
#[ensures((^s).running == Some(job))]
#[ensures((^s).config == s.config && (^s).connected == s.connected && (^s).seen == s.seen)]
#[ensures((^s).heard == s.heard && (^s).beat == s.beat)]
#[ensures(s.running == Some(job) ==> result@.len() == 0)]
#[ensures(s.running == None ==> result@.len() == 1)]
#[ensures(consistent(*s, ^s, result@))]
pub fn on_assign(s: &mut State, job: JobId) -> Vec<Effect> {
    let mut effects = Vec::new();
    match s.running {
        Some(old) => {
            if old == job {
                return effects;
            }
            effects.push(Effect::Kill { job: old });
        }
        None => {}
    }
    s.running = Some(job);
    effects.push(Effect::Start { job });
    effects
}

/// The Coordinator cancels a Job (R1.5 criteria 5 and 6). One that runs is
/// stopped and reported as cancelled; for any other the only output is the
/// report that it does not run, and nothing changes (P1.5.9).
#[ensures(s.running == Some(job) ==> (^s).running == None && result@.len() == 2
    && result[0] == Effect::Kill { job } && result[1] == Effect::SendCancelled { job })]
#[ensures(s.running != Some(job) ==> ^s == *s && result@.len() == 1
    && result[0] == Effect::SendNotRunning { job })]
#[ensures((^s).config == s.config && (^s).connected == s.connected && (^s).seen == s.seen)]
#[ensures((^s).heard == s.heard && (^s).beat == s.beat)]
pub fn on_cancel(s: &mut State, job: JobId) -> Vec<Effect> {
    let runs = match s.running {
        Some(old) => old == job,
        None => false,
    };
    let mut effects = Vec::new();
    if runs {
        s.running = None;
        effects.push(Effect::Kill { job });
        effects.push(Effect::SendCancelled { job });
    } else {
        effects.push(Effect::SendNotRunning { job });
    }
    effects
}

/// The run of a Job is over, because its solver ended or never started.
/// Returns whether it was the Job that the Worker runs; otherwise nothing
/// changes, because the run was stopped before.
#[ensures(result == (s.running == Some(job)))]
#[ensures(result ==> (^s).running == None)]
#[ensures(!result ==> ^s == *s)]
pub fn on_exit(s: &mut State, job: JobId) -> bool {
    let runs = match s.running {
        Some(old) => old == job,
        None => false,
    };
    if runs {
        s.running = None;
    }
    runs
}

/// A message of the Coordinator arrived at `now`. Returns false for one that
/// was processed before, and without a connection: it changes nothing (R1.6
/// criterion 12).
#[ensures(!result ==> ^s == *s)]
#[ensures(result == (s.connected && !s.seen.has(msg)))]
#[ensures(result ==> (^s).seen.has(msg))]
#[ensures((^s).running == s.running && (^s).config == s.config && (^s).connected == s.connected)]
fn received(s: &mut State, msg: MessageId, now: Time) -> bool {
    if !s.connected || was_seen(&s.seen, msg) {
        return false;
    }
    let seen = core::mem::replace(&mut s.seen, nothing_seen());
    s.seen = see(seen, msg);
    s.heard = now;
    true
}

/// The connection is gone: nobody will take the Result of an orphaned Job.
#[ensures((^s).running == None && !(^s).connected)]
#[ensures(consistent(*s, ^s, result@))]
#[ensures(forall<i> 0 <= i && i < result@.len() ==> match result[i] {
    Effect::Kill { .. } => true,
    _ => false,
})]
fn on_lost(s: &mut State) -> Vec<Effect> {
    let mut effects = Vec::new();
    match s.running {
        Some(old) => effects.push(Effect::Kill { job: old }),
        None => {}
    }
    s.running = None;
    s.connected = false;
    effects
}

#[ensures(result.state == state && result.effects == effects)]
fn done(state: State, effects: Vec<Effect>, action: TlaAction) -> Step<State, Effect> {
    Step { state, effects, action, log: Vec::new() }
}

#[ensures(result.effects@.len() == 0 && result.state == state)]
fn discard(state: State) -> Step<State, Effect> {
    let mut log = Vec::new();
    log.push(LogEntry::Discarded);
    Step { state, effects: Vec::new(), action: TlaAction::Discard, log }
}

/// One step of a Worker.
#[ensures(consistent(state, result.state, result.effects@))]
// A Worker that is not connected runs nothing after any step but a
// connection or an assignment.
#[ensures(match input {
    Input::Disconnected { .. } => result.state.running == None && !result.state.connected,
    _ => true,
})]
// A message that was processed changes nothing (P1.6.2).
#[ensures(match input {
    Input::Assign { msg, .. } | Input::Cancel { msg, .. } | Input::Heartbeat { msg, .. } =>
        state.seen.has(msg) ==> result.state == state && result.effects@.len() == 0,
    _ => true,
})]
pub fn step(state: State, input: Input) -> Step<State, Effect> {
    let mut s = state;
    match input {
        Input::Connected { now } => {
            s.connected = true;
            s.heard = now;
            s.beat = now;
            s.seen = nothing_seen();
            done(s, Vec::new(), TlaAction::WorkerJoined)
        }
        Input::Assign { now, msg, job } => {
            if !received(&mut s, msg, now) {
                return discard(s);
            }
            let effects = on_assign(&mut s, job);
            let action = if effects.len() == 0 { TlaAction::Heartbeat } else { TlaAction::Assign };
            done(s, effects, action)
        }
        Input::Cancel { now, msg, job } => {
            if !received(&mut s, msg, now) {
                return discard(s);
            }
            let effects = on_cancel(&mut s, job);
            done(s, effects, TlaAction::CancelCall)
        }
        Input::Heartbeat { now, msg } => {
            if !received(&mut s, msg, now) {
                return discard(s);
            }
            done(s, Vec::new(), TlaAction::Heartbeat)
        }
        Input::SolverExit { job, .. } => {
            if !on_exit(&mut s, job) {
                return discard(s);
            }
            let mut effects = Vec::new();
            effects.push(Effect::SendResult { job });
            done(s, effects, TlaAction::LocalExit)
        }
        Input::StartFailed { job, .. } => {
            if !on_exit(&mut s, job) {
                return discard(s);
            }
            let mut effects = Vec::new();
            effects.push(Effect::SendFailed { job });
            done(s, effects, TlaAction::JobNotRun)
        }
        Input::Disconnected { .. } => {
            let effects = on_lost(&mut s);
            done(s, effects, TlaAction::PeerLost)
        }
        Input::Tick { now } => {
            if !s.connected {
                return discard(s);
            }
            if now > s.heard && now - s.heard > s.config.silence_limit {
                let mut effects = on_lost(&mut s);
                effects.push(Effect::Reconnect);
                return done(s, effects, TlaAction::PeerLost);
            }
            let mut effects = Vec::new();
            if now >= s.beat && now - s.beat >= s.config.beat_period {
                s.beat = now;
                effects.push(Effect::Beat { idle: s.running.is_none() });
            }
            done(s, effects, TlaAction::Tick)
        }
    }
}

// ---- The exchange of Lemmas of one Job (R3.1) -------------------------------------

/// A Lemma in the pending queue of a Job: all checks of the
/// Admission_Checker passed but the last one, the used-Lemma order (R3.1
/// criterion 14). The shell keeps what it read of the Lemma.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Held {
    pub id: u64,
    /// When it entered the queue.
    pub since: Time,
}

/// What the Worker keeps for the exchange of Lemmas of the Job that it
/// runs. The numbers stand for the identifiers of Lemmas and
/// Instantiation_Hints; the shell assigns them, equal numbers for equal
/// identifiers.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Exchange {
    pub job: JobId,
    /// The Job was submitted with the import mark (R3.1 criterion 2).
    pub import_mark: bool,
    /// The most Lemmas that the pending queue holds (TBD-42).
    pub max_pending: u64,
    /// How long a Lemma stays in the pending queue (TBD-41).
    pub max_age: Time,
    /// The delivered set, in the order of delivery: the import list of the
    /// Job's Results (R3.1 criteria 4 and 10).
    pub delivered: Vec<u64>,
    /// What the Job's solver exported.
    pub exported: Vec<u64>,
    /// The pending queue, in the order of arrival.
    pub pending: Vec<Held>,
}

/// What the shell does and logs for one item.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Outcome {
    /// The export goes to the Lemma_Pool.
    Exported { id: u64 },
    /// The export did not pass the export filters, or the solver exported
    /// it before: nothing is sent.
    ExportDropped { id: u64 },
    /// The item is in the delivered set: the shell writes it to the solver.
    Delivered { id: u64 },
    /// A rejection for the used-Lemma order that is marked as held.
    Held { id: u64 },
    Rejected { id: u64, reason: Reason },
    /// For a Job that does not run here, or one without the import mark
    /// (R3.1 criterion 7).
    Discarded { id: u64 },
    /// Delivered, held or exported before (criterion 8).
    Duplicate { id: u64 },
}

#[ensures(match result { None => true, Some(i) => i@ < lemmas@.len() && lemmas[i@].id == id })]
fn lemma_of(lemmas: &[Lemma], id: u64) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= lemmas@.len())]
    while k < lemmas.len() {
        if lemmas[k].id == id {
            return Some(k);
        }
        k += 1;
    }
    None
}

#[ensures(result ==> exists<i> 0 <= i && i < queue@.len() && queue[i].id == id)]
fn is_held(queue: &[Held], id: u64) -> bool {
    let mut k = 0;
    #[invariant(k@ <= queue@.len())]
    while k < queue.len() {
        if queue[k].id == id {
            return true;
        }
        k += 1;
    }
    false
}

/// Runs the Admission_Checker once on every held Lemma, in the order of
/// arrival. Says whether one was delivered.
#[ensures((^x).pending@.len() <= x.pending@.len())]
#[ensures((^x).exported@ == x.exported@)]
#[ensures((^x).delivered@.len() >= x.delivered@.len())]
#[ensures(!result ==> (^x).delivered@ == x.delivered@)]
#[ensures((^x).job == x.job && (^x).import_mark == x.import_mark)]
#[ensures((^x).max_pending == x.max_pending && (^x).max_age == x.max_age)]
fn recheck(x: &mut Exchange, lemmas: &[Lemma], t: &Target, view: &View, out: &mut Vec<Outcome>) -> bool {
    let queue = core::mem::replace(&mut x.pending, Vec::new());
    let _before = snapshot! { x.delivered@ };
    let mut progress = false;
    let mut k = 0;
    #[invariant(k@ <= queue@.len())]
    #[invariant(x.pending@.len() <= k@)]
    #[invariant(x.delivered@.len() >= _before.len())]
    #[invariant(!progress ==> x.delivered@ == *_before)]
    while k < queue.len() {
        let h = queue[k];
        if contains(&x.exported, h.id) || contains(&x.delivered, h.id) {
            // The Job has it by now (criterion 8): its solver exported it,
            // or it came again and was admitted.
            out.push(Outcome::Duplicate { id: h.id });
        } else {
            match lemma_of(lemmas, h.id) {
                None => out.push(Outcome::Rejected { id: h.id, reason: Reason::UsedLemmaOrder }),
                Some(i) => match admit(&lemmas[i], t, &x.delivered, &x.exported, view) {
                    Decision::Admitted => {
                        // Recorded before the shell writes (criterion 10).
                        x.delivered.push(h.id);
                        out.push(Outcome::Delivered { id: h.id });
                        progress = true;
                    }
                    Decision::Rejected(Reason::UsedLemmaOrder) => x.pending.push(h),
                    Decision::Rejected(reason) => out.push(Outcome::Rejected { id: h.id, reason }),
                },
            }
        }
        k += 1;
    }
    progress
}

/// The pending queue of the Job, re-run (R3.1 criteria 16 and 17): a held
/// Lemma whose time is over is rejected for the used-Lemma order; every
/// other one that the Admission_Checker admits now is delivered and leaves
/// the queue, in the order of arrival. A delivery can make the next held
/// Lemma admissible, so the queue is run until nothing more is delivered.
///
/// `lemmas` is what the shell read of the held Lemmas; one that is not
/// there is rejected. A held Lemma that the Job exported itself in the
/// meantime is not delivered to it.
#[ensures((^x).pending@.len() <= x.pending@.len())]
#[ensures((^x).exported@ == x.exported@)]
#[ensures((^x).delivered@.len() >= x.delivered@.len())]
#[ensures((^x).job == x.job && (^x).import_mark == x.import_mark)]
#[ensures((^x).max_pending == x.max_pending && (^x).max_age == x.max_age)]
pub fn pending_release(x: &mut Exchange, lemmas: &[Lemma], t: &Target, view: &View, now: Time) -> Vec<Outcome> {
    let mut out = Vec::new();
    release(x, lemmas, t, view, now, &mut out);
    out
}

#[ensures((^x).pending@.len() <= x.pending@.len())]
#[ensures((^x).exported@ == x.exported@)]
#[ensures((^x).delivered@.len() >= x.delivered@.len())]
#[ensures((^x).job == x.job && (^x).import_mark == x.import_mark)]
#[ensures((^x).max_pending == x.max_pending && (^x).max_age == x.max_age)]
fn release(x: &mut Exchange, lemmas: &[Lemma], t: &Target, view: &View, now: Time, out: &mut Vec<Outcome>) {
    let queue = core::mem::replace(&mut x.pending, Vec::new());
    let mut k = 0;
    #[invariant(k@ <= queue@.len())]
    #[invariant(x.pending@.len() <= k@)]
    while k < queue.len() {
        let h = queue[k];
        if now >= h.since && now - h.since >= x.max_age {
            out.push(Outcome::Rejected { id: h.id, reason: Reason::UsedLemmaOrder });
        } else {
            x.pending.push(h);
        }
        k += 1;
    }
    let _start = snapshot! { *x };
    // Every round but the last delivers one at least, so there are no
    // more rounds than held Lemmas.
    let mut rounds = x.pending.len();
    #[invariant(x.pending@.len() <= _start.pending@.len())]
    #[invariant(x.exported@ == _start.exported@)]
    #[invariant(x.delivered@.len() >= _start.delivered@.len())]
    #[invariant(x.job == _start.job && x.import_mark == _start.import_mark)]
    #[invariant(x.max_pending == _start.max_pending && x.max_age == _start.max_age)]
    while rounds > 0 {
        if !recheck(x, lemmas, t, view, out) {
            break;
        }
        rounds -= 1;
    }
}

/// A Lemma or an Instantiation_Hint that the solver of the Job exported.
/// `passed`: it passed the export filters and was renamed (R3.3, R4.1).
/// One that passed goes to the Lemma_Pool once; the Job has it from then
/// on, so it leaves the pending queue if it was held there, and the queue
/// is run again (R3.1 criterion 16).
#[ensures(!passed ==> (^x).exported@ == x.exported@ && (^x).delivered@ == x.delivered@ && (^x).pending@ == x.pending@)]
#[ensures((^x).pending@.len() <= x.pending@.len())]
#[ensures((^x).delivered@.len() >= x.delivered@.len())]
#[ensures((^x).job == x.job && (^x).import_mark == x.import_mark)]
#[ensures((^x).max_pending == x.max_pending && (^x).max_age == x.max_age)]
pub fn on_export(
    x: &mut Exchange,
    id: u64,
    passed: bool,
    lemmas: &[Lemma],
    t: &Target,
    view: &View,
    now: Time,
) -> Vec<Outcome> {
    if !passed || contains(&x.exported, id) {
        let mut out = Vec::new();
        out.push(Outcome::ExportDropped { id });
        return out;
    }
    x.exported.push(id);
    let mut out = Vec::new();
    out.push(Outcome::Exported { id });
    release(x, lemmas, t, view, now, &mut out);
    out
}

/// A Lemma that the Lemma_Pool forwarded for the Job `job` (R3.1 criteria
/// 6 to 8, 14 and 15). It is delivered only when the Admission_Checker
/// admits it for the Job's Printed_Goal; `lemmas` is what the shell read
/// of the held Lemmas, for the run of the queue after a delivery.
#[ensures(job != x.job || !x.import_mark
    ==> (^x).exported@ == x.exported@ && (^x).delivered@ == x.delivered@ && (^x).pending@ == x.pending@)]
#[ensures((^x).exported@ == x.exported@)]
#[ensures(x.pending@.len() <= x.max_pending@ ==> (^x).pending@.len() <= x.max_pending@)]
#[ensures((^x).delivered@.len() >= x.delivered@.len())]
#[ensures((^x).delivered@.len() > x.delivered@.len() ==> job == x.job && x.import_mark)]
#[ensures((^x).job == x.job && (^x).import_mark == x.import_mark)]
#[ensures((^x).max_pending == x.max_pending && (^x).max_age == x.max_age)]
pub fn on_pool_item(
    x: &mut Exchange,
    job: JobId,
    l: &Lemma,
    lemmas: &[Lemma],
    t: &Target,
    view: &View,
    now: Time,
) -> Vec<Outcome> {
    let mut out = Vec::new();
    if job != x.job || !x.import_mark {
        out.push(Outcome::Discarded { id: l.id });
        return out;
    }
    if contains(&x.delivered, l.id) || contains(&x.exported, l.id) || is_held(&x.pending, l.id) {
        out.push(Outcome::Duplicate { id: l.id });
        return out;
    }
    match admit(l, t, &x.delivered, &x.exported, view) {
        Decision::Admitted => {
            // Recorded before the shell writes (criterion 10).
            x.delivered.push(l.id);
            out.push(Outcome::Delivered { id: l.id });
            release(x, lemmas, t, view, now, &mut out);
        }
        Decision::Rejected(Reason::UsedLemmaOrder) => {
            if (x.pending.len() as u64) < x.max_pending {
                x.pending.push(Held { id: l.id, since: now });
                out.push(Outcome::Held { id: l.id });
            } else {
                out.push(Outcome::Rejected { id: l.id, reason: Reason::UsedLemmaOrder });
            }
        }
        Decision::Rejected(reason) => out.push(Outcome::Rejected { id: l.id, reason }),
    }
    out
}

/// The Worker machine.
pub struct Worker;

impl Machine for Worker {
    type Config = Config;
    type State = State;
    type Input = Input;
    type Effect = Effect;

    fn init(cfg: &Config) -> State {
        State { config: *cfg, connected: false, running: None, heard: 0, beat: 0, seen: nothing_seen() }
    }

    fn step(s: State, i: Input) -> Step<State, Effect> {
        step(s, i)
    }
}
