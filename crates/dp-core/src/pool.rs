//! The Lemma_Pool machine (design C7, R3.6): which pool items are stored,
//! which Jobs are registered, and to which Jobs a stored item is forwarded
//! (R3.1 criteria 11 to 13).
//!
//! The machine sees numbers and facts. The shell reads the bytes: it
//! checks the size before it parses anything, parses the item and its
//! Provenance_Record, recomputes the identifier, and keeps the bytes as
//! they came (R3.2 criterion 5). An item belongs to the Session and the
//! Goal_Version of the Job that exported it, as that Job registered; an
//! item of a Job that is not registered belongs to none and is discarded.
//!
//! Nothing here is trusted (R3.6 Trust): a Lemma_Pool that does anything
//! else costs time, and no label.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

use crate::{
    forward::{forward_ok, JobId, Registration},
    machine::{LogEntry, Machine, Step},
    trace::TlaAction,
};

/// The bounds of R3.6.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Config {
    /// The most pool items of one Goal_Version of one Session (`<TBD-11>`).
    pub max_items: u64,
    /// The most bytes of the printed form of a Lemma (`<TBD-12>`).
    pub max_lemma_bytes: u64,
    /// The most bytes of the printed form of an Instantiation_Hint
    /// (`<TBD-35>`).
    pub max_hint_bytes: u64,
    /// The most bytes of all stored items with their Provenance_Records
    /// (`<TBD-34>`).
    pub max_total_bytes: u64,
    /// The most registered Jobs, and the most ended Sessions that are
    /// remembered. No requirement names this bound; without it the
    /// registrations of a hostile Worker would fill the memory.
    pub max_jobs: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Kind {
    Lemma,
    Hint,
}

/// A stored pool item.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Item {
    /// The number of the identifier.
    pub id: u64,
    pub kind: Kind,
    pub session: u64,
    pub goal_version: u64,
    /// The Job that exported it.
    pub from: JobId,
    /// The number of the canonical printed form with the Dependency_Set
    /// and the used Lemmas (R3.6 criterion 6).
    pub content: u64,
    /// The bytes of the item with its Provenance_Record.
    pub size: u64,
}

/// A pool item that arrived, with the facts that the shell computed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Received {
    pub id: u64,
    pub kind: Kind,
    /// The Job that the Provenance_Record names as the source; anything
    /// when the record was not read.
    pub job: JobId,
    /// The bytes of the printed form.
    pub text_size: u64,
    /// The bytes of the item with its Provenance_Record.
    pub size: u64,
    /// The item and its Provenance_Record parse (R7.10). The shell does
    /// not parse an item whose printed form is over the limit.
    pub parsed: bool,
    /// The identifier is the hash of the received bytes.
    pub id_matches: bool,
    pub content: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct State {
    pub config: Config,
    /// The registered Jobs, in the order of their registration.
    pub jobs: Vec<Registration>,
    /// The stored items, in the order of their arrival.
    pub items: Vec<Item>,
    /// The sum of the sizes of the stored items.
    pub total: u64,
    /// The Sessions that were deleted since the last restart, the oldest
    /// first.
    pub ended: Vec<u64>,
}

/// Why a pool item is not stored (R3.6 criteria 2 to 6), in the order in
/// which the checks are made.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Why {
    /// The printed form is over the limit of its kind; nothing was parsed.
    TooLarge,
    /// The item or its record does not parse, or the identifier is not the
    /// hash.
    Malformed,
    /// The source Job is not registered.
    Unregistered,
    /// An item of the Session and Goal_Version has the same content.
    Duplicate,
    /// The Goal_Version of the Session has its quota of items.
    Full,
    /// The total size would be over the limit.
    TotalFull,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Judgement {
    /// The item is stored as an item of the Job with this registration.
    Store(Registration),
    Discard(Why),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Input {
    Item(Received),
    /// A Job registration message (R3.1 criterion 12).
    Register(Registration),
    /// A Job-end message (R3.1 criterion 13).
    JobEnd { job: JobId },
    /// From the Front_End (R3.6 criterion 7).
    SessionEnd { session: u64 },
    /// From the Coordinator (R1.6 criterion 16).
    SessionDrop { session: u64 },
    /// A Front_End asks for an item by its identifier.
    Read { session: u64, id: u64 },
    Restart,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Effect {
    /// Keep the bytes of the item that arrived.
    Keep { session: u64, id: u64 },
    /// Send the item, as it was received, to the Worker of the Job.
    Forward { session: u64, id: u64, to: JobId },
    /// Messages for the Job go to the connection of this registration.
    Registered { job: JobId },
    Unregistered { job: JobId },
    /// Drop the bytes of every item of the Session.
    ForgetSession { session: u64 },
    ForgetAll,
    /// Answer a read: the bytes of the item, or that there is none.
    Reply { session: u64, id: u64, found: bool },
}

/// The position of the registration of a Job.
#[ensures(match result {
    Some(k) => k@ < jobs@.len() && jobs[k@].job == job,
    None => forall<i> 0 <= i && i < jobs@.len() ==> jobs[i].job != job,
})]
pub fn registered(jobs: &Vec<Registration>, job: JobId) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> jobs[i].job != job)]
    while k < jobs.len() {
        if jobs[k].job == job {
            return Some(k);
        }
        k += 1;
    }
    None
}

#[ensures(result == exists<i> 0 <= i && i < list@.len() && list[i] == x)]
fn has(list: &Vec<u64>, x: u64) -> bool {
    let mut k = 0;
    #[invariant(k@ <= list@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> list[i] != x)]
    while k < list.len() {
        if list[k] == x {
            return true;
        }
        k += 1;
    }
    false
}

/// How many items the Goal_Version of the Session has, and whether one of
/// them has the content.
#[ensures(result.0@ <= items@.len())]
pub fn quota(items: &Vec<Item>, session: u64, goal_version: u64, content: u64) -> (u64, bool) {
    let mut count = 0u64;
    let mut same = false;
    let mut k = 0;
    #[invariant(k@ <= items@.len())]
    #[invariant(count@ <= k@)]
    while k < items.len() {
        let item = items[k];
        if item.session == session && item.goal_version == goal_version {
            count += 1;
            if item.content == content {
                same = true;
            }
        }
        k += 1;
    }
    (count, same)
}

/// Whether a pool item that arrived is stored (R3.6 criteria 2 to 6). The
/// size comes first, so that the shell parses nothing that is too large.
#[ensures(match result {
    Judgement::Store(a) => a.job == r.job && r.parsed && r.id_matches
        && r.size@ <= s.config.max_total_bytes@ && s.total@ <= s.config.max_total_bytes@ - r.size@,
    Judgement::Discard(_) => true,
})]
pub fn judge(s: &State, r: &Received) -> Judgement {
    let limit = match r.kind {
        Kind::Lemma => s.config.max_lemma_bytes,
        Kind::Hint => s.config.max_hint_bytes,
    };
    if r.text_size > limit {
        return Judgement::Discard(Why::TooLarge);
    }
    if !r.parsed || !r.id_matches {
        return Judgement::Discard(Why::Malformed);
    }
    let a = match registered(&s.jobs, r.job) {
        None => return Judgement::Discard(Why::Unregistered),
        Some(k) => s.jobs[k],
    };
    let (count, same) = quota(&s.items, a.session, a.goal_version, r.content);
    if same {
        return Judgement::Discard(Why::Duplicate);
    }
    if count >= s.config.max_items {
        return Judgement::Discard(Why::Full);
    }
    if r.size > s.config.max_total_bytes || s.total > s.config.max_total_bytes - r.size {
        return Judgement::Discard(Why::TotalFull);
    }
    Judgement::Store(a)
}

/// Stores a pool item, or discards it and leaves the pool as it is
/// (P3.6.3). Returns the registration of the source Job of a stored item.
#[ensures(match result {
    Some(a) => (^s).items@.len() == s.items@.len() + 1
        && (^s).items[s.items@.len()].id == r.id
        && (^s).items[s.items@.len()].session == a.session
        && (^s).total@ == s.total@ + r.size@
        && (^s).jobs == s.jobs && (^s).config == s.config && (^s).ended == s.ended
        && (forall<i> 0 <= i && i < s.items@.len() ==> (^s).items[i] == s.items[i]),
    None => ^s == *s,
})]
pub fn insert(s: &mut State, r: &Received) -> Option<Registration> {
    match judge(s, r) {
        Judgement::Discard(_) => None,
        Judgement::Store(a) => {
            s.items.push(Item {
                id: r.id,
                kind: r.kind,
                session: a.session,
                goal_version: a.goal_version,
                from: a.job,
                content: r.content,
                size: r.size,
            });
            s.total = s.total + r.size;
            Some(a)
        }
    }
}

/// The sum, or the largest number when the sum is larger.
#[ensures(result@ <= a@ + b@)]
fn add(a: u64, b: u64) -> u64 {
    if a > u64::MAX - b {
        u64::MAX
    } else {
        a + b
    }
}

/// Deletes every item and every registration of a Session (R3.6 criterion
/// 7) and remembers that the Session ended. Returns the Jobs whose
/// registrations are gone.
#[ensures(forall<i> 0 <= i && i < (^s).items@.len() ==> (^s).items[i].session != session)]
#[ensures(forall<i> 0 <= i && i < (^s).jobs@.len() ==> (^s).jobs[i].session != session)]
#[ensures((^s).items@.len() <= s.items@.len() && (^s).jobs@.len() <= s.jobs@.len())]
#[ensures((^s).config == s.config)]
pub fn delete_session(s: &mut State, session: u64) -> Vec<JobId> {
    let items = core::mem::replace(&mut s.items, Vec::new());
    let mut total = 0u64;
    let mut k = 0;
    #[invariant(k@ <= items@.len())]
    #[invariant(s.items@.len() <= k@)]
    #[invariant(forall<i> 0 <= i && i < s.items@.len() ==> s.items[i].session != session)]
    while k < items.len() {
        let item = items[k];
        if item.session != session {
            total = add(total, item.size);
            s.items.push(item);
        }
        k += 1;
    }
    s.total = total;

    let jobs = core::mem::replace(&mut s.jobs, Vec::new());
    let mut gone = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(s.jobs@.len() <= k@)]
    #[invariant(forall<i> 0 <= i && i < s.jobs@.len() ==> s.jobs[i].session != session)]
    while k < jobs.len() {
        let job = jobs[k];
        if job.session != session {
            s.jobs.push(job);
        } else {
            gone.push(job.job);
        }
        k += 1;
    }

    if !has(&s.ended, session) {
        // The oldest goes when the list is full.
        let ended = core::mem::replace(&mut s.ended, Vec::new());
        let full = ended.len() as u64 >= s.config.max_jobs;
        let mut k = if full && ended.len() > 0 { 1 } else { 0 };
        #[invariant(k@ <= ended@.len())]
        while k < ended.len() {
            s.ended.push(ended[k]);
            k += 1;
        }
        if s.config.max_jobs > 0 {
            s.ended.push(session);
        }
    }
    gone
}

/// The Lemma_Pool after a restart: nothing is stored and no Job is
/// registered (R3.6 criterion 8, OQ-N15).
#[ensures(result.items@.len() == 0 && result.jobs@.len() == 0 && result.ended@.len() == 0)]
#[ensures(result.total@ == 0 && result.config == *config)]
pub fn restart(config: &Config) -> State {
    State { config: *config, jobs: Vec::new(), items: Vec::new(), total: 0, ended: Vec::new() }
}

/// The registered Jobs that an item of the Job with registration `a` is
/// forwarded to (R3.1 criterion 11), as effects. A Lemma only: the rule
/// for Instantiation_Hints (R4.4 criterion 6) comes with the hints.
#[ensures(forall<i> 0 <= i && i < result@.len() ==> match result[i] {
    Effect::Forward { session, id: sent, to } => session == a.session && sent == id
        && exists<k> 0 <= k && k < s.jobs@.len() && s.jobs[k].job == to
            && crate::forward::same_goal_scope(*a, s.jobs[k]),
    _ => false,
})]
pub fn forwards(s: &State, a: &Registration, id: u64) -> Vec<Effect> {
    let mut effects = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= s.jobs@.len())]
    #[invariant(forall<i> 0 <= i && i < effects@.len() ==> match effects[i] {
        Effect::Forward { session, id: sent, to } => session == a.session && sent == id
            && exists<j> 0 <= j && j < s.jobs@.len() && s.jobs[j].job == to
                && crate::forward::same_goal_scope(*a, s.jobs[j]),
        _ => false,
    })]
    while k < s.jobs.len() {
        let b = s.jobs[k];
        if forward_ok(a, &b) {
            effects.push(Effect::Forward { session: a.session, id, to: b.job });
        }
        k += 1;
    }
    effects
}

/// Whether the pool has an item of the Session with the identifier.
#[ensures(result == exists<i> 0 <= i && i < s.items@.len()
    && s.items[i].session == session && s.items[i].id == id)]
pub fn stored(s: &State, session: u64, id: u64) -> bool {
    let mut k = 0;
    #[invariant(k@ <= s.items@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !(s.items[i].session == session && s.items[i].id == id))]
    while k < s.items.len() {
        if s.items[k].session == session && s.items[k].id == id {
            return true;
        }
        k += 1;
    }
    false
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

/// A Job registration message: the Job is registered, unless its Session
/// ended, the registrations are full, or the Job is registered with
/// other facts. The same registration again changes nothing, and says
/// again where the Job's messages go: a Worker registers its Jobs again
/// when its connection is back (R3.1 criterion 12).
#[ensures(!result ==> ^s == *s)]
#[ensures((^s).items == s.items && (^s).total == s.total && (^s).config == s.config && (^s).ended == s.ended)]
pub fn register(s: &mut State, job: Registration) -> bool {
    match registered(&s.jobs, job.job) {
        Some(k) => s.jobs[k] == job,
        None => {
            if has(&s.ended, job.session) || s.jobs.len() as u64 >= s.config.max_jobs {
                return false;
            }
            s.jobs.push(job);
            true
        }
    }
}

/// A Job-end message: the registration of the Job is gone. Returns
/// whether there was one.
#[ensures(!result ==> ^s == *s)]
#[ensures((^s).items == s.items && (^s).total == s.total && (^s).config == s.config && (^s).ended == s.ended)]
#[ensures((^s).jobs@.len() <= s.jobs@.len())]
pub fn job_end(s: &mut State, job: JobId) -> bool {
    let at = match registered(&s.jobs, job) {
        None => return false,
        Some(at) => at,
    };
    let jobs = core::mem::replace(&mut s.jobs, Vec::new());
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(s.jobs@.len() <= k@)]
    while k < jobs.len() {
        if k != at {
            s.jobs.push(jobs[k]);
        }
        k += 1;
    }
    true
}

/// One step of the Lemma_Pool.
// A step that is a discard changes nothing (P3.6.3).
#[ensures(result.action == TlaAction::Discard ==> result.state == state && result.effects@.len() == 0)]
#[ensures(match input {
    Input::Restart => result.state.items@.len() == 0 && result.state.jobs@.len() == 0,
    Input::Read { .. } => result.state == state,
    _ => true,
})]
pub fn step(state: State, input: Input) -> Step<State, Effect> {
    let mut s = state;
    match input {
        Input::Item(r) => match insert(&mut s, &r) {
            None => discard(s),
            Some(a) => {
                let mut effects = Vec::new();
                effects.push(Effect::Keep { session: a.session, id: r.id });
                match r.kind {
                    Kind::Lemma => {
                        let sent = forwards(&s, &a, r.id);
                        let mut k = 0;
                        #[invariant(k@ <= sent@.len())]
                        while k < sent.len() {
                            effects.push(sent[k]);
                            k += 1;
                        }
                    }
                    Kind::Hint => {}
                }
                done(s, effects, TlaAction::PoolStore)
            }
        },
        Input::Register(job) => {
            if !register(&mut s, job) {
                return discard(s);
            }
            let mut effects = Vec::new();
            effects.push(Effect::Registered { job: job.job });
            done(s, effects, TlaAction::PoolRegister)
        }
        Input::JobEnd { job } => {
            if !job_end(&mut s, job) {
                return discard(s);
            }
            let mut effects = Vec::new();
            effects.push(Effect::Unregistered { job });
            done(s, effects, TlaAction::PoolJobEnd)
        }
        Input::SessionEnd { session } | Input::SessionDrop { session } => {
            let gone = delete_session(&mut s, session);
            let mut effects = Vec::new();
            let mut k = 0;
            #[invariant(k@ <= gone@.len())]
            while k < gone.len() {
                effects.push(Effect::Unregistered { job: gone[k] });
                k += 1;
            }
            effects.push(Effect::ForgetSession { session });
            done(s, effects, TlaAction::PoolSessionEnd)
        }
        Input::Read { session, id } => {
            let found = stored(&s, session, id);
            let mut effects = Vec::new();
            effects.push(Effect::Reply { session, id, found });
            done(s, effects, TlaAction::PoolRead)
        }
        Input::Restart => {
            let config = s.config;
            let mut effects = Vec::new();
            effects.push(Effect::ForgetAll);
            done(restart(&config), effects, TlaAction::PoolRestart)
        }
    }
}

/// The Lemma_Pool machine.
pub struct Pool;

impl Machine for Pool {
    type Config = Config;
    type State = State;
    type Input = Input;
    type Effect = Effect;

    fn init(cfg: &Config) -> State {
        restart(cfg)
    }

    fn step(s: State, i: Input) -> Step<State, Effect> {
        step(s, i)
    }
}
