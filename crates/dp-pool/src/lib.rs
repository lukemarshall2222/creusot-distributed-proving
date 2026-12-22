//! The Lemma_Pool (design C7, R3.6): the shell of the dp-core Lemma_Pool
//! machine. It keeps the pool items of the Sessions as it received them,
//! byte for byte (R3.2 criterion 5), forwards a Lemma to the registered
//! Jobs that may receive it (R3.1 criterion 11), and answers reads by
//! identifier.
//!
//! The Lemma_Pool is not trusted (R3.6 Trust). It does not verify the tag of
//! a Lemma message and does not know who its peers are: the Workers check
//! what it sends.
//!
//! [`Store`] is the Lemma_Pool without a network, [`Shell`] the one that an
//! environment runs.

use std::{collections::BTreeMap, io, time::Duration};

use dp_core::{
    forward::Registration,
    machine::Machine,
    pool::{self, Effect, Input, Judgement, Kind, Received, State, Why},
    trace::TlaAction,
};
use dp_formats::{
    cluster::{JobRegistration, Message},
    hash::{self, Hash},
    lemma, limits,
    provenance::LemmaMessage,
    sexp::{self, Sexp},
};
use dp_shell::{
    env::{Env, NetEvent, Peer},
    trace::TraceWriter,
};

/// The bounds of the Lemma_Pool.
pub type Config = pool::Config;

/// Working values for the bounds, used when nothing else is said; no
/// proposals for `<TBD-11>`, `<TBD-12>`, `<TBD-35>` and `<TBD-34>`.
pub const WORKING: Config = Config {
    max_items: 1024,
    max_lemma_bytes: 1 << 16,
    max_hint_bytes: 1 << 16,
    max_total_bytes: 1 << 30,
    max_jobs: 1 << 16,
};

/// The number that stands for a value in the machine: of the hash of its
/// kind and its bytes. Two values of a kind have two numbers unless a hash
/// collides in 64 bits, which a peer can bring about; the Lemma_Pool is not
/// trusted, and then mixes up what it stores of these two.
pub fn number(kind: &str, value: &[u8]) -> u64 {
    let digest = hash::sha256(&sexp::print(&Sexp::list([Sexp::atom(kind.as_bytes()), Sexp::atom(value)])));
    let mut first = [0; 8];
    first.copy_from_slice(&digest.0[..8]);
    u64::from_be_bytes(first)
}

/// What the machine is told of a Job registration message.
pub fn registration(r: &JobRegistration) -> Registration {
    let version = sexp::print(&Sexp::list([Sexp::atom(r.goal.as_bytes()), Sexp::atom(r.goal_hash.0)]));
    Registration {
        job: number("job", r.job_id.as_bytes()),
        session: number("session", r.session.as_bytes()),
        goal_version: number("goal-version", &version),
        base_task_hash: number("task", &r.base_task_hash.0),
        driver: number("driver", &r.driver_hash),
        pipeline: number("pipeline", &r.pipeline_hash),
        group: r.group.as_ref().map(|g| number("group", g.as_bytes())),
        import_mark: r.import,
    }
}

/// How many bytes a Lemma message takes of the total: its Lemma, its
/// Provenance_Record, its identifier and its tag.
pub fn stored_size(m: &LemmaMessage) -> u64 {
    (m.text.len() + m.record.len() + m.id.0.len() + m.tag.len()) as u64
}

/// What the machine is told of a Lemma that arrived. A Lemma that is larger
/// than `max_lemma_bytes` is not parsed (R3.6 criterion 3).
pub fn received(m: &LemmaMessage, max_lemma_bytes: u64) -> Received {
    let text_size = m.text.len() as u64;
    let mut r = Received {
        id: number("id", &m.id.0),
        kind: Kind::Lemma,
        job: 0,
        text_size,
        size: stored_size(m),
        parsed: false,
        id_matches: false,
        content: 0,
    };
    if text_size > max_lemma_bytes {
        return r;
    }
    let (Ok(term), Ok(record)) = (lemma::parse(&m.text, limits::LEMMA_TERM), m.provenance(limits::PROVENANCE_RECORD)) else {
        return r;
    };
    r.parsed = true;
    r.id_matches = m.computed_id() == m.id;
    r.job = number("job", record.job.as_bytes());
    // R3.6 criterion 6: the canonical printed form, the Dependency_Set and
    // the used Lemmas.
    let content = Sexp::list([
        Sexp::atom(term.print().as_bytes()),
        Sexp::list(record.deps.iter().map(|d| Sexp::atom(d.as_bytes()))),
        Sexp::list(record.used.iter().map(|u| Sexp::atom(u.0))),
    ]);
    r.content = number("content", &sexp::print(&content));
    r
}

/// What the Lemma_Pool did with one message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Handled {
    pub action: TlaAction,
    /// The input of the machine and its effects, for the trace.
    pub input: String,
    pub effects: String,
    /// Why a pool item was discarded: the log entry of the discard.
    pub discarded: Option<Why>,
    /// The messages to send, each to a connection.
    pub sends: Vec<(Peer, Message)>,
}

/// The Lemma_Pool without a network.
pub struct Store {
    state: Option<State>,
    /// The stored pool items as they were received, by the numbers of
    /// their Session and their identifier.
    items: BTreeMap<(u64, u64), LemmaMessage>,
    /// Where the messages for a registered Job go, and how its Worker names
    /// it.
    jobs: BTreeMap<u64, (Peer, String)>,
    /// How many messages were discarded.
    pub discards: u64,
}

impl Store {
    /// A Lemma_Pool that just started: it stores nothing (R3.6 criterion 8).
    pub fn new(config: &Config) -> Store {
        Store { state: Some(pool::Pool::init(config)), items: BTreeMap::new(), jobs: BTreeMap::new(), discards: 0 }
    }

    pub fn state(&self) -> &State {
        self.state.as_ref().expect("the state is present between steps")
    }

    /// The stored pool item of the Session with the identifier, as it was
    /// received.
    pub fn item(&self, session: &str, id: &Hash) -> Option<&LemmaMessage> {
        self.items.get(&(number("session", session.as_bytes()), number("id", &id.0)))
    }

    /// The stored pool items, as they were received.
    pub fn items(&self) -> impl Iterator<Item = &LemmaMessage> {
        self.items.values()
    }

    /// What must hold of a Lemma_Pool after every message, for the tests
    /// and the fuzz harness: the bounds of P3.6.1, and that the shell keeps
    /// the bytes of exactly the items of the machine and the connections
    /// of exactly its registered Jobs.
    pub fn check(&self) -> Result<(), String> {
        let s = self.state();
        let mut total = 0u64;
        for item in &s.items {
            let same = s.items.iter().filter(|i| i.session == item.session && i.goal_version == item.goal_version);
            if same.count() as u64 > s.config.max_items {
                return Err(format!("more than {} items of a Goal_Version of a Session", s.config.max_items));
            }
            let Some(m) = self.items.get(&(item.session, item.id)) else {
                return Err(format!("no bytes of the stored item {}", item.id));
            };
            if item.size != stored_size(m) || number("id", &m.id.0) != item.id {
                return Err(format!("other bytes than those of the stored item {}", item.id));
            }
            total += item.size;
        }
        if total != s.total || total > s.config.max_total_bytes {
            return Err(format!("{} bytes are counted, {total} stored, {} allowed", s.total, s.config.max_total_bytes));
        }
        for ((session, id), m) in &self.items {
            if !s.items.iter().any(|i| i.session == *session && i.id == *id) {
                return Err(format!("bytes of an item that is not stored: {}", m.id.to_hex()));
            }
            if m.text.len() as u64 > s.config.max_lemma_bytes {
                return Err(format!("a stored Lemma of {} bytes", m.text.len()));
            }
            if m.computed_id() != m.id || lemma::parse(&m.text, limits::LEMMA_TERM).is_err() || m.provenance(limits::PROVENANCE_RECORD).is_err() {
                return Err(format!("a stored item that criterion 5 discards: {}", m.id.to_hex()));
            }
        }
        if s.jobs.len() as u64 > s.config.max_jobs || s.ended.len() as u64 > s.config.max_jobs {
            return Err(format!("more than {} registrations or ended Sessions", s.config.max_jobs));
        }
        if s.jobs.len() != self.jobs.len() || s.jobs.iter().any(|j| !self.jobs.contains_key(&j.job)) {
            return Err("the connections are not those of the registered Jobs".into());
        }
        Ok(())
    }

    pub fn restart(&mut self) -> Handled {
        self.step(Input::Restart, 0, None)
    }

    /// One message of a connection. None for a message that is none for a
    /// Lemma_Pool.
    pub fn handle(&mut self, from: Peer, message: &Message) -> Option<Handled> {
        Some(match message {
            Message::PoolRegister(r) => self.step(Input::Register(registration(r)), from, Some(Context::Job(&r.job_id))),
            Message::PoolJobEnd { job_id } => self.step(Input::JobEnd { job: number("job", job_id.as_bytes()) }, from, None),
            Message::SessionEnd { session } => {
                self.step(Input::SessionEnd { session: number("session", session.as_bytes()) }, from, None)
            }
            Message::SessionDrop { session } => {
                self.step(Input::SessionDrop { session: number("session", session.as_bytes()) }, from, None)
            }
            Message::PoolLemma(m) => {
                let r = received(m, self.state().config.max_lemma_bytes);
                self.step(Input::Item(r), from, Some(Context::Lemma(m)))
            }
            Message::PoolRead { session, id } => self.step(
                Input::Read { session: number("session", session.as_bytes()), id: number("id", &id.0) },
                from,
                Some(Context::Read(id)),
            ),
            _ => return None,
        })
    }

    fn step(&mut self, input: Input, from: Peer, context: Option<Context>) -> Handled {
        let state = self.state.take().expect("the state is present between steps");
        let described = format!("{input:?}");
        let mut discarded = match &input {
            Input::Item(r) => match pool::judge(&state, r) {
                Judgement::Discard(why) => Some(why),
                Judgement::Store(_) => None,
            },
            _ => None,
        };
        let out = pool::step(state, input);
        self.state = Some(out.state);
        if out.action == TlaAction::Discard {
            self.discards += 1;
        } else {
            discarded = None;
        }
        let effects = format!("{:?}", out.effects);
        let mut sends = Vec::new();
        for effect in out.effects {
            match (effect, &context) {
                (Effect::Keep { session, id }, Some(Context::Lemma(m))) => {
                    self.items.insert((session, id), (*m).clone());
                }
                (Effect::Forward { to, .. }, Some(Context::Lemma(m))) => {
                    if let Some((peer, job_id)) = self.jobs.get(&to) {
                        sends.push((*peer, Message::PoolForward { job_id: job_id.clone(), lemma: (*m).clone() }));
                    }
                }
                (Effect::Registered { job }, Some(Context::Job(job_id))) => {
                    self.jobs.insert(job, (from, (*job_id).to_string()));
                }
                (Effect::Unregistered { job }, _) => {
                    self.jobs.remove(&job);
                }
                (Effect::ForgetSession { session }, _) => self.items.retain(|(s, _), _| *s != session),
                (Effect::ForgetAll, _) => {
                    self.items.clear();
                    self.jobs.clear();
                }
                (Effect::Reply { session, id, found }, Some(Context::Read(asked))) => {
                    let answer = match self.items.get(&(session, id)).filter(|_| found) {
                        Some(m) => Message::PoolFound(m.clone()),
                        None => Message::PoolMissing { id: **asked },
                    };
                    sends.push((from, answer));
                }
                // An effect without what it is about: the machine returns
                // none.
                (Effect::Keep { .. } | Effect::Forward { .. } | Effect::Registered { .. } | Effect::Reply { .. }, _) => {}
            }
        }
        Handled { action: out.action, input: described, effects, discarded, sends }
    }
}

/// What a step is about, besides its input.
enum Context<'a> {
    Job(&'a str),
    Lemma(&'a LemmaMessage),
    Read(&'a Hash),
}

/// How many steps a Lemma_Pool keeps in memory, when nothing else is said.
const KEPT_STEPS: usize = 1000;

/// The Lemma_Pool on a network. It sends what it forwards in the turn in
/// which it stored the item, which is within any bound `<TBD-43>`.
pub struct Shell<E: Env> {
    pub env: E,
    pub store: Store,
    trace: TraceWriter,
}

impl<E: Env> Shell<E> {
    pub fn new(env: E, config: &Config) -> Shell<E> {
        Shell::with_trace(env, config, TraceWriter::in_memory("pool", KEPT_STEPS))
    }

    /// A Lemma_Pool that writes its steps to `trace` (R1.5 criterion 10).
    pub fn with_trace(env: E, config: &Config, trace: TraceWriter) -> Shell<E> {
        Shell { env, store: Store::new(config), trace }
    }

    fn handle(&mut self, peer: Peer, id: u64, message: &Message) -> io::Result<()> {
        self.trace.received(&self.env, peer, id, message);
        let Some(handled) = self.store.handle(peer, message) else { return Ok(()) };
        if let Some(why) = handled.discarded {
            eprintln!("dp-pool: a pool item was discarded: {why:?}");
        } else if handled.action == TlaAction::Discard {
            eprintln!("dp-pool: a message was discarded: {}", handled.input);
        }
        let now = self.env.now();
        let recorded = match self.trace.enabled() {
            true => self.trace.record(&mut self.env, handled.action.name(), now, &handled.input, &handled.effects),
            false => Ok(()),
        };
        for (to, message) in &handled.sends {
            self.trace.send(&mut self.env, *to, message);
        }
        recorded
    }

    /// Handles what arrives within `wait`, and what is there after it.
    pub fn turn(&mut self, wait: Duration) -> io::Result<()> {
        let mut wait = wait;
        while let Some(event) = self.env.poll(wait) {
            wait = Duration::ZERO;
            if let NetEvent::Message(peer, id, message) = event {
                self.handle(peer, id, &message)?;
            }
        }
        let now = self.env.now();
        self.trace.end_turn(&mut self.env, now)
    }
}
