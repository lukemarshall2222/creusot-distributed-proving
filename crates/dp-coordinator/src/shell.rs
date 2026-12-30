//! The Coordinator's shell (design C5): it turns what arrives into inputs of
//! the dp-core Coordinator machine and carries out the effects. It decides
//! nothing, and it never looks inside a Result.
//!
//! The facts that it establishes for the machine are those of the operator's
//! keys (R1.7): that a Worker's hello answers the challenge of its connection
//! under the credential that the Worker registry lists, that a command is
//! signed with the operator command key, and that a registry or a revocation
//! is signed with the operator signing key. Nobody has to believe it: the
//! Front_End checks every signature again.
//!
//! The Printed_Goals are stored by Task_Hash, each once, for as long as a Job
//! that is held names it. The hash is computed here from the bytes that
//! arrived.

use std::{
    collections::{BTreeMap, BTreeSet},
    io,
    path::PathBuf,
    time::Duration,
};

use dp_core::{
    coord::{self, Config, Effect, Entry, Failure, Input, JobId, Listed, Offer, State, WorkerId},
    machine::Machine,
    verdict::{registry_in_use, HeldRegistry},
};
use dp_formats::{
    cluster::{Job, Message, Operation, Revocation, SignedRegistry, TaskBlob, WorkerHello},
    hash::Hash,
    sexp::{self, Sexp},
    status::StatusReport,
};
use dp_shell::{
    env::{Env, NetEvent, Peer},
    trace::TraceWriter,
};
pub use ed25519_dalek::{SigningKey, VerifyingKey};

use crate::status::{self, core_hash, Names};

/// What the operator gives the Coordinator.
#[derive(Clone, Debug, Default)]
pub struct Operator {
    /// The verification key of the operator signing key, which signs the
    /// registry and the revocations. Without it neither is taken.
    pub signing: Option<VerifyingKey>,
    /// The verification key of the operator command key, which signs the
    /// other commands. Without it no command is taken.
    pub command: Option<VerifyingKey>,
    /// The Worker registry. Without one no Worker is taken.
    pub registry: Option<SignedRegistry>,
}

/// How long a connection may stay without a first message, in
/// microseconds, before the Coordinator closes it. A working value, not a
/// proposal for an open parameter.
pub const FIRST_MESSAGE_WAIT: u64 = 30_000_000;

pub struct Shell<E: Env> {
    pub env: E,
    state: Option<State>,
    provers: BTreeMap<String, u64>,
    /// Job identifiers by Front_End connection and the Job's name.
    ids: BTreeMap<(Peer, String), JobId>,
    /// The Jobs that the machine holds.
    jobs: BTreeMap<JobId, (Peer, Job)>,
    next_job: JobId,
    last_tick: u64,
    tick_period: u64,
    trace: TraceWriter,
    operator: Operator,
    /// The credentials that were registered or drained, with their Worker
    /// identities. The machine knows each by its place here.
    credentials: Vec<(String, [u8; 32])>,
    /// What a Worker's hello has to sign, by connection.
    challenges: BTreeMap<Peer, Hash>,
    /// The connections that have sent nothing yet, each with the time at
    /// which it was made. One that stays so for [`FIRST_MESSAGE_WAIT`] is
    /// closed: the listener keeps a bounded number of connections open,
    /// and peers that say nothing must not hold them.
    silent: BTreeMap<Peer, u64>,
    first_message_wait: u64,
    /// The Printed_Goals by Task_Hash, each with the Front_Ends that sent it.
    blobs: BTreeMap<Hash, (TaskBlob, BTreeSet<Peer>)>,
    /// The Workers that wait for a Printed_Goal that is not here.
    wanted: BTreeMap<Hash, BTreeSet<Peer>>,
    /// The revocations that were taken, as signed, for Front_Ends that
    /// connect later.
    revocations: Vec<Revocation>,
    /// Where the registry, the revocations, the last serial number and the
    /// incarnation are kept across restarts.
    state_file: Option<PathBuf>,
}

/// What a Coordinator keeps across restarts (R1.7): without it, a restart
/// would let a revoked Worker join again and an old operator command be
/// sent again.
struct Durable {
    incarnation: u64,
    serial: u64,
    revocations: Vec<Revocation>,
    /// The Workers that the operator drained.
    drained: Vec<String>,
    /// The newest registry that the Coordinator had.
    registry: Option<SignedRegistry>,
}

impl Durable {
    fn encode(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([
            Sexp::atom("coordinator-state"),
            Sexp::atom(self.incarnation.to_string()),
            Sexp::atom(self.serial.to_string()),
            Sexp::list(self.revocations.iter().map(|r| Sexp::List(r.encode()))),
            Sexp::list(self.drained.iter().map(Sexp::atom)),
            Sexp::list(self.registry.iter().map(|r| Sexp::List(r.encode()))),
        ]))
    }

    fn decode(bytes: &[u8]) -> Option<Durable> {
        let parsed = sexp::parse(bytes, dp_formats::limits::LOCAL_STATE).ok()?;
        let [tag, incarnation, serial, revocations, drained, registry] = parsed.as_list()? else { return None };
        if tag.as_str() != Some("coordinator-state") {
            return None;
        }
        Some(Durable {
            incarnation: incarnation.as_str()?.parse().ok()?,
            serial: serial.as_str()?.parse().ok()?,
            revocations: revocations
                .as_list()?
                .iter()
                .map(|r| Revocation::decode(r.as_list()?).ok())
                .collect::<Option<_>>()?,
            drained: drained.as_list()?.iter().map(|w| w.as_str().map(str::to_string)).collect::<Option<_>>()?,
            registry: match registry.as_list()? {
                [] => None,
                [r] => Some(SignedRegistry::decode(r.as_list()?).ok()?),
                _ => return None,
            },
        })
    }
}

/// Of two registries that the operator signed, the one that is in use.
fn newer(held: Option<SignedRegistry>, arrived: Option<SignedRegistry>) -> Option<SignedRegistry> {
    let mut all: Vec<SignedRegistry> = held.into_iter().chain(arrived).collect();
    let versions: Vec<HeldRegistry> =
        all.iter().map(|r| HeldRegistry { version: r.registry.version, signed: true }).collect();
    registry_in_use(&versions).map(|k| all.swap_remove(k))
}

struct NamesOf<'a> {
    credentials: &'a [(String, [u8; 32])],
    provers: &'a BTreeMap<String, u64>,
    jobs: &'a BTreeMap<JobId, (Peer, Job)>,
}

impl Names for NamesOf<'_> {
    fn worker(&self, worker: WorkerId) -> String {
        self.credentials.get(worker as usize).map(|(name, _)| name.clone()).unwrap_or_default()
    }

    fn prover(&self, prover: u64) -> String {
        self.provers.iter().find(|(_, v)| **v == prover).map_or_else(|| prover.to_string(), |(name, _)| name.clone())
    }

    fn job(&self, job: JobId) -> Option<&Job> {
        self.jobs.get(&job).map(|(_, job)| job)
    }
}

/// The number of a credential that has none: the machine looks at it only to
/// refuse it.
const NOBODY: WorkerId = WorkerId::MAX;

impl<E: Env> Shell<E> {
    /// A Coordinator without a state file: it forgets its revocations and
    /// drains when it stops.
    pub fn new(env: E, config: Config, trace: TraceWriter, operator: Operator) -> io::Result<Shell<E>> {
        Shell::with_state(env, config, trace, operator, None)
    }

    /// A Coordinator that keeps its registry, its revocations and drains, its
    /// last serial number and its incarnation in `state_file`. A file that
    /// cannot be read as such a state stops the start: starting empty would
    /// forget revocations. So does a registry that the operator did not sign.
    pub fn with_state(
        mut env: E,
        mut config: Config,
        trace: TraceWriter,
        mut operator: Operator,
        state_file: Option<PathBuf>,
    ) -> io::Result<Shell<E>> {
        let signing = operator.signing;
        let signed = |r: &SignedRegistry| signing.as_ref().is_some_and(|key| r.verifies(key));
        if operator.registry.as_ref().is_some_and(|r| !signed(r)) {
            return Err(io::Error::other("the Worker registry is not signed by the operator signing key"));
        }
        let mut durable = Durable {
            incarnation: config.incarnation,
            serial: config.serial,
            revocations: Vec::new(),
            drained: Vec::new(),
            registry: None,
        };
        if let Some(path) = &state_file {
            match env.read_file(path) {
                Ok(bytes) => {
                    durable = Durable::decode(&bytes)
                        .ok_or_else(|| io::Error::other(format!("{}: not a Coordinator state", path.display())))?;
                }
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(e),
            }
            // Only what the operator signed counts, as when it arrived.
            durable.revocations.retain(|r| signing.as_ref().is_some_and(|key| r.verifies(key)));
            durable.registry = durable.registry.filter(signed);
            durable.incarnation += 1;
        }
        operator.registry = newer(operator.registry.take(), durable.registry.take());
        durable.registry = operator.registry.clone();
        if let Some(path) = &state_file {
            env.write_file(path, &durable.encode())?;
        }
        config.serial = config.serial.max(durable.serial);
        config.incarnation = durable.incarnation;
        let mut shell = Shell {
            state: None,
            env,
            provers: BTreeMap::new(),
            ids: BTreeMap::new(),
            jobs: BTreeMap::new(),
            next_job: 0,
            last_tick: 0,
            // Often enough to see a silence or a due heartbeat in time.
            tick_period: (config.beat_period.min(config.silence_limit).min(config.front_end_silence) / 4).max(1),
            trace,
            operator,
            credentials: Vec::new(),
            challenges: BTreeMap::new(),
            silent: BTreeMap::new(),
            first_message_wait: FIRST_MESSAGE_WAIT,
            blobs: BTreeMap::new(),
            wanted: BTreeMap::new(),
            revocations: durable.revocations,
            state_file,
        };
        let listed = shell.listed(&durable.drained);
        config.registry.extend(
            listed.iter().map(|l| Entry { worker: l.worker, drained: l.drained, revoked: l.revoked }),
        );
        shell.state = Some(coord::Coordinator::init(&config));
        Ok(shell)
    }

    pub fn incarnation(&self) -> u64 {
        self.state().config.incarnation
    }

    /// The number of a credential.
    fn intern(&mut self, worker: &str, key: [u8; 32]) -> WorkerId {
        let credential = (worker.to_string(), key);
        let at = self.credentials.iter().position(|c| *c == credential).unwrap_or_else(|| {
            self.credentials.push(credential);
            self.credentials.len() - 1
        });
        at as WorkerId
    }

    /// The credentials that the registry in use lists, for the machine.
    /// `drained`: the identities that are drained.
    fn listed(&mut self, drained: &[String]) -> Vec<Listed> {
        let workers = self.operator.registry.as_ref().map(|r| r.registry.workers.clone()).unwrap_or_default();
        workers
            .into_iter()
            .map(|(name, key)| Listed {
                worker: self.intern(&name, key),
                revoked: self.revocations.iter().any(|r| r.worker == name && r.key == key),
                drained: drained.contains(&name),
            })
            .collect()
    }

    /// The number of the credential that the registry in use lists for the
    /// identity.
    fn registered(&mut self, worker: &str) -> Option<WorkerId> {
        let key = self.operator.registry.as_ref()?.registry.credential(worker)?;
        Some(self.intern(worker, key))
    }

    fn drained(&self) -> Vec<String> {
        self.state().registry.iter().filter(|e| e.drained).map(|e| self.name(e.worker)).collect()
    }

    fn persist(&mut self) -> io::Result<()> {
        let Some(path) = &self.state_file else { return Ok(()) };
        let durable = Durable {
            incarnation: self.incarnation(),
            serial: self.state().serial,
            revocations: self.revocations.clone(),
            drained: self.drained(),
            registry: self.operator.registry.clone(),
        };
        let path = path.clone();
        self.env.write_file(&path, &durable.encode())
    }

    fn names(&self) -> NamesOf<'_> {
        NamesOf { credentials: &self.credentials, provers: &self.provers, jobs: &self.jobs }
    }

    fn name(&self, worker: WorkerId) -> String {
        self.names().worker(worker)
    }

    /// Why a Job failed: the reason of each assignment (R1.6 criterion 3).
    fn reasons(&self, failed: &[coord::Attempt]) -> String {
        let reason = |f| match f {
            Failure::HeartbeatTimeout => "heartbeat timeout",
            Failure::Reconnected => "Worker reconnect",
            Failure::Disconnected => "connection closed",
            Failure::Revoked => "credential revocation",
            Failure::Removed => "removed by the operator",
            Failure::NotRun => "not run",
        };
        let each: Vec<String> = failed.iter().map(|a| format!("{}: {}", self.name(a.worker), reason(a.reason))).collect();
        each.join(", ")
    }

    /// The status report (R1.7 criteria 8 and 9), from the machine's state.
    pub fn status(&self) -> StatusReport {
        status::report(self.state(), self.registry_version(), &self.names())
    }

    /// The version of the Worker registry in use.
    pub fn registry_version(&self) -> Option<u64> {
        self.operator.registry.as_ref().map(|r| r.registry.version)
    }

    pub fn state(&self) -> &State {
        self.state.as_ref().expect("the state is present between steps")
    }

    fn prover(&mut self, name: &str) -> u64 {
        let next = self.provers.len() as u64;
        *self.provers.entry(name.to_string()).or_insert(next)
    }

    /// The Job with the name `job_id` among those that the Worker `peer` runs
    /// or was told to stop.
    fn given(&self, peer: Peer, job_id: &str) -> Option<JobId> {
        let worker = self.state().workers.iter().find(|w| w.peer == peer)?;
        let given = worker.busy.iter().map(|job| job.id).chain(worker.stopping.iter().map(|s| s.job));
        given.into_iter().find(|id| self.jobs.get(id).is_some_and(|(_, job)| job.job_id == job_id))
    }

    /// The connection is gone, and with it what was kept for it.
    fn peer_gone(&mut self, peer: Peer) {
        self.challenges.remove(&peer);
        self.silent.remove(&peer);
        self.blobs.retain(|_, (_, owners)| {
            owners.remove(&peer);
            !owners.is_empty()
        });
        self.wanted.retain(|_, workers| {
            workers.remove(&peer);
            !workers.is_empty()
        });
    }

    /// The Job is not held any more. Its Printed_Goal goes with the last Job
    /// that names it.
    fn forget(&mut self, job: JobId) {
        if let Some((front_end, job)) = self.jobs.remove(&job) {
            self.ids.remove(&(front_end, job.job_id));
            if !self.jobs.values().any(|(_, other)| other.task_hash == job.task_hash) {
                self.blobs.remove(&job.task_hash);
                self.wanted.remove(&job.task_hash);
            }
        }
    }

    /// A Front_End sent a Printed_Goal: it is stored, and goes to the
    /// Workers that wait for it.
    fn blob_arrived(&mut self, peer: Peer, blob: &TaskBlob) {
        if !self.state().front_ends.iter().any(|f| f.peer == peer) {
            return;
        }
        let hash = blob.task_hash();
        for worker in self.wanted.remove(&hash).unwrap_or_default() {
            self.trace.send(&mut self.env, worker, &Message::Blob(blob.clone()));
        }
        self.blobs.entry(hash).or_insert_with(|| (blob.clone(), BTreeSet::new())).1.insert(peer);
    }

    /// A Worker needs a Printed_Goal. One that is not here is asked for at
    /// the Front_Ends whose Jobs name it.
    fn blob_requested(&mut self, peer: Peer, wanted: Hash) {
        if !self.state().workers.iter().any(|w| w.peer == peer) {
            return;
        }
        if let Some((blob, _)) = self.blobs.get(&wanted) {
            self.trace.send(&mut self.env, peer, &Message::Blob(blob.clone()));
            return;
        }
        let owners: BTreeSet<Peer> =
            self.jobs.values().filter(|(_, job)| job.task_hash == wanted).map(|(front_end, _)| *front_end).collect();
        if owners.is_empty() {
            return;
        }
        self.wanted.entry(wanted).or_default().insert(peer);
        for front_end in owners {
            self.trace.send(&mut self.env, front_end, &Message::BlobRequest { task_hash: wanted });
        }
    }

    /// `refusal`: why an operator command is refused, if it is.
    fn step(&mut self, input: Input, message: Option<&Message>, refusal: &str) -> io::Result<()> {
        let state = self.state.take().expect("the state is present between steps");
        let described = self.trace.enabled().then(|| format!("{input:?}"));
        let out = coord::step(state, input);
        // What the effects send goes into the record of the step.
        if let Some(described) = described {
            let now = self.env.now();
            self.trace.record(&mut self.env, out.action.name(), now, &described, &format!("{:?}", out.effects))?;
        }
        self.state = Some(out.state);
        for effect in out.effects {
            match effect {
                // Whoever joined learns which start of the Coordinator this is.
                // A Front_End also gets the registry and the revocations so
                // far, and so does a Worker, which admits Lemmas only from
                // Workers of the registry (R3.4).
                Effect::Welcome { peer, incarnation } => {
                    self.trace.send(&mut self.env, peer, &Message::Welcome { incarnation });
                    {
                        if let Some(registry) = &self.operator.registry {
                            self.trace.send(&mut self.env, peer, &Message::Registry(registry.clone()));
                        }
                        for revocation in &self.revocations {
                            self.trace.send(&mut self.env, peer, &Message::Revocation(revocation.clone()));
                        }
                    }
                }
                Effect::Assign { worker, job, local_micros, velocity } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        let msg = Message::Assign { job: job.clone(), local_micros, velocity };
                        self.trace.send(&mut self.env, worker, &msg);
                    }
                }
                Effect::CancelAt { worker, job } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        self.trace.send(&mut self.env, worker, &Message::Cancel { job_id: job.job_id.clone() });
                    }
                }
                Effect::CancelReported { worker } => {
                    if let Some(Message::Running { job_id }) = message {
                        self.trace.send(&mut self.env, worker, &Message::Cancel { job_id: job_id.clone() });
                    }
                }
                // The Result that just arrived, unchanged.
                Effect::Forward { front_end, .. } => {
                    if let Some(message) = message {
                        self.trace.send(&mut self.env, front_end, message);
                    }
                }
                Effect::Fail { front_end, job, failed } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        let msg = Message::Failed { job_id: job.job_id.clone(), reason: self.reasons(&failed) };
                        self.trace.send(&mut self.env, front_end, &msg);
                    }
                }
                Effect::NoEligible { front_end, job } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        self.trace.send(&mut self.env, front_end, &Message::NoEligibleWorker { job_id: job.job_id.clone() });
                    }
                }
                Effect::Cancelled { front_end, job } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        self.trace.send(&mut self.env, front_end, &Message::Cancelled { job_id: job.job_id.clone() });
                    }
                }
                Effect::Beat { peer } => self.trace.send(&mut self.env, peer, &Message::Heartbeat),
                Effect::Drop { peer } => {
                    self.peer_gone(peer);
                    self.env.close(peer);
                }
                Effect::Forget { job, .. } => self.forget(job),
                Effect::OperatorReply { peer, taken, .. } => {
                    // A revocation that was taken is kept, as signed.
                    if let (true, Some(Message::Revocation(revocation))) = (taken, message) {
                        if !self.revocations.contains(revocation) {
                            self.revocations.push(revocation.clone());
                        }
                        // The Workers hear of it as the Front_Ends do.
                        for worker in self.state().workers.iter().map(|w| w.peer).collect::<Vec<_>>() {
                            self.trace.send(&mut self.env, worker, &Message::Revocation(revocation.clone()));
                        }
                    }
                    // The command is on disk before the operator hears
                    // that it was taken.
                    if taken {
                        self.persist()?;
                    }
                    let reason = if taken { String::new() } else { refusal.to_string() };
                    self.trace.send(&mut self.env, peer, &Message::OperatorResult { taken, reason });
                }
                Effect::Announce { front_end } => {
                    if let Some(Message::Revocation(revocation)) = message {
                        self.trace.send(&mut self.env, front_end, &Message::Revocation(revocation.clone()));
                    }
                }
                Effect::Report { peer } => {
                    let report = self.status();
                    self.trace.send(&mut self.env, peer, &Message::Status(report));
                }
            }
        }
        Ok(())
    }

    fn worker_hello(&mut self, now: u64, peer: Peer, msg: u64, hello: &WorkerHello) -> Input {
        // The connection has the credential that the registry lists: its
        // hello answers the challenge of this connection (R1.7 criterion 7).
        let key = self.operator.registry.as_ref().and_then(|r| r.registry.key(&hello.worker));
        let registered =
            key.is_some_and(|key| self.challenges.get(&peer).is_some_and(|nonce| hello.verifies(nonce, &key)));
        if !registered {
            eprintln!(
                "dp-coordinator: a connection as Worker {:?} is refused: the registry lists no such Worker, or with another key",
                hello.worker
            );
        }
        Input::WorkerHello {
            now,
            peer,
            msg,
            worker: if registered { self.registered(&hello.worker).unwrap_or(NOBODY) } else { NOBODY },
            offers: hello
                .offers
                .iter()
                .map(|o| Offer {
                    prover: self.prover(&o.prover),
                    binary: core_hash(o.binary),
                    velocity: Some(o.velocity),
                })
                .collect(),
            registered,
        }
    }

    /// A Worker registry arrived (R1.7 criterion 1): with the operator's
    /// signature and a version above the one in use it is in use from now on.
    fn registry_arrived(&mut self, now: u64, peer: Peer, arrived: &SignedRegistry) -> io::Result<()> {
        let version = arrived.registry.version;
        let reason = if !self.operator.signing.as_ref().is_some_and(|key| arrived.verifies(key)) {
            "the registry is not signed by the operator signing key".to_string()
        } else if self.operator.registry.as_ref() == Some(arrived) {
            String::new()
        } else if self.registry_version().is_some_and(|held| held >= version) {
            format!("version {} of the registry is in use, and {version} is not newer", self.registry_version().unwrap_or(0))
        } else {
            let drained = self.drained();
            self.operator.registry = Some(arrived.clone());
            let listed = self.listed(&drained);
            self.step(Input::Registry { now, listed }, None, "")?;
            self.persist()?;
            let workers = self.state().workers.iter().map(|w| w.peer);
            for peer in self.state().front_ends.iter().map(|f| f.peer).chain(workers).collect::<Vec<_>>() {
                self.trace.send(&mut self.env, peer, &Message::Registry(arrived.clone()));
            }
            String::new()
        };
        self.trace.send(&mut self.env, peer, &Message::OperatorResult { taken: reason.is_empty(), reason });
        Ok(())
    }

    fn handle(&mut self, event: NetEvent) -> io::Result<()> {
        let now = self.env.now();
        match event {
            NetEvent::Connected(peer) => {
                // No step of the machine: the peer is nobody yet. Without
                // a nonce for it the connection is refused; the
                // Coordinator goes on for the peers that it has.
                match self.env.random() {
                    Ok(nonce) => {
                        self.challenges.insert(peer, nonce);
                        self.silent.insert(peer, now);
                        self.trace.send(&mut self.env, peer, &Message::Challenge { nonce });
                    }
                    Err(e) => {
                        eprintln!("dp-coordinator: a connection is refused: no random bytes for its challenge: {e}");
                        self.env.close(peer);
                    }
                }
                Ok(())
            }
            NetEvent::Disconnected(peer) => {
                self.step(Input::Disconnected { now, peer }, None, "")?;
                self.peer_gone(peer);
                Ok(())
            }
            NetEvent::Message(peer, msg, message) => {
                self.silent.remove(&peer);
                self.trace.received(&self.env, peer, msg, &message);
                let mut refusal = String::new();
                let input = match &message {
                    Message::FrontEndHello { .. } => Input::FrontEndHello { now, peer, msg },
                    Message::WorkerHello(hello) => self.worker_hello(now, peer, msg, hello),
                    Message::Submit(job) => {
                        let key = (peer, job.job_id.clone());
                        let id = match self.ids.get(&key) {
                            Some(id) => *id,
                            None => {
                                self.next_job += 1;
                                self.ids.insert(key, self.next_job);
                                self.jobs.insert(self.next_job, (peer, job.clone()));
                                self.next_job
                            }
                        };
                        Input::Submit {
                            now,
                            peer,
                            msg,
                            job: id,
                            prover: self.prover(&job.prover),
                            listed: job.binaries.iter().map(|h| core_hash(*h)).collect(),
                            micros: job.micros,
                        }
                    }
                    Message::Cancel { job_id } => match self.ids.get(&(peer, job_id.clone())) {
                        Some(id) => Input::Cancel { now, peer, msg, job: *id },
                        None => Input::Heartbeat { now, peer, msg },
                    },
                    Message::Result(signed) => match self.given(peer, &signed.fields.job_id) {
                        Some(job) => Input::Result { now, peer, msg, job },
                        None => Input::Heartbeat { now, peer, msg },
                    },
                    // The machine tells a Job that it cancelled from one that
                    // it has the Worker run.
                    Message::Failed { job_id, .. } | Message::Cancelled { job_id } | Message::NotRunning { job_id } => {
                        match self.given(peer, job_id) {
                            Some(job) => Input::Failed { now, peer, msg, job },
                            None => Input::Heartbeat { now, peer, msg },
                        }
                    }
                    Message::Idle => Input::WorkerIdle { now, peer, msg },
                    Message::Running { job_id } => Input::Running { now, peer, msg, job: self.given(peer, job_id) },
                    Message::Blob(blob) => {
                        self.blob_arrived(peer, blob);
                        Input::Heartbeat { now, peer, msg }
                    }
                    Message::BlobRequest { task_hash } => {
                        self.blob_requested(peer, *task_hash);
                        Input::Heartbeat { now, peer, msg }
                    }
                    Message::StatusRequest => Input::Status { now, peer },
                    Message::Registry(registry) => return self.registry_arrived(now, peer, registry),
                    Message::Operator(command) => {
                        let authentic = self.operator.command.as_ref().is_some_and(|key| command.verifies(key));
                        let worker = self.registered(&command.worker);
                        refusal = if !authentic {
                            "the command is not signed by the operator command key".to_string()
                        } else if worker.is_none() {
                            format!("Worker {:?} is not registered", command.worker)
                        } else {
                            format!(
                                "the serial number {} is not larger than {}, the last one taken",
                                command.serial,
                                self.state().serial
                            )
                        };
                        Input::Operator {
                            now,
                            peer,
                            authentic,
                            serial: command.serial,
                            operation: match command.operation {
                                Operation::Register => coord::Operation::Register,
                                Operation::Drain => coord::Operation::Drain,
                                Operation::Remove => coord::Operation::Remove,
                            },
                            worker: worker.unwrap_or(NOBODY),
                            registered: worker.is_some(),
                        }
                    }
                    Message::Revocation(revocation) => {
                        let authentic = self.operator.signing.as_ref().is_some_and(|key| revocation.verifies(key));
                        let listed = self.operator.registry.as_ref().and_then(|r| r.registry.credential(&revocation.worker));
                        // One that was taken before holds still, also when
                        // the registry does not list the credential any more.
                        if authentic && self.revocations.contains(revocation) {
                            self.trace.send(&mut self.env, peer, &Message::OperatorResult { taken: true, reason: String::new() });
                            return Ok(());
                        }
                        let registered = listed == Some(revocation.key);
                        refusal = if !authentic {
                            "the revocation is not signed by the operator signing key".to_string()
                        } else {
                            format!("Worker {:?} is not registered with the key that is revoked", revocation.worker)
                        };
                        let worker = if authentic && registered {
                            self.intern(&revocation.worker, revocation.key)
                        } else {
                            NOBODY
                        };
                        Input::Operator {
                            now,
                            peer,
                            authentic,
                            serial: 0,
                            operation: coord::Operation::Revoke,
                            worker,
                            registered,
                        }
                    }
                    // Anything else only shows that the peer is alive.
                    _ => Input::Heartbeat { now, peer, msg },
                };
                // A Front_End that left before its submission was read
                // leaves a Job that the machine does not hold.
                let submitted = match &input {
                    Input::Submit { job, .. } => Some(*job),
                    _ => None,
                };
                self.step(input, Some(&message), &refusal)?;
                if let Some(job) = submitted {
                    let held = self.state().queue.iter().any(|j| j.id == job)
                        || self.state().workers.iter().any(|w| {
                            w.busy.as_ref().is_some_and(|j| j.id == job) || w.stopping.iter().any(|s| s.job == job)
                        });
                    if !held {
                        self.forget(job);
                    }
                }
                Ok(())
            }
        }
    }

    /// Another limit than [`FIRST_MESSAGE_WAIT`], in microseconds.
    pub fn set_first_message_wait(&mut self, micros: u64) {
        self.first_message_wait = micros;
    }

    /// One turn: at most one event, and a tick when one is due.
    pub fn turn(&mut self, wait: Duration) -> io::Result<()> {
        if let Some(event) = self.env.poll(wait) {
            self.handle(event)?;
        }
        let now = self.env.now();
        if now - self.last_tick >= self.tick_period {
            self.last_tick = now;
            self.step(Input::Tick { now }, None, "")?;
            // The disconnection of each arrives as an event of its own.
            let late: Vec<Peer> =
                self.silent.iter().filter(|(_, since)| now.saturating_sub(**since) >= self.first_message_wait).map(|(peer, _)| *peer).collect();
            for peer in late {
                self.silent.remove(&peer);
                self.challenges.remove(&peer);
                self.env.close(peer);
            }
        }
        let now = self.env.now();
        self.trace.end_turn(&mut self.env, now)
    }

    /// The Job with this number in the machine, as its Front_End submitted it.
    pub fn job(&self, job: JobId) -> Option<&Job> {
        self.jobs.get(&job).map(|(_, job)| job)
    }

    /// Number of Jobs that the shell holds.
    pub fn held(&self) -> usize {
        self.jobs.len()
    }

    /// Number of Printed_Goals that the shell holds.
    pub fn blobs(&self) -> usize {
        self.blobs.len()
    }

    pub fn finish(&mut self) -> io::Result<()> {
        self.trace.finish(&mut self.env)
    }
}
