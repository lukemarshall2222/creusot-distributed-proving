//! The Coordinator's shell (design C5): it turns what arrives into inputs of
//! the dp-core Coordinator machine and carries out the effects. It decides
//! nothing, and it never looks inside a Result.

use std::{collections::BTreeMap, io, path::PathBuf, time::Duration};

use dp_core::{
    coord::{self, Config, Effect, Entry, Failure, Input, JobId, Offer, State, WorkerId},
    machine::Machine,
};
use dp_formats::{
    cluster::{Job, Message, Operation, SignedCommand, WorkerStatus},
    hash::Hash,
};
use ed25519_dalek::VerifyingKey;
use dp_formats::sexp::{self, Sexp};
use dp_shell::{
    env::{Env, NetEvent, Peer},
    trace::TraceWriter,
};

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
    /// The operator's verification key; without it no command is taken.
    operator: Option<VerifyingKey>,
    /// The numbers of the Worker identities, by name. They outlive the
    /// connections of the Workers.
    workers: BTreeMap<String, WorkerId>,
    /// How many messages each connection has sent: the identifier of its
    /// next one. A connection delivers each message once and in order, and
    /// the messages carry no identifier of their own yet (task 16.2).
    received: BTreeMap<Peer, u64>,
    /// The revocations that were taken, as signed, for Front_Ends that
    /// connect later, and the names that they revoke.
    revocations: Vec<SignedCommand>,
    /// Where the revocations, the last serial number and the incarnation
    /// are kept across restarts.
    state_file: Option<PathBuf>,
}

/// What a Coordinator keeps across restarts (R1.7): without it, a restart
/// would let a revoked Worker join again and an old operator command be
/// sent again.
struct Durable {
    incarnation: u64,
    serial: u64,
    revocations: Vec<SignedCommand>,
    /// The Workers that the operator drained.
    drained: Vec<String>,
}

impl Durable {
    fn encode(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([
            Sexp::atom("coordinator-state"),
            Sexp::atom(self.incarnation.to_string()),
            Sexp::atom(self.serial.to_string()),
            Sexp::list(self.revocations.iter().map(|r| Sexp::List(r.encode()))),
            Sexp::list(self.drained.iter().map(Sexp::atom)),
        ]))
    }

    fn decode(bytes: &[u8]) -> Option<Durable> {
        let parsed = sexp::parse(bytes, dp_formats::limits::LOCAL_STATE).ok()?;
        // A state that was written before drains were kept has none.
        let (fields, drained) = match parsed.as_list()? {
            [fields @ .., drained] if fields.len() == 4 => (fields, drained.as_list()?),
            fields => (fields, [].as_slice()),
        };
        let [tag, incarnation, serial, revocations] = fields else { return None };
        if tag.as_str() != Some("coordinator-state") {
            return None;
        }
        Some(Durable {
            incarnation: incarnation.as_str()?.parse().ok()?,
            serial: serial.as_str()?.parse().ok()?,
            revocations: revocations
                .as_list()?
                .iter()
                .map(|r| SignedCommand::decode(r.as_list()?).ok())
                .collect::<Option<_>>()?,
            drained: drained.iter().map(|w| w.as_str().map(str::to_string)).collect::<Option<_>>()?,
        })
    }
}

impl<E: Env> Shell<E> {
    /// A Coordinator without a state file: it forgets its revocations and
    /// drains when it stops.
    pub fn new(env: E, config: Config, trace: TraceWriter, operator: Option<VerifyingKey>) -> Shell<E> {
        Shell::with_state(env, config, trace, operator, None).expect("no state file is read")
    }

    /// A Coordinator that keeps its revocations and drains, its last serial
    /// number and its incarnation in `state_file`. A file that cannot be read as
    /// such a state stops the start: starting empty would forget
    /// revocations.
    pub fn with_state(
        mut env: E,
        mut config: Config,
        trace: TraceWriter,
        operator: Option<VerifyingKey>,
        state_file: Option<PathBuf>,
    ) -> io::Result<Shell<E>> {
        let mut durable = Durable {
            incarnation: config.incarnation,
            serial: config.serial,
            revocations: Vec::new(),
            drained: Vec::new(),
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
            // Only revocations that the operator signed count, as when
            // they arrived.
            durable.revocations.retain(|r| {
                r.operation == Operation::Revoke && operator.as_ref().is_some_and(|key| r.verifies(key))
            });
            durable.incarnation += 1;
            env.write_file(path, &durable.encode())?;
        }
        config.serial = config.serial.max(durable.serial);
        config.incarnation = durable.incarnation;
        let mut workers = BTreeMap::new();
        for name in durable.revocations.iter().map(|r| &r.worker).chain(&durable.drained) {
            let next = workers.len() as WorkerId;
            workers.entry(name.clone()).or_insert(next);
        }
        config.registry.extend(workers.iter().map(|(name, worker)| Entry {
            worker: *worker,
            drained: durable.drained.contains(name),
            revoked: durable.revocations.iter().any(|r| r.worker == *name),
        }));
        Ok(Shell {
            state: Some(coord::Coordinator::init(&config)),
            env,
            provers: BTreeMap::new(),
            ids: BTreeMap::new(),
            jobs: BTreeMap::new(),
            next_job: 0,
            last_tick: 0,
            // Often enough to see a silence or a due heartbeat in time.
            tick_period: (config.beat_period.min(config.silence_limit) / 4).max(1),
            trace,
            operator,
            workers,
            received: BTreeMap::new(),
            revocations: durable.revocations,
            state_file,
        })
    }

    pub fn incarnation(&self) -> u64 {
        self.state().config.incarnation
    }

    fn persist(&mut self) -> io::Result<()> {
        let Some(path) = &self.state_file else { return Ok(()) };
        let durable = Durable {
            incarnation: self.incarnation(),
            serial: self.state().serial,
            revocations: self.revocations.clone(),
            drained: self.state().registry.iter().filter(|e| e.drained).map(|e| self.name(e.worker)).collect(),
        };
        let path = path.clone();
        self.env.write_file(&path, &durable.encode())
    }

    /// The number of the Worker identity `name`.
    fn identity(&mut self, name: &str) -> WorkerId {
        let next = self.workers.len() as WorkerId;
        *self.workers.entry(name.to_string()).or_insert(next)
    }

    fn name(&self, worker: WorkerId) -> String {
        self.workers.iter().find(|(_, id)| **id == worker).map(|(name, _)| name.clone()).unwrap_or_default()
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

    /// The status report (R1.7 criterion 9), from the machine's state.
    fn status(&self) -> Message {
        let report = coord::status(self.state());
        let prover = |id: u64| {
            self.provers.iter().find(|(_, v)| **v == id).map_or_else(|| id.to_string(), |(k, _)| k.clone())
        };
        Message::Status {
            incarnation: report.incarnation,
            // The message has a place for the connected Workers only.
            workers: report
                .workers
                .iter()
                .filter(|w| w.connected)
                .map(|w| WorkerStatus {
                    worker: self.name(w.worker),
                    job: w.job.and_then(|j| self.jobs.get(&j)).map(|(_, job)| job.job_id.clone()),
                    draining: w.drained,
                    provers: w.offers.iter().map(|o| prover(o.prover)).collect(),
                })
                .collect(),
            queued: report.jobs.iter().filter(|j| j.worker.is_none()).count() as u64,
            front_ends: report.front_ends as u64,
        }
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

    fn step(&mut self, input: Input, message: Option<&Message>) -> io::Result<()> {
        let state = self.state.take().expect("the state is present between steps");
        let described = self.trace.enabled().then(|| format!("{input:?}"));
        let out = coord::step(state, input);
        // The record of a step is written before its effects.
        if let Some(described) = described {
            let now = self.env.now();
            self.trace.record_step(&mut self.env, out.action.name(), now, &described, &format!("{:?}", out.effects))?;
        }
        self.state = Some(out.state);
        for effect in out.effects {
            match effect {
                // Whoever joined learns which start of the Coordinator this is.
                // A Front_End also learns of the revocations so far.
                Effect::Welcome { peer, incarnation } => {
                    self.env.send(peer, &Message::Welcome { incarnation });
                    if self.state().front_ends.iter().any(|f| f.peer == peer) {
                        for revocation in &self.revocations {
                            self.env.send(peer, &Message::Revocation(revocation.clone()));
                        }
                    }
                }
                Effect::Assign { worker, job, local_micros, velocity } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        let msg = Message::Assign { job: job.clone(), local_micros, velocity };
                        self.env.send(worker, &msg);
                    }
                }
                Effect::CancelAt { worker, job } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        self.env.send(worker, &Message::Cancel { job_id: job.job_id.clone() });
                    }
                }
                Effect::CancelReported { worker } => {
                    if let Some(Message::Running { job_id }) = message {
                        self.env.send(worker, &Message::Cancel { job_id: job_id.clone() });
                    }
                }
                // The Result that just arrived, unchanged.
                Effect::Forward { front_end, .. } => {
                    if let Some(message) = message {
                        self.env.send(front_end, message);
                    }
                }
                Effect::Fail { front_end, job, failed } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        let msg = Message::Failed { job_id: job.job_id.clone(), reason: self.reasons(&failed) };
                        self.env.send(front_end, &msg);
                    }
                }
                Effect::NoEligible { front_end, job } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        self.env.send(front_end, &Message::NoEligibleWorker { job_id: job.job_id.clone() });
                    }
                }
                Effect::Cancelled { front_end, job } => {
                    if let Some((_, job)) = self.jobs.get(&job) {
                        let msg = Message::Failed { job_id: job.job_id.clone(), reason: "cancelled".into() };
                        self.env.send(front_end, &msg);
                    }
                }
                Effect::Beat { peer } => self.env.send(peer, &Message::Heartbeat),
                Effect::Drop { peer } => {
                    self.received.remove(&peer);
                    self.env.close(peer);
                }
                Effect::Forget { front_end, job } => {
                    if let Some((_, job)) = self.jobs.remove(&job) {
                        self.ids.remove(&(front_end, job.job_id));
                    }
                }
                Effect::OperatorReply { peer, serial, taken } => {
                    // A revocation that was taken is kept, as signed.
                    if let (true, Some(Message::Operator(command))) = (taken, message) {
                        if command.operation == Operation::Revoke {
                            self.revocations.push(command.clone());
                        }
                    }
                    // The command is on disk before the operator hears
                    // that it was taken.
                    if taken {
                        self.persist()?;
                    }
                    self.env.send(peer, &Message::OperatorResult { serial, taken });
                }
                Effect::Announce { front_end } => {
                    if let Some(Message::Operator(command)) = message {
                        self.env.send(front_end, &Message::Revocation(command.clone()));
                    }
                }
                Effect::Report { peer } => {
                    let report = self.status();
                    self.env.send(peer, &report);
                }
            }
        }
        Ok(())
    }

    fn handle(&mut self, event: NetEvent) -> io::Result<()> {
        let now = self.env.now();
        match event {
            NetEvent::Connected(_) => Ok(()),
            NetEvent::Disconnected(peer) => {
                self.received.remove(&peer);
                self.step(Input::Disconnected { now, peer }, None)
            }
            NetEvent::Message(peer, message) => {
                let count = self.received.entry(peer).or_insert(0);
                let msg = *count;
                *count += 1;
                let input = match &message {
                    Message::FrontEndHello { .. } => Input::FrontEndHello { now, peer, msg },
                    Message::WorkerHello { worker, offers } => Input::WorkerHello {
                        now,
                        peer,
                        msg,
                        worker: self.identity(worker),
                        offers: offers
                            .iter()
                            .map(|o| Offer {
                                prover: self.prover(&o.prover),
                                binary: core_hash(o.binary),
                                velocity: Some(o.velocity),
                            })
                            .collect(),
                        // The Coordinator holds no registry yet (task 16.2):
                        // the Front_End refuses the Results of a Worker that
                        // is not registered.
                        registered: true,
                    },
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
                    Message::Failed { job_id, .. } => match self.given(peer, job_id) {
                        Some(job) => Input::Failed { now, peer, msg, job },
                        None => Input::Heartbeat { now, peer, msg },
                    },
                    Message::Idle => Input::WorkerIdle { now, peer, msg },
                    Message::Running { job_id } => Input::Running { now, peer, msg, job: self.given(peer, job_id) },
                    Message::StatusRequest => Input::Status { now, peer },
                    Message::Operator(command) => Input::Operator {
                        now,
                        peer,
                        authentic: self.operator.as_ref().is_some_and(|key| command.verifies(key)),
                        serial: command.serial,
                        operation: match command.operation {
                            Operation::Register => coord::Operation::Register,
                            Operation::Drain => coord::Operation::Drain,
                            Operation::Remove => coord::Operation::Remove,
                            Operation::Revoke => coord::Operation::Revoke,
                        },
                        worker: self.identity(&command.worker),
                        // Without a registry there is nothing to tell an
                        // identity by that is not registered (task 16.2).
                        registered: true,
                    },
                    // Anything else only shows that the peer is alive.
                    _ => Input::Heartbeat { now, peer, msg },
                };
                // A Front_End that left before its submission was read
                // leaves a Job that the machine does not hold.
                let submitted = match &input {
                    Input::Submit { job, .. } => Some(*job),
                    _ => None,
                };
                self.step(input, Some(&message))?;
                if let Some(job) = submitted {
                    let held = self.state().queue.iter().any(|j| j.id == job)
                        || self.state().workers.iter().any(|w| {
                            w.busy.as_ref().is_some_and(|j| j.id == job) || w.stopping.iter().any(|s| s.job == job)
                        });
                    if !held {
                        if let Some((front_end, job)) = self.jobs.remove(&job) {
                            self.ids.remove(&(front_end, job.job_id));
                        }
                    }
                }
                Ok(())
            }
        }
    }

    /// One turn: at most one event, and a tick when one is due.
    pub fn turn(&mut self, wait: Duration) -> io::Result<()> {
        if let Some(event) = self.env.poll(wait) {
            self.handle(event)?;
        }
        let now = self.env.now();
        if now - self.last_tick >= self.tick_period {
            self.last_tick = now;
            self.step(Input::Tick { now }, None)?;
        }
        Ok(())
    }

    /// Number of Jobs whose bytes the shell holds.
    pub fn held(&self) -> usize {
        self.jobs.len()
    }

    pub fn finish(&mut self) -> io::Result<()> {
        self.trace.finish(&mut self.env)
    }
}

fn core_hash(h: Hash) -> dp_core::verdict::Hash {
    let w = |k: usize| u64::from_be_bytes(h.0[k * 8..k * 8 + 8].try_into().expect("eight bytes"));
    dp_core::verdict::Hash { w0: w(0), w1: w(1), w2: w(2), w3: w(3) }
}
