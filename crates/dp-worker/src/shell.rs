//! The Worker's shell (design C6): it turns what arrives into inputs of the
//! dp-core Worker machine and carries out the effects. It runs only
//! commands of its own prover table and signs what its solver printed.
//!
//! A Job names its Printed_Goal by Task_Hash. A Worker that does not have the
//! bytes asks for them, and runs only bytes that have this hash.

use std::{collections::BTreeMap, io, time::Duration};

use dp_core::{
    calibration,
    machine::Machine,
    worker::{self, Effect, Input, JobId, State},
};
use dp_formats::{
    cluster::{Job, JobKind, Message, Offer, ResultFields, SignedResult, TaskBlob, WorkerHello},
    hash::{self, Hash},
};
use dp_shell::{
    env::{Env, NetEvent, Peer, RunEnd, RunSpec},
    solver,
    trace::TraceWriter,
};
use ed25519_dalek::{SigningKey, VerifyingKey};

use crate::sharing::{Actions, Authority, Bounds, JobExchange};

pub struct Config {
    pub id: String,
    pub key: SigningKey,
    /// The Coordinator's address.
    pub address: String,
    /// Command lines by prover, from the Worker's own Why3 configuration.
    pub commands: BTreeMap<String, String>,
    /// why3find's Calibration of each prover on this host, in millionths.
    pub velocities: BTreeMap<String, u64>,
    /// The solver binaries that this Worker's Lock_File pins: prover name
    /// and hash.
    pub pinned: Vec<(String, Hash)>,
    pub machine: worker::Config,
    /// How long to wait before connecting again.
    pub reconnect_micros: u64,
    /// The Lemma_Pool's address. `None`: every Job runs without the
    /// exchange of Lemmas, whatever it says.
    pub pool: Option<String>,
    /// The operator's verification key: Lemmas are admitted only from
    /// Workers of a registry that it signed (R3.4).
    pub operator: Option<VerifyingKey>,
    /// The bounds of the exchange of a Job.
    pub sharing: Bounds,
    /// The directory of the Sharing_Solvers (R3.1 criterion 1): a Job that
    /// exchanges Lemmas runs the program of its prover's command line
    /// from here, if it is here; every other Job, and a Job whose prover
    /// has no Sharing_Solver (Alt-Ergo, design decision D-18), runs the
    /// solver of the command line.
    pub sharing_solvers: Option<std::path::PathBuf>,
    /// The options that this Worker starts a solver with besides those of
    /// `dp_shell::solver`'s lists, letter for letter (`--allow-options`).
    pub allowed_options: Vec<String>,
    /// The extension of the input file of a prover that
    /// `dp_formats::cluster::input_extension` does not know, by the name
    /// of the prover without its version (`--extensions`).
    pub extensions: BTreeMap<String, String>,
}

/// How long an attempt to connect may take. A Worker without a connection
/// has nothing else to do.
const CONNECT_LIMIT: Duration = Duration::from_secs(10);

/// How long an attempt to connect to the Lemma_Pool may take. A Job runs
/// meanwhile, so it is short.
const POOL_CONNECT_LIMIT: Duration = Duration::from_millis(200);

/// How many Printed_Goals a Worker keeps: the Jobs of a race that runs here
/// one after the other have the same one.
const BLOBS: usize = 8;

/// An assignment whose Printed_Goal is not here yet.
struct Pending {
    id: JobId,
    /// Without it by then the Job is not run.
    by: u64,
}

/// The Job that the machine runs, with what its Result needs.
struct Current {
    id: JobId,
    job: Job,
    binary_hash: Hash,
    velocity: u64,
    local_micros: u64,
}

pub struct Shell<E: Env> {
    pub env: E,
    config: Config,
    state: Option<State>,
    peer: Option<Peer>,
    connect_at: u64,
    /// The Worker waits for the challenge of this connection, until then.
    challenge_by: Option<u64>,
    /// The last assignment: the machine's identifier and the Job.
    assigned: Option<(JobId, Job)>,
    pending: Option<Pending>,
    current: Option<Current>,
    /// The last Printed_Goals that were fetched, with their Task_Hash.
    blobs: Vec<(Hash, TaskBlob)>,
    next_job: JobId,
    /// The Job that the Coordinator cancelled last, as it named it.
    cancelled: String,
    /// Of this start of the Worker, and the number of Results since: the
    /// Results of two starts have different identifiers.
    start_nonce: Option<Hash>,
    results: u64,
    /// How often a connection was made.
    pub connections: u64,
    /// The connection to the Lemma_Pool, while there is one.
    pool: Option<Peer>,
    pool_connect_at: u64,
    /// The exchange of Lemmas of the Job that runs, if it has one.
    exchange: Option<JobExchange>,
    /// The Worker registry, for the tags of Lemmas.
    authority: Authority,
    /// What the exchange logged: discards, rejections and drops.
    pub exchange_log: Vec<String>,
    trace: TraceWriter,
    /// A step whose record could not be written; the turn ends with it.
    trace_failed: Option<io::Error>,
}

/// How many steps a Worker keeps in memory, when nothing else is said.
const KEPT_STEPS: usize = 1000;

impl<E: Env> Shell<E> {
    pub fn new(env: E, config: Config) -> Shell<E> {
        let trace = TraceWriter::in_memory(&Shell::<E>::component(&config.id), KEPT_STEPS);
        Shell::with_trace(env, config, trace)
    }

    /// The name of a Worker as a component of a trace.
    pub fn component(id: &str) -> String {
        format!("worker {id}")
    }

    /// A Worker that writes its steps to `trace` (R1.5 criterion 10).
    pub fn with_trace(env: E, config: Config, trace: TraceWriter) -> Shell<E> {
        Shell {
            state: Some(worker::Worker::init(&config.machine)),
            env,
            peer: None,
            connect_at: 0,
            challenge_by: None,
            assigned: None,
            pending: None,
            current: None,
            blobs: Vec::new(),
            next_job: 0,
            cancelled: String::new(),
            start_nonce: None,
            results: 0,
            connections: 0,
            pool: None,
            pool_connect_at: 0,
            exchange: None,
            authority: Authority::new(config.operator),
            exchange_log: Vec::new(),
            config,
            trace,
            trace_failed: None,
        }
    }

    pub fn state(&self) -> &State {
        self.state.as_ref().expect("the state is present between steps")
    }

    fn send(&mut self, msg: &Message) {
        if let Some(peer) = self.peer {
            self.trace.send(&mut self.env, peer, msg);
        }
    }

    /// What this Worker offers (R1.1 criterion 3): each prover of its table
    /// whose binary is there, with the hash of that binary and the prover's
    /// Calibration on this host.
    fn offers(&mut self) -> Vec<Offer> {
        let mut offers = Vec::new();
        for (prover, command) in &self.config.commands {
            let Some(program) = solver::words(command).into_iter().next() else { continue };
            match self.env.solver_binary(&program) {
                Ok((_, binary)) => {
                    let velocity = self.config.velocities.get(prover).copied().unwrap_or(1_000_000);
                    offers.push(Offer { prover: prover.clone(), binary, velocity });
                }
                Err(e) => eprintln!("dp-worker: {}: {prover} is not offered: {program}: {e}", self.config.id),
            }
        }
        offers
    }

    /// A time that is the silence limit away; without a limit it never comes.
    fn after_silence(&self) -> u64 {
        match self.config.machine.silence_limit {
            0 => u64::MAX,
            limit => self.env.now().saturating_add(limit),
        }
    }

    fn ask_for_blob(&mut self) {
        if let (Some(_), Some((_, job))) = (&self.pending, &self.assigned) {
            let msg = Message::BlobRequest { task_hash: job.task_hash };
            self.send(&msg);
        }
    }

    /// A Printed_Goal arrived. It counts under the hash of its own bytes, and
    /// only if the assigned Job waits for it.
    fn blob_arrived(&mut self, blob: TaskBlob) {
        let hash = blob.task_hash();
        let Some((id, _)) = self.assigned.as_ref().filter(|(_, job)| job.task_hash == hash) else { return };
        let id = *id;
        if self.pending.take_if(|p| p.id == id).is_none() {
            return;
        }
        if self.blobs.len() >= BLOBS {
            self.blobs.remove(0);
        }
        self.blobs.push((hash, blob));
        self.start_or_fail(id);
    }

    /// Starts the solver of a Job, once its Printed_Goal is here.
    fn start_or_fail(&mut self, id: JobId) {
        if let Err(reason) = self.start(id) {
            eprintln!("dp-worker: {}: not run: {reason}", self.config.id);
            let now = self.env.now();
            self.step(Input::StartFailed { now, job: id }, None);
        }
    }

    /// Starts the solver of the assigned Job, asks for its Printed_Goal, or
    /// says why it does neither.
    fn start(&mut self, id: JobId) -> Result<(), String> {
        let (_, job) = self.assigned.clone().filter(|(assigned, _)| *assigned == id).ok_or("no such assignment")?;
        let Some(blob) = self.blobs.iter().find(|(hash, _)| *hash == job.task_hash).map(|(_, b)| b.clone()) else {
            self.pending = Some(Pending { id, by: self.after_silence() });
            self.ask_for_blob();
            return Ok(());
        };
        let command = self.config.commands.get(&job.prover).ok_or("prover not configured")?.clone();
        let program = solver::words(&command).into_iter().next().ok_or("empty prover command")?;
        // The binary is hashed just before it starts and checked against
        // this Worker's Lock_File; the hash goes into the signed Result.
        // A Job of Alt-Ergo runs as a Job of an Unpatched_Solver, whatever
        // its submission says: the program of the command line, no Lemma
        // socket, nothing to or from the Lemma_Pool (R3.1 criterion 19).
        let exchanges = dp_core::forward::exchanges(
            matches!(job.kind, JobKind::Prove) && job.sharing.is_some() && self.config.pool.is_some(),
            dp_formats::cluster::names_alt_ergo(&job.prover),
        );
        let shared = exchanges
            .then(|| self.config.sharing_solvers.as_ref())
            .flatten()
            .zip(std::path::Path::new(&program).file_name())
            .and_then(|(dir, name)| self.env.solver_binary(&dir.join(name).to_string_lossy()).ok());
        let (exe, binary_hash) = match shared {
            Some(found) => found,
            None => self.env.solver_binary(&program).map_err(|e| format!("{program}: {e}"))?,
        };
        let name = job.prover.split_once('@').map_or(job.prover.as_str(), |(n, _)| n);
        if !self.config.pinned.iter().any(|(prover, hash)| prover == name && *hash == binary_hash) {
            return Err(format!("the binary of {} does not match the Lock_File", job.prover));
        }
        // The input file has this Worker's own name and the extension that
        // this Worker gives the prover's input. A Job does not choose it: a
        // solver chooses the language that it reads by it and prints the
        // name of the file in what it says, and a Result does not state
        // it. A Job that names another one is for another Driver than this
        // Worker runs the prover with.
        let extension = match dp_formats::cluster::input_extension(&job.prover) {
            Some(extension) => extension.to_string(),
            None => self
                .config
                .extensions
                .get(&name.to_ascii_lowercase())
                .filter(|e| dp_formats::cluster::plain_extension(e))
                .cloned()
                .ok_or_else(|| format!("this Worker knows no extension for the input of {}", job.prover))?,
        };
        if job.extension != extension {
            return Err(format!(
                "the Job names the extension {:?}, and this Worker gives the input of {} the extension {extension:?}",
                job.extension, job.prover
            ));
        }
        // The Job chooses nothing of the command line but the seed, the
        // option list of its Solver_Configuration (R2.1 criterion 6), and
        // whether the prover prints a proof: for a certificate the program
        // of the Worker's own command line runs with the fixed proof
        // options of dp-cert.
        let command = match job.kind {
            JobKind::Prove => command,
            JobKind::Certify => dp_cert::proof_command(&program),
        };
        let command = match job.seed {
            Some(seed) => solver::with_seed(&command, seed),
            None => command,
        };
        if job.config.driver.is_some() {
            return Err(format!("{} names a driver, which this build does not run", job.config.name));
        }
        // The option list is the Coordinator's word: nothing starts with an
        // option that can read a file, load code or change the problem.
        if let Some(option) = solver::refused_option(&command, &job.prover, &job.config.options, &self.config.allowed_options) {
            return Err(format!(
                "{} has the option {option:?}, which is not one that this Worker starts {} with",
                job.config.name, job.prover
            ));
        }
        let command = solver::with_options(&command, &job.config.options)
            .ok_or_else(|| format!("the options of {} are no arguments of a command line", job.config.name))?;
        // The local limit is this Worker's own: its Calibration applied to
        // the Job's reference limit (R1.4 criterion 1). The Front_End
        // recomputes it from the signed Result.
        let velocity = self.config.velocities.get(&job.prover).copied().unwrap_or(1_000_000);
        let local_micros = calibration::scale(job.micros, velocity);
        let mut spec = RunSpec::solver(command, blob.goal.clone(), extension, local_micros);
        if job.kind == JobKind::Certify {
            spec.output_limit = dp_cert::PROOF_LIMIT as usize;
        }
        // A Job that was submitted for the exchange of Lemmas gets a Lemma
        // socket, where this Worker knows a Lemma_Pool (R3.1 criterion 1).
        let sharing = job.sharing.clone().filter(|_| exchanges);
        spec.channel = sharing.is_some();
        self.end_exchange();
        self.env.start(id, &exe, &spec).map_err(|e| e.to_string())?;
        if let Some(sharing) = sharing {
            let exchange = JobExchange::new(&job, &sharing, &blob, &self.config.id, binary_hash, self.config.sharing);
            let register = exchange.register();
            self.exchange = Some(exchange);
            self.to_pool(&register);
        }
        self.current = Some(Current { id, job, binary_hash, velocity, local_micros });
        Ok(())
    }

    /// The Job's exchange ends with its solver: the Lemma_Pool is told
    /// (R3.1 criterion 13), and what was held is gone.
    fn end_exchange(&mut self) {
        if let Some(exchange) = self.exchange.take() {
            self.to_pool(&exchange.end());
        }
    }

    /// Sends to the Lemma_Pool, if there is a connection. One that is gone
    /// is made again while a Job with an exchange runs.
    fn to_pool(&mut self, message: &Message) {
        let Some(pool) = self.pool else { return };
        if self.env.send(pool, message).is_none() {
            self.pool = None;
            self.pool_connect_at = self.env.now() + self.config.reconnect_micros;
        }
    }

    /// Carries out what the exchange asks for. An import is in the
    /// delivered set of the Job before it is written here (R3.1 criterion
    /// 10). Without a connection to the Lemma_Pool an export goes nowhere,
    /// and the Job runs on (criterion 9).
    fn carry_out(&mut self, actions: Actions) {
        for message in &actions.to_pool {
            self.to_pool(message);
        }
        if let Some(run) = self.current.as_ref().map(|c| c.id) {
            for message in &actions.to_solver {
                self.env.channel_write(run, message);
            }
        }
        for line in actions.log {
            eprintln!("dp-worker: {}: {line}", self.config.id);
            if self.exchange_log.len() >= KEPT_STEPS {
                self.exchange_log.remove(0);
            }
            self.exchange_log.push(line);
        }
    }

    /// The exchange of the Job that runs: what its solver exported since
    /// the last turn, and the pending queue at this time.
    fn exchange_turn(&mut self) {
        let Some(run) = self.current.as_ref().map(|c| c.id) else { return };
        if self.exchange.is_none() {
            return;
        }
        let now = self.env.now();
        for message in self.env.channel_read(run) {
            let Some(exchange) = self.exchange.as_mut() else { return };
            let actions = exchange.exported(message, &self.config.key, &self.authority, now);
            self.carry_out(actions);
        }
        if let Some(exchange) = self.exchange.as_mut() {
            let actions = exchange.tick(&self.authority, now);
            self.carry_out(actions);
        }
    }

    /// What the Lemma_Pool sent.
    fn from_pool(&mut self, message: Message) {
        let Message::PoolForward { job_id, lemma } = message else { return };
        let now = self.env.now();
        match self.exchange.as_mut() {
            Some(exchange) => {
                let actions = exchange.forwarded(&job_id, lemma, &self.authority, now);
                self.carry_out(actions);
            }
            // R3.1 criterion 7: no Job with an exchange runs here.
            None => self.carry_out(Actions {
                log: vec![format!("{job_id}: a Lemma is discarded: the Job does not run here")],
                ..Actions::default()
            }),
        }
    }

    fn step(&mut self, input: Input, ended: Option<RunEnd>) {
        let state = self.state.take().expect("the state is present between steps");
        // A tick that does nothing is no step worth a record.
        let idle = matches!(input, Input::Tick { .. });
        let described = self.trace.enabled().then(|| format!("{input:?}"));
        let out = worker::step(state, input);
        self.state = Some(out.state);
        if let Some(described) = described.filter(|_| !(idle && out.effects.is_empty())) {
            let now = self.env.now();
            let effects = format!("{:?}", out.effects);
            if let Err(e) = self.trace.record(&mut self.env, out.action.name(), now, &described, &effects) {
                self.trace_failed = Some(e);
            }
        }
        for effect in out.effects {
            match effect {
                Effect::Start { job } => self.start_or_fail(job),
                Effect::Kill { job } => {
                    self.pending.take_if(|p| p.id == job);
                    self.env.kill(job);
                    if self.current.as_ref().is_some_and(|c| c.id == job) {
                        self.current = None;
                        self.end_exchange();
                    }
                }
                Effect::SendResult { job } => {
                    let (Some(current), Some(ended)) = (self.current.take(), ended.clone()) else { continue };
                    // What was delivered to the solver, in the order of
                    // delivery (R3.1 criterion 4).
                    let imports = self.exchange.as_ref().map(|x| x.imports().to_vec()).unwrap_or_default();
                    self.end_exchange();
                    if current.id != job {
                        continue;
                    }
                    self.results += 1;
                    let nonce = self.start_nonce.unwrap_or(Hash([0; 32]));
                    let worker = &self.config.id;
                    let fields = ResultFields {
                        // The Partition that the Job was for (R3.5): the
                        // Front_End checks it against the Job it submitted.
                        partition: current.job.partition.as_ref().map(|p| p.id),
                        result_id: hash::result_id(worker, &current.job.job_id, &nonce, self.results),
                        // The run was on bytes with this hash.
                        task_hash: current.job.task_hash,
                        calibration_id: hash::calibration_id(
                            worker,
                            &current.job.prover,
                            &current.binary_hash,
                            current.velocity,
                        ),
                        reference_micros: current.job.micros,
                        job_id: current.job.job_id,
                        goal: current.job.goal,
                        prover: current.job.prover,
                        seed: current.job.seed,
                        config: current.job.config,
                        binary_hash: current.binary_hash,
                        worker: self.config.id.clone(),
                        status: ended.status,
                        timed_out: ended.timed_out,
                        output: ended.output,
                        // In reference units, as why3find reports times.
                        elapsed_micros: (u128::from(ended.elapsed_micros) * 1_000_000
                            / u128::from(current.velocity.max(1))) as u64,
                        velocity: current.velocity,
                        local_micros: current.local_micros,
                        imports_hash: hash::imports_hash(&imports),
                        imports,
                    };
                    let msg = Message::Result(SignedResult::sign(fields, &self.config.key));
                    self.send(&msg);
                }
                Effect::SendFailed { job } => {
                    if let Some((_, assigned)) = self.assigned.as_ref().filter(|(id, _)| *id == job) {
                        let msg = Message::Failed { job_id: assigned.job_id.clone(), reason: "not run".into() };
                        self.send(&msg);
                    }
                }
                Effect::SendCancelled { .. } => {
                    self.send(&Message::Cancelled { job_id: self.cancelled.clone() });
                }
                Effect::SendNotRunning { .. } => {
                    self.send(&Message::NotRunning { job_id: self.cancelled.clone() });
                }
                Effect::Beat { idle } => {
                    // A Job whose Printed_Goal is under way counts as one
                    // that runs; the request for it may have been lost.
                    let fetching = self.pending.as_ref().and(self.assigned.as_ref()).map(|(_, job)| job);
                    let msg = match self.current.as_ref().map(|c| &c.job).or(fetching) {
                        _ if idle => Message::Idle,
                        Some(job) => Message::Running { job_id: job.job_id.clone() },
                        None => Message::Heartbeat,
                    };
                    self.send(&msg);
                    self.ask_for_blob();
                }
                Effect::Reconnect => self.disconnect(),
            }
        }
    }

    fn disconnect(&mut self) {
        if let Some(peer) = self.peer.take() {
            self.env.close(peer);
        }
        self.challenge_by = None;
        self.connect_at = self.env.now() + self.config.reconnect_micros;
    }

    fn handle(&mut self, event: NetEvent) {
        let now = self.env.now();
        match event {
            NetEvent::Connected(_) => {}
            NetEvent::Disconnected(peer) => {
                // The Job runs on without the exchange until the
                // Lemma_Pool is there again (R3.1 criterion 9).
                if self.pool == Some(peer) {
                    self.pool = None;
                    self.pool_connect_at = now + self.config.reconnect_micros;
                }
                if self.peer == Some(peer) {
                    self.peer = None;
                    self.challenge_by = None;
                    self.connect_at = now + self.config.reconnect_micros;
                    self.step(Input::Disconnected { now }, None);
                }
            }
            NetEvent::Message(peer, msg, message) => {
                if self.pool == Some(peer) {
                    return self.from_pool(message);
                }
                if self.peer != Some(peer) {
                    return;
                }
                self.trace.received(&self.env, peer, msg, &message);
                match message {
                    // The Worker registry and the revocations count with
                    // the operator's signature; the Coordinator merely
                    // passes them on.
                    Message::Registry(registry) => {
                        self.authority.registry_arrived(&registry);
                        self.step(Input::Heartbeat { now, msg }, None);
                    }
                    Message::Revocation(revocation) => {
                        self.authority.revocation_arrived(&revocation);
                        self.step(Input::Heartbeat { now, msg }, None);
                    }
                    // The hello answers the challenge of this connection.
                    Message::Challenge { nonce } if self.challenge_by.is_some() => {
                        self.challenge_by = None;
                        let offers = self.offers();
                        let hello = WorkerHello::sign(&self.config.id, offers, &nonce, &self.config.key);
                        self.send(&Message::WorkerHello(hello));
                        self.step(Input::Connected { now }, None);
                    }
                    Message::Blob(blob) => {
                        self.step(Input::Heartbeat { now, msg }, None);
                        self.blob_arrived(blob);
                    }
                    Message::Assign { job, .. } => {
                        // The same assignment again keeps its identifier.
                        let id = match &self.assigned {
                            Some((id, assigned)) if *assigned == job => *id,
                            _ => {
                                self.next_job += 1;
                                self.assigned = Some((self.next_job, job));
                                self.next_job
                            }
                        };
                        self.step(Input::Assign { now, msg, job: id }, None);
                    }
                    Message::Cancel { job_id } => {
                        let id = match &self.assigned {
                            Some((id, assigned)) if assigned.job_id == job_id => *id,
                            // Not the last assignment, so it does not run.
                            _ => {
                                self.next_job += 1;
                                self.next_job
                            }
                        };
                        self.cancelled = job_id;
                        self.step(Input::Cancel { now, msg, job: id }, None);
                    }
                    // Anything else only shows that the Coordinator is alive.
                    _ => self.step(Input::Heartbeat { now, msg }, None),
                }
            }
        }
    }

    /// One turn: connect when due, at most one event, finished solvers, and
    /// a tick.
    pub fn turn(&mut self, wait: Duration) -> io::Result<()> {
        if self.start_nonce.is_none() {
            self.start_nonce = Some(self.env.random()?);
        }
        let now = self.env.now();
        if self.peer.is_none() && now >= self.connect_at {
            match self.env.connect(&self.config.address, CONNECT_LIMIT) {
                Ok(peer) => {
                    self.peer = Some(peer);
                    self.connections += 1;
                    self.challenge_by = Some(self.after_silence());
                }
                Err(_) => self.connect_at = now + self.config.reconnect_micros,
            }
        }
        // The Lemma_Pool is needed while a Job with an exchange runs.
        if let (None, Some(address), true) = (self.pool, self.config.pool.clone(), self.exchange.is_some()) {
            if now >= self.pool_connect_at {
                match self.env.connect(&address, POOL_CONNECT_LIMIT) {
                    Ok(pool) => {
                        self.pool = Some(pool);
                        // On every new connection: the Lemma_Pool may have
                        // started again (R3.1 criterion 12).
                        if let Some(register) = self.exchange.as_ref().map(JobExchange::register) {
                            self.to_pool(&register);
                        }
                    }
                    Err(_) => self.pool_connect_at = now + self.config.reconnect_micros,
                }
            }
        }
        if let Some(event) = self.env.poll(wait) {
            self.handle(event);
        }
        self.exchange_turn();
        for (run, ended) in self.env.finished()? {
            let now = self.env.now();
            self.step(Input::SolverExit { now, job: run }, Some(ended));
        }
        let now = self.env.now();
        // A Coordinator that says nothing at all, or whose challenge was
        // lost, gets another connection.
        if self.challenge_by.is_some_and(|by| now > by) {
            self.disconnect();
        }
        if let Some(late) = self.pending.take_if(|p| now > p.by) {
            eprintln!("dp-worker: {}: not run: its Printed_Goal did not arrive", self.config.id);
            self.step(Input::StartFailed { now, job: late.id }, None);
        }
        self.step(Input::Tick { now }, None);
        if let Some(e) = self.trace_failed.take() {
            return Err(e);
        }
        let now = self.env.now();
        self.trace.end_turn(&mut self.env, now)
    }
}
