//! A whole Cluster on the simulated network: the real shells of the
//! Coordinator, the Workers and the Front_End (`dp-frontend`'s session),
//! with a scripted why3find and scripted solvers.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, VecDeque},
    rc::Rc,
    time::Duration,
};

use dp_coordinator::shell::{Operator, Shell as CoordinatorShell};
use dp_core::{coord, worker};
use dp_formats::{
    cluster::{Message, Operation, Registry, Revocation, SignedCommand},
    dispatch::{DriverAnswer, FromWhy3find, ProverInfo, ProverResult, StrategyStep, ToWhy3find},
    hash,
    lockfile::{current_platform, LockFile},
    status::StatusReport,
};
use dp_frontend::session::{self, Session};
use dp_shell::{
    env::{Env, NetEvent},
    trace::TraceWriter,
    why3find::{BridgeError, Poll, Printed, Why3find},
};
use dp_testkit::sim::{script, Faults, Node, SimEnv, World, BINARY_HASH};
use dp_worker::shell::{Config as WorkerConfig, Shell as WorkerShell};
use ed25519_dalek::SigningKey;

pub mod adversary;

pub const ADDRESS: &str = "coordinator";
/// The provers of the simulated project.
pub const PROVER: &str = "stub@";
/// The second prover is also the proof producer of certification.
pub const OTHER_PROVER: &str = "cvc5@";

/// Times of the simulated Cluster, in microseconds.
pub const BEAT: u64 = 20_000;
pub const SILENCE: u64 = 100_000;
pub const MARGIN: u64 = 50_000;
/// How long a Goal may take in all, unless a `Setup` says otherwise: far
/// more than any script needs.
pub const GOAL_LIMIT: u64 = 60_000_000;

/// The record file of the Front_End, below the directory of the Session.
pub const RECORD: &str = "record.jsonl";

pub const COORDINATOR: Node = 0;
pub const FRONT_END: Node = 1;
/// The operator's machine.
pub const OPERATOR: Node = 2;
/// Workers are the nodes from this number on.
pub const WORKERS: Node = 10;

/// One scripted prover call of why3find.
#[derive(Clone, Debug)]
pub struct Call {
    /// When why3find makes the call.
    pub at: u64,
    /// The Goal that the call is on.
    pub goal: u64,
    pub prover: String,
    /// The print of the Goal for that prover, which is also the solver's
    /// script.
    pub text: Vec<u8>,
    /// The reference time limit.
    pub micros: u64,
}

/// What why3find was told about a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reply {
    Valid,
    Unknown,
    Timeout,
    Failed,
}

/// The answer that the scripted driver reads from a run.
fn driver(status: u32, output: &[u8]) -> DriverAnswer {
    match (status, output) {
        (0, b"unsat\n") => DriverAnswer::Valid,
        (0, b"unknown\n") => DriverAnswer::Unknown,
        (0, b"sat\n") => DriverAnswer::Invalid,
        _ => DriverAnswer::Failure,
    }
}

/// The reply that an honest run of the call gives.
pub fn truth(call: &Call) -> Reply {
    let behaviour = script(&call.text);
    if behaviour.micros > call.micros {
        return Reply::Timeout;
    }
    match driver(behaviour.status, &behaviour.output) {
        DriverAnswer::Valid => Reply::Valid,
        DriverAnswer::Failure | DriverAnswer::HighFailure => Reply::Failed,
        _ => Reply::Unknown,
    }
}

/// why3find in dispatch mode, from a script: it announces Goals, makes the
/// prover calls at their times, prints a Goal as the script says, and reads
/// answers as the scripted driver.
pub struct Scripted {
    world: Rc<RefCell<World>>,
    script: Vec<Call>,
    next: usize,
    announced: BTreeSet<u64>,
    out: VecDeque<FromWhy3find>,
    questions: u64,
    /// The Calibration of every prover on the Front_End's machine.
    velocity: u64,
    /// The reply to each call, by its index, with the time of the reply.
    pub answers: BTreeMap<usize, (Reply, u64)>,
    /// Prints of Goals for provers that the script makes no call with: a
    /// Portfolio member may be such a prover.
    prints: BTreeMap<(u64, String), Vec<u8>>,
    /// The strategy step of every call.
    step: StrategyStep,
}

impl Scripted {
    fn release(&mut self) {
        let now = self.world.borrow().now();
        while self.next < self.script.len() && self.script[self.next].at <= now {
            let call = &self.script[self.next];
            if self.announced.insert(call.goal) {
                self.out.push_back(FromWhy3find::Goal {
                    gid: format!("g{}", call.goal),
                    file: "sim.mlw".into(),
                    theory: "T".into(),
                    name: format!("G{}", call.goal),
                    path: Vec::new(),
                    task: Vec::new(),
                });
            }
            self.out.push_back(FromWhy3find::Prove {
                rid: format!("r{}", self.next),
                gid: format!("g{}", call.goal),
                step: self.step,
                prover: call.prover.clone(),
                micros: call.micros,
            });
            self.next += 1;
        }
    }

    /// Makes every call a call of the first sequential pass.
    pub fn first_pass(&mut self) {
        self.step = StrategyStep::Fast;
    }

    /// Whether a message waits for the Front_End.
    pub fn pending(&mut self) -> bool {
        self.release();
        !self.out.is_empty()
    }
}

impl Why3find for Scripted {
    fn send(&mut self, msg: &ToWhy3find) -> Result<(), BridgeError> {
        if let ToWhy3find::Answer { rid, result } = msg {
            let index: usize = rid[1..].parse().expect("a scripted call");
            let reply = match result {
                ProverResult::Valid { .. } => Reply::Valid,
                ProverResult::Unknown { .. } => Reply::Unknown,
                ProverResult::Timeout { .. } => Reply::Timeout,
                ProverResult::Failed | ProverResult::NoResult => Reply::Failed,
            };
            let now = self.world.borrow().now();
            assert!(self.answers.insert(index, (reply, now)).is_none(), "call {index} was answered twice");
        }
        Ok(())
    }

    fn poll(&mut self, _timeout: Duration) -> Result<Poll, BridgeError> {
        self.release();
        Ok(self.out.pop_front().map_or(Poll::Idle, Poll::Message))
    }

    fn print(&mut self, gid: &str, prover: &str, _transformations: &[String]) -> Result<Printed, BridgeError> {
        let goal: u64 = gid[1..].parse().expect("a scripted Goal");
        if let Some(text) = self.prints.get(&(goal, prover.to_string())) {
            return Ok(Printed { tasks: 1, bytes: text.clone() });
        }
        let call = self
            .script
            .iter()
            .find(|c| c.goal == goal && c.prover == prover)
            .ok_or_else(|| BridgeError::Refused("no such print".into()))?;
        Ok(Printed { tasks: 1, bytes: call.text.clone() })
    }

    fn provers(&mut self) -> Result<Vec<ProverInfo>, BridgeError> {
        Ok([PROVER, OTHER_PROVER]
            .iter()
            .map(|p| ProverInfo {
                prover: p.to_string(),
                digest: format!("driver-of-{p}"),
                driver: "stub".into(),
                command: format!("{} %f", p.trim_end_matches('@')),
                extension: ".smt2".into(),
            })
            .collect())
    }

    fn calibration(&mut self, _prover: &str) -> Result<u64, BridgeError> {
        Ok(self.velocity)
    }

    fn ask_answer(&mut self, _prover: &str, status: u32, output: &[u8]) -> Result<String, BridgeError> {
        self.questions += 1;
        let qid = format!("q{}", self.questions);
        self.out.push_back(FromWhy3find::AnswerRead { qid: qid.clone(), answer: driver(status, output) });
        Ok(qid)
    }

    fn read_answer(&mut self, _prover: &str, status: u32, output: &[u8]) -> Result<DriverAnswer, BridgeError> {
        Ok(driver(status, output))
    }
}

/// A Lock_File that pins the simulated solver binaries.
fn lock(certify: bool) -> (LockFile, hash::Hash) {
    let mut text = String::new();
    // With certification the solvers are pinned, but not as
    // Unpatched_Solvers, and the checker and its signature are pinned.
    let kind = if certify { "sharing-solver" } else { "unpatched-solver" };
    if certify {
        for (name, kind) in [("ethos", "checker"), ("cpc-signature", "checker-signature")] {
            text.push_str(&format!(
                "[[tool]]\nname = \"{name}\"\nversion = \"1\"\nkind = \"{kind}\"\n\n\
                 [[tool.platform]]\nplatform = \"{}\"\nhash = \"sha256:{}\"\n\n",
                current_platform(),
                BINARY_HASH.to_hex()
            ));
        }
    }
    for prover in [PROVER, OTHER_PROVER] {
        let name = prover.trim_end_matches('@');
        text.push_str(&format!(
            "[[tool]]\nname = \"{name}\"\nversion = \"1\"\nkind = \"{kind}\"\nprover = \"{name}\"\n\n\
             [[tool.platform]]\nplatform = \"{}\"\nhash = \"sha256:{}\"\nupstream = {{ tag = \"v1\", rebuild_hashes = [] }}\n\n",
            current_platform(),
            BINARY_HASH.to_hex()
        ));
    }
    // In the canonical layout, as a Lock_File that a Session reads is.
    let text = LockFile::parse_lenient(&text).expect("a well-formed Lock_File").print();
    (LockFile::parse(&text).expect("a canonical Lock_File"), hash::sha256(text.as_bytes()))
}

/// How fast the machines of a Cluster are: local time over reference time,
/// in millionths.
#[derive(Clone, Debug)]
pub struct Speeds {
    pub front_end: u64,
    /// The speed of each Worker, in order; the last one repeats.
    pub workers: Vec<u64>,
}

impl Speeds {
    pub fn reference() -> Speeds {
        Speeds { front_end: 1_000_000, workers: vec![1_000_000] }
    }
}

/// What a simulated Session is configured with beyond its script.
#[derive(Clone, Debug)]
pub struct Setup {
    /// Jobs of different seeds per call, when there is no Portfolio.
    pub seeds: u64,
    pub speeds: Speeds,
    /// The Portfolio: provers that race on every call on the Cluster.
    pub portfolio: Vec<String>,
    /// The first pass goes to the Cluster, and every scripted call is of
    /// the first pass.
    pub first_pass_on_cluster: bool,
    /// Prints of Goals for the other prover, by Goal.
    pub other_prints: BTreeMap<u64, Vec<u8>>,
    /// Certification is on, and no solver is an Unpatched_Solver: every
    /// reported proof needs a certificate.
    pub certify: bool,
    /// The call's own prover also runs on the Front_End's machine as a
    /// member of every race.
    pub local_member: bool,
    /// The Session uses the Result_Cache, in the simulated file store of
    /// its machine: what one Session stores, the next one finds.
    pub cache: bool,
    /// The fallback option is `unresolved`, and the invalid-answer policy
    /// is `stop`.
    pub fallback_unresolved: bool,
    pub stop_on_invalid: bool,
    /// The Local_Fast_Pass time budget in microseconds.
    pub fast_budget: Option<u64>,
    /// The per-Goal time limit in microseconds (R1.5 criterion 10).
    pub goal_limit: u64,
}

impl Setup {
    pub fn plain() -> Setup {
        Setup {
            seeds: 1,
            speeds: Speeds::reference(),
            portfolio: Vec::new(),
            first_pass_on_cluster: false,
            other_prints: BTreeMap::new(),
            certify: false,
            local_member: false,
            cache: false,
            fallback_unresolved: false,
            stop_on_invalid: false,
            fast_budget: None,
            goal_limit: GOAL_LIMIT,
        }
    }
}

/// A Cluster with one Coordinator, some Workers and one Front_End.
pub struct Cluster {
    pub world: Rc<RefCell<World>>,
    pub coordinator: Option<CoordinatorShell<SimEnv>>,
    /// In place of the Coordinator: one that is not to be trusted.
    pub adversary: Option<adversary::Adversary>,
    pub workers: BTreeMap<Node, WorkerShell<SimEnv>>,
    pub front_end: Session<SimEnv, Scripted>,
    keys: BTreeMap<Node, SigningKey>,
    /// The Worker registry that the operator gives the Coordinator when it
    /// starts.
    pub registry: Registry,
    speeds: Speeds,
    /// The project directory of the simulated Session.
    pub dir: std::path::PathBuf,
    /// What a Session of this Cluster is started with: a Front_End that
    /// crashed starts again from these.
    session_config: session::Config,
    script: Vec<Call>,
    prints: BTreeMap<(u64, String), Vec<u8>>,
    step: StrategyStep,
    /// The Front_End's machine is down.
    front_end_down: bool,
}

impl Drop for Cluster {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.dir);
    }
}

/// why3find as the script has it, from its first call.
fn scripted(
    world: &Rc<RefCell<World>>,
    script: &[Call],
    velocity: u64,
    prints: &BTreeMap<(u64, String), Vec<u8>>,
    step: StrategyStep,
) -> Scripted {
    Scripted {
        world: Rc::clone(world),
        script: script.to_vec(),
        next: 0,
        announced: BTreeSet::new(),
        out: VecDeque::new(),
        questions: 0,
        velocity,
        answers: BTreeMap::new(),
        prints: prints.clone(),
        step,
    }
}

fn coordinator_config() -> coord::Config {
    coord::Config {
        silence_limit: SILENCE,
        front_end_silence: SILENCE,
        beat_period: BEAT,
        retries: 2,
        serial: 0,
        incarnation: 0,
        registry: Vec::new(),
    }
}

/// What the operator gives a Coordinator that starts.
fn operator(registry: &Registry) -> Operator {
    Operator {
        signing: Some(operator_key().verifying_key()),
        command: Some(command_key().verifying_key()),
        registry: Some(registry.signed(&operator_key())),
    }
}

/// A Coordinator that keeps its state in `state`, if one is given.
fn coordinator_shell(
    world: &Rc<RefCell<World>>,
    registry: &Registry,
    state: Option<std::path::PathBuf>,
) -> CoordinatorShell<SimEnv> {
    CoordinatorShell::with_state(
        SimEnv::new(world, COORDINATOR),
        coordinator_config(),
        TraceWriter::in_memory("coordinator", 200),
        operator(registry),
        state,
    )
    .expect("the Coordinator's state file is readable")
}

/// The operator signing key of every simulated Cluster: it signs the Worker
/// registry and the revocations.
pub fn operator_key() -> SigningKey {
    SigningKey::from_bytes(&[7; 32])
}

/// The operator command key: it signs the other commands.
pub fn command_key() -> SigningKey {
    SigningKey::from_bytes(&[8; 32])
}

/// The revocation of the credential that a Worker is registered with.
pub fn revocation(node: Node, signer: &SigningKey) -> Revocation {
    Revocation::sign(&format!("w{node}"), credential(node), signer)
}

/// The verification key that the registry lists for a Worker.
pub fn credential(node: Node) -> [u8; 32] {
    key(node, 1).verifying_key().to_bytes()
}

/// The signing key of a registered Worker, for a test that has it lie.
pub fn worker_key(node: Node) -> [u8; 32] {
    key(node, 1).to_bytes()
}

fn key(node: Node, salt: u8) -> SigningKey {
    let mut secret = [salt; 32];
    secret[..4].copy_from_slice(&node.to_be_bytes());
    SigningKey::from_bytes(&secret)
}

impl Cluster {
    /// `workers` Workers; the first `strangers` of them sign with keys that
    /// the registry does not hold. `seeds` Jobs race on every call.
    pub fn new(seed: u64, faults: Faults, workers: u32, strangers: u32, script: Vec<Call>, seeds: u64) -> Cluster {
        Cluster::with_speeds(seed, faults, workers, strangers, script, seeds, Speeds::reference())
    }

    pub fn with_speeds(
        seed: u64,
        faults: Faults,
        workers: u32,
        strangers: u32,
        script: Vec<Call>,
        seeds: u64,
        speeds: Speeds,
    ) -> Cluster {
        Cluster::with(seed, faults, workers, strangers, script, Setup { seeds, speeds, ..Setup::plain() })
    }

    pub fn with(seed: u64, faults: Faults, workers: u32, strangers: u32, script: Vec<Call>, setup: Setup) -> Cluster {
        let mut cluster = Cluster::build(seed, faults, workers, strangers, script, setup);
        // The Workers join before the Session makes its first call, as in a
        // Cluster that was there before it. (With longer delays than those
        // of `Faults::none`, they join during the Session.)
        for _ in 0..4 {
            cluster.settle(false);
            cluster.world.borrow_mut().advance(Faults::none().max_delay);
        }
        cluster
    }

    /// The machines, before any of them took a turn.
    fn build(seed: u64, faults: Faults, workers: u32, strangers: u32, script: Vec<Call>, setup: Setup) -> Cluster {
        let Setup {
            seeds, speeds, portfolio, first_pass_on_cluster, other_prints, certify, local_member, cache,
            fallback_unresolved, stop_on_invalid, fast_budget, goal_limit,
        } = setup;
        let world = World::new(seed, faults);
        world.borrow_mut().listen(COORDINATOR, ADDRESS);
        world.borrow_mut().set_velocity(FRONT_END, speeds.front_end);
        let nodes: Vec<Node> = (0..workers).map(|i| WORKERS + i).collect();
        let registry = Registry {
            version: 1,
            workers: nodes.iter().map(|n| (format!("w{n}"), credential(*n))).collect(),
        };
        let keys: BTreeMap<Node, SigningKey> = nodes
            .iter()
            .map(|n| (*n, if *n < WORKERS + strangers { key(*n, 2) } else { key(*n, 1) }))
            .collect();
        // What a Session stores (certificates) goes to a directory of its own.
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let dir = std::env::temp_dir().join(format!(
            "dp-sim-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, std::sync::atomic::Ordering::SeqCst)
        ));
        let coordinator = Some(coordinator_shell(&world, &registry, Some(dir.join("coordinator.state"))));
        let (lock, lock_hash) = lock(certify);
        let config = session::Config {
            why3find: Default::default(),
            lock,
            // Without `cache`, no Result_Cache: every call is run.
            args: if cache { Vec::new() } else { vec!["--no-cache".into()] },
            dir: dir.clone(),
            jobs: 2,
            cluster: Some(session::Cluster {
                address: ADDRESS.into(),
                registry: registry.clone(),
                operator: operator_key().verifying_key(),
            }),
            job_margin: Duration::from_micros(MARGIN),
            silence_limit: Duration::from_micros(SILENCE),
            connect_limit: Duration::from_micros(SILENCE),
            goal_limit: Duration::from_micros(goal_limit),
            beat_period: Duration::from_micros(BEAT),
            // Every Session of the simulation records its runs, as a
            // measurement run does.
            record: Some(dir.join(RECORD)),
            portfolio_seeds: seeds,
            portfolio: portfolio
                .iter()
                .map(|p| session::Member { name: p.clone(), prover: p.trim_end_matches('@').to_string(), seed: None })
                .collect(),
            fast_remote: first_pass_on_cluster,
            fallback_unresolved,
            stop_on_invalid,
            fast_budget: fast_budget.map(Duration::from_micros),
            local_racer: local_member,
            certification: certify.then(|| session::Certification {
                ethos: "ethos".into(),
                entry: {
                    let document = include_bytes!("../../docs/tcb.toml");
                    let entries = dp_formats::tcb::checkers(document, dp_formats::tcb::LIMIT).unwrap();
                    dp_formats::tcb::checker(&entries, "cpc").unwrap().clone()
                },
                signature: "signature".into(),
                signature_hash: BINARY_HASH,
                check_micros: None,
                proof_limit: 1 << 20,
                rules: std::sync::Arc::new([dp_testkit::sim::SCRIPTED_RULE.to_string()].into()),
            }),
            certify_all: false,
            export: None,
            export_index: None,
            run_seed: None,
            trace: None,
            trace_keep: 200,
            lock_hash,
            matrix: None,
        };
        let prints: BTreeMap<(u64, String), Vec<u8>> =
            other_prints.into_iter().map(|(goal, text)| ((goal, OTHER_PROVER.to_string()), text)).collect();
        let step = if first_pass_on_cluster { StrategyStep::Fast } else { StrategyStep::Parallel };
        let why3find = scripted(&world, &script, speeds.front_end, &prints, step);
        // The Front_End connects once the Coordinator listens.
        let front_end = Session::start(SimEnv::new(&world, FRONT_END), why3find, config.clone(), Default::default())
            .expect("a simulated Session starts");
        let mut cluster = Cluster {
            world,
            coordinator,
            adversary: None,
            workers: BTreeMap::new(),
            front_end,
            keys,
            registry,
            speeds,
            dir,
            session_config: config,
            script,
            prints,
            step,
            front_end_down: false,
        };
        for node in nodes {
            cluster.start_worker(node);
        }
        cluster
    }

    /// A Cluster whose Coordinator is an adversary (`adversary.rs`), with
    /// `workers` honest Workers.
    pub fn adversarial(seed: u64, workers: u32, script: Vec<Call>) -> Cluster {
        let mut cluster = Cluster::build(seed, Faults::none(), workers, 0, script, Setup::plain());
        // The Coordinator has not taken a turn: what the others sent to
        // its node is read by the adversary.
        cluster.coordinator = None;
        cluster.adversary = Some(adversary::Adversary::new(SimEnv::new(&cluster.world, COORDINATOR), seed));
        cluster
    }

    /// The Front_End's machine stops: the Session is gone with everything
    /// that it held in memory. What it wrote to its file store stays.
    pub fn crash_front_end(&mut self, noticed: bool) {
        self.world.borrow_mut().crash(FRONT_END, noticed);
        self.front_end_down = true;
    }

    /// A new Session on the Front_End's machine, on the same project:
    /// why3find makes every call of the script again, from the first.
    pub fn restart_front_end(&mut self) {
        self.world.borrow_mut().restart(FRONT_END);
        let why3find = scripted(&self.world, &self.script, self.speeds.front_end, &self.prints, self.step);
        self.front_end =
            Session::start(SimEnv::new(&self.world, FRONT_END), why3find, self.session_config.clone(), Default::default())
                .expect("a simulated Session starts");
        self.front_end_down = false;
    }

    pub fn start_coordinator(&mut self) {
        self.world.borrow_mut().restart(COORDINATOR);
        self.coordinator = Some(coordinator_shell(&self.world, &self.registry, Some(self.dir.join("coordinator.state"))));
    }

    pub fn start_worker(&mut self, node: Node) {
        self.world.borrow_mut().restart(node);
        let index = ((node - WORKERS) as usize).min(self.speeds.workers.len() - 1);
        let velocity = self.speeds.workers[index];
        self.world.borrow_mut().set_velocity(node, velocity);
        let provers = [PROVER, OTHER_PROVER];
        let config = WorkerConfig {
            id: format!("w{node}"),
            key: self.keys[&node].clone(),
            address: ADDRESS.into(),
            commands: provers.iter().map(|p| (p.to_string(), format!("{} %f", p.trim_end_matches('@')))).collect(),
            // The Worker's Calibration is the speed of its machine.
            velocities: provers.iter().map(|p| (p.to_string(), velocity)).collect(),
            pinned: provers.iter().map(|p| (p.trim_end_matches('@').to_string(), BINARY_HASH)).collect(),
            machine: worker::Config { silence_limit: SILENCE, beat_period: BEAT },
            reconnect_micros: BEAT,
        };
        self.workers.insert(node, WorkerShell::new(SimEnv::new(&self.world, node), config));
    }

    /// Starts the Coordinator again, from an empty state, with a complete
    /// trace of its steps in the file `path` of its simulated machine.
    pub fn trace_coordinator(&mut self, path: &str) {
        let mut env = SimEnv::new(&self.world, COORDINATOR);
        let trace = TraceWriter::to_file(&mut env, "coordinator", path.into(), dp_shell::trace::Retention::Complete)
            .expect("the trace file can be written");
        self.coordinator = Some(
            CoordinatorShell::new(env, coordinator_config(), trace, operator(&self.registry)).expect("no state file"),
        );
    }

    /// The node stops. Its shell and everything it knew are gone.
    pub fn crash(&mut self, node: Node, noticed: bool) {
        self.world.borrow_mut().crash(node, noticed);
        if node == COORDINATOR {
            self.coordinator = None;
        } else {
            self.workers.remove(&node);
        }
    }

    /// Lets every node take its turns at the current time.
    fn turns(&mut self) {
        self.settle(true);
    }

    /// `session`: the Front_End takes turns too.
    fn settle(&mut self, session: bool) {
        let front_end = session && !self.front_end_down;
        loop {
            if let Some(coordinator) = &mut self.coordinator {
                coordinator.turn(Duration::ZERO).expect("simulated turn");
            }
            if let Some(adversary) = &mut self.adversary {
                adversary.turn();
            }
            for worker in self.workers.values_mut() {
                worker.turn(Duration::ZERO).expect("simulated turn");
            }
            if front_end {
                self.front_end.turn(Duration::ZERO).expect("simulated turn");
            }
            let waiting = (front_end && self.front_end.bridge.pending()) || {
                let world = self.world.borrow();
                ((self.coordinator.is_some() || self.adversary.is_some()) && world.pending(COORDINATOR))
                    || self.workers.keys().any(|n| world.pending(*n))
                    || (front_end && world.pending(FRONT_END))
            };
            if !waiting {
                return;
            }
        }
    }

    /// Runs the Cluster until the clock reads `until`.
    pub fn run_until(&mut self, until: u64) {
        const STEP: u64 = 500;
        while self.world.borrow().now() < until {
            self.turns();
            self.world.borrow_mut().advance(STEP);
        }
        self.turns();
    }

    /// Sends a message from the operator's machine, runs the Cluster for a
    /// moment, and returns what the Coordinator answered.
    pub fn ask(&mut self, msg: &Message) -> Vec<Message> {
        let mut env = SimEnv::new(&self.world, OPERATOR);
        let peer = env.connect(ADDRESS, Duration::ZERO).expect("the Coordinator listens");
        env.send(peer, msg);
        let until = self.now() + 2_000;
        self.run_until(until);
        let mut answers = Vec::new();
        while let Some(event) = env.poll(Duration::ZERO) {
            match event {
                NetEvent::Message(_, _, Message::Challenge { .. }) => {}
                NetEvent::Message(_, _, msg) => answers.push(msg),
                _ => {}
            }
        }
        env.close(peer);
        answers
    }

    fn taken(&mut self, msg: &Message) -> bool {
        self.ask(msg).iter().any(|answer| matches!(answer, Message::OperatorResult { taken: true, .. }))
    }

    /// Sends an operator command about a Worker, signed with `key`. Returns
    /// whether the Coordinator took it.
    pub fn operate(&mut self, serial: u64, operation: Operation, worker: Node, key: &SigningKey) -> bool {
        self.taken(&Message::Operator(SignedCommand::sign(serial, operation, &format!("w{worker}"), key)))
    }

    /// Revokes the credential of a Worker, signed with `key`. Returns
    /// whether the Coordinator took the revocation.
    pub fn revoke(&mut self, worker: Node, key: &SigningKey) -> bool {
        self.taken(&Message::Revocation(revocation(worker, key)))
    }

    /// Gives the Coordinator another registry, signed with `key`. Returns
    /// whether it took the registry.
    pub fn publish(&mut self, registry: &Registry, key: &SigningKey) -> bool {
        self.taken(&Message::Registry(registry.signed(key)))
    }

    /// Asks the Coordinator for its status report.
    pub fn status(&mut self) -> Option<StatusReport> {
        self.ask(&Message::StatusRequest).into_iter().find_map(|answer| match answer {
            Message::Status(report) => Some(report),
            _ => None,
        })
    }

    /// A file of a node's simulated store.
    pub fn file(&self, node: Node, path: impl AsRef<std::path::Path>) -> Option<Vec<u8>> {
        self.world.borrow().files.get(&(node, path.as_ref().to_path_buf())).cloned()
    }

    pub fn now(&self) -> u64 {
        self.world.borrow().now()
    }

    /// The reply to the call with this index, and when it came.
    pub fn answer(&self, call: usize) -> Option<(Reply, u64)> {
        self.front_end.bridge.answers.get(&call).copied()
    }

    /// Number of solver runs on the Front_End's machine.
    pub fn local_runs(&self) -> usize {
        self.world.borrow().started.iter().filter(|(node, _, _)| *node == FRONT_END).count()
    }

    /// The nodes that started a solver, in order.
    pub fn runners(&self) -> Vec<Node> {
        self.world.borrow().started.iter().map(|(node, _, _)| *node).collect()
    }
}
