//! One Session of `dp-frontend prove`: the I/O shell of the Front_End
//! machine (design C3; "How the shells drive dp-core").
//!
//! The shell decides nothing. It turns what happens into inputs of the
//! dp-core Front_End machine, each carrying facts that it computed locally,
//! and carries out the effects that a step returns:
//!
//! ```text
//! loop:
//!   input := next thing that happened, with its facts
//!   step  := frontend::step(state, input)        # pure, verified
//!   trace(step.action, input)                     # before any effect
//!   state := step.state
//!   for e in step.effects: perform(e)
//! ```
//!
//! The facts are: the Task_Hash and task count of its own print of a Goal,
//! the hash of a solver binary or the signature and registry entry of a
//! Worker, the answer that the pinned Why3 driver reads from a solver's
//! output, and the checks of a Result_Cache entry.
//!
//! A connection to the Coordinator that closes is made again, until the
//! Coordinator has been silent for the silence limit (R1.6 criterion 9): the
//! Session says hello again, and dp-core replaces the open Jobs once the
//! Coordinator has welcomed it.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet, VecDeque},
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    rc::Rc,
    time::{Duration, Instant},
};

use dp_core::fragment::Format;
use dp_core::{
    cache_key::{self, LookupFields, Validation, ValidationFacts},
    calibration,
    certification::{Limits, Overdue, Tree},
    frontend::{self, CallId, Effect, Evidence, Input, Reply, Run, State},
    labels::{Outcome, ProverAnswer},
    machine::{LogEntry, Machine},
    race::{HardnessRule, JobStatus},
    verdict::{self, Label, PartitionCheck, RemoteFacts, ResultFields, UnpatchedSolver},
};
use dp_formats::{
    cache::{Entry, Origin},
    cluster::{Configuration, Job, JobKind, JobPartition, Message, Registry, SignedResult, TaskBlob},
    dispatch::{DriverAnswer, FromWhy3find, ProverInfo, ProverResult, StrategyStep, ToWhy3find},
    hash::{self, Hash},
    lockfile::{current_platform, Kind, LockFile},
    partition::{self, PartitionTree},
    proofjson::{ConflictEntry, DpEntry, Place, ReplayFields, RunEntry},
    trace::MessageRef,
};
use crate::{
    accept::{self, core_answer, core_hash, driver_answer},
    cache::{self as result_cache, formats_atoms},
    extended::Extended,
    imports::{self, Resolution},
    proofs::{self, GoalLabel},
    split,
};
use dp_shell::{
    env::{Env, NetEvent, OsEnv, Peer, RunSpec},
    solver,
    store::Files as _,
    trace::{Retention, TraceWriter},
    why3find::{Bridge, BridgeError, Poll, Printed, Why3find},
};

/// How long a connection to the Lemma_Pool may take.
const POOL_CONNECT_LIMIT: Duration = Duration::from_secs(2);

/// Size limit of one `dispatch` message (`<TBD-22>` of the format).
const MESSAGE_LIMIT: usize = dp_formats::limits::DISPATCH;

/// The Cluster of a Session: the Coordinator's address and the Worker
/// registry, already verified against the operator signing key.
#[derive(Clone)]
pub struct Cluster {
    pub address: String,
    pub registry: Registry,
    /// The operator's verification key: revocations are accepted only with
    /// its signature (R1.7 criterion 6).
    pub operator: ed25519_dalek::VerifyingKey,
    /// The address of the Lemma_Pool, where the Cluster has one.
    pub pool: Option<String>,
}

/// The checker of certification, as a Session uses it (R5.3).
#[derive(Clone, Debug)]
pub struct Certification {
    /// The checker's program: a path, or a name on PATH.
    pub ethos: String,
    /// The directory of its signature files, and their hash.
    pub signature: PathBuf,
    pub signature_hash: Hash,
    /// The checker entry of the TCB_Document: the option list of every
    /// check (R5.3 criterion 2).
    pub entry: dp_formats::tcb::CheckerEntry,
    /// The time limit of one checker run in microseconds; without one it
    /// follows from the time limit of the prover call.
    pub check_micros: Option<u64>,
    /// The largest certificate taken, in bytes.
    pub proof_limit: usize,
    /// The rules that the signature files declare; a certificate with a
    /// step of another rule is not given to the checker (R5.3 criterion 19).
    pub rules: std::sync::Arc<BTreeSet<String>>,
    /// The proof-producer list (R5.1 criterion 11), the entries for CPC
    /// first. For the target proof of a Result the first entry is asked
    /// whose prover the project has; with an empty list nothing is.
    pub producers: Vec<Producer>,
}

/// An entry of the proof-producer list: a prover of the project, by its
/// name or its name and version as `why3find.json` has it, and the
/// Checkable_Proof_Format that it is asked for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Producer {
    pub prover: String,
    pub format: Format,
}

/// A member of the Portfolio: a Solver_Configuration as it was parsed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    /// The prover, as `why3find.json` names it.
    pub prover: String,
    pub seed: Option<u64>,
    /// Its name, the version that it pins, and the rest of it.
    pub config: Configuration,
}

/// What a run of a call runs: a Solver_Configuration with the prover as the
/// prover configuration of the project names it (`name@version`). One that
/// the project does not declare, the call's own prover with or without a
/// seed, is named after its prover.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Planned {
    prover: String,
    seed: Option<u64>,
    config: Configuration,
}

impl Planned {
    /// The same run, whatever the name of the Solver_Configuration.
    fn runs_the_same(&self, other: &Planned) -> bool {
        let named = Configuration { name: self.config.name.clone(), ..other.config.clone() };
        self.prover == other.prover && self.seed == other.seed && self.config == named
    }
}

#[derive(Clone)]
pub struct Config {
    /// The patched why3find.
    pub why3find: PathBuf,
    pub lock: LockFile,
    /// Arguments of `why3find prove`.
    pub args: Vec<OsString>,
    /// The project directory.
    pub dir: PathBuf,
    /// Number of solver processes that run at once on the local machine.
    pub jobs: usize,
    pub cluster: Option<Cluster>,
    /// How long, beyond twice its time limit, the Front_End waits for the
    /// Jobs of a prover call on the Cluster.
    pub job_margin: Duration,
    /// Without a message from the Coordinator for longer than this, the
    /// Session falls back to local proving; and how often it sends its own
    /// heartbeat. Working values, not proposals for `<TBD-5>`.
    pub silence_limit: Duration,
    pub beat_period: Duration,
    /// How long a connection to the Coordinator may take (R1.1 criterion 5);
    /// a working value, not a proposal for `<TBD-30>`.
    pub connect_limit: Duration,
    /// How long after its escalation a Goal has its answer at the latest
    /// (R1.5 criterion 9); zero: no such bound. A working value, not a
    /// proposal for `<TBD-3>`.
    pub goal_limit: Duration,
    /// When set, one JSON line per labelled run is appended to this file:
    /// raw measurements for the evaluation (R6.3).
    pub record: Option<PathBuf>,
    /// Number of Jobs, each with its own solver seed, that race on one prover
    /// call on the Cluster (R2.2). One means no racing.
    pub portfolio_seeds: u64,
    /// The Portfolio: the Solver_Configurations that race on every prover
    /// call on a Hard_Goal. Empty: portfolio racing is off, and the seeds
    /// above race.
    pub portfolio: Vec<Member>,
    /// The hardness rule (R2.2 criterion 1, `<TBD-10>`).
    pub hardness: HardnessRule,
    /// How many Jobs of one race are open at most (`<TBD-8>`).
    pub max_open: usize,
    /// The time from the start of a race to its deadline (`<TBD-9>`); zero:
    /// it follows from the time limit of the call and `job_margin`.
    pub race_limit: Duration,
    /// The first sequential pass goes to the Cluster too.
    pub fast_remote: bool,
    /// The call's own prover also runs here as a member of its race.
    pub local_racer: bool,
    /// Certification is on, with this checker (R5.1).
    pub certification: Option<Certification>,
    /// Every reported proof needs a certificate, also one of an
    /// Unpatched_Solver (R5.5). Only with certification.
    pub certify_all: bool,
    /// The within-goal sharing option (R3.1): the Jobs of the Session are
    /// submitted for the exchange of Lemmas, with the import mark.
    pub sharing: bool,
    /// The `partitioning` option (R3.5 criterion 10): when it is on, the
    /// most splits on a path of a Partition tree. `None`: off; no Goal is
    /// split and no Partition tree is recorded.
    pub partitioning: Option<usize>,
    /// The time from the start of a certification to its proof deadline
    /// (`<TBD-14>`), and from there to its certification deadline
    /// (`<TBD-15>`); zero: no such deadline.
    pub cert_limits: (Duration, Duration),
    /// The fallback option is `unresolved` (R1.6 criterion 6).
    pub fallback_unresolved: bool,
    /// The invalid-answer policy is `stop` (R2.2 criterion 16).
    pub stop_on_invalid: bool,
    /// The Local_Fast_Pass time budget (R1.2 criteria 5 and 6): no prover
    /// call of the first pass gets a longer reference time limit. Without
    /// one the limit is the one that why3find asks for.
    pub fast_budget: Option<Duration>,
    /// When set, every Printed_Goal that a prover call runs on is written to
    /// this directory, named by its Task_Hash.
    pub export: Option<PathBuf>,
    /// Corpus export (R6.1 criterion 1): with `export`, every Goal that
    /// gets a prover call is printed for every prover of the project, and
    /// one line per print is appended to this file.
    pub export_index: Option<PathBuf>,
    /// Evaluation runs (R6.3 criterion 2): the run seed and the number of
    /// the repetition. A local run of a prover that takes a seed option
    /// then gets the seed derived from them, its prover and its Goal.
    pub run_seed: Option<(u64, u64)>,
    /// Where the event trace goes and how much of it is kept (R1.5 criteria
    /// 18 and 19).
    pub trace: Option<(PathBuf, Retention)>,
    /// How many records the default trace keeps in memory when no trace
    /// file is configured.
    pub trace_keep: usize,
    /// The hash of the Lock_File, for the member `dp-lock` of the proof
    /// files (R7.7 criterion 5).
    pub lock_hash: Hash,
    /// Measurement for the corpus (R6.1): when set, every prover of the
    /// project is also run on every Goal that gets a prover call, with this
    /// reference time limit, and the outcome goes to the record file. These
    /// runs never reach the machine and decide nothing.
    pub matrix: Option<Duration>,
}

#[derive(Debug)]
pub enum SessionError {
    Bridge(BridgeError),
    /// A local executable does not match the Lock_File (R7.7 criterion 3).
    Pin(String),
    Io(std::io::Error),
    Unsupported(String),
}

impl std::fmt::Display for SessionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            SessionError::Bridge(e) => write!(f, "{e}"),
            SessionError::Pin(m) => write!(f, "pinned dependency check failed: {m}"),
            SessionError::Io(e) => write!(f, "{e}"),
            SessionError::Unsupported(m) => write!(f, "unsupported: {m}"),
        }
    }
}

impl From<BridgeError> for SessionError {
    fn from(e: BridgeError) -> Self {
        SessionError::Bridge(e)
    }
}

impl From<std::io::Error> for SessionError {
    fn from(e: std::io::Error) -> Self {
        SessionError::Io(e)
    }
}

fn file_hash(path: &Path) -> std::io::Result<Hash> {
    Ok(hash::sha256(&fs::read(path)?))
}

/// One line of the record file of a measurement run: a record of raw
/// data, in canonical JSON (RFC 8785, design decision D-7). A number that
/// a double does not hold exactly is written as its decimal text.
fn record_line(members: &[(&str, dp_formats::cjson::Json)]) -> Vec<u8> {
    use dp_formats::cjson::{self, Json};
    let record = Json::object(members.iter().map(|(name, value)| (name.to_string(), value.clone())))
        .expect("the members of a record have different names");
    cjson::print_line(&record).into_bytes()
}

fn record_number(value: u64) -> dp_formats::cjson::Json {
    dp_formats::cjson::Json::uint(value).unwrap_or_else(|| dp_formats::cjson::Json::string(value.to_string()))
}

struct Prover {
    info: ProverInfo,
    exe: PathBuf,
    /// The first word of its command line.
    program: String,
    /// Hash of the executable at Session start, equal to its Lock_File entry.
    pinned: Hash,
    /// The pinned version of the Lock_File entry.
    version: String,
    /// Interned prover name and pinned version, as dp-core compares them.
    name_id: u64,
    version_id: u64,
    /// why3find's Calibration: local time over reference time, in millionths.
    velocity: Option<u64>,
}

/// A Goal as why3find announced it.
struct Goal {
    id: u64,
    file: String,
    theory: String,
    name: String,
    path: String,
    /// The tactic steps from the root Goal.
    steps: Vec<(String, u32)>,
    goal_hash: Hash,
    /// The non-proof outcomes of the runs on the Goal, for its final label.
    outcomes: Vec<Outcome>,
    /// The replay fields of the run that proved the Goal.
    replay: Option<ReplayFields>,
    /// The accepted Results of the Goal that answered Invalid, and those
    /// that got a proof label.
    invalid: Vec<RunEntry>,
    proofs: Vec<ConflictEntry>,
    /// The entry of the Certificate_Store for the label certified.
    certificate: Option<Hash>,
    /// The import list of the certified Result (R2.3 criterion 3).
    imports: Vec<Hash>,
    /// For a Goal whose certificate is the one of its leaf-Result set: the
    /// hash of the recorded Partition tree and the replay fields of every
    /// leaf Result in the order of the tree (R2.3 criterion 6).
    tree: Option<Hash>,
    leaves: Vec<ReplayFields>,
}

/// The split of a Goal_Version into Partitions (R3.5 criterion 1): the
/// Partition tree that the Scheduler recorded for it, and the print that
/// was split.
struct Split {
    tree: PartitionTree,
    tree_hash: Hash,
    /// The prover whose Driver printed it: the proof producer.
    prover: String,
    /// The certifying print of the Goal. The problem of a Partition is
    /// this print with the Partition_Assumptions of the tree.
    print: Vec<u8>,
}

/// A prover call of why3find that has not been answered.
struct Call {
    rid: String,
    gid: String,
    prover: String,
    step: StrategyStep,
    /// The reference time limit.
    micros: u64,
}

struct LocalRun {
    task_hash: Hash,
    binary_hash: Hash,
    mismatch: bool,
    velocity: u64,
    local_micros: u64,
}

/// Where a finished run came from, with what a cache entry needs of it.
enum Source {
    Local { result_id: Hash, binary_hash: Hash, mismatch: bool, velocity: u64, local_micros: u64 },
    /// `seed` is the number of the Job in its race, and `config` the position
    /// of its Solver_Configuration in the configuration list.
    Worker { seed: u64, config: u64, signed: SignedResult, facts: RemoteFacts, prover_id: u64 },
    /// A Result_Cache entry; nothing is stored again.
    Cache { origin: Origin, binary_hash: Hash, velocity: u64, local_micros: u64 },
}

/// A Job that was submitted on this connection and has had no Result.
struct OpenJob {
    call: CallId,
    /// Its number in the race.
    seed: u64,
    config: u64,
    planned: Planned,
    /// The goal path that it names.
    goal: String,
    /// The Partition that it is for (R2.2 criterion 21).
    partition: Option<u64>,
    /// The Coordinator was told to cancel it. A Result that was on its way
    /// is still taken: a late one (R2.2 criteria 18 and 26).
    cancelled: bool,
}

/// Which certification of a call: the one for its own run, or the one for
/// a Job of its race, which can outlive the race.
type CertKey = (CallId, Option<u64>);

fn cert_key(call: CallId, run: Run) -> CertKey {
    (call, match run {
        Run::Own => None,
        Run::Job(job) => Some(job),
    })
}

/// A finished run, from the local machine, a Worker or the Result_Cache.
struct Finished {
    call: CallId,
    /// What ran: the call's own prover, or what the Job said.
    planned: Planned,
    source: Source,
    task_hash: Hash,
    status: Option<u32>,
    timed_out: bool,
    output: Vec<u8>,
    /// Time of the run in reference microseconds.
    micros: u64,
}

/// A finished run whose answer the driver is reading.
struct Awaiting {
    finished: Finished,
    asked: Instant,
}

/// One Session, over the environment `E` and the why3find `W`.
pub struct Session<E: Env, W: Why3find> {
    pub env: E,
    pub bridge: W,
    lock: LockFile,
    platform: String,
    dir: PathBuf,
    lock_hash: Hash,
    cluster: Option<Peer>,
    /// Within-goal sharing is on (R3.1): the Jobs of the Session are
    /// submitted for the exchange of Lemmas, with the import mark.
    sharing: bool,
    /// The Lemma_Pool: its address and the connection to it. The imports
    /// of a Result are read there, and the Session ends there.
    pool_address: Option<String>,
    pool: Option<Peer>,
    /// The cluster option, if it is set.
    address: Option<String>,
    /// What the fallback option does, for the user.
    fallback: &'static str,
    connect_limit: Duration,
    silence_limit: u64,
    /// The number of the connection, from 0 on, and whether the Coordinator
    /// has welcomed the Session on it.
    connection: u64,
    welcomed: bool,
    /// While there is no connection and one is to be made again: when the
    /// next attempt is due.
    reconnect_at: Option<u64>,
    /// The Printed_Goals that went out on this connection.
    blobs: BTreeSet<Hash>,
    /// The length of the configuration list of a Goal that is no Hard_Goal.
    seeds: u64,
    hardness: HardnessRule,
    fast_remote: bool,
    /// The operator's word: the Worker registry in use and the revocations.
    /// It is kept when the Coordinator is not reachable: stored Results of
    /// Workers are still checked against it. No Result of a revoked Worker
    /// is accepted from its revocation on, from the Cluster or from the
    /// Result_Cache.
    authority: accept::Authority,
    /// Which start of the Coordinator the Session is connected to.
    incarnation: Option<u64>,
    session_id: String,
    /// The state of the Front_End machine; `None` only inside a step.
    state: Option<State>,
    /// Inputs waiting for the machine, oldest first.
    inputs: VecDeque<(Input, Option<Finished>)>,
    /// For the trace: the message of every `ClusterHeard` among them.
    heard: VecDeque<MessageRef>,
    trace: TraceWriter,
    /// The Local_Fast_Pass time budget in microseconds.
    fast_budget: Option<u64>,
    /// The cluster option was set and the Coordinator was not reached.
    unreachable: bool,
    provers: Option<BTreeMap<String, Prover>>,
    names: BTreeMap<String, u64>,
    goals: BTreeMap<String, Goal>,
    call_ids: BTreeMap<String, CallId>,
    calls: BTreeMap<CallId, Call>,
    /// Calls that are answered, for the late Results of their races.
    past: BTreeMap<CallId, Call>,
    /// The prints of this machine, by Goal, prover and
    /// Transformation_Pipeline; nothing where Why3 cannot apply the pipeline.
    prints: BTreeMap<(String, String, Vec<String>), Option<(Printed, Hash)>>,
    local: BTreeMap<CallId, LocalRun>,
    /// Number of Results of this machine.
    local_results: u64,
    /// Jobs on the Cluster without a Result, by Job identifier.
    jobs: BTreeMap<String, OpenJob>,
    /// Finished runs by the identifier of their open `read-answer` request.
    awaiting: BTreeMap<String, Awaiting>,
    /// (goal, prover) pairs whose Result was labelled proved-standalone;
    /// shared with the bridge's responder for cache writes.
    standalone: Rc<RefCell<BTreeSet<(String, String)>>>,
    use_cache: bool,
    /// The record file of a measurement run; a line is added through the
    /// file store of the environment.
    record: Option<PathBuf>,
    export: Option<PathBuf>,
    export_index: Option<PathBuf>,
    /// The Goals whose prints are in the export index.
    exported: std::collections::BTreeSet<String>,
    run_seed: Option<(u64, u64)>,
    /// The derived seeds of the local runs of an evaluation run.
    run_seeds: BTreeMap<CallId, u64>,
    /// Wall-clock time by activity, for the summary line.
    spent: BTreeMap<&'static str, Duration>,
    counts: BTreeMap<String, u64>,
    cache_hits: u64,
    /// The calls whose Result_Cache entry was a miss in certify-all mode
    /// (R5.5 criterion 6): they are run, and not looked up again.
    missed: BTreeSet<CallId>,
    /// The identities of the pinned Certificate_Checkers, which are lookup
    /// fields of the run descriptions that may need certification.
    checkers: Vec<Vec<u8>>,
    remote_proofs: u64,
    /// When the machine last got a tick, and how often it gets one.
    last_tick: u64,
    tick_period: u64,
    started: bool,
    matrix: Matrix,
    portfolio: Vec<Member>,
    certification: Option<Certification>,
    /// The certifications that are under way.
    certs: Vec<Cert>,
    /// The import lists of the Results of sharing Jobs, and the Results
    /// whose imports are being resolved.
    imported: BTreeMap<CertKey, Imported>,
    resolving: Vec<Resolving>,
    cert_runs: u64,
    /// Certificates by where they came from: a Worker, this machine, or
    /// the Certificate_Store of an earlier Session.
    cert_sources: BTreeMap<&'static str, u64>,
    job_margin: u64,
    /// Store entries of certificates whose check the machine has not
    /// labelled yet.
    stored: BTreeMap<CertKey, (Hash, Vec<Hash>)>,
    /// The runs that reported a proof which has no certificate yet.
    reported: BTreeMap<CertKey, (ReplayFields, RunEntry)>,
    /// The classified Goals, and the Hard_Goals among them.
    classified: (u64, u64),
    /// The depth of the splits, where partitioning is enabled (R3.5
    /// criterion 10); `None`: no Partition tree is recorded.
    partitioning: Option<usize>,
    /// The Partition trees that this Session recorded, by Goal.
    splits: BTreeMap<String, Split>,
    /// The Partition of every Job for one, by its call and its number in
    /// the race.
    leaf_jobs: BTreeMap<(CallId, u64), u64>,
    /// The leaf-Result set of a call (R5.1 criterion 10): for each leaf
    /// Partition the first Result that reported a proof and has no
    /// certificate yet.
    leaf_results: BTreeMap<(CallId, u64), (ReplayFields, RunEntry)>,
}

/// The mark local, where the identifier of a Result or of a Calibration has
/// the name of a Worker.
const LOCAL: &str = "local";

/// Identifiers of the runs of certification start here.
pub const CERT_BASE: u64 = 1 << 41;

/// Where a certification is.
enum CertStage {
    /// The proof producer runs: on a Worker (`job`, until `deadline`) or on
    /// this machine (`run`).
    Producing { run: Option<u64>, job: Option<String>, deadline: u64 },
    /// The target proof came and assumes imported Lemmas: the proof producer
    /// runs on the Lemma problems of the obligation (R5.1 criterion 2).
    Lemmas { target: Vec<u8>, waiting: Vec<LemmaRun>, proofs: Vec<(Hash, Vec<u8>)> },
    /// The certification of a leaf-Result set: the proof producer runs on
    /// the problem of every leaf Partition of the recorded tree (R5.2
    /// criterion 10). `proofs` has those that came, by leaf.
    Leaves { tree: PartitionTree, waiting: Vec<LeafRun>, proofs: BTreeMap<u64, Vec<u8>> },
    /// The proof came, and the machine was asked whether it came in time.
    Proved { proof: Vec<u8> },
    /// The checker runs on the certificate.
    Checking { run: u64, proof: Vec<u8>, checker_hash: Hash },
}

/// A proof-producing run on the Lemma problem of one Lemma: on a Worker
/// (`job`, until `deadline`) or on this machine (`run`).
struct LemmaRun {
    id: Hash,
    run: Option<u64>,
    job: Option<String>,
    deadline: u64,
}

/// A proof-producing run on the problem of one leaf Partition: on a Worker
/// (`job`, until `deadline`) or on this machine (`run`).
struct LeafRun {
    leaf: u64,
    run: Option<u64>,
    job: Option<String>,
    deadline: u64,
}

/// How long the Front_End waits for the Lemma_Pool to answer the reads of
/// one Result's imports, in microseconds. A working value, not a proposal.
const RESOLVE_MICROS: u64 = 10_000_000;

/// The imports of a Result of a Job that was submitted with the import
/// mark, kept until the Result's certification is asked for.
#[derive(Clone)]
struct Imported {
    imports: Vec<Hash>,
    job_id: String,
    /// The prover and the pipeline of the Job's print.
    prover: String,
    pipeline: Vec<String>,
}

/// A Result whose imports are being read from the Lemma_Pool, before its
/// certification (R3.4 criterion 9).
struct Resolving {
    call: CallId,
    asked_by: Run,
    local: bool,
    of: Imported,
    resolution: Resolution,
    deadline: u64,
}

/// A certification between two stages.
const NO_STAGE: CertStage = CertStage::Producing { run: None, job: None, deadline: 0 };

/// One certification of the Goal of a call.
struct Cert {
    call: CallId,
    /// The run that asked for it.
    asked_by: Run,
    gid: String,
    /// The proof producer, as why3find names it, and its executable.
    prover: String,
    exe: PathBuf,
    program: String,
    /// The Front_End's print of the Goal for that prover: the reference.
    goal: Vec<u8>,
    extension: String,
    task_hash: Hash,
    driver: Vec<u8>,
    /// The reference time limit of the call.
    micros: u64,
    stage: CertStage,
    facts: verdict::CheckFacts,
    /// What the proof producer proves: the print, or for a Result with
    /// imports its extended problem (R5.1 criterion 1). The reference of
    /// the check is `goal` in both cases.
    problem: Vec<u8>,
    /// The Task_Hash of `problem`, under which the Certificate_Store names
    /// the certificate (R5.1 criterion 11).
    index: Hash,
    /// For a Result of a Job with the import mark: its extended problem.
    extended: Option<Extended>,
    /// The import list of that Result.
    imports: Vec<Hash>,
    /// The problems that went to the Cluster as proof Jobs, for a
    /// Coordinator that asks for one again.
    sent: Vec<Vec<u8>>,
}

/// Identifiers of measurement runs start here; calls are numbered from 0.
const MEASURE_BASE: u64 = 1 << 40;

/// One measurement run.
struct Measure {
    gid: String,
    prover: String,
    task_hash: Hash,
    velocity: u64,
}

/// The measurement runs of the corpus mode.
#[derive(Default)]
struct Matrix {
    /// The reference limit in microseconds; `None`: no measurement.
    limit: Option<u64>,
    jobs: usize,
    measured: BTreeSet<String>,
    queue: VecDeque<(String, String)>,
    running: BTreeMap<u64, Measure>,
    reading: BTreeMap<String, (Measure, u64)>,
    next: u64,
    /// Number of measurement runs of each Goal that have not ended.
    open: BTreeMap<String, usize>,
    /// Answers to why3find that wait for the measurement of their Goal:
    /// why3find must stay until the driver has read every run.
    held: Vec<(String, ToWhy3find)>,
}

impl<E: Env, W: Why3find> Session<E, W> {
    fn now(&self) -> u64 {
        self.env.now()
    }

    fn intern(&mut self, text: &str) -> u64 {
        let next = self.names.len() as u64;
        *self.names.entry(text.to_string()).or_insert(next)
    }

    /// Asks why3find for the provers and checks each executable against the
    /// Lock_File, before any solver starts (R7.7 criterion 3).
    fn load_provers(&mut self) -> Result<(), SessionError> {
        if self.provers.is_some() {
            return Ok(());
        }
        let mut provers = BTreeMap::new();
        for info in self.bridge.provers()? {
            let program = solver::words(&info.command)
                .into_iter()
                .next()
                .ok_or_else(|| SessionError::Unsupported("empty prover command".into()))?;
            let (exe, actual) = self
                .env
                .solver_binary(&program)
                .map_err(|e| SessionError::Pin(format!("{}: {program}: {e}", info.prover)))?;
            let (name, reported) = info.prover.split_once('@').unwrap_or((&info.prover, ""));
            let entries: Vec<_> = self
                .lock
                .pins(Kind::UnpatchedSolver, &self.platform)
                .chain(self.lock.pins(Kind::SharingSolver, &self.platform))
                .filter(|(tool, _)| tool.prover.as_deref() == Some(name))
                .map(|(tool, hash)| (hash, tool.version.clone()))
                .collect();
            let pinned_version =
                entries.iter().find(|(hash, _)| *hash == actual).map(|(_, v)| v.clone());
            let Some(version) = pinned_version else {
                return Err(SessionError::Pin(format!(
                    "{} ({}): binary hash {:?}, Lock_File {}",
                    info.prover,
                    exe.display(),
                    actual,
                    if entries.is_empty() {
                        "has no entry".to_string()
                    } else {
                        format!("pins {entries:?}")
                    }
                )));
            };
            // The version of the Solver_Configuration is the pinned one. Why3
            // configurations may leave the version empty (Creusot's does);
            // a version that they do state must agree with the Lock_File.
            if !reported.is_empty() && reported != version {
                return Err(SessionError::Pin(format!(
                    "{}: the prover configuration states version {reported}, the Lock_File pins {version} for this binary",
                    info.prover
                )));
            }
            let name = name.to_string();
            let prover = Prover {
                exe,
                program,
                pinned: actual,
                name_id: self.intern(&format!("prover:{name}")),
                version_id: self.intern(&format!("version:{version}")),
                version,
                velocity: None,
                info,
            };
            provers.insert(prover.info.prover.clone(), prover);
        }
        for member in &self.portfolio {
            let Some((_, prover)) = provers.iter().find(|(p, _)| solver_name(p) == member.prover) else {
                return Err(SessionError::Unsupported(format!(
                    "portfolio member {}: {} is not a prover of the project",
                    member.config.name, member.prover
                )));
            };
            // The Goal is printed and the answer is read with the prover
            // configuration of this project, so its version is the one that
            // runs.
            if prover.version != member.config.version {
                return Err(SessionError::Unsupported(format!(
                    "portfolio member {}: version {} of {}, and the project has version {}",
                    member.config.name, member.config.version, member.prover, prover.version
                )));
            }
        }
        self.provers = Some(provers);
        Ok(())
    }

    /// The call's own prover as a Solver_Configuration: with the seed of the
    /// prover configuration, or with `seed`.
    fn own(&self, prover: &str, seed: Option<u64>) -> Planned {
        let version = self.provers.as_ref().and_then(|p| p.get(prover)).map(|p| p.version.clone()).unwrap_or_default();
        let name = match seed {
            Some(seed) => format!("{prover} seed {seed}"),
            None => prover.to_string(),
        };
        Planned { prover: prover.to_string(), seed, config: Configuration { name, version, ..Configuration::default() } }
    }

    /// What entry `config` of the configuration list of a race runs: a
    /// member of the Portfolio on a Hard_Goal, and otherwise the call's own
    /// prover, where entry 0 has the seed of the prover configuration.
    fn planned(&self, call_prover: &str, config: u64, hard: bool) -> Planned {
        let member = if hard { self.portfolio.get(config as usize) } else { None };
        match member {
            Some(member) => Planned {
                prover: self
                    .provers
                    .as_ref()
                    .and_then(|ps| ps.keys().find(|p| solver_name(p) == member.prover))
                    .cloned()
                    .unwrap_or_else(|| member.prover.clone()),
                seed: member.seed,
                config: member.config.clone(),
            },
            None => self.own(call_prover, (config != 0).then_some(config)),
        }
    }

    /// The call, also when it has its answer.
    fn call(&self, id: CallId) -> Option<&Call> {
        self.calls.get(&id).or_else(|| self.past.get(&id))
    }

    fn prover(&self, name: &str) -> Result<&Prover, SessionError> {
        self.provers.as_ref().and_then(|p| p.get(name)).ok_or_else(|| {
            SessionError::Bridge(BridgeError::Protocol(format!("prover call for the unknown prover {name}")))
        })
    }

    /// why3find's Calibration of a prover on this machine (AS-4).
    fn velocity(&mut self, prover: &str) -> Result<u64, SessionError> {
        if let Some(v) = self.prover(prover)?.velocity {
            return Ok(v);
        }
        let t = Instant::now();
        let v = self.bridge.calibration(prover)?.max(1);
        *self.spent.entry("calibration").or_default() += t.elapsed();
        self.provers.as_mut().expect("loaded").get_mut(prover).expect("checked").velocity = Some(v);
        Ok(v)
    }

    /// The solver entries of the Lock_File of the given kinds, as dp-core
    /// reads them.
    fn pins(&mut self, kinds: &[Kind]) -> Vec<UnpatchedSolver> {
        let mut pins = Vec::new();
        for kind in kinds {
            for (tool, hash) in self.lock.pins(*kind, &self.platform) {
                pins.push((tool.prover.clone().unwrap_or_default(), tool.version.clone(), hash));
            }
        }
        pins.into_iter()
            .map(|(prover, version, hash)| UnpatchedSolver {
                prover: self.intern(&format!("prover:{prover}")),
                version: self.intern(&format!("version:{version}")),
                binary_hash: core_hash(hash),
            })
            .collect()
    }

    /// `print_local` of the Goal for the prover's Driver, with its Task_Hash.
    fn print_local(&mut self, gid: &str, prover: &str) -> Result<(Printed, Hash), SessionError> {
        match self.print_after(gid, prover, &[])? {
            Some(print) => Ok(print),
            None => Err(SessionError::Bridge(BridgeError::Protocol(format!("no print of goal {gid} for {prover}")))),
        }
    }

    /// `print_local` of the Goal after a Transformation_Pipeline. Nothing
    /// when Why3 cannot apply the pipeline to the Goal.
    fn print_after(&mut self, gid: &str, prover: &str, pipeline: &[String]) -> Result<Option<(Printed, Hash)>, SessionError> {
        let key = (gid.to_string(), prover.to_string(), pipeline.to_vec());
        if !self.prints.contains_key(&key) {
            let t = Instant::now();
            let printed = match self.bridge.print(gid, prover, pipeline) {
                Ok(printed) => Some(printed),
                Err(BridgeError::Refused(reason)) if !pipeline.is_empty() => {
                    eprintln!("dp-frontend: goal {gid}: the pipeline {pipeline:?} does not apply: {reason}");
                    None
                }
                Err(e) => return Err(e.into()),
            };
            *self.spent.entry("print").or_default() += t.elapsed();
            // The Driver is identified by why3find's digest of the prover
            // configuration and driver files.
            let digest = self.prover(prover)?.info.digest.clone();
            let print = printed.map(|printed| {
                let task_hash = hash::task_hash(&printed.bytes, digest.as_bytes(), &hash::pipeline_hash(pipeline));
                (printed, task_hash)
            });
            self.prints.insert(key.clone(), print);
        }
        Ok(self.prints[&key].clone())
    }

    /// The facts of a run for dp-core: the fields of its Result and what the
    /// Session knows locally about its call.
    fn evidence(
        &mut self,
        call: CallId,
        answer: ProverAnswer,
        task_hash: Hash,
        planned: &Planned,
        result_prover: &str,
        binary_hash: Hash,
        mismatch: bool,
        partition: Option<u64>,
    ) -> Result<Evidence, SessionError> {
        let Some(gid) = self.call(call).map(|c| c.gid.clone()) else {
            return Err(SessionError::Bridge(BridgeError::Protocol(format!("a run of the unknown call {call}"))));
        };
        // The local print for what was to run. For a Job for a Partition
        // it is the print that was split with the Partition_Assumptions
        // of the recorded tree (R3.5 criterion 4), and nothing that the
        // Result says of them.
        let (tasks, local_task_hash) = match partition {
            None => match self.print_after(&gid, &planned.prover, &planned.config.pipeline)? {
                Some((printed, hash)) => (u64::from(printed.tasks), hash),
                None => (0, Hash([0; 32])),
            },
            Some(p) => match self.splits.get(&gid).and_then(|s| accept::partition_task_hash(&s.tree, &s.print, p)) {
                Some(hash) => (1, hash),
                None => (0, Hash([0; 32])),
            },
        };
        // The prover and version of the Result's Solver_Configuration: the
        // pinned ones of the prover that the Result names, if the project
        // has it.
        let ids = self.provers.as_ref().and_then(|p| p.get(result_prover)).map(|p| (p.name_id, p.version_id));
        let (name_id, version_id) = match ids {
            Some(ids) => ids,
            None => (self.intern(&format!("unknown-prover:{result_prover}")), u64::MAX),
        };
        let empty = hash::imports_hash(&[]);
        Ok(Evidence {
            fields: ResultFields {
                answer,
                task_hash: core_hash(task_hash),
                partition: partition.is_some(),
                imports: 0,
                imports_hash: core_hash(empty),
                prover: name_id,
                version: version_id,
                binary_hash: core_hash(binary_hash),
            },
            local_task_hash: core_hash(local_task_hash),
            task_count: tasks,
            binary_mismatch: mismatch,
            unmarked: dp_formats::cluster::names_alt_ergo(&planned.prover),
        })
    }

    // ---- The Result_Cache (R7.5) -------------------------------------------

    /// The lookup fields of the run description of a run on the Goal of a
    /// call (R7.5 criterion 1). Nothing when the Goal has no print for it.
    fn lookup_fields(&mut self, call: CallId, planned: &Planned) -> Result<Option<LookupFields>, SessionError> {
        let Some((gid, micros)) = self.call(call).map(|c| (c.gid.clone(), c.micros)) else { return Ok(None) };
        let prover = planned.prover.clone();
        let Some((_, task_hash)) = self.print_after(&gid, &prover, &planned.config.pipeline)? else { return Ok(None) };
        let goal = &self.goals[&gid];
        let goal_path = dp_formats::sexp::print(&dp_formats::sexp::Sexp::list([
            dp_formats::sexp::Sexp::atom(&goal.file),
            dp_formats::sexp::Sexp::atom(&goal.theory),
            dp_formats::sexp::Sexp::atom(&goal.name),
            dp_formats::sexp::Sexp::atom(&goal.path),
        ]));
        let p = self.prover(&prover)?;
        let name = p.info.prover.split_once('@').map_or(p.info.prover.as_str(), |(n, _)| n);
        // Whether the Lock_File lists an Unpatched_Solver for the prover
        // and its version; no run description of this build has the mark.
        let unpatched = self.lock.tool.iter().any(|t| {
            t.kind == Kind::UnpatchedSolver && t.prover.as_deref() == Some(name) && t.version == p.version
        });
        let checkers =
            if cache_key::may_need_certification(false, unpatched) { self.checkers.clone() } else { Vec::new() };
        Ok(Some(LookupFields {
            goal_path,
            task_hash: core_hash(task_hash),
            driver: p.info.digest.clone().into_bytes(),
            pipeline: planned.config.pipeline_hash(),
            prover: name.as_bytes().to_vec(),
            version: p.version.clone().into_bytes(),
            seed: planned.seed,
            micros,
            // The Jobs of a Session with within-goal sharing carry the
            // import mark, and so does what is looked up for them; a Job of
            // Alt-Ergo never does (R3.1 criterion 18).
            import_mark: dp_core::forward::import_mark(
                self.sharing,
                true,
                dp_formats::cluster::names_alt_ergo(&planned.prover),
            ),
            // The command line of the prover configuration, and the option
            // list of the Solver_Configuration.
            options: std::iter::once(&p.info.command)
                .chain(&planned.config.options)
                .map(|o| o.clone().into_bytes())
                .collect(),
            checkers,
        }))
    }

    /// Looks the run description of a call up in the Result_Cache. A hit is
    /// an entry whose stored lookup fields are those of the lookup and whose
    /// validation fields pass; it is returned as a cache-hit input, which
    /// dp-core still has to accept and label. Anything else is a miss.
    fn cache_lookup(&mut self, call: CallId) -> Result<Option<(Input, Finished)>, SessionError> {
        if !self.use_cache {
            return Ok(None);
        }
        // A stored proof of anything that could run for the call answers
        // it. Stored non-proofs answer it only if each run that it would
        // get has one: one without could still prove the Goal.
        let (would_run, others) = self.candidates(call);
        let (mut first, mut missing) = (None, false);
        for (planned, needed) in would_run.iter().map(|p| (p, true)).chain(others.iter().map(|p| (p, false))) {
            match self.cache_entry(call, planned)? {
                Some((input, finished, DriverAnswer::Valid)) => return Ok(Some((input, finished))),
                Some((input, finished, _)) if needed => first = first.or(Some((input, finished))),
                Some(_) => {}
                None => missing |= needed,
            }
        }
        Ok(first.filter(|_| !missing))
    }

    /// What would run for the call if the Result_Cache had nothing, and what
    /// else could run for a call on its Goal in this Session.
    fn candidates(&self, call: CallId) -> (Vec<Planned>, Vec<Planned>) {
        let c = &self.calls[&call];
        let own = vec![self.own(&c.prover, None)];
        let state = self.state();
        let derived: Vec<Planned> = (0..self.seeds).map(|k| self.planned(&c.prover, k, false)).collect();
        let portfolio: Vec<Planned> = (0..self.portfolio.len() as u64).map(|k| self.planned(&c.prover, k, true)).collect();
        let goal = self.goals[&c.gid].id;
        let (escalated, hard) = (state.routes.escalated.contains(&goal), state.hard.contains(&goal));
        let here = strategy_step(c.step) == frontend::StrategyStep::Fast && !self.fast_remote && !escalated;
        let would_run = if !state.cluster || here {
            own
        } else if portfolio.is_empty() || (escalated && !hard) {
            derived.clone()
        } else if hard || self.hardness == HardnessRule::EveryEscalated {
            portfolio.clone()
        } else {
            // Its classification comes with its escalation.
            derived.iter().chain(&portfolio).cloned().collect()
        };
        let mut others: Vec<Planned> = Vec::new();
        for planned in derived.into_iter().chain(portfolio) {
            // Without a Portfolio the seeds of a race are looked up only
            // for a race.
            let of_a_race = planned.seed.is_some() && self.portfolio.is_empty();
            if !of_a_race && !would_run.iter().chain(&others).any(|p| p.runs_the_same(&planned)) {
                others.push(planned);
            }
        }
        (would_run, others)
    }

    /// The Result_Cache entry of one run description, as a cache-hit input,
    /// with the answer that it stores.
    fn cache_entry(
        &mut self,
        call: CallId,
        planned: &Planned,
    ) -> Result<Option<(Input, Finished, DriverAnswer)>, SessionError> {
        let prover = planned.prover.clone();
        let Some(fields) = self.lookup_fields(call, planned)? else { return Ok(None) };
        let wanted = cache_key::encode_key(&fields);
        let path = result_cache::file(&self.dir, &formats_atoms(&wanted));
        let miss = |reason: &str| {
            eprintln!("dp-frontend: Result_Cache entry {} is a miss: {reason}", path.display());
        };
        let entry = match result_cache::read(&mut self.env, &self.dir, &wanted) {
            result_cache::Read::Absent => return Ok(None),
            result_cache::Read::Miss(_, reason) => {
                miss(&reason);
                return Ok(None);
            }
            result_cache::Read::Entry(entry) => entry,
        };
        let (gid, micros) = {
            let c = &self.calls[&call];
            (c.gid.clone(), c.micros)
        };
        let (name_id, version_id) = {
            let p = self.prover(&prover)?;
            (p.name_id, p.version_id)
        };
        let empty = hash::imports_hash(&[]);
        let facts = ValidationFacts {
            prover: name_id,
            version: version_id,
            binary_hash: core_hash(entry.binary_hash),
            velocity: entry.velocity,
            local_micros: entry.local_micros,
            micros,
            imports: 0,
            imports_hash: core_hash(entry.imports_hash),
            recomputed_imports_hash: core_hash(empty),
            local: matches!(entry.origin, Origin::Local { .. }),
        };
        let pins = self.pins(&[Kind::UnpatchedSolver, Kind::SharingSolver]);
        match cache_key::validate_entry(&facts, &pins) {
            Validation::Valid => {}
            Validation::BinaryMismatch => {
                miss("binary mismatch");
                return Ok(None);
            }
            Validation::LimitMismatch => {
                miss("local time limit");
                return Ok(None);
            }
            Validation::ImportsMismatch => {
                miss("import-set hash");
                return Ok(None);
            }
        }
        let Some((_, local_task_hash)) = self.print_after(&gid, &prover, &planned.config.pipeline)? else { return Ok(None) };
        // A stored Worker Result is checked again with the registry of this
        // Session (criterion 4).
        let (task_hash, result_prover, remote) = match &entry.origin {
            Origin::Local { .. } => (local_task_hash, prover.clone(), None),
            Origin::Worker(signed) => {
                // The Worker signed its run, not the answer field of the
                // entry: the answer is what the pinned driver reads from
                // the signed status and output, as for a Result that
                // arrives. An entry that states another answer is a miss
                // (R7.5 criterion 4: the store is not trusted).
                let read = if signed.fields.timed_out {
                    ProverAnswer::Timeout
                } else {
                    let status = signed.fields.status.unwrap_or(1);
                    match self.bridge.read_answer(&signed.fields.prover, status, &signed.fields.output) {
                        Ok(answer) => core_answer(answer),
                        Err(BridgeError::Refused(_)) => ProverAnswer::HighFailure,
                        Err(e) => return Err(e.into()),
                    }
                };
                // Why3 never reads a proof from a run that a signal ended.
                let read = if signed.fields.status.is_none() && read == ProverAnswer::Valid {
                    ProverAnswer::HighFailure
                } else {
                    read
                };
                if read != core_answer(entry.answer) {
                    miss("its answer is not the one that the driver reads from the Result that the Worker signed");
                    return Ok(None);
                }
                if !self.runs_as_printed(&signed.fields.prover) {
                    miss("its Worker ran the prover on a file that this project's Driver names otherwise");
                    return Ok(None);
                }
                let facts =
                    accept::stored_result_facts(signed, &self.authority, &prover, planned.seed, &planned.config, micros, &entry);
                (signed.fields.task_hash, signed.fields.prover.clone(), Some(facts))
            }
        };
        let evidence =
            self.evidence(call, core_answer(entry.answer), task_hash, planned, &result_prover, entry.binary_hash, false, None)?;
        let finished = Finished {
            call,
            planned: planned.clone(),
            source: Source::Cache {
                origin: entry.origin.clone(),
                binary_hash: entry.binary_hash,
                velocity: entry.velocity,
                local_micros: entry.local_micros,
            },
            task_hash,
            status: None,
            timed_out: false,
            output: Vec::new(),
            micros: entry.micros,
        };
        Ok(Some((Input::CacheHit { now: self.now(), rid: call, evidence, remote }, finished, entry.answer)))
    }

    /// Stores the Result of a labelled run (R7.5 criterion 3).
    fn cache_store(&mut self, finished: &Finished, answer: ProverAnswer) -> Result<(), SessionError> {
        // A failed run says nothing that a later Session could reuse.
        if !self.use_cache || matches!(answer, ProverAnswer::Failure | ProverAnswer::HighFailure) {
            return Ok(());
        }
        let (binary_hash, velocity, local_micros, origin) = match &finished.source {
            Source::Cache { .. } => return Ok(()),
            Source::Local { result_id, binary_hash, mismatch, velocity, local_micros } => {
                if *mismatch {
                    return Ok(());
                }
                (*binary_hash, *velocity, *local_micros, Origin::Local { result_id: Some(*result_id) })
            }
            // The Calibration and the local limit that the Worker signed.
            Source::Worker { signed, .. } => (
                signed.fields.binary_hash,
                signed.fields.velocity,
                signed.fields.local_micros,
                Origin::Worker(signed.clone()),
            ),
        };
        // The run description is that of what ran.
        let Some(fields) = self.lookup_fields(finished.call, &finished.planned)? else { return Ok(()) };
        let lookup = formats_atoms(&cache_key::encode_key(&fields));
        let entry = Entry {
            lookup,
            binary_hash,
            velocity,
            local_micros,
            imports_hash: hash::imports_hash(&[]),
            answer: driver_answer(answer),
            micros: finished.micros,
            origin,
        };
        result_cache::write(&mut self.env, &self.dir, &entry)?;
        Ok(())
    }

    // ---- Effects ------------------------------------------------------------

    fn start_local(&mut self, call: CallId) -> Result<(), SessionError> {
        let (gid, prover_name, micros) = {
            let c = &self.calls[&call];
            (c.gid.clone(), c.prover.clone(), c.micros)
        };
        let (printed, task_hash) = self.print_local(&gid, &prover_name)?;
        let velocity = self.velocity(&prover_name)?;
        let prover = self.prover(&prover_name)?;
        let (exe, program, pinned) = (prover.exe.clone(), prover.program.clone(), prover.pinned);
        // R6.3 criterion 2: in an evaluation run the seed of the prover's
        // configuration gives way to the one derived from the run seed.
        let seed = self.run_seed.and_then(|(run, repetition)| {
            solver::derived_seed(&prover.info.command, run, &prover.info.prover, &self.goals[&gid].goal_hash, repetition)
        });
        let command = match seed {
            Some(seed) => solver::with_seed(&prover.info.command, seed),
            None => prover.info.command.clone(),
        };
        let spec = RunSpec::solver(
            command,
            printed.bytes.clone(),
            prover.info.extension.clone(),
            calibration::scale(micros, velocity).max(1),
        );
        // R7.7 criterion 7: the solver binary is checked just before it
        // starts (the environment reads it again only if the file changed).
        let (_, binary_hash) = self.env.solver_binary(&program)?;
        let mismatch = binary_hash != pinned;
        let local_micros = calibration::scale(micros, velocity);
        self.env.start(call, &exe, &spec)?;
        if let Some(seed) = seed {
            self.run_seeds.insert(call, seed);
        }
        let prover = self.prover(&prover_name)?;
        if let Some(dir) = &self.export {
            let file = dir.join(format!("{}{}", task_hash.to_hex(), prover.info.extension));
            // The file is named by the hash of its contents: one that is
            // there is not written again.
            if self.env.read_file(&file).is_err() {
                self.env.write_file(&file, &printed.bytes)?;
            }
        }
        self.local.insert(call, LocalRun { task_hash, binary_hash, mismatch, velocity, local_micros });
        Ok(())
    }

    /// The Goal_Version of a Goal as a Job names it: its path as text, and
    /// its Goal_Hash.
    fn goal_version(&self, gid: &str) -> (String, Hash) {
        let goal = &self.goals[gid];
        let steps = if goal.path.is_empty() { String::new() } else { format!("/{}", goal.path) };
        (format!("{}:{}.{}{steps}", goal.file, goal.theory, goal.name), goal.goal_hash)
    }

    /// Where Jobs go: nowhere between a new connection and the welcome on
    /// it. The welcome makes the machine replace every open Job, also one
    /// that would have gone out meanwhile.
    fn coordinator(&self) -> Option<Peer> {
        self.cluster.filter(|_| self.connection == 0 || self.welcomed)
    }

    /// Sends a Job, after its Printed_Goal if that has not gone out on this
    /// connection yet.
    fn send_job(&mut self, peer: Peer, job: Job, driver: &[u8], pipeline: Vec<u8>, goal: &[u8]) {
        if self.blobs.insert(job.task_hash) {
            self.trace.send(&mut self.env, peer, &Message::Blob(TaskBlob { driver: driver.to_vec(), pipeline, goal: goal.to_vec() }));
        }
        self.trace.send(&mut self.env, peer, &Message::Submit(job));
    }

    /// The Coordinator needs a Printed_Goal again: one of this Session's
    /// prints, the problem of a Partition, or the reference of a
    /// certification.
    fn blob_requested(&mut self, peer: Peer, wanted: Hash) {
        let print = self.prints.iter().find_map(|((_, prover, pipeline), print)| {
            let (printed, _) = print.as_ref().filter(|(_, hash)| *hash == wanted)?;
            let driver = self.provers.as_ref()?.get(prover)?.info.digest.clone().into_bytes();
            Some(TaskBlob { driver, pipeline: hash::pipeline_hash(pipeline), goal: printed.bytes.clone() })
        });
        let certified = || {
            self.certs
                .iter()
                .flat_map(|c| {
                    std::iter::once(&c.goal)
                        .chain(c.sent.iter())
                        .map(|goal| TaskBlob { driver: c.driver.clone(), pipeline: Vec::new(), goal: goal.clone() })
                })
                .find(|blob| blob.task_hash() == wanted)
        };
        // The problem of a Partition of a recorded tree.
        let leaf = || {
            self.splits.values().find_map(|s| {
                s.tree.leaves().into_iter().find_map(|(_, assumptions)| {
                    let goal = partition::problem(&s.print, &assumptions)?;
                    let blob =
                        TaskBlob { driver: s.tree.driver_hash.clone(), pipeline: s.tree.pipeline_hash.clone(), goal };
                    (blob.task_hash() == wanted).then_some(blob)
                })
            })
        };
        if let Some(blob) = print.or_else(leaf).or_else(certified) {
            self.trace.send(&mut self.env, peer, &Message::Blob(blob));
        }
    }

    /// Whether the race of a Job goes on: also when the Job was cancelled at
    /// the Race deadline, and the race waits for a certificate.
    fn waits(&self, job: &OpenJob) -> bool {
        self.state.as_ref().is_some_and(|s| s.calls.iter().any(|c| c.rid == job.call))
    }

    /// Whether a Worker runs the prover on a file with the extension of
    /// this Session's Driver of it. A Worker gives the input of a prover
    /// whose solver this system knows the extension of
    /// `dp_formats::cluster::input_extension` and no other, and a solver
    /// chooses the language that it reads by the extension. A Result does
    /// not state the extension of its run; it states the prover, under the
    /// Worker's tag. So a Result for such a prover is one of a run on the
    /// print as this Session's Driver means it only if the Driver has
    /// that extension. For another prover the extension is the word of
    /// the Worker's operator.
    fn runs_as_printed(&self, prover: &str) -> bool {
        let own = self.provers.as_ref().and_then(|p| p.get(prover)).map(|p| p.info.extension.as_str());
        match dp_formats::cluster::input_extension(prover) {
            Some(fixed) => own == Some(fixed),
            None => true,
        }
    }

    /// Submits Job number `seed` of the race of a call, with entry `config`
    /// of its configuration list, exactly as the project declares it (R2.1
    /// criterion 6).
    fn submit(&mut self, call: CallId, seed: u64, config: u64, hard: bool) -> Result<(), SessionError> {
        let (gid, call_prover, micros) = {
            let c = &self.calls[&call];
            (c.gid.clone(), c.prover.clone(), c.micros)
        };
        let planned = self.planned(&call_prover, config, hard);
        // The Partition that the machine made the Job for (R2.2 criterion
        // 21); zero: the whole Goal_Version.
        let leaf = self
            .state
            .as_ref()
            .and_then(|s| s.calls.iter().find(|c| c.rid == call))
            .and_then(|c| c.race.jobs.get(seed as usize))
            .map_or(0, |j| j.partition);
        let print = self.print_after(&gid, &planned.prover, &planned.config.pipeline)?;
        if !self.runs_as_printed(&planned.prover) {
            // No Worker runs this prover on a file as this project's
            // Driver names it: the Job goes to none.
            let not_sent = self.counts.entry("not sent: extension".to_string()).or_insert(0);
            *not_sent += 1;
            if *not_sent == 1 {
                eprintln!(
                    "dp-frontend: no Job of {} goes to the Cluster: its Driver names its input files otherwise than                      a Worker does",
                    planned.prover
                );
            }
            let now = self.now();
            self.inputs.push_back((Input::JobNotRun { now, rid: call, seed }, None));
            return Ok(());
        }
        let print = match (leaf, print.filter(|(printed, _)| printed.tasks == 1)) {
            (0, print) => print.map(|(printed, task_hash)| (printed.bytes, task_hash, None)),
            // The problem of the Partition: the print that was split, which
            // is this Solver_Configuration's print (R3.5 criterion 9),
            // with the Partition_Assumptions of the recorded tree.
            (p, Some((printed, _))) => self.splits.get(&gid).filter(|s| s.print == printed.bytes).and_then(|s| {
                let assumptions = s.tree.assumptions(p)?;
                let problem = partition::problem(&s.print, &assumptions)?;
                let task_hash = accept::partition_task_hash(&s.tree, &s.print, p)?;
                Some((problem, task_hash, Some(JobPartition { id: p, assumptions })))
            }),
            (_, None) => None,
        };
        let Some((printed, task_hash, partition)) = print else {
            // This member does not print the Goal as one task, or there is
            // no such Partition of its print.
            let now = self.now();
            self.inputs.push_back((Input::JobNotRun { now, rid: call, seed }, None));
            return Ok(());
        };
        let of_leaf = partition.as_ref().map(|p| p.id);
        if let Some(p) = of_leaf {
            self.leaf_jobs.insert((call, seed), p);
        }
        let (goal, goal_hash) = self.goal_version(&gid);
        let prover = self.prover(&planned.prover)?;
        let driver = prover.info.digest.clone().into_bytes();
        let job = Job {
            partition,
            kind: JobKind::Prove,
            job_id: format!("{}/{call}/{seed}", self.session_id),
            goal: goal.clone(),
            goal_hash,
            prover: planned.prover.clone(),
            binaries: self.lock.listed(solver_name(&planned.prover), &prover.version),
            task_hash,
            extension: prover.info.extension.clone(),
            micros,
            seed: planned.seed,
            config: planned.config.clone(),
            // R3.1 criteria 1 and 2: with the within-goal sharing option the
            // Job exchanges Lemmas with the other Jobs of its Goal_Version
            // that run on the same print, and it may import. The base
            // problem is the print itself: a Goal has no Partitions here.
            // The option of this build lists every Solver_Configuration as
            // importing; a Job of Alt-Ergo has no import mark all the same
            // and is submitted as a Job without exchange (criterion 18).
            // So is a Job for a Partition in this build: no Lemma with a
            // Partition_Assumption in its Dependency_Set is ever offered.
            sharing: (of_leaf.is_none()
                && dp_core::forward::import_mark(
                    self.sharing,
                    true,
                    dp_formats::cluster::names_alt_ergo(&planned.prover),
                ))
            .then(|| dp_formats::cluster::JobSharing {
                session: self.session_id.clone(),
                base_task_hash: task_hash,
                group: None,
                import: true,
            }),
        };
        let job_id = job.job_id.clone();
        // A failed send shows up as a closed connection.
        if let Some(peer) = self.coordinator() {
            let pipeline = planned.config.pipeline_hash();
            self.send_job(peer, job, &driver, pipeline, &printed);
            self.jobs.insert(job_id, OpenJob { call, seed, config, planned, goal, partition: of_leaf, cancelled: false });
        }
        Ok(())
    }

    /// Splits the Goal of a call into Partitions (R3.5 criterion 1) and
    /// tells the machine, for every entry of the Portfolio, the Driver
    /// hash and the Transformation_Pipeline hash of its print beside those
    /// of the recorded tree: the machine makes the Jobs for the Partitions
    /// only for an entry that has the tree's (criterion 9), and an entry
    /// that is skipped for that reason is logged here.
    fn split(&mut self, call: CallId) -> Result<(), SessionError> {
        let Some(depth) = self.partitioning else { return Ok(()) };
        let Some((gid, call_prover)) = self.calls.get(&call).map(|c| (c.gid.clone(), c.prover.clone())) else {
            return Ok(());
        };
        if !self.splits.contains_key(&gid) {
            let Some(split) = self.split_goal(&gid, depth)? else { return Ok(()) };
            self.splits.insert(gid.clone(), split);
        }
        let split = &self.splits[&gid];
        let (tree_driver, tree_pipeline) = (split.tree.driver_hash.clone(), split.tree.pipeline_hash.clone());
        let leaves = split.tree.leaves().len() as u64;
        let of = |bytes: &[u8]| core_hash(hash::sha256(bytes));
        let tree = Tree { driver: of(&tree_driver), pipeline: of(&tree_pipeline) };
        let now = self.now();
        for config in 0..self.portfolio.len() as u64 {
            let planned = self.planned(&call_prover, config, true);
            let driver = self
                .provers
                .as_ref()
                .and_then(|p| p.get(&planned.prover))
                .map(|p| p.info.digest.clone().into_bytes())
                .unwrap_or_default();
            let pipeline = planned.config.pipeline_hash();
            if driver != tree_driver || pipeline != tree_pipeline {
                eprintln!(
                    "dp-frontend: goal {gid}: the Solver_Configuration {:?} is skipped for the Partition tree: its \
                     Driver or its Transformation_Pipeline is not the one that the tree records",
                    planned.config.name
                );
            }
            self.inputs.push_back((
                Input::Partitions { now, rid: call, leaves, config, tree, driver: of(&driver), pipeline: of(&pipeline) },
                None,
            ));
        }
        Ok(())
    }

    /// The Partition tree of a Goal, recorded (R3.5 criterion 1): on the
    /// certifying print of the proof producer, so that the leaf proofs
    /// and the Composed_Certificate are about one text. The tree is also
    /// written to the directory `.dp-partitions` of the project, under its
    /// hash, which `proof.json` names (R2.3 criterion 6). Nothing for a
    /// Goal that is not split; the reason is logged.
    fn split_goal(&mut self, gid: &str, depth: usize) -> Result<Option<Split>, SessionError> {
        let listed = self.certification.as_ref().map(|c| c.producers.clone()).unwrap_or_default();
        self.load_provers()?;
        let provers = self.provers.as_ref().expect("loaded");
        let producer = listed.iter().find_map(|entry| {
            provers.values().find(|p| {
                let prover = p.info.prover.as_str();
                prover == entry.prover || prover.split_once('@').is_some_and(|(name, _)| name == entry.prover)
            })
        });
        let Some((prover, driver)) = producer.map(|p| (p.info.prover.clone(), p.info.digest.clone().into_bytes())) else {
            eprintln!("dp-frontend: goal {gid}: not split: no prover of the proof-producer list is a prover of the project");
            return Ok(None);
        };
        let print = self.print_after(gid, &prover, &dp_cert::pipeline())?;
        let Some((printed, _)) = print.filter(|(printed, _)| printed.tasks == 1) else {
            eprintln!("dp-frontend: goal {gid}: not split: it has no certifying print of one task");
            return Ok(None);
        };
        let limit = self.certification.as_ref().map_or(dp_cert::PROOF_LIMIT as usize, |c| c.proof_limit);
        let literals = split::literals(&printed.bytes, depth, limit);
        let (goal, goal_hash) = self.goal_version(gid);
        let tree = split::tree(&goal, goal_hash, &driver, &dp_cert::pipeline_hash(), &literals)
            // Every Partition has a problem: the print has a `check-sat`
            // line, where the Partition_Assumptions go.
            .filter(|_| partition::problem(&printed.bytes, &[]).is_some());
        let Some(tree) = tree else {
            eprintln!("dp-frontend: goal {gid}: not split: its print has no literal to split on");
            return Ok(None);
        };
        let tree_hash = tree.hash();
        let path = self.dir.join(".dp-partitions").join(tree_hash.to_hex());
        if let Err(e) = self.env.write_file(&path, &tree.print()) {
            eprintln!("dp-frontend: goal {gid}: the Partition tree could not be written to {}: {e}", path.display());
        }
        eprintln!(
            "dp-frontend: goal {gid}: split into {} Partitions on {}; Partition tree {}",
            tree.leaves().len(),
            literals.iter().map(|l| String::from_utf8_lossy(l).into_owned()).collect::<Vec<_>>().join(", "),
            tree_hash.to_hex()
        );
        Ok(Some(Split { tree, tree_hash, prover, print: printed.bytes }))
    }

    fn hello(&mut self, peer: Peer) {
        self.trace.send(&mut self.env, peer, &Message::FrontEndHello { session: self.session_id.clone() });
    }

    /// The connection to the Coordinator is gone. Without a silence limit
    /// the Cluster is lost with it; with one, the Session connects again
    /// until the machine finds that the Coordinator was silent for too long.
    fn connection_lost(&mut self) {
        let Some(peer) = self.cluster.take() else { return };
        self.env.close(peer);
        self.jobs.clear();
        let now = self.now();
        let address = self.address.as_deref().unwrap_or_default();
        if self.silence_limit == 0 {
            eprintln!("dp-frontend: the Coordinator at {address} is gone; {}", self.fallback);
            self.inputs.push_back((Input::ClusterLost { now }, None));
        } else if self.welcomed {
            eprintln!("dp-frontend: the connection to the Coordinator at {address} is gone; connecting again");
            self.welcomed = false;
            self.reconnect_at = Some(now);
        } else {
            // Whatever is there took the connection and did not welcome the
            // Session: the next attempt waits, as after a refused one.
            if self.connection == 0 {
                eprintln!("dp-frontend: the Coordinator at {address} closed the connection; connecting again");
            }
            self.reconnect_at = Some(now + self.reconnect_wait());
        }
    }

    /// Some ten attempts fit into the silence limit.
    fn reconnect_wait(&self) -> u64 {
        (self.silence_limit / 10).max(1)
    }

    /// Makes the connection again when an attempt is due. An attempt holds
    /// the Session for a short time only: the solvers of this machine go on
    /// and end meanwhile.
    fn reconnect(&mut self) {
        let now = self.now();
        let (Some(at), Some(address)) = (self.reconnect_at, &self.address) else { return };
        if now < at {
            return;
        }
        match self.env.connect(address, self.connect_limit.min(Duration::from_millis(200))) {
            Ok(peer) => {
                self.cluster = Some(peer);
                self.reconnect_at = None;
                self.connection += 1;
                self.blobs.clear();
                self.hello(peer);
            }
            Err(_) => self.reconnect_at = Some(now + self.reconnect_wait()),
        }
    }

    fn perform(&mut self, effect: Effect, finished: &Option<Finished>) -> Result<(), SessionError> {
        match effect {
            Effect::Print { rid } => {
                self.load_provers()?;
                let (gid, prover) = {
                    let c = &self.calls[&rid];
                    (c.gid.clone(), c.prover.clone())
                };
                self.prover(&prover)?;
                let (printed, _) = self.print_local(&gid, &prover)?;
                // A call whose entry was a miss is run.
                if printed.tasks == 1 && !self.missed.contains(&rid) {
                    if let Some((input, finished)) = self.cache_lookup(rid)? {
                        self.inputs.push_front((input, Some(finished)));
                        return Ok(());
                    }
                } else if printed.tasks != 1 {
                    eprintln!(
                        "dp-frontend: goal {gid} with {prover}: the pipeline yields {} tasks; not run",
                        printed.tasks
                    );
                }
                let now = self.now();
                self.inputs.push_front((
                    Input::PrintFacts { now, rid, task_count: u64::from(printed.tasks) },
                    None,
                ));
                Ok(())
            }
            Effect::StartLocal { rid } => self.start_local(rid),
            Effect::Submit { rid, seed, config, hard } => self.submit(rid, seed, config, hard),
            Effect::Split { rid } => self.split(rid),
            Effect::CancelLocal { rid } => {
                if self.local.remove(&rid).is_some() {
                    self.env.kill(rid);
                }
                Ok(())
            }
            Effect::CancelJob { rid, seed } => {
                let job_id = format!("{}/{rid}/{seed}", self.session_id);
                if let Some(job) = self.jobs.get_mut(&job_id).filter(|job| !job.cancelled) {
                    job.cancelled = true;
                    if let Some(peer) = &self.cluster {
                        self.trace.send(&mut self.env, *peer, &Message::Cancel { job_id });
                    }
                }
                Ok(())
            }
            Effect::Certify { rid, run, local } => self.cert_begin(rid, run, local),
            Effect::Check { rid, run } => self.cert_check(rid, run),
            Effect::CancelCertificate { rid, run } => {
                self.cert_abort(rid, run);
                Ok(())
            }
            Effect::Beat => {
                if let Some(peer) = self.cluster {
                    // Without a welcome, the hello may have been lost.
                    if self.welcomed {
                        self.trace.send(&mut self.env, peer, &Message::Heartbeat);
                    } else {
                        self.hello(peer);
                    }
                }
                Ok(())
            }
            // The machine has already moved the calls home.
            Effect::LeaveCluster => {
                if let Some(peer) = self.cluster.take() {
                    self.env.close(peer);
                }
                self.reconnect_at = None;
                let address = self.address.as_deref().unwrap_or_default();
                eprintln!("dp-frontend: the Coordinator at {address} is silent; {}", self.fallback);
                self.jobs.clear();
                Ok(())
            }
            Effect::Answer { rid, reply } => {
                let Some(call) = self.calls.remove(&rid) else { return Ok(()) };
                self.call_ids.remove(&call.rid);
                // The time of the run that settled the call, if this step
                // concluded one.
                let spent = finished.as_ref().filter(|f| f.call == rid).map_or(0, |f| f.micros);
                let result = match reply {
                    Reply::Valid => ProverResult::Valid { micros: spent },
                    Reply::Unknown => ProverResult::Unknown { micros: spent },
                    Reply::Timeout => ProverResult::Timeout { micros: call.micros },
                    Reply::Failed => ProverResult::Failed,
                    Reply::NoResult => ProverResult::NoResult,
                };
                let answer = ToWhy3find::Answer { rid: call.rid.clone(), result };
                let measured = self.matrix.open.get(&call.gid).is_some_and(|n| *n > 0);
                let gid = call.gid.clone();
                // Results of its race that are still to come are for it.
                self.past.insert(rid, call);
                if measured {
                    self.matrix.held.push((gid, answer));
                    return Ok(());
                }
                Ok(self.bridge.send(&answer)?)
            }
        }
    }

    // ---- Certification (R5) -------------------------------------------------
    //
    // A certificate is produced by cvc5, on a Worker when there is a Cluster
    // and otherwise here, and then checked here by the pinned checker with
    // the Front_End's own print of the Goal as the reference. Both runs go
    // on beside the solver runs. Nothing of what a Worker sends is trusted:
    // a wrong or forged proof fails the check. dp-core gives the label from
    // the facts that this code establishes.

    fn cert_finish(&mut self, cert: Cert) {
        let now = self.now();
        self.inputs.push_back((Input::Certificate { now, rid: cert.call, run: cert.asked_by, facts: cert.facts }, None));
    }

    fn cert_index(&self, task_hash: Hash) -> PathBuf {
        self.dir.join(".dp-certs").join("by-task").join(task_hash.to_hex())
    }

    /// Starts the certification of the Goal of a call, which `asked_by` asks
    /// for.
    /// `local`: the proof producer runs on this machine, also when there is
    /// a Cluster (R1.2 criterion 8).
    fn cert_begin(&mut self, call: CallId, asked_by: Run, local: bool) -> Result<(), SessionError> {
        // The one certification of the leaf-Result set of the call is
        // asked for by a Job for a Partition (R5.1).
        if matches!(asked_by, Run::Job(job) if self.leaf_jobs.contains_key(&(call, job))) {
            return self.cert_leaves(call, asked_by, local);
        }
        match self.imported.remove(&cert_key(call, asked_by)) {
            Some(of) => self.resolve_begin(call, asked_by, local, of),
            None => self.cert_start(call, asked_by, local, None),
        }
    }

    /// How many certifications ended in each way, by the words of the
    /// Session's summary.
    pub fn cert_sources(&self) -> &BTreeMap<&'static str, u64> {
        &self.cert_sources
    }

    /// The Result has no certificate, for its imports: it is unchecked,
    /// and the reason category is logged (R3.4 criterion 10, R5.1
    /// criterion 5).
    fn unchecked_for_imports(&mut self, call: CallId, asked_by: Run, reason: &str) {
        let gid = self.calls.get(&call).map(|c| c.gid.clone()).unwrap_or_default();
        eprintln!("dp-frontend: goal {gid}: no certificate for a Result with imports, it is unchecked: {reason}");
        *self.cert_sources.entry("refused for its imports").or_insert(0) += 1;
        let facts = verdict::CheckFacts {
            produced: false,
            checker_pinned: false,
            signature_pinned: false,
            bound_to_local_print: false,
            accepted: false,
            complete: false,
            stored: false,
            options_listed: false,
            assumptions_asserted: false,
            in_fragment: false,
        };
        let now = self.now();
        self.inputs.push_back((Input::Certificate { now, rid: call, run: asked_by, facts }, None));
    }

    /// Reads the imports of a Result from the Lemma_Pool, by identifier.
    fn resolve_begin(&mut self, call: CallId, asked_by: Run, local: bool, of: Imported) -> Result<(), SessionError> {
        let Some(pool) = self.pool() else {
            self.unchecked_for_imports(call, asked_by, "missing import (the Lemma_Pool cannot be reached)");
            return Ok(());
        };
        let (resolution, ask) = Resolution::new(of.imports.clone());
        for id in ask {
            self.env.send(pool, &Message::PoolRead { session: self.session_id.clone(), id });
        }
        let deadline = self.now().saturating_add(RESOLVE_MICROS);
        self.resolving.push(Resolving { call, asked_by, local, of, resolution, deadline });
        Ok(())
    }

    /// The import closure of a Result is here: the re-admission pass, with
    /// a target from this Session's own print of the Goal for the Job (R4.1
    /// criterion 14), and then the certification.
    fn resolved(&mut self, done: Resolving) -> Result<(), SessionError> {
        let Resolving { call, asked_by, local, of, resolution, .. } = done;
        let Some(gid) = self.calls.get(&call).map(|c| c.gid.clone()) else { return Ok(()) };
        let Some((printed, _)) = self.print_after(&gid, &of.prover, &of.pipeline)? else {
            self.unchecked_for_imports(call, asked_by, "re-admission: no local print");
            return Ok(());
        };
        let (goal, goal_hash) = self.goal_version(&gid);
        let driver = self.prover(&of.prover)?.info.digest.clone().into_bytes();
        let pipeline = hash::pipeline_hash(&of.pipeline);
        let revoked: Vec<(String, [u8; 32])> = self.authority.revoked().iter().cloned().collect();
        let passed = imports::readmit_local(
            &resolution,
            &imports::LocalPrint {
                print: &printed.bytes,
                goal: &goal,
                goal_hash,
                driver_hash: &driver,
                pipeline_hash: &pipeline,
            },
            &of.job_id,
            &self.authority.registry(),
            &revoked,
        );
        match passed {
            Ok(()) => self.cert_start(call, asked_by, local, Some(&resolution)),
            Err(reason) => {
                self.unchecked_for_imports(call, asked_by, &reason);
                Ok(())
            }
        }
    }

    /// The Results whose imports the Lemma_Pool did not send in time, or
    /// all of them when the Lemma_Pool is gone, are unchecked.
    fn resolve_fallback(&mut self, all: bool) {
        let now = self.now();
        let (late, waiting): (Vec<Resolving>, Vec<Resolving>) =
            std::mem::take(&mut self.resolving).into_iter().partition(|r| all || now >= r.deadline);
        self.resolving = waiting;
        for r in late {
            self.unchecked_for_imports(r.call, r.asked_by, "missing import (the Lemma_Pool did not answer)");
        }
    }

    /// The certification itself: of a Result without imports, or of one
    /// whose imports passed the re-admission pass.
    fn cert_start(
        &mut self,
        call: CallId,
        asked_by: Run,
        local: bool,
        imports: Option<&Resolution>,
    ) -> Result<(), SessionError> {
        let facts = verdict::CheckFacts {
            produced: false,
            checker_pinned: false,
            signature_pinned: false,
            bound_to_local_print: false,
            accepted: false,
            complete: false,
            stored: false,
            options_listed: false,
            assumptions_asserted: false,
            in_fragment: false,
        };
        let now = self.now();
        let refuse = |session: &mut Self| {
            session.inputs.push_back((Input::Certificate { now, rid: call, run: asked_by, facts }, None));
            Ok(())
        };
        let Some((gid, micros)) = self.calls.get(&call).map(|c| (c.gid.clone(), c.micros)) else {
            return refuse(self);
        };
        // The proof producer is the first entry of the proof-producer list
        // whose prover the project has (R5.1 criterion 11). It is not
        // trusted. With an empty list
        // no proof is asked for, and the Result is unchecked (criterion 4).
        let listed = self.certification.as_ref().map(|c| c.producers.clone()).unwrap_or_default();
        if listed.is_empty() {
            eprintln!("dp-frontend: goal {gid}: no certificate, the proof-producer list is empty");
            return refuse(self);
        }
        self.load_provers()?;
        let provers = self.provers.as_ref().expect("loaded");
        let chosen = listed.iter().find_map(|entry| {
            let found = provers.values().find(|p| {
                let prover = p.info.prover.as_str();
                prover == entry.prover || prover.split_once('@').is_some_and(|(name, _)| name == entry.prover)
            })?;
            Some(found)
        });
        let Some(producer) = chosen else {
            eprintln!("dp-frontend: goal {gid}: no certificate, no prover of the proof-producer list is a prover of the project");
            return refuse(self);
        };
        let (prover, exe, program, extension, driver) = (
            producer.info.prover.clone(),
            producer.exe.clone(),
            producer.program.clone(),
            producer.info.extension.clone(),
            producer.info.digest.clone().into_bytes(),
        );
        // The certifying print: the producer's Driver after the pipeline of
        // certification. It is this Session's own print, as every reference.
        let t = Instant::now();
        let printed = match self.bridge.print(&gid, &prover, &dp_cert::pipeline()) {
            Ok(printed) => printed,
            // Why3 cannot apply the pipeline to this Goal: no certificate,
            // and the Session goes on.
            Err(BridgeError::Refused(reason)) => {
                eprintln!("dp-frontend: goal {gid}: no certificate, the certifying print failed: {reason}");
                return refuse(self);
            }
            Err(e) => return Err(e.into()),
        };
        *self.spent.entry("print").or_default() += t.elapsed();
        let task_hash = hash::task_hash(&printed.bytes, &driver, &dp_cert::pipeline_hash());
        if printed.tasks != 1 {
            return refuse(self);
        }
        // R5.1 criterion 3: the extended problem of a Result with imports
        // is this print with the Lemma texts that were read by identifier,
        // each in the symbols that this print declares under its
        // Canonical_Names.
        let extended = imports.map(|resolution| {
            let (goal_path, _) = self.goal_version(&gid);
            let pipeline = hash::pipeline_hash(&dp_cert::pipeline());
            let canon = dp_canon::canonicalize(&dp_canon::Input {
                print: &printed.bytes,
                partitions: &[],
                goal_path: &goal_path,
                driver_hash: &driver,
                pipeline_hash: &pipeline,
            });
            let extended = match &canon {
                Ok(map) => Extended::new(&printed.bytes, map, resolution.imports(), resolution.closure()),
                Err(failure) => Extended::plain(&printed.bytes, resolution.imports(), resolution.closure(), &failure.to_string()),
            };
            for (id, why) in &extended.left_out {
                eprintln!(
                    "dp-frontend: goal {gid}: the imported Lemma {} is not in the extended problem: {why}",
                    id.to_hex()
                );
            }
            extended
        });
        let problem = extended.as_ref().map_or_else(|| printed.bytes.clone(), |e| e.problem.clone());
        let mut cert = Cert {
            call,
            asked_by,
            gid,
            prover,
            exe,
            program,
            goal: printed.bytes,
            extension,
            task_hash,
            index: hash::task_hash(&problem, &driver, &dp_cert::pipeline_hash()),
            driver,
            micros: micros.max(1_000_000),
            stage: CertStage::Producing { run: None, job: None, deadline: 0 },
            // The reference of the check is this print, and nothing else.
            facts: verdict::CheckFacts { bound_to_local_print: true, ..facts },
            problem,
            extended,
            imports: imports.map(|r| r.imports().to_vec()).unwrap_or_default(),
            sent: Vec::new(),
        };
        let stored = self.cert_stored(&cert);
        match stored {
            Some(proof) => {
                *self.cert_sources.entry("from the store").or_insert(0) += 1;
                self.cert_proved(cert, proof)
            }
            None => {
                // One request for each Result: a proof Job while the Session
                // is connected and has not switched to the fallback, a run
                // on this machine otherwise and for the local certification
                // of R1.2 criterion 8 (R5.1 criterion 11).
                let on_cluster = !local && self.coordinator().is_some() && !self.state().fell_back;
                self.cert_produce(&mut cert, on_cluster)?;
                self.certs.push(cert);
                Ok(())
            }
        }
    }

    /// A certificate that an earlier Session stored for the problem of a
    /// certification saves the production, not the check: the store is
    /// not trusted.
    fn cert_stored(&mut self, cert: &Cert) -> Option<Vec<u8>> {
        let index = self.cert_index(cert.index);
        let store = self.dir.join(".dp-certs");
        let env = &mut self.env;
        env.read_file(&index)
            .ok()
            .and_then(|hex| dp_formats::cluster::from_hex::<32>(&String::from_utf8(hex).ok()?))
            .and_then(|content| {
                dp_cert::Certificate::load_with(&store, Hash(content), &mut |path| env.read_file(path)).ok()
            })
            // R5.3 criterion 8: the input that the stored certificate
            // records is this print, by Task_Hash and byte for byte.
            .filter(|stored| {
                stored.task_hash == cert.task_hash && stored.goal == cert.goal && stored.prover == cert.prover
            })
            .map(|stored| stored.proof)
    }

    /// Starts the proof producer of a certification on its problem.
    fn cert_produce(&mut self, cert: &mut Cert, on_cluster: bool) -> Result<(), SessionError> {
        let problem = cert.problem.clone();
        let (run, job, deadline) = self.produce(cert, &problem, "", on_cluster)?;
        cert.stage = CertStage::Producing { run, job, deadline };
        Ok(())
    }

    /// Starts the proof producer on a problem of a certification: on a
    /// Worker, or on this machine. `part` ends the identifier of the proof
    /// Job: nothing for the problem of the certification itself,
    /// `/lemma/k` for the Lemma problem of the Lemma with number `k` in
    /// the obligation, `/leaf/p` for the problem of the leaf Partition `p`.
    fn produce(
        &mut self,
        cert: &mut Cert,
        problem: &[u8],
        part: &str,
        on_cluster: bool,
    ) -> Result<(Option<u64>, Option<String>, u64), SessionError> {
        if let (true, Some(peer)) = (on_cluster, self.coordinator()) {
            let (goal, goal_hash) = self.goal_version(&cert.gid);
            let mut job_id = match cert.asked_by {
                Run::Own => format!("{}/cert/{}", self.session_id, cert.call),
                Run::Job(job) => format!("{}/cert/{}/{job}", self.session_id, cert.call),
            };
            job_id.push_str(part);
            let job = Job {
                // A proof Job is for a problem as it is; that it is the
                // problem of a Partition is the Front_End's own business.
                partition: None,
                kind: JobKind::Certify,
                job_id,
                goal,
                goal_hash,
                prover: cert.prover.clone(),
                binaries: {
                    let version = self.prover(&cert.prover)?.version.clone();
                    self.lock.listed(solver_name(&cert.prover), &version)
                },
                // Of the problem as it travels: the pipeline is the
                // Front_End's own business.
                task_hash: hash::task_hash(problem, &cert.driver, b""),
                extension: cert.extension.clone(),
                micros: cert.micros,
                seed: None,
                config: self.own(&cert.prover, None).config,
                sharing: None,
            };
            let job_id = job.job_id.clone();
            self.send_job(peer, job, &cert.driver, Vec::new(), problem);
            if problem != cert.goal.as_slice() {
                cert.sent.push(problem.to_vec());
            }
            let deadline = self.now().saturating_add(2 * cert.micros).saturating_add(self.job_margin);
            return Ok((None, Some(job_id), deadline));
        }
        self.cert_runs += 1;
        let run = CERT_BASE + self.cert_runs;
        let velocity = self.velocity(&cert.prover)?;
        let mut spec = RunSpec::solver(
            dp_cert::proof_command(&cert.program),
            problem.to_vec(),
            cert.extension.clone(),
            calibration::scale(cert.micros, velocity).max(1),
        );
        spec.output_limit = self.certification.as_ref().map_or(dp_cert::PROOF_LIMIT as usize, |c| c.proof_limit);
        self.env.start(run, &cert.exe, &spec)?;
        Ok((Some(run), None, 0))
    }

    /// The target proof of a Result with imports is there (R5.1 criterion
    /// 2): a proof that assumes none of them is the certificate; for one
    /// that does, the proof producer runs on the Lemma problem of every
    /// Lemma of the obligation.
    fn cert_target(&mut self, mut cert: Cert, target: Vec<u8>) -> Result<(), SessionError> {
        let (Some(certification), Some(extended)) = (self.certification.clone(), cert.extended.clone()) else {
            return self.cert_proved(cert, target);
        };
        let obligation = match extended.obligation(&target, &certification.rules, certification.proof_limit) {
            Ok(obligation) => obligation,
            Err(reason) => {
                eprintln!("dp-frontend: goal {}: no certificate, the target proof is not taken: {reason}", cert.gid);
                self.cert_finish(cert);
                return Ok(());
            }
        };
        if obligation.is_empty() {
            return self.cert_proved(cert, target);
        }
        let on_cluster = self.coordinator().is_some() && !self.state().fell_back;
        let mut waiting = Vec::new();
        for (k, id) in obligation.iter().enumerate() {
            let started = match extended.lemma_problem(id) {
                Some(problem) => self.produce(&mut cert, &problem, &format!("/lemma/{k}"), on_cluster).map(Some),
                None => Ok(None),
            };
            match started {
                Ok(Some((run, job, deadline))) => waiting.push(LemmaRun { id: *id, run, job, deadline }),
                Ok(None) | Err(_) => {
                    eprintln!(
                        "dp-frontend: goal {}: no certificate, no Lemma proof can be asked for the Lemma {}",
                        cert.gid,
                        id.to_hex()
                    );
                    self.lemma_runs_stop(waiting);
                    self.cert_finish(cert);
                    return started.map(|_| ());
                }
            }
        }
        *self.cert_sources.entry("with Lemma proofs").or_insert(0) += 1;
        cert.stage = CertStage::Lemmas { target, waiting, proofs: Vec::new() };
        self.certs.push(cert);
        Ok(())
    }

    /// Stops the proof-producing runs on Lemma problems.
    fn lemma_runs_stop(&mut self, waiting: Vec<LemmaRun>) {
        self.runs_stop(waiting.into_iter().map(|l| (l.run, l.job)).collect());
    }

    /// Stops proof-producing runs: those on this machine, and the proof
    /// Jobs.
    fn runs_stop(&mut self, runs: Vec<(Option<u64>, Option<String>)>) {
        for (run, job) in runs {
            if let Some(run) = run {
                self.env.kill(run);
            }
            if let (Some(job_id), Some(peer)) = (job, &self.cluster) {
                self.trace.send(&mut self.env, *peer, &Message::Cancel { job_id });
            }
        }
    }

    /// Starts the one certification of the leaf-Result set of a call (R5.1;
    /// R3.5 criterion 2): the proof producer proves the problem of every
    /// leaf Partition of the recorded tree, each built from this Session's
    /// own print and the tree and from nothing that a Result carries (R5.1
    /// criterion 3), and the composer joins the proofs by the case
    /// analysis over the tree (R5.2 criteria 10 and 11). The reference of
    /// the check is the print of the Goal, with no Partition_Assumption.
    fn cert_leaves(&mut self, call: CallId, asked_by: Run, local: bool) -> Result<(), SessionError> {
        let facts = verdict::CheckFacts {
            produced: false,
            checker_pinned: false,
            signature_pinned: false,
            bound_to_local_print: false,
            accepted: false,
            complete: false,
            stored: false,
            options_listed: false,
            assumptions_asserted: false,
            in_fragment: false,
        };
        let now = self.now();
        let refuse = |session: &mut Self| {
            session.inputs.push_back((Input::Certificate { now, rid: call, run: asked_by, facts }, None));
            Ok(())
        };
        let Some((gid, micros)) = self.calls.get(&call).map(|c| (c.gid.clone(), c.micros)) else {
            return refuse(self);
        };
        let Some(split) = self.splits.get(&gid) else {
            return refuse(self);
        };
        let (tree, prover, goal) = (split.tree.clone(), split.prover.clone(), split.print.clone());
        // R5.2 criterion 12, step 7 of the composition plan: the leaf
        // Partitions with a Result that reports a proof are exactly the
        // leaves of the recorded tree. Otherwise no proof is asked for.
        let leaves = tree.leaves();
        let of_tree: Vec<u64> = leaves.iter().map(|(id, _)| *id).collect();
        let proved: BTreeSet<u64> = self
            .state()
            .calls
            .iter()
            .find(|c| c.rid == call)
            .map(|c| {
                let awaiting = c.race.jobs.iter().filter(|j| j.partition != 0 && j.status == JobStatus::Awaiting);
                awaiting.map(|j| j.partition).collect()
            })
            .unwrap_or_default();
        let proved: Vec<u64> = proved.into_iter().collect();
        if dp_core::compose_plan::cover_plan(&of_tree, &proved).is_some() {
            eprintln!(
                "dp-frontend: goal {gid}: no certificate for its leaf Results: {}: the Partition tree has the leaves \
                 {of_tree:?}, and a Result reports a proof for {proved:?}",
                dp_cert::partition::INCOMPLETE_COVER
            );
            *self.cert_sources.entry("refused for an incomplete cover").or_insert(0) += 1;
            return refuse(self);
        }
        let (exe, program, extension, driver) = {
            let p = self.prover(&prover)?;
            (p.exe.clone(), p.program.clone(), p.info.extension.clone(), p.info.digest.clone().into_bytes())
        };
        // What the certificate is stored under: the print with the tree.
        let problem = [goal.as_slice(), tree.print().as_slice()].concat();
        let mut cert = Cert {
            call,
            asked_by,
            gid: gid.clone(),
            prover,
            exe,
            program,
            task_hash: hash::task_hash(&goal, &driver, &dp_cert::pipeline_hash()),
            index: hash::task_hash(&problem, &driver, &dp_cert::pipeline_hash()),
            goal,
            extension,
            driver,
            micros: micros.max(1_000_000),
            stage: NO_STAGE,
            // The reference of the check is the print of the Goal.
            facts: verdict::CheckFacts { bound_to_local_print: true, ..facts },
            problem,
            extended: None,
            imports: Vec::new(),
            sent: Vec::new(),
        };
        if let Some(proof) = self.cert_stored(&cert) {
            *self.cert_sources.entry("from the store").or_insert(0) += 1;
            return self.cert_proved(cert, proof);
        }
        let on_cluster = !local && self.coordinator().is_some() && !self.state().fell_back;
        let mut waiting: Vec<LeafRun> = Vec::new();
        for (leaf, assumptions) in &leaves {
            let started = match partition::problem(&cert.goal, assumptions) {
                Some(problem) => self.produce(&mut cert, &problem, &format!("/leaf/{leaf}"), on_cluster).map(Some),
                None => Ok(None),
            };
            match started {
                Ok(Some((run, job, deadline))) => waiting.push(LeafRun { leaf: *leaf, run, job, deadline }),
                Ok(None) | Err(_) => {
                    eprintln!("dp-frontend: goal {gid}: no certificate, no proof can be asked for the Partition {leaf}");
                    self.runs_stop(waiting.into_iter().map(|l| (l.run, l.job)).collect());
                    self.cert_finish(cert);
                    return started.map(|_| ());
                }
            }
        }
        *self.cert_sources.entry("for leaf-Result sets").or_insert(0) += 1;
        cert.stage = CertStage::Leaves { tree, waiting, proofs: BTreeMap::new() };
        self.certs.push(cert);
        Ok(())
    }

    /// A proof-producing run on the problem of a leaf Partition ended:
    /// `output` is what the producer printed, if it ran to its end. With
    /// the last leaf proof the certificate is composed (R5.2 criteria 10
    /// and 11); without one of them the leaf-Result set is unchecked (R5.1
    /// criterion 4).
    fn leaf_proof_ended(&mut self, mut cert: Cert, at: usize, output: Option<Vec<u8>>) -> Result<(), SessionError> {
        let CertStage::Leaves { tree, mut waiting, mut proofs } = std::mem::replace(&mut cert.stage, NO_STAGE) else {
            unreachable!("a certification that waits for leaf proofs")
        };
        let leaf = waiting.remove(at);
        let limit = self.certification.as_ref().map_or(dp_cert::PROOF_LIMIT as usize, |c| c.proof_limit);
        let Some(proof) = output.as_deref().filter(|o| o.len() < limit).and_then(dp_cert::extract_proof) else {
            eprintln!(
                "dp-frontend: goal {}: no certificate, {} produced no proof for the Partition {} (missing proof)",
                cert.gid, cert.prover, leaf.leaf
            );
            self.runs_stop(waiting.into_iter().map(|l| (l.run, l.job)).collect());
            self.cert_finish(cert);
            return Ok(());
        };
        proofs.insert(leaf.leaf, proof);
        if !waiting.is_empty() {
            cert.stage = CertStage::Leaves { tree, waiting, proofs };
            self.certs.push(cert);
            return Ok(());
        }
        match dp_cert::partition::compose_leaves(&tree, &proofs, limit) {
            Ok(certificate) => self.cert_proved(cert, certificate),
            Err(reason) => {
                eprintln!("dp-frontend: goal {}: no certificate for its leaf Results, {reason}", cert.gid);
                *self.cert_sources.entry("refused in composition").or_insert(0) += 1;
                self.cert_finish(cert);
                Ok(())
            }
        }
    }

    /// A proof-producing run on a Lemma problem ended: `output` is what the
    /// producer printed, if it ran to its end. With the last Lemma proof
    /// the certificate is composed (R5.2); without one of them the Result
    /// is unchecked (R5.1 criterion 4).
    fn lemma_proof_ended(&mut self, mut cert: Cert, at: usize, output: Option<Vec<u8>>) -> Result<(), SessionError> {
        let CertStage::Lemmas { target, mut waiting, mut proofs } = std::mem::replace(&mut cert.stage, NO_STAGE) else {
            unreachable!("a certification that waits for Lemma proofs")
        };
        let lemma = waiting.remove(at);
        let limit = self.certification.as_ref().map_or(dp_cert::PROOF_LIMIT as usize, |c| c.proof_limit);
        let Some(proof) = output.as_deref().filter(|o| o.len() < limit).and_then(dp_cert::extract_proof) else {
            eprintln!(
                "dp-frontend: goal {}: no certificate, {} produced no Lemma proof of the Lemma {} (missing proof)",
                cert.gid,
                cert.prover,
                lemma.id.to_hex()
            );
            self.lemma_runs_stop(waiting);
            self.cert_finish(cert);
            return Ok(());
        };
        proofs.push((lemma.id, proof));
        if !waiting.is_empty() {
            cert.stage = CertStage::Lemmas { target, waiting, proofs };
            self.certs.push(cert);
            return Ok(());
        }
        let composed = match (&cert.extended, self.certification.clone()) {
            (Some(extended), Some(certification)) => {
                extended.compose(&target, &proofs, &certification.rules, certification.proof_limit)
            }
            _ => Err("no extended problem".to_string()),
        };
        match composed {
            Ok(certificate) => self.cert_proved(cert, certificate),
            Err(reason) => {
                eprintln!("dp-frontend: goal {}: no certificate, {reason}", cert.gid);
                *self.cert_sources.entry("refused in composition").or_insert(0) += 1;
                self.cert_finish(cert);
                Ok(())
            }
        }
    }

    /// The proof producer answered: its proof goes to the checker.
    fn cert_produced(&mut self, cert: Cert, output: Option<Vec<u8>>) -> Result<(), SessionError> {
        // A proof at the size limit may be cut short; it is not taken.
        let limit = self.certification.as_ref().map_or(dp_cert::PROOF_LIMIT as usize, |c| c.proof_limit);
        match output.as_deref().filter(|o| o.len() < limit).and_then(dp_cert::extract_proof) {
            Some(proof) if cert.extended.as_ref().is_some_and(Extended::has_lemmas) => self.cert_target(cert, proof),
            Some(proof) => self.cert_proved(cert, proof),
            None => {
                let said = String::from_utf8_lossy(output.as_deref().unwrap_or_default());
                let said: String = said.trim().chars().take(200).collect();
                // The print is named by its Task_Hash, under which a
                // certificate for it would be stored.
                eprintln!(
                    "dp-frontend: goal {}: {} produced no certificate within the limits for the print {}: {said:?}",
                    cert.gid,
                    cert.prover,
                    cert.task_hash.to_hex()
                );
                self.cert_finish(cert);
                Ok(())
            }
        }
    }

    /// The proof of a certification is there. The machine decides whether it
    /// came in time, and then has it checked.
    fn cert_proved(&mut self, mut cert: Cert, proof: Vec<u8>) -> Result<(), SessionError> {
        let Some(certification) = self.certification.clone() else {
            self.cert_finish(cert);
            return Ok(());
        };
        // R5.3 criterion 19: a certificate outside the supported fragment
        // is not given to the checker, which would run it as a script; the
        // Result stays unchecked.
        cert.facts.in_fragment = dp_cert::fragment::in_fragment(&proof, &certification.rules);
        if !cert.facts.in_fragment {
            eprintln!(
                "dp-frontend: goal {}: the certificate has a banned command (it is not in the supported fragment): {}; it is not checked",
                cert.gid,
                dp_cert::fragment::banned(Format::Cpc, &proof, &certification.rules).unwrap_or_default()
            );
            *self.cert_sources.entry("refused for a banned command").or_insert(0) += 1;
            self.cert_finish(cert);
            return Ok(());
        }
        // Criterion 9, beside the checker's own reference check: what the
        // certificate assumes is asserted by this Session's print, as this
        // program reads both. A certificate that fails is not checked: no
        // answer of the checker could give it a label.
        match dp_cert::assumptions_asserted(Format::Cpc, &proof, &cert.goal, certification.proof_limit) {
            Ok(()) => cert.facts.assumptions_asserted = true,
            Err(reason) => {
                eprintln!("dp-frontend: goal {}: assumption mismatch, the certificate is not checked: {reason}", cert.gid);
                *self.cert_sources.entry("refused for an assumption mismatch").or_insert(0) += 1;
                self.cert_finish(cert);
                return Ok(());
            }
        }
        cert.facts.produced = true;
        cert.facts.complete = !dp_cert::has_trusted_step(&proof);
        let now = self.now();
        self.inputs.push_back((Input::Proof { now, rid: cert.call, run: cert.asked_by }, None));
        cert.stage = CertStage::Proved { proof };
        self.certs.push(cert);
        Ok(())
    }

    /// Starts the pinned checker on the proof of a certification.
    fn cert_check(&mut self, call: CallId, asked_by: Run) -> Result<(), SessionError> {
        let (Some(certification), Some(at)) = (
            self.certification.clone(),
            self.certs.iter().position(|c| {
                c.call == call && c.asked_by == asked_by && matches!(c.stage, CertStage::Proved { .. })
            }),
        ) else {
            return Ok(());
        };
        let mut cert = self.certs.remove(at);
        let CertStage::Proved { proof } = std::mem::replace(&mut cert.stage, NO_STAGE) else { unreachable!() };
        // The checker binary is hashed as it is about to run.
        let Ok((exe, checker_hash)) = self.env.solver_binary(&certification.ethos) else {
            self.cert_finish(cert);
            return Ok(());
        };
        let pinned = |kind: Kind, hash: Hash| self.lock.pins(kind, &self.platform).any(|(_, pin)| pin == hash);
        cert.facts.checker_pinned = pinned(Kind::Checker, checker_hash);
        cert.facts.signature_pinned = pinned(Kind::CheckerSignature, certification.signature_hash);
        // R7.7 criterion 4: a checker that is not the Lock_File's certifies
        // nothing, whatever it answers, and the mismatch is logged.
        if !cert.facts.checker_pinned {
            eprintln!(
                "dp-frontend: goal {}: checker mismatch: the binary of {} has the hash {}, which the Lock_File does not pin; its answer certifies nothing",
                cert.gid,
                certification.ethos,
                checker_hash.to_hex()
            );
        }
        if !cert.facts.signature_pinned {
            eprintln!(
                "dp-frontend: goal {}: checker mismatch: the signature files have the hash {}, which the Lock_File does not pin; the check certifies nothing",
                cert.gid,
                certification.signature_hash.to_hex()
            );
        }
        // Criteria 13 and 16: the options of this run are those of the
        // TCB_Document's entry, and none of them is banned.
        let signature = certification.signature.display().to_string();
        cert.facts.options_listed = dp_cert::options_listed(
            &dp_cert::check::check_arguments(&certification.signature, &certification.entry),
            &certification.entry,
            &signature,
            "%r",
        );
        if !cert.facts.options_listed {
            eprintln!("dp-frontend: goal {}: option mismatch, the checker is not run", cert.gid);
            self.cert_finish(cert);
            return Ok(());
        }
        self.cert_runs += 1;
        let run = CERT_BASE + self.cert_runs;
        let spec = RunSpec {
            command: dp_cert::check_command(&certification.ethos, &certification.signature, &certification.entry),
            input: proof.clone(),
            extension: ".cpc".to_string(),
            // Checking a proof is slower than finding it for some rules.
            micros: certification
                .check_micros
                .unwrap_or_else(|| cert.micros.saturating_mul(10).saturating_add(10_000_000)),
            reference: Some((cert.goal.clone(), cert.extension.clone())),
            output_limit: 1 << 16,
            channel: false,
        };
        self.env.start(run, &exe, &spec)?;
        cert.stage = CertStage::Checking { run, proof, checker_hash };
        self.certs.push(cert);
        Ok(())
    }

    /// A run of certification ended.
    fn cert_run_ended(&mut self, run: u64, done: dp_shell::env::RunEnd) -> Result<(), SessionError> {
        let Some(at) = self.certs.iter().position(|c| match &c.stage {
            CertStage::Producing { run: r, .. } => *r == Some(run),
            CertStage::Checking { run: r, .. } => *r == run,
            CertStage::Lemmas { waiting, .. } => waiting.iter().any(|l| l.run == Some(run)),
            CertStage::Leaves { waiting, .. } => waiting.iter().any(|l| l.run == Some(run)),
            CertStage::Proved { .. } => false,
        }) else {
            return Ok(());
        };
        let mut cert = self.certs.remove(at);
        if let CertStage::Leaves { waiting, .. } = &cert.stage {
            let leaf = waiting.iter().position(|l| l.run == Some(run)).expect("found above");
            return self.leaf_proof_ended(cert, leaf, (!done.timed_out).then_some(done.output));
        }
        if let CertStage::Lemmas { waiting, .. } = &cert.stage {
            let lemma = waiting.iter().position(|l| l.run == Some(run)).expect("found above");
            return self.lemma_proof_ended(cert, lemma, (!done.timed_out).then_some(done.output));
        }
        match std::mem::replace(&mut cert.stage, NO_STAGE) {
            CertStage::Proved { .. } | CertStage::Lemmas { .. } | CertStage::Leaves { .. } => {
                unreachable!("no run of this stage")
            }
            CertStage::Producing { .. } => {
                *self.cert_sources.entry("produced here").or_insert(0) += 1;
                self.cert_produced(cert, (!done.timed_out).then_some(done.output))
            }
            CertStage::Checking { proof, checker_hash, .. } => {
                // What the checker did is read by the checker-output table
                // of the TCB_Document. An acceptance with steps taken on
                // trust is an acceptance of a certificate that is not
                // complete: checked-incomplete. Either is stored (R5.4
                // criterion 1).
                let outcome = if done.timed_out {
                    dp_cert::CheckerOutcome::Reject
                } else {
                    dp_cert::outcome(done.status, &done.output)
                };
                cert.facts.accepted = outcome != dp_cert::CheckerOutcome::Reject;
                if outcome == dp_cert::CheckerOutcome::AcceptWithTrustSteps {
                    cert.facts.complete = false;
                }
                // R5.3 criterion 12: the checker that ran and what it did.
                let record = self.certification.clone().map(|certification| dp_cert::CheckRecord {
                    version: self
                        .lock
                        .pins(Kind::Checker, &self.platform)
                        .find(|(_, pin)| *pin == checker_hash)
                        .map_or(String::new(), |(tool, _)| tool.version.clone()),
                    checker: certification.entry.name.clone(),
                    binary_hash: checker_hash,
                    options: certification.entry.options.clone(),
                    signature_hash: certification.signature_hash,
                    status: if done.timed_out { None } else { done.status },
                    // Of a run that was stopped, nothing is kept: what it
                    // had printed by then is no answer.
                    // The path of the reference file is another in every
                    // run, and is no part of what the checker said.
                    output: if done.timed_out {
                        Vec::new()
                    } else {
                        dp_cert::output_for_record(&done.output, &format!("{}{}", dp_shell::solver::REFERENCE, cert.extension))
                    },
                    outcome,
                });
                if let Some(record) = &record {
                    eprintln!("dp-frontend: goal {}: {}", cert.gid, record.log_line(done.elapsed_micros));
                }
                if !cert.facts.accepted {
                    // Why the checker did not accept, in its own words.
                    let said = String::from_utf8_lossy(&done.output);
                    let said: String = said.trim().chars().take(300).collect();
                    eprintln!(
                        "dp-frontend: goal {}: the checker did not accept the certificate of {}: {}",
                        cert.gid,
                        cert.prover,
                        if done.timed_out { "its time limit ended".to_string() } else { format!("{said:?}") }
                    );
                }
                if let (true, Some(record)) = (cert.facts.accepted, record) {
                    let certificate = dp_cert::Certificate {
                        goal: cert.goal.clone(),
                        extension: cert.extension.clone(),
                        proof,
                        task_hash: cert.task_hash,
                        driver: cert.driver.clone(),
                        prover: cert.prover.clone(),
                        check: record,
                        // R3.2 criterion 10: the records of the import
                        // closure of a Lemma_Dependent_Result.
                        provenance: cert.extended.as_ref().map(|e| e.records.clone()).unwrap_or_default(),
                    };
                    let env = &mut self.env;
                    match certificate.store(&self.dir.join(".dp-certs"), &mut |dir, files| env.write_dir(dir, files)) {
                        Ok(content) => {
                            cert.facts.stored = true;
                            self.stored.insert(cert_key(cert.call, cert.asked_by), (content, cert.imports.clone()));
                            // For later Sessions: the certificate of this
                            // problem.
                            if cert.facts.complete {
                                let index = self.cert_index(cert.index);
                                let _ = self.env.write_file(&index, content.to_hex().as_bytes());
                            }
                        }
                        Err(e) => {
                            eprintln!("dp-frontend: goal {}: the certificate could not be stored: {e}", cert.gid)
                        }
                    }
                }
                self.cert_finish(cert);
                Ok(())
            }
        }
    }

    /// The Cluster answered a proof Job, or will not: `output` is what the
    /// producer printed, if the Job ran. Without it there is no proof: the
    /// one request for this Result was made (R5.1 criterion 11), and the
    /// Result is unchecked for its missing proof message (criterion 4).
    fn cert_job_ended(&mut self, job_id: &str, output: Option<Vec<u8>>) -> Result<bool, SessionError> {
        let of_lemma = |c: &Cert| match &c.stage {
            CertStage::Lemmas { waiting, .. } => waiting.iter().position(|l| l.job.as_deref() == Some(job_id)),
            _ => None,
        };
        if let Some((at, lemma)) = self.certs.iter().enumerate().find_map(|(at, c)| Some((at, of_lemma(c)?))) {
            let cert = self.certs.remove(at);
            self.lemma_proof_ended(cert, lemma, output)?;
            return Ok(true);
        }
        let of_leaf = |c: &Cert| match &c.stage {
            CertStage::Leaves { waiting, .. } => waiting.iter().position(|l| l.job.as_deref() == Some(job_id)),
            _ => None,
        };
        if let Some((at, leaf)) = self.certs.iter().enumerate().find_map(|(at, c)| Some((at, of_leaf(c)?))) {
            let cert = self.certs.remove(at);
            self.leaf_proof_ended(cert, leaf, output)?;
            return Ok(true);
        }
        let Some(at) = self.certs.iter().position(
            |c| matches!(&c.stage, CertStage::Producing { job: Some(j), .. } if j == job_id),
        ) else {
            return Ok(false);
        };
        let cert = self.certs.remove(at);
        match output {
            Some(output) => {
                *self.cert_sources.entry("from Workers").or_insert(0) += 1;
                self.cert_produced(cert, Some(output))?
            }
            None => {
                eprintln!(
                    "dp-frontend: goal {}: no certificate, the Cluster did not answer the proof Job {job_id} (missing proof message)",
                    cert.gid
                );
                *self.cert_sources.entry("not answered by the Cluster").or_insert(0) += 1;
                self.cert_finish(cert);
            }
        }
        Ok(true)
    }

    /// Proof Jobs that the Cluster will not answer in time, or at all, are
    /// cancelled, and their Results get no certificate.
    fn cert_fallback(&mut self, all: bool) -> Result<(), SessionError> {
        self.resolve_fallback(false);
        let now = self.now();
        let late: Vec<String> = self
            .certs
            .iter()
            .flat_map(|c| match &c.stage {
                CertStage::Producing { job: Some(job), deadline, .. } if all || now >= *deadline => vec![job.clone()],
                CertStage::Lemmas { waiting, .. } => {
                    waiting.iter().filter(|l| all || now >= l.deadline).filter_map(|l| l.job.clone()).collect()
                }
                CertStage::Leaves { waiting, .. } => {
                    waiting.iter().filter(|l| all || now >= l.deadline).filter_map(|l| l.job.clone()).collect()
                }
                _ => Vec::new(),
            })
            .collect();
        for job_id in late {
            if let Some(peer) = &self.cluster {
                self.trace.send(&mut self.env, *peer, &Message::Cancel { job_id: job_id.clone() });
            }
            self.cert_job_ended(&job_id, None)?;
        }
        Ok(())
    }

    /// Nothing waits for a certification any more: stop its runs.
    fn cert_abort(&mut self, call: CallId, asked_by: Run) {
        self.stored.remove(&cert_key(call, asked_by));
        self.imported.remove(&cert_key(call, asked_by));
        self.resolving.retain(|r| !(r.call == call && r.asked_by == asked_by));
        let Some(at) = self.certs.iter().position(|c| c.call == call && c.asked_by == asked_by) else { return };
        let cert = self.certs.remove(at);
        match cert.stage {
            CertStage::Producing { run, job, .. } => {
                if let Some(run) = run {
                    self.env.kill(run);
                }
                if let (Some(job_id), Some(peer)) = (job, &self.cluster) {
                    self.trace.send(&mut self.env, *peer, &Message::Cancel { job_id });
                }
            }
            CertStage::Lemmas { waiting, .. } => self.lemma_runs_stop(waiting),
            CertStage::Leaves { waiting, .. } => self.runs_stop(waiting.into_iter().map(|l| (l.run, l.job)).collect()),
            CertStage::Proved { .. } => {}
            CertStage::Checking { run, .. } => self.env.kill(run),
        }
    }

    // ---- Corpus export ------------------------------------------------------

    /// The prints of a Goal that gets its first prover call, for every
    /// prover of the project (R6.1 criterion 1): each print is a file of
    /// the export directory, named by its Task_Hash, and a line of the
    /// export index. A prover whose driver does not print the Goal as one
    /// task has a line and no file.
    fn export_candidate(&mut self, gid: &str) -> Result<(), SessionError> {
        let (Some(index), Some(dir)) = (self.export_index.clone(), self.export.clone()) else { return Ok(()) };
        if !self.exported.insert(gid.to_string()) {
            return Ok(());
        }
        use dp_formats::cjson::Json;
        self.load_provers()?;
        let provers: Vec<String> = self.provers.as_ref().expect("loaded").keys().cloned().collect();
        for prover_name in provers {
            let (printed, task_hash) = self.print_local(gid, &prover_name)?;
            let prover = self.prover(&prover_name)?;
            let (extension, digest, version, command) = (
                prover.info.extension.clone(),
                prover.info.digest.clone(),
                prover.version.clone(),
                prover.info.command.clone(),
            );
            if printed.tasks == 1 {
                let file = dir.join(format!("{}{extension}", task_hash.to_hex()));
                if self.env.read_file(&file).is_err() {
                    self.env.write_file(&file, &printed.bytes)?;
                }
            }
            let goal = &self.goals[gid];
            let line = record_line(&[
                ("file", Json::string(&goal.file)),
                ("theory", Json::string(&goal.theory)),
                ("goal", Json::string(&goal.name)),
                ("path", Json::string(&goal.path)),
                ("depth", record_number(goal.steps.len() as u64)),
                ("goal_hash", Json::string(goal.goal_hash.to_hex())),
                ("prover", Json::string(&prover_name)),
                ("version", Json::string(&version)),
                // The command line as configured: its seed option, if
                // any, is one of the values of a derived seed.
                ("command", Json::string(&command)),
                ("driver", Json::string(&digest)),
                ("pipeline", Json::string("")),
                ("extension", Json::string(&extension)),
                ("tasks", record_number(u64::from(printed.tasks))),
                ("task_hash", Json::string(task_hash.to_hex())),
            ]);
            self.env.append_file(&index, &line)?;
        }
        Ok(())
    }

    // ---- Measurement runs (corpus mode) --------------------------------------

    /// Queues one run of every prover on a Goal that gets its first call.
    fn measure(&mut self, gid: &str) -> Result<(), SessionError> {
        if self.matrix.limit.is_none() || !self.matrix.measured.insert(gid.to_string()) {
            return Ok(());
        }
        self.load_provers()?;
        let provers: Vec<String> = self.provers.as_ref().expect("loaded").keys().cloned().collect();
        // Calibrate before any run starts: a Calibration blocks the loop
        // that reaps runs, which would count as time of those runs.
        for prover in &provers {
            self.velocity(prover)?;
        }
        self.matrix.open.insert(gid.to_string(), provers.len());
        for prover in provers {
            self.matrix.queue.push_back((gid.to_string(), prover));
        }
        Ok(())
    }

    fn measure_start(&mut self) -> Result<(), SessionError> {
        let Some(limit) = self.matrix.limit else { return Ok(()) };
        while self.matrix.running.len() < self.matrix.jobs {
            let Some((gid, prover_name)) = self.matrix.queue.pop_front() else { return Ok(()) };
            let (printed, task_hash) = self.print_local(&gid, &prover_name)?;
            let velocity = self.velocity(&prover_name)?;
            let measure = Measure { gid, prover: prover_name.clone(), task_hash, velocity };
            if printed.tasks != 1 {
                self.measure_done(measure, "not-one-task", 0)?;
                continue;
            }
            let prover = self.prover(&prover_name)?;
            let exe = prover.exe.clone();
            let spec = RunSpec::solver(
                prover.info.command.clone(),
                printed.bytes,
                prover.info.extension.clone(),
                calibration::scale(limit, velocity).max(1),
            );
            self.matrix.next += 1;
            let id = MEASURE_BASE + self.matrix.next;
            self.env.start(id, &exe, &spec)?;
            self.matrix.running.insert(id, measure);
        }
        Ok(())
    }

    /// A measurement run has its outcome: one line of the record file.
    fn measure_done(&mut self, measure: Measure, outcome: &str, micros: u64) -> Result<(), SessionError> {
        if let Some(path) = self.record.clone() {
            use dp_formats::cjson::Json;
            let goal = &self.goals[&measure.gid];
            let record = record_line(&[
                ("file", Json::string(&goal.file)),
                ("theory", Json::string(&goal.theory)),
                ("goal", Json::string(&goal.name)),
                ("path", Json::string(&goal.path)),
                ("prover", Json::string(&measure.prover)),
                ("seed", Json::Null),
                ("step", Json::string("matrix")),
                ("limit_us", record_number(self.matrix.limit.unwrap_or(0))),
                ("time_us", record_number(micros)),
                ("where", Json::string("matrix")),
                ("label", Json::string(outcome)),
                ("task_hash", Json::string(measure.task_hash.to_hex())),
            ]);
            self.env.append_file(&path, &record)?;
        }
        let open = self.matrix.open.entry(measure.gid.clone()).or_insert(1);
        *open -= 1;
        if *open == 0 {
            let held = std::mem::take(&mut self.matrix.held);
            for (gid, answer) in held {
                if gid == measure.gid {
                    self.bridge.send(&answer)?;
                } else {
                    self.matrix.held.push((gid, answer));
                }
            }
        }
        Ok(())
    }

    /// A measurement run ended: the driver reads its answer.
    fn measure_ended(&mut self, id: u64, done: dp_shell::env::RunEnd) -> Result<(), SessionError> {
        let Some(measure) = self.matrix.running.remove(&id) else { return Ok(()) };
        let micros = (u128::from(done.elapsed_micros) * 1_000_000 / u128::from(measure.velocity.max(1))) as u64;
        if done.timed_out {
            return self.measure_done(measure, "timeout", micros);
        }
        let qid = self.bridge.ask_answer(&measure.prover, done.status.unwrap_or(1), &done.output)?;
        self.matrix.reading.insert(qid, (measure, micros));
        Ok(())
    }

    /// One step of the machine: trace, new state, then the effects.
    fn step(&mut self, input: Input, finished: Option<Finished>) -> Result<(), SessionError> {
        let state = self.state.take().expect("the state is present between steps");
        let out = frontend::step(state, input);
        let now = self.now();
        if self.trace.enabled() {
            if matches!(input, Input::ClusterHeard { .. }) {
                let message = self.heard.pop_front();
                self.trace.receives(message);
            }
            self.trace.record(
                &mut self.env,
                out.action.name(),
                now,
                &format!("{input:?}"),
                &format!("{:?}", out.effects),
            )?;
        }
        self.state = Some(out.state);
        for entry in &out.log {
            self.logged(*entry, &input, &finished)?;
        }
        // An entry that dp-core did not accept is a miss: the call goes on
        // as if the Result_Cache had nothing (R7.5 criterion 6).
        if let (Input::CacheHit { rid, .. }, dp_core::trace::TlaAction::Discard) = (input, out.action) {
            eprintln!("dp-frontend: a Result_Cache entry was not accepted in this Session; it is a miss");
            self.inputs.push_front((Input::PrintFacts { now, rid, task_count: 1 }, None));
        }
        for effect in out.effects {
            self.perform(effect, &finished)?;
        }
        Ok(())
    }

    /// The replay fields of a finished run (R2.3 criterion 1), and the run
    /// as the conflict field and the Invalid field name it.
    fn described(&self, finished: &Finished, micros: u64) -> Result<(ReplayFields, RunEntry), SessionError> {
        let p = self.prover(&finished.planned.prover)?;
        let of = |worker: &str, binary: &Hash, velocity: u64| {
            hash::calibration_id(worker, &finished.planned.prover, binary, velocity)
        };
        let signed = |r: &SignedResult| {
            (Some(r.fields.result_id), r.fields.binary_hash, Place::Worker(r.fields.worker.clone()), r.fields.calibration_id)
        };
        let ((result_id, binary_hash, place, calibration_id), velocity, local_micros) = match &finished.source {
            Source::Local { result_id, binary_hash, velocity, local_micros, .. } => {
                ((Some(*result_id), *binary_hash, Place::Local, of(LOCAL, binary_hash, *velocity)), *velocity, *local_micros)
            }
            Source::Worker { signed: r, .. } => (signed(r), r.fields.velocity, r.fields.local_micros),
            // The Result as it was accepted first.
            Source::Cache { origin: Origin::Worker(r), .. } => (signed(r), r.fields.velocity, r.fields.local_micros),
            Source::Cache { origin: Origin::Local { result_id }, binary_hash, velocity, local_micros } => {
                ((*result_id, *binary_hash, Place::Local, of(LOCAL, binary_hash, *velocity)), *velocity, *local_micros)
            }
        };
        let prover = solver_name(&p.info.prover).to_string();
        let config = Configuration { version: p.version.clone(), ..finished.planned.config.clone() };
        let run = RunEntry {
            result_id,
            config: config.name.clone(),
            prover: prover.clone(),
            version: p.version.clone(),
            binary_hash,
            place: place.clone(),
            lemma_dependent: false,
        };
        let replay = ReplayFields {
            task_hash: finished.task_hash,
            result_id,
            driver: p.info.digest.clone().into_bytes(),
            prover,
            seed: finished.planned.seed,
            config,
            binary_hash,
            place,
            calibration_id: Some(calibration_id),
            velocity: Some(velocity),
            local_micros: Some(local_micros),
            reference_micros: micros,
        };
        Ok((replay, run))
    }

    /// The run whose reported proof a certificate is for: the first one, in
    /// the order of the race, of those that waited for it. They wait no more.
    fn certified_run(&mut self, call: CallId, run: Run) -> Option<(ReplayFields, RunEntry)> {
        let of_jobs = run != Run::Own;
        let keys: Vec<CertKey> =
            self.reported.keys().filter(|(c, job)| *c == call && job.is_some() == of_jobs).copied().collect();
        let mut first = None;
        for key in keys {
            let reported = self.reported.remove(&key);
            first = first.or(reported);
        }
        first
    }

    /// The leaf-Result set that a certificate is for, where `run` is a Job
    /// for a Partition: the Results of the set in the order of the tree.
    /// They wait no more. Nothing for another run.
    fn certified_leaves(&mut self, call: CallId, run: Run) -> Option<Vec<(ReplayFields, RunEntry)>> {
        let Run::Job(job) = run else { return None };
        self.leaf_jobs.get(&(call, job))?;
        // By leaf, and the leaves of a tree are numbered in its order.
        let keys: Vec<(CallId, u64)> = self.leaf_results.keys().filter(|(c, _)| *c == call).copied().collect();
        Some(keys.iter().filter_map(|key| self.leaf_results.remove(key)).collect())
    }

    /// A certification ended at one of its deadlines: the runs that waited
    /// for it are unchecked (R5.1 criteria 4 and 7).
    fn uncertified(&mut self, call: CallId, run: Run, why: Overdue, late: bool) {
        *self.counts.entry(if late { "late unchecked" } else { "unchecked" }.to_string()).or_insert(0) += 1;
        if self.certified_leaves(call, run).is_none() {
            let _ = self.certified_run(call, run);
        }
        let Some(gid) = self.call(call).map(|c| c.gid.clone()) else { return };
        eprintln!(
            "dp-frontend: goal {gid}: labelled unchecked: {}",
            match why {
                Overdue::Proof => "the target proof is missing at the proof deadline",
                Overdue::Label => "no checked and stored certificate at the certification deadline",
            }
        );
        if let (Some(goal), false) = (self.goals.get_mut(&gid), late) {
            goal.outcomes.push(Outcome::Unchecked);
        }
    }

    /// Acts on what the machine decided about a run: counts, the record
    /// file, the legacy-cache set and the Result_Cache.
    fn logged(&mut self, entry: LogEntry, input: &Input, finished: &Option<Finished>) -> Result<(), SessionError> {
        let (call, label, name) = match entry {
            LogEntry::Discarded => return Ok(()),
            LogEntry::Classified { hard, .. } => {
                self.classified.0 += 1;
                self.classified.1 += u64::from(hard);
                return Ok(());
            }
            LogEntry::Uncertified { call, run, why, late } => {
                self.uncertified(call, run, why, late);
                return Ok(());
            }
            // R5.5 criterion 6: nothing is recorded from the entry, and the
            // call is run as if the Result_Cache had none.
            LogEntry::Missed { call } => {
                *self.counts.entry("cache miss, not certified".to_string()).or_insert(0) += 1;
                self.stored.remove(&cert_key(call, Run::Own));
                let _ = self.certified_run(call, Run::Own);
                self.missed.insert(call);
                if let Some(c) = self.call(call) {
                    eprintln!(
                        "dp-frontend: goal {}: the Result_Cache entry of {} is a miss: it reports a proof that is \
                         not certified in certify-all mode",
                        c.gid, c.prover
                    );
                }
                return Ok(());
            }
            LogEntry::Proved { call } => (call, Some(Label::ProvedStandalone), "proved-standalone".to_string()),
            LogEntry::Certified { call } => (call, Some(Label::Certified), "certified".to_string()),
            LogEntry::Lost { call, outcome } => (call, Some(Label::NonProof(outcome)), outcome_name(outcome).to_string()),
            LogEntry::Late { call, label } => (call, Some(label), format!("late {}", label_name(label))),
            LogEntry::Rejected { call, reason } => {
                if let Some(c) = self.call(call) {
                    eprintln!("dp-frontend: Result of {} for goal {} discarded: {reason:?}", c.prover, c.gid);
                }
                (call, None, "discarded".to_string())
            }
        };
        let late = matches!(entry, LogEntry::Late { .. });
        *self.counts.entry(name.clone()).or_insert(0) += 1;
        let Some(c) = self.call(call) else { return Ok(()) };
        let (gid, prover, step, micros) = (c.gid.clone(), c.prover.clone(), c.step, c.micros);
        if let (true, Some(label)) = (late, label) {
            eprintln!(
                "dp-frontend: goal {gid}: a late Result is labelled {}; the Verdict of the Goal stays",
                label_name(label)
            );
        }
        // A certification ended: the label is for the runs that waited.
        if let Input::Certificate { run, .. } = input {
            let content = self.stored.remove(&cert_key(call, *run));
            // The certificate of a leaf-Result set is for every Result of
            // the set (R3.5 criterion 8).
            let leaves = self.certified_leaves(call, *run);
            let reported = match &leaves {
                Some(set) => set.first().cloned(),
                None => self.certified_run(call, *run),
            };
            let tree = leaves.as_ref().and_then(|_| self.splits.get(&gid)).map(|s| s.tree_hash);
            let Some(goal) = self.goals.get_mut(&gid) else { return Ok(()) };
            match label {
                Some(Label::Certified) => {
                    if let Some((replay, run)) = reported {
                        goal.proofs.push(ConflictEntry { said: label_name(Label::Certified).to_string(), run });
                        if !late && goal.replay.is_none() {
                            goal.replay = Some(replay);
                        }
                    }
                    if !late {
                        goal.imports = content.as_ref().map(|(_, imports)| imports.clone()).unwrap_or_default();
                        goal.certificate = content.map(|(content, _)| content);
                        // R2.3 criterion 6: the tree and every leaf Result.
                        goal.tree = tree;
                        goal.leaves = leaves.unwrap_or_default().into_iter().map(|(replay, _)| replay).collect();
                    }
                }
                // checked-incomplete when the checker accepted with a step
                // taken on trust (R7.2 criterion 5).
                Some(Label::NonProof(outcome)) if !late => goal.outcomes.push(outcome),
                _ => {}
            }
            return Ok(());
        }
        let Some(finished) = finished else { return Ok(()) };
        let answer = match input {
            Input::LocalRun { evidence, .. }
            | Input::RemoteResult { evidence, .. }
            | Input::CacheHit { evidence, .. } => evidence.fields.answer,
            _ => return Ok(()),
        };
        let (place, seed) = match &finished.source {
            Source::Local { .. } => ("local", self.run_seeds.get(&finished.call).copied()),
            Source::Worker { config, .. } => ("worker", Some(*config)),
            Source::Cache { .. } => ("cache", None),
        };
        match label {
            Some(Label::ProvedStandalone) => {
                let (replay, run) = self.described(finished, micros)?;
                let Some(goal) = self.goals.get_mut(&gid) else { return Ok(()) };
                goal.proofs.push(ConflictEntry { said: name.trim_start_matches("late ").to_string(), run });
                // The Verdict of the Goal rests on the first proof.
                if !late {
                    goal.replay.get_or_insert(replay);
                    self.standalone.borrow_mut().insert((gid.clone(), prover.clone()));
                    match finished.source {
                        Source::Worker { .. } => self.remote_proofs += 1,
                        Source::Cache { .. } => self.cache_hits += 1,
                        Source::Local { .. } => {}
                    }
                }
            }
            Some(Label::NonProof(outcome)) => {
                // In certify-all mode a stored proof is a hit only once it
                // is certified (R5.5 criterion 6): until then it gives the
                // Goal no outcome.
                let pending = self.state().config.certify_all
                    && outcome == Outcome::Unchecked
                    && matches!((&finished.source, input), (Source::Cache { .. }, Input::CacheHit { .. }));
                if matches!(finished.source, Source::Cache { .. }) && !pending {
                    self.cache_hits += 1;
                }
                let described = match outcome {
                    Outcome::StandaloneInvalid | Outcome::DependentInvalid | Outcome::Unchecked => {
                        Some(self.described(finished, micros)?)
                    }
                    _ => None,
                };
                if let Some(goal) = self.goals.get_mut(&gid) {
                    if !late && !pending {
                        goal.outcomes.push(outcome);
                    }
                    if let (Some((_, run)), true) = (&described, outcome != Outcome::Unchecked) {
                        goal.invalid.push(run.clone());
                    }
                }
                if outcome == Outcome::Unchecked {
                    let job = match &finished.source {
                        Source::Worker { seed, .. } => Some(*seed),
                        _ => None,
                    };
                    let leaf = job.and_then(|seed| self.leaf_jobs.get(&(call, seed)).copied());
                    if let (Some(described), false) = (described, late) {
                        match leaf {
                            // R5.1 criterion 10: the first Result that
                            // reports a proof for the leaf is the one of
                            // the leaf-Result set.
                            Some(p) => {
                                self.leaf_results.entry((call, p)).or_insert(described);
                            }
                            None => {
                                self.reported.insert((call, job), described);
                            }
                        }
                    }
                    if let Some(p) = leaf {
                        eprintln!(
                            "dp-frontend: {} reports a proof of the Partition {p} of goal {gid}: it counts only in a \
                             certified leaf-Result set",
                            finished.planned.prover
                        );
                    } else if !pending {
                        eprintln!(
                            "dp-frontend: {prover} reports a proof of goal {gid}, labelled unchecked \
                             (its binary is not an Unpatched_Solver of the Lock_File)"
                        );
                    }
                }
                if outcome == Outcome::Failed {
                    eprintln!(
                        "dp-frontend: {prover} gave no answer on goal {gid}: {:?}",
                        String::from_utf8_lossy(&finished.output).chars().take(300).collect::<String>()
                    );
                }
            }
            _ => {}
        }
        // A Result for a Partition is no Result for the Goal_Version: the
        // Result_Cache gets none of it.
        let of_leaf = matches!(&finished.source, Source::Worker { seed, .. } if self.leaf_jobs.contains_key(&(call, *seed)));
        if label.is_some() && !of_leaf {
            self.cache_store(finished, answer)?;
        }
        if let Some(path) = self.record.clone() {
            use dp_formats::cjson::Json;
            let goal = &self.goals[&gid];
            let record = record_line(&[
                ("file", Json::string(&goal.file)),
                ("theory", Json::string(&goal.theory)),
                ("goal", Json::string(&goal.name)),
                ("path", Json::string(&goal.path)),
                ("prover", Json::string(&prover)),
                ("seed", seed.map_or(Json::Null, record_number)),
                ("step", Json::string(step.name())),
                ("limit_us", record_number(micros)),
                ("time_us", record_number(finished.micros)),
                ("where", Json::string(place)),
                ("label", Json::string(&name)),
                ("task_hash", Json::string(finished.task_hash.to_hex())),
            ]);
            self.env.append_file(&path, &record)?;
        }
        Ok(())
    }

    // ---- Events -------------------------------------------------------------

    /// A run ended: the answer is read by the pinned Why3 driver, never by
    /// the Worker. The driver is asked without waiting, so other runs keep
    /// being started and reaped meanwhile.
    fn finished(&mut self, finished: Finished) -> Result<(), SessionError> {
        if finished.timed_out {
            return self.answered(finished, ProverAnswer::Timeout);
        }
        // A Result of a race that has ended is labelled too; a run of this
        // machine that its call does not wait for is not.
        let wanted = match &finished.source {
            Source::Worker { .. } => self.call(finished.call).is_some(),
            _ => self.calls.contains_key(&finished.call),
        };
        if !wanted {
            return Ok(());
        }
        // A run that died from a signal has no exit status; the driver still
        // reads its output, as a failed run. The driver is that of the
        // prover that ran.
        let status = finished.status.unwrap_or(1);
        let qid = self.bridge.ask_answer(&finished.planned.prover, status, &finished.output)?;
        self.awaiting.insert(qid, Awaiting { finished, asked: Instant::now() });
        Ok(())
    }

    /// The answer of a finished run is known: it becomes an input.
    fn answered(&mut self, finished: Finished, mut answer: ProverAnswer) -> Result<(), SessionError> {
        // Why3 never reads a proof from a run that a signal ended.
        if finished.status.is_none() && answer == ProverAnswer::Valid {
            answer = ProverAnswer::HighFailure;
        }
        if self.call(finished.call).is_none() {
            return Ok(());
        }
        let now = self.now();
        let input = match &finished.source {
            Source::Local { binary_hash, mismatch, .. } => {
                let evidence = self.evidence(
                    finished.call,
                    answer,
                    finished.task_hash,
                    &finished.planned,
                    &finished.planned.prover,
                    *binary_hash,
                    *mismatch,
                    None,
                )?;
                Input::LocalRun { now, rid: finished.call, evidence }
            }
            Source::Worker { seed, signed, facts, prover_id, .. } => {
                let partition = self.leaf_jobs.get(&(finished.call, *seed)).copied();
                let evidence = self.evidence(
                    finished.call,
                    answer,
                    finished.task_hash,
                    &finished.planned,
                    &signed.fields.prover,
                    signed.fields.binary_hash,
                    false,
                    partition,
                )?;
                Input::RemoteResult {
                    now,
                    rid: finished.call,
                    seed: *seed,
                    prover: *prover_id,
                    evidence,
                    signature_valid: facts.signature_valid,
                    registered: facts.registered,
                    revoked: facts.revoked,
                    velocity: signed.fields.velocity,
                    reference_micros: signed.fields.reference_micros,
                    local_micros: signed.fields.local_micros,
                    imports_consistent: facts.imports_consistent,
                }
            }
            Source::Cache { .. } => return Ok(()),
        };
        self.inputs.push_back((input, Some(finished)));
        Ok(())
    }

    /// A Result that the Coordinator forwarded. Everything in it is
    /// untrusted; the shell only computes facts about it.
    fn result(&mut self, signed: SignedResult) -> Result<(), SessionError> {
        let Some(job) = self.jobs.get(&signed.fields.job_id) else {
            // Not an open Job of this Session: replayed or invented, or for
            // a Job that another one has replaced.
            eprintln!("dp-frontend: Result for {:?} discarded: no such open Job", signed.fields.job_id);
            *self.counts.entry("discarded".into()).or_insert(0) += 1;
            return Ok(());
        };
        // The Job as submitted: its Goal and its whole Solver_Configuration
        // (R1.3 criterion 6). A Result that names others is for no Job of
        // this call; for dp-core, a Result for the Job's own
        // Solver_Configuration carries the call's prover.
        let f = &signed.fields;
        let mut submitted = f.prover == job.planned.prover
            && f.seed == job.planned.seed
            && f.config == job.planned.config
            && f.goal == job.goal
            && self.runs_as_printed(&f.prover);
        let (call, seed, config, planned, leaf) = (job.call, job.seed, job.config, job.planned.clone(), job.partition);
        // R3.5 criteria 4 and 5: a Result for a Partition, or for a Job for
        // one, is bound to the Partition tree that this Session recorded.
        // One that names a Partition that the tree does not have, or not
        // the Job's, or whose Solver_Configuration has another Driver or
        // Transformation_Pipeline than the tree records, names no open
        // Job. One with another Task_Hash than the recomputed one goes to
        // dp-core with that hash, which discards it and ends its Job as
        // failed (R2.2 criterion 24).
        let mut unbound = None;
        if leaf.is_some() || f.partition.is_some() {
            let gid = self.call(call).map(|c| c.gid.clone()).unwrap_or_default();
            let driver = self
                .provers
                .as_ref()
                .and_then(|p| p.get(&f.prover))
                .map(|p| p.info.digest.clone().into_bytes())
                .unwrap_or_default();
            let recorded = self.splits.get(&gid).map(|s| (&s.tree, s.print.as_slice()));
            let facts =
                accept::partition_facts(recorded, leaf, f.partition, &driver, &f.config.pipeline_hash(), f.task_hash);
            match verdict::accept_partition(facts) {
                PartitionCheck::Bound => {}
                PartitionCheck::WrongTaskHash => eprintln!(
                    "dp-frontend: Result for {:?}: its Task_Hash is not that of the Partition {} of the recorded \
                     Partition tree",
                    f.job_id,
                    leaf.unwrap_or_default()
                ),
                check => {
                    submitted = false;
                    unbound = Some(check);
                }
            }
        }
        let call_prover = self.call(call).map(|c| c.prover.clone()).unwrap_or_default();
        let prover_id = if submitted { self.intern(&format!("call-prover:{call_prover}")) } else { u64::MAX };
        let facts = accept::result_facts(&signed, &self.authority, submitted);
        let ends = verdict::ends_job(facts);
        if ends {
            self.jobs.remove(&signed.fields.job_id);
        }
        if facts.revoked || !ends {
            eprintln!(
                "dp-frontend: Result for {:?} discarded: {} (names {:?})",
                signed.fields.job_id,
                if !facts.registered || !facts.signature_valid {
                    "not signed by a registered Worker"
                } else if facts.revoked {
                    "its Worker is revoked"
                } else {
                    match unbound {
                        Some(PartitionCheck::WrongDriver) => {
                            "its Solver_Configuration has another Driver or Transformation_Pipeline than the \
                             recorded Partition tree"
                        }
                        Some(_) => "it names a Partition that is not in the recorded Partition tree, or not its Job's",
                        None => "the Job was submitted with another goal or Solver_Configuration",
                    }
                },
                signed.fields.worker
            );
        }
        if !ends {
            *self.counts.entry("discarded".into()).or_insert(0) += 1;
        }
        let f = signed.fields.clone();
        // R3.4 criterion 9: what the Job imported is resolved and admitted
        // again before the Result is certified.
        if self.sharing && leaf.is_none() && ends && !facts.revoked && !f.imports.is_empty() {
            self.imported.insert(
                (call, Some(seed)),
                Imported {
                    imports: f.imports.clone(),
                    job_id: f.job_id.clone(),
                    prover: planned.prover.clone(),
                    pipeline: planned.config.pipeline.clone(),
                },
            );
        }
        let finished = Finished {
            call,
            planned,
            source: Source::Worker { seed, config, signed, facts, prover_id },
            task_hash: f.task_hash,
            status: f.status,
            timed_out: f.timed_out,
            output: f.output,
            micros: f.elapsed_micros,
        };
        if ends && !facts.revoked {
            self.finished(finished)
        } else {
            // dp-core discards it whatever the answer; the driver is not asked.
            self.answered(finished, ProverAnswer::HighFailure)
        }
    }

    /// What the Lemma_Pool answered to a read. It is not trusted: a Lemma
    /// counts for an identifier that this Session asked for, when its
    /// bytes hash to it.
    fn pool_answered(&mut self, message: Message) -> Result<(), SessionError> {
        match message {
            Message::PoolFound(lemma) => {
                let mut at = 0;
                while at < self.resolving.len() {
                    if !self.resolving[at].resolution.wants(&lemma.id) {
                        at += 1;
                        continue;
                    }
                    match self.resolving[at].resolution.found(lemma.clone()) {
                        imports::Step::Ask(ids) => {
                            if let Some(pool) = self.pool() {
                                for id in ids {
                                    self.env.send(pool, &Message::PoolRead { session: self.session_id.clone(), id });
                                }
                            }
                            at += 1;
                        }
                        imports::Step::Done => {
                            let done = self.resolving.remove(at);
                            self.resolved(done)?;
                        }
                        imports::Step::Failed(reason) => {
                            let failed = self.resolving.remove(at);
                            self.unchecked_for_imports(failed.call, failed.asked_by, reason);
                        }
                    }
                }
            }
            Message::PoolMissing { id } => {
                let (missing, waiting): (Vec<Resolving>, Vec<Resolving>) =
                    std::mem::take(&mut self.resolving).into_iter().partition(|r| r.resolution.wants(&id));
                self.resolving = waiting;
                for r in missing {
                    self.unchecked_for_imports(r.call, r.asked_by, imports::MISSING_IMPORT);
                }
            }
            // Nothing else is an answer to a read.
            _ => {}
        }
        Ok(())
    }

    fn reap(&mut self) -> Result<(), SessionError> {
        for (call, done) in self.env.finished()? {
            if call >= CERT_BASE {
                self.cert_run_ended(call, done)?;
                continue;
            }
            if call >= MEASURE_BASE {
                self.measure_ended(call, done)?;
                continue;
            }
            let Some(local) = self.local.remove(&call) else { continue };
            // Report the time in reference units, as why3find does.
            let micros = (u128::from(done.elapsed_micros) * 1_000_000 / u128::from(local.velocity.max(1))) as u64;
            let Some(prover) = self.calls.get(&call).map(|c| c.prover.clone()) else { continue };
            self.local_results += 1;
            let result_id = hash::result_id(
                LOCAL,
                &format!("{}/{call}", self.session_id),
                &hash::sha256(self.session_id.as_bytes()),
                self.local_results,
            );
            self.finished(Finished {
                call,
                planned: self.own(&prover, self.run_seeds.get(&call).copied()),
                source: Source::Local {
                    result_id,
                    binary_hash: local.binary_hash,
                    mismatch: local.mismatch,
                    velocity: local.velocity,
                    local_micros: local.local_micros,
                },
                task_hash: local.task_hash,
                status: done.status,
                timed_out: done.timed_out,
                output: done.output,
                micros,
            })?;
        }
        Ok(())
    }

    fn handle(&mut self, msg: FromWhy3find) -> Result<(), SessionError> {
        let now = self.now();
        match msg {
            FromWhy3find::Hello { version: 1 } => Ok(()),
            FromWhy3find::Hello { version } => {
                Err(SessionError::Unsupported(format!("dispatch protocol version {version}")))
            }
            FromWhy3find::Goal { gid, file, theory, name, path, task } => {
                let id = self.goals.len() as u64;
                let goal_hash = hash::goal_hash(&task);
                let steps: Vec<_> = path.iter().map(|p| (p.tactic.clone(), p.index)).collect();
                let path = path.iter().map(|p| format!("{}.{}", p.tactic, p.index)).collect::<Vec<_>>().join("/");
                self.goals.insert(
                    gid,
                    Goal {
                        id,
                        file,
                        theory,
                        name,
                        path,
                        steps,
                        goal_hash,
                        outcomes: Vec::new(),
                        replay: None,
                        invalid: Vec::new(),
                        proofs: Vec::new(),
                        certificate: None,
                        imports: Vec::new(),
                        tree: None,
                        leaves: Vec::new(),
                    },
                );
                self.inputs.push_back((Input::GoalAnnounced { now, goal: id }, None));
                Ok(())
            }
            FromWhy3find::Prove { rid, gid, step, prover, micros } => {
                let Some(goal) = self.goals.get(&gid).map(|g| g.id) else {
                    return Err(SessionError::Bridge(BridgeError::Protocol(format!(
                        "prover call for the unannounced goal {gid}"
                    ))));
                };
                let call = self.intern(&format!("call:{rid}:{now}:{}", self.calls.len()));
                let prover_id = self.intern(&format!("call-prover:{prover}"));
                self.call_ids.insert(rid.clone(), call);
                self.measure(&gid)?;
                self.export_candidate(&gid)?;
                // The budget of the first pass is the limit of its calls
                // from here on: for the run, for the Cache_Key and for the
                // answer (R1.2 criterion 6).
                let (pass, micros) = frontend::of_strategy(strategy_step(step), self.fast_budget, micros);
                self.calls.insert(call, Call { rid, gid, prover, step, micros });
                self.inputs.push_back((
                    Input::ProverCall { now, rid: call, goal, prover: prover_id, pass, micros },
                    None,
                ));
                Ok(())
            }
            FromWhy3find::Cancel { rid } => {
                if let Some(&call) = self.call_ids.get(&rid) {
                    self.inputs.push_back((Input::CancelCall { now, rid: call }, None));
                }
                Ok(())
            }
            FromWhy3find::AnswerRead { qid, answer } => self.driver_answered(&qid, Some(answer)),
            FromWhy3find::Error { qid, .. }
                if self.awaiting.contains_key(&qid) || self.matrix.reading.contains_key(&qid) =>
            {
                self.driver_answered(&qid, None)
            }
            FromWhy3find::Done => Ok(()),
            other => Err(SessionError::Bridge(BridgeError::Protocol(format!(
                "unexpected message {other:?}"
            )))),
        }
    }

    fn driver_answered(&mut self, qid: &str, answer: Option<DriverAnswer>) -> Result<(), SessionError> {
        if let Some((measure, micros)) = self.matrix.reading.remove(qid) {
            return self.measure_done(measure, answer.map_or("failure", DriverAnswer::name), micros);
        }
        let Some(Awaiting { finished, asked }) = self.awaiting.remove(qid) else {
            return Err(SessionError::Bridge(BridgeError::Protocol(format!("unexpected reply {qid}"))));
        };
        *self.spent.entry("read-answer").or_default() += asked.elapsed();
        self.answered(finished, answer.map_or(ProverAnswer::HighFailure, core_answer))
    }

    /// The connection to the Lemma_Pool, made when it is first needed. A
    /// Lemma_Pool that cannot be reached is tried again the next time.
    fn pool(&mut self) -> Option<Peer> {
        if self.pool.is_none() {
            let address = self.pool_address.clone()?;
            self.pool = self.env.connect(&address, POOL_CONNECT_LIMIT).ok();
        }
        self.pool
    }

    /// The Session-end message (R3.6 criterion 7): the Lemma_Pool deletes
    /// what it holds of this Session.
    fn end_sharing(&mut self) {
        if !self.sharing {
            return;
        }
        let message = Message::SessionEnd { session: self.session_id.clone() };
        if let Some(pool) = self.pool() {
            self.env.send(pool, &message);
        }
    }

    fn cluster_events(&mut self) -> Result<(), SessionError> {
        loop {
            let Some(event) = self.env.poll(Duration::ZERO) else { return Ok(()) };
            match &event {
                NetEvent::Disconnected(p) if Some(*p) == self.pool => {
                    self.pool = None;
                    self.resolve_fallback(true);
                    continue;
                }
                NetEvent::Message(p, ..) if Some(*p) == self.pool => {
                    if let NetEvent::Message(_, _, message) = event {
                        self.pool_answered(message)?;
                    }
                    continue;
                }
                _ => {}
            }
            // What arrives after the Session left the Cluster is dropped.
            let Some(peer) = self.cluster else { continue };
            match event {
                NetEvent::Disconnected(p) if p == peer => self.connection_lost(),
                NetEvent::Message(p, id, message) if p == peer => {
                    let now = self.now();
                    self.heard.extend(self.trace.reference(&self.env, p, id, &message));
                    self.inputs.push_back((Input::ClusterHeard { now }, None));
                    match message {
                        // The answer to a proof Job is a certificate to
                        // check, whoever sent it.
                        Message::Result(signed) if self.cert_job_ended(&signed.fields.job_id, None::<Vec<u8>>.or(Some(signed.fields.output.clone())))? => {}
                        Message::Result(signed) => self.result(signed)?,
                        Message::Failed { job_id, .. } if self.cert_job_ended(&job_id, None)? => {}
                        // A Job that was stopped although this Session
                        // still waits for it did not run either.
                        Message::Cancelled { job_id } if self.cert_job_ended(&job_id, None)? => {}
                        Message::Failed { .. } | Message::Cancelled { .. } => {
                            let (job_id, reason) = match message {
                                Message::Failed { job_id, reason } => (job_id, reason),
                                Message::Cancelled { job_id } => (job_id, "cancelled".to_string()),
                                _ => unreachable!("the pattern above"),
                            };
                            let job = self.jobs.remove(&job_id);
                            if let Some(OpenJob { call, seed, cancelled, .. }) = job.filter(|j| !j.cancelled || self.waits(j)) {
                                // One that was cancelled ended as it should.
                                if !cancelled {
                                    eprintln!("dp-frontend: {job_id} was not run on the Cluster ({reason})");
                                }
                                self.inputs.push_back((Input::JobNotRun { now, rid: call, seed }, None));
                            }
                        }
                        // The Coordinator keeps the Job for a Worker that may
                        // come; this Session does not wait for one.
                        Message::NoEligibleWorker { job_id } => {
                            eprintln!("dp-frontend: no Worker is eligible for {job_id}");
                            let open = self.jobs.get(&job_id).filter(|j| !j.cancelled || self.waits(j)).map(|j| (j.call, j.seed));
                            if self.cert_job_ended(&job_id, None)? {
                                self.trace.send(&mut self.env, peer, &Message::Cancel { job_id });
                            } else if let Some((call, seed)) = open {
                                self.inputs.push_back((Input::NoEligibleWorker { now, rid: call, seed }, None));
                            }
                        }
                        // The machine replaces the Jobs that an earlier
                        // connection or start of the Coordinator had.
                        Message::Welcome { incarnation } => {
                            self.incarnation = Some(incarnation);
                            self.welcomed = true;
                            let connection = self.connection;
                            self.inputs.push_back((Input::ClusterJoined { now, connection, incarnation }, None));
                        }
                        Message::BlobRequest { task_hash } => self.blob_requested(peer, task_hash),
                        // A Worker registry counts only with the operator's
                        // signature, and only if it is newer than the one in
                        // use; the Coordinator merely passes it on.
                        Message::Registry(registry) => {
                            if self.authority.signed_registry_arrived(&registry) {
                                eprintln!(
                                    "dp-frontend: version {} of the Worker registry is in use",
                                    registry.registry.version
                                );
                                if let Err(e) = crate::revocations::keep_registry(&mut self.env, &self.dir, &registry) {
                                    eprintln!("dp-frontend: the Worker registry could not be stored: {e}");
                                }
                            }
                        }
                        // A revocation counts only with the operator's
                        // signature; the Coordinator merely passes it on.
                        Message::Revocation(revocation) => {
                            let known = self.authority.revoked().contains(&(revocation.worker.clone(), revocation.key));
                            if self.authority.revocation_arrived(&revocation) {
                                if !known {
                                    eprintln!("dp-frontend: the operator revoked Worker {:?}", revocation.worker);
                                    // Later Sessions of the project know it too.
                                    if let Err(e) = crate::revocations::add(&mut self.env, &self.dir, &revocation) {
                                        eprintln!("dp-frontend: the revocation could not be stored: {e}");
                                    }
                                }
                            } else {
                                eprintln!("dp-frontend: a revocation without the operator's signature was ignored");
                            }
                        }
                        // Nothing else is part of the protocol towards a Front_End.
                        _ => {}
                    }
                }
                // Not from the Coordinator of this Session.
                _ => {}
            }
        }
    }

    fn drain(&mut self) -> Result<(), SessionError> {
        while let Some((input, finished)) = self.inputs.pop_front() {
            self.step(input, finished)?;
        }
        Ok(())
    }

    /// One turn of the Session: at most one message of why3find, what
    /// arrived from the Cluster, the solvers that ended, and a tick when
    /// one is due. Returns whether the Session has ended.
    pub fn turn(&mut self, wait: Duration) -> Result<bool, SessionError> {
        if !self.started {
            self.started = true;
            let now = self.now();
            let cluster = self.cluster.is_some();
            if self.unreachable {
                // The cluster option is set and the Coordinator could not
                // be reached (R1.1 criterion 5): the Session starts on the
                // Cluster and loses it at once, so that the fallback
                // option decides what happens to its calls.
                self.inputs.push_back((Input::SessionStart { now, cluster: true }, None));
                self.inputs.push_back((Input::ClusterLost { now }, None));
            } else {
                self.inputs.push_back((Input::SessionStart { now, cluster }, None));
            }
        }
        self.drain()?;
        match self.bridge.poll(wait)? {
            Poll::Message(msg) => self.handle(msg)?,
            Poll::Idle => {}
            Poll::Closed => {
                let now = self.now();
                self.inputs.push_back((Input::Why3findDone { now }, None));
                self.drain()?;
                self.end_sharing();
                // What a race that has ended left to certify: nothing waits
                // for its label any more.
                while let Some((call, run)) = self.certs.first().map(|c| (c.call, c.asked_by)) {
                    self.cert_abort(call, run);
                }
                self.trace.end_turn(&mut self.env, now)?;
                return Ok(true);
            }
        }
        self.cluster_events()?;
        self.reconnect();
        // Proof Jobs that are late, or whose Cluster is gone, end.
        let gone = self.cluster.is_none();
        self.cert_fallback(gone)?;
        self.reap()?;
        self.measure_start()?;
        // Deadlines of races and of Goals, heartbeats and the Coordinator's
        // silence are checked regularly in a Session with a Cluster, also
        // after it has lost it: the deadline of a Goal stays. A
        // certification has deadlines in every Session.
        let now = self.now();
        if (self.address.is_some() || !self.certs.is_empty()) && now - self.last_tick >= self.tick_period {
            self.last_tick = now;
            self.inputs.push_back((Input::Tick { now }, None));
        }
        self.drain()?;
        let now = self.now();
        self.trace.end_turn(&mut self.env, now)?;
        Ok(false)
    }

    pub fn state(&self) -> &State {
        self.state.as_ref().expect("the state is present between steps")
    }

    /// Which start of the Coordinator this Session is connected to.
    pub fn incarnation(&self) -> Option<u64> {
        self.incarnation
    }

    /// The Workers of which the operator revoked a credential, as far as
    /// this Session knows.
    pub fn revoked(&self) -> BTreeSet<String> {
        self.authority.revoked().iter().map(|(worker, _)| worker.clone()).collect()
    }

    /// The version of the Worker registry in use.
    pub fn registry(&self) -> Option<u64> {
        self.authority.version()
    }

    /// The name of this Session in its Jobs.
    pub fn id(&self) -> &str {
        &self.session_id
    }

    /// The number that the machine knows a Goal by, by why3find's
    /// identifier of it.
    pub fn goal_number(&self, gid: &str) -> Option<u64> {
        self.goals.get(gid).map(|goal| goal.id)
    }

    /// The numbers that the machine knows the open calls by, by why3find's
    /// identifiers of them.
    pub fn call_numbers(&self) -> &BTreeMap<String, CallId> {
        &self.call_ids
    }

    /// The label of every Goal that was announced, by source file, as the
    /// final write records them.
    pub fn labels(&self) -> BTreeMap<String, Vec<GoalLabel>> {
        goal_labels(self.state(), &self.goals)
    }

    /// The final write (R1.5 criterion 14) of a Session that has ended, on
    /// the proof files that why3find wrote: the number of Goals by label and
    /// the number of conflicts.
    pub fn final_write(&mut self) -> Result<(BTreeMap<String, u64>, u64), SessionError> {
        let files = self.labels();
        final_write(&mut self.env, &self.dir, self.lock_hash, files)
    }

    /// Starts a Session: connects to the Cluster if one is configured
    /// (R1.1 criterion 5: without a connection, the address is named and
    /// the Session proves locally).
    pub fn start(
        mut env: E,
        bridge: W,
        config: Config,
        standalone: Rc<RefCell<BTreeSet<(String, String)>>>,
    ) -> Result<Session<E, W>, SessionError> {
        let certify = config.certification.is_some();
        // No two Sessions have one identifier, and a simulated Session has
        // the same one in every run from the same seed.
        let session_id = env.random()?.to_hex()[..24].to_string();
        let operator = config.cluster.as_ref().map(|c| c.operator);
        let mut authority = accept::Authority::new(operator);
        if let Some(cluster) = &config.cluster {
            authority.hold(cluster.registry.clone());
            // The registry and the revocations that earlier Sessions of this
            // project got.
            if let Some(registry) = crate::revocations::load_registry(&mut env, &config.dir) {
                authority.signed_registry_arrived(&registry);
            }
            for revocation in crate::revocations::load(&mut env, &config.dir) {
                authority.revocation_arrived(&revocation);
            }
        }
        let mut trace = match &config.trace {
            Some((path, retention)) => TraceWriter::to_file(&mut env, "front-end", path.clone(), *retention)?,
            // On by default: the most recent steps, in memory (D-11).
            None => TraceWriter::in_memory("front-end", config.trace_keep),
        };
        let configured = config.cluster.is_some();
        let fallback = if config.fallback_unresolved { "its calls are unresolved" } else { "proving locally" };
        let address = config.cluster.as_ref().map(|c| c.address.clone());
        let pool_address = config.cluster.as_ref().and_then(|c| c.pool.clone());
        let sharing = config.sharing && pool_address.is_some();
        let cluster = config.cluster.and_then(|c| match env.connect(&c.address, config.connect_limit) {
            Ok(peer) => {
                trace.send(&mut env, peer, &Message::FrontEndHello { session: session_id.clone() });
                Some(peer)
            }
            Err(e) => {
                eprintln!(
                    "dp-frontend: no connection to the Coordinator at {}: {e}; {fallback}",
                    c.address
                );
                None
            }
        });
        let unreachable = configured && cluster.is_none();
        // The hello is out before the first turn.
        let now = env.now();
        trace.end_turn(&mut env, now)?;
        let silence = config.silence_limit.as_micros() as u64;
        let beat = config.beat_period.as_micros() as u64;
        let now = env.now();
        let seeds = config.portfolio_seeds.max(1);
        let mut session = Session {
            env,
            bridge,
            platform: current_platform(),
            dir: config.dir.clone(),
            lock_hash: config.lock_hash,
            cluster,
            sharing,
            pool_address,
            pool: None,
            address,
            fallback,
            connect_limit: config.connect_limit,
            silence_limit: silence,
            connection: 0,
            welcomed: false,
            reconnect_at: None,
            blobs: BTreeSet::new(),
            seeds,
            hardness: config.hardness,
            fast_remote: config.fast_remote,
            authority,
            incarnation: None,
            session_id,
            state: None,
            inputs: VecDeque::new(),
            heard: VecDeque::new(),
            trace,
            provers: None,
            names: BTreeMap::new(),
            goals: BTreeMap::new(),
            call_ids: BTreeMap::new(),
            calls: BTreeMap::new(),
            past: BTreeMap::new(),
            prints: BTreeMap::new(),
            local: BTreeMap::new(),
            local_results: 0,
            jobs: BTreeMap::new(),
            awaiting: BTreeMap::new(),
            standalone,
            use_cache: !config.args.iter().any(|a| a == "--no-cache"),
            record: config.record.clone(),
            export: config.export.clone(),
            export_index: config.export_index.clone(),
            exported: std::collections::BTreeSet::new(),
            run_seed: config.run_seed,
            run_seeds: BTreeMap::new(),
            spent: BTreeMap::new(),
            counts: BTreeMap::new(),
            cache_hits: 0,
            remote_proofs: 0,
            last_tick: now,
            // Often enough to see a silence or a due heartbeat in time.
            tick_period: if silence == 0 { 200_000 } else { (beat.min(silence) / 4).clamp(1, 200_000) },
            started: false,
            portfolio: config.portfolio.clone(),
            certification: config.certification.clone(),
            missed: BTreeSet::new(),
            checkers: result_cache::checker_identities(
                &config.lock,
                &dp_formats::tcb::checkers(dp_cert::TCB_DOCUMENT.as_bytes(), dp_formats::tcb::LIMIT).unwrap_or_default(),
            ),
            certs: Vec::new(),
            imported: BTreeMap::new(),
            resolving: Vec::new(),
            cert_runs: 0,
            cert_sources: BTreeMap::new(),
            fast_budget: config.fast_budget.map(|d| (d.as_micros() as u64).max(1)),
            unreachable,
            job_margin: config.job_margin.as_micros() as u64,
            stored: BTreeMap::new(),
            reported: BTreeMap::new(),
            classified: (0, 0),
            partitioning: config.partitioning,
            splits: BTreeMap::new(),
            leaf_jobs: BTreeMap::new(),
            leaf_results: BTreeMap::new(),
            matrix: Matrix {
                limit: config.matrix.map(|d| d.as_micros() as u64),
                jobs: config.jobs.max(1),
                ..Matrix::default()
            },
            lock: config.lock,
        };
        let unpatched = session.pins(&[Kind::UnpatchedSolver]);
        session.state = Some(frontend::FrontEnd::init(&frontend::Config {
            partitioning: config.partitioning.is_some(),
            local_jobs: config.jobs.max(1) as u64,
            seeds,
            portfolio: config.portfolio.len() as u64,
            hardness: config.hardness,
            max_open: config.max_open.max(1),
            race_limit: config.race_limit.as_micros() as u64,
            fast_remote: config.fast_remote,
            local_racer: config.local_racer,
            job_margin: config.job_margin.as_micros() as u64,
            goal_limit: config.goal_limit.as_micros() as u64,
            silence_limit: silence,
            beat_period: beat,
            certify,
            certify_all: config.certify_all && certify,
            cert_limits: Limits {
                proof: config.cert_limits.0.as_micros() as u64,
                check: config.cert_limits.1.as_micros() as u64,
            },
            fallback_unresolved: config.fallback_unresolved,
            stop_on_invalid: config.stop_on_invalid,
            unpatched,
            empty_imports_hash: core_hash(hash::imports_hash(&[])),
            sharing,
        }));
        Ok(session)
    }
}

/// The solver's name in a prover name of why3find (`name@version`).
fn solver_name(prover: &str) -> &str {
    prover.split_once('@').map_or(prover, |(name, _)| name)
}

/// The step of why3find's strategy, as dp-core names it.
fn strategy_step(step: StrategyStep) -> frontend::StrategyStep {
    match step {
        StrategyStep::Fast => frontend::StrategyStep::Fast,
        StrategyStep::Parallel => frontend::StrategyStep::Parallel,
        StrategyStep::ParallelLong => frontend::StrategyStep::ParallelLong,
        StrategyStep::Replay => frontend::StrategyStep::Replay,
    }
}

fn label_name(label: Label) -> &'static str {
    match label {
        Label::ProvedStandalone => "proved-standalone",
        Label::Certified => "certified",
        Label::NonProof(outcome) => outcome_name(outcome),
    }
}

fn outcome_name(outcome: Outcome) -> &'static str {
    match outcome {
        Outcome::StandaloneInvalid | Outcome::DependentInvalid => "invalid",
        Outcome::CheckedIncomplete => "checked-incomplete",
        Outcome::Unchecked => "unchecked",
        Outcome::Timeout => "timeout",
        Outcome::Unknown => "unknown",
        Outcome::Failed => "failed",
        Outcome::Unresolved => "unresolved",
    }
}

/// The label of every announced Goal, by source file.
fn goal_labels(state: &State, goals: &BTreeMap<String, Goal>) -> BTreeMap<String, Vec<GoalLabel>> {
    let mut files: BTreeMap<String, Vec<GoalLabel>> = BTreeMap::new();
    for goal in goals.values() {
        let recorded = frontend::verdict_of(&state.verdicts, goal.id).map(|v| v.label);
        let label = verdict::final_label(recorded, &goal.outcomes);
        let proof = !matches!(label, Label::NonProof(_));
        // A conflict is between the Results of the Goal (R7.2 criterion 7):
        // a late proof and an Invalid answer are one too, whatever the
        // Verdict is.
        let proved = match goal.proofs.first().map(|p| p.said.as_str()) {
            Some("certified") => Label::Certified,
            Some(_) => Label::ProvedStandalone,
            None => label,
        };
        let conflict = if verdict::conflict(proved, goal.invalid.len() as u64) {
            let invalid = goal.invalid.iter().map(|run| ConflictEntry { said: "invalid".to_string(), run: run.clone() });
            goal.proofs.iter().cloned().chain(invalid).collect()
        } else {
            Vec::new()
        };
        files.entry(goal.file.clone()).or_default().push(GoalLabel {
            theory: goal.theory.clone(),
            name: goal.name.clone(),
            steps: goal.steps.clone(),
            entry: DpEntry {
                // R2.3 criterion 6: for a Verdict from the leaf Results of
                // a partitioned Goal_Version, the hash of the recorded
                // Partition tree and the fields of every leaf Result.
                tree: if label == Label::Certified { goal.tree } else { None },
                label: label_name(label).to_string(),
                replay: match (proof, label == Label::Certified && goal.tree.is_some()) {
                    (false, _) => Vec::new(),
                    (true, true) => goal.leaves.clone(),
                    (true, false) => goal.replay.clone().into_iter().collect(),
                },
                // R2.3 criterion 3: what the certified Result imported.
                imports: if label == Label::Certified { goal.imports.clone() } else { Vec::new() },
                imports_hash: hash::imports_hash(if label == Label::Certified { &goal.imports } else { &[] }),
                certificate: if label == Label::Certified { goal.certificate } else { None },
                conflict,
                invalid: goal.invalid.clone(),
            },
            proof,
        });
    }
    files
}

/// The final write (R1.5 criterion 14): every proof file that why3find
/// wrote gets the label of each of its Goals and the Lock_File hash.
/// Returns the number of Goals by label and the number of conflicts.
fn final_write(
    env: &mut impl Env,
    dir: &Path,
    lock_hash: Hash,
    files: BTreeMap<String, Vec<GoalLabel>>,
) -> Result<(BTreeMap<String, u64>, u64), SessionError> {
    let unresolved = DpEntry { tree: None,
        label: "unresolved".to_string(),
        replay: Vec::new(),
        imports: Vec::new(),
        imports_hash: hash::imports_hash(&[]),
        certificate: None,
        conflict: Vec::new(),
        invalid: Vec::new(),
    };
    let mut labels = BTreeMap::new();
    let mut conflicts = 0;
    for (file, goals) in files {
        let path = proofs::proof_file(dir, &file);
        let report = proofs::rewrite(env, &path, lock_hash, &goals, &unresolved)?;
        for (label, n) in report.labels {
            *labels.entry(label).or_insert(0) += n;
        }
        for conflict in &report.conflicts {
            conflicts += 1;
            eprintln!("dp-frontend: conflict: {}: {conflict}", path.display());
        }
        for goal in report.withdrawn {
            eprintln!(
                "dp-frontend: {}: {goal} was written as proved without a proof label of this Session; it is written as not proved",
                path.display()
            );
        }
    }
    Ok((labels, conflicts))
}

/// Runs one Session and returns the exit status for Creusot_CLI.
/// The executable of the process that started this one, when that is the
/// Creusot_CLI (`cargo-creusot`, which runs its backend as a child).
/// Nothing when another program started the Session, a test or a script
/// for example: then there is no Creusot_CLI of this Session to check.
fn creusot_cli() -> Option<PathBuf> {
    let parent = std::os::unix::process::parent_id();
    // Linux says what a process runs; elsewhere `ps` does.
    let path = fs::read_link(format!("/proc/{parent}/exe")).ok().or_else(|| {
        let out = std::process::Command::new("/bin/ps").args(["-o", "comm=", "-p", &parent.to_string()]).output().ok()?;
        let text = String::from_utf8(out.stdout).ok()?;
        let text = text.trim();
        (!text.is_empty()).then(|| PathBuf::from(text))
    })?;
    let path = fs::canonicalize(&path).unwrap_or(path);
    let name = path.file_name()?.to_string_lossy().into_owned();
    // Nix wraps a program as `.<name>-wrapped`.
    (name == "cargo-creusot" || name == ".cargo-creusot-wrapped").then_some(path)
}

pub fn run(config: Config) -> Result<i32, SessionError> {
    let platform = current_platform();
    // R7.7 criterion 3: why3find itself is a local executable of the Session.
    let why3find = fs::canonicalize(&config.why3find)
        .map_err(|e| SessionError::Pin(format!("{}: {e}", config.why3find.display())))?;
    let actual = file_hash(&why3find)?;
    let pinned: Vec<_> = config.lock.pins(Kind::Why3find, &platform).map(|(_, h)| h).collect();
    if !pinned.contains(&actual) {
        return Err(SessionError::Pin(format!(
            "why3find ({}): binary hash {actual:?}, Lock_File pins {pinned:?}",
            why3find.display()
        )));
    }
    // And so is the Creusot_CLI that started this Session, when one did
    // (R7.9: its patched build has a Lock_File entry).
    if let Some(cli) = creusot_cli() {
        let actual = file_hash(&cli)?;
        let pinned: Vec<_> = config.lock.pins(Kind::Creusot, &platform).map(|(_, h)| h).collect();
        if !pinned.contains(&actual) {
            return Err(SessionError::Pin(format!(
                "Creusot_CLI ({}): binary hash {actual:?}, Lock_File pins {pinned:?}",
                cli.display()
            )));
        }
    }
    let standalone = Rc::new(RefCell::new(BTreeSet::new()));
    let proved = Rc::clone(&standalone);
    // why3find blocks on its cache messages, so the bridge answers them
    // itself. The Result_Cache proper is consulted when a prover call
    // arrives, after the Goal is printed; why3find's own lookup is a miss.
    let responder = move |msg: &FromWhy3find| match msg {
        FromWhy3find::CacheGet { rid, .. } => {
            Some(ToWhy3find::Cache { rid: rid.clone(), result: ProverResult::NoResult })
        }
        // The legacy cache layout holds proved-standalone Results only
        // (R7.5 criterion 7).
        FromWhy3find::CacheSet { rid, gid, prover, result } => Some(ToWhy3find::Stored {
            rid: rid.clone(),
            store: matches!(result, ProverResult::Valid { .. })
                && proved.borrow().contains(&(gid.clone(), prover.clone())),
        }),
        _ => None,
    };
    // Two Sessions that start in one project directory at the same time
    // would both have why3find create its cache directory, and the second
    // fails on it (found 2026-11-25). The directory exists before either
    // why3find starts.
    fs::create_dir_all(config.dir.join(".why3find"))?;
    let bridge = Bridge::start(&why3find, &config.args, &config.dir, MESSAGE_LIMIT, Box::new(responder))?;
    let env = OsEnv::new("dp-frontend")?;
    let mut session = Session::start(env, bridge, config, standalone)?;
    let result = loop {
        match session.turn(Duration::from_millis(5)) {
            Ok(false) => {}
            Ok(true) => break Ok(()),
            Err(e) => break Err(e),
        }
    };
    for call in std::mem::take(&mut session.local).into_keys() {
        session.env.kill(call);
    }
    session.trace.finish(&mut session.env)?;
    // A Session that failed says what it did last: the steps that the
    // default trace kept go to the project's cache directory. Not after a
    // pin mismatch: such a Session leaves the project as it was (R7.7
    // criterion 3), and what stopped it is in its message.
    if matches!(&result, Err(e) if !matches!(e, SessionError::Pin(_))) {
        let kept = session.trace.kept();
        let path = session.dir.join(".dp-cache").join("last-trace");
        if !kept.is_empty() && session.env.write_file(&path, &kept).is_ok() {
            eprintln!("dp-frontend: the last steps of the Session are in {}", path.display());
        }
    }
    let files = goal_labels(session.state(), &session.goals);
    let Session {
        bridge, state, counts, cache_hits, remote_proofs, spent, dir, lock_hash, cert_sources, classified, mut env, ..
    } = session;
    match result {
        Ok(()) => {
            let status = bridge.wait()?;
            let state = state.expect("the state is present between steps");
            // why3find has written its proof files; now the final write.
            let (labels, conflicts) = final_write(&mut env, &dir, lock_hash, files)?;
            let verdicts =
                state.verdicts.entries.iter().filter(|v| v.label == Label::ProvedStandalone).count();
            let certified = state.verdicts.entries.iter().filter(|v| v.label == Label::Certified).count();
            if certified > 0 || !cert_sources.is_empty() {
                let sources: Vec<_> = cert_sources.iter().map(|(from, n)| format!("{n} {from}")).collect();
                eprintln!("dp-frontend: {certified} certified Verdicts; certificates checked: {}", sources.join(", "));
            }
            let summary: Vec<_> = counts.iter().map(|(label, n)| format!("{n} {label}")).collect();
            eprintln!(
                "dp-frontend: {verdicts} proved-standalone Verdicts ({remote_proofs} from Workers, {cache_hits} Result_Cache hits); prover results: {}",
                if summary.is_empty() { "none".to_string() } else { summary.join(", ") }
            );
            if classified.0 > 0 {
                eprintln!("dp-frontend: {} of {} escalated Goals were classified as Hard_Goals", classified.1, classified.0);
            }
            // The report of labels (R7.2 criterion 6): Goals of the proof
            // files by label.
            let by_label: Vec<_> = labels.iter().map(|(label, n)| format!("{n} {label}")).collect();
            eprintln!(
                "dp-frontend: Goals by label: {}",
                if by_label.is_empty() { "none".to_string() } else { by_label.join(", ") }
            );
            if std::env::var_os("DP_PROFILE").is_some() {
                let parts: Vec<_> = spent.iter().map(|(k, d)| format!("{k} {:.2}s", d.as_secs_f64())).collect();
                eprintln!("dp-frontend: time in {}", parts.join(", "));
            }
            // A proof and an Invalid answer for one Goal: the Session does
            // not end as a success (R7.2 criterion 8).
            if conflicts > 0 {
                eprintln!("dp-frontend: {conflicts} Goals have a proof label and an Invalid answer");
                return Ok(status.code().filter(|c| *c != 0).unwrap_or(1));
            }
            Ok(status.code().unwrap_or(1))
        }
        Err(e) => {
            // Dropping the bridge closes the pipe: why3find exits without
            // writing its proof files, so the previous ones stay.
            drop(bridge);
            Err(e)
        }
    }
}
