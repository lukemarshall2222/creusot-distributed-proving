//! Messages between the Front_End, the Coordinator, the Workers and the
//! operator's tool, with the signed Results and operator commands that they
//! carry (design: Data Models). The Worker registry and the revocations are
//! in [`crate::registry`], the status report in [`crate::status`].
//!
//! The messages are those of whole-goal Jobs on Unpatched_Solvers: there is
//! no Lemma traffic yet. A Job names its Printed_Goal by Task_Hash; the
//! bytes travel once, as a task blob. A Result carries the solver's output
//! and exit status, not an answer: the Front_End reads the answer with its
//! own pinned driver.

use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

use crate::{
    hash::{self, Hash},
    provenance::LemmaMessage,
    sexp::{self, Fault, Sexp},
    status::StatusReport,
};
pub use crate::registry::{Registry, Revocation, SignedRegistry};

// One domain tag for each thing that is signed: no signature of one kind
// is one of another kind, whatever keys are used.
const SIG_RESULT: &str = "dp/sig/result/v5";
const SIG_HELLO: &str = "dp/sig/hello/v1";
const SIG_OPERATOR: &str = "dp/sig/operator/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodeError(pub Fault);

impl From<DecodeError> for Fault {
    fn from(e: DecodeError) -> Fault {
        e.0
    }
}

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "not a cluster message: {}", self.0)
    }
}

impl std::error::Error for DecodeError {}

pub(crate) fn a(s: &str) -> Sexp {
    Sexp::atom(s)
}

pub(crate) fn n(v: u64) -> Sexp {
    Sexp::atom(v.to_string())
}

/// An error about the items of the value that is being read: the caller
/// that holds the value gives the error its place.
pub(crate) fn err<T>(what: &str) -> Result<T, DecodeError> {
    Err(DecodeError(Fault::new(what)))
}

/// An error about the value `s`.
pub(crate) fn err_at<T>(s: &Sexp, what: &str) -> Result<T, DecodeError> {
    Err(DecodeError(Fault::at(s, what)))
}

/// The error with its byte offset in the print of `root`, the value that
/// was read (R7.10 criterion 2).
pub(crate) fn located<T>(root: &Sexp, read: Result<T, DecodeError>) -> Result<T, DecodeError> {
    read.map_err(|e| DecodeError(e.0.within(root).located(root)))
}

pub(crate) fn text(s: &Sexp) -> Result<String, DecodeError> {
    s.as_str().map(str::to_string).ok_or_else(|| DecodeError(Fault::at(s, "expected a text atom")))
}

pub(crate) fn bytes(s: &Sexp) -> Result<Vec<u8>, DecodeError> {
    s.as_atom().map(<[u8]>::to_vec).ok_or_else(|| DecodeError(Fault::at(s, "expected an atom")))
}

pub(crate) fn number(s: &Sexp) -> Result<u64, DecodeError> {
    let t = s.as_str().ok_or_else(|| DecodeError(Fault::at(s, "expected a number")))?;
    let canonical =
        !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()) && (t == "0" || !t.starts_with('0'));
    match t.parse() {
        Ok(v) if canonical => Ok(v),
        _ => err_at(s, "expected a canonical decimal number"),
    }
}

pub(crate) fn hash(s: &Sexp) -> Result<Hash, DecodeError> {
    let b = s.as_atom().ok_or_else(|| DecodeError(Fault::at(s, "expected a hash")))?;
    <[u8; 32]>::try_from(b).map(Hash).or_else(|_| err_at(s, "a hash has 32 bytes"))
}

pub(crate) fn items(s: &Sexp) -> Result<&[Sexp], DecodeError> {
    s.as_list().ok_or_else(|| DecodeError(Fault::at(s, "expected a list")))
}

pub(crate) fn signature(s: &Sexp) -> Result<[u8; 64], DecodeError> {
    <[u8; 64]>::try_from(bytes(s)?).or_else(|_| err_at(s, "a tag has 64 bytes"))
}

pub(crate) fn key_bytes(s: &Sexp) -> Result<[u8; 32], DecodeError> {
    <[u8; 32]>::try_from(bytes(s)?).or_else(|_| err_at(s, "a key has 32 bytes"))
}

/// What a Job asks a Worker for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JobKind {
    /// The prover's answer on the Printed_Goal.
    Prove,
    /// A certificate: the prover proves the Printed_Goal again and prints
    /// its proof, which is the Result's output (R5.2). The proof is not
    /// trusted; the Front_End has the pinned checker check it.
    Certify,
}

/// What a Solver_Configuration says beyond its prover and its seed (R2.1
/// criterion 1). A Job carries it exactly as the project declares it, a
/// Result repeats it, and `proof.json` records it.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Configuration {
    pub name: String,
    /// The pinned version of the prover.
    pub version: String,
    /// The option list, which the solver gets unchecked (OQ-N37).
    pub options: Vec<String>,
    /// The name of a Why3 driver; `None`: that of the prover configuration.
    pub driver: Option<String>,
    /// The Transformation_Pipeline.
    pub pipeline: Vec<String>,
}

impl Configuration {
    /// The bytes that stand for the pipeline in a Task_Hash.
    pub fn pipeline_hash(&self) -> Vec<u8> {
        hash::pipeline_hash(&self.pipeline)
    }

    pub(crate) fn encode(&self) -> Sexp {
        Sexp::list([
            a(&self.name),
            a(&self.version),
            Sexp::list(self.options.iter().map(|o| a(o))),
            Sexp::list(self.driver.iter().map(|d| a(d))),
            Sexp::list(self.pipeline.iter().map(|t| a(t))),
        ])
    }

    pub(crate) fn decode(s: &Sexp) -> Result<Configuration, DecodeError> {
        let texts = |s: &Sexp| items(s)?.iter().map(text).collect::<Result<Vec<_>, _>>();
        match items(s)? {
            [name, version, options, driver, pipeline] => Ok(Configuration {
                name: text(name)?,
                version: text(version)?,
                options: texts(options)?,
                driver: match items(driver)? {
                    [] => None,
                    [name] => Some(text(name)?),
                    _ => return err_at(driver, "driver"),
                },
                pipeline: texts(pipeline)?,
            }),
            _ => err_at(s, "Solver_Configuration"),
        }
    }
}

/// One Job: one run of one prover on one Printed_Goal, which the Job names
/// by its Task_Hash. The bytes are in the [`TaskBlob`] with that hash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Job {
    pub kind: JobKind,
    /// Names the Session and, within it, the Job.
    pub job_id: String,
    /// The Goal_Version that it is for: the goal path, as text, and the
    /// Goal_Hash (R1.7 criterion 9).
    pub goal: String,
    pub goal_hash: Hash,
    /// The prover, as the prover configuration names it (`name@version`).
    pub prover: String,
    /// The hashes of the prover's solver binary that the submitter's
    /// Lock_File lists, one for each platform: the Coordinator gives the Job
    /// only to a Worker that has one of them (R1.1 criteria 4 and 11).
    pub binaries: Vec<Hash>,
    /// Names the Printed_Goal.
    pub task_hash: Hash,
    /// Extension of the prover's input file, with its dot, as the
    /// submitter's Driver has it ([`plain_extension`]). The Worker does not
    /// name its file by it: it runs the Job only if this is the extension
    /// that it gives the prover's input itself ([`input_extension`]).
    pub extension: String,
    /// The reference time limit in microseconds.
    pub micros: u64,
    /// The seed of the Solver_Configuration, or `None` for the seed of the
    /// Worker's prover configuration. The seed and the option list of
    /// `config` are all that a Job can add to the command line that a
    /// Worker runs.
    pub seed: Option<u64>,
    /// The rest of the Solver_Configuration (R2.1 criterion 6).
    pub config: Configuration,
    /// What the Worker needs to exchange Lemmas for the Job; `None`: the
    /// Job runs without exchange (R3.1 criterion 1).
    pub sharing: Option<JobSharing>,
    /// The Partition that the Job is for; `None`: the whole Goal_Version
    /// (R2.2 criterion 21, R3.5).
    pub partition: Option<JobPartition>,
}

/// The Partition of a Job (R3.5): its identifier in the Partition tree that
/// the Front_End recorded, and its Partition_Assumptions in the order of
/// the tree path, each the text of a term in the names of the Printed_Goal.
/// The Job's Printed_Goal is the problem of the Partition
/// (`partition::problem`): it has these assumptions as its last assertions,
/// and its Task_Hash is the Job's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobPartition {
    pub id: u64,
    pub assumptions: Vec<Vec<u8>>,
}

/// Whether a prover name (`name` or `name@version`) names Alt-Ergo, which
/// takes no part in the exchange of Lemmas (R3.1 criteria 18 and 19, design
/// decision D-18). The Front_End and the Worker both ask this function.
pub fn names_alt_ergo(prover: &str) -> bool {
    let name = prover.split_once('@').map_or(prover, |(name, _)| name);
    name.eq_ignore_ascii_case("alt-ergo")
}

/// Whether a text is an extension that a file name of this system takes:
/// a dot and one to eight ASCII letters or digits. A component puts no
/// other text into the name of a file that a solver or a checker reads. A
/// solver prints the name of its input in what it says about it, so a
/// name with a line break could hold a line that reads as an answer
/// (audit item 3 of 2026-12-22), and one with a `/` names another place.
pub fn plain_extension(extension: &str) -> bool {
    extension.strip_prefix('.').is_some_and(|rest| {
        (1..=8).contains(&rest.len()) && rest.bytes().all(|b| b.is_ascii_alphanumeric())
    })
}

/// The extension of the input file of a prover (`name` or `name@version`)
/// whose solver this system knows: the one of the pinned Driver of the
/// prover, by which the solver also chooses the language that it reads.
/// A Worker gives the input of such a prover this extension and no other,
/// whatever the Job says, and the Front_End takes a Worker's Result for
/// such a prover only where its own Driver has this extension: the prover
/// is a signed field of the Result, so the extension of the run is known
/// from the Result without a field of its own. `None`: another prover,
/// whose extension the Worker's operator states.
pub fn input_extension(prover: &str) -> Option<&'static str> {
    let name = prover.split_once('@').map_or(prover, |(name, _)| name).to_ascii_lowercase();
    match name.as_str() {
        // Alt-Ergo 2.6, whose Driver prints SMT-LIB with polymorphism;
        // the Drivers of older versions name their files `.ae` or `.why`,
        // and no Job of such a version goes to a Worker.
        "alt-ergo" => Some(".psmt2"),
        "z3" | "cvc5" | "cvc4" => Some(".smt2"),
        _ => None,
    }
}

/// What a Job says for the exchange of Lemmas (R3.1 criteria 1 and 12). The
/// Worker registers the Job at the Lemma_Pool with these and with what it
/// computes itself from the Job's blob.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobSharing {
    pub session: String,
    /// The Task_Hash of the base problem `B` of the Goal_Version.
    pub base_task_hash: Hash,
    /// The sibling group; none where cross-goal sharing is disabled.
    pub group: Option<String>,
    /// The import mark: the Job's solver may get Lemmas (R3.1 criterion 2).
    pub import: bool,
}

/// A Printed_Goal with what identifies the Driver that printed it: the
/// arguments of its Task_Hash. The message does not state the hash, so
/// nobody can send bytes under a hash that is not theirs; whoever receives
/// a blob computes it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskBlob {
    pub driver: Vec<u8>,
    /// What stands for the Transformation_Pipeline: `hash::pipeline_hash`.
    pub pipeline: Vec<u8>,
    /// The Printed_Goal.
    pub goal: Vec<u8>,
}

impl TaskBlob {
    pub fn task_hash(&self) -> Hash {
        hash::task_hash(&self.goal, &self.driver, &self.pipeline)
    }
}

pub(crate) fn optional(v: Option<u64>) -> Sexp {
    match v {
        Some(v) => Sexp::list([n(v)]),
        None => Sexp::list([]),
    }
}

pub(crate) fn optional_number(s: &Sexp) -> Result<Option<u64>, DecodeError> {
    match items(s)? {
        [] => Ok(None),
        [v] => Ok(Some(number(v)?)),
        _ => err_at(s, "optional number"),
    }
}

impl Job {
    fn encode(&self) -> Vec<Sexp> {
        vec![
            a(match self.kind {
                JobKind::Prove => "prove",
                JobKind::Certify => "certify",
            }),
            a(&self.job_id),
            a(&self.goal),
            Sexp::atom(self.goal_hash.0),
            a(&self.prover),
            Sexp::list(self.binaries.iter().map(|h| Sexp::atom(h.0))),
            Sexp::atom(self.task_hash.0),
            a(&self.extension),
            n(self.micros),
            optional(self.seed),
            self.config.encode(),
            Sexp::list(self.sharing.iter().flat_map(|s| {
                [
                    a(&s.session),
                    Sexp::atom(s.base_task_hash.0),
                    Sexp::list(s.group.iter().map(|g| a(g))),
                    a(if s.import { "yes" } else { "no" }),
                ]
            })),
            Sexp::list(
                self.partition.iter().flat_map(|p| [n(p.id), Sexp::list(p.assumptions.iter().map(Sexp::atom))]),
            ),
        ]
    }

    fn decode(fields: &[Sexp]) -> Result<Job, DecodeError> {
        match fields {
            [kind, job_id, goal, goal_hash, prover, binaries, task_hash, extension, micros, seed, config, sharing, partition] => Ok(Job {
                kind: match kind.as_str() {
                    Some("prove") => JobKind::Prove,
                    Some("certify") => JobKind::Certify,
                    _ => return err_at(kind, "job kind"),
                },
                job_id: text(job_id)?,
                goal: text(goal)?,
                goal_hash: hash(goal_hash)?,
                prover: text(prover)?,
                binaries: items(binaries)?.iter().map(hash).collect::<Result<_, _>>()?,
                task_hash: hash(task_hash)?,
                extension: match text(extension)? {
                    e if plain_extension(&e) => e,
                    _ => return err_at(extension, "extension"),
                },
                micros: number(micros)?,
                seed: optional_number(seed)?,
                config: Configuration::decode(config)?,
                sharing: match items(sharing)? {
                    [] => None,
                    [session, base, group, import] => Some(JobSharing {
                        session: text(session)?,
                        base_task_hash: hash(base)?,
                        group: match items(group)? {
                            [] => None,
                            [g] => Some(text(g)?),
                            _ => return err_at(group, "group"),
                        },
                        import: match import.as_str() {
                            Some("yes") => true,
                            Some("no") => false,
                            _ => return err_at(import, "import mark"),
                        },
                    }),
                    _ => return err_at(sharing, "sharing"),
                },
                partition: match items(partition)? {
                    [] => None,
                    [id, assumptions] => Some(JobPartition {
                        id: number(id)?,
                        assumptions: items(assumptions)?.iter().map(bytes).collect::<Result<_, _>>()?,
                    }),
                    _ => return err_at(partition, "partition"),
                },
            }),
            _ => err("job"),
        }
    }
}

/// The fields of a Result that its Worker signs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResultFields {
    /// Names this Result among all of its Worker's (R1.3 criterion 1):
    /// `hash::result_id`.
    pub result_id: Hash,
    pub job_id: String,
    /// The goal path, as the Job named it.
    pub goal: String,
    /// Task_Hash of the Printed_Goal that the solver ran on.
    pub task_hash: Hash,
    pub prover: String,
    /// The seed that the solver ran with, as the Job named it.
    pub seed: Option<u64>,
    /// The rest of the Solver_Configuration, as the Job gave it.
    pub config: Configuration,
    /// Hash of the solver binary that ran.
    pub binary_hash: Hash,
    pub worker: String,
    /// The solver's exit status, when it exited by itself.
    pub status: Option<u32>,
    /// The run was ended at its time limit.
    pub timed_out: bool,
    /// The start of the solver's output.
    pub output: Vec<u8>,
    pub elapsed_micros: u64,
    /// The Worker's Calibration of the prover, by its identifier
    /// (`hash::calibration_id`) and its value in millionths, the reference
    /// time limit of the Job, and the local time limit that the run had
    /// (R1.4 criterion 2).
    pub calibration_id: Hash,
    pub velocity: u64,
    pub reference_micros: u64,
    pub local_micros: u64,
    /// The identifiers of the Lemmas and Instantiation_Hints that were
    /// delivered to the solver, in the order of delivery (R3.1 criterion
    /// 13).
    pub imports: Vec<Hash>,
    /// The hash of that list, `hash::imports_hash`; the hash of the empty
    /// list when there were none (R1.3 criterion 1). The Front_End
    /// recomputes it from the list and discards a Result where they
    /// differ (criterion 7).
    pub imports_hash: Hash,
    /// The Partition that the Job was for, as the Job named it; `None` for
    /// a Job for the whole Goal_Version (R3.5 criterion 5).
    pub partition: Option<u64>,
}

impl ResultFields {
    fn encode(&self) -> Sexp {
        Sexp::list([
            Sexp::atom(self.result_id.0),
            a(&self.job_id),
            a(&self.goal),
            Sexp::atom(self.task_hash.0),
            a(&self.prover),
            optional(self.seed),
            self.config.encode(),
            Sexp::atom(self.binary_hash.0),
            a(&self.worker),
            match self.status {
                Some(s) => Sexp::list([n(u64::from(s))]),
                None => Sexp::list([]),
            },
            a(if self.timed_out { "timed-out" } else { "exited" }),
            Sexp::atom(&self.output),
            n(self.elapsed_micros),
            Sexp::atom(self.calibration_id.0),
            n(self.velocity),
            n(self.reference_micros),
            n(self.local_micros),
            Sexp::list(self.imports.iter().map(|h| Sexp::atom(h.0))),
            Sexp::atom(self.imports_hash.0),
            optional(self.partition),
        ])
    }

    fn decode(s: &Sexp) -> Result<ResultFields, DecodeError> {
        match items(s)? {
            [result_id, job_id, goal, task_hash, prover, seed, config, binary_hash, worker, status, end, output, elapsed, calibration, velocity, reference, local, list, imports, partition] => {
                Ok(ResultFields {
                    result_id: hash(result_id)?,
                    job_id: text(job_id)?,
                    goal: text(goal)?,
                    task_hash: hash(task_hash)?,
                    prover: text(prover)?,
                    seed: optional_number(seed)?,
                    config: Configuration::decode(config)?,
                    binary_hash: hash(binary_hash)?,
                    worker: text(worker)?,
                    status: match items(status)? {
                        [] => None,
                        [s] => Some(u32::try_from(number(s)?).or_else(|_| err_at(s, "status"))?),
                        _ => return err_at(status, "status"),
                    },
                    timed_out: match end.as_str() {
                        Some("timed-out") => true,
                        Some("exited") => false,
                        _ => return err_at(end, "end"),
                    },
                    output: bytes(output)?,
                    elapsed_micros: number(elapsed)?,
                    calibration_id: hash(calibration)?,
                    velocity: number(velocity)?,
                    reference_micros: number(reference)?,
                    local_micros: number(local)?,
                    imports: items(list)?.iter().map(hash).collect::<Result<_, _>>()?,
                    imports_hash: hash(imports)?,
                    partition: optional_number(partition)?,
                })
            }
            _ => err_at(s, "result fields"),
        }
    }

    /// The bytes that the tag signs: a domain tag followed by every field.
    fn signed_bytes(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([a(SIG_RESULT), self.encode()]))
    }
}

/// A Result with its authentication tag (R1.3 criterion 2, R7.1 criterion 7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedResult {
    pub fields: ResultFields,
    pub tag: [u8; 64],
}

impl SignedResult {
    pub fn sign(fields: ResultFields, key: &SigningKey) -> SignedResult {
        let tag = key.sign(&fields.signed_bytes()).to_bytes();
        SignedResult { fields, tag }
    }

    /// The tag verifies for these exact fields under `key`.
    pub fn verifies(&self, key: &VerifyingKey) -> bool {
        key.verify_strict(&self.fields.signed_bytes(), &Signature::from_bytes(&self.tag)).is_ok()
    }

    /// The Result exactly as it travels: its fields and its tag.
    pub fn encode(&self) -> Vec<Sexp> {
        vec![self.fields.encode(), Sexp::atom(self.tag)]
    }

    pub fn decode(fields: &[Sexp]) -> Result<SignedResult, DecodeError> {
        match fields {
            [f, tag] => Ok(SignedResult {
                fields: ResultFields::decode(f)?,
                tag: signature(tag)?,
            }),
            _ => err("signed result"),
        }
    }
}

/// What the operator tells the Coordinator about a Worker (R1.7). A
/// revocation is no such command: it is signed with the operator signing
/// key, as the registry is ([`Revocation`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    /// The Worker, whose identity the registry has, is taken into service
    /// again: it is not drained any more.
    Register,
    /// The Worker gets no new Job until it is registered again; the one it
    /// runs ends normally.
    Drain,
    /// The Worker is disconnected; its Job goes to another Worker.
    Remove,
}

impl Operation {
    pub fn name(self) -> &'static str {
        match self {
            Operation::Register => "register",
            Operation::Drain => "drain",
            Operation::Remove => "remove",
        }
    }

    pub fn parse(name: &str) -> Option<Operation> {
        [Operation::Register, Operation::Drain, Operation::Remove].into_iter().find(|o| o.name() == name)
    }
}

/// An operator command with a signature of the operator command key, which
/// is online and is neither the operator signing key nor the key of a
/// Worker (R1.7 criterion 11). The serial number
/// orders the commands: the Coordinator takes a command only if its number
/// is larger than every one it has taken, so a recorded command cannot be
/// sent again.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedCommand {
    pub serial: u64,
    pub operation: Operation,
    pub worker: String,
    pub tag: [u8; 64],
}

impl SignedCommand {
    fn body(serial: u64, operation: Operation, worker: &str) -> Sexp {
        Sexp::list([n(serial), a(operation.name()), a(worker)])
    }

    fn signed_bytes(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([a(SIG_OPERATOR), SignedCommand::body(self.serial, self.operation, &self.worker)]))
    }

    pub fn sign(serial: u64, operation: Operation, worker: &str, operator: &SigningKey) -> SignedCommand {
        let mut command = SignedCommand { serial, operation, worker: worker.to_string(), tag: [0; 64] };
        command.tag = operator.sign(&command.signed_bytes()).to_bytes();
        command
    }

    /// The command carries the operator's signature.
    pub fn verifies(&self, operator: &VerifyingKey) -> bool {
        operator.verify_strict(&self.signed_bytes(), &Signature::from_bytes(&self.tag)).is_ok()
    }

    pub fn encode(&self) -> Vec<Sexp> {
        vec![SignedCommand::body(self.serial, self.operation, &self.worker), Sexp::atom(self.tag)]
    }

    pub fn decode(fields: &[Sexp]) -> Result<SignedCommand, DecodeError> {
        let [body, tag] = fields else { return err("signed command") };
        let [serial, operation, worker] = items(body)? else { return err_at(body, "command") };
        Ok(SignedCommand {
            serial: number(serial)?,
            operation: operation.as_str().and_then(Operation::parse).ok_or_else(|| DecodeError(Fault::at(operation, "operation")))?,
            worker: text(worker)?,
            tag: signature(tag)?,
        })
    }
}

/// One prover that a Worker offers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Offer {
    /// The prover, as the prover configuration names it.
    pub prover: String,
    /// The hash of the solver binary that the Worker has for it.
    pub binary: Hash,
    /// The Worker's Calibration for it, in millionths.
    pub velocity: u64,
}

impl Offer {
    pub(crate) fn encode(&self) -> Sexp {
        Sexp::list([a(&self.prover), Sexp::atom(self.binary.0), n(self.velocity)])
    }

    pub(crate) fn decode(s: &Sexp) -> Result<Offer, DecodeError> {
        match items(s)? {
            [prover, binary, velocity] => {
                Ok(Offer { prover: text(prover)?, binary: hash(binary)?, velocity: number(velocity)? })
            }
            _ => err_at(s, "offer"),
        }
    }
}

/// What a Worker says when it joins: its identity and its offer, signed
/// with its key over the challenge of this connection. The signature shows
/// that the connection has the credential that the registry names for the
/// identity (R1.7 criterion 7); one that was made for another connection is
/// worth nothing on this one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkerHello {
    pub worker: String,
    pub offers: Vec<Offer>,
    pub tag: [u8; 64],
}

impl WorkerHello {
    fn offers(&self) -> Sexp {
        Sexp::list(self.offers.iter().map(Offer::encode))
    }

    fn signed_bytes(&self, challenge: &Hash) -> Vec<u8> {
        sexp::print(&Sexp::list([a(SIG_HELLO), Sexp::atom(challenge.0), a(&self.worker), self.offers()]))
    }

    pub fn sign(worker: &str, offers: Vec<Offer>, challenge: &Hash, key: &SigningKey) -> WorkerHello {
        let mut hello = WorkerHello { worker: worker.to_string(), offers, tag: [0; 64] };
        hello.tag = key.sign(&hello.signed_bytes(challenge)).to_bytes();
        hello
    }

    /// The hello answers this challenge, under this key.
    pub fn verifies(&self, challenge: &Hash, key: &VerifyingKey) -> bool {
        key.verify_strict(&self.signed_bytes(challenge), &Signature::from_bytes(&self.tag)).is_ok()
    }
}

/// A message of the cluster protocol.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    /// First message of a Front_End.
    FrontEndHello { session: String },
    /// Coordinator to whoever connected: what a Worker's hello has to sign.
    /// It is new for every connection.
    Challenge { nonce: Hash },
    /// First message of a Worker, the answer to the challenge (R1.1
    /// criterion 3).
    WorkerHello(WorkerHello),
    /// Front_End to Coordinator. The task blob goes before the first Job
    /// that names it.
    Submit(Job),
    /// A Printed_Goal: from the Front_End to the Coordinator, and from
    /// there to the Workers that ask for it.
    Blob(TaskBlob),
    /// Worker to Coordinator, and Coordinator to Front_End: the sender
    /// needs the Printed_Goal with this Task_Hash and does not have it.
    BlobRequest { task_hash: Hash },
    /// Coordinator to Worker: the Job, the local time limit and the
    /// Calibration that the limit was scaled with.
    Assign { job: Job, local_micros: u64, velocity: u64 },
    /// Any direction: the sender is alive (R1.6).
    Heartbeat,
    /// Worker to Coordinator: alive, and running no Job.
    Idle,
    /// Worker to Coordinator: alive, and running this Job (R1.6 criterion
    /// 14).
    Running { job_id: String },
    /// Front_End to Coordinator, and Coordinator to Worker.
    Cancel { job_id: String },
    /// Worker to Coordinator, and Coordinator to Front_End, unchanged.
    Result(SignedResult),
    /// The Job ended without a Result: a Worker did not run it to its end,
    /// or the Coordinator gave up after its last assignment failed.
    Failed { job_id: String, reason: String },
    /// Worker to Coordinator, and Coordinator to Front_End: the Job was
    /// stopped as the cancellation said (R1.5 criteria 5 and 15).
    Cancelled { job_id: String },
    /// Worker to Coordinator: the Job of a cancellation does not run here
    /// (R1.5 criterion 6).
    NotRunning { job_id: String },
    /// Coordinator to Front_End: no eligible Worker can run the Job, which
    /// stays in the queue (R1.1 criterion 7).
    NoEligibleWorker { job_id: String },
    /// Anyone to Coordinator: what is the state of the Cluster?
    StatusRequest,
    /// The answer (R1.7 criteria 8, 9 and 12). It is a report of an
    /// untrusted component; nothing is decided from it.
    Status(StatusReport),
    /// Coordinator to a peer that joined: which start of the Coordinator
    /// this is. The number grows with every start, so a peer can tell a
    /// Coordinator that came back from the one it knew.
    Welcome { incarnation: u64 },
    /// Operator to Coordinator.
    Operator(SignedCommand),
    /// Coordinator to operator: whether the command, the registry or the
    /// revocation was taken, and if not, why.
    OperatorResult { taken: bool, reason: String },
    /// Operator to Coordinator, and Coordinator to Front_End: a Worker
    /// registry, as the operator signed it. Everyone checks the signature.
    Registry(SignedRegistry),
    /// The same for the revocation of a Worker's credential.
    Revocation(Revocation),
    /// Worker to Lemma_Pool: a Job runs here (R3.1 criterion 12).
    PoolRegister(JobRegistration),
    /// Worker to Lemma_Pool: the Job ended (R3.1 criterion 13).
    PoolJobEnd { job_id: String },
    /// Front_End to Lemma_Pool: the Session is over (R3.6 criterion 7).
    SessionEnd { session: String },
    /// Coordinator to Lemma_Pool: the Session was dropped (R1.6 criterion
    /// 16).
    SessionDrop { session: String },
    /// Worker to Lemma_Pool: a Lemma that a Job exported, a pool item
    /// (R3.1 criterion 1).
    PoolLemma(LemmaMessage),
    /// Lemma_Pool to Worker: a Lemma for the Job, as the pool received it
    /// (R3.1 criterion 11, R3.2 criterion 5).
    PoolForward { job_id: String, lemma: LemmaMessage },
    /// Front_End to Lemma_Pool: the pool item of the Session with this
    /// identifier.
    PoolRead { session: String, id: Hash },
    /// The answers: the item as the pool received it, or that the pool
    /// has none.
    PoolFound(LemmaMessage),
    PoolMissing { id: Hash },
}

/// A Job registration message (R3.1 criterion 12).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobRegistration {
    pub job_id: String,
    pub session: String,
    /// The Goal_Version: the goal path and the Goal_Hash.
    pub goal: String,
    pub goal_hash: Hash,
    pub base_task_hash: Hash,
    pub driver_hash: Vec<u8>,
    pub pipeline_hash: Vec<u8>,
    /// The sibling group; none where cross-goal sharing is disabled.
    pub group: Option<String>,
    /// The import mark.
    pub import: bool,
}

impl JobRegistration {
    pub fn encode(&self) -> Vec<Sexp> {
        vec![
            a(&self.job_id),
            a(&self.session),
            a(&self.goal),
            Sexp::atom(self.goal_hash.0),
            Sexp::atom(self.base_task_hash.0),
            Sexp::atom(&self.driver_hash),
            Sexp::atom(&self.pipeline_hash),
            Sexp::list(self.group.iter().map(|g| a(g))),
            a(if self.import { "yes" } else { "no" }),
        ]
    }

    pub fn decode(fields: &[Sexp]) -> Result<JobRegistration, DecodeError> {
        let [job_id, session, goal, goal_hash, base_task_hash, driver_hash, pipeline_hash, group, import] = fields else {
            return err("a Job registration has nine fields");
        };
        Ok(JobRegistration {
            job_id: text(job_id)?,
            session: text(session)?,
            goal: text(goal)?,
            goal_hash: hash(goal_hash)?,
            base_task_hash: hash(base_task_hash)?,
            driver_hash: bytes(driver_hash)?,
            pipeline_hash: bytes(pipeline_hash)?,
            group: match items(group)? {
                [] => None,
                [name] => Some(text(name)?),
                _ => return err_at(group, "expected at most one sibling group"),
            },
            import: match import.as_str() {
                Some("no") => false,
                Some("yes") => true,
                _ => return err_at(import, "expected a flag"),
            },
        })
    }
}

/// A message as it travels: with its identifier, the number that its sender
/// gave it among the messages of the connection. Whoever receives an
/// identifier twice discards the second message (R1.6 criteria 11 and 12).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Envelope {
    pub id: u64,
    pub message: Message,
}

impl Envelope {
    pub fn encode(&self) -> Sexp {
        Sexp::list([n(self.id), self.message.encode()])
    }

    /// Reads a message with its identifier; one that is not the canonical
    /// print of what it reads as is discarded.
    pub fn decode(s: &Sexp) -> Result<Envelope, DecodeError> {
        let envelope = located(s, Envelope::decode_value(s))?;
        crate::canonical_check::check(
            crate::canonical_check::PROTOCOL_MESSAGE,
            &sexp::print(s),
            &sexp::print(&envelope.encode()),
        )
        .map_err(|e| DecodeError(e.into()))?;
        Ok(envelope)
    }

    fn decode_value(s: &Sexp) -> Result<Envelope, DecodeError> {
        let [id, message] = items(s)? else { return err_at(s, "message with its identifier") };
        Ok(Envelope { id: number(id)?, message: Message::decode_value(message)? })
    }
}

impl Message {
    pub fn encode(&self) -> Sexp {
        let (tag, fields) = match self {
            Message::FrontEndHello { session } => ("frontend-hello", vec![a(session)]),
            Message::Challenge { nonce } => ("challenge", vec![Sexp::atom(nonce.0)]),
            Message::WorkerHello(hello) => {
                ("worker-hello", vec![a(&hello.worker), hello.offers(), Sexp::atom(hello.tag)])
            }
            Message::Submit(job) => ("submit", job.encode()),
            Message::Blob(blob) => ("blob", vec![Sexp::atom(&blob.driver), Sexp::atom(&blob.pipeline), Sexp::atom(&blob.goal)]),
            Message::BlobRequest { task_hash } => ("blob-request", vec![Sexp::atom(task_hash.0)]),
            Message::Assign { job, local_micros, velocity } => {
                ("assign", vec![Sexp::List(job.encode()), n(*local_micros), n(*velocity)])
            }
            Message::Heartbeat => ("heartbeat", vec![]),
            Message::Idle => ("idle", vec![]),
            Message::Running { job_id } => ("running", vec![a(job_id)]),
            Message::NoEligibleWorker { job_id } => ("no-eligible-worker", vec![a(job_id)]),
            Message::Cancel { job_id } => ("cancel", vec![a(job_id)]),
            Message::Result(r) => ("result", r.encode()),
            Message::Failed { job_id, reason } => ("failed", vec![a(job_id), a(reason)]),
            Message::Cancelled { job_id } => ("cancelled", vec![a(job_id)]),
            Message::NotRunning { job_id } => ("not-running", vec![a(job_id)]),
            Message::StatusRequest => ("status-request", vec![]),
            Message::Welcome { incarnation } => ("welcome", vec![n(*incarnation)]),
            Message::Status(report) => ("status", vec![report.encode()]),
            Message::Operator(command) => ("operator", command.encode()),
            Message::OperatorResult { taken, reason } => {
                ("operator-result", vec![a(if *taken { "taken" } else { "refused" }), a(reason)])
            }
            Message::Registry(registry) => ("registry", registry.encode()),
            Message::Revocation(revocation) => ("revocation", revocation.encode()),
            Message::PoolRegister(registration) => ("pool-register", registration.encode()),
            Message::PoolJobEnd { job_id } => ("pool-job-end", vec![a(job_id)]),
            Message::SessionEnd { session } => ("session-end", vec![a(session)]),
            Message::SessionDrop { session } => ("session-drop", vec![a(session)]),
            Message::PoolLemma(lemma) => ("pool-lemma", lemma.encode()),
            Message::PoolForward { job_id, lemma } => {
                ("pool-forward", std::iter::once(a(job_id)).chain(lemma.encode()).collect())
            }
            Message::PoolRead { session, id } => ("pool-read", vec![a(session), Sexp::atom(id.0)]),
            Message::PoolFound(lemma) => ("pool-found", lemma.encode()),
            Message::PoolMissing { id } => ("pool-missing", vec![Sexp::atom(id.0)]),
        };
        Sexp::List(std::iter::once(a(tag)).chain(fields).collect())
    }

    /// Reads a message. One that is not the canonical print of what it
    /// reads as is discarded (R1.3 criterion 8, R7.10 criterion 8).
    pub fn decode(s: &Sexp) -> Result<Message, DecodeError> {
        let message = located(s, Message::decode_value(s))?;
        let format = match message {
            Message::Result(_) => crate::canonical_check::RESULT_MESSAGE,
            _ => crate::canonical_check::PROTOCOL_MESSAGE,
        };
        crate::canonical_check::check(format, &sexp::print(s), &sexp::print(&message.encode()))
            .map_err(|e| DecodeError(e.into()))?;
        Ok(message)
    }

    fn decode_value(s: &Sexp) -> Result<Message, DecodeError> {
        let l = items(s)?;
        let Some(tag) = l.first().and_then(Sexp::as_str) else {
            return err_at(s, "missing tag");
        };
        match (tag, &l[1..]) {
            ("frontend-hello", [session]) => Ok(Message::FrontEndHello { session: text(session)? }),
            ("challenge", [nonce]) => Ok(Message::Challenge { nonce: hash(nonce)? }),
            ("worker-hello", [worker, offers, tag]) => Ok(Message::WorkerHello(WorkerHello {
                worker: text(worker)?,
                offers: items(offers)?.iter().map(Offer::decode).collect::<Result<_, _>>()?,
                tag: signature(tag)?,
            })),
            ("blob", [driver, pipeline, goal]) => {
                Ok(Message::Blob(TaskBlob { driver: bytes(driver)?, pipeline: bytes(pipeline)?, goal: bytes(goal)? }))
            }
            ("blob-request", [task_hash]) => Ok(Message::BlobRequest { task_hash: hash(task_hash)? }),
            ("cancelled", [job_id]) => Ok(Message::Cancelled { job_id: text(job_id)? }),
            ("not-running", [job_id]) => Ok(Message::NotRunning { job_id: text(job_id)? }),
            ("submit", fields) => Ok(Message::Submit(Job::decode(fields)?)),
            ("assign", [job, local, velocity]) => Ok(Message::Assign {
                job: Job::decode(items(job)?)?,
                local_micros: number(local)?,
                velocity: number(velocity)?,
            }),
            ("heartbeat", []) => Ok(Message::Heartbeat),
            ("idle", []) => Ok(Message::Idle),
            ("running", [job_id]) => Ok(Message::Running { job_id: text(job_id)? }),
            ("no-eligible-worker", [job_id]) => Ok(Message::NoEligibleWorker { job_id: text(job_id)? }),
            ("cancel", [job_id]) => Ok(Message::Cancel { job_id: text(job_id)? }),
            ("result", fields) => Ok(Message::Result(SignedResult::decode(fields)?)),
            ("failed", [job_id, reason]) => {
                Ok(Message::Failed { job_id: text(job_id)?, reason: text(reason)? })
            }
            ("status-request", []) => Ok(Message::StatusRequest),
            ("welcome", [incarnation]) => Ok(Message::Welcome { incarnation: number(incarnation)? }),
            ("status", [report]) => Ok(Message::Status(StatusReport::decode_value(report)?)),
            ("operator", fields) => Ok(Message::Operator(SignedCommand::decode(fields)?)),
            ("operator-result", [taken, reason]) => Ok(Message::OperatorResult {
                taken: match taken.as_str() {
                    Some("taken") => true,
                    Some("refused") => false,
                    _ => return err_at(taken, "operator result"),
                },
                reason: text(reason)?,
            }),
            ("registry", fields) => Ok(Message::Registry(SignedRegistry::decode(fields)?)),
            ("revocation", fields) => Ok(Message::Revocation(Revocation::decode(fields)?)),
            ("pool-register", fields) => Ok(Message::PoolRegister(JobRegistration::decode(fields)?)),
            ("pool-job-end", [job_id]) => Ok(Message::PoolJobEnd { job_id: text(job_id)? }),
            ("session-end", [session]) => Ok(Message::SessionEnd { session: text(session)? }),
            ("session-drop", [session]) => Ok(Message::SessionDrop { session: text(session)? }),
            ("pool-lemma", fields) => Ok(Message::PoolLemma(LemmaMessage::decode(fields)?)),
            ("pool-forward", [job_id, lemma @ ..]) => {
                Ok(Message::PoolForward { job_id: text(job_id)?, lemma: LemmaMessage::decode(lemma)? })
            }
            ("pool-read", [session, id]) => Ok(Message::PoolRead { session: text(session)?, id: hash(id)? }),
            ("pool-found", fields) => Ok(Message::PoolFound(LemmaMessage::decode(fields)?)),
            ("pool-missing", [id]) => Ok(Message::PoolMissing { id: hash(id)? }),
            _ => err_at(s, tag),
        }
    }
}

/// Hexadecimal text of key and hash files.
pub fn to_hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

pub fn from_hex<const N: usize>(text: &str) -> Option<[u8; N]> {
    let text = text.trim();
    if text.len() != 2 * N || !text.is_ascii() {
        return None;
    }
    let mut out = [0u8; N];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&text[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}
