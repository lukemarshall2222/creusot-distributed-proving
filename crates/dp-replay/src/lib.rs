//! Replay_Tool (design C17, R7.6): re-checks the proof-labelled Verdicts of
//! the proof files, on this machine, without the Cluster, the Result_Cache
//! or a network.
//!
//! It runs `why3find prove -r` in dispatch mode. why3find walks the proof
//! files as it does for its own replay and makes one prover call for every
//! entry that the legacy members say is proved. For each call the tool
//! reads the `dp` member of that entry and checks it against what it sees
//! itself:
//!
//! 1. the entry decodes canonically and its label is proved-standalone;
//! 2. the file's `dp-lock` is compared with the hash of the Lock_File in
//!    use; a mismatch is reported first, and the replay goes on with the
//!    local Lock_File;
//! 3. the recorded prover is configured here, the recorded binary hash is
//!    an Unpatched_Solver of the Lock_File, and the local executable has
//!    that hash;
//! 4. the Task_Hash of its own print of the Goal is the recorded one;
//! 5. the solver, started here with the recorded seed and the recorded
//!    reference limit scaled by the local Calibration and by the replay
//!    factor, proves the Goal, as read by the pinned driver.
//!
//! The recorded option list is bound by check 4: the recorded Driver is
//! why3find's digest of the prover configuration, which covers its command
//! line, so a run with the local command line is a run with the recorded
//! options.
//!
//! A Verdict is confirmed only if all of this holds. Trust in a proof file
//! therefore needs nothing that the Session stored besides the file: not
//! the Result_Cache, not a Worker's signature.

use std::{
    collections::BTreeMap,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

use dp_core::{calibration, verdict::{self, Label}};
use dp_formats::{
    dispatch::{DriverAnswer, FromWhy3find, ProverInfo, ProverResult, ToWhy3find},
    hash::{self, Hash},
    lockfile::{current_platform, Kind, LockFile},
    proofjson::{proof_file, DpEntry, ReplayFields},
};
use dp_shell::{
    solver,
    why3find::{Bridge, BridgeError, Poll, Printed},
};
use serde_json::Value;

/// The replay time-limit factor. A working value, not a proposal for
/// `<TBD-20>`; it is at least 1, so replay never gives the solver less time
/// than the locally scaled reference limit.
pub const LIMIT_FACTOR: u64 = 2;

const MESSAGE_LIMIT: usize = dp_formats::limits::DISPATCH;
const ENTRY_LIMIT: usize = dp_formats::limits::PROOFJSON_EXTENSION;

pub struct Config {
    /// The patched why3find.
    pub why3find: PathBuf,
    pub lock: LockFile,
    pub lock_hash: Hash,
    /// The project directory.
    pub dir: PathBuf,
    /// The files to replay, and any other argument of `why3find prove`.
    pub args: Vec<OsString>,
    /// The checker of certificates, for certified Verdicts.
    pub checker: Option<dp_cert::Checker>,
    /// The options that a solver is started with besides those of
    /// `dp_shell::solver`'s lists, letter for letter (`DP_ALLOW_OPTIONS`).
    pub allowed_options: Vec<String>,
}

/// What replay found for one Goal entry of a proof file: for a
/// proof-labelled Verdict exactly one of the replay outcomes of R7.6, and
/// for any other entry its recorded outcome with the mark not replayed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Every check confirms the Verdict.
    Confirmed { prover: String, micros: u64 },
    /// The re-run reached its time limit.
    TimedOut { prover: String },
    /// The re-run ended with an answer other than a proof, Invalid or
    /// timeout.
    Unknown { prover: String, answer: String },
    /// The re-run answered Invalid.
    Contradicted { prover: String },
    /// The local solver binary is not an Unpatched_Solver of the
    /// Lock_File or not the recorded one, or the checker or its signature
    /// files are not the pinned ones.
    BinaryMismatch(String),
    /// A Task_Hash or a content hash is not the one recorded.
    HashMismatch(String),
    /// Every other failure, with its reason.
    Failed(String),
    /// An entry without a proof: nothing to confirm.
    NotReplayed { label: String },
}

impl Outcome {
    /// The name of the outcome in the report.
    pub fn name(&self) -> &'static str {
        match self {
            Outcome::Confirmed { .. } => "confirmed",
            Outcome::TimedOut { .. } => "timed-out",
            Outcome::Unknown { .. } => "unknown",
            Outcome::Contradicted { .. } => "contradicted",
            Outcome::BinaryMismatch(_) => "binary-mismatch",
            Outcome::HashMismatch(_) => "hash-mismatch",
            Outcome::Failed(_) => "failed",
            Outcome::NotReplayed { .. } => "not-replayed",
        }
    }

    /// What the report says after the Goal.
    pub fn detail(&self) -> String {
        match self {
            Outcome::Confirmed { prover, micros } => format!("{prover} {micros}us"),
            Outcome::TimedOut { prover } => format!("{prover} reached the replay time limit"),
            Outcome::Unknown { prover, answer } => format!("{prover} answers {answer}"),
            Outcome::Contradicted { prover } => format!("{prover} answers Invalid"),
            Outcome::BinaryMismatch(reason) | Outcome::HashMismatch(reason) | Outcome::Failed(reason) => reason.clone(),
            Outcome::NotReplayed { label } => label.clone(),
        }
    }

    /// A proof-labelled Verdict, or a legacy proof, that is not confirmed
    /// and not contradicted.
    pub fn not_confirmed(&self) -> bool {
        !matches!(self, Outcome::Confirmed { .. } | Outcome::Contradicted { .. } | Outcome::NotReplayed { .. })
    }
}

/// The re-run of a proved-standalone Verdict (R7.6 criterion 5): what it
/// was started with.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rerun {
    /// The prover of the local configuration, with its version.
    pub prover: String,
    /// The command line of the local prover configuration, with the
    /// recorded seed. Its digest is the recorded Driver, so its option
    /// list is the recorded one.
    pub command: String,
    pub seed: Option<u64>,
    /// The local Calibration value in millionths.
    pub velocity: u64,
    pub reference_micros: u64,
    /// The reference limit scaled by the local Calibration.
    pub scaled_micros: u64,
    /// The time limit of the run: the scaled limit times the replay factor.
    pub limit_micros: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub file: String,
    pub theory: String,
    pub goal: String,
    /// The tactic steps from the root Goal.
    pub path: String,
    pub outcome: Outcome,
    /// The re-run, if the checks got as far as one.
    pub rerun: Option<Rerun>,
}

#[derive(Debug, Default)]
pub struct Report {
    /// One entry per Goal entry of the replayed proof files.
    pub entries: Vec<Entry>,
    /// Calibrations used: prover and local velocity in millionths.
    pub calibrations: BTreeMap<String, u64>,
    /// Proof files whose `dp-lock` is not the hash of the Lock_File in use.
    pub lock_mismatches: Vec<String>,
}

impl Report {
    pub fn count(&self, pick: impl Fn(&Outcome) -> bool) -> usize {
        self.entries.iter().filter(|e| pick(&e.outcome)).count()
    }

    /// Zero only when every proof-labelled Verdict is confirmed; 3, the
    /// reserved status, when one is contradicted (R7.6 criterion 9).
    pub fn exit_status(&self) -> i32 {
        if self.count(|o| matches!(o, Outcome::Contradicted { .. })) > 0 {
            3
        } else if self.count(Outcome::not_confirmed) > 0 {
            1
        } else {
            0
        }
    }

    /// The report for programs: the same content as the lines, as JSON.
    pub fn json(&self, lock_hash: Hash) -> Value {
        let entries: Vec<Value> = self
            .entries
            .iter()
            .map(|e| {
                let mut entry = serde_json::json!({
                    "file": e.file, "theory": e.theory, "goal": e.goal, "path": e.path,
                    "outcome": e.outcome.name(), "detail": e.outcome.detail(),
                });
                if let Some(r) = &e.rerun {
                    entry["rerun"] = serde_json::json!({
                        "prover": r.prover, "command": r.command, "seed": r.seed, "velocity": r.velocity,
                        "reference_micros": r.reference_micros, "scaled_micros": r.scaled_micros,
                        "limit_micros": r.limit_micros,
                    });
                }
                entry
            })
            .collect();
        serde_json::json!({
            "lock": format!("sha256:{}", lock_hash.to_hex()),
            "lock_mismatches": self.lock_mismatches,
            "limit_factor": LIMIT_FACTOR,
            "calibrations": self.calibrations,
            "entries": entries,
            "confirmed": self.count(|o| matches!(o, Outcome::Confirmed { .. })),
            "not_confirmed": self.count(Outcome::not_confirmed),
            "contradicted": self.count(|o| matches!(o, Outcome::Contradicted { .. })),
            "not_replayed": self.count(|o| matches!(o, Outcome::NotReplayed { .. })),
            "exit_status": self.exit_status(),
        })
    }
}

#[derive(Debug)]
pub enum ReplayError {
    Bridge(BridgeError),
    Io(std::io::Error),
    Pin(String),
    /// why3find did not go through the proof files to their end, or there
    /// was no Goal entry in them: what a report of this run confirms is
    /// not what the proof files claim.
    Incomplete(String),
}

impl std::fmt::Display for ReplayError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ReplayError::Bridge(e) => write!(f, "{e}"),
            ReplayError::Io(e) => write!(f, "{e}"),
            ReplayError::Pin(m) => write!(f, "pinned dependency check failed: {m}"),
            ReplayError::Incomplete(m) => write!(f, "nothing is confirmed: {m}"),
        }
    }
}

impl From<BridgeError> for ReplayError {
    fn from(e: BridgeError) -> Self {
        ReplayError::Bridge(e)
    }
}

impl From<std::io::Error> for ReplayError {
    fn from(e: std::io::Error) -> Self {
        ReplayError::Io(e)
    }
}

/// A leaf of the proof tree of a root Goal.
struct Leaf {
    /// The legacy members say that a prover proved it.
    legacy_prover: Option<String>,
    /// The value of the member `dp`, if it is a string.
    member: Option<String>,
    outcome: Option<Outcome>,
    rerun: Option<Rerun>,
}

type LeafKey = (String, String, Vec<(String, u32)>);

struct ProofFile {
    lock_ok: bool,
    leaves: BTreeMap<LeafKey, Leaf>,
}

fn leaves(theory: &str, name: &str, steps: &mut Vec<(String, u32)>, node: &Value, out: &mut BTreeMap<LeafKey, Leaf>) {
    let tactic = node.get("tactic").and_then(Value::as_str);
    if let (Some(tactic), Some(Value::Array(children))) = (tactic, node.get("children")) {
        for (i, child) in children.iter().enumerate() {
            steps.push((tactic.to_string(), i as u32));
            leaves(theory, name, steps, child, out);
            steps.pop();
        }
        return;
    }
    out.insert(
        (theory.to_string(), name.to_string(), steps.clone()),
        Leaf {
            legacy_prover: node.get("prover").and_then(Value::as_str).map(str::to_string),
            member: node.get("dp").and_then(Value::as_str).map(str::to_string),
            outcome: None,
            rerun: None,
        },
    );
}

fn load(path: &Path, lock_hash: Hash) -> ProofFile {
    let mut file = ProofFile { lock_ok: false, leaves: BTreeMap::new() };
    let Ok(text) = fs::read_to_string(path) else { return file };
    let Ok(json) = serde_json::from_str::<Value>(&text) else { return file };
    file.lock_ok = json.get("dp-lock").and_then(Value::as_str) == Some(&format!("sha256:{}", lock_hash.to_hex()));
    if let Some(Value::Object(theories)) = json.get("proofs") {
        for (theory, goals) in theories {
            if let Value::Object(goals) = goals {
                for (name, node) in goals {
                    leaves(theory, name, &mut Vec::new(), node, &mut file.leaves);
                }
            }
        }
    }
    file
}

/// The reason unknown label (R7.2 criterion 10): the entry has no
/// Assurance_Label, or a label outside the label set.
pub const UNKNOWN_LABEL: &str = "unknown label";

/// Why a `dp` member does not decode. A member whose label is outside the
/// label set is refused by the codec for its label.
fn undecodable(e: &dp_formats::proofjson::DecodeError) -> String {
    if e.0.what == "label" {
        format!("{UNKNOWN_LABEL}: {e}")
    } else {
        e.to_string()
    }
}

/// The label of a `dp` member, as dp-core reads label names: anything that
/// is not exactly a proof label is not a proof.
fn label_of(entry: &DpEntry) -> Label {
    verdict::decode_label(entry.label.as_bytes(), b"proved-standalone", b"certified")
}

struct Prover {
    info: ProverInfo,
    exe: PathBuf,
    binary_hash: Hash,
    /// The pinned version of the Unpatched_Solver entry with that hash.
    unpatched_version: Option<String>,
}

struct Goal {
    file: String,
    key: LeafKey,
}

struct Replay {
    bridge: Bridge,
    config: Config,
    platform: String,
    tmp: PathBuf,
    provers: Option<BTreeMap<String, Prover>>,
    goals: BTreeMap<String, Goal>,
    files: BTreeMap<String, ProofFile>,
    report: Report,
    runs: u64,
    /// The re-run of the check in progress.
    rerun: Option<Rerun>,
    /// why3find said that it has gone through the proof files.
    done: bool,
}

impl Replay {
    fn provers(&mut self) -> Result<&BTreeMap<String, Prover>, ReplayError> {
        if self.provers.is_none() {
            let mut provers = BTreeMap::new();
            for info in self.bridge.provers()? {
                let Some(program) = solver::words(&info.command).into_iter().next() else { continue };
                let Ok(exe) = solver::find_executable(&program) else { continue };
                let binary_hash = hash::sha256(&fs::read(&exe)?);
                let name = info.prover.split_once('@').map_or(info.prover.as_str(), |(n, _)| n);
                let unpatched_version = self
                    .config
                    .lock
                    .pins(Kind::UnpatchedSolver, &self.platform)
                    .find(|(tool, hash)| tool.prover.as_deref() == Some(name) && *hash == binary_hash)
                    .map(|(tool, _)| tool.version.clone());
                provers.insert(info.prover.clone(), Prover { info, exe, binary_hash, unpatched_version });
            }
            self.provers = Some(provers);
        }
        Ok(self.provers.as_ref().expect("just set"))
    }

    /// Replays one prover call of why3find: the checks of the module
    /// documentation, in order.
    fn check(&mut self, gid: &str) -> Result<Outcome, ReplayError> {
        let no = |reason: &str| Ok(Outcome::Failed(reason.to_string()));
        let binary = |reason: &str| Ok(Outcome::BinaryMismatch(reason.to_string()));
        let Some(goal) = self.goals.get(gid) else { return no("the Goal was not announced") };
        let (file, key) = (goal.file.clone(), goal.key.clone());
        let proof = &self.files[&file];
        let Some(leaf) = proof.leaves.get(&key) else { return no("the proof file has no entry for the Goal") };
        let Some(member) = leaf.member.clone() else {
            return no(&format!("{UNKNOWN_LABEL}: the entry has no dp member"));
        };
        // A file of another Lock_File is replayed with the local one: the
        // mismatch is at the start of the report (criterion 6), and every
        // check below is against the local pins.
        let entry = match DpEntry::from_member(&member, ENTRY_LIMIT) {
            Ok(entry) => entry,
            Err(e) => return no(&undecodable(&e)),
        };
        match label_of(&entry) {
            Label::ProvedStandalone => {}
            Label::Certified => return self.check_certificate(gid, &entry),
            Label::NonProof(_) => {
                return no(&format!("the entry is proved for a legacy reader, and its label is {}", entry.label))
            }
        }
        let [replay] = entry.replay.as_slice() else { return no("the entry does not have one set of replay fields") };
        // A proved-standalone Verdict rests on no import (criterion 5).
        if entry.imports_hash != hash::imports_hash(&[]) {
            return no("a non-empty recorded import set for a proved-standalone Verdict");
        }
        let (call_prover, printed) = match self.reprint(gid, replay)? {
            Ok(printed) => printed,
            Err(outcome) => return Ok(outcome),
        };
        // The binary is the recorded one and the local pinned one.
        let name = replay.prover.clone();
        let prover = &self.provers()?[&call_prover];
        let (exe, binary_hash, info) = (prover.exe.clone(), prover.binary_hash, prover.info.clone());
        let Some(version) = prover.unpatched_version.clone() else {
            return binary("the local solver binary is not an Unpatched_Solver of the Lock_File");
        };
        if replay.binary_hash != binary_hash || replay.config.version != version {
            return binary("the recorded solver binary is not the local pinned one");
        }
        // The run.
        let velocity = match self.report.calibrations.get(&call_prover) {
            Some(v) => *v,
            None => {
                let v = self.bridge.calibration(&call_prover)?.max(1);
                self.report.calibrations.insert(call_prover.clone(), v);
                v
            }
        };
        let scaled = calibration::scale(replay.reference_micros, velocity);
        let limit = scaled.saturating_mul(LIMIT_FACTOR).max(1);
        let command = match replay.seed {
            Some(seed) => solver::with_seed(&info.command, seed),
            None => info.command.clone(),
        };
        // The option list is the word of the proof file under audit: no
        // solver starts with an option that can read a file, load code or
        // change the problem.
        if let Some(option) = solver::refused_option(&command, &call_prover, &replay.config.options, &self.config.allowed_options) {
            return Ok(Outcome::Failed(format!(
                "the recorded option {option:?} is not one that {call_prover} is started with (DP_ALLOW_OPTIONS allows more)"
            )));
        }
        let Some(command) = solver::with_options(&command, &replay.config.options) else {
            return no("the recorded option list is no list of arguments of a command line");
        };
        self.rerun = Some(Rerun {
            prover: call_prover.clone(),
            command: command.clone(),
            seed: replay.seed,
            velocity,
            reference_micros: replay.reference_micros,
            scaled_micros: scaled,
            limit_micros: limit,
        });
        self.runs += 1;
        let mut run = solver::start(
            &exe,
            &command,
            &printed.bytes,
            &info.extension,
            limit,
            &self.tmp,
            &format!("replay{}", self.runs),
        )?;
        let done = loop {
            if let Some(done) = run.poll()? {
                break done;
            }
            std::thread::sleep(Duration::from_millis(2));
        };
        if done.timed_out {
            return Ok(Outcome::TimedOut { prover: name });
        }
        let Some(status) = done.status else { return no("the solver was ended by a signal") };
        match self.bridge.read_answer(&call_prover, status, &done.output)? {
            DriverAnswer::Valid => Ok(Outcome::Confirmed {
                prover: name,
                micros: (done.elapsed.as_micros() * 1_000_000 / u128::from(velocity)) as u64,
            }),
            DriverAnswer::Invalid => Ok(Outcome::Contradicted { prover: name }),
            other => Ok(Outcome::Unknown { prover: name, answer: other.name().to_string() }),
        }
    }

    /// The Goal as this machine prints it for the recorded run, with the
    /// prover that ran, or the outcome if that print is not the recorded
    /// one (R7.6 criterion 2).
    ///
    /// The winner of a race may be another prover than the one of
    /// why3find's call, which is the one that the legacy members name.
    fn reprint(&mut self, gid: &str, replay: &ReplayFields) -> Result<Result<(String, Printed), Outcome>, ReplayError> {
        self.reprint_with(gid, replay, None)
    }

    /// `reprint`, for a run on the problem of a Partition when
    /// `assumptions` are its Partition_Assumptions: the recorded Task_Hash
    /// is then the one of the print with them (R3.5 criterion 4).
    fn reprint_with(
        &mut self,
        gid: &str,
        replay: &ReplayFields,
        assumptions: Option<&[Vec<u8>]>,
    ) -> Result<Result<(String, Printed), Outcome>, ReplayError> {
        let no = |reason: String| Ok(Err(Outcome::Failed(reason)));
        // An entry that lacks something that the recorded run had cannot be
        // run again as it was (R2.3 criterion 8).
        if let Some(field) = replay.absent() {
            return no(format!("not replayable: the entry has no {field}"));
        }
        if let Some(driver) = &replay.config.driver {
            return no(format!("the recorded Solver_Configuration names the driver {driver}, which this build does not print with"));
        }
        let recorded = &replay.prover;
        let Some(info) = self
            .provers()?
            .values()
            .map(|p| p.info.clone())
            .find(|info| info.prover.split_once('@').map_or(info.prover.as_str(), |(n, _)| n) == recorded)
        else {
            return no(format!("the recorded prover {recorded} is not configured here"));
        };
        let printed = match self.bridge.print(gid, &info.prover, &replay.config.pipeline) {
            Ok(printed) => printed,
            Err(dp_shell::why3find::BridgeError::Refused(reason)) if !replay.config.pipeline.is_empty() => {
                return no(format!("the recorded Transformation_Pipeline does not apply to the Goal: {reason}"));
            }
            Err(e) => return Err(e.into()),
        };
        if printed.tasks != 1 {
            return no("the Goal does not print as one task".to_string());
        }
        let problem = match assumptions {
            None => Some(printed.bytes.clone()),
            Some(assumptions) => dp_formats::partition::problem(&printed.bytes, assumptions),
        };
        let Some(problem) = problem else {
            return no("the Goal as printed here has no problem for the recorded Partition".to_string());
        };
        let task_hash = hash::task_hash(&problem, info.digest.as_bytes(), &replay.config.pipeline_hash());
        if replay.driver != info.digest.as_bytes() || replay.task_hash != task_hash {
            return Ok(Err(Outcome::HashMismatch(
                "the recorded Task_Hash is not that of the Goal as printed here".to_string(),
            )));
        }
        Ok(Ok((info.prover, printed)))
    }

    /// The leaf Results of a partitioned Goal_Version are for the Goal as
    /// printed here: the Partition tree that the entry names is the one
    /// that the project directory records under that hash, the entry has
    /// the replay fields of one Result for every leaf in the order of the
    /// tree, and the Task_Hash of each is that of this machine's print
    /// with the Partition_Assumptions of its leaf.
    fn reprint_leaves(&mut self, gid: &str, entry: &DpEntry, tree_hash: Hash) -> Result<Result<(), Outcome>, ReplayError> {
        let no = |reason: &str| Ok(Err(Outcome::Failed(reason.to_string())));
        let path = self.config.dir.join(".dp-partitions").join(tree_hash.to_hex());
        let Ok(bytes) = std::fs::read(&path) else {
            return no("the recorded Partition tree is missing from the project directory");
        };
        let tree = match dp_formats::partition::PartitionTree::parse(&bytes, dp_formats::limits::PARTITION_TREE) {
            Ok(tree) if tree.hash() == tree_hash => tree,
            _ => {
                return Ok(Err(Outcome::HashMismatch(
                    "the recorded Partition tree is not the one that the entry names".to_string(),
                )))
            }
        };
        let leaves = tree.leaves();
        if entry.replay.len() != leaves.len() {
            return no("the entry does not have the replay fields of one Result for every leaf of the Partition tree");
        }
        for (replay, (_, assumptions)) in entry.replay.iter().zip(&leaves) {
            if let Err(outcome) = self.reprint_with(gid, replay, Some(assumptions))? {
                return Ok(Err(outcome));
            }
        }
        Ok(Ok(()))
    }

    /// Replays a certified Verdict (R7.6 criterion 3): the stored
    /// certificate is checked again, by the local pinned checker, against
    /// this machine's own print of the Goal.
    fn check_certificate(&mut self, gid: &str, entry: &DpEntry) -> Result<Outcome, ReplayError> {
        let no = |reason: &str| Ok(Outcome::Failed(reason.to_string()));
        // The run that reported the proof: its fields are those of every
        // recorded Verdict, and they are for the Goal as printed here.
        match (entry.tree, entry.replay.as_slice()) {
            (None, [replay]) => {
                if let Err(outcome) = self.reprint(gid, replay)? {
                    return Ok(outcome);
                }
            }
            (None, _) => return no("the entry does not have one set of replay fields"),
            // A Verdict from the leaf Results of a partitioned Goal_Version
            // (R2.3 criterion 6).
            (Some(tree), _) => {
                if let Err(outcome) = self.reprint_leaves(gid, entry, tree)? {
                    return Ok(outcome);
                }
            }
        }
        let Some(content) = entry.certificate else { return no("the certified entry names no certificate") };
        // A missing entry is a failure of its own (R5.4 criterion 9).
        let store = self.config.dir.join(".dp-certs");
        if !store.join(content.to_hex()).is_dir() {
            return no("the certificate entry is missing from the Certificate_Store");
        }
        let certificate = match dp_cert::Certificate::load(&store, content) {
            Ok(certificate) => certificate,
            // An entry that is there and is not what its content hash
            // says (R5.4 criterion 8); a missing one is a failure
            // (criterion 9).
            Err(e @ dp_cert::StoreError::Damaged(_)) => return Ok(Outcome::HashMismatch(e.to_string())),
            Err(e) => return no(&format!("the certificate entry cannot be read: {e}")),
        };
        let Some(checker) = self.config.checker.clone() else {
            return no("no checker is configured (DP_ETHOS, DP_CPC_SIGNATURE)");
        };
        // The local checker is the pinned one, and the one that the entry
        // was checked with.
        let (binary, signature) = (checker.binary_hash()?, checker.signature_hash()?);
        let pinned = |kind: Kind, hash: Hash| self.config.lock.pins(kind, &self.platform).any(|(_, pin)| pin == hash);
        if !pinned(Kind::Checker, binary) || !pinned(Kind::CheckerSignature, signature) {
            return Ok(Outcome::BinaryMismatch(
                "the local checker or its signature files are not those of the Lock_File".to_string(),
            ));
        }
        if certificate.check.binary_hash != binary || certificate.check.signature_hash != signature {
            return Ok(Outcome::BinaryMismatch(
                "the certificate was checked with another checker or other signature files".to_string(),
            ));
        }
        // The Goal, as this machine prints it for the certificate's driver.
        if !self.provers()?.contains_key(&certificate.prover) {
            return no(&format!("the prover {} of the certificate is not configured here", certificate.prover));
        }
        let digest = self.provers()?[&certificate.prover].info.digest.clone();
        let printed = match self.bridge.print(gid, &certificate.prover, &dp_cert::pipeline()) {
            Ok(printed) => printed,
            Err(dp_shell::why3find::BridgeError::Refused(reason)) => {
                return no(&format!("the certifying print failed: {reason}"));
            }
            Err(e) => return Err(e.into()),
        };
        let task_hash = hash::task_hash(&printed.bytes, digest.as_bytes(), &dp_cert::pipeline_hash());
        if printed.tasks != 1 || task_hash != certificate.task_hash || printed.bytes != certificate.goal {
            return Ok(Outcome::HashMismatch("the certificate is not for the Goal as printed here".to_string()));
        }
        if dp_cert::has_trusted_step(&certificate.proof) {
            return no("the certificate has a step that is taken on trust");
        }
        if !dp_cert::fragment::in_fragment(&certificate.proof, &checker.rules()?) {
            return no("banned command: the certificate is not in the supported fragment");
        }
        // The stored run is an acceptance with the option list of this
        // build's TCB_Document (R5.3 criterion 13); the run is made again
        // below, so the record itself is trusted for nothing.
        let entry = dp_cert::checker_entry().map_err(|e| ReplayError::Io(std::io::Error::other(e.to_string())))?;
        if certificate.check.options != entry.options || certificate.check.checker != entry.name {
            return no("option mismatch: the certificate was checked with another option list than the TCB_Document records");
        }
        if certificate.check.outcome != dp_cert::CheckerOutcome::Accept {
            return no("the stored checker run is no acceptance without steps taken on trust");
        }
        let start = std::time::Instant::now();
        let checked = checker.check_all(
            &printed.bytes,
            &certificate.extension,
            &certificate.proof,
            Duration::from_secs(600),
            &self.tmp,
        )?;
        if !checked.options_listed {
            return no("option mismatch: the checker's options are not those of the TCB_Document");
        }
        if let Err(reason) = &checked.assumptions {
            return no(&format!("assumption mismatch: {reason}"));
        }
        if !checked.certifies() {
            return no("the checker does not accept the certificate");
        }
        Ok(Outcome::Confirmed { prover: "certificate".to_string(), micros: start.elapsed().as_micros() as u64 })
    }

    fn handle(&mut self, msg: FromWhy3find) -> Result<(), ReplayError> {
        match msg {
            FromWhy3find::Goal { gid, file, theory, name, path, .. } => {
                if !self.files.contains_key(&file) {
                    let path = proof_file(&self.config.dir, &file);
                    let loaded = load(&path, self.config.lock_hash);
                    if !loaded.lock_ok {
                        self.report.lock_mismatches.push(path.display().to_string());
                    }
                    self.files.insert(file.clone(), loaded);
                }
                let steps = path.iter().map(|p| (p.tactic.clone(), p.index)).collect();
                self.goals.insert(gid, Goal { file, key: (theory, name, steps) });
                Ok(())
            }
            FromWhy3find::Prove { rid, gid, micros, .. } => {
                self.rerun = None;
                let outcome = self.check(&gid)?;
                let rerun = self.rerun.take();
                let result = match &outcome {
                    Outcome::Confirmed { micros, .. } => ProverResult::Valid { micros: *micros },
                    Outcome::TimedOut { .. } => ProverResult::Timeout { micros },
                    _ => ProverResult::Unknown { micros: 0 },
                };
                if let Some(goal) = self.goals.get(&gid) {
                    if let Some(leaf) = self.files.get_mut(&goal.file).and_then(|f| f.leaves.get_mut(&goal.key)) {
                        // A second call for an entry cannot improve on a
                        // confirmation, and the first failure stays.
                        if leaf.outcome.is_none() {
                            leaf.outcome = Some(outcome);
                            leaf.rerun = rerun;
                        }
                    }
                }
                Ok(self.bridge.send(&ToWhy3find::Answer { rid, result })?)
            }
            // why3find has gone through every proof file.
            FromWhy3find::Done => {
                self.done = true;
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn run(&mut self) -> Result<(), ReplayError> {
        loop {
            match self.bridge.poll(Duration::from_millis(50))? {
                Poll::Message(msg) => self.handle(msg)?,
                Poll::Idle => {}
                Poll::Closed => return Ok(()),
            }
        }
    }

    /// One entry per Goal entry of the proof files, whether why3find made
    /// a call for it or not.
    fn finish(mut self) -> (Report, Bridge) {
        for (file, proof) in std::mem::take(&mut self.files) {
            for ((theory, goal, steps), leaf) in proof.leaves {
                let entry = leaf.member.as_deref().map(|m| DpEntry::from_member(m, ENTRY_LIMIT));
                let outcome = match (leaf.outcome, entry) {
                    (Some(outcome), _) => outcome,
                    // No prover call was made for the entry.
                    (None, Some(Ok(entry))) => match label_of(&entry) {
                        Label::NonProof(_) if leaf.legacy_prover.is_none() => {
                            Outcome::NotReplayed { label: entry.label }
                        }
                        Label::NonProof(_) => Outcome::Failed(format!(
                            "the entry is proved for a legacy reader, and its label is {}",
                            entry.label
                        )),
                        _ => Outcome::Failed("why3find did not replay the entry".to_string()),
                    },
                    // Without a legacy proof nothing claims that the Goal
                    // is proved: it is reported as not proved.
                    (None, Some(Err(e))) if leaf.legacy_prover.is_some() => Outcome::Failed(undecodable(&e)),
                    (None, Some(Err(e))) => Outcome::NotReplayed { label: undecodable(&e) },
                    (None, None) if leaf.legacy_prover.is_some() => {
                        Outcome::Failed(format!("{UNKNOWN_LABEL}: the entry has no dp member"))
                    }
                    (None, None) => Outcome::NotReplayed { label: UNKNOWN_LABEL.to_string() },
                };
                let path: Vec<_> = steps.iter().map(|(t, i)| format!("{t}.{i}")).collect();
                self.report.entries.push(Entry {
                    file: file.clone(),
                    theory,
                    goal,
                    path: path.join("/"),
                    outcome,
                    rerun: leaf.rerun,
                });
            }
        }
        (self.report, self.bridge)
    }
}

/// Replays the proof files of the given arguments.
///
/// A run is a replay only if why3find went through the proof files to
/// their end and they had a Goal entry (found 2026-12-22: a why3find that
/// ended early left a report without entries, or without those of the
/// files that it had not reached, and with it the exit status 0).
pub fn replay(config: Config) -> Result<Report, ReplayError> {
    let platform = current_platform();
    let why3find = fs::canonicalize(&config.why3find)
        .map_err(|e| ReplayError::Pin(format!("{}: {e}", config.why3find.display())))?;
    let actual = hash::sha256(&fs::read(&why3find)?);
    if !config.lock.pins(Kind::Why3find, &platform).any(|(_, h)| h == actual) {
        return Err(ReplayError::Pin(format!("why3find ({}) is not the one of the Lock_File", why3find.display())));
    }
    // why3find's own cache has no say: every lookup is a miss, and nothing
    // is stored.
    let responder = |msg: &FromWhy3find| match msg {
        FromWhy3find::CacheGet { rid, .. } => {
            Some(ToWhy3find::Cache { rid: rid.clone(), result: ProverResult::NoResult })
        }
        FromWhy3find::CacheSet { rid, .. } => Some(ToWhy3find::Stored { rid: rid.clone(), store: false }),
        _ => None,
    };
    let mut args: Vec<OsString> = vec!["-r".into()];
    args.extend(config.args.iter().cloned());
    let bridge = Bridge::start(&why3find, &args, &config.dir, MESSAGE_LIMIT, Box::new(responder))?;
    let tmp = std::env::temp_dir().join(format!("dp-replay-{}", std::process::id()));
    fs::create_dir_all(&tmp)?;
    let mut replay = Replay {
        bridge,
        config,
        platform,
        tmp: tmp.clone(),
        provers: None,
        goals: BTreeMap::new(),
        files: BTreeMap::new(),
        report: Report::default(),
        runs: 0,
        rerun: None,
        done: false,
    };
    let result = replay.run();
    let _ = fs::remove_dir_all(&tmp);
    result?;
    let done = replay.done;
    let (report, bridge) = replay.finish();
    let status = bridge.wait()?;
    if !done {
        return Err(ReplayError::Incomplete(format!(
            "why3find ended ({status}) before it had gone through the proof files; {} Goal entries were read",
            report.entries.len()
        )));
    }
    if status.code().is_none() {
        return Err(ReplayError::Incomplete(format!("why3find was ended from outside ({status})")));
    }
    if report.entries.is_empty() {
        return Err(ReplayError::Incomplete("the proof files of the arguments have no Goal entry".to_string()));
    }
    Ok(report)
}
