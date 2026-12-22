//! The check of a certificate (design C12, R5.3): the command line of the
//! pinned checker, what counts as its acceptance, and what is read of a
//! proof before it is trusted with anything.
//!
//! The checker is Ethos with the CPC signature files, both pinned in the
//! Lock_File. It accepts a proof only if the proof's assumptions are
//! assertions of the reference (`--reference`) and it derives false
//! (`--require-proof-of-false`). What a run of the checker stands for is
//! read from the checker-output table of the TCB_Document: an acceptance
//! only with exit status 0 and `correct` as the last line that is not
//! empty; `incomplete` there is an acceptance with steps taken on trust;
//! everything else is a rejection. A proof with a step that the checker
//! takes on trust is not complete.

use std::{
    collections::BTreeSet,
    fs, io,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

use dp_core::fragment::Format;
use dp_formats::{
    hash::{self, Hash},
    sexp::{self, Sexp},
    tcb::{self, CheckerEntry},
};

use crate::{
    proof::{AletheCommand, AletheProof, Proof},
    reference, run,
};

/// The TCB_Document that this build was made with. A Session and a replay
/// take the checker's option list from it (R5.3 criterion 2); it is part
/// of the program, so that no file found at run time can change it.
pub const TCB_DOCUMENT: &str = include_str!("../../../docs/tcb.toml");

/// The checker entry of the CPC format in the TCB_Document.
pub fn checker_entry() -> Result<CheckerEntry, tcb::Error> {
    // The document is part of the program: it is read once.
    static ENTRY: std::sync::OnceLock<Result<CheckerEntry, String>> = std::sync::OnceLock::new();
    ENTRY
        .get_or_init(|| {
            let entries = tcb::checkers(TCB_DOCUMENT.as_bytes(), tcb::LIMIT).map_err(|e| e.0)?;
            tcb::checker(&entries, "cpc").cloned().map_err(|e| e.0)
        })
        .clone()
        .map_err(tcb::Error)
}

/// The options of the command line of [`check_command`], with `%r` for
/// the reference.
pub fn check_arguments(signature: &Path, entry: &CheckerEntry) -> Vec<String> {
    entry.arguments(&signature.display().to_string(), "%r")
}

/// The command line of a check of a certificate, in the same form: `%r` is
/// the reference and `%f` the proof. The options are those of the entry,
/// in its order, and no others.
pub fn check_command(ethos: &str, signature: &Path, entry: &CheckerEntry) -> String {
    let mut command = format!("'{ethos}'");
    for (option, written) in check_arguments(signature, entry).iter().zip(&entry.options) {
        // A word with a path is quoted; `%r` stands outside quotes.
        if written.contains(tcb::SIGNATURE) {
            command.push_str(&format!(" '{option}'"));
        } else {
            command.push_str(&format!(" {option}"));
        }
    }
    command + " %f"
}

/// The checker-output and outcome-to-label tables of this build's
/// TCB_Document (R7.8 criterion 3).
pub fn tables() -> Result<tcb::Tables, String> {
    static TABLES: std::sync::OnceLock<Result<tcb::Tables, String>> = std::sync::OnceLock::new();
    TABLES.get_or_init(|| tcb::tables(TCB_DOCUMENT.as_bytes(), tcb::LIMIT).map_err(|e| e.to_string())).clone()
}

/// What a run of the checker stands for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckerOutcome {
    /// The checker accepted the certificate.
    Accept,
    /// It accepted, with steps that it took on trust.
    AcceptWithTrustSteps,
    /// Anything else.
    Reject,
}

/// The checker-output classifier (R5.3): the checker outcome of an exit
/// status and an output, by the checker-output table of the TCB_Document.
/// Whatever the table does not name, and everything when the table
/// cannot be used, is a rejection.
pub fn outcome(status: Option<u32>, output: &[u8]) -> CheckerOutcome {
    let Ok(tables) = tables() else { return CheckerOutcome::Reject };
    let Ok(entry) = checker_entry() else { return CheckerOutcome::Reject };
    match tables.classify(&entry.name, status, output) {
        tcb::ACCEPT => CheckerOutcome::Accept,
        tcb::ACCEPT_WITH_TRUST_STEPS => CheckerOutcome::AcceptWithTrustSteps,
        _ => CheckerOutcome::Reject,
    }
}

/// Whether what the checker printed and its exit status are an acceptance
/// without steps taken on trust.
pub fn accepted(status: Option<u32>, output: &[u8]) -> bool {
    outcome(status, output) == CheckerOutcome::Accept
}

/// R5.3 criteria 13 and 16: the arguments of a checker run are the option
/// list that the TCB_Document records for the format, in its order, with
/// the signature directory and the reference in their places, and none of
/// them is an option of the banned list.
pub fn options_listed(arguments: &[String], entry: &CheckerEntry, signature: &str, reference: &str) -> bool {
    arguments == entry.arguments(signature, reference).as_slice()
        && !arguments.iter().any(|a| entry.banned_options.iter().any(|b| tcb::option_name(a) == tcb::option_name(b)))
}

/// R5.3 criterion 15: an Alethe proof has no `hole` step and no step
/// whose rule is outside the pinned rule list. It is asked while the
/// TCB_Document does not record the Carcara part of AS-6 as confirmed; a
/// CPC proof has no holes of this kind (its trusted steps are what the
/// checker reports as `incomplete`). A proof that is not read has not
/// passed.
pub fn no_hole(format: Format, proof: &[u8], rules: &BTreeSet<String>, limit: usize) -> bool {
    match format {
        Format::Cpc => true,
        Format::Alethe => match AletheProof::parse(proof, limit) {
            Ok(parsed) => parsed.0.iter().all(|command| match command {
                AletheCommand::Step { rule, .. } => rule != "hole" && rules.contains(rule),
                _ => true,
            }),
            Err(_) => false,
        },
    }
}

/// The independent assumption check (R5.3 criterion 9, design C13): every
/// formula that the certificate assumes is an Assertion of the print, as
/// this program reads both. `Err` says what failed, for the log.
pub fn assumptions_asserted(format: Format, proof: &[u8], print: &[u8], limit: usize) -> Result<(), String> {
    let proof = Proof::parse(format, proof, limit).map_err(|e| format!("the certificate is not read: {e}"))?;
    let asserted = reference::assertions(print, limit).map_err(|e| format!("the print is not read: {e}"))?;
    reference::assumptions_ok(&proof.assumed(), &asserted).map_err(|a| {
        let text: String = a.print().chars().take(200).collect();
        format!("the certificate assumes what the print does not assert: {text}")
    })
}

/// The output of a checker run as its record keeps it: with `<input>` for
/// each path of the reference file. The checker names that file in its
/// warnings, and the file is a temporary one whose path is another in
/// every run; with the path in it, the record of the same certificate
/// checked twice would be two records, and its entry of the
/// Certificate_Store two entries. A path of the reference file is a word
/// of the output up to and with `reference_name`, the end of the file's
/// name.
pub fn output_for_record(output: &[u8], reference_name: &str) -> Vec<u8> {
    let name = reference_name.as_bytes();
    if name.is_empty() {
        return output.to_vec();
    }
    let mut out: Vec<u8> = Vec::with_capacity(output.len());
    // Where the word that is being copied starts in `out`.
    let mut word = 0;
    let mut at = 0;
    while at < output.len() {
        if output[at..].starts_with(name) {
            out.truncate(word);
            out.extend_from_slice(b"<input>");
            at += name.len();
            word = out.len();
        } else {
            out.push(output[at]);
            if output[at].is_ascii_whitespace() {
                word = out.len();
            }
            at += 1;
        }
    }
    out
}

/// What is kept of a checker run (R5.3 criterion 12, R5.4 criterion 1):
/// which checker ran, with which options and signature files, and what it
/// answered. The record is a file of the Certificate_Store entry, in
/// canonical form; the elapsed time is logged and not stored, so that the
/// same certificate checked twice is one entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckRecord {
    /// The name of the checker's Lock_File entry, and its version there.
    pub checker: String,
    pub version: String,
    pub binary_hash: Hash,
    /// The option list as the TCB_Document writes it.
    pub options: Vec<String>,
    /// The hash of the signature files that were loaded.
    pub signature_hash: Hash,
    /// The exit status; `None` for a run that a signal ended.
    pub status: Option<u32>,
    pub output: Vec<u8>,
    pub outcome: CheckerOutcome,
}

/// The size limit of a checker-output record.
pub const RECORD_LIMIT: usize = dp_formats::limits::CHECKER_OUTPUT;

impl CheckerOutcome {
    /// The name of the outcome in the tables of the TCB_Document.
    pub fn name(self) -> &'static str {
        match self {
            CheckerOutcome::Accept => tcb::ACCEPT,
            CheckerOutcome::AcceptWithTrustSteps => tcb::ACCEPT_WITH_TRUST_STEPS,
            CheckerOutcome::Reject => tcb::REJECT,
        }
    }
}

impl CheckRecord {
    /// The record of an acceptance by the checker of the CPC format with
    /// the options of this build's TCB_Document, for a binary and
    /// signature files with these hashes. For tests and tools that make
    /// entries without a checker run.
    pub fn accepting(binary_hash: Hash, signature_hash: Hash) -> CheckRecord {
        let entry = checker_entry().expect("the TCB_Document of this build has a CPC checker");
        CheckRecord {
            checker: entry.name,
            version: String::new(),
            binary_hash,
            options: entry.options,
            signature_hash,
            status: Some(0),
            output: b"correct\n".to_vec(),
            outcome: CheckerOutcome::Accept,
        }
    }

    /// The canonical form (`docs/formats/checker-output.abnf`).
    pub fn print(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([
            Sexp::atom("dp-check"),
            Sexp::atom(&self.checker),
            Sexp::atom(&self.version),
            Sexp::atom(self.binary_hash.0),
            Sexp::list(self.options.iter().map(Sexp::atom)),
            Sexp::atom(self.signature_hash.0),
            Sexp::atom(self.status.map_or("signal".to_string(), |s| s.to_string())),
            Sexp::atom(&self.output),
            Sexp::atom(self.outcome.name()),
        ]))
    }

    /// Reads a record. Only the canonical form of a record is one.
    pub fn parse(bytes: &[u8], limit: usize) -> Result<CheckRecord, String> {
        let parsed = sexp::parse(bytes, limit).map_err(|e| format!("checker-output: {e}"))?;
        let no = |what: &str| format!("checker-output: {what}");
        let Some([tag, checker, version, binary, options, signature, status, output, outcome]) = parsed.as_list() else {
            return Err(no("not a record of nine fields"));
        };
        if tag.as_str() != Some("dp-check") {
            return Err(no("not a checker-output record"));
        }
        let hash32 = |s: &Sexp| s.as_atom().and_then(|b| <[u8; 32]>::try_from(b).ok()).map(Hash).ok_or(no("a hash is not 32 bytes"));
        let text = |s: &Sexp| s.as_str().map(str::to_string).ok_or(no("a field is not text"));
        let record = CheckRecord {
            checker: text(checker)?,
            version: text(version)?,
            binary_hash: hash32(binary)?,
            options: options.as_list().ok_or(no("the options are no list"))?.iter().map(text).collect::<Result<_, _>>()?,
            signature_hash: hash32(signature)?,
            status: match status.as_str() {
                Some("signal") => None,
                Some(digits) => Some(digits.parse::<u32>().map_err(|_| no("the exit status is no number"))?),
                None => return Err(no("the exit status is not text")),
            },
            output: output.as_atom().ok_or(no("the output is no atom"))?.to_vec(),
            outcome: match outcome.as_str() {
                Some(tcb::ACCEPT) => CheckerOutcome::Accept,
                Some(tcb::ACCEPT_WITH_TRUST_STEPS) => CheckerOutcome::AcceptWithTrustSteps,
                Some(tcb::REJECT) => CheckerOutcome::Reject,
                _ => return Err(no("the outcome is none of the table")),
            },
        };
        // A number with a leading zero or a sign is another spelling.
        if record.print() != bytes {
            return Err(no("the record is not in canonical form"));
        }
        Ok(record)
    }

    /// The line of the log for this run (R5.3 criterion 12).
    pub fn log_line(&self, elapsed_micros: u64) -> String {
        format!(
            "checker {} {} binary {} options [{}] signature {} exit {} outcome {} elapsed {} us",
            self.checker,
            self.version,
            self.binary_hash.to_hex(),
            self.options.join(" "),
            self.signature_hash.to_hex(),
            self.status.map_or("signal".to_string(), |s| s.to_string()),
            self.outcome.name(),
            elapsed_micros,
        )
    }
}

/// Whether the proof has a step that a checker takes on trust.
pub fn has_trusted_step(proof: &[u8]) -> bool {
    let text = String::from_utf8_lossy(proof);
    text.lines().any(|l| l.contains(":rule trust") || l.contains(":rule hole") || l.contains("(trust "))
}

/// What the whole check of a certificate found (R5.3 criteria 4 to 19,
/// without the pins of the Lock_File and the storage, which the caller
/// knows).
#[derive(Clone, Debug)]
pub struct Checked {
    /// Criterion 19.
    pub in_fragment: bool,
    /// Criterion 9; `Err` says which assumption is no Assertion.
    pub assumptions: Result<(), String>,
    /// Criteria 13 and 16.
    pub options_listed: bool,
    /// Criterion 15.
    pub no_hole: bool,
    /// The checker run and how long it took; `None` if the checker was
    /// not started or did not end within its limit.
    pub run: Option<(CheckRecord, Duration)>,
}

impl Checked {
    /// The checker outcome; a run that did not happen is a rejection.
    pub fn outcome(&self) -> CheckerOutcome {
        self.run.as_ref().map_or(CheckerOutcome::Reject, |(record, _)| record.outcome)
    }

    /// Every binding check of this program passed.
    pub fn bound(&self) -> bool {
        self.in_fragment && self.assumptions.is_ok() && self.options_listed && self.no_hole
    }

    /// An acceptance without trusted steps of a certificate that passes
    /// every binding check.
    pub fn certifies(&self) -> bool {
        self.bound() && self.outcome() == CheckerOutcome::Accept
    }
}

/// The pinned checker and its signature files.
#[derive(Clone, Debug)]
pub struct Checker {
    pub ethos: PathBuf,
    /// The directory of the CPC signature; `Cpc.eo` is its entry file.
    pub signature: PathBuf,
}

impl Checker {
    /// Runs the checker on a proof with `goal` as the reference. True only
    /// if every binding check of this program passes, the checker ended
    /// normally and it said `correct`.
    pub fn check(&self, goal: &[u8], extension: &str, proof: &[u8], limit: Duration, tmp: &Path) -> io::Result<bool> {
        Ok(self.check_all(goal, extension, proof, limit, tmp)?.certifies())
    }

    /// The whole check of a CPC certificate (R5.3): the binding checks
    /// that this program makes itself, and then the checker run. The
    /// checker does not run on a proof outside the supported fragment: it
    /// takes its input as a script, and a script can declare the rule
    /// that it then applies (criterion 19).
    pub fn check_all(&self, goal: &[u8], extension: &str, proof: &[u8], limit: Duration, tmp: &Path) -> io::Result<Checked> {
        let entry = checker_entry().map_err(io::Error::other)?;
        let reference = tmp.join(format!("reference{extension}"));
        let certificate = tmp.join("proof.cpc");
        let signature = self.signature.display().to_string();
        let arguments = entry.arguments(&signature, &reference.display().to_string());
        let mut checked = Checked {
            in_fragment: crate::fragment::in_fragment(proof, &self.rules()?),
            assumptions: assumptions_asserted(Format::Cpc, proof, goal, dp_formats::limits::CPC_PROOF),
            options_listed: options_listed(&arguments, &entry, &signature, &reference.display().to_string()),
            no_hole: true,
            run: None,
        };
        if !checked.in_fragment {
            return Ok(checked);
        }
        fs::write(&reference, goal)?;
        fs::write(&certificate, proof)?;
        // The binary is hashed as it is about to run (criterion 7).
        let binary_hash = self.binary_hash()?;
        let signature_hash = self.signature_hash()?;
        let mut command = Command::new(&self.ethos);
        command.args(&arguments).arg(&certificate);
        let started = std::time::Instant::now();
        let Some((status, output)) = run(&mut command, limit, &tmp.join("ethos.out"))? else { return Ok(checked) };
        let status = status.and_then(|s| u32::try_from(s).ok());
        let record = CheckRecord {
            checker: entry.name.clone(),
            version: String::new(),
            binary_hash,
            options: entry.options.clone(),
            signature_hash,
            status,
            outcome: outcome(status, &output),
            output: output_for_record(&output, &format!("reference{extension}")),
        };
        checked.run = Some((record, started.elapsed()));
        Ok(checked)
    }

    pub fn binary_hash(&self) -> io::Result<Hash> {
        Ok(hash::sha256(&fs::read(fs::canonicalize(&self.ethos)?)?))
    }

    pub fn signature_hash(&self) -> io::Result<Hash> {
        tree_hash(&self.signature)
    }

    /// The rules that the signature files declare: a step of a
    /// certificate may name one of these and no other (R5.2).
    pub fn rules(&self) -> io::Result<std::collections::BTreeSet<String>> {
        crate::fragment::rules(&self.signature)
    }
}

/// The hash of a directory of files: the SHA-256 of one line
/// `<sha256 of the file>  ./<path>` per file, in the order of the paths.
/// `deps/gen-lock.sh` computes the same value for the Lock_File.
pub fn tree_hash(dir: &Path) -> io::Result<Hash> {
    fn walk(dir: &Path, prefix: &str, out: &mut Vec<(String, Hash)>) -> io::Result<()> {
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let name = format!("{prefix}/{}", entry.file_name().to_string_lossy());
            let path = entry.path();
            if fs::metadata(&path)?.is_dir() {
                walk(&path, &name, out)?;
            } else {
                out.push((name, hash::sha256(&fs::read(&path)?)));
            }
        }
        Ok(())
    }
    let mut files = Vec::new();
    walk(dir, ".", &mut files)?;
    files.sort();
    let mut listing = String::new();
    for (name, hash) in files {
        listing.push_str(&format!("{}  {name}\n", hash.to_hex()));
    }
    Ok(hash::sha256(listing.as_bytes()))
}
