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
    fs, io,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};

use dp_formats::{
    hash::{self, Hash},
    tcb::{self, CheckerEntry},
};

use crate::run;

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

/// The command line of a check of a certificate, in the same form: `%r` is
/// the reference and `%f` the proof. The options are those of the entry,
/// in its order, and no others.
pub fn check_command(ethos: &str, signature: &Path, entry: &CheckerEntry) -> String {
    let mut command = format!("'{ethos}'");
    let signature = signature.display().to_string();
    for (option, written) in entry.arguments(&signature, "%r").iter().zip(&entry.options) {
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

/// Whether the proof has a step that a checker takes on trust.
pub fn has_trusted_step(proof: &[u8]) -> bool {
    let text = String::from_utf8_lossy(proof);
    text.lines().any(|l| l.contains(":rule trust") || l.contains(":rule hole") || l.contains("(trust "))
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
    /// if the checker ended normally and said `correct`.
    pub fn check(&self, goal: &[u8], extension: &str, proof: &[u8], limit: Duration, tmp: &Path) -> io::Result<bool> {
        // A proof outside the supported fragment is not run: the checker
        // takes its input as a script, and a script can declare the rule
        // that it then applies (R5.3 criterion 19).
        if !crate::fragment::in_fragment(proof, &self.rules()?) {
            return Ok(false);
        }
        let reference = tmp.join(format!("reference{extension}"));
        let certificate = tmp.join("proof.cpc");
        fs::write(&reference, goal)?;
        fs::write(&certificate, proof)?;
        let entry = checker_entry().map_err(io::Error::other)?;
        let mut command = Command::new(&self.ethos);
        command
            .args(entry.arguments(&self.signature.display().to_string(), &reference.display().to_string()))
            .arg(&certificate);
        let Some((status, output)) = run(&mut command, limit, &tmp.join("ethos.out"))? else { return Ok(false) };
        Ok(accepted(status.and_then(|s| u32::try_from(s).ok()), &output))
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
