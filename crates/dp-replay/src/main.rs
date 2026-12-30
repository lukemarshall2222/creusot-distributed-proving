//! `dp-replay [ARGUMENTS OF why3find prove]`: re-checks the proof-labelled
//! Verdicts of the proof files on this machine (design C17, R7.6).
//!
//! Exit status: 0 when every proof-labelled Verdict is confirmed, 1 when
//! one is not, 3 when one is contradicted, 2 for a usage or setup error,
//! and 2 as well when why3find did not go through the proof files to
//! their end or they have no Goal entry: then nothing is reported as
//! confirmed.
//!
//! The report is one line per Goal entry on the standard output, starting
//! with the replay outcome (`confirmed`, `timed-out`, `unknown`,
//! `contradicted`, `binary-mismatch`, `hash-mismatch`, `failed`) or with
//! `not-replayed` for an entry without a proof. With `DP_REPLAY_REPORT`
//! set to a path, the same report is written there as JSON.

use std::{path::PathBuf, process::ExitCode};

use dp_formats::lockfile::LockFile;
use dp_replay::{replay, Config, Outcome};

fn fail(message: impl std::fmt::Display) -> ExitCode {
    eprintln!("dp-replay: {message}");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let Some(why3find) = std::env::var_os("DP_WHY3FIND") else {
        return fail("DP_WHY3FIND must name the why3find built with the dispatch patch");
    };
    let Some(lock_path) = std::env::var_os("DP_LOCK") else {
        return fail("DP_LOCK must name the Lock_File");
    };
    // The Lock_File is read through the file store, as every file is.
    let (lock, lock_hash) = match dp_shell::store::read_text(&mut dp_shell::store::OsFiles, std::path::Path::new(&lock_path)) {
        Ok(text) => match LockFile::parse(&text) {
            Ok(lock) => (lock, dp_formats::hash::sha256(text.as_bytes())),
            Err(e) => return fail(e),
        },
        Err(e) => return fail(format!("{}: {e}", PathBuf::from(lock_path).display())),
    };
    let dir = match std::env::current_dir() {
        Ok(dir) => dir,
        Err(e) => return fail(e),
    };
    // The checker of certificates, when the pinned tools provide it.
    let checker = match (std::env::var_os("DP_ETHOS"), std::env::var_os("DP_CPC_SIGNATURE")) {
        (Some(ethos), Some(signature)) => Some(dp_cert::Checker { ethos: ethos.into(), signature: signature.into() }),
        _ => None,
    };
    let config = Config {
        why3find: why3find.into(),
        lock,
        lock_hash,
        dir,
        args: std::env::args_os().skip(1).collect(),
        checker,
        allowed_options: std::env::var("DP_ALLOW_OPTIONS")
            .map(|v| v.split_whitespace().map(String::from).collect())
            .unwrap_or_default(),
    };
    let report = match replay(config) {
        Ok(report) => report,
        Err(e) => return fail(e),
    };
    // The comparison of the Lock_File hashes comes first (R7.6 criterion 6).
    println!("Lock_File sha256:{}", lock_hash.to_hex());
    for file in &report.lock_mismatches {
        println!("lock-mismatch {file}");
    }
    for (prover, velocity) in &report.calibrations {
        println!("calibration {prover} {velocity}");
    }
    for e in &report.entries {
        let goal = format!("{} {}.{} [{}]", e.file, e.theory, e.goal, e.path);
        match &e.outcome {
            Outcome::Confirmed { .. } | Outcome::NotReplayed { .. } => {
                println!("{} {goal} {}", e.outcome.name(), e.outcome.detail())
            }
            outcome => println!("{} {goal}: {}", outcome.name(), outcome.detail()),
        }
    }
    println!(
        "dp-replay: {} confirmed, {} not confirmed, {} contradicted, {} without a proof",
        report.count(|o| matches!(o, Outcome::Confirmed { .. })),
        report.count(Outcome::not_confirmed),
        report.count(|o| matches!(o, Outcome::Contradicted { .. })),
        report.count(|o| matches!(o, Outcome::NotReplayed { .. })),
    );
    // The same report for programs (`DP_REPLAY_REPORT`).
    if let Some(path) = std::env::var_os("DP_REPLAY_REPORT") {
        let text = serde_json::to_string_pretty(&report.json(lock_hash)).expect("the report is plain data") + "\n";
        if let Err(e) = dp_shell::store::Files::write_file(&mut dp_shell::store::OsFiles, std::path::Path::new(&path), text.as_bytes()) {
            return fail(format!("{}: {e}", PathBuf::from(path).display()));
        }
    }
    ExitCode::from(report.exit_status() as u8)
}
