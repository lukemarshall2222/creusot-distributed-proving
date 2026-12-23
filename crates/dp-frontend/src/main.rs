//! `dp-frontend prove ARGS`: proves like `why3find prove ARGS`, with every
//! prover call decided by the Front_End (design C3, D-4).
//!
//! Options come from the environment and from `dp.toml` in the project
//! directory (see `config.rs`). An invalid configuration stops the Session
//! before any solver or why3find starts, with exit status 2.

use std::{path::PathBuf, process::ExitCode};

use dp_formats::lockfile::LockFile;
use dp_frontend::{
    config,
    session::{self, Config},
};

fn fail(message: impl std::fmt::Display) -> ExitCode {
    eprintln!("dp-frontend: {message}");
    ExitCode::from(2)
}

fn main() -> ExitCode {
    let mut args = std::env::args_os().skip(1);
    if args.next().as_deref() != Some(std::ffi::OsStr::new("prove")) {
        return fail("usage: dp-frontend prove [--cluster tcp://HOST:PORT] [ARGUMENTS OF why3find prove]");
    }
    // The cluster option of the command line (R1.1 criterion 9): the
    // flag `--cluster ADDRESS` or `--cluster=ADDRESS`, anywhere among the
    // arguments. It is this program's; why3find does not get it.
    let mut rest: Vec<std::ffi::OsString> = Vec::new();
    let mut cluster_flag: Option<String> = None;
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy();
        if text == "--cluster" {
            match args.next() {
                Some(value) => cluster_flag = Some(value.to_string_lossy().into_owned()),
                None => return fail("configuration: --cluster needs a Proof_Server address"),
            }
        } else if let Some(value) = text.strip_prefix("--cluster=") {
            cluster_flag = Some(value.to_string());
        } else {
            rest.push(arg);
        }
    }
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
    // The TCB_Document of this build (R7.8): its checker entries are read
    // at the start of every Session, whether or not a checker will run.
    let checkers = match dp_formats::tcb::checkers(dp_cert::TCB_DOCUMENT.as_bytes(), dp_formats::tcb::LIMIT) {
        Ok(checkers) => checkers,
        Err(e) => return fail(e),
    };
    // And its checker-output and outcome-to-label tables, by which the
    // answer of a checker is read.
    if let Err(e) = dp_cert::tables() {
        return fail(e);
    }
    let dir = match std::env::current_dir() {
        Ok(dir) => dir,
        Err(e) => return fail(e),
    };
    let options = match config::load(&dir, cluster_flag.as_deref(), &lock) {
        Ok(options) => options,
        Err(e) => return fail(format!("configuration: {e}")),
    };
    for warning in &options.warnings {
        eprintln!("dp-frontend: warning: {warning}");
    }
    let config = Config {
        why3find: why3find.into(),
        lock,
        args: rest,
        dir,
        jobs: options.jobs,
        cluster: options.cluster,
        job_margin: options.job_margin,
        silence_limit: options.silence_limit,
        beat_period: options.beat_period,
        connect_limit: options.connect_limit,
        goal_limit: options.goal_limit,
        // Raw measurements for the evaluation (R6.3); not project options.
        record: std::env::var_os("DP_RECORD").map(PathBuf::from),
        portfolio_seeds: options.portfolio_seeds,
        portfolio: options.portfolio,
        fast_remote: options.fast_remote,
        fallback_unresolved: options.fallback_unresolved,
        stop_on_invalid: options.stop_on_invalid,
        hardness: options.hardness,
        max_open: options.max_open,
        race_limit: options.race_limit,
        fast_budget: options.fast_budget,
        local_racer: options.local_racer,
        certification: match options.checker {
            // The signature files are hashed once, at the start.
            // The signature files are hashed once, at the start, and the
            // rules that they declare are read then.
            Some(checker) => match checker.signature_hash().and_then(|hash| Ok((hash, checker.rules()?))) {
                Ok((signature_hash, rules)) => Some(session::Certification {
                    ethos: checker.ethos.to_string_lossy().into_owned(),
                    signature: checker.signature,
                    signature_hash,
                    entry: match dp_formats::tcb::checker(&checkers, "cpc") {
                        Ok(entry) => entry.clone(),
                        Err(e) => return fail(e.to_string()),
                    },
                    check_micros: options.check_limit.map(|d| d.as_micros() as u64),
                    proof_limit: options.proof_limit,
                    producers: options.proof_producers,
                    rules: std::sync::Arc::new(rules),
                }),
                Err(e) => return fail(format!("the signature files of the checker: {e}")),
            },
            None => None,
        },
        certify_all: options.certify_all,
        sharing: options.sharing,
        partitioning: options.partitioning,
        cert_limits: options.cert_limits,
        export: std::env::var_os("DP_EXPORT_DIR").map(PathBuf::from),
        // The Corpus_Exporter and the Experiment_Runner (R6.1, R6.3); not
        // project options.
        export_index: std::env::var_os("DP_EXPORT_INDEX").map(PathBuf::from),
        run_seed: match (env_number("DP_RUN_SEED"), env_number("DP_REPETITION")) {
            (Some(seed), repetition) => Some((seed, repetition.unwrap_or(0))),
            _ => None,
        },
        trace: options.trace,
        trace_keep: options.trace_keep,
        lock_hash,
        // Corpus measurement: needs DP_RECORD.
        matrix: std::env::var("DP_MATRIX_SECONDS")
            .ok()
            .and_then(|s| s.parse::<f64>().ok())
            .filter(|s| *s > 0.0)
            .map(std::time::Duration::from_secs_f64),
    };
    match session::run(config) {
        Ok(code) => ExitCode::from(u8::try_from(code).unwrap_or(1)),
        Err(e) => fail(e),
    }
}

/// A number of the environment, for the evaluation's switches.
fn env_number(name: &str) -> Option<u64> {
    std::env::var(name).ok().and_then(|v| v.parse().ok())
}
