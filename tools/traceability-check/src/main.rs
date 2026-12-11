//! `traceability-check [--write] [--outcomes DIR] [REPOSITORY ROOT]`:
//! exit status 0 when the Traceability_Table agrees with the requirements
//! and with what exists, 1 with one line per problem when it does not, 2
//! when it cannot run.
//!
//! With `--outcomes DIR` it also reads how the jobs of the CI system
//! ended, from the files that `fetch.py` wrote into DIR (R7.11 criteria 3
//! and 8). `DP_SCHED_MAX_AGE_DAYS` is the greatest age of an acceptable
//! run of a scheduled job (`<TBD-25>`); it must be set then.

use std::{path::PathBuf, process::ExitCode};

fn main() -> ExitCode {
    let mut write = false;
    let mut root = PathBuf::from(".");
    let mut outcomes: Option<PathBuf> = None;
    let mut args = std::env::args_os().skip(1);
    while let Some(arg) = args.next() {
        if arg == "--write" {
            write = true;
        } else if arg == "--outcomes" {
            let Some(dir) = args.next() else {
                eprintln!("ci/traceability: --outcomes needs a directory");
                return ExitCode::from(2);
            };
            outcomes = Some(PathBuf::from(dir));
        } else {
            root = PathBuf::from(arg);
        }
    }
    // The outcomes of the jobs, where a CI system ran them.
    let outcome_problems = match &outcomes {
        None => {
            eprintln!("ci/traceability: no CI run here: how the jobs ended was not read (R7.11 criterion 3)");
            Vec::new()
        }
        Some(dir) => {
            let Some(days) = std::env::var("DP_SCHED_MAX_AGE_DAYS").ok().and_then(|d| d.parse::<u64>().ok()) else {
                eprintln!("ci/traceability: DP_SCHED_MAX_AGE_DAYS must be a number of days");
                return ExitCode::from(2);
            };
            let now = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_secs() as i64);
            match traceability_check::outcomes::run(&root, dir, days, now) {
                Ok(report) => {
                    for line in &report.notices {
                        eprintln!("ci/traceability: {line}");
                    }
                    report.problems
                }
                Err(e) => {
                    eprintln!("ci/traceability: {e}");
                    return ExitCode::from(2);
                }
            }
        }
    };
    // What the format registry still owes is said on every run.
    if let Ok(text) = std::fs::read_to_string(root.join("docs/formats/index.toml")) {
        if let Ok(registry) = toml::from_str::<traceability_check::formats::Registry>(&text) {
            for line in traceability_check::formats::pending(&registry) {
                eprintln!("ci/traceability: {line}");
            }
        }
    }
    match traceability_check::run(&root, write).map(|mut problems| {
        problems.extend(outcome_problems);
        problems
    }) {
        Ok(problems) if problems.is_empty() => {
            println!("ci/traceability: docs/traceability.toml agrees with the requirements and with what exists");
            if outcomes.is_some() {
                println!("ci/traceability: every job that is named for a requirement in scope passed, or is reported above");
            }
            ExitCode::SUCCESS
        }
        Ok(problems) => {
            for p in &problems {
                eprintln!("ci/traceability: {p}");
            }
            ExitCode::from(1)
        }
        Err(e) => {
            eprintln!("ci/traceability: {e}");
            ExitCode::from(2)
        }
    }
}
