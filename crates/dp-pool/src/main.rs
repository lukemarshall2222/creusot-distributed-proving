//! `dp-pool`: the Lemma_Pool of a Cluster (design C7).

use std::{collections::BTreeMap, process::ExitCode, time::Duration};

use dp_pool::{Config, Shell, WORKING};
use dp_shell::{
    env::OsEnv,
    trace::{Retention, TraceWriter},
};

const USAGE: &str = "usage:
  dp-pool --listen HOST:PORT
      [--max-items N]         pool items of a Goal_Version of a Session
      [--max-lemma-bytes N]   the printed form of a Lemma
      [--max-hint-bytes N]    the printed form of an Instantiation_Hint
      [--max-total-bytes N]   everything that is stored
      [--max-jobs N]          registered Jobs
      [--trace FILE]
      [--with-parent yes]     stop when the process that started it is gone
  The Lemma_Pool starts with nothing stored.";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut options = BTreeMap::new();
    for pair in args.chunks(2) {
        match pair {
            [flag, value] if flag.starts_with("--") => options.insert(flag.as_str(), value.clone()),
            _ => {
                eprintln!("{USAGE}");
                return ExitCode::from(2);
            }
        };
    }
    let mut bad = false;
    let mut bound = |name: &str, default: u64| match options.get(name).map(|v| v.parse::<u64>()) {
        None => default,
        Some(Ok(n)) => n,
        Some(Err(_)) => {
            eprintln!("dp-pool: {name} is not a number");
            bad = true;
            default
        }
    };
    let config = Config {
        max_items: bound("--max-items", WORKING.max_items),
        max_lemma_bytes: bound("--max-lemma-bytes", WORKING.max_lemma_bytes),
        max_hint_bytes: bound("--max-hint-bytes", WORKING.max_hint_bytes),
        max_total_bytes: bound("--max-total-bytes", WORKING.max_total_bytes),
        max_jobs: bound("--max-jobs", WORKING.max_jobs),
    };
    let Some(address) = options.get("--listen").filter(|_| !bad) else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let started = OsEnv::new("dp-pool").and_then(|mut env| {
        let bound = env.listen(address)?;
        let trace = match options.get("--trace") {
            Some(path) => TraceWriter::to_file(&mut env, "pool", path.into(), Retention::Complete)?,
            None => TraceWriter::in_memory("pool", 1000),
        };
        Ok((Shell::with_trace(env, &config, trace), bound))
    });
    let (mut shell, bound) = match started {
        Ok(started) => started,
        Err(e) => {
            eprintln!("dp-pool: {address}: {e}");
            return ExitCode::from(2);
        }
    };
    eprintln!("dp-pool: listening on {bound}");
    let with_parent = options.get("--with-parent").is_some_and(|v| v == "yes");
    loop {
        if with_parent && std::os::unix::process::parent_id() == 1 {
            return ExitCode::SUCCESS;
        }
        if let Err(e) = shell.turn(Duration::from_millis(50)) {
            eprintln!("dp-pool: {e}");
            return ExitCode::from(1);
        }
    }
}
