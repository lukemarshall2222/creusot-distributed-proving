//! `dp-coordinator --listen ADDRESS`: queues Jobs, assigns them to Workers
//! and forwards Results (design C5, D-1). Untrusted.

use std::{collections::BTreeMap, process::ExitCode, time::Duration};

use dp_coordinator::shell::{Operator, Shell};
use dp_core::coord::Config;
use dp_formats::cluster::{from_hex, SignedRegistry};
use dp_shell::{
    env::OsEnv,
    store::Files,
    trace::{Retention, TraceWriter},
};
use ed25519_dalek::VerifyingKey;

const USAGE: &str = "usage:
  dp-coordinator --listen HOST:PORT --registry FILE --operator-key KEY [--command-key KEY]
      FILE is the Worker registry, KEY a verification key of the operator in
      hexadecimal: --operator-key of the key that signs the registry and the
      revocations, --command-key of the one that signs the other commands.
      Without a registry every Worker is refused, until the operator sends one.
      [--silence-seconds S]   a Worker that is silent for longer is lost
      [--front-end-silence-seconds S]   the same for a Front_End
      [--beat-seconds S] [--retries N] [--trace FILE] [--state FILE]
      [--first-message-seconds S]   a connection that has sent nothing for
                                    longer is closed
      [--with-parent yes]   stop when the process that started it is gone
  The operator's commands are those of dp-operator.";

/// A verification key of the command line.
fn key(options: &BTreeMap<&str, String>, name: &str) -> std::io::Result<Option<VerifyingKey>> {
    let Some(hex) = options.get(name) else { return Ok(None) };
    from_hex::<32>(hex)
        .and_then(|k| VerifyingKey::from_bytes(&k).ok())
        .map(Some)
        .ok_or_else(|| std::io::Error::other(format!("{name} is not a verification key (64 hex digits)")))
}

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
    let seconds = |name: &str, default: f64| -> u64 {
        let value = options.get(name).and_then(|v| v.parse::<f64>().ok()).unwrap_or(default);
        (value * 1e6) as u64
    };
    // Working values, not proposals for <TBD-5>, <TBD-7>, <TBD-31> and
    // <TBD-32>.
    let config = Config {
        silence_limit: seconds("--silence-seconds", 10.0),
        front_end_silence: seconds("--front-end-silence-seconds", 10.0),
        beat_period: seconds("--beat-seconds", 2.0),
        retries: options.get("--retries").and_then(|v| v.parse().ok()).unwrap_or(2),
        serial: 0,
        incarnation: 0,
        registry: Vec::new(),
    };
    // R1.6 criterion 18: two heartbeats fit into the silence limit, so
    // that one late heartbeat is not a lost peer.
    let too_rare = |limit: u64| limit > 0 && (config.beat_period == 0 || config.beat_period > limit / 2);
    if too_rare(config.silence_limit) || too_rare(config.front_end_silence) {
        eprintln!(
            "dp-coordinator: --beat-seconds with --silence-seconds and --front-end-silence-seconds: the heartbeat period must be positive and at most half of each silence limit"
        );
        return ExitCode::from(2);
    }
    let Some(address) = options.get("--listen") else {
        eprintln!("{USAGE}");
        return ExitCode::from(2);
    };
    let started = OsEnv::new("dp-coordinator").and_then(|mut env| {
        let bound = env.listen(address)?;
        let trace = match options.get("--trace") {
            Some(path) => TraceWriter::to_file(&mut env, "coordinator", path.into(), Retention::Complete)?,
            // On by default: the most recent steps, in memory (D-11).
            None => TraceWriter::in_memory("coordinator", 1000),
        };
        let registry = match options.get("--registry") {
            Some(path) => {
                let bytes = env.read_file(path.as_ref()).map_err(|e| std::io::Error::new(e.kind(), format!("{path}: {e}")))?;
                let read = SignedRegistry::parse(&bytes, dp_formats::limits::WORKER_REGISTRY);
                Some(read.map_err(|e| std::io::Error::other(format!("{path}: {e}")))?)
            }
            None => None,
        };
        let operator = Operator {
            signing: key(&options, "--operator-key")?,
            command: key(&options, "--command-key")?,
            registry,
        };
        // With a state file the registry, the revocations, the last serial
        // number and the incarnation outlive a restart.
        let state_file = options.get("--state").map(std::path::PathBuf::from);
        Ok((Shell::with_state(env, config, trace, operator, state_file)?, bound))
    });
    let (mut shell, bound) = match started {
        Ok(started) => started,
        Err(e) => {
            eprintln!("dp-coordinator: {address}: {e}");
            return ExitCode::from(2);
        }
    };
    if options.contains_key("--first-message-seconds") {
        shell.set_first_message_wait(seconds("--first-message-seconds", 30.0));
    }
    eprintln!("dp-coordinator: listening on {bound}");
    // For tests and scripts: a Coordinator whose parent process is gone
    // stops, so an aborted test leaves nothing running.
    let with_parent = options.get("--with-parent").is_some_and(|v| v == "yes");
    loop {
        if with_parent && std::os::unix::process::parent_id() == 1 {
            return ExitCode::SUCCESS;
        }
        if let Err(e) = shell.turn(Duration::from_millis(50)) {
            eprintln!("dp-coordinator: {e}");
            return ExitCode::from(1);
        }
    }
}
