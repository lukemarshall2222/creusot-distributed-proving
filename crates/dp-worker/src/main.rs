//! `dp-worker`: runs Solver_Configurations on Jobs and signs its Results
//! (design C6, D-16). Untrusted, except as the TCB_Document lists for
//! proved-standalone Results (NG-7).

use std::{collections::BTreeMap, fs, path::Path, process::ExitCode, time::Duration};

use dp_core::worker;
use dp_formats::{
    cluster::{from_hex, to_hex},
    lockfile::{current_platform, Kind, LockFile},
};
use dp_shell::{
    env::OsEnv,
    store::{read_text, write_secret, OsFiles},
    trace::{Retention, TraceWriter},
};
use dp_worker::shell::{Config, Shell};
use ed25519_dalek::SigningKey;

const USAGE: &str = "usage:
  dp-worker keygen KEY_FILE
      writes a new secret key and prints the verification key
  dp-worker run --coordinator HOST:PORT --id ID --key KEY_FILE --why3-conf FILE --lock FILE
      [--why3find PATH]   runs why3find's Calibration of every prover first
      [--profile WHY3FIND_JSON]   with --why3find: the project configuration
          whose profile the speeds are relative to, the same file for every
          Worker; a prover without an entry is measured against this machine,
          so its Calibration is 1
      [--silence-seconds S] [--beat-seconds S] [--reconnect-seconds S]
      [--pool HOST:PORT --operator-key HEX]   the Lemma_Pool, for Jobs that
          exchange Lemmas, and the operator's verification key: Lemmas are
          admitted only from Workers of a registry that it signed
      [--allow-options \"OPTION ...\"]   solver options that this Worker
          starts a solver with besides the listed ones of its prover
      [--extensions \"PROVER=.EXT ...\"]   the extension of the input file of
          a prover other than Z3, cvc5, CVC4 and Alt-Ergo, whose extensions
          are fixed
      [--sharing-solvers DIR]   the Sharing_Solvers: a Job that exchanges
          Lemmas runs the solver of its prover from DIR, if it is there
      [--trace FILE]   writes every step of the Worker machine to FILE
      [--with-parent yes]   stop when the process that started it is gone";

fn keygen(path: &str) -> Result<(), String> {
    let mut secret = [0u8; 32];
    let mut random = fs::File::open("/dev/urandom").map_err(|e| e.to_string())?;
    std::io::Read::read_exact(&mut random, &mut secret).map_err(|e| e.to_string())?;
    let key = SigningKey::from_bytes(&secret);
    write_secret(Path::new(path), &(to_hex(&secret) + "\n")).map_err(|e| format!("{path}: {e}"))?;
    println!("{}", to_hex(key.verifying_key().as_bytes()));
    Ok(())
}

/// why3find's Calibration of every prover of this host, through the
/// why3find bridge (design decision D-3): a scratch project with one goal
/// keeps `why3find prove --dispatch` open while the requests are answered.
/// `profile` is the reference: the size of why3find's test problem for each
/// prover and the time that it took on the reference machine.
fn calibrate(why3find: &str, provers: &[String], profile: &str) -> Result<BTreeMap<String, u64>, String> {
    use dp_formats::dispatch::{FromWhy3find, ProverResult, ToWhy3find};
    use dp_shell::why3find::{Bridge, Poll};
    let dir = std::env::temp_dir().join(format!("dp-worker-calibration-{}", std::process::id()));
    fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let result = (|| {
        fs::write(dir.join("c.mlw"), "module C\n  use int.Int\n  goal G: forall x y: int. x + y = y + x\nend\n")
            .map_err(|e| e.to_string())?;
        let names: Vec<String> = provers.iter().map(|p| format!("{p:?}")).collect();
        fs::write(
            dir.join("why3find.json"),
            format!(
                r#"{{ "fast": 0.0, "time": 1.0, "depth": 1, "packages": [], "provers": [ {} ], "tactics": [], "drivers": [], "warnoff": [], "profile": {profile} }}"#,
                names.join(", ")
            ),
        )
        .map_err(|e| e.to_string())?;
        let responder = |msg: &FromWhy3find| match msg {
            FromWhy3find::CacheGet { rid, .. } => {
                Some(ToWhy3find::Cache { rid: rid.clone(), result: ProverResult::NoResult })
            }
            FromWhy3find::CacheSet { rid, .. } => Some(ToWhy3find::Stored { rid: rid.clone(), store: false }),
            _ => None,
        };
        let mut bridge = Bridge::start(
            std::path::Path::new(why3find),
            // The provers of the Why3 configuration under its names, as in a
            // Session: a detected prover would have its version in its name,
            // and neither the offers nor the profile would know it.
            &["--no-autodetect".into(), "--no-autoload".into(), "c.mlw".into()],
            &dir,
            dp_formats::limits::DISPATCH,
            Box::new(responder),
        )
        .map_err(|e| e.to_string())?;
        // Wait for the first prover call: from then on requests are served.
        let deadline = std::time::Instant::now() + Duration::from_secs(60);
        loop {
            match bridge.poll(Duration::from_millis(100)).map_err(|e| e.to_string())? {
                Poll::Message(FromWhy3find::Prove { .. }) => break,
                Poll::Message(_) => {}
                Poll::Idle if std::time::Instant::now() < deadline => {}
                Poll::Idle | Poll::Closed => return Err("why3find made no prover call".to_string()),
            }
        }
        let mut velocities = BTreeMap::new();
        for info in bridge.provers().map_err(|e| e.to_string())? {
            let velocity = bridge.calibration(&info.prover).map_err(|e| e.to_string())?;
            velocities.insert(info.prover, velocity.max(1));
        }
        // Closing the pipe ends why3find without a proof file.
        drop(bridge);
        Ok(velocities)
    })();
    let _ = fs::remove_dir_all(&dir);
    result
}

/// The `profile` member of a why3find project configuration, as JSON.
fn profile(config: &str) -> Result<String, String> {
    let config: serde_json::Value = serde_json::from_str(config).map_err(|e| e.to_string())?;
    match config.get("profile") {
        Some(profile @ serde_json::Value::Array(_)) => Ok(profile.to_string()),
        _ => Err("it has no profile: `why3find config --calibrate` writes one".to_string()),
    }
}

fn run(args: &[String]) -> Result<(), String> {
    let mut options = BTreeMap::new();
    for pair in args.chunks(2) {
        match pair {
            [flag, value] if flag.starts_with("--") => options.insert(flag.as_str(), value.clone()),
            _ => return Err(USAGE.into()),
        };
    }
    let get = |name: &str| options.get(name).cloned().ok_or_else(|| USAGE.to_string());
    let read = |path: String| read_text(&mut OsFiles, Path::new(&path)).map_err(|e| format!("{path}: {e}"));
    let secret = from_hex::<32>(&read(get("--key")?)?).ok_or("the key file is not 64 hex digits")?;
    let commands = dp_worker::provers::parse(&read(get("--why3-conf")?)?);
    let lock = LockFile::parse(&read(get("--lock")?)?).map_err(|e| e.to_string())?;
    let platform = current_platform();
    let pinned = lock
        .pins(Kind::UnpatchedSolver, &platform)
        .chain(lock.pins(Kind::SharingSolver, &platform))
        .filter_map(|(tool, hash)| Some((tool.prover.clone()?, hash)))
        .collect();
    // Without why3find a Worker offers every prover at the reference speed.
    let velocities = match options.get("--why3find") {
        Some(why3find) => {
            // The provers as why3find names them in a project configuration.
            let mut names: Vec<String> =
                commands.keys().map(|p| p.split_once('@').map_or(p.as_str(), |(n, _)| n).to_string()).collect();
            names.dedup();
            let reference = match options.get("--profile") {
                Some(path) => profile(&read(path.clone())?).map_err(|e| format!("{path}: {e}"))?,
                None => "[]".to_string(),
            };
            let mut measured = calibrate(why3find, &names, &reference).map_err(|e| format!("Calibration: {e}"))?;
            // Not at the reference speed: without a Calibration there is no
            // Job for the prover (R1.4 criterion 3).
            for prover in commands.keys() {
                measured.entry(prover.clone()).or_insert_with(|| {
                    eprintln!("dp-worker: {prover} has no Calibration and gets no Job");
                    0
                });
            }
            measured
        }
        None => BTreeMap::new(),
    };
    let seconds = |name: &str, default: f64| -> u64 {
        (options.get(name).and_then(|v| v.parse::<f64>().ok()).unwrap_or(default) * 1e6) as u64
    };
    let id = get("--id")?;
    let address = get("--coordinator")?;
    let config = Config {
        id: id.clone(),
        key: SigningKey::from_bytes(&secret),
        address: address.clone(),
        commands,
        velocities,
        pinned,
        // Working values, not proposals for <TBD-5>, <TBD-7> and <TBD-31>.
        machine: worker::Config {
            silence_limit: seconds("--silence-seconds", 10.0),
            beat_period: seconds("--beat-seconds", 2.0),
        },
        reconnect_micros: seconds("--reconnect-seconds", 1.0),
        pool: options.get("--pool").cloned(),
        operator: match options.get("--operator-key") {
            Some(text) => Some(
                from_hex::<32>(text.trim())
                    .and_then(|bytes| ed25519_dalek::VerifyingKey::from_bytes(&bytes).ok())
                    .ok_or("--operator-key is no verification key of 64 hex digits")?,
            ),
            None => None,
        },
        // Working values, not proposals for <TBD-12>, <TBD-41> and <TBD-42>.
        sharing: dp_worker::sharing::WORKING,
        sharing_solvers: options.get("--sharing-solvers").map(std::path::PathBuf::from),
        allowed_options: options.get("--allow-options").map(|v| v.split_whitespace().map(String::from).collect()).unwrap_or_default(),
        extensions: options
            .get("--extensions")
            .map(|v| {
                v.split_whitespace()
                    .map(|pair| match pair.split_once('=') {
                        Some((prover, extension)) if dp_formats::cluster::plain_extension(extension) => {
                            Ok((prover.to_ascii_lowercase(), extension.to_string()))
                        }
                        _ => Err(format!("--extensions: {pair:?} is not PROVER=.EXTENSION with a dot and one to eight letters or digits")),
                    })
                    .collect::<Result<_, _>>()
            })
            .transpose()?
            .unwrap_or_default(),
    };
    if config.pool.is_some() != config.operator.is_some() {
        return Err("--pool and --operator-key go together".to_string());
    }
    let offers: Vec<String> = config
        .commands
        .keys()
        .map(|p| format!("{p} x{:.2}", config.velocities.get(p).copied().unwrap_or(1_000_000) as f64 / 1e6))
        .collect();
    // R1.6 criterion 18: two heartbeats fit into the silence limit.
    let (silence, beat) = (config.machine.silence_limit, config.machine.beat_period);
    if silence > 0 && (beat == 0 || beat > silence / 2) {
        return Err("--beat-seconds with --silence-seconds: the heartbeat period must be positive and at most half of the silence limit".to_string());
    }
    let mut env = OsEnv::new("dp-worker").map_err(|e| e.to_string())?;
    let mut shell = match options.get("--trace") {
        Some(path) => {
            let component = Shell::<OsEnv>::component(&id);
            let trace = TraceWriter::to_file(&mut env, &component, path.into(), Retention::Complete)
                .map_err(|e| format!("{path}: {e}"))?;
            Shell::with_trace(env, config, trace)
        }
        None => Shell::new(env, config),
    };
    let mut announced = 0;
    // For tests and scripts: a Worker whose parent process is gone stops.
    let with_parent = options.get("--with-parent").is_some_and(|v| v == "yes");
    loop {
        if with_parent && std::os::unix::process::parent_id() == 1 {
            return Ok(());
        }
        shell.turn(Duration::from_millis(5)).map_err(|e| e.to_string())?;
        if shell.connections > announced {
            announced = shell.connections;
            println!("dp-worker: {id} connected to {address}, offering {}", offers.join(", "));
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.split_first() {
        Some((cmd, [path])) if cmd == "keygen" => keygen(path),
        Some((cmd, rest)) if cmd == "run" => run(rest),
        _ => Err(USAGE.into()),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("dp-worker: {message}");
            ExitCode::from(2)
        }
    }
}
