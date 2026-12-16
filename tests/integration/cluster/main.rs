//! End-to-end tests of the first distributed slice: a Coordinator, Workers
//! and `dp-frontend prove` on one machine, with real provers.
//!
//! They need the development shell (`DP_WHY3FIND`, `DP_LOCK`,
//! `DP_CREUSOT_HOME`, the pinned provers on PATH) and the workspace
//! executables (`cargo build --workspace`). Without them the tests pass with
//! a notice.

use std::{
    cell::RefCell,
    collections::BTreeMap,
    fs,
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Child, Command, Output, Stdio},
    thread,
    time::Duration,
};

use dp_coordinator::shell::{Operator, Shell, VerifyingKey};
use dp_formats::cluster::Message;
use dp_shell::{
    env::{Env as EnvTrait, NetEvent, OsEnv, Peer},
    trace::TraceWriter,
};

const ARITH: &str = r#"module Arith
  use int.Int

  goal Easy: forall x y: int. x + y = y + x

  goal Split: (forall x: int. x * 0 = 0) /\ (forall a b: int. a < b -> a + 1 <= b)

  goal Wrong: forall x: int. x * x > x
end
"#;

/// The Front_End of this build.
fn frontend() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/debug/dp-frontend")
}

#[derive(Clone)]
struct Env {
    why3find: PathBuf,
    lock: PathBuf,
    why3_conf: PathBuf,
    bin: PathBuf,
    /// The PATH of the programs that a test starts.
    path: String,
}

fn env() -> Option<Env> {
    let var = |name: &str| std::env::var_os(name).map(PathBuf::from);
    let bin = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/debug");
    match (var("DP_WHY3FIND"), var("DP_LOCK"), var("DP_CREUSOT_HOME")) {
        (Some(why3find), Some(lock), Some(home))
            if ["dp-coordinator", "dp-operator"].iter().all(|p| bin.join(p).exists())
                && bin.join("dp-worker").exists() && frontend().exists() =>
        {
            Some(Env { why3find, lock, why3_conf: home.join("creusot_why3.conf"), bin, path: std::env::var("PATH").unwrap() })
        }
        _ => {
            // In CI a skipped test would be a check that checked nothing.
            assert!(
                std::env::var_os("DP_REQUIRE_TOOLS").is_none(),
                "development shell or workspace executables missing"
            );
            eprintln!("development shell or workspace executables missing: cluster test skipped");
            None
        }
    }
}

/// Processes that are killed when the test ends.
struct Guard(Vec<Child>);

impl Drop for Guard {
    fn drop(&mut self) {
        for child in &mut self.0 {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn free_port() -> u16 {
    TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port()
}

fn wait_for_port(port: u16) {
    for _ in 0..200 {
        if TcpStream::connect(("127.0.0.1", port)).is_ok() {
            return;
        }
        thread::sleep(Duration::from_millis(25));
    }
    panic!("nothing listens on port {port}");
}

fn run(program: &Path, args: &[&str]) -> String {
    let out = Command::new(program).args(args).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

struct Setup {
    dir: PathBuf,
    /// Verification keys of the operator signing key (`operator.key`) and
    /// of the operator command key (`command.key`).
    operator_key: String,
    command_key: String,
    /// Verification keys of the Workers `w1` and `w2`.
    worker_keys: Vec<String>,
    /// Where every component writes its event trace, and how many times each
    /// has started.
    traces: PathBuf,
    starts: RefCell<BTreeMap<String, usize>>,
}

impl Setup {
    /// The trace file of the next start of a component (R1.5 criterion 10).
    fn trace(&self, component: &str) -> PathBuf {
        let mut starts = self.starts.borrow_mut();
        let start = starts.entry(component.to_string()).or_default();
        *start += 1;
        fs::create_dir_all(&self.traces).unwrap();
        self.traces.join(format!("{component}.{start}.trace"))
    }

    /// Where a component writes what it has to say, next to its traces.
    fn messages(&self, component: &str) -> fs::File {
        fs::OpenOptions::new().create(true).append(true).open(self.traces.join(format!("{component}.messages"))).unwrap()
    }

    /// `ci/trace-validation` checks only the records of this run's traces,
    /// for the reason given.
    fn unmodelled(&self, why: &str) {
        fs::create_dir_all(&self.traces).unwrap();
        fs::write(self.traces.join("unmodelled"), format!("{why}\n")).unwrap();
    }

    /// Another project of the same users: its Goals, its provers and the
    /// reference time limit of a prover call.
    fn project(&self, theory: &str, provers: &[&str], seconds: f64) {
        self.project_with_fast_pass(theory, provers, 0.0, seconds);
    }

    /// The same with a first sequential pass, in which a call has the limit
    /// `fast`. why3find makes that pass only with two provers or more.
    fn project_with_fast_pass(&self, theory: &str, provers: &[&str], fast: f64, seconds: f64) {
        fs::write(self.dir.join("arith.mlw"), theory).unwrap();
        let provers: Vec<String> = provers.iter().map(|p| format!("{p:?}")).collect();
        let config = format!(
            r#"{{ "fast": {fast:.1}, "time": {seconds:.1}, "depth": 1, "packages": [], "provers": [ {} ], "tactics": [], "drivers": [], "warnoff": [] }}"#,
            provers.join(", ")
        );
        fs::write(self.dir.join("why3find.json"), config).unwrap();
    }

    /// A project configuration with the profile of a reference machine, as
    /// Creusot's projects have one.
    fn reference_profile(&self) -> String {
        let profile = r#"{ "profile": [
            { "prover": "z3@", "size": 33, "time": 0.793 }, { "prover": "alt-ergo@", "size": 17, "time": 0.58 } ] }"#;
        fs::write(self.dir.join("reference.json"), profile).unwrap();
        self.file("reference.json")
    }

    fn file(&self, name: &str) -> String {
        self.dir.join(name).display().to_string()
    }

    /// Keeps the project of an honest Session for `ci/replay`.
    fn keep_session(&self, lock: &Path) {
        let Some(kept) = std::env::var_os("DP_SESSIONS") else { return };
        let to = Path::new(&kept).join(self.traces.file_name().unwrap());
        for (path, bytes) in tree(&self.dir) {
            // Not the keys, the traces and the runs of a stand-in.
            if path.extension().is_some_and(|x| x == "key" || x == "trace" || x == "log") {
                continue;
            }
            fs::create_dir_all(to.join(&path).parent().unwrap()).unwrap();
            fs::write(to.join(&path), bytes).unwrap();
        }
        fs::write(to.join("lock.toml"), fs::read(lock).unwrap()).unwrap();
    }
}

/// Every file below a directory, by its path in it.
fn tree(dir: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    fn walk(root: &Path, dir: &Path, out: &mut BTreeMap<PathBuf, Vec<u8>>) {
        for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
            let path = entry.path();
            if path.is_dir() {
                walk(root, &path, out);
            } else {
                out.insert(path.strip_prefix(root).unwrap().to_path_buf(), fs::read(&path).unwrap());
            }
        }
    }
    let mut out = BTreeMap::new();
    walk(dir, dir, &mut out);
    out
}

/// A project whose prover calls all go to the Cluster: with no fast pass
/// configured, why3find starts with the reference-time parallel pass.
fn setup(e: &Env, name: &str) -> Setup {
    let dir = std::env::temp_dir().join(format!("dp-cluster-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("arith.mlw"), ARITH).unwrap();
    fs::write(
        dir.join("why3find.json"),
        r#"{ "fast": 0.0, "time": 1.0, "depth": 4, "packages": [], "provers": [ "alt-ergo", "z3" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    let key = |file: &str| dir.join(file).display().to_string();
    let keygen = |file: &str| run(&e.bin.join("dp-operator"), &["keygen", &key(file)]);
    let (operator_key, command_key) = (keygen("operator.key"), keygen("command.key"));
    let worker_keys = ["w1", "w2"]
        .iter()
        .map(|w| run(&e.bin.join("dp-worker"), &["keygen", &key(&format!("{w}.key"))]))
        .collect();
    // `ci/trace-validation` reads the traces of every test.
    let traces = std::env::var_os("DP_TRACES").map_or(dir.join("traces"), |kept| Path::new(&kept).join(name));
    let _ = fs::remove_dir_all(&traces);
    Setup { dir, operator_key, command_key, worker_keys, traces, starts: RefCell::default() }
}

fn sign_registry(e: &Env, s: &Setup, workers: &[(&str, &str)]) {
    let entries: Vec<String> = workers.iter().map(|(id, key)| format!("{id}={key}")).collect();
    let mut args = vec!["sign-registry".to_string(), s.dir.join("operator.key").display().to_string(), "1".to_string()];
    args.extend(entries);
    let out = Command::new(e.bin.join("dp-operator")).args(&args).output().unwrap();
    assert!(out.status.success());
    fs::write(s.dir.join("registry"), out.stdout).unwrap();
}

/// Starts a Coordinator with the registry that the operator signed, and
/// waits until it listens.
fn start_coordinator(e: &Env, s: &Setup, port: u16) -> Guard {
    start_coordinator_with(e, s, port, &[])
}

fn start_coordinator_with(e: &Env, s: &Setup, port: u16, more: &[&str]) -> Guard {
    let coordinator = Command::new(e.bin.join("dp-coordinator"))
        .args(["--listen", &format!("127.0.0.1:{port}"), "--with-parent", "yes"])
        .args(["--operator-key", &s.operator_key, "--command-key", &s.command_key])
        .arg("--registry")
        .arg(s.dir.join("registry"))
        .arg("--trace")
        .arg(s.trace("coordinator"))
        .args(more)
        .env("PATH", &e.path)
        .stdout(Stdio::null())
        .stderr(s.messages("coordinator"))
        .spawn()
        .unwrap();
    let guard = Guard(vec![coordinator]);
    wait_for_port(port);
    guard
}

/// Starts the Workers `w1` and `w2` and waits until both have connected.
fn start_workers(e: &Env, s: &Setup, port: u16) -> Guard {
    start_workers_with(e, s, port, false).0
}

/// With `calibrate`, each Worker first runs why3find's Calibration. Returns
/// the Workers and the lines in which they state their offers.
fn start_workers_with(e: &Env, s: &Setup, port: u16, calibrate: bool) -> (Guard, Vec<String>) {
    let why3find = e.why3find.display().to_string();
    let profile = s.reference_profile();
    let more: &[&str] = if calibrate { &["--why3find", &why3find, "--profile", &profile] } else { &[] };
    let mut workers = Vec::new();
    let mut lines = Vec::new();
    for w in ["w1", "w2"] {
        let (child, line) = start_worker(e, s, port, w, more, &[]);
        lines.push(line);
        workers.push(child);
    }
    // The Coordinator reads the Workers' first messages a moment later.
    thread::sleep(Duration::from_millis(500));
    (Guard(workers), lines)
}

/// Starts one Worker, with more options and variables, and waits until it
/// says that it has connected. Returns the line in which it states its offer.
fn start_worker(e: &Env, s: &Setup, port: u16, w: &str, more: &[&str], vars: &[(&str, &str)]) -> (Child, String) {
    use std::io::{BufRead, BufReader};
    let mut child = Command::new(e.bin.join("dp-worker"))
        .arg("run")
        .args(more)
        .args(["--coordinator", &format!("127.0.0.1:{port}"), "--id", w, "--with-parent", "yes"])
        .args(["--reconnect-seconds", "0.2"])
        .arg("--key")
        .arg(s.dir.join(format!("{w}.key")))
        .arg("--why3-conf")
        .arg(&e.why3_conf)
        .arg("--lock")
        .arg(&e.lock)
        .arg("--trace")
        .arg(s.trace(&format!("worker-{w}")))
        .env("WHY3CONFIG", &e.why3_conf)
        .env("PATH", &e.path)
        .envs(vars.iter().copied())
        .stdout(Stdio::piped())
        .stderr(s.messages(w))
        .spawn()
        .unwrap();
    // The pipe stays open: a Worker says a line for each connection.
    let mut out = BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    out.read_line(&mut line).unwrap();
    assert!(line.contains("connected"), "{line:?} {}", fs::read_to_string(s.traces.join(format!("{w}.messages"))).unwrap());
    thread::spawn(move || std::io::copy(&mut out, &mut std::io::sink()));
    (child, line)
}

fn prove(e: &Env, s: &Setup, port: u16) -> Output {
    prove_with_seeds(e, s, port, 1)
}

fn prove_with_seeds(e: &Env, s: &Setup, port: u16, seeds: u32) -> Output {
    prove_command(e, s, port).env("DP_PORTFOLIO_SEEDS", seeds.to_string()).output().unwrap()
}

/// A Session on the Cluster at this port.
fn prove_command(e: &Env, s: &Setup, port: u16) -> Command {
    let mut command = Command::new(frontend());
    command
        .args(["prove", "--no-autodetect", "--no-autoload", "-f", "arith.mlw"])
        .current_dir(&s.dir)
        .env("PATH", &e.path)
        .env("WHY3CONFIG", &e.why3_conf)
        .env("DP_WHY3FIND", &e.why3find)
        .env("DP_LOCK", &e.lock)
        .env("DP_CLUSTER", format!("tcp://127.0.0.1:{port}"))
        .env("DP_REGISTRY", s.dir.join("registry"))
        .env("DP_OPERATOR_KEY", &s.operator_key)
        .env("DP_JOB_MARGIN_SECONDS", "1")
        .env("DP_TRACE", s.trace("front-end"))
        .env("DP_TRACE_RETENTION", "complete")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    command
}

/// The labels of the Goals in the proof file, in its order.
fn labels(s: &Setup) -> Vec<String> {
    entries(s).into_iter().map(|entry| entry.label).collect()
}

fn entries(s: &Setup) -> Vec<dp_formats::proofjson::DpEntry> {
    let member = |line: &str| {
        dp_formats::proofjson::DpEntry::from_member(line.split('"').nth(3).unwrap(), 1 << 20).unwrap()
    };
    proofs(s).lines().filter(|l| l.contains("\"dp\"")).map(member).collect()
}

/// The summary line says that the Session has `verdicts` proof-labelled
/// Verdicts, that every proof came from a Worker's Result, and that none
/// came from the Result_Cache. Two provers may both prove a Goal before
/// the cancellation of the slower one arrives, so there can be more proofs
/// from Workers than Verdicts.
fn all_from_workers(stderr: &str, verdicts: u64) -> bool {
    let Some(line) = stderr.lines().find(|l| l.contains("proved-standalone Verdicts (")) else { return false };
    let number = |before: &str| -> Option<u64> {
        let end = line.find(before)?;
        line[..end].trim_end().rsplit(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
    };
    let proved_runs: Option<u64> = line
        .split("prover results: ")
        .nth(1)
        .and_then(|results| results.split(", ").find(|p| p.ends_with("proved-standalone")))
        .and_then(|p| p.split(' ').next())
        .and_then(|n| n.parse().ok());
    number(" proved-standalone Verdicts (") == Some(verdicts)
        && number(" Result_Cache hits") == Some(0)
        && number(" from Workers") >= Some(verdicts)
        && number(" from Workers") == proved_runs
}

fn proofs(s: &Setup) -> String {
    fs::read_to_string(s.dir.join("why3find.proofs/arith.json")).unwrap_or_default()
}

#[test]
fn workers_prove_what_the_provers_prove() {
    let Some(e) = env() else { return };
    let s = setup(&e, "honest");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    thread::sleep(Duration::from_millis(300));
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("Theory arith.Arith: ✘ (2/3)"), "{stderr}");
    assert!(stderr.contains("Goal Arith.Wrong"), "{stderr}");
    // every proof came from a Worker's signed Result
    assert!(all_from_workers(&stderr, 2), "{stderr}");
    assert!(!stderr.contains("discarded"), "{stderr}");
    let proofs = proofs(&s);
    // Easy and Split are proved, Wrong is not.
    assert_eq!(proofs.matches("\"prover\"").count(), 2, "{proofs}");
    assert_eq!(proofs.matches("\"dp\"").count(), 3, "{proofs}");
    s.keep_session(&e.lock);
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R5.2: on a Cluster the certificate is produced by a Worker and checked
/// by the Front_End; no solver is an Unpatched_Solver for this Front_End,
/// so every proof needs one.
#[test]
fn workers_produce_certificates_that_the_front_end_checks() {
    use dp_formats::proofjson::DpEntry;
    let Some(e) = env() else { return };
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        return;
    }
    let s = setup(&e, "certifying");
    fs::write(
        s.dir.join("why3find.json"),
        r#"{ "fast": 0.0, "time": 1.0, "depth": 4, "packages": [], "provers": [ "alt-ergo", "cvc5" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    fs::write(s.dir.join("dp.toml"), "[certification]\nenabled = true\n").unwrap();
    // The Front_End's Lock_File has the solvers pinned, but none as an
    // Unpatched_Solver. The Workers keep theirs.
    let lock = fs::read_to_string(&e.lock).unwrap().replace("unpatched-solver", "sharing-solver");
    let lock_path = s.dir.join("front-end-lock.toml");
    fs::write(&lock_path, lock).unwrap();
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let out = prove_command(&Env { lock: lock_path.clone(), ..e.clone() }, &s, port)
        .env("DP_JOB_MARGIN_SECONDS", "5")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("0 proved-standalone Verdicts"), "{stderr}");
    assert!(stderr.contains("2 certified Verdicts"), "{stderr}");
    assert!(stderr.contains("from Workers") && !stderr.contains("produced here"), "{stderr}");
    for line in proofs(&s).lines().filter(|l| l.contains("\"dp\"")) {
        let entry = DpEntry::from_member(line.split('"').nth(3).unwrap(), 1 << 20).unwrap();
        assert!(entry.label == "certified" || entry.label == "unknown", "{}", entry.label);
        assert_eq!(entry.certificate.is_some(), entry.label == "certified");
    }
    s.keep_session(&lock_path);
    fs::remove_dir_all(&s.dir).unwrap();
}

#[path = "../fast_pass/budget.rs"]
mod budget;
mod calibration;
mod cancel;
#[path = "../fast_pass/certify_all.rs"]
mod certify_all;
mod cluster_off;
mod config;
mod deadline;
#[path = "../fast_pass/easy_goals.rs"]
mod easy_goals;
mod fallback;
mod faults;
mod operator;
mod peer;
mod race;
#[path = "../config/solver_configurations.rs"]
mod solver_configurations;
mod stored;
mod stub;
mod submission;
