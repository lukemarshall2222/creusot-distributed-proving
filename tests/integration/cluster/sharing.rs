//! Within-goal sharing on a real Cluster (R3.1): a Lemma_Pool process, two
//! Workers that run the Sharing_Solvers on the Jobs of a Goal, and a
//! Front_End that resolves what the Results imported and certifies them.
//!
//! Beside the development shell this needs the directory of the
//! Sharing_Solvers (`DP_SHARING_SOLVERS`, with the patched `cvc5` under
//! its program name) and the checker (`DP_ETHOS`, `DP_CPC_SIGNATURE`).

use super::*;

/// A Goal that takes a solver some conflicts: five pigeons do not fit into
/// four holes.
const PIGEONS: &str = r#"module Arith
  use int.Int

  goal Easy: forall x y: int. x + y = y + x

  goal Pigeons: forall p11 p12 p13 p14 p21 p22 p23 p24 p31 p32 p33 p34 p41 p42 p43 p44 p51 p52 p53 p54: bool.
    not ((p11 \/ p12 \/ p13 \/ p14) /\ (p21 \/ p22 \/ p23 \/ p24) /\ (p31 \/ p32 \/ p33 \/ p34) /\ (p41 \/ p42 \/ p43 \/ p44) /\ (p51 \/ p52 \/ p53 \/ p54) /\
      not (p11 /\ p21) /\ not (p11 /\ p31) /\ not (p11 /\ p41) /\ not (p11 /\ p51) /\ not (p21 /\ p31) /\ not (p21 /\ p41) /\ not (p21 /\ p51) /\ not (p31 /\ p41) /\ not (p31 /\ p51) /\ not (p41 /\ p51) /\
      not (p12 /\ p22) /\ not (p12 /\ p32) /\ not (p12 /\ p42) /\ not (p12 /\ p52) /\ not (p22 /\ p32) /\ not (p22 /\ p42) /\ not (p22 /\ p52) /\ not (p32 /\ p42) /\ not (p32 /\ p52) /\ not (p42 /\ p52) /\
      not (p13 /\ p23) /\ not (p13 /\ p33) /\ not (p13 /\ p43) /\ not (p13 /\ p53) /\ not (p23 /\ p33) /\ not (p23 /\ p43) /\ not (p23 /\ p53) /\ not (p33 /\ p43) /\ not (p33 /\ p53) /\ not (p43 /\ p53) /\
      not (p14 /\ p24) /\ not (p14 /\ p34) /\ not (p14 /\ p44) /\ not (p14 /\ p54) /\ not (p24 /\ p34) /\ not (p24 /\ p44) /\ not (p24 /\ p54) /\ not (p34 /\ p44) /\ not (p34 /\ p54) /\ not (p44 /\ p54))

  goal Wrong: forall x: int. x * x > x
end
"#;

/// Starts a Lemma_Pool and waits until it listens.
fn start_pool(e: &Env, s: &Setup, port: u16) -> Guard {
    let pool = Command::new(e.bin.join("dp-pool"))
        .args(["--listen", &format!("127.0.0.1:{port}"), "--with-parent", "yes"])
        .arg("--trace")
        .arg(s.trace("pool"))
        .stdout(Stdio::null())
        .stderr(s.messages("pool"))
        .spawn()
        .unwrap();
    let guard = Guard(vec![pool]);
    wait_for_port(port);
    guard
}

#[test]
fn the_jobs_of_a_goal_share_through_the_lemma_pool() {
    use dp_formats::proofjson::DpEntry;
    let Some(e) = env() else { return };
    let var = |name: &str| std::env::var(name).ok();
    let (Some(solvers), Some(_), Some(_), true) =
        (var("DP_SHARING_SOLVERS"), var("DP_ETHOS"), var("DP_CPC_SIGNATURE"), e.bin.join("dp-pool").exists())
    else {
        assert!(var("DP_REQUIRE_TOOLS").is_none(), "DP_SHARING_SOLVERS, DP_ETHOS, DP_CPC_SIGNATURE or dp-pool is missing");
        eprintln!("the Sharing_Solvers, the checker or dp-pool are missing: sharing test skipped");
        return;
    };
    let s = setup(&e, "sharing");
    s.unmodelled("within-goal sharing: the Lemma_Pool and its messages are not in Coordinator.tla");
    fs::write(s.dir.join("arith.mlw"), PIGEONS).unwrap();
    fs::write(
        s.dir.join("why3find.json"),
        r#"{ "fast": 0.0, "time": 5.0, "depth": 1, "packages": [], "provers": [ "cvc5" ], "tactics": [], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    fs::write(s.dir.join("dp.toml"), "[certification]\nenabled = true\n[sharing]\nwithin_goal = true\n").unwrap();
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let (port, pool_port) = (free_port(), free_port());
    let _pool = start_pool(&e, &s, pool_port);
    let _guard = start_coordinator(&e, &s, port);
    let pool_address = format!("127.0.0.1:{pool_port}");
    let more = ["--pool", pool_address.as_str(), "--operator-key", s.operator_key.as_str(), "--sharing-solvers", solvers.as_str()];
    let mut workers = Vec::new();
    for w in ["w1", "w2"] {
        workers.push(start_worker(&e, &s, port, w, &more, &[]).0);
    }
    let _workers = Guard(workers);
    thread::sleep(Duration::from_millis(500));
    // Two Jobs for each Goal, on the same print: they may exchange.
    let out = prove_command(&e, &s, port)
        .env("DP_PORTFOLIO_SEEDS", "2")
        .env("DP_LEMMA_POOL", pool_address.as_str())
        .env("DP_JOB_MARGIN_SECONDS", "5")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("Goal Arith.Wrong"), "{stderr}");
    // A Job with the import mark has a Lemma_Dependent_Result (R3.1
    // criterion 5): no proof of this Session is proved-standalone.
    assert!(stderr.contains("0 proved-standalone Verdicts"), "{stderr}");
    assert!(stderr.contains("2 certified Verdicts"), "{stderr}");
    let mut certified = 0;
    for line in proofs(&s).lines().filter(|l| l.contains("\"dp\"")) {
        let entry = DpEntry::from_member(line.split('"').nth(3).unwrap(), 1 << 20).unwrap();
        assert!(entry.label == "certified" || entry.label == "unknown", "{}", entry.label);
        assert_eq!(entry.certificate.is_some(), entry.label == "certified");
        // R2.3 criterion 3: the import list is written with its hash.
        assert_eq!(entry.imports_hash, dp_formats::hash::imports_hash(&entry.imports));
        // The proof is of a Job that ran the Sharing_Solver.
        if entry.label == "certified" {
            let patched = dp_formats::hash::sha256(&fs::read(Path::new(&solvers).join("cvc5")).unwrap());
            assert_eq!(entry.replay[0].binary_hash, patched, "the Job did not run the Sharing_Solver");
        }
        certified += usize::from(entry.label == "certified");
    }
    assert_eq!(certified, 2);
    // The Lemma_Pool heard of the Jobs: the Workers registered them.
    // And it stored Lemmas that the solvers of the pigeonhole Goal
    // exported, each signed by its Worker.
    let pool_trace = String::from_utf8_lossy(&fs::read(s.traces.join("pool.1.trace")).unwrap_or_default()).into_owned();
    assert!(pool_trace.contains("pool-register") && pool_trace.contains("pool-job-end"), "no Job was registered");
    assert!(pool_trace.contains("pool-lemma"), "no Lemma reached the Lemma_Pool");
    s.keep_session(&e.lock);
    fs::remove_dir_all(&s.dir).unwrap();
}

/// A Goal that cvc5 proves with one instance of the axiom, found by
/// matching `f z` with `f x`.
const ABOVE: &str = r#"module Arith
  use int.Int

  function f int : int

  axiom above: forall z: int. f z > z

  goal Above: forall x: int. x > 3 -> f x > 2
end
"#;

/// Options with which cvc5 does not find that instance: it looks for one
/// by model-based instantiation until its limit. The proof producer runs
/// without them.
const NO_MATCHING: &str = r#"options = ["--no-e-matching", "--no-cbqi", "--no-enum-inst", "--mbqi"]"#;

/// The Lemma_Pool of `tests/sim/injector.rs` between the real programs.
struct InjectorThread {
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    thread: Option<thread::JoinHandle<Injected>>,
}

/// What it injected, which of that a Front_End read, and what it did.
type Injected = (Vec<dp_sim::injector::Injected>, std::collections::BTreeSet<dp_formats::hash::Hash>, BTreeMap<&'static str, u64>);

impl InjectorThread {
    /// Listens as the Lemma_Pool; returns its port.
    fn start(coordinator: String, worker: &str, key: ed25519_dalek::SigningKey, kind: dp_sim::injector::Kind) -> (InjectorThread, u16) {
        use std::sync::atomic::Ordering;
        let mut env = OsEnv::new("dp-injector").unwrap();
        let port = env.listen("127.0.0.1:0").unwrap().port();
        let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let (stopped, worker) = (stop.clone(), worker.to_string());
        let thread = thread::spawn(move || {
            let mut injector = dp_sim::injector::Injector::new(env, &worker, key, &coordinator, 200_000, Box::new(move |_| vec![kind]));
            while !stopped.load(Ordering::SeqCst) {
                injector.turn();
                thread::sleep(Duration::from_millis(1));
            }
            (injector.injected, injector.read, injector.did)
        });
        (InjectorThread { stop, thread: Some(thread) }, port)
    }

    fn end(mut self) -> Injected {
        self.stop.store(true, std::sync::atomic::Ordering::SeqCst);
        self.thread.take().unwrap().join().expect("the injector")
    }
}

impl Drop for InjectorThread {
    fn drop(&mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::SeqCst);
    }
}

/// R5.1 criteria 1 to 3 and R5.2 in a whole Session, with the real tools:
/// the Job of a Goal runs the Sharing_Solver on the print that the proof
/// producer also gets, with options that keep it from its proof, and is
/// sent the Lemma `false` with the default Dependency_Set by a registered
/// Worker. For a Goal that is a theorem that Lemma is true (the Assertions
/// with the negated goal have no model). The solver answers at once, the
/// Result lists the Lemma, and the Front_End certifies it the long way:
/// the target proof of the extended problem assumes the Lemma, so the
/// Session asks for a Lemma proof after it (R5.1 criterion 2), composes
/// the two (R5.2), and the pinned Ethos accepts the certificate for the
/// print.
// P-ID: P5.1.7, P5.2.12
#[test]
fn a_lemma_that_the_target_proof_assumes_gets_a_lemma_proof_in_the_session() {
    use dp_formats::proofjson::DpEntry;
    use dp_sim::injector::Kind;
    let Some(e) = env() else { return };
    let var = |name: &str| std::env::var(name).ok();
    let (Some(solvers), Some(_), Some(_)) = (var("DP_SHARING_SOLVERS"), var("DP_ETHOS"), var("DP_CPC_SIGNATURE")) else {
        assert!(var("DP_REQUIRE_TOOLS").is_none(), "DP_SHARING_SOLVERS, DP_ETHOS or DP_CPC_SIGNATURE is missing");
        eprintln!("the Sharing_Solvers or the checker are missing: sharing test skipped");
        return;
    };
    let s = setup(&e, "sharing-lemma-proof");
    s.unmodelled("within-goal sharing: the Lemma_Pool and its messages are not in Coordinator.tla");
    fs::write(s.dir.join("arith.mlw"), ABOVE).unwrap();
    fs::write(
        s.dir.join("why3find.json"),
        r#"{ "fast": 0.0, "time": 20.0, "depth": 1, "packages": [], "provers": [ "cvc5" ], "tactics": [], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    // The Job runs on the print of the proof producer: a Lemma of it has
    // names in the certifying print.
    let pipeline = format!("pipeline = {:?}\n{NO_MATCHING}\n", dp_cert::pipeline());
    fs::write(
        s.dir.join("dp.toml"),
        format!(
            "[certification]\nenabled = true\n[sharing]\nwithin_goal = true\n[portfolio]\nuse = \"p\"\n{}{}",
            solver_configurations::entry("on-the-certifying-print", "cvc5", &pipeline),
            solver_configurations::declared("p", &["on-the-certifying-print"]),
        ),
    )
    .unwrap();
    // A third registered Worker, whose key is in the hands of the test.
    let key = ed25519_dalek::SigningKey::from_bytes(&[0x33; 32]);
    let public = dp_formats::hash::Hash(key.verifying_key().to_bytes()).to_hex();
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1]), ("w3", &public)]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let (injector, pool_port) = InjectorThread::start(format!("127.0.0.1:{port}"), "w3", key, Kind::False);
    let pool_address = format!("127.0.0.1:{pool_port}");
    let more = ["--pool", pool_address.as_str(), "--operator-key", s.operator_key.as_str(), "--sharing-solvers", solvers.as_str()];
    let mut workers = Vec::new();
    for w in ["w1", "w2"] {
        workers.push(start_worker(&e, &s, port, w, &more, &[]).0);
    }
    let _workers = Guard(workers);
    thread::sleep(Duration::from_millis(500));
    let out = prove_command(&e, &s, port)
        .env("DP_LEMMA_POOL", pool_address.as_str())
        .env("DP_JOB_MARGIN_SECONDS", "5")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let (injected, read, did) = injector.end();
    let said = |w: &str| fs::read_to_string(s.traces.join(format!("{w}.messages"))).unwrap_or_default();
    let context = format!("{stderr}\nthe injector: {did:?}\nw1: {}\nw2: {}", said("w1"), said("w2"));
    assert_eq!(out.status.code(), Some(0), "{context}");
    // The Lemma reached the Job in time, and its Result listed it.
    assert_eq!(injected.len(), 1, "{context}");
    assert!(read.contains(&injected[0].id), "no Result listed the injected Lemma: {context}");
    assert!(stderr.contains("1 certified Verdicts"), "{context}");
    assert!(stderr.contains("1 with Lemma proofs"), "the certificate has no Lemma proof: {context}");
    let entries: Vec<DpEntry> = proofs(&s)
        .lines()
        .filter(|l| l.contains("\"dp\""))
        .map(|line| DpEntry::from_member(line.split('"').nth(3).unwrap(), 1 << 20).unwrap())
        .collect();
    assert_eq!(entries.len(), 1, "{context}");
    assert_eq!(entries[0].label, "certified");
    assert_eq!(entries[0].imports, [injected[0].id], "{context}");
    // The stored certificate has the refutation of the Lemma problem under
    // a scope step, and the record of the Lemma beside it (R3.2 criterion
    // 10).
    let content = entries[0].certificate.expect("a certificate");
    let certificate = dp_cert::Certificate::load(&s.dir.join(".dp-certs"), content).expect("the Certificate_Store entry");
    let proof = String::from_utf8_lossy(&certificate.proof).into_owned();
    assert!(proof.contains("(assume-push ") && proof.contains(":rule scope"), "{proof}");
    assert_eq!(certificate.provenance.len(), 1);
    assert_eq!(certificate.provenance[0].0, injected[0].id);
    // The trace of the Session: the proof request for the Lemma comes
    // after the answer to the request for the target proof.
    let trace = String::from_utf8_lossy(&fs::read(s.traces.join("front-end.1.trace")).unwrap_or_default()).into_owned();
    let lemma_request = trace.find("/lemma/").unwrap_or_else(|| panic!("no Lemma proof request in the trace: {context}"));
    let target_request = trace.find("/cert/").expect("a proof request for the target");
    assert!(target_request < lemma_request, "{context}");
    s.keep_session(&e.lock);
    fs::remove_dir_all(&s.dir).unwrap();
}
