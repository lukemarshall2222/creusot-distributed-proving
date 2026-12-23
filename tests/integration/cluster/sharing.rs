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
        .env("DP_LEMMA_POOL", format!("tcp://{pool_address}"))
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
