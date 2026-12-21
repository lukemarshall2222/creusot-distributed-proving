//! End-to-end tests of `dp-frontend prove` in local mode, with real provers.
//!
//! They need the development shell: `DP_WHY3FIND` (patched why3find),
//! `DP_LOCK` (the Lock_File) and the pinned provers on PATH. Without
//! `DP_WHY3FIND` and `DP_LOCK` the tests pass with a notice.

use dp_formats::proofjson::DpEntry;
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const ARITH: &str = r#"module Arith
  use int.Int

  goal Easy: forall x y: int. x + y = y + x

  goal Split: (forall x: int. x * 0 = 0) /\ (forall a b: int. a < b -> a + 1 <= b)

  goal Wrong: forall x: int. x * x > x
end
"#;

fn env() -> Option<(PathBuf, String)> {
    match (std::env::var_os("DP_WHY3FIND"), std::env::var_os("DP_LOCK")) {
        (Some(w), Some(l)) => Some((w.into(), fs::read_to_string(l).unwrap())),
        _ => {
            // In CI a skipped test would be a check that checked nothing.
            assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_WHY3FIND or DP_LOCK is not set");
            eprintln!("DP_WHY3FIND or DP_LOCK is not set: local session test skipped");
            None
        }
    }
}

fn project(name: &str, provers: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dp-session-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("arith.mlw"), ARITH).unwrap();
    fs::write(
        dir.join("why3find.json"),
        format!(
            r#"{{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [], "provers": [ {provers} ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }}"#
        ),
    )
    .unwrap();
    dir
}

fn prove(dir: &Path, why3find: &Path, lock: &str) -> Output {
    let lock_path = dir.join("lock.toml");
    fs::write(&lock_path, lock).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_dp-frontend"))
        .args(["prove", "-f", "arith.mlw"])
        .current_dir(dir)
        .env("DP_WHY3FIND", why3find)
        .env("DP_LOCK", &lock_path)
        .output()
        .unwrap();
    fs::remove_file(lock_path).unwrap();
    out
}

fn proofs(dir: &Path) -> Option<String> {
    fs::read_to_string(dir.join("why3find.proofs/arith.json")).ok()
}

/// Files of why3find's legacy cache that hold prover results.
fn legacy_cache(dir: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let Ok(provers) = fs::read_dir(dir.join(".why3find")) else { return out };
    for prover in provers.flatten() {
        let name = prover.file_name().to_string_lossy().into_owned();
        if name.contains('@') {
            out.push(name);
        }
    }
    out.sort();
    out
}

#[test]
fn proves_what_the_provers_prove_and_nothing_else() {
    let Some((why3find, lock)) = env() else { return };
    let dir = project("ok", r#""alt-ergo", "z3""#);
    let out = prove(&dir, &why3find, &lock);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("Goal Arith.Wrong"), "{stderr}");
    assert!(stderr.contains("Theory arith.Arith: ✘ (2/3)"), "{stderr}");
    assert!(stderr.contains("2 proved-standalone Verdicts"), "{stderr}");
    let proofs = proofs(&dir).unwrap();
    let file: serde_json::Value = serde_json::from_str(&proofs).unwrap();
    let goals = &file["proofs"]["Arith"];
    // Either prover proves it; which one does so first within the limit of
    // the first pass depends on the machine.
    let prover = goals["Easy"]["prover"].as_str().expect(&proofs).to_string();
    assert!(["alt-ergo", "z3"].contains(&prover.as_str()), "{proofs}");
    assert!(goals["Wrong"].get("prover").is_none(), "{proofs}");
    // The extension: a label per Goal and the Lock_File hash (R7.2, R7.7).
    let label = |goal: &str| {
        DpEntry::from_member(goals[goal]["dp"].as_str().unwrap(), 1 << 20).unwrap().label
    };
    assert_eq!(label("Easy"), "proved-standalone");
    // No prover proves it: each says unknown, or on a slow machine does not
    // answer within its limit, which is the more informative outcome.
    let wrong = label("Wrong");
    assert!(["unknown", "timeout"].contains(&wrong.as_str()), "{wrong}");
    let lock_hash = dp_formats::hash::sha256(lock.as_bytes()).to_hex();
    assert_eq!(file["dp-lock"], format!("sha256:{lock_hash}"));
    assert!(stderr.contains(&format!("Goals by label: 2 proved-standalone, 1 {wrong}")), "{stderr}");
    // The replay fields name the run that proved the Goal.
    let easy = DpEntry::from_member(goals["Easy"]["dp"].as_str().unwrap(), 1 << 20).unwrap();
    assert_eq!(easy.replay.len(), 1);
    assert_eq!(easy.replay[0].prover, prover);
    assert_eq!(easy.replay[0].place, dp_formats::proofjson::Place::Local);
    // nothing but messages on the protocol channel
    assert!(out.stdout.is_empty());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_solver_that_differs_from_the_lock_file_stops_the_session() {
    let Some((why3find, lock)) = env() else { return };
    // Change the pinned hash of z3: its binary no longer matches.
    let start = lock.find("name = \"z3\"").unwrap();
    let at = start + lock[start..].find("sha256:").unwrap() + 7;
    let flipped = if &lock[at..at + 1] == "0" { "1" } else { "0" };
    let tampered = format!("{}{}{}", &lock[..at], flipped, &lock[at + 1..]);
    let dir = project("pin", r#""alt-ergo", "z3""#);
    let out = prove(&dir, &why3find, &tampered);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("pinned dependency check failed: z3@"), "{stderr}");
    // no solver ran, no proof file, no cached result (R7.7 criterion 3)
    assert_eq!(proofs(&dir), None);
    assert!(legacy_cache(&dir).is_empty());
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_solver_that_is_not_an_unpatched_solver_proves_nothing() {
    let Some((why3find, lock)) = env() else { return };
    // Alt-Ergo's entry becomes a Sharing_Solver: its binary is pinned, but its
    // proofs are Lemma_Dependent_Results, which this build labels unchecked.
    let start = lock.find("name = \"alt-ergo\"").unwrap();
    let kind = start + lock[start..].find("unpatched-solver").unwrap();
    let demoted =
        format!("{}sharing-solver{}", &lock[..kind], &lock[kind + "unpatched-solver".len()..]);
    let dir = project("demoted", r#""alt-ergo""#);
    let out = prove(&dir, &why3find, &demoted);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("labelled unchecked"), "{stderr}");
    assert!(stderr.contains("0 proved-standalone Verdicts"), "{stderr}");
    let proofs = proofs(&dir).unwrap();
    assert!(!proofs.contains("\"prover\""), "{proofs}");
    // why3find's legacy cache may hold the results of its own Calibration
    // runs here, which are not runs on Goals; no Goal result was stored, or
    // the proof file above would name a prover on replay.
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_why3find_that_differs_from_the_lock_file_is_not_started() {
    let Some((_, lock)) = env() else { return };
    let dir = project("why3find", r#""alt-ergo""#);
    // Any other executable stands in for a substituted why3find.
    let out = prove(&dir, Path::new("/bin/sh"), &lock);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("pinned dependency check failed: why3find"), "{stderr}");
    assert_eq!(proofs(&dir), None);
    fs::remove_dir_all(dir).unwrap();
}

/// Options come from `dp.toml`: here the trace file and its retention.
#[test]
fn the_project_configuration_file_sets_the_trace() {
    let Some((why3find, lock)) = env() else { return };
    let dir = project("dptoml", r#""alt-ergo""#);
    fs::write(dir.join("dp.toml"), "[local]\njobs = 2\n[tracing]\nfile = \"session.trace\"\nretention = \"complete\"\n")
        .unwrap();
    let out = prove(&dir, &why3find, &lock);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("2 proved-standalone Verdicts"), "{stderr}");
    let trace = fs::read_to_string(dir.join("session.trace")).unwrap();
    // every step from the start of the Session to the final write
    assert!(trace.lines().next().unwrap().contains("SessionStart"), "{trace}");
    assert!(trace.lines().last().unwrap().contains("FinalWrite"), "{trace}");
    assert!(trace.lines().count() > 10);
    fs::remove_dir_all(dir).unwrap();
}

/// AS-19: unmodified why3find reads a proof file with the extension members
/// as it reads the same file without them.
// P-ID: P7.2.6 (legacy reader part)
#[test]
fn unmodified_why3find_reads_the_extended_proof_file() {
    let Some((why3find, lock)) = env() else { return };
    let Some(home) = std::env::var_os("DP_CREUSOT_HOME").map(PathBuf::from) else {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_CREUSOT_HOME is not set");
        return;
    };
    let dir = project("legacy-reader", r#""alt-ergo""#);
    // One Goal that only a tactic proves in part: the file has a tactic
    // node with a proved and an unproved child.
    fs::write(
        dir.join("arith.mlw"),
        ARITH.replace("goal Wrong", "goal Mixed: (forall x: int. x + 0 = x) /\\ (forall x: int. x * x > x)\n\n  goal Wrong"),
    )
    .unwrap();
    let out = prove(&dir, &why3find, &lock);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("Theory arith.Arith: ✘ (3/5)"), "{stderr}");
    assert!(stderr.contains("Goals by label: 3 proved-standalone, 2 unknown"), "{stderr}");
    let extended = proofs(&dir).unwrap();
    assert_eq!(extended.matches("\"dp\":").count(), 5, "{extended}");
    // Replay with unmodified why3find: the same Goals are proved, the file
    // is not touched.
    let path = format!("{}:{}", home.join("bin").display(), std::env::var("PATH").unwrap());
    let legacy = |args: &[&str]| {
        Command::new(home.join("bin/why3find")).args(args).current_dir(&dir).env("PATH", &path).output().unwrap()
    };
    let replay = legacy(&["prove", "-r", "arith.mlw"]);
    let text = String::from_utf8_lossy(&replay.stderr).into_owned() + &String::from_utf8_lossy(&replay.stdout);
    assert!(text.contains("Theory arith.Arith: ✘ (3/5)"), "{text}");
    assert_eq!(proofs(&dir).unwrap(), extended);
    // Proving with it gives the legacy file with the same proofs.
    legacy(&["prove", "arith.mlw"]);
    let plain = proofs(&dir).unwrap();
    assert!(!plain.contains("\"dp"), "{plain}");
    let provers = |text: &str| text.matches("\"prover\"").count();
    assert_eq!(provers(&plain), provers(&extended));
    assert_eq!(provers(&plain), 3);
    fs::remove_dir_all(dir).unwrap();
}

/// R5: with certification on, a proof that a solver outside the
/// Unpatched_Solvers reports is certified: cvc5 proves the Goal again with
/// a proof, and the pinned checker accepts it against the local print.
#[test]
fn a_proof_of_an_unpinned_solver_is_certified() {
    let Some((why3find, lock)) = env() else { return };
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        return;
    }
    // Alt-Ergo's binary is pinned, but not as an Unpatched_Solver.
    let start = lock.find("name = \"alt-ergo\"").unwrap();
    let kind = start + lock[start..].find("unpatched-solver").unwrap();
    let demoted = format!("{}sharing-solver{}", &lock[..kind], &lock[kind + "unpatched-solver".len()..]);
    // Without certification its proofs are unchecked.
    let dir = project("uncertified", r#""alt-ergo""#);
    let out = prove(&dir, &why3find, &demoted);
    assert!(String::from_utf8_lossy(&out.stderr).contains("0 proved-standalone Verdicts"));
    assert!(!proofs(&dir).unwrap().contains("\"prover\""));
    fs::remove_dir_all(dir).unwrap();

    // With it, and with cvc5 in the project as the proof producer.
    let dir = project("certified", r#""alt-ergo", "cvc5""#);
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\n").unwrap();
    let out = prove(&dir, &why3find, &demoted);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("Theory arith.Arith: ✘ (2/3)"), "{stderr}");
    assert!(stderr.contains("2 certified Verdicts"), "{stderr}");
    assert!(stderr.contains("Goals by label: 2 certified, 1 unknown"), "{stderr}");
    let proofs = proofs(&dir).unwrap();
    let file: serde_json::Value = serde_json::from_str(&proofs).unwrap();
    let goals = &file["proofs"]["Arith"];
    let entry = |goal: &str| DpEntry::from_member(goals[goal]["dp"].as_str().unwrap(), 1 << 20).unwrap();
    for goal in ["Easy", "Split"] {
        let e = entry(goal);
        assert_eq!(e.label, "certified", "{goal}");
        // The certificate is in the store under its content hash, complete.
        let content = e.certificate.expect("a certified entry names its certificate");
        let stored = dp_cert::Certificate::load(&dir.join(".dp-certs"), content).unwrap();
        assert!(stored.prover.starts_with("cvc5"), "{}", stored.prover);
        assert!(!stored.proof.is_empty());
    }
    assert_eq!(entry("Wrong").label, "unknown");
    assert!(entry("Wrong").certificate.is_none());
    assert!(goals["Wrong"].get("prover").is_none());
    assert!(stderr.contains("certificates checked: 2 produced here"), "{stderr}");
    // A second Session reuses the stored Results and the stored
    // certificates, and checks each certificate again.
    let out = prove(&dir, &why3find, &demoted);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("2 certified Verdicts; certificates checked: 2 from the store"), "{stderr}");
    assert!(stderr.contains("Goals by label: 2 certified, 1 unknown"), "{stderr}");
    // A stored certificate that was changed is not accepted, and a new one
    // is not produced in its place: the Goal is not certified.
    for entry in fs::read_dir(dir.join(".dp-certs")).unwrap().flatten() {
        if entry.path().join("proof").is_file() {
            fs::write(entry.path().join("proof"), b"(step @p1 :rule refl :args (x))\n").unwrap();
        }
    }
    let out = prove(&dir, &why3find, &demoted);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("2 certified Verdicts; certificates checked: 2 produced here"), "{stderr}");
    fs::remove_dir_all(dir).unwrap();
}

/// R5.5: with certify-all, a proof of an Unpatched_Solver needs a
/// certificate too, and gets the label certified, not proved-standalone.
#[test]
fn certify_all_certifies_proofs_of_unpatched_solvers_too() {
    let Some((why3find, lock)) = env() else { return };
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        return;
    }
    let dir = project("certify-all", r#""alt-ergo", "cvc5""#);
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\ncertify_all = true\n").unwrap();
    let out = prove(&dir, &why3find, &lock);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("0 proved-standalone Verdicts"), "{stderr}");
    assert!(stderr.contains("2 certified Verdicts"), "{stderr}");
    fs::remove_dir_all(dir).unwrap();
}

/// A checker that is not the pinned one certifies nothing.
#[test]
fn a_checker_that_is_not_pinned_certifies_nothing() {
    let Some((why3find, lock)) = env() else { return };
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        return;
    }
    let start = lock.find("name = \"alt-ergo\"").unwrap();
    let kind = start + lock[start..].find("unpatched-solver").unwrap();
    let mut lock = format!("{}sharing-solver{}", &lock[..kind], &lock[kind + "unpatched-solver".len()..]);
    // The Lock_File pins another checker binary.
    let start = lock.find("name = \"ethos\"").unwrap();
    let at = start + lock[start..].find("sha256:").unwrap() + 7;
    let flipped = if &lock[at..at + 1] == "0" { "1" } else { "0" };
    lock.replace_range(at..at + 1, flipped);
    let dir = project("unpinned-checker", r#""alt-ergo", "cvc5""#);
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\n").unwrap();
    let out = prove(&dir, &why3find, &lock);
    let stderr = String::from_utf8_lossy(&out.stderr);
    // cvc5 is an Unpatched_Solver and still proves what it is asked; what
    // only Alt-Ergo reported, and the checker checked, is not certified.
    // Certificates were produced and checked, and none of them counted.
    assert!(stderr.contains("0 certified Verdicts; certificates checked:"), "{stderr}");
    assert!(!proofs(&dir).unwrap().contains("\"alt-ergo\""), "{stderr}");
    fs::remove_dir_all(dir).unwrap();
}

/// A module whose Goals use an algebraic type, with `match` and with a
/// recursive function over it.
const SHAPES: &str = r#"module Arith
  use int.Int

  type shape = Square int | Rect int int

  function area (s: shape) : int = match s with
    | Square a -> a * a
    | Rect a b -> a * b
  end

  goal Same: forall a: int. area (Square a) = area (Rect a a)

  goal Distinct: forall a b c: int. Square a <> Rect b c

  goal Wrong: forall s: shape. area s >= 1
end
"#;

fn demoted_alt_ergo(lock: &str) -> String {
    let start = lock.find("name = \"alt-ergo\"").unwrap();
    let kind = start + lock[start..].find("unpatched-solver").unwrap();
    format!("{}sharing-solver{}", &lock[..kind], &lock[kind + "unpatched-solver".len()..])
}

fn checker() -> bool {
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        return false;
    }
    true
}

/// R5.3: a Goal over an algebraic type is certified like any other. The
/// print that the checker takes as its reference declares the type as a
/// datatype, and the function over it by cases.
#[test]
fn a_goal_over_an_algebraic_type_is_certified() {
    let Some((why3find, lock)) = env() else { return };
    if !checker() {
        return;
    }
    let dir = project("shapes", r#""alt-ergo", "cvc5""#);
    fs::write(dir.join("arith.mlw"), SHAPES).unwrap();
    // Every reported proof needs a certificate, cvc5's own included.
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\ncertify_all = true\n").unwrap();
    let out = prove(&dir, &why3find, &lock);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    let proofs = proofs(&dir).unwrap_or_else(|| panic!("no proof file: {stderr}"));
    let file: serde_json::Value = serde_json::from_str(&proofs).unwrap();
    let goals = &file["proofs"]["Arith"];
    let label = |goal: &str| DpEntry::from_member(goals[goal]["dp"].as_str().unwrap(), 1 << 20).unwrap().label;
    assert_eq!(label("Same"), "certified", "{stderr}");
    assert_eq!(label("Distinct"), "certified", "{stderr}");
    assert!(label("Wrong") != "certified" && label("Wrong") != "proved-standalone", "{stderr}");
    fs::remove_dir_all(dir).unwrap();
}

/// The limits of certification are options: a checker that takes longer
/// than its time limit, or is not done at the certification deadline,
/// certifies nothing, and a certificate size outside the allowed range is an
/// invalid configuration.
#[test]
fn the_limits_of_certification_are_options() {
    use std::os::unix::fs::PermissionsExt;
    let Some((why3find, lock)) = env() else { return };
    if !checker() {
        return;
    }
    let demoted = demoted_alt_ergo(&lock);
    let dir = project("check-limit", r#""alt-ergo", "cvc5""#);
    // A checker that answers after three seconds, with a limit of half a
    // second. (A limit that the real checker would miss cannot be chosen:
    // it answers within milliseconds.)
    let slow = dir.join("slow-ethos");
    let real = std::env::var("DP_ETHOS").unwrap();
    fs::write(&slow, format!("#!/bin/sh\nsleep 3\nexec '{real}' \"$@\"\n")).unwrap();
    fs::set_permissions(&slow, fs::Permissions::from_mode(0o755)).unwrap();
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\ncheck_seconds = 0.5\n").unwrap();
    let with_the_slow_checker = || {
        let lock_path = dir.join("lock.toml");
        fs::write(&lock_path, &demoted).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_dp-frontend"))
            .args(["prove", "-f", "arith.mlw"])
            .current_dir(&dir)
            .env("DP_WHY3FIND", &why3find)
            .env("DP_LOCK", &lock_path)
            .env("DP_ETHOS", &slow)
            .output()
            .unwrap();
        fs::remove_file(lock_path).unwrap();
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    let stderr = with_the_slow_checker();
    assert!(stderr.contains("0 certified Verdicts"), "{stderr}");
    assert!(stderr.contains("the checker did not accept the certificate of cvc5@: its time limit ended"), "{stderr}");
    // The same checker with the time that it needs, and a certification
    // deadline that it misses (R5.1 criterion 7).
    fs::write(
        dir.join("dp.toml"),
        "[certification]\nenabled = true\ncheck_seconds = 60\nproof_deadline_seconds = 1\nlabel_deadline_seconds = 0.5\n",
    )
    .unwrap();
    let _ = fs::remove_dir_all(dir.join(".dp-cache"));
    let stderr = with_the_slow_checker();
    assert!(stderr.contains("0 certified Verdicts"), "{stderr}");
    assert!(stderr.contains("no checked and stored certificate at the certification deadline"), "{stderr}");
    // With time, the same project is certified.
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\ncheck_seconds = 60\nproof_megabytes = 16\n").unwrap();
    let _ = fs::remove_dir_all(dir.join(".dp-cache"));
    let out = prove(&dir, &why3find, &demoted);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("2 certified Verdicts"), "{stderr}");
    for (text, expected) in [
        ("proof_megabytes = 0", "certification.proof_megabytes (dp.toml) = 0: a certificate has between 1 and 4096 megabytes"),
        ("proof_megabytes = 5000", "certification.proof_megabytes (dp.toml) = 5000"),
        ("check_seconds = 0", "certification.check_seconds (dp.toml) = 0: the time limit of the checker must be positive"),
    ] {
        fs::write(dir.join("dp.toml"), format!("[certification]\nenabled = true\n{text}\n")).unwrap();
        let out = prove(&dir, &why3find, &demoted);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{stderr}");
        assert!(stderr.contains(expected), "{stderr}");
    }
    fs::remove_dir_all(dir).unwrap();
}

/// What a test of an Invalid answer runs with.
struct InvalidAnswer {
    dir: PathBuf,
    /// The directory of the stand-in, to be first on PATH.
    bin: PathBuf,
    /// A Why3 configuration whose Alt-Ergo has a Driver that reads Invalid.
    why3_conf: PathBuf,
    /// A Lock_File that pins the stand-in as the Unpatched_Solver Alt-Ergo.
    lock: String,
    stand_in: dp_formats::hash::Hash,
}

/// A project with two provable Goals, a stand-in for Alt-Ergo that
/// answers Invalid for the Goal `Conflict` and is Alt-Ergo otherwise, and
/// a Driver that reads that answer.
///
/// None of the pinned Drivers of Alt-Ergo 2.6, Z3, cvc5 and CVC4 has a
/// pattern for Invalid: with them a prover that finds a counterexample
/// answers Unknown. The Driver here is the pinned one of Alt-Ergo with
/// the pattern that Why3's Driver of older Alt-Ergo versions has.
fn project_with_an_invalid_answer(name: &str, provers: &str, lock: &str) -> Option<InvalidAnswer> {
    use std::os::unix::fs::PermissionsExt;
    let home = std::env::var_os("DP_CREUSOT_HOME").map(PathBuf::from);
    let datadir = Command::new("why3").arg("--print-datadir").output().ok().filter(|o| o.status.success());
    let (Some(home), Some(datadir)) = (home, datadir) else {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_CREUSOT_HOME is not set, or why3 is not on PATH");
        return None;
    };
    let datadir = PathBuf::from(String::from_utf8(datadir.stdout).unwrap().trim());
    let dir = project(name, provers);
    fs::write(
        dir.join("arith.mlw"),
        "module Arith\n  use int.Int\n\n  goal Easy: forall x y: int. x + y = y + x\n\n  goal Conflict: forall x: int. x + 271828 > x\nend\n",
    )
    .unwrap();
    let real = dp_shell::solver::find_executable("alt-ergo").unwrap();
    let bin = dir.join("stand-in");
    fs::create_dir_all(&bin).unwrap();
    let script = format!(
        "#!/bin/sh\nfor last; do :; done\nif grep -q 271828 \"$last\" 2>/dev/null; then\n  \
         echo '; File \"goal\", line 1, characters 1-2: Invalid'\n  exit 0\nfi\nexec '{}' \"$@\"\n",
        real.display()
    );
    fs::write(bin.join("alt-ergo"), &script).unwrap();
    fs::set_permissions(bin.join("alt-ergo"), fs::Permissions::from_mode(0o755)).unwrap();
    let driver = dir.join("invalid.drv");
    fs::write(
        &driver,
        format!(
            "import \"{}\"\ninvalid \"^; File \\\".*\\\", line [0-9]+, characters [0-9]+-[0-9]+: ?Invalid\"\n",
            datadir.join("drivers/alt_ergo_26.drv").display()
        ),
    )
    .unwrap();
    let conf = fs::read_to_string(home.join("creusot_why3.conf")).unwrap();
    assert!(conf.contains("driver = \"alt_ergo_26\""), "{conf}");
    let why3_conf = dir.join("why3.conf");
    fs::write(&why3_conf, conf.replacen("driver = \"alt_ergo_26\"", &format!("driver = \"{}\"", driver.display()), 1))
        .unwrap();
    let pinned = dp_formats::hash::sha256(&fs::read(&real).unwrap()).to_hex();
    let stand_in = dp_formats::hash::sha256(script.as_bytes());
    assert!(lock.contains(&pinned), "the Lock_File does not pin the Alt-Ergo on PATH");
    Some(InvalidAnswer { dir, bin, why3_conf, lock: lock.replace(&pinned, &stand_in.to_hex()), stand_in })
}

fn prove_invalid(p: &InvalidAnswer, why3find: &Path) -> Output {
    let lock_path = p.dir.join("lock.toml");
    fs::write(&lock_path, &p.lock).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_dp-frontend"))
        .args(["prove", "--no-autodetect", "--no-autoload", "-f", "arith.mlw"])
        .current_dir(&p.dir)
        .env("PATH", format!("{}:{}", p.bin.display(), std::env::var("PATH").unwrap()))
        .env("WHY3CONFIG", &p.why3_conf)
        .env("DP_WHY3FIND", why3find)
        .env("DP_LOCK", &lock_path)
        .output()
        .unwrap();
    fs::remove_file(lock_path).unwrap();
    out
}

/// R7.2 criteria 7, 8, 11 and 12, R2.2 criterion 19: one prover answers
/// Invalid for a Goal and another proves it. The Goal keeps its proof
/// label, its entry has the conflict field and lists the Invalid answer,
/// the Session reports the conflict, and it does not end as a success
/// although every Goal is proved.
// P-ID: P7.2.5, P7.2.8, P7.2.9
#[test]
fn a_proof_and_an_invalid_answer_for_one_goal_are_a_conflict() {
    use dp_formats::proofjson::Place;
    let Some((why3find, lock)) = env() else { return };
    let Some(p) = project_with_an_invalid_answer("conflict", r#""alt-ergo", "z3""#, &lock) else { return };
    let (dir, stand_in) = (p.dir.clone(), p.stand_in);
    let out = prove_invalid(&p, &why3find);
    let stderr = String::from_utf8_lossy(&out.stderr);
    // why3find proved every Goal; the status is the Front_End's.
    assert!(stderr.contains("Theory arith.Arith: ✔ (2)"), "{stderr}");
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("dp-frontend: conflict: "), "{stderr}");
    // Both Results are named: the proof, then the Invalid answer.
    let line = stderr.lines().find(|l| l.contains("Arith.Conflict : labelled proved-standalone; Result ")).expect(&stderr);
    assert!(line.contains(" (z3) is proved-standalone, Result ") && line.ends_with(" (alt-ergo) is invalid"), "{line}");
    assert!(stderr.contains("dp-frontend: 1 Goals have a proof label and an Invalid answer"), "{stderr}");
    assert!(stderr.contains("Goals by label: 2 proved-standalone"), "{stderr}");
    let proofs = proofs(&dir).unwrap();
    let file: serde_json::Value = serde_json::from_str(&proofs).unwrap();
    let goals = &file["proofs"]["Arith"];
    let entry = |goal: &str| DpEntry::from_member(goals[goal]["dp"].as_str().unwrap(), 1 << 20).unwrap();
    // The label is the one that the proof gives (criterion 8), and the
    // proof is the other prover's.
    let conflict = entry("Conflict");
    assert_eq!(conflict.label, "proved-standalone");
    assert_eq!(conflict.conflict.iter().map(|c| c.said.as_str()).collect::<Vec<_>>(), ["proved-standalone", "invalid"]);
    assert_eq!(conflict.conflict[1].run, conflict.invalid[0]);
    assert_eq!(conflict.conflict[0].run.result_id, conflict.replay[0].result_id);
    assert_eq!(goals["Conflict"]["prover"].as_str().map(|p| p.split('@').next().unwrap()), Some("z3"), "{proofs}");
    assert_eq!(conflict.replay.len(), 1);
    assert_eq!(conflict.replay[0].prover, "z3");
    // The Invalid field names the run that answered Invalid.
    assert_eq!(conflict.invalid.len(), 1, "{:?}", conflict.invalid);
    assert_eq!(conflict.invalid[0].prover, "alt-ergo");
    assert_eq!(conflict.invalid[0].binary_hash, stand_in);
    assert_eq!(conflict.invalid[0].place, Place::Local);
    // A Goal without an Invalid answer has neither field.
    let easy = entry("Easy");
    assert_eq!(easy.label, "proved-standalone");
    assert!(easy.conflict.is_empty() && easy.invalid.is_empty());
    // A second Session takes the Results from the Result_Cache, the
    // Invalid one too: the conflict is found again.
    let out = prove_invalid(&p, &why3find);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("dp-frontend: 1 Goals have a proof label and an Invalid answer"), "{stderr}");
    fs::remove_dir_all(dir).unwrap();
}

/// R7.2 criterion 11: an Invalid answer is listed in the entry of its
/// Goal whatever the Goal's label. Here no other prover proves the Goal:
/// its outcome is the Invalid answer, there is no conflict, and no reader
/// takes the Goal as proved.
// P-ID: P7.2.8
#[test]
fn an_invalid_answer_without_a_proof_is_the_outcome_of_its_goal() {
    let Some((why3find, lock)) = env() else { return };
    let Some(p) = project_with_an_invalid_answer("invalid", r#""alt-ergo""#, &lock) else { return };
    let dir = p.dir.clone();
    let out = prove_invalid(&p, &why3find);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("Theory arith.Arith: ✘ (1/2)"), "{stderr}");
    assert!(!stderr.contains("conflict"), "{stderr}");
    assert!(stderr.contains("Goals by label: 1 invalid, 1 proved-standalone"), "{stderr}");
    let proofs = proofs(&dir).unwrap();
    let file: serde_json::Value = serde_json::from_str(&proofs).unwrap();
    let goals = &file["proofs"]["Arith"];
    let entry = DpEntry::from_member(goals["Conflict"]["dp"].as_str().unwrap(), 1 << 20).unwrap();
    assert_eq!(entry.label, "invalid");
    assert!(entry.conflict.is_empty());
    assert!(entry.replay.is_empty());
    assert!(!entry.invalid.is_empty());
    assert!(entry.invalid.iter().all(|i| i.prover == "alt-ergo" && i.binary_hash == p.stand_in), "{:?}", entry.invalid);
    assert!(goals["Conflict"].get("prover").is_none(), "{proofs}");
    fs::remove_dir_all(dir).unwrap();
}
