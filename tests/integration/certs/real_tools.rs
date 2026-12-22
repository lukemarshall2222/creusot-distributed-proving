// Feature: creusot-distributed-proving, Property 11: Process trees end and heartbeats flow within their bounds
// P-ID: P5.3.9, P7.7.3

//! Sessions with certification and the real tools: the proof producer is
//! the pinned cvc5 and the reference is why3find's own print. The checker
//! is the pinned Ethos, or a program in its place: one that never answers
//! (R5.3 criterion 10), and one with another binary hash that answers as
//! Ethos does (R7.7 criterion 4).
//!
//! The last test reads what certifying Sessions stored, for the outcomes
//! of the assumptions AS-36 and AS-38 that `docs/tcb.toml` records.
//!
//! Needs the development shell and `target/debug/dp-frontend`.

use std::{
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::{Command, Output},
    time::{Duration, Instant},
};

use dp_formats::proofjson::DpEntry;

const ARITH: &str = r#"module Arith
  use int.Int

  goal Easy: forall x y: int. x + y = y + x

  goal Wrong: forall x: int. x * x > x
end
"#;

/// Goals over an algebraic type with `match`, a recursive function and a
/// recursive predicate: what a Driver prints with commands that Ethos does
/// not read in a reference file, unless the pipeline of certification
/// removes them.
const SHAPES: &str = r#"module Arith
  use int.Int

  type shape = Square int | Rect int int

  function area (s: shape) : int = match s with
    | Square a -> a * a
    | Rect a b -> a * b
  end

  type nat = Zero | Succ nat

  function size (n: nat) : int = match n with
    | Zero -> 0
    | Succ m -> 1 + size m
  end

  predicate even (n: nat) = match n with
    | Zero -> true
    | Succ Zero -> false
    | Succ (Succ m) -> even m
  end

  goal Square_area: forall a: int. area (Square a) = a * a

  goal Rect_area: forall a b: int. area (Rect a b) = area (Rect b a)

  goal Size_two: size (Succ (Succ Zero)) = 2

  goal Even_two: even (Succ (Succ Zero))
end
"#;

struct Tools {
    frontend: PathBuf,
    patched: PathBuf,
    lock: String,
    ethos: PathBuf,
}

fn tools() -> Option<Tools> {
    let var = |name: &str| std::env::var_os(name).map(PathBuf::from);
    let frontend = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/debug/dp-frontend");
    match (var("DP_WHY3FIND"), var("DP_LOCK"), var("DP_ETHOS"), var("DP_CPC_SIGNATURE")) {
        (Some(patched), Some(lock), Some(ethos), Some(_)) if frontend.exists() => {
            Some(Tools { frontend, patched, lock: fs::read_to_string(lock).unwrap(), ethos })
        }
        _ => {
            assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "development shell or dp-frontend missing");
            eprintln!("development shell or dp-frontend missing: test skipped");
            None
        }
    }
}

/// A project in which every reported proof needs a certificate.
fn project(name: &str, module: &str, options: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dp-certs-real-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("arith.mlw"), module).unwrap();
    fs::write(
        dir.join("why3find.json"),
        r#"{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [], "provers": [ "cvc5" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    fs::write(dir.join("dp.toml"), format!("[certification]\nenabled = true\ncertify_all = true\n{options}")).unwrap();
    dir
}

/// A Session in `dir`, with `checker` in the place of Ethos when there is
/// one.
fn session(tools: &Tools, dir: &Path, checker: Option<&Path>) -> Output {
    let lock_path = dir.join("lock.toml");
    fs::write(&lock_path, &tools.lock).unwrap();
    let mut command = Command::new(&tools.frontend);
    command.args(["prove", "-f", "arith.mlw"]).current_dir(dir).env("DP_WHY3FIND", &tools.patched).env("DP_LOCK", &lock_path);
    if let Some(checker) = checker {
        command.env("DP_ETHOS", checker);
    }
    let out = command.output().unwrap();
    fs::remove_file(lock_path).unwrap();
    out
}

fn entry(dir: &Path, goal: &str) -> Option<DpEntry> {
    let text = fs::read_to_string(dir.join("why3find.proofs/arith.json")).ok()?;
    let file: serde_json::Value = serde_json::from_str(&text).ok()?;
    DpEntry::from_member(file["proofs"]["Arith"][goal]["dp"].as_str()?, 1 << 20).ok()
}

/// A program for the checker's place, outside the project.
fn program(dir: &Path, text: &str) -> PathBuf {
    let path = dir.with_extension("checker");
    fs::write(&path, text).unwrap();
    fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    path
}

fn alive(pid: &str) -> bool {
    Command::new("kill").args(["-0", pid]).output().is_ok_and(|out| out.status.success())
}

// R5.3 criterion 10, P5.3.9: a checker that is still running at the
// certification deadline is stopped then, with every process that it
// started, and its Result is unchecked.
#[test]
fn a_checker_that_does_not_answer_is_stopped_with_what_it_started_at_the_certification_deadline() {
    let Some(tools) = tools() else { return };
    // The proof has 4 seconds, and the label 1 second after them.
    let dir = project("hangs", ARITH, "proof_deadline_seconds = 4.0\nlabel_deadline_seconds = 1.0\n");
    // The checker's place has a program that starts a process of its own
    // and then waits for it for ten minutes. It notes both process numbers.
    let pids = dir.with_extension("pids");
    let _ = fs::remove_file(&pids);
    let checker = program(
        &dir,
        &format!("#!/bin/sh\necho $$ >> '{0}'\nsleep 600 &\necho $! >> '{0}'\nwait\n", pids.display()),
    );
    let started = Instant::now();
    let out = session(&tools, &dir, Some(&checker));
    let elapsed = started.elapsed();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.code().is_some(), "{stderr}");
    // The Session did not wait for the checker.
    assert!(elapsed < Duration::from_secs(120), "{elapsed:?}: {stderr}");
    assert!(stderr.contains("labelled unchecked: no checked and stored certificate at the certification deadline"), "{stderr}");
    assert!(stderr.contains("0 certified Verdicts"), "{stderr}");
    assert_eq!(entry(&dir, "Easy").map(|e| e.label), Some("unchecked".to_string()), "{stderr}");
    // The checker ran, and nothing of it is left: neither the program nor
    // the process that it started.
    let noted = fs::read_to_string(&pids).expect("the checker was started");
    let noted: Vec<&str> = noted.lines().collect();
    assert!(noted.len() >= 2 && noted.len() % 2 == 0, "{noted:?}");
    let mut left: Vec<&str> = noted.clone();
    for _ in 0..50 {
        left.retain(|pid| alive(pid));
        if left.is_empty() {
            break;
        }
        std::thread::sleep(Duration::from_millis(100));
    }
    assert!(left.is_empty(), "still running: {left:?} of {noted:?}");
    assert!(!dir.join(".dp-certs").exists(), "nothing was certified, and nothing is stored");
    fs::remove_dir_all(dir).unwrap();
    fs::remove_file(checker).unwrap();
    fs::remove_file(pids).unwrap();
}

// R7.7 criterion 4, P7.7.3: a checker whose binary is not the Lock_File's
// certifies nothing, although it answers as the pinned checker does; the
// mismatch is logged. With the pinned checker the same project is
// certified.
#[test]
fn a_changed_checker_binary_gives_unchecked_and_the_mismatch_is_logged() {
    let Some(tools) = tools() else { return };
    let dir = project("changed", ARITH, "");
    // Another file, and so another hash: it hands everything to Ethos.
    let checker = program(&dir, &format!("#!/bin/sh\nexec '{}' \"$@\"\n", tools.ethos.display()));
    let out = session(&tools, &dir, Some(&checker));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("checker mismatch: the binary of"), "{stderr}");
    // Ethos did accept the certificate.
    assert!(stderr.contains("outcome accept"), "{stderr}");
    assert!(stderr.contains("0 certified Verdicts"), "{stderr}");
    assert_eq!(entry(&dir, "Easy").map(|e| e.label), Some("unchecked".to_string()), "{stderr}");
    assert!(entry(&dir, "Easy").unwrap().certificate.is_none());
    // The same project with the pinned checker, from nothing.
    for left in [".dp-cache", ".dp-certs", ".why3find", "why3find.proofs"] {
        let _ = fs::remove_dir_all(dir.join(left));
    }
    let out = session(&tools, &dir, None);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("checker mismatch"), "{stderr}");
    assert!(stderr.contains("1 certified Verdicts"), "{stderr}");
    assert_eq!(entry(&dir, "Easy").map(|e| e.label), Some("certified".to_string()), "{stderr}");
    fs::remove_dir_all(dir).unwrap();
    fs::remove_file(checker).unwrap();
}

// AS-36 and AS-38, for the Goals of this file: the print of the certifying
// pipeline has none of the commands that Ethos does not read in a
// reference file, also for Goals over recursive definitions and `match`;
// and the CPC proofs that the pinned cvc5 writes with the proof options of
// certification are in the supported fragment, so that Ethos checks them.
#[test]
fn certifying_prints_and_proofs_are_what_the_checker_reads() {
    let Some(tools) = tools() else { return };
    let dir = project("shapes", SHAPES, "");
    let out = session(&tools, &dir, None);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("4 certified Verdicts"), "{stderr}");
    assert!(!stderr.contains("refused for a banned command"), "{stderr}");
    let signature = PathBuf::from(std::env::var_os("DP_CPC_SIGNATURE").unwrap());
    let rules = dp_cert::fragment::rules(&signature).unwrap();
    let mut entries = 0;
    for goal in ["Square_area", "Rect_area", "Size_two", "Even_two"] {
        let entry = entry(&dir, goal).unwrap_or_else(|| panic!("{goal}: {stderr}"));
        assert_eq!(entry.label, "certified", "{goal}: {stderr}");
        let stored = dp_cert::Certificate::load(&dir.join(".dp-certs"), entry.certificate.unwrap()).unwrap();
        let print = String::from_utf8(stored.goal.clone()).unwrap();
        for banned in ["define-fun-rec", "define-funs-rec", "(push", "(pop", "(match "] {
            assert!(!print.contains(banned), "{goal}: {banned} in the print");
        }
        assert!(dp_cert::fragment::in_fragment(&stored.proof, &rules), "{goal}");
        assert!(!dp_cert::has_trusted_step(&stored.proof), "{goal}");
        entries += 1;
    }
    assert_eq!(entries, 4);
    fs::remove_dir_all(dir).unwrap();
}
