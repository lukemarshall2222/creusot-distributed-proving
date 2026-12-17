// Feature: creusot-distributed-proving, Property 30: proof.json and the Creusot_CLI report labels faithfully
// P-ID: P31.2 (the backend option of Creusot_CLI runs the Front_End and returns its exit status)

//! `cargo creusot --backend dp-frontend` on a small Creusot crate: the
//! whole path from Rust source to labelled proof files (tasks 10.1, 10.2).
//!
//! Needs the development shell (patched Creusot on PATH, `DP_WHY3FIND`,
//! `DP_LOCK`) and `target/debug/dp-frontend` (`cargo build --workspace`).
//! Without them the tests pass with a notice. The fixture crate is built
//! in `target/cli-fixture`, so that `creusot-std` is compiled once.

use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

use dp_formats::proofjson::DpEntry;

/// The manifest of a fixture crate, but for its name. Cargo takes a crate
/// of the same name for built already when the target directory holds one,
/// and Creusot then has nothing to prove, so every project has its own.
const MANIFEST: &str = r#"[package]
version = "0.0.0"
edition = "2021"
publish = false

[workspace]

[dependencies]
creusot-std = "0.15.0"

[lints.rust]
unexpected_cfgs = { level = "warn", check-cfg = ['cfg(creusot)'] }
"#;

const CONFIG: &str = r#"{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [ "creusot" ], "provers": [ "alt-ergo", "z3" ], "tactics": [ "compute_specified", "split_vc" ], "drivers": [], "warnoff": [ "unused_variable", "axiom_abstract" ] }"#;

/// A function whose contract holds.
const ADD: &str = r#"use creusot_std::prelude::*;

#[requires(a@ + b@ <= u32::MAX@)]
#[ensures(result@ == a@ + b@)]
pub fn add(a: u32, b: u32) -> u32 {
    a + b
}
"#;

/// A function whose postcondition is false for every argument.
const WRONG: &str = r#"
#[ensures(result@ > a@)]
pub fn wrong(a: u32) -> u32 {
    a
}
"#;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn frontend() -> Option<PathBuf> {
    let frontend = repo().join("target/debug/dp-frontend");
    let shell = ["DP_WHY3FIND", "DP_LOCK", "DP_CREUSOT_HOME"].iter().all(|v| std::env::var_os(v).is_some());
    if shell && frontend.exists() {
        return Some(frontend);
    }
    // In CI a skipped test would be a check that checked nothing.
    assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "development shell or target/debug/dp-frontend missing");
    eprintln!("development shell or target/debug/dp-frontend missing: cli_labels skipped");
    None
}

fn crate_name(name: &str) -> String {
    format!("dp_cli_{}_{name}", std::process::id())
}

fn project(name: &str, source: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dp-cli-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join("src")).unwrap();
    fs::write(dir.join("Cargo.toml"), MANIFEST.replacen("[package]\n", &format!("[package]\nname = \"{}\"\n", crate_name(name)), 1)).unwrap();
    fs::write(dir.join("why3find.json"), CONFIG).unwrap();
    fs::write(dir.join("src/lib.rs"), source).unwrap();
    dir
}

/// `cargo creusot` in `dir`, through `backend` when one is given.
fn creusot(dir: &Path, backend: Option<&Path>) -> Output {
    let mut command = Command::new("cargo");
    command.arg("creusot");
    if let Some(backend) = backend {
        command.arg("--backend").arg(backend);
    }
    command.current_dir(dir).env("CARGO_TARGET_DIR", repo().join("target/cli-fixture")).output().unwrap()
}

/// The label of the one Goal of a function's proof file, and whether the
/// legacy part of the entry names a prover.
fn entry(dir: &Path, name: &str, function: &str) -> (String, bool) {
    let path = dir.join(format!("why3find.proofs/verif.{}_rlib.{function}.json", crate_name(name)));
    let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let file: serde_json::Value = serde_json::from_str(&text).unwrap();
    let goal = &file["proofs"]["Coma"][format!("vc_{function}")];
    let dp = DpEntry::from_member(goal["dp"].as_str().unwrap_or_else(|| panic!("no dp member: {text}")), dp_formats::limits::PROOFJSON_EXTENSION).unwrap();
    assert!(file["dp-lock"].as_str().is_some_and(|l| l.starts_with("sha256:")), "{text}");
    (dp.label, goal.get("prover").is_some())
}

#[test]
fn the_backend_option_labels_every_goal_and_returns_the_exit_status() {
    let Some(frontend) = frontend() else { return };
    let dir = project("mixed", &format!("{ADD}{WRONG}"));
    let out = creusot(&dir, Some(&frontend));
    let stderr = String::from_utf8_lossy(&out.stderr);
    // The Front_End's own status, not a status that Creusot_CLI chose.
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    // why3find's report and the Front_End's summary both reach the user.
    assert!(stderr.contains("Goal Coma.vc_wrong: ✘"), "{stderr}");
    assert!(stderr.contains("dp-frontend: 1 proved-standalone Verdicts"), "{stderr}");
    assert!(stderr.contains("dp-frontend: Goals by label: 1 proved-standalone, 1 "), "{stderr}");
    assert_eq!(entry(&dir, "mixed", "add"), ("proved-standalone".to_string(), true));
    let (label, legacy_proof) = entry(&dir, "mixed", "wrong");
    assert!(label != "proved-standalone" && label != "certified", "{label}");
    assert!(!legacy_proof);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_proved_crate_succeeds_and_unmodified_why3find_accepts_its_proof_files() {
    let Some(frontend) = frontend() else { return };
    let dir = project("proved", ADD);
    let out = creusot(&dir, Some(&frontend));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(stderr.contains("dp-frontend: Goals by label: 1 proved-standalone"), "{stderr}");
    assert_eq!(entry(&dir, "proved", "add"), ("proved-standalone".to_string(), true));
    // Without the option Creusot_CLI runs unmodified why3find, which reads
    // the proof file that the Front_End wrote (R7.12): nothing is left to
    // prove, and no prover result of its own cache is involved.
    let _ = fs::remove_dir_all(dir.join(".why3find"));
    fs::write(dir.join("src/lib.rs"), format!("{ADD}\n")).unwrap();
    let out = creusot(&dir, None);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    // The proof file still records the proof, for the legacy reader.
    let path = dir.join(format!("why3find.proofs/verif.{}_rlib.add.json", crate_name("proved")));
    let file: serde_json::Value = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
    assert!(file["proofs"]["Coma"]["vc_add"].get("prover").is_some(), "{file}");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_pin_mismatch_stops_creusot_cli_before_any_proof_is_written() {
    let Some(frontend) = frontend() else { return };
    let dir = project("pin", ADD);
    // A Lock_File in which every solver hash differs from the binaries.
    let lock = fs::read_to_string(std::env::var_os("DP_LOCK").unwrap()).unwrap();
    let tampered: String = lock
        .lines()
        .map(|l| if l.starts_with("hash = \"sha256:") { format!("hash = \"sha256:{}\"", "0".repeat(64)) } else { l.to_string() })
        .collect::<Vec<_>>()
        .join("\n")
        + "\n";
    let lock_path = dir.join("lock.toml");
    fs::write(&lock_path, tampered).unwrap();
    let out = Command::new("cargo")
        .arg("creusot")
        .arg("--backend")
        .arg(&frontend)
        .current_dir(&dir)
        .env("CARGO_TARGET_DIR", repo().join("target/cli-fixture"))
        .env("DP_LOCK", &lock_path)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("pinned dependency check failed"), "{stderr}");
    assert!(!dir.join("why3find.proofs").exists(), "a proof file was written");
    fs::remove_dir_all(dir).unwrap();
}

// P-ID: P7.7.2, P7.9.3
//
// R7.7 criterion 3, for the Creusot_CLI itself: the program that started
// the Session is a local executable with a Lock_File entry (its patched
// build, R7.9). With that entry alone changed, the Session stops and
// says which executable it was; with the Lock_File as it is, the other
// tests of this file show that the same Creusot_CLI is accepted.
#[test]
fn a_creusot_cli_that_is_not_the_pinned_one_stops_the_session() {
    let Some(frontend) = frontend() else { return };
    let dir = project("cli-pin", ADD);
    let lock = fs::read_to_string(std::env::var_os("DP_LOCK").unwrap()).unwrap();
    // The hash of the entry `creusot`, and no other, with one digit changed.
    let entry = lock.find("name = \"creusot\"\n").expect("the Lock_File pins Creusot_CLI");
    let at = entry + lock[entry..].find("sha256:").unwrap() + 7;
    let other = if &lock[at..at + 1] == "0" { "1" } else { "0" };
    let tampered = format!("{}{other}{}", &lock[..at], &lock[at + 1..]);
    let lock_path = dir.join("lock.toml");
    fs::write(&lock_path, tampered).unwrap();
    let out = Command::new("cargo")
        .arg("creusot")
        .arg("--backend")
        .arg(&frontend)
        .current_dir(&dir)
        .env("CARGO_TARGET_DIR", repo().join("target/cli-fixture"))
        .env("DP_LOCK", &lock_path)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("pinned dependency check failed: Creusot_CLI ("), "{stderr}");
    assert!(stderr.contains("cargo-creusot"), "{stderr}");
    assert!(!dir.join("why3find.proofs").exists(), "a proof file was written");
    fs::remove_dir_all(dir).unwrap();
}

/// A function whose contract holds, with a number in it by which the
/// stand-in prover of the conflict test knows its Goal.
const BUMP: &str = r#"
#[requires(a@ < 1000)]
#[ensures(result@ == a@ + 271828)]
pub fn bump(a: u32) -> u32 {
    a + 271828
}
"#;

// P-ID: P7.2.5, P7.2.9
//
// R7.2 criteria 7 and 8 through Creusot_CLI: one prover answers Invalid
// for a Goal and another proves it. The conflict is displayed to the
// user of `cargo creusot`, with the Goal and the prover; the counts per
// label are displayed; and although why3find proved every Goal, Creusot_CLI
// ends with the Front_End's status 1.
//
// None of the pinned Drivers has a pattern for Invalid, so the test uses
// a stand-in for Alt-Ergo that answers Invalid on the Goal of `bump` and
// is Alt-Ergo otherwise, with the pinned Driver of Alt-Ergo and that
// pattern (as `crates/dp-frontend/tests/local_session.rs` does without
// Creusot_CLI). Creusot_CLI gives its backend its own Why3 configuration,
// so the backend here is a script that sets the configuration of the test
// and then is the Front_End: the same process, started by Creusot_CLI.
#[test]
fn a_conflict_is_displayed_through_creusot_cli_and_is_no_success() {
    use std::os::unix::fs::PermissionsExt;
    let Some(frontend) = frontend() else { return };
    let home = PathBuf::from(std::env::var_os("DP_CREUSOT_HOME").unwrap());
    let datadir = Command::new("why3").arg("--print-datadir").output().expect("why3 is on PATH");
    assert!(datadir.status.success());
    let datadir = PathBuf::from(String::from_utf8(datadir.stdout).unwrap().trim());
    let dir = project("conflict", &format!("{ADD}{BUMP}"));
    let executable = |path: &Path, script: &str| {
        fs::write(path, script).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    };
    // The stand-in, first on the PATH of the backend.
    let real = dp_shell::solver::find_executable("alt-ergo").unwrap();
    let bin = dir.join("stand-in");
    fs::create_dir_all(&bin).unwrap();
    let script = format!(
        "#!/bin/sh\nfor last; do :; done\nif grep -q 271828 \"$last\" 2>/dev/null; then\n  \
         echo '; File \"goal\", line 1, characters 1-2: Invalid'\n  exit 0\nfi\nexec '{}' \"$@\"\n",
        real.display()
    );
    executable(&bin.join("alt-ergo"), &script);
    // The Driver with the pattern, and the Why3 configuration that names it.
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
    fs::write(&why3_conf, conf.replacen("driver = \"alt_ergo_26\"", &format!("driver = \"{}\"", driver.display()), 1)).unwrap();
    // The Lock_File pins the stand-in where it pinned Alt-Ergo.
    let lock = fs::read_to_string(std::env::var_os("DP_LOCK").unwrap()).unwrap();
    let pinned = dp_formats::hash::sha256(&fs::read(&real).unwrap()).to_hex();
    assert!(lock.contains(&pinned), "the Lock_File does not pin the Alt-Ergo on PATH");
    let lock_path = dir.join("lock.toml");
    fs::write(&lock_path, lock.replace(&pinned, &dp_formats::hash::sha256(script.as_bytes()).to_hex())).unwrap();
    let backend = dir.join("backend");
    executable(
        &backend,
        &format!(
            "#!/bin/sh\nPATH='{}':\"$PATH\" WHY3CONFIG='{}' DP_LOCK='{}' exec '{}' \"$@\"\n",
            bin.display(),
            why3_conf.display(),
            lock_path.display(),
            frontend.display()
        ),
    );
    let out = creusot(&dir, Some(&backend));
    let stderr = String::from_utf8_lossy(&out.stderr);
    // Not a success, although every Goal is proved.
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(!stderr.contains("✘"), "{stderr}");
    // The display of the conflict: the proof file, the Goal, its label
    // and the prover that answered Invalid; then the count.
    let line = stderr.lines().find(|l| l.starts_with("dp-frontend: conflict: ")).unwrap_or_else(|| panic!("{stderr}"));
    assert!(line.contains(&format!("verif.{}_rlib.bump.json", crate_name("conflict"))), "{line}");
    assert!(line.contains("vc_bump : labelled proved-standalone; Result "), "{line}");
    let (proof, invalid) = line.split_once(", Result ").unwrap_or_else(|| panic!("{line}"));
    assert!(proof.contains(" of z3@") && proof.ends_with("(z3) is proved-standalone"), "{line}");
    assert!(invalid.contains(" of alt-ergo@") && invalid.ends_with("(alt-ergo) is invalid"), "{line}");
    assert_eq!(stderr.lines().filter(|l| l.starts_with("dp-frontend: conflict: ")).count(), 1, "{stderr}");
    assert!(stderr.contains("dp-frontend: 1 Goals have a proof label and an Invalid answer"), "{stderr}");
    // Counts per label, for each proof file's Goals.
    assert!(stderr.contains("dp-frontend: Goals by label: 2 proved-standalone"), "{stderr}");
    // The proof files say the same.
    let member = |function: &str| {
        let path = dir.join(format!("why3find.proofs/verif.{}_rlib.{function}.json", crate_name("conflict")));
        let file: serde_json::Value = serde_json::from_str(&fs::read_to_string(path).unwrap()).unwrap();
        let goal = file["proofs"]["Coma"][format!("vc_{function}")].clone();
        (DpEntry::from_member(goal["dp"].as_str().unwrap(), dp_formats::limits::PROOFJSON_EXTENSION).unwrap(), goal)
    };
    let (bump, goal) = member("bump");
    assert_eq!(bump.label, "proved-standalone");
    assert_eq!(bump.conflict.iter().map(|c| c.said.as_str()).collect::<Vec<_>>(), ["proved-standalone", "invalid"]);
    assert_eq!(bump.invalid.len(), 1);
    assert_eq!(bump.invalid[0].prover, "alt-ergo");
    assert_eq!(goal["prover"].as_str().map(|p| p.split('@').next().unwrap()), Some("z3"), "{goal}");
    let (add, _) = member("add");
    assert!(add.label == "proved-standalone" && add.conflict.is_empty() && add.invalid.is_empty());
    fs::remove_dir_all(dir).unwrap();
}
