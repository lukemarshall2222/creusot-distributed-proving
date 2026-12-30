//! Races on the Cluster: several seeds of one prover, and a Portfolio of provers (R2.2).

use super::*;

#[test]
fn a_race_of_seeds_proves_the_same_goals() {
    let Some(e) = env() else { return };
    let s = setup(&e, "race");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    thread::sleep(Duration::from_millis(300));
    // Three Jobs with different seeds race on every prover call.
    let out = prove_with_seeds(&e, &s, port, 3);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("Theory arith.Arith: ✘ (2/3)"), "{stderr}");
    assert!(all_from_workers(&stderr, 2), "{stderr}");
    let proofs = proofs(&s);
    // Easy and Split are proved, Wrong is not.
    assert_eq!(proofs.matches("\"prover\"").count(), 2, "{proofs}");
    assert_eq!(proofs.matches("\"dp\"").count(), 3, "{proofs}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R2.2: a Portfolio of two provers races on every prover call, the first
/// pass included; the proof file records the prover that won, and replay
/// confirms it with that prover.
#[test]
fn a_portfolio_of_provers_races_and_its_winners_replay() {
    use dp_formats::proofjson::{DpEntry, Place};
    let Some(e) = env() else { return };
    let s = setup(&e, "portfolio");
    // A first pass exists in this project, and it goes to the Cluster.
    fs::write(
        s.dir.join("why3find.json"),
        r#"{ "fast": 0.5, "time": 1.0, "depth": 4, "packages": [], "provers": [ "alt-ergo", "z3" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    fs::write(
        s.dir.join("dp.toml"),
        format!(
            "[portfolio]\nuse = \"both\"\nfirst_pass = \"cluster\"\n{}{}{}",
            solver_configurations::entry("ae", "alt-ergo", ""),
            solver_configurations::entry("z3", "z3", ""),
            solver_configurations::declared("both", &["ae", "z3"]),
        ),
    )
    .unwrap();
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("Theory arith.Arith: ✘ (2/3)"), "{stderr}");
    // Both proofs came from Workers. A later call on a Goal whose race was
    // lost by every member is answered from the Result_Cache at once: the
    // same members would only lose it again.
    assert!(stderr.contains("2 proved-standalone Verdicts (2 from Workers, "), "{stderr}");
    // No Result is discarded for what it says. One that was on its way
    // when its race was decided arrives for a Job that is no longer open,
    // which a busy machine makes likely (seen 2026-11-26 at a load of 12);
    // that is the only discard that an honest Cluster gives.
    for line in stderr.lines().filter(|l| l.contains("discarded:")) {
        assert!(line.ends_with("discarded: no such open Job"), "{stderr}");
    }
    // Every proof names a member of the Portfolio and the Worker that ran it.
    let proofs = proofs(&s);
    let mut winners = Vec::new();
    for line in proofs.lines().filter(|l| l.contains("\"dp\"")) {
        let entry = DpEntry::from_member(line.split('"').nth(3).unwrap(), 1 << 20).unwrap();
        for replay in entry.replay {
            assert!(replay.prover == "alt-ergo" || replay.prover == "z3", "{replay:?}");
            assert!(matches!(replay.place, Place::Worker(_)));
            winners.push(replay.prover);
        }
    }
    assert_eq!(winners.len(), 2, "{proofs}");
    // Replay reruns each recorded prover, whichever prover the legacy
    // members name.
    let replay = Command::new(e.bin.join("dp-replay"))
        .args(["--no-autodetect", "--no-autoload", "arith.mlw"])
        .current_dir(&s.dir)
        .env("WHY3CONFIG", &e.why3_conf)
        .env("DP_WHY3FIND", &e.why3find)
        .env("DP_LOCK", &e.lock)
        .output()
        .unwrap();
    let report = String::from_utf8_lossy(&replay.stdout);
    assert_eq!(replay.status.code(), Some(0), "{report}");
    assert!(report.contains("2 confirmed, 0 not confirmed"), "{report}");
    // So does unmodified why3find: the legacy members name the winners.
    let home = PathBuf::from(std::env::var_os("DP_CREUSOT_HOME").unwrap());
    let legacy = Command::new(home.join("bin/why3find"))
        .args(["prove", "--no-autodetect", "--no-autoload", "-r", "arith.mlw"])
        .current_dir(&s.dir)
        .env("WHY3CONFIG", &e.why3_conf)
        .env("PATH", format!("{}:{}", home.join("bin").display(), std::env::var("PATH").unwrap()))
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&legacy.stderr).into_owned() + &String::from_utf8_lossy(&legacy.stdout);
    assert!(text.contains("Theory arith.Arith: ✘ (2/3)"), "{text}");
    for (line, winner) in proofs.lines().filter(|l| l.contains("\"prover\"")).zip(&winners) {
        assert!(line.contains(&format!("\"{winner}\"")), "{line} should name {winner}");
    }
    // A second Session takes the winners' Results from the Result_Cache:
    // nothing runs on the Cluster.
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers, "), "{stderr}");
    assert!(!stderr.contains(" 0 Result_Cache hits"), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// The numbers by which the stand-ins of the next tests know a Goal: they are
/// long, because why3find's Calibration has many short ones.
const CONFLICTED: &str = "271828182845";
const REFUTED: &str = "141421356237";

/// Two stand-ins, and a Driver with a pattern for Invalid, which none of the
/// pinned ones has. The Alt-Ergo of this environment answers Invalid on a
/// Goal with one of the numbers above and is Alt-Ergo otherwise. Its Z3 is Z3,
/// a second later on such a Goal: the race has the Invalid answer by then.
fn liars(e: &Env, s: &Setup) -> Env {
    use std::os::unix::fs::PermissionsExt;
    let bin = s.dir.join("stand-in");
    fs::create_dir_all(&bin).unwrap();
    let mut lock = fs::read_to_string(&e.lock).unwrap();
    for (program, on_marked) in [
        ("alt-ergo", "echo '; File \"goal\", line 1, characters 1-2: Invalid'; exit 0"),
        ("z3", "/bin/sleep 1"),
    ] {
        let real = dp_shell::solver::find_executable(program).unwrap_or_else(|_| panic!("{program} is on PATH"));
        let pinned = dp_formats::hash::sha256(&fs::read(&real).unwrap()).to_hex();
        assert!(lock.contains(&pinned), "the Lock_File does not pin the {program} on PATH");
        let script = format!(
            "#!/bin/sh\nfor last; do :; done\nif grep -q -e {CONFLICTED} -e {REFUTED} -- \"$last\" 2>/dev/null; then {on_marked}; fi\nexec '{}' \"$@\"\n",
            real.display()
        );
        lock = lock.replace(&pinned, &dp_formats::hash::sha256(script.as_bytes()).to_hex());
        fs::write(bin.join(program), script).unwrap();
        fs::set_permissions(bin.join(program), fs::Permissions::from_mode(0o755)).unwrap();
    }
    let datadir = Command::new("why3").arg("--print-datadir").output().expect("why3 is on PATH");
    let datadir = PathBuf::from(String::from_utf8(datadir.stdout).unwrap().trim());
    let driver = s.dir.join("invalid.drv");
    fs::write(
        &driver,
        format!(
            "import \"{}\"\ninvalid \"^; File \\\".*\\\", line [0-9]+, characters [0-9]+-[0-9]+: ?Invalid\"\n",
            datadir.join("drivers/alt_ergo_26.drv").display()
        ),
    )
    .unwrap();
    let conf = fs::read_to_string(&e.why3_conf).unwrap();
    assert!(conf.contains("driver = \"alt_ergo_26\""), "{conf}");
    let why3_conf = s.dir.join("why3.conf");
    fs::write(&why3_conf, conf.replacen("driver = \"alt_ergo_26\"", &format!("driver = \"{}\"", driver.display()), 1)).unwrap();
    let lock_path = s.dir.join("lock.toml");
    fs::write(&lock_path, lock).unwrap();
    Env { lock: lock_path, why3_conf, path: format!("{}:{}", bin.display(), e.path), ..e.clone() }
}

/// A Session in which Alt-Ergo, as `first`, races Z3, as `second`.
fn race_of_both(e: &Env, s: &Setup) -> (Output, Vec<dp_formats::proofjson::DpEntry>) {
    fs::write(
        s.dir.join("dp.toml"),
        format!(
            "[portfolio]\nuse = \"both\"\n{}{}{}",
            solver_configurations::entry("first", "alt-ergo", ""),
            solver_configurations::entry("second", "z3", ""),
            solver_configurations::declared("both", &["first", "second"]),
        ),
    )
    .unwrap();
    sign_registry(e, s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(e, s, port);
    let _workers = start_workers(e, s, port);
    let out = prove(e, s, port);
    (out, entries(s))
}

/// R7.2 criteria 7, 8 and 11 on a race: the conflict field names exactly the
/// Result with the proof label and the one that answered Invalid, the Invalid
/// field the latter; and although every Goal is proved, the Session is no
/// success.
// P-ID: P7.2.5, P7.2.8, P7.2.9, P2.2.9, P2.2.19
#[test]
fn a_conflict_inside_a_race_names_its_results_and_is_no_success() {
    let Some(e) = env() else { return };
    let s = setup(&e, "race-conflict");
    let e = liars(&e, &s);
    s.project(
        &format!("module Arith\n  use int.Int\n  goal Marked: forall x y: int. x + y + {CONFLICTED} = y + x + {CONFLICTED}\n  goal Plain: forall x: int. x + 1 > x\nend\n"),
        &["alt-ergo", "z3"],
        5.0,
    );
    let (out, entries) = race_of_both(&e, &s);
    let stderr = String::from_utf8_lossy(&out.stderr);
    let [marked, plain] = &entries[..] else { panic!("{entries:?}\n{stderr}") };
    assert_eq!((marked.label.as_str(), plain.label.as_str()), ("proved-standalone", "proved-standalone"), "{stderr}");
    // The Results, each with the fields of criterion 11. why3find may call
    // both provers, and each call is a race of its own: what each race gave is
    // named, the proofs first.
    let mut said: Vec<(&str, &str, &str)> =
        marked.conflict.iter().map(|c| (c.said.as_str(), c.run.config.as_str(), c.run.prover.as_str())).collect();
    said.dedup();
    assert_eq!(said, [("proved-standalone", "second", "z3"), ("invalid", "first", "alt-ergo")], "{stderr}");
    let ids: std::collections::BTreeSet<_> = marked.conflict.iter().map(|c| c.run.result_id.clone()).collect();
    assert_eq!(ids.len(), marked.conflict.len(), "each Result is named once: {stderr}");
    let invalid: Vec<_> = marked.conflict.iter().filter(|c| c.said == "invalid").map(|c| c.run.clone()).collect();
    assert_eq!(marked.invalid, invalid);
    for c in &marked.conflict {
        assert!(c.run.result_id.is_some() && !c.run.lemma_dependent, "{c:?}");
        assert!(matches!(c.run.place, dp_formats::proofjson::Place::Worker(_)), "{c:?}");
    }
    assert_eq!(marked.conflict[0].run.result_id, marked.replay[0].result_id);
    assert!(plain.conflict.is_empty() && plain.invalid.is_empty());
    // why3find has every proof it asked for, and the exit status is that of
    // a Session with a conflict.
    assert!(!stderr.contains('✘'), "{stderr}");
    assert!(stderr.contains("dp-frontend: 1 Goals have a proof label and an Invalid answer"), "{stderr}");
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R7.2 criterion 11 without a proof: the Invalid field says who answered
/// Invalid, and there is no conflict.
// P-ID: P7.2.8
#[test]
fn an_invalid_answer_without_a_proof_is_no_conflict() {
    let Some(e) = env() else { return };
    let s = setup(&e, "race-invalid");
    let e = liars(&e, &s);
    s.project(
        &format!("module Arith\n  use int.Int\n  goal Marked: forall x: int. x * x > x + {REFUTED}\nend\n"),
        &["alt-ergo", "z3"],
        3.0,
    );
    let (out, entries) = race_of_both(&e, &s);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    let [marked] = &entries[..] else { panic!("{entries:?}\n{stderr}") };
    // The most informative outcome of the race (R2.2 criterion 14).
    assert_eq!(marked.label, "invalid", "{stderr}");
    assert!(marked.conflict.is_empty() && marked.replay.is_empty());
    assert!(!marked.invalid.is_empty() && marked.invalid.iter().all(|i| i.config == "first"), "{stderr}");
    assert!(!stderr.contains("have a proof label and an Invalid answer"), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// OQ-N37 (no P-ID; audit item 4 of 2026-12-22): a Worker starts a solver
/// only with options of the list of its prover. Alt-Ergo's `--prelude`
/// reads axioms from a file: with `axiom a: false` in it, the Worker's
/// Alt-Ergo proved the false Goal, and the Worker signed that. Any peer can
/// send such a Job to a Coordinator.
#[test]
fn a_worker_does_not_start_a_solver_with_an_option_that_reads_a_file() {
    let Some(e) = env() else { return };
    let s = setup(&e, "race-prelude");
    let prelude = s.dir.join("axioms.ae");
    fs::write(&prelude, "axiom a: false\n").unwrap();
    let options = format!("options = [\"--prelude={}\"]\n", prelude.display());
    fs::write(
        s.dir.join("dp.toml"),
        format!(
            "[portfolio]\nuse = \"tuned\"\n{}{}",
            solver_configurations::entry("one", "alt-ergo", &options),
            solver_configurations::declared("tuned", &["one"]),
        ),
    )
    .unwrap();
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    // No Goal is proved by a Worker, and the false one by nobody.
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("Goal Arith.Wrong: ✘"), "{stderr}");
    let found = entries(&s);
    assert!(found.iter().all(|f| f.replay.iter().all(|r| !matches!(r.place, dp_formats::proofjson::Place::Worker(_)))), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R2.1 criterion 6 and R2.3 criterion 1 with every field of a
/// Solver_Configuration that a race runs: the winner's seed, options and
/// steps are in the proof file as they are declared, and the Replay_Tool runs
/// the solver with them. `ci/replay` replays the Session again without a
/// network.
// P-ID: P2.1.2, P2.3.1, P2.3.4
#[test]
fn a_winner_is_recorded_and_replayed_with_its_whole_configuration() {
    let Some(e) = env() else { return };
    let s = setup(&e, "race-winner");
    // Whichever member wins, it has a seed, options and a step of its own.
    let more = |seed: u64, option: &str| format!("seed = {seed}\noptions = [\"{option}\"]\npipeline = [\"inline_trivial\"]\n");
    fs::write(
        s.dir.join("dp.toml"),
        format!(
            "[portfolio]\nuse = \"tuned\"\n{}{}{}",
            solver_configurations::entry("one", "z3", &more(11, "smt.arith.solver=2")),
            solver_configurations::entry("two", "z3", &more(12, "smt.arith.solver=6")),
            solver_configurations::declared("tuned", &["one", "two"]),
        ),
    )
    .unwrap();
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("Theory arith.Arith: ✘ (2/3)"), "{stderr}");
    let winners: Vec<_> = entries(&s).into_iter().flat_map(|entry| entry.replay).collect();
    assert_eq!(winners.len(), 2, "{stderr}");
    for w in &winners {
        let (seed, option) = if w.config.name == "one" { (11, "smt.arith.solver=2") } else { (12, "smt.arith.solver=6") };
        assert_eq!((w.seed, w.prover.as_str()), (Some(seed), "z3"), "{w:?}");
        assert_eq!(w.config.options, [option], "{w:?}");
        assert_eq!(w.config.pipeline, ["inline_trivial"], "{w:?}");
        assert_eq!(w.absent(), None, "{w:?}");
    }
    let report = s.dir.join("replay-report");
    let replay = Command::new(e.bin.join("dp-replay"))
        .args(["--no-autodetect", "--no-autoload", "arith.mlw"])
        .current_dir(&s.dir)
        .env("WHY3CONFIG", &e.why3_conf)
        .env("DP_WHY3FIND", &e.why3find)
        .env("DP_LOCK", &e.lock)
        .env("DP_REPLAY_REPORT", &report)
        .output()
        .unwrap();
    let text = String::from_utf8_lossy(&replay.stdout);
    assert_eq!(replay.status.code(), Some(0), "{text}");
    assert!(text.contains("2 confirmed, 0 not confirmed"), "{text}");
    let json = fs::read_to_string(&report).unwrap();
    assert_eq!(json.matches("smt.arith.solver=").count(), 2, "{json}");
    fs::remove_file(report).unwrap();
    s.keep_session(&e.lock);
    fs::remove_dir_all(&s.dir).unwrap();
}
