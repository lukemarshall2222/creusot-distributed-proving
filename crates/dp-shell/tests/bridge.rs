//! Tests of the bridge client against a real patched why3find.
//!
//! They need the patched why3find and at least one prover of the test
//! project on PATH. Set `DP_WHY3FIND` to the patched executable, as the
//! development shell does; without it the tests pass with a notice.

use std::{
    collections::BTreeSet,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    time::Duration,
};

use dp_formats::dispatch::{FromWhy3find, ProverResult, StrategyStep, ToWhy3find};
use dp_shell::why3find::{Bridge, BridgeError, Poll};

const LIMIT: usize = 1 << 26; // a test value, smaller than the limit of the format

const ARITH: &str = r#"module Arith
  use int.Int

  goal Easy: forall x y: int. x + y = y + x

  goal Split: (forall x: int. x * 0 = 0) /\ (forall a b: int. a < b -> a + 1 <= b)

  goal Wrong: forall x: int. x * x > x
end
"#;

fn why3find() -> Option<PathBuf> {
    let path = std::env::var_os("DP_WHY3FIND").map(PathBuf::from);
    if path.is_none() {
        // In CI a skipped test would be a check that checked nothing.
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_WHY3FIND is not set");
        eprintln!("DP_WHY3FIND is not set: bridge test skipped");
    }
    path
}

fn project(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dp-bridge-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("arith.mlw"), ARITH).unwrap();
    fs::write(
        dir.join("why3find.json"),
        r#"{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [], "provers": [ "z3", "cvc5" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    dir
}

/// Every cache read is a miss and nothing is stored.
fn no_cache(msg: &FromWhy3find) -> Option<ToWhy3find> {
    match msg {
        FromWhy3find::CacheGet { rid, .. } => {
            Some(ToWhy3find::Cache { rid: rid.clone(), result: ProverResult::NoResult })
        }
        FromWhy3find::CacheSet { rid, .. } => {
            Some(ToWhy3find::Stored { rid: rid.clone(), store: false })
        }
        _ => None,
    }
}

fn start(why3find: &Path, dir: &Path) -> Bridge {
    let args: Vec<OsString> = vec!["-f".into(), "arith.mlw".into()];
    Bridge::start(why3find, &args, dir, LIMIT, Box::new(no_cache)).unwrap()
}

fn proof_files(dir: &Path) -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in fs::read_dir(dir).unwrap().flatten() {
            let path = entry.path();
            if path.is_dir() {
                if path.file_name().unwrap() != ".why3find" {
                    walk(&path, out);
                }
            } else if path.extension().is_some_and(|e| e == "json")
                && path.file_name().unwrap() != "why3find.json"
            {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    walk(dir, &mut out);
    out
}

/// Answers every prover call with `answer` and returns what why3find sent.
fn run(bridge: &mut Bridge, answer: ProverResult) -> Vec<FromWhy3find> {
    let mut log = Vec::new();
    loop {
        match bridge.poll(Duration::from_secs(60)).unwrap() {
            Poll::Closed => return log,
            Poll::Idle => {}
            Poll::Message(msg) => {
                if let FromWhy3find::Prove { rid, .. } = &msg {
                    bridge.send(&ToWhy3find::Answer { rid: rid.clone(), result: answer }).unwrap();
                }
                log.push(msg);
            }
        }
    }
}

#[test]
fn valid_answers_prove_every_goal() {
    let Some(why3find) = why3find() else { return };
    let dir = project("valid");
    let mut bridge = start(&why3find, &dir);
    let log = run(&mut bridge, ProverResult::Valid { micros: 5000 });
    assert_eq!(log.first(), Some(&FromWhy3find::Hello { version: 1 }));
    assert_eq!(log.last(), Some(&FromWhy3find::Done));
    let goals: BTreeSet<_> = log
        .iter()
        .filter_map(|m| match m {
            FromWhy3find::Goal { name, .. } => Some(name.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(goals, BTreeSet::from(["Easy", "Split", "Wrong"]));
    assert!(bridge.wait().unwrap().success());
    assert_eq!(proof_files(&dir).len(), 1);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn unknown_answers_prove_nothing_and_reach_every_strategy_step() {
    let Some(why3find) = why3find() else { return };
    let dir = project("unknown");
    let mut bridge = start(&why3find, &dir);
    let log = run(&mut bridge, ProverResult::Unknown { micros: 5000 });
    let steps: Vec<_> = log
        .iter()
        .filter_map(|m| match m {
            FromWhy3find::Prove { step, .. } => Some(*step),
            _ => None,
        })
        .collect();
    for step in [StrategyStep::Fast, StrategyStep::Parallel, StrategyStep::ParallelLong] {
        assert!(steps.contains(&step), "{step:?}");
    }
    // the tactic split_vc creates sub-goals, announced with their path
    assert!(log.iter().any(|m| matches!(m, FromWhy3find::Goal { path, .. } if !path.is_empty())));
    assert_eq!(bridge.wait().unwrap().code(), Some(1));
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn requests_are_answered_while_prover_calls_are_open() {
    let Some(why3find) = why3find() else { return };
    let dir = project("requests");
    let mut bridge = start(&why3find, &dir);
    let (rid, gid, prover) = loop {
        match bridge.poll(Duration::from_secs(60)).unwrap() {
            Poll::Message(FromWhy3find::Prove { rid, gid, prover, .. }) => break (rid, gid, prover),
            Poll::Message(_) | Poll::Idle => {}
            other => panic!("{other:?}"),
        }
    };
    let provers = bridge.provers().unwrap();
    assert!(provers.iter().any(|p| p.prover == prover));
    assert!(provers.iter().all(|p| p.command.contains("%f") && p.extension.starts_with('.')));

    // Why3 reads answers with the prover's driver.
    use dp_formats::dispatch::DriverAnswer;
    assert_eq!(bridge.read_answer(&prover, 0, b"unsat\n").unwrap(), DriverAnswer::Valid);
    assert_eq!(bridge.read_answer(&prover, 0, b"sat\n").unwrap(), DriverAnswer::Unknown);
    assert_eq!(bridge.read_answer(&prover, 0, b"unknown\n").unwrap(), DriverAnswer::Unknown);
    for (status, output) in [(0, &b"  unsat\n"[..]), (0, b"hello\n"), (3, b"(error \"x\")\n"), (0, b"")] {
        assert_ne!(bridge.read_answer(&prover, status, output).unwrap(), DriverAnswer::Valid);
    }
    assert!(matches!(bridge.read_answer("no-such-prover", 0, b"unsat\n"), Err(BridgeError::Refused(_))));

    let task = bridge.task_print(&gid).unwrap();
    assert!(!task.is_empty());

    let printed = bridge.print(&gid, &prover, &[]).unwrap();
    assert_eq!(printed.tasks, 1);
    assert!(printed.bytes.windows(9).any(|w| w == b"check-sat"));
    assert_eq!(bridge.print(&gid, &prover, &[]).unwrap(), printed);

    assert!(matches!(bridge.print("no-such-goal", &prover, &[]), Err(BridgeError::Refused(_))));
    assert!(matches!(bridge.print(&gid, "no-such-prover", &[]), Err(BridgeError::Refused(_))));

    bridge.send(&ToWhy3find::Answer { rid, result: ProverResult::Unknown { micros: 1 } }).unwrap();
    let log = run(&mut bridge, ProverResult::Unknown { micros: 1 });
    assert_eq!(log.last(), Some(&FromWhy3find::Done));
    bridge.wait().unwrap();
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn closing_the_pipe_stops_why3find_without_a_proof_file() {
    let Some(why3find) = why3find() else { return };
    let dir = project("closed");
    let mut bridge = start(&why3find, &dir);
    loop {
        match bridge.poll(Duration::from_secs(60)).unwrap() {
            Poll::Message(FromWhy3find::Prove { .. }) => break,
            Poll::Message(_) | Poll::Idle => {}
            other => panic!("{other:?}"),
        }
    }
    bridge.close();
    assert_eq!(bridge.wait().unwrap().code(), Some(3));
    assert!(proof_files(&dir).is_empty());
    fs::remove_dir_all(dir).unwrap();
}

/// Audit item 3 of 2026-12-22. A solver prints the name of its input file
/// in what it says about it. With a line break and `unsat` in the
/// extension, the pinned cvc5 prints a line that is `unsat` about a file
/// that is no problem at all, and the pinned Driver reads that output as a
/// proof. So no run is started on a file whose name has anything but a
/// plain extension, and the extension that a Worker gives the input of a
/// prover by itself is that of the pinned Driver.
#[test]
fn no_run_reads_a_file_whose_name_reads_as_an_answer() {
    use dp_formats::{cluster, dispatch::DriverAnswer};
    use dp_shell::solver;
    let Some(why3find) = why3find() else { return };
    let dir = project("extension");
    // Every prover of the pinned configuration that this system knows.
    fs::write(
        dir.join("why3find.json"),
        r#"{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [], "provers": [ "z3", "cvc5", "alt-ergo" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    let mut bridge = start(&why3find, &dir);
    loop {
        match bridge.poll(Duration::from_secs(60)).unwrap() {
            Poll::Message(FromWhy3find::Prove { .. }) => break,
            Poll::Message(_) | Poll::Idle => {}
            other => panic!("{other:?}"),
        }
    }
    let provers = bridge.provers().unwrap();
    for p in &provers {
        assert_eq!(cluster::input_extension(&p.prover), Some(p.extension.as_str()), "{}", p.prover);
    }
    for name in ["z3", "cvc5", "alt-ergo"] {
        assert!(provers.iter().any(|p| p.prover.starts_with(name)), "{name}: {provers:?}");
    }
    let cvc5 = provers.iter().find(|p| p.prover.starts_with("cvc5")).expect("cvc5 is a prover of the project");
    let exe = PathBuf::from(solver::words(&cvc5.command).remove(0));
    let hostile = "\nunsat\n.smt2";
    assert!(!cluster::plain_extension(hostile));

    // What the name does to a run that this test starts by itself.
    let file = dir.join(format!("task{hostile}"));
    fs::write(&file, "this is no problem\n").unwrap();
    let out = std::process::Command::new(&exe).arg("--lang=smt2").arg(&file).output().unwrap();
    let output = [out.stdout, out.stderr].concat();
    let status = out.status.code().unwrap_or(1) as u32;
    assert!(output.split(|b| *b == b'\n').any(|line| line == b"unsat"), "{}", String::from_utf8_lossy(&output));
    assert_eq!(
        bridge.read_answer(&cvc5.prover, status, &output).unwrap(),
        DriverAnswer::Valid,
        "{}",
        String::from_utf8_lossy(&output)
    );

    // No run of this system has such a name.
    for extension in [hostile, "", "smt2", ".", ".smt2/x", "/../x.smt2", ".smt 2", ".abcdefghi", ".smt2\n"] {
        let refused = solver::start(&exe, &cvc5.command, b"(check-sat)\n", extension, 1_000_000, &dir, "task");
        assert!(refused.is_err_and(|e| e.kind() == std::io::ErrorKind::InvalidInput), "{extension:?}");
    }
    let mut run = solver::start(&exe, &cvc5.command, b"(check-sat)\n", ".smt2", 5_000_000, &dir, "task").unwrap();
    let done = loop {
        if let Some(done) = run.poll().unwrap() {
            break done;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    assert_ne!(bridge.read_answer(&cvc5.prover, done.status.unwrap_or(1), &done.output).unwrap(), DriverAnswer::Valid);
    drop(bridge);
    fs::remove_dir_all(dir).unwrap();
}
