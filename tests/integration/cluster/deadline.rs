//! When the time limit of a Goal passes, the Goal has its Verdict and no
//! solver that ran for it is left (R1.5 criterion 9, P1.5.14; Property 11).

use super::*;
use stub::{stub, Stub, STUBBORN};

/// The working value of `<TBD-45>`.
const BOUND: Duration = Duration::from_secs(2);
/// Long enough for the Calibration that comes before a local run.
const GOAL_SECONDS: u64 = 10;

fn hanging_project(name: &str) -> Option<(Env, Setup, Stub)> {
    let e = env()?;
    let s = setup(&e, name);
    let (e, stub) = stub(&e, &s);
    s.project(&format!("module Arith\n  use int.Int\n  goal Hang: forall x: int. x + {STUBBORN} = {STUBBORN} + x\nend\n"), &["alt-ergo"], 60.0);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    Some((e, s, stub))
}

fn ends_unresolved(out: &Output, s: &Setup, stub: &Stub, watch: stub::Watch) {
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert_eq!(labels(s), ["unresolved"], "{stderr}");
    assert!(stub.runs("stubborn") >= 1 && stub.runs("child") >= 3, "{:?}", stub.processes());
    stub::wait_until("the process tree has ended", || stub.alive().is_empty());
    let seen = watch.end();
    assert!(!seen.is_empty());
    for (first, last) in seen {
        assert!(last - first < Duration::from_secs(GOAL_SECONDS) + BOUND, "{:?}", last - first);
    }
}

/// The local runs of the fallback.
#[test]
fn the_goal_limit_ends_the_local_runs_of_the_fallback() {
    let Some((e, s, stub)) = hanging_project("deadline-local") else { return };
    let watch = stub.watch();
    let out = prove_command(&e, &s, free_port())
        .env("DP_FALLBACK", "local")
        .env("DP_GOAL_SECONDS", GOAL_SECONDS.to_string())
        .output()
        .unwrap();
    // A local run ends with the Session at the latest.
    assert!(stub.alive().is_empty(), "{:?}", stub.processes());
    ends_unresolved(&out, &s, &stub, watch);
    fs::remove_dir_all(&s.dir).unwrap();
}

/// The Jobs on Workers: the Front_End cancels them.
#[test]
fn the_goal_limit_ends_the_jobs_on_the_cluster() {
    let Some((e, s, stub)) = hanging_project("deadline-cluster") else { return };
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let watch = stub.watch();
    let out = prove_command(&e, &s, port).env("DP_GOAL_SECONDS", GOAL_SECONDS.to_string()).output().unwrap();
    ends_unresolved(&out, &s, &stub, watch);
    stub::wait_until("no Job is left", || peer::status(&e, port).jobs.is_empty());
    fs::remove_dir_all(&s.dir).unwrap();
}
