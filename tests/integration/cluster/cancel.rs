//! A cancellation ends the solver of a Job and everything that it started
//! (R1.5 criteria 3 to 5, P1.5.8; Property 11).

use super::*;
use stub::{stub, STUBBORN};

/// The working value of `<TBD-2>`.
const BOUND: Duration = Duration::from_secs(2);

/// Alt-Ergo never answers, ignores every signal and has started processes
/// that do the same; Z3 proves the Goal on the other Worker.
#[test]
fn a_cancelled_job_leaves_no_process() {
    let Some(e) = env() else { return };
    let s = setup(&e, "cancel");
    let (e, stub) = stub(&e, &s);
    s.project(&format!("module Arith\n  use int.Int\n  goal Hang: forall x: int. x + {STUBBORN} = {STUBBORN} + x\nend\n"), &["alt-ergo", "z3"], 30.0);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let watch = stub.watch();
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert_eq!(labels(&s), ["proved-standalone"], "{stderr}");
    assert!(stderr.contains("(1 from Workers, 0 Result_Cache hits)"), "{stderr}");
    // The Session does not wait for the Worker, so the test does.
    assert_eq!(stub.runs("stubborn"), 1, "{:?}", stub.processes());
    stub::wait_until("the process tree has ended", || stub.alive().is_empty());
    assert_eq!(stub.runs("child"), 3, "{:?}", stub.processes());
    // Z3 needs a second and its start; the limit of the Job is 30 s.
    let seen = watch.end();
    assert!(!seen.is_empty());
    for (first, last) in seen {
        assert!(last - first < Duration::from_secs(3) + BOUND, "{:?}", last - first);
    }
    // The Worker's trace says when the cancellation arrived and when the
    // Worker reported that the Job had ended. The report is written with
    // the step that receives the cancellation or a later one.
    stub::wait_until("a Worker reported the cancelled Job", || cancelled(&s).is_some());
    let (arrived, reported) = cancelled(&s).unwrap();
    assert!(Duration::from_micros(reported - arrived) < BOUND, "{arrived} {reported}");
    // The Coordinator knows of it, and both Workers are free again.
    stub::wait_until("no Job is left", || peer::status(&e, port).jobs.is_empty());
    fs::remove_dir_all(&s.dir).unwrap();
}

/// The times at which a Worker received the cancellation of a Job that it
/// ran and at which it reported it as cancelled.
fn cancelled(s: &Setup) -> Option<(u64, u64)> {
    for w in ["w1", "w2"] {
        let trace = fs::read(s.traces.join(format!("worker-{w}.1.trace"))).unwrap_or_default();
        // The last record may be half written.
        let Ok(records) = dp_formats::trace::Record::decode_all(&trace, 1 << 26) else { continue };
        let is = |m: &dp_formats::trace::MessageRef, kind: &str| m.kind == kind;
        let Some(to) = records.iter().position(|r| r.sent.iter().any(|m| is(m, "cancelled"))) else { continue };
        let from = records[..=to].iter().rev().find(|r| r.received.as_ref().is_some_and(|m| is(m, "cancel")))?;
        return Some((from.now, records[to].now));
    }
    None
}
