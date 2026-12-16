// Feature: creusot-distributed-proving, Property 6: Easy goals stay local
// P-ID: P1.2.1, P1.2.2

//! What the Local_Fast_Pass proves never reaches the Cluster, and what it
//! does not prove does (R1.2 criteria 1 to 3).
//!
//! A module of the suite `cluster`.

use super::*;
use dp_formats::{proofjson::Place, trace::Record};
use peer::TestPeer;
use std::collections::BTreeSet;
use stub::{stub, SLOW};

/// Easy is proved at once. Slow takes the solver three seconds, longer than
/// the first pass has. Wrong is refuted or given up at once: an answer that
/// is no proof escalates as well (criterion 3).
pub fn theory() -> String {
    format!(
        "module Arith\n  use int.Int\n  goal Easy: forall x y: int. x + y = y + x\n  \
         goal Slow: forall x: int. x + {SLOW} = {SLOW} + x\n  goal Wrong: forall x: int. x * x > x\nend\n"
    )
}

/// The Jobs that the Front_End submitted in the project's last Session.
pub fn submitted(s: &Setup) -> BTreeSet<String> {
    let start = s.starts.borrow()["front-end"];
    let trace = fs::read(s.traces.join(format!("front-end.{start}.trace"))).unwrap();
    let records = Record::decode_all(&trace, 1 << 26).unwrap();
    assert!(!records.is_empty());
    records.iter().flat_map(|r| &r.sent).filter(|m| m.kind == "submit").map(|m| m.about.clone()).collect()
}

/// A Session at the Coordinator of the port, and the Goals of the Jobs that
/// this Worker, the only one, is given. It runs none of them.
pub fn goals_given(worker: &mut TestPeer, mut session: Command) -> (Output, BTreeSet<String>, BTreeSet<String>) {
    let mut session = session.spawn().unwrap();
    let (mut goals, mut jobs) = (BTreeSet::new(), BTreeSet::new());
    let mut failed = |worker: &mut TestPeer| {
        while let Some(Message::Assign { job, .. }) = worker.next(|m| matches!(m, Message::Assign { .. })) {
            worker.send(&Message::Failed { job_id: job.job_id.clone(), reason: "only looking".into() });
            goals.insert(job.goal.rsplit('.').next().unwrap().to_string());
            jobs.insert(job.job_id);
        }
    };
    while session.try_wait().unwrap().is_none() {
        failed(worker);
    }
    failed(worker);
    (session.wait_with_output().unwrap(), goals, jobs)
}

/// With real Workers: the proof of Easy is the Front_End's own, that of
/// Slow a Worker's, and there is one Job for each Goal that escalated.
#[test]
fn a_goal_that_the_first_pass_proves_is_not_submitted() {
    let Some(e) = env() else { return };
    let s = setup(&e, "easy-local");
    s.project_with_fast_pass(&theory(), &["alt-ergo", "z3"], 0.5, 8.0);
    let (e, stub) = stub(&e, &s);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    let found = entries(&s);
    let labels: Vec<&str> = found.iter().map(|f| f.label.as_str()).collect();
    assert_eq!(labels[..2], ["proved-standalone", "proved-standalone"], "{stderr}");
    assert_ne!(labels[2], "proved-standalone");
    assert_eq!(found[0].replay[0].place, Place::Local, "{stderr}");
    assert!(matches!(found[1].replay[0].place, Place::Worker(_)), "{stderr}");
    assert!(!submitted(&s).is_empty(), "{stderr}");
    // Slow ran twice: here, until the limit of the first pass, and there.
    assert_eq!(stub.limits("slow"), [0.5, 8.0]);
    fs::remove_dir_all(&s.dir).unwrap();
}

/// The same from the other side: the only Worker is the test's own, and
/// writes down the Goal of every Job that it is given.
#[test]
fn no_worker_sees_a_goal_that_the_first_pass_proves() {
    let Some(e) = env() else { return };
    let s = setup(&e, "easy-unseen");
    s.unmodelled("the Worker is the test's own and has no trace");
    s.project_with_fast_pass(&theory(), &["alt-ergo", "z3"], 0.5, 8.0);
    let (e, _stub) = stub(&e, &s);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let offers = submission::dp_worker_offers(&e, &s);
    let mut worker = TestPeer::worker(port, "w1", &s.dir.join("w1.key"), offers);
    // It offers Alt-Ergo only: the Jobs for Z3 stay in the queue, or end
    // without having run.
    let (out, goals, jobs) = goals_given(&mut worker, prove_command(&e, &s, port));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(goals, ["Slow", "Wrong"].map(String::from).into(), "{stderr}");
    assert!(jobs.is_subset(&submitted(&s)), "{stderr}");
    // The Worker ran nothing, so both Goals were decided here in the end.
    assert_eq!(labels(&s)[..2], ["proved-standalone", "proved-standalone"], "{stderr}");
    // A second Session finds the proof of Easy in the Result_Cache, and no
    // Worker sees that Goal (criterion 4, P1.2.3). Slow has a stored proof by
    // one prover; the call of the other one may come first, and why3find
    // looks a prover call up and not a Goal, so its Job may go out.
    fs::remove_dir_all(s.dir.join("why3find.proofs")).unwrap();
    let (out, goals, _) = goals_given(&mut worker, prove_command(&e, &s, port));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!goals.contains("Easy"), "{goals:?}: {stderr}");
    assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers, "), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}
