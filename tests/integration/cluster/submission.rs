//! What the Front_End submits and to whom the Coordinator gives it (R1.1
//! criteria 1, 3, 4 and 7).

use super::*;
use dp_formats::{
    proofjson::{DpEntry, Place},
    status::JobPlace,
};
use peer::{hash_of, job, offer, status, TestPeer};

const EASY: &str = "module Arith\n  use int.Int\n  goal Easy: forall x y: int. x + y = y + x\nend\n";

fn places(s: &Setup) -> Vec<Place> {
    entries(s).into_iter().flat_map(|e: DpEntry| e.replay).map(|r| r.place).collect()
}

/// A Why3 configuration of a Worker that has Z3 only.
fn only_z3(e: &Env, s: &Setup) -> Env {
    let conf = fs::read_to_string(&e.why3_conf).unwrap();
    let section = |name: &str| {
        let found = conf.split("[prover]").find(|p| p.contains(&format!("name = \"{name}\"\n")));
        format!("[prover]{}", found.unwrap().split("\n[").next().unwrap())
    };
    let path = s.dir.join("z3.conf");
    fs::write(&path, section("Z3")).unwrap();
    Env { why3_conf: path, ..e.clone() }
}

/// Criterion 1: a Job names the goal path, the Goal_Hash, the prover, its
/// pinned binaries and the reference time limit; criterion 4: the Worker
/// gets the Job as it was submitted. The Worker of the test runs nothing,
/// so the Job is given three times and then proved at home (R1.6 criteria 2
/// and 3).
#[test]
fn a_job_says_what_to_run_and_arrives_unchanged() {
    let Some(e) = env() else { return };
    let s = setup(&e, "submission");
    s.unmodelled("the Worker is the test's own and has no trace");
    s.project(EASY, &["alt-ergo"], 3.0);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let conf = dp_worker_offers(&e, &s);
    let mut worker = TestPeer::worker(port, "w1", &s.dir.join("w1.key"), conf.clone());
    let session = prove_command(&e, &s, port).spawn().unwrap();
    let mut given = Vec::new();
    for k in 0..3 {
        let (job, local_micros, velocity) = worker.assigned();
        assert_eq!((local_micros, velocity), (2 * job.micros, 2_000_000));
        // The operator sees the same Job.
        let report = status(&e, port);
        assert_eq!(report.jobs.len(), 1);
        let seen = &report.jobs[0];
        assert_eq!(seen.place, JobPlace::Running("w1".into()));
        assert_eq!((&seen.job_id, &seen.goal, seen.goal_hash), (&job.job_id, &job.goal, job.goal_hash));
        assert_eq!((&seen.prover, &seen.binaries, seen.micros, seen.seed), (&job.prover, &job.binaries, job.micros, job.seed));
        worker.send(&Message::Failed { job_id: job.job_id.clone(), reason: format!("attempt {k}") });
        given.push(job);
    }
    assert!(given.iter().all(|j| *j == given[0]), "{given:?}");
    let first = &given[0];
    assert!(first.goal.contains("Easy"), "{}", first.goal);
    assert_eq!(first.micros, 3_000_000);
    assert!(first.prover.starts_with("alt-ergo@"), "{}", first.prover);
    assert!(first.binaries.contains(&conf[0].binary), "{first:?}");
    let out = session.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    // The reason of each assignment is in the report of the failure.
    assert!(stderr.contains("(w1: not run, w1: not run, w1: not run)"), "{stderr}");
    assert_eq!(places(&s), [Place::Local], "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// An offer of Alt-Ergo with the pinned binary, at half the speed.
pub fn dp_worker_offers(e: &Env, s: &Setup) -> Vec<dp_formats::cluster::Offer> {
    offers_of(e, s, "Alt-Ergo", "alt-ergo")
}

/// The same of the prover with this name in Why3's configuration and this
/// program. The binary is the one that the environment's PATH has, which
/// may be a stand-in.
pub fn offers_of(e: &Env, s: &Setup, name: &str, program: &str) -> Vec<dp_formats::cluster::Offer> {
    let real = std::env::split_paths(&e.path).map(|d| d.join(program)).find(|p| p.is_file());
    let real = real.unwrap_or_else(|| panic!("{program} is on PATH"));
    let conf = fs::read_to_string(&e.why3_conf).unwrap();
    assert!(conf.contains(&format!("name = {name:?}\n")), "{}", s.dir.display());
    // The key of a prover is its name and the version of the configuration.
    let section = conf.split("[prover]").find(|p| p.contains(&format!("name = {name:?}\n"))).unwrap();
    let version = section.split("\n[").next().unwrap().lines().find_map(|l| l.strip_prefix("version = \"")).map_or("", |v| v.trim_end_matches('"'));
    vec![dp_formats::cluster::Offer {
        prover: format!("{program}@{version}"),
        binary: dp_formats::hash::sha256(&fs::read(real).unwrap()),
        velocity: 2_000_000,
    }]
}

/// Criterion 4: a Job goes only to a Worker that offers its prover.
#[test]
fn a_job_goes_only_to_a_worker_that_offers_its_prover() {
    let Some(e) = env() else { return };
    let s = setup(&e, "offers");
    s.project(EASY, &["alt-ergo"], 5.0);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let (w1, line) = start_worker(&only_z3(&e, &s), &s, port, "w1", &[], &[]);
    let mut workers = Guard(vec![w1]);
    assert!(line.contains("z3@") && !line.contains("alt-ergo@"), "{line}");
    // Criterion 7: nobody can run the Job, the Session hears it, and the
    // Goal is proved here.
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("no Worker is eligible"), "{stderr}");
    assert_eq!(places(&s), [Place::Local], "{stderr}");
    for old in ["why3find.proofs", ".why3find", ".dp-cache"] {
        let _ = fs::remove_dir_all(s.dir.join(old));
    }
    workers.0.push(start_worker(&e, &s, port, "w2", &[], &[]).0);
    stub::wait_until("both Workers are there", || status(&e, port).workers.iter().all(|w| w.eligible));
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(places(&s), [Place::Worker("w2".into())], "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// Criteria 3, 4 and 7 of a Job that stays in the queue: the offer that
/// counts is the last one, and the binary must be one that the Job lists.
#[test]
fn a_job_without_a_worker_stays_queued_until_one_offers_its_binary() {
    let Some(e) = env() else { return };
    let s = setup(&e, "queued");
    s.unmodelled("the Front_End and the Workers are the test's own and have no traces");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let key = s.dir.join("w1.key");
    let mut first = TestPeer::worker(port, "w1", &key, vec![offer("a@1", "another build", 1_000_000), offer("b@1", "b", 1_000_000)]);
    let mut front_end = TestPeer::front_end(port, "s");
    let (blob, wanted) = job("s/1/0", "G", "a@1", &["linux", "mac"], 1_000_000);
    front_end.send(&Message::Blob(blob));
    front_end.send(&Message::Submit(wanted.clone()));
    front_end.wait("a report that no Worker can run it", |m| *m == Message::NoEligibleWorker { job_id: "s/1/0".into() });
    first.never("a Job for another binary was assigned", |m| matches!(m, Message::Assign { .. }));
    assert_eq!(status(&e, port).jobs[0].place, JobPlace::NoEligibleWorker);
    // The same Worker connects again with another offer, which replaces the
    // first one, and gets the Job.
    drop(first);
    let mut again = TestPeer::worker(port, "w1", &key, vec![offer("a@1", "mac", 1_000_000)]);
    assert_eq!(again.assigned().0, wanted);
    let report = status(&e, port);
    let w1 = report.workers.iter().find(|w| w.worker == "w1").unwrap();
    assert_eq!(w1.offers.len(), 1, "{report:?}");
    assert_eq!(w1.offers[0].binary, hash_of("mac"));
    assert_eq!(report.jobs[0].place, JobPlace::Running("w1".into()));
    fs::remove_dir_all(&s.dir).unwrap();
}
