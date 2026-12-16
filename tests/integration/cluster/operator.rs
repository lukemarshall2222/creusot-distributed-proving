//! The operator's view of the Cluster and its commands (R1.7).

use super::*;

/// R1.7: the operator sees the Cluster, and a Worker that it revokes is
/// gone: it gets no Job, and no proof comes from it.
#[test]
fn the_operator_sees_the_cluster_and_revokes_a_worker() {
    use dp_formats::proofjson::{DpEntry, Place};
    let Some(e) = env() else { return };
    let s = setup(&e, "operator");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let address = format!("127.0.0.1:{port}");
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let tool = |args: &[&str]| Command::new(e.bin.join("dp-operator")).args(args).output().unwrap();
    let status = || String::from_utf8_lossy(&tool(&["status", &address]).stdout).into_owned();
    let report = status();
    assert!(report.contains("registry version 1: 0 Front_Ends, 2 Workers, 0 queued Jobs, 0 running Jobs"), "{report}");
    for w in ["w1", "w2"] {
        assert!(report.contains(&format!("worker {w}: connected, eligible, not drained, not revoked, runs 0 Jobs, offers ")), "{report}");
    }
    assert!(report.contains("alt-ergo@"), "{report}");
    // The canonical value reads back to the same text (criterion 12).
    let canonical = dp_formats::status::StatusReport::parse(&tool(&["status", &address, "--canonical"]).stdout, 1 << 20).unwrap();
    assert_eq!(canonical.render(), report);
    let file = |name: &str| s.dir.join(name).display().to_string();
    // Commands: the operator command key signs them, and no other key. Each
    // is taken once, and says why when it is not.
    let refused = |args: &[&str], why: &str| {
        let out = tool(args);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains(why), "{why}: {out:?}");
    };
    refused(&["drain", &address, &file("w1.key"), "1", "w2"], "not signed by the operator command key");
    refused(&["drain", &address, &file("operator.key"), "1", "w2"], "not signed by the operator command key");
    refused(&["drain", &address, &file("command.key"), "1", "w9"], "\"w9\" is not registered");
    let taken = tool(&["drain", &address, &file("command.key"), "1", "w2"]);
    assert!(taken.status.success(), "{taken:?}");
    assert!(status().contains("worker w2: connected, not eligible, drained"), "{}", status());
    refused(&["register", &address, &file("command.key"), "1", "w2"], "serial number 1 is not larger");
    assert!(tool(&["register", &address, &file("command.key"), "2", "w2"]).status.success());
    assert!(status().contains("worker w2: connected, eligible, not drained"), "{}", status());
    // A revocation is a file that the operator signing key signed; that key
    // needs no connection.
    for (key, name) in [("command.key", "forged"), ("operator.key", "revocation")] {
        let out = tool(&["revoke", &file(key), "w1", &s.worker_keys[0]]);
        assert!(out.status.success(), "{out:?}");
        fs::write(s.dir.join(name), out.stdout).unwrap();
    }
    refused(&["send", &address, &file("forged")], "not signed by the operator signing key");
    assert!(status().contains("worker w1: connected, eligible"), "{}", status());
    let taken = tool(&["send", &address, &file("revocation")]);
    assert!(taken.status.success(), "{taken:?}");
    let report = status();
    assert!(report.contains("worker w1: not connected, not eligible, not drained, revoked"), "{report}");
    // A key file is never written over.
    refused(&["keygen", &file("operator.key")], "operator.key");
    // A Session started now learns of the revocation and proves with the
    // other Worker.
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("the operator revoked Worker \"w1\""), "{stderr}");
    assert!(all_from_workers(&stderr, 2), "{stderr}");
    for line in proofs(&s).lines().filter(|l| l.contains("\"dp\"")) {
        let entry = DpEntry::from_member(line.split('"').nth(3).unwrap(), 1 << 20).unwrap();
        for replay in entry.replay {
            assert_eq!(replay.place, Place::Worker("w2".into()));
        }
    }
    fs::remove_dir_all(&s.dir).unwrap();
}

/// A project with one Goal that a Worker proves after a while.
fn slow_project(name: &str) -> Option<(Env, Setup, stub::Stub)> {
    let e = env()?;
    let s = setup(&e, name);
    let (e, stub) = stub::stub(&e, &s);
    let number = stub::SLOW;
    s.project(&format!("module Arith\n  use int.Int\n  goal Slow: forall x: int. x + {number} = {number} + x\nend\n"), &["alt-ergo"], 20.0);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    Some((e, s, stub))
}

/// R1.7 criteria 2 to 4: a Worker that is drained while it runs a Job
/// finishes the Job and gets no other one, also after it connects again,
/// until it is registered again.
#[test]
fn a_drained_worker_finishes_its_job() {
    use dp_formats::proofjson::Place;
    let Some((e, s, stub)) = slow_project("drain") else { return };
    let port = free_port();
    let address = format!("127.0.0.1:{port}");
    let _guard = start_coordinator(&e, &s, port);
    let (w1, _) = start_worker(&e, &s, port, "w1", &[], &[]);
    let mut workers = Guard(vec![w1]);
    stub::wait_until("the Worker is there", || peer::status(&e, port).workers[0].eligible);
    let session = prove_command(&e, &s, port).spawn().unwrap();
    assert_eq!(peer::running_on(&e, port), "w1");
    peer::operate(&e, &["drain", &address, &s.file("command.key"), "1", "w1"]);
    let report = peer::status(&e, port);
    let w1 = &report.workers[0];
    assert!(w1.connected && w1.drained && !w1.eligible && w1.running == 1, "{report:?}");
    assert_eq!(report.jobs[0].place, dp_formats::status::JobPlace::Running("w1".into()));
    let out = session.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert_eq!(stub.runs("slow"), 1);
    assert_eq!(entries(&s)[0].replay[0].place, Place::Worker("w1".into()), "{stderr}");
    // It connects again and is still drained.
    workers.0[0].kill().unwrap();
    workers.0[0].wait().unwrap();
    workers.0.push(start_worker(&e, &s, port, "w1", &[], &[]).0);
    stub::wait_until("the Worker is back", || peer::status(&e, port).workers[0].connected);
    let w1 = &peer::status(&e, port).workers[0];
    assert!(w1.drained && !w1.eligible, "{w1:?}");
    for old in ["why3find.proofs", ".why3find", ".dp-cache"] {
        let _ = fs::remove_dir_all(s.dir.join(old));
    }
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("no Worker is eligible"), "{stderr}");
    assert_eq!(entries(&s)[0].replay[0].place, Place::Local, "{stderr}");
    peer::operate(&e, &["register", &address, &s.file("command.key"), "2", "w1"]);
    assert!(peer::status(&e, port).workers[0].eligible);
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R1.7 criteria 5 and 7: the Job of a Worker whose credential is revoked
/// fails and goes to the other Worker; the revoked one is refused from then
/// on, and no offer of it is kept.
#[test]
fn the_job_of_a_revoked_worker_goes_to_the_other_one() {
    use dp_formats::proofjson::Place;
    let Some((e, s, stub)) = slow_project("revoke") else { return };
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let session = prove_command(&e, &s, port).spawn().unwrap();
    let revoked = peer::running_on(&e, port);
    let other = if revoked == "w1" { "w2" } else { "w1" };
    stub::wait_until("the solver runs", || stub.runs("slow") == 1);
    peer::revoke(&e, &s, port, &revoked);
    let out = session.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(stderr.contains(&format!("the operator revoked Worker {revoked:?}")), "{stderr}");
    assert_eq!(stub.runs("slow"), 2, "{:?}", stub.processes());
    assert_eq!(entries(&s)[0].replay[0].place, Place::Worker(other.into()), "{stderr}");
    // The Worker's program tries again five times a second.
    thread::sleep(Duration::from_millis(500));
    let report = peer::status(&e, port);
    let w = report.workers.iter().find(|w| w.worker == revoked).unwrap();
    assert!(w.revoked && !w.connected && !w.eligible && w.offers.is_empty() && w.running == 0, "{w:?}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R1.7 criteria 1, 7, 8, 9 and 12: the status report lists every Worker of
/// the registry and every Job, running, queued and without an eligible
/// Worker; a Worker that a new registry adds is taken from then on.
#[test]
fn the_status_report_lists_every_worker_and_job() {
    use dp_formats::status::JobPlace;
    use peer::{job, offer, status, TestPeer};
    let Some(e) = env() else { return };
    let s = setup(&e, "status");
    s.unmodelled("the Front_End and the Workers are the test's own and have no traces");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let port = free_port();
    let address = format!("127.0.0.1:{port}");
    let _guard = start_coordinator(&e, &s, port);
    let offers = || vec![offer("a@1", "a", 1_500_000)];
    let mut w1 = TestPeer::worker(port, "w1", &s.dir.join("w1.key"), offers());
    let mut stranger = TestPeer::worker(port, "w2", &s.dir.join("w2.key"), offers());
    assert!(stranger.is_refused());
    let mut front_end = TestPeer::front_end(port, "s");
    let jobs = [
        job("s/1/0", "file.M.First", "a@1", &["a", "another"], 2_000_000),
        job("s/2/0", "file.M.Second", "a@1", &["a"], 3_000_000),
        job("s/3/0", "file.M.Third", "c@1", &["c"], 4_000_000),
    ];
    for (blob, job) in &jobs {
        front_end.send(&Message::Blob(blob.clone()));
        front_end.send(&Message::Submit(job.clone()));
    }
    assert_eq!(w1.assigned().0, jobs[0].1);
    front_end.wait("a report that no Worker can run it", |m| *m == Message::NoEligibleWorker { job_id: "s/3/0".into() });
    let report = status(&e, port);
    assert_eq!((report.registry, report.front_ends, report.workers.len(), report.jobs.len()), (Some(1), 1, 1, 3));
    let w = &report.workers[0];
    assert!(w.worker == "w1" && w.connected && w.eligible && !w.drained && !w.revoked && w.running == 1, "{w:?}");
    assert_eq!(w.offers, offers());
    for ((_, job), place) in jobs.iter().zip([JobPlace::Running("w1".into()), JobPlace::Queued, JobPlace::NoEligibleWorker]) {
        let seen = report.jobs.iter().find(|j| j.job_id == job.job_id).unwrap();
        assert_eq!(seen.place, place, "{seen:?}");
        assert_eq!((&seen.goal, seen.goal_hash, &seen.prover, seen.micros), (&job.goal, job.goal_hash, &job.prover, job.micros));
        assert_eq!((&seen.binaries, seen.seed), (&job.binaries, job.seed));
    }
    let text = Command::new(e.bin.join("dp-operator")).args(["status", &address]).output().unwrap();
    let text = String::from_utf8(text.stdout).unwrap();
    assert_eq!(text, report.render());
    for line in [
        "registry version 1: 1 Front_Ends, 1 Workers, 2 queued Jobs, 1 running Jobs",
        "job s/1/0: running on w1, goal file.M.First",
        "job s/2/0: queued, goal file.M.Second",
        "job s/3/0: queued, no eligible Worker, goal file.M.Third",
    ] {
        assert!(text.contains(line), "{line}: {text}");
    }
    // The operator registers the second Worker with a new registry.
    let entries = [format!("w1={}", s.worker_keys[0]), format!("w2={}", s.worker_keys[1])];
    let signed = Command::new(e.bin.join("dp-operator")).args(["sign-registry", &s.file("operator.key"), "2"]).args(&entries).output().unwrap();
    fs::write(s.dir.join("registry-2"), signed.stdout).unwrap();
    peer::operate(&e, &["send", &address, &s.file("registry-2")]);
    let mut w2 = TestPeer::worker(port, "w2", &s.dir.join("w2.key"), offers());
    assert_eq!(w2.assigned().0, jobs[1].1);
    let report = status(&e, port);
    assert_eq!((report.registry, report.workers.len()), (Some(2), 2));
    // A revoked Worker is disconnected and refused, and its offer is gone.
    peer::revoke(&e, &s, port, "w2");
    assert!(w2.is_refused());
    let mut again = TestPeer::worker(port, "w2", &s.dir.join("w2.key"), offers());
    assert!(again.is_refused());
    let w = status(&e, port).workers.into_iter().find(|w| w.worker == "w2").unwrap();
    assert!(w.revoked && !w.connected && !w.eligible && w.offers.is_empty(), "{w:?}");
    fs::remove_dir_all(&s.dir).unwrap();
}
