//! Workers that calibrate their provers run with scaled time limits (R1.4).

use super::*;

/// R1.4: a calibrated Worker runs with the limit that its own Calibration
/// gives, and signs both; the Front_End recomputes the limit.
#[test]
fn calibrated_workers_run_with_scaled_limits() {
    use dp_formats::proofjson::{DpEntry, Place};
    let Some(e) = env() else { return };
    let s = setup(&e, "calibrated");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let (_workers, offers) = start_workers_with(&e, &s, port, true);
    // Both provers were calibrated: the offer states a speed for each.
    for line in &offers {
        assert!(line.contains("alt-ergo@ x") && line.contains("z3@ x"), "{line}");
    }
    // They are measurements, and not the speed 1 of a prover that nobody
    // measured.
    let report = peer::status(&e, port);
    for offer in report.workers.iter().flat_map(|w| &w.offers).filter(|o| o.prover == "alt-ergo@" || o.prover == "z3@") {
        assert!(offer.velocity > 0 && offer.velocity != 1_000_000, "{offer:?}");
    }
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(all_from_workers(&stderr, 2), "{stderr}");
    assert!(!stderr.contains("discarded"), "{stderr}");
    // The replay fields of each proof carry the Worker's Calibration and a
    // local limit that is the reference limit scaled by it.
    let proofs = proofs(&s);
    let mut seen = 0;
    for line in proofs.lines().filter(|l| l.contains("\"dp\"")) {
        let member = line.split('"').nth(3).unwrap();
        let entry = DpEntry::from_member(member, 1 << 20).unwrap();
        for replay in &entry.replay {
            assert!(matches!(replay.place, Place::Worker(_)), "{replay:?}");
            let velocity = replay.velocity.unwrap();
            let expected = u128::from(replay.reference_micros) * u128::from(velocity) / 1_000_000;
            assert_eq!(u128::from(replay.local_micros.unwrap()), expected, "{replay:?}");
            seen += 1;
        }
    }
    assert_eq!(seen, 2, "{proofs}");
    s.keep_session(&e.lock);
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R1.4 criterion 5, P1.4.5: a solver that does not stop at its limit is
/// ended with everything that it started, and the answer is timeout.
#[test]
fn a_solver_that_ignores_its_limit_is_ended() {
    let Some(e) = env() else { return };
    let s = setup(&e, "limit");
    let (e, stub) = stub::stub(&e, &s);
    let number = stub::STUBBORN;
    s.project(&format!("module Arith\n  use int.Int\n  goal Hang: forall x: int. x + {number} = {number} + x\nend\n"), &["alt-ergo"], 2.0);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let watch = stub.watch();
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert_eq!(labels(&s), ["timeout"], "{stderr}");
    // The Worker's Result says so; nothing ran here.
    assert!(!stderr.contains("not run on the Cluster"), "{stderr}");
    assert!(stub.alive().is_empty(), "{:?}", stub.processes());
    let seen = watch.end();
    assert!(seen.len() >= 4 && stub.runs("child") == 3 * stub.runs("stubborn"), "{:?}", stub.processes());
    // why3find tries again with twice the time. A solver has until one and a
    // half times its limit to stop by itself; 2 s is the working value of
    // <TBD-33>.
    for (first, last) in seen {
        let ran = last - first;
        assert!(ran > Duration::from_millis(1500) && ran < Duration::from_secs(2 * 3 + 2), "{ran:?}");
    }
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R1.4 criteria 1 and 2: the limit of a Job is scaled with the Calibration
/// of the Worker that runs it, which is relative to one reference profile
/// for all Workers. One of the two machines is slow here.
#[test]
fn each_worker_has_the_limit_of_its_own_calibration() {
    use dp_formats::proofjson::Place;
    let Some(e) = env() else { return };
    let s = setup(&e, "calibrations");
    let (e, _stub) = stub::stub(&e, &s);
    s.project("module Arith\n  use int.Int\n  goal Easy: forall x y: int. x + y = y + x\nend\n", &["alt-ergo"], 5.0);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let address = format!("127.0.0.1:{port}");
    let _guard = start_coordinator(&e, &s, port);
    let why3find = e.why3find.display().to_string();
    let profile = s.reference_profile();
    let calibrated = ["--why3find", why3find.as_str(), "--profile", profile.as_str()];
    let (fast, _) = start_worker(&e, &s, port, "w1", &calibrated, &[]);
    let (slow, _) = start_worker(&e, &s, port, "w2", &calibrated, &[("STUB_WORK", "200000")]);
    let _workers = Guard(vec![fast, slow]);
    let mut offered = Vec::new();
    stub::wait_until("both Workers are there", || {
        offered = peer::status(&e, port).workers.iter().filter_map(|w| Some(w.offers.iter().find(|o| o.prover.starts_with("alt-ergo@"))?.velocity)).collect();
        offered.len() == 2
    });
    assert!(offered[0] * 5 / 4 < offered[1], "{offered:?}");
    // One Session with each Worker: the other one is drained.
    for (serial, worker, other, velocity) in [(1, "w1", "w2", offered[0]), (3, "w2", "w1", offered[1])] {
        let key = s.file("command.key");
        peer::operate(&e, &["register", &address, &key, &serial.to_string(), worker]);
        peer::operate(&e, &["drain", &address, &key, &(serial + 1).to_string(), other]);
        for old in ["why3find.proofs", ".why3find", ".dp-cache"] {
            let _ = fs::remove_dir_all(s.dir.join(old));
        }
        let out = prove(&e, &s, port);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "{stderr}");
        assert!(!stderr.contains("discarded"), "{stderr}");
        let entries = entries(&s);
        assert_eq!((entries.len(), entries[0].replay.len()), (1, 1), "{entries:?}");
        let replay = &entries[0].replay[0];
        assert_eq!(replay.place, Place::Worker(worker.into()));
        assert_eq!(replay.velocity, Some(velocity));
        let scaled = u128::from(replay.reference_micros) * u128::from(velocity) / 1_000_000;
        assert_eq!(replay.local_micros.map(u128::from), Some(scaled), "{replay:?}");
    }
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R1.4 criteria 1, 3 and 4: a Worker whose offer has no usable Calibration
/// for the prover gets no Job until it offers one. The test plays both the
/// Front_End and the Worker.
#[test]
fn a_worker_without_a_calibration_gets_no_job() {
    use peer::{job, offer, status, TestPeer};
    let Some(e) = env() else { return };
    let s = setup(&e, "uncalibrated");
    s.unmodelled("the Front_End and the Worker are the test's own and have no traces");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let key = s.dir.join("w1.key");
    let worker = TestPeer::worker(port, "w1", &key, vec![offer("a@1", "a", 0), offer("b@1", "b", 2_500_000)]);
    let mut front_end = TestPeer::front_end(port, "s");
    let (blob, wanted) = job("s/1/0", "G1", "a@1", &["a"], 4_000_000);
    front_end.send(&Message::Blob(blob));
    front_end.send(&Message::Submit(wanted.clone()));
    front_end.wait("a report that no Worker can run it", |m| *m == Message::NoEligibleWorker { job_id: "s/1/0".into() });
    let report = status(&e, port);
    assert_eq!(report.jobs.len(), 1);
    assert_eq!(report.jobs[0].place, dp_formats::status::JobPlace::NoEligibleWorker);
    assert!(report.workers[0].connected && report.workers[0].running == 0, "{report:?}");
    // It can run the Jobs of its other prover.
    let (blob, other) = job("s/2/0", "G2", "b@1", &["b"], 4_000_000);
    front_end.send(&Message::Blob(blob));
    front_end.send(&Message::Submit(other.clone()));
    let mut worker = worker;
    assert_eq!(worker.assigned(), (other, 10_000_000, 2_500_000));
    // It comes back with a Calibration for the first one: the Job was kept.
    // The Job that it ran goes to it again, after or before.
    drop(worker);
    let mut worker = TestPeer::worker(port, "w1", &key, vec![offer("a@1", "a", 500_000)]);
    assert_eq!(worker.assigned(), (wanted, 2_000_000, 500_000));
    fs::remove_dir_all(&s.dir).unwrap();
}
