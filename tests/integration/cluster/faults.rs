//! Results that are not to be believed: an unregistered Worker, and a Coordinator that changes what it forwards (R1.3, R1.6).

use super::*;

#[test]
fn a_worker_with_an_unregistered_key_runs_nothing() {
    let Some(e) = env() else { return };
    let s = setup(&e, "unregistered");
    // The registry lists the Workers' names with other keys: the Workers that
    // connect are not the registered ones.
    let other = run(&e.bin.join("dp-worker"), &["keygen", &s.dir.join("other.key").display().to_string()]);
    sign_registry(&e, &s, &[("w1", &other), ("w2", &other)]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    thread::sleep(Duration::from_millis(300));
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    // The Coordinator refused their hellos, so nothing ran on them: the
    // proofs are those of this machine (R1.7 criterion 7).
    assert!(stderr.contains("no Worker is eligible"), "{stderr}");
    assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers, 0 Result_Cache hits)"), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// A Coordinator that runs the real assignment logic but rewrites every
/// Result on its way to the Front_End: the solver output becomes `unsat`,
/// the tag stays. It also delivers each Result twice.
fn tampering_coordinator(s: &Setup) -> u16 {
    /// The real environment, except that what it sends is tampered with.
    struct Tampering(OsEnv);
    impl dp_shell::store::Files for Tampering {
        fn write_dir(&mut self, dir: &std::path::Path, files: &[(&str, &[u8])]) -> std::io::Result<()> {
            self.0.write_dir(dir, files)
        }
        fn append_file(&mut self, path: &std::path::Path, bytes: &[u8]) -> std::io::Result<()> {
            self.0.append_file(path, bytes)
        }
        fn read_file(&mut self, path: &Path) -> std::io::Result<Vec<u8>> {
            self.0.read_file(path)
        }
        fn write_file(&mut self, path: &Path, bytes: &[u8]) -> std::io::Result<()> {
            self.0.write_file(path, bytes)
        }
    }
    impl EnvTrait for Tampering {
        fn now(&self) -> u64 {
            self.0.now()
        }
        fn poll(&mut self, wait: Duration) -> Option<NetEvent> {
            self.0.poll(wait)
        }
        fn connection(&self, peer: Peer) -> String {
            self.0.connection(peer)
        }
        fn send(&mut self, peer: Peer, msg: &Message) -> Option<u64> {
            match msg {
                Message::Result(signed) => {
                    let mut signed = signed.clone();
                    signed.fields.output = b"unsat\n".to_vec();
                    signed.fields.status = Some(0);
                    signed.fields.timed_out = false;
                    let forged = Message::Result(signed);
                    self.0.send(peer, &forged);
                    self.0.send(peer, &forged)
                }
                other => self.0.send(peer, other),
            }
        }
        fn close(&mut self, peer: Peer) {
            self.0.close(peer)
        }
        fn connect(&mut self, address: &str, wait: Duration) -> std::io::Result<Peer> {
            self.0.connect(address, wait)
        }
        fn random(&mut self) -> std::io::Result<dp_formats::hash::Hash> {
            self.0.random()
        }
        fn solver_binary(&mut self, program: &str) -> std::io::Result<(PathBuf, dp_formats::hash::Hash)> {
            self.0.solver_binary(program)
        }
        fn start(&mut self, run: u64, exe: &Path, spec: &dp_shell::env::RunSpec) -> std::io::Result<()> {
            self.0.start(run, exe, spec)
        }
        fn kill(&mut self, run: u64) {
            self.0.kill(run)
        }
        fn finished(&mut self) -> std::io::Result<Vec<(u64, dp_shell::env::RunEnd)>> {
            self.0.finished()
        }
    }
    let mut env = OsEnv::new("dp-tampering-coordinator").unwrap();
    let port = env.listen("127.0.0.1:0").unwrap().port();
    let config = dp_core::coord::Config { silence_limit: 10_000_000, front_end_silence: 10_000_000, beat_period: 2_000_000, retries: 2, serial: 0, incarnation: 0, registry: Vec::new() };
    let registry = fs::read(s.dir.join("registry")).unwrap();
    let key = dp_formats::cluster::from_hex::<32>(&s.operator_key).unwrap();
    let operator = Operator {
        signing: VerifyingKey::from_bytes(&key).ok(),
        registry: Some(dp_formats::cluster::SignedRegistry::parse(&registry, 1 << 20).unwrap()),
        ..Operator::default()
    };
    let mut shell = Shell::new(Tampering(env), config, TraceWriter::off("coordinator"), operator).unwrap();
    thread::spawn(move || loop {
        shell.turn(Duration::from_millis(20)).unwrap();
    });
    port
}

#[test]
fn a_coordinator_that_forges_answers_proves_nothing() {
    let Some(e) = env() else { return };
    let s = setup(&e, "forging");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    s.unmodelled("the Coordinator is the test's own, changes what it forwards and has no trace");
    let port = tampering_coordinator(&s);
    let _workers = start_workers(&e, &s, port);
    thread::sleep(Duration::from_millis(300));
    let out = prove_with_seeds(&e, &s, port, 2);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    // Every forged Result fails its tag; even the true goals stay unproved,
    // and the false goal is not proved.
    assert!(stderr.contains("not signed by a registered Worker"), "{stderr}");
    assert!(stderr.contains("0 proved-standalone Verdicts (0 from Workers, 0 Result_Cache hits)"), "{stderr}");
    assert!(!proofs(&s).contains("\"prover\""));
    fs::remove_dir_all(&s.dir).unwrap();
}

/// A project with one Goal that Alt-Ergo proves after a while: time enough
/// for a fault while the Job runs.
fn slow_project(name: &str) -> Option<(Env, Setup, stub::Stub)> {
    let e = env()?;
    let s = setup(&e, name);
    let (e, stub) = stub::stub(&e, &s);
    let number = stub::SLOW;
    s.project(&format!("module Arith\n  use int.Int\n  goal Slow: forall x: int. x + {number} = {number} + x\nend\n"), &["alt-ergo"], 20.0);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    Some((e, s, stub))
}

/// R1.6 criteria 1 and 2: the Worker that runs a Job is killed, and the
/// other one proves the Goal.
#[test]
fn the_job_of_a_killed_worker_runs_on_the_other_one() {
    use dp_formats::proofjson::Place;
    let Some((e, s, stub)) = slow_project("killed-worker") else { return };
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let mut workers = start_workers(&e, &s, port);
    let session = prove_command(&e, &s, port).spawn().unwrap();
    let victim = peer::running_on(&e, port);
    stub::wait_until("the solver runs", || stub.runs("slow") == 1);
    let (victim, other) = if victim == "w1" { (0, "w2") } else { (1, "w1") };
    workers.0[victim].kill().unwrap();
    workers.0[victim].wait().unwrap();
    let out = session.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert_eq!(stub.runs("slow"), 2, "{:?}", stub.processes());
    let entries = entries(&s);
    assert_eq!(entries[0].replay[0].place, Place::Worker(other.into()), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R1.6 criterion 9, P1.6.7: the Coordinator is killed while a Job runs and
/// starts again with its state file. The Front_End and the Workers connect
/// again, the Front_End submits a new Job, and a Worker proves the Goal.
/// The Session is stopped until the Workers are back: one that is back
/// before them hears that no Worker is eligible, and proves here.
#[test]
fn a_session_survives_a_restart_of_the_coordinator() {
    use dp_formats::proofjson::Place;
    let Some((e, s, _stub)) = slow_project("restart") else { return };
    let port = free_port();
    let state = s.file("state");
    let mut guard = start_coordinator_with(&e, &s, port, &["--state", &state]);
    let _workers = start_workers(&e, &s, port);
    let session = prove_command(&e, &s, port).env("DP_SILENCE_SECONDS", "40").spawn().unwrap();
    let signal = |name: &str| {
        assert!(Command::new("/bin/kill").args([name, &session.id().to_string()]).status().unwrap().success());
    };
    peer::running_on(&e, port);
    let before = peer::status(&e, port).incarnation;
    guard.0[0].kill().unwrap();
    guard.0[0].wait().unwrap();
    signal("-STOP");
    let _guard = start_coordinator_with(&e, &s, port, &["--state", &state]);
    stub::wait_until("the Workers are back", || peer::status(&e, port).workers.iter().all(|w| w.eligible));
    signal("-CONT");
    let out = session.wait_with_output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(peer::status(&e, port).incarnation > before);
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert!(stderr.contains("connecting again"), "{stderr}");
    let entries = entries(&s);
    assert!(matches!(entries[0].replay[0].place, Place::Worker(_)), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// R1.6 criteria 4 to 6, P1.6.6: the Coordinator is gone for good, or stops
/// to say anything, while a Job runs; the fallback option decides.
#[test]
fn a_coordinator_that_goes_silent_leaves_the_goal_to_the_fallback_option() {
    use dp_formats::proofjson::Place;
    for signal in ["-KILL", "-STOP"] {
        for option in ["local", "unresolved"] {
            let case = format!("lost{}-{option}", signal.to_lowercase());
            let Some((e, s, stub)) = slow_project(&case) else { return };
            let port = free_port();
            let guard = start_coordinator(&e, &s, port);
            let workers = start_workers(&e, &s, port);
            let session = prove_command(&e, &s, port)
                .env("DP_FALLBACK", option)
                .env("DP_SILENCE_SECONDS", "2")
                .env("DP_BEAT_SECONDS", "0.5")
                .spawn()
                .unwrap();
            peer::running_on(&e, port);
            stub::wait_until("the solver runs", || stub.runs("slow") == 1);
            let sent = Command::new("/bin/kill").args([signal, &guard.0[0].id().to_string()]).status().unwrap();
            assert!(sent.success());
            // No Worker can prove it at home afterwards.
            let out = session.wait_with_output().unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(stderr.contains(&format!("the Coordinator at 127.0.0.1:{port} is silent")), "{case}: {stderr}");
            let found = entries(&s);
            assert_eq!(found.len(), 1, "{case}: {stderr}");
            if option == "local" {
                assert_eq!(out.status.code(), Some(0), "{case}: {stderr}");
                assert_eq!(found[0].replay[0].place, Place::Local, "{case}: {stderr}");
                assert_eq!(stub.runs("slow"), 2, "{case}");
            } else {
                assert_eq!(out.status.code(), Some(1), "{case}: {stderr}");
                assert_eq!(found[0].label, "unresolved", "{case}: {stderr}");
                assert_eq!(stub.runs("slow"), 1, "{case}");
            }
            drop((guard, workers));
            fs::remove_dir_all(&s.dir).unwrap();
        }
    }
}
