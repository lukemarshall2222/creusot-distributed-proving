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
        fn send(&mut self, peer: Peer, msg: &Message) {
            match msg {
                Message::Result(signed) => {
                    let mut signed = signed.clone();
                    signed.fields.output = b"unsat\n".to_vec();
                    signed.fields.status = Some(0);
                    signed.fields.timed_out = false;
                    let forged = Message::Result(signed);
                    self.0.send(peer, &forged);
                    self.0.send(peer, &forged);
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
