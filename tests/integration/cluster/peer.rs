//! A Front_End or a Worker of the test's own making, which says to a real
//! Coordinator exactly what a test wants, and shows what it answers.

use super::*;
use dp_coordinator::shell::SigningKey;
use dp_formats::{
    cluster::{Job, JobKind, Offer, TaskBlob, WorkerHello},
    hash::Hash,
    status::StatusReport,
};

pub struct TestPeer {
    env: OsEnv,
    peer: Peer,
    got: Vec<Message>,
    pub gone: bool,
}

impl TestPeer {
    fn connect(port: u16) -> TestPeer {
        let mut env = OsEnv::new("dp-test-peer").unwrap();
        let peer = env.connect(&format!("127.0.0.1:{port}"), Duration::from_secs(5)).unwrap();
        TestPeer { env, peer, got: Vec::new(), gone: false }
    }

    pub fn front_end(port: u16, session: &str) -> TestPeer {
        let mut me = TestPeer::connect(port);
        me.send(&Message::FrontEndHello { session: session.into() });
        me.wait("a welcome", |m| matches!(m, Message::Welcome { .. }));
        me
    }

    /// A Worker that says hello with the key in `key` and these offers.
    /// Whether it is taken is for the Coordinator to say.
    pub fn worker(port: u16, id: &str, key: &Path, offers: Vec<Offer>) -> TestPeer {
        let mut me = TestPeer::connect(port);
        let Message::Challenge { nonce } = me.wait("a challenge", |m| matches!(m, Message::Challenge { .. })) else {
            unreachable!()
        };
        let secret = dp_formats::cluster::from_hex::<32>(fs::read_to_string(key).unwrap().trim()).unwrap();
        me.send(&Message::WorkerHello(WorkerHello::sign(id, offers, &nonce, &SigningKey::from_bytes(&secret))));
        me
    }

    pub fn send(&mut self, m: &Message) {
        self.env.send(self.peer, m);
    }

    /// Reads what has arrived, for at most this long.
    fn read(&mut self, wait: Duration) {
        match self.env.poll(wait) {
            Some(NetEvent::Message(_, _, m)) => self.got.push(m),
            Some(NetEvent::Disconnected(_)) => self.gone = true,
            _ => {}
        }
    }

    /// The first message that is meant, which must arrive within 10 s.
    pub fn wait(&mut self, what: &str, meant: impl Fn(&Message) -> bool) -> Message {
        for _ in 0..500 {
            if let Some(k) = self.got.iter().position(&meant) {
                return self.got.remove(k);
            }
            self.read(Duration::from_millis(20));
        }
        panic!("no {what} within 10 s, but {:?}", self.got)
    }

    /// The next message that is meant, if one is there or arrives soon.
    pub fn next(&mut self, meant: impl Fn(&Message) -> bool) -> Option<Message> {
        self.read(Duration::from_millis(20));
        self.got.iter().position(meant).map(|k| self.got.remove(k))
    }

    /// No message that is meant arrives within a second.
    pub fn never(&mut self, what: &str, meant: impl Fn(&Message) -> bool) {
        for _ in 0..50 {
            self.read(Duration::from_millis(20));
        }
        assert!(!self.got.iter().any(meant), "{what}: {:?}", self.got);
    }

    /// Whether the Coordinator closes the connection within 10 s.
    pub fn is_refused(&mut self) -> bool {
        for _ in 0..500 {
            if self.gone {
                return true;
            }
            self.read(Duration::from_millis(20));
        }
        false
    }

    pub fn assigned(&mut self) -> (Job, u64, u64) {
        match self.wait("an assignment", |m| matches!(m, Message::Assign { .. })) {
            Message::Assign { job, local_micros, velocity } => (job, local_micros, velocity),
            _ => unreachable!(),
        }
    }
}

pub fn offer(prover: &str, binary: &str, velocity: u64) -> Offer {
    Offer { prover: prover.into(), binary: dp_formats::hash::sha256(binary.as_bytes()), velocity }
}

/// A Printed_Goal and a Job on it for a binary that only a test offers.
pub fn job(id: &str, goal: &str, prover: &str, binaries: &[&str], micros: u64) -> (TaskBlob, Job) {
    let blob = TaskBlob { driver: b"driver".to_vec(), pipeline: Vec::new(), goal: format!("goal {goal}").into_bytes() };
    let job = Job { partition: None,
        kind: JobKind::Prove,
        job_id: id.into(),
        goal: goal.into(),
        goal_hash: hash_of(goal),
        prover: prover.into(),
        binaries: binaries.iter().map(|b| hash_of(b)).collect(),
        task_hash: blob.task_hash(),
        extension: ".ae".into(),
        micros,
        seed: None,
        config: Default::default(),
        sharing: None,
    };
    (blob, job)
}

pub fn hash_of(text: &str) -> Hash {
    dp_formats::hash::sha256(text.as_bytes())
}

/// What `dp-operator status` reports: the canonical value, which must print
/// to the text that it shows (R1.7 criterion 12).
pub fn status(e: &Env, port: u16) -> StatusReport {
    let address = format!("127.0.0.1:{port}");
    let out = Command::new(e.bin.join("dp-operator")).args(["status", &address, "--canonical"]).output().unwrap();
    assert!(out.status.success(), "{out:?}");
    StatusReport::parse(&out.stdout, 1 << 20).unwrap()
}

/// Runs a command of the operator, which the Coordinator must take.
pub fn operate(e: &Env, args: &[&str]) {
    let out = Command::new(e.bin.join("dp-operator")).args(args).output().unwrap();
    assert!(out.status.success(), "{args:?}: {out:?}");
}

/// Revokes the key of `w1` or `w2`.
pub fn revoke(e: &Env, s: &Setup, port: u16, worker: &str) {
    let key = &s.worker_keys[usize::from(worker == "w2")];
    let signed = Command::new(e.bin.join("dp-operator")).args(["revoke", &s.file("operator.key"), worker, key]).output().unwrap();
    assert!(signed.status.success(), "{signed:?}");
    fs::write(s.dir.join("revocation"), signed.stdout).unwrap();
    operate(e, &["send", &format!("127.0.0.1:{port}"), &s.file("revocation")]);
}

/// Waits until some Job runs, and returns the Worker that runs it.
pub fn running_on(e: &Env, port: u16) -> String {
    let mut found = None;
    stub::wait_until("a Job runs", || {
        found = status(e, port).workers.into_iter().find(|w| w.running > 0).map(|w| w.worker);
        found.is_some()
    });
    found.unwrap()
}
