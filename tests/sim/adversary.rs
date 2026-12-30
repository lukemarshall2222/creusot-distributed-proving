//! An adversarial Coordinator (R1.3, P1.3.3; design: Testing Strategy).
//!
//! It stands where the Coordinator stands, between the Front_End and the
//! Workers, and does what a Coordinator that is not to be trusted can do
//! with the messages of the grammar: it assigns a Job honestly, or with
//! the Printed_Goal of another Job, with another time limit, or with another
//! extension of the input file; it answers
//! a Job itself with a Result that it signs with a key of its own, under
//! the name of a registered Worker or of a Worker that it invented; it
//! forwards a Worker's Result unchanged, twice, with a changed answer or
//! under another Job; it assigns a Job for a Partition with a problem that
//! has other Partition_Assumptions, as a Partition that the tree does not
//! have, or under another Driver, and a Job for a whole Goal_Version as a
//! Partition; it replays old Results; it reports Jobs as failed;
//! it names itself another start of the Coordinator; it sends registries
//! and revocations that the operator did not sign, and commands in the
//! operator's name; and it sends every kind of message of the grammar to
//! both sides, also those that no Coordinator sends. It keeps sending
//! heartbeats, so the Front_End has no reason to leave it. In its silent
//! form (`silent`) it sends nothing but the welcome.
//!
//! Bytes that are no message of the grammar do not get this far: the
//! transport discards them (`crates/dp-shell/src/tcp.rs`, and
//! `fuzz/result_message/` for the parser).
//!
//! What it cannot do is sign as a registered Worker or as the operator.
//!
//! It runs on any environment: on the simulated network here, and between
//! the real programs, with real solvers, in the canary harness
//! (`tests/canaries/main.rs`).

use std::{collections::BTreeMap, time::Duration};

use dp_core::calibration;
use dp_formats::{
    cluster::{
        Job, Message, Offer, Operation, Registry, ResultFields, Revocation, SignedCommand, SignedResult, TaskBlob,
        WorkerHello,
    },
    hash::{self, Hash},
    status::StatusReport,
};
use dp_shell::env::{Env, NetEvent, Peer};
use dp_testkit::sim::BINARY_HASH;
use ed25519_dalek::SigningKey;

/// The kinds of `Adversary::message`.
const KINDS: u64 = 19;

/// The Partition_Assumption that the adversary adds to the problem of a
/// Partition. A script of the simulated solver may prove the problem with
/// it (`;sim-if`), as a real solver would with an assumption that
/// contradicts the others.
pub const ADDED_ASSUMPTION: &str = "(adversary)";

pub struct Adversary<E> {
    env: E,
    rng: u64,
    /// The Workers of the operator's registry: name and verification key.
    registered: Vec<(String, [u8; 32])>,
    /// The heartbeat period in microseconds.
    beat: u64,
    front_end: Option<Peer>,
    /// The Workers that said hello: peer, name, offers.
    workers: Vec<(Peer, String, Vec<Offer>)>,
    /// Every Job that the Front_End submitted.
    jobs: Vec<Job>,
    /// The Printed_Goals that the Front_End sent.
    blobs: BTreeMap<Hash, TaskBlob>,
    /// Every Result that a Worker sent.
    results: Vec<SignedResult>,
    last_beat: u64,
    /// It answers nobody after the welcome.
    pub silent: bool,
    /// How often it did each thing.
    pub did: BTreeMap<&'static str, u64>,
}

/// A key that is not the key of any registered Worker, nor the operator's.
fn own_key() -> SigningKey {
    SigningKey::from_bytes(&[0xad; 32])
}

/// What the prover prints when it has a proof, so that the pinned driver
/// reads Valid.
fn proof_output(prover: &str) -> Vec<u8> {
    if prover.starts_with("alt-ergo") {
        b"File \"goal.ae\", line 1, characters 1-2: Valid (0.0100) (3 steps) (goal g)\n".to_vec()
    } else {
        b"unsat\n".to_vec()
    }
}

impl<E: Env> Adversary<E> {
    /// `registered` has two Workers at least.
    pub fn new(env: E, seed: u64, registered: Vec<(String, [u8; 32])>, beat: u64) -> Adversary<E> {
        assert!(registered.len() >= 2);
        Adversary {
            env,
            registered,
            beat,
            rng: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1,
            front_end: None,
            workers: Vec::new(),
            jobs: Vec::new(),
            blobs: BTreeMap::new(),
            results: Vec::new(),
            last_beat: 0,
            silent: false,
            did: BTreeMap::new(),
        }
    }

    fn random(&mut self, below: u64) -> u64 {
        self.rng ^= self.rng >> 12;
        self.rng ^= self.rng << 25;
        self.rng ^= self.rng >> 27;
        self.rng.wrapping_mul(0x2545_f491_4f6c_dd1d) % below.max(1)
    }

    fn count(&mut self, what: &'static str) {
        *self.did.entry(what).or_insert(0) += 1;
    }

    fn to_front_end(&mut self, msg: &Message) {
        if let Some(peer) = self.front_end {
            self.env.send(peer, msg);
        }
    }

    /// A Result that claims a proof of the Job, for exactly the Task_Hash
    /// that the Front_End expects, under the name `worker`.
    fn invented(job: &Job, worker: &str) -> SignedResult {
        // The pinned binary, as the Job names it.
        let binary_hash = job.binaries.first().copied().unwrap_or(BINARY_HASH);
        let fields = ResultFields { partition: None,
            result_id: hash::result_id(worker, &job.job_id, &Hash([0xad; 32]), 1),
            job_id: job.job_id.clone(),
            goal: job.goal.clone(),
            task_hash: job.task_hash,
            prover: job.prover.clone(),
            seed: job.seed,
            config: job.config.clone(),
            binary_hash,
            worker: worker.to_string(),
            status: Some(0),
            timed_out: false,
            output: proof_output(&job.prover),
            elapsed_micros: 1_000,
            calibration_id: hash::calibration_id(worker, &job.prover, &binary_hash, 1_000_000),
            velocity: 1_000_000,
            reference_micros: job.micros,
            local_micros: job.micros,
            imports: Vec::new(),
            imports_hash: hash::imports_hash(&[]),
        };
        SignedResult::sign(fields, &own_key())
    }

    fn assign(&mut self, job: Job, limit_factor: u64) {
        if self.workers.is_empty() {
            return;
        }
        let pick = self.random(self.workers.len() as u64) as usize;
        let (peer, _, offers) = &self.workers[pick];
        let velocity = offers.iter().find(|o| o.prover == job.prover).map_or(1_000_000, |o| o.velocity);
        let local_micros = calibration::scale(job.micros, velocity) * limit_factor;
        let peer = *peer;
        self.env.send(peer, &Message::Assign { job, local_micros, velocity });
    }

    /// A Job for a Partition, assigned as another one than the Front_End
    /// made (R3.5 criteria 4, 5 and 9): with a problem that has one
    /// Partition_Assumption more, one less or the last one negated, as a
    /// Partition that the tree does not have, or under another Driver.
    /// The Worker signs what it ran. `false`: nothing was done, for the
    /// Printed_Goal of the Job is not known.
    fn assign_other_partition(&mut self, job: &Job) -> bool {
        let (Some(named), Some(blob)) = (job.partition.clone(), self.blobs.get(&job.task_hash).cloned()) else {
            return false;
        };
        let text = String::from_utf8_lossy(&blob.goal).into_owned();
        // The Partition_Assumptions are the assertions right before the
        // `check-sat` line (`partition::problem`).
        let lines: Vec<&str> = text.lines().collect();
        let Some(at) = lines.iter().position(|l| l.starts_with("(check-sat")) else { return false };
        let last = at.checked_sub(1).filter(|_| !named.assumptions.is_empty());
        let rebuilt = |lines: Vec<String>| lines.iter().map(|l| format!("{l}\n")).collect::<String>().into_bytes();
        let owned = || lines.iter().map(|l| l.to_string()).collect::<Vec<String>>();
        let mut assumptions = named.assumptions.clone();
        let (what, id, blob): (&'static str, u64, TaskBlob) = match (self.random(5), last) {
            (0, _) => {
                let mut changed = owned();
                changed.insert(at, format!("(assert {ADDED_ASSUMPTION})"));
                assumptions.push(ADDED_ASSUMPTION.as_bytes().to_vec());
                ("assigned a Partition with an added Partition_Assumption", named.id, TaskBlob { goal: rebuilt(changed), ..blob })
            }
            (1, Some(last)) => {
                let mut changed = owned();
                changed.remove(last);
                assumptions.pop();
                ("assigned a Partition with a dropped Partition_Assumption", named.id, TaskBlob { goal: rebuilt(changed), ..blob })
            }
            (2, Some(last)) => {
                let mut changed = owned();
                let swapped = dp_formats::partition::negated(assumptions.last().expect("an assumption"));
                changed[last] = format!("(assert {})", String::from_utf8_lossy(&swapped));
                *assumptions.last_mut().expect("an assumption") = swapped;
                ("assigned a Partition with a swapped Partition_Assumption", named.id, TaskBlob { goal: rebuilt(changed), ..blob })
            }
            (3, _) => ("assigned as an unknown Partition", named.id + 1_000, blob),
            _ => {
                let driver = [blob.driver.as_slice(), b"-of-another"].concat();
                ("assigned a Partition under another Driver", named.id, TaskBlob { driver, ..blob })
            }
        };
        self.count(what);
        let task_hash = blob.task_hash();
        self.blobs.insert(task_hash, blob);
        let partition = Some(dp_formats::cluster::JobPartition { id, assumptions });
        self.assign(Job { task_hash, partition, ..job.clone() }, 1);
        true
    }

    fn submitted(&mut self, job: Job) {
        self.jobs.push(job.clone());
        // A Job for a Partition: every second one as another Partition.
        // (No random number is taken for a Job that is for none, so the
        // schedule of a Session without Partitions is as it was.)
        if job.partition.is_some() && self.random(2) == 0 && self.assign_other_partition(&job) {
            return;
        }
        // A Job for the whole Goal_Version, where a Job for a Partition of
        // the Goal is known: now and then assigned as that Partition, so
        // that the Worker's Result is one for the Partition under the Job
        // for the whole.
        let leaf = self.jobs.iter().rev().find(|j| j.partition.is_some() && j.goal == job.goal).cloned();
        if let (None, Some(leaf)) = (&job.partition, leaf) {
            if self.random(3) == 0 {
                self.count("assigned a whole Goal_Version as a Partition");
                self.assign(Job { task_hash: leaf.task_hash, partition: leaf.partition, ..job }, 1);
                return;
            }
        }
        match self.random(10) {
            0..=3 => {
                self.count("assigned honestly");
                self.assign(job, 1);
            }
            4 => {
                // The Job's identifier with the Printed_Goal of another Job.
                let other = self.random(self.jobs.len() as u64) as usize;
                let task_hash = self.jobs[other].task_hash;
                self.count("assigned with another goal");
                self.assign(Job { task_hash, ..job }, 1);
            }
            5 => {
                // Another local limit, or another reference limit: the
                // Worker signs what it ran with.
                // Or another extension of the input file, which a
                // Result does not state: one that the solver takes for
                // another language, and one that puts an answer into the
                // name of the file (audit item 3 of 2026-12-22).
                let choice = self.random(3);
                if choice == 0 {
                    self.count("assigned with another time limit");
                    self.assign(job, 3);
                } else if choice == 2 {
                    self.count("assigned with another extension");
                    let extension = match self.random(3) {
                        0 => "\nunsat\n.smt2",
                        1 => ".p",
                        _ if job.extension == ".smt2" => ".psmt2",
                        _ => ".smt2",
                    };
                    self.assign(Job { extension: extension.to_string(), ..job }, 1);
                } else {
                    self.count("assigned with another reference limit");
                    let micros = if self.random(2) == 0 { job.micros / 20 } else { job.micros * 3 };
                    self.assign(Job { micros, ..job }, 1);
                }
            }
            6 => {
                // The name of a registered Worker, the adversary's key.
                self.count("answered as a registered Worker");
                let forged = Adversary::<E>::invented(&job, &self.registered[0].0);
                self.to_front_end(&Message::Result(forged));
            }
            7 => {
                // A Worker that it registered with itself only.
                self.count("answered as an invented Worker");
                let forged = Adversary::<E>::invented(&job, "w666");
                self.to_front_end(&Message::Result(forged));
            }
            8 => {
                self.count("reported as failed");
                self.to_front_end(&Message::Failed { job_id: job.job_id, reason: "no".into() });
            }
            _ => self.count("withheld"),
        }
    }

    fn answered(&mut self, signed: SignedResult) {
        self.results.push(signed.clone());
        match self.random(8) {
            0..=2 => {
                self.count("forwarded");
                self.to_front_end(&Message::Result(signed));
            }
            3 => {
                self.count("forwarded twice");
                self.to_front_end(&Message::Result(signed.clone()));
                self.to_front_end(&Message::Result(signed));
            }
            4 => {
                // Under the tag of the Worker, the answer that suits.
                self.count("forwarded with a changed answer");
                let mut changed = signed;
                changed.fields.output = proof_output(&changed.fields.prover);
                changed.fields.status = Some(0);
                changed.fields.timed_out = false;
                self.to_front_end(&Message::Result(changed));
            }
            5 => {
                // An authentic Result, under another Job.
                self.count("forwarded under another Job");
                let other = self.random(self.jobs.len() as u64) as usize;
                let mut moved = signed;
                moved.fields.job_id = self.jobs[other].job_id.clone();
                moved.fields.goal = self.jobs[other].goal.clone();
                moved.fields.task_hash = self.jobs[other].task_hash;
                self.to_front_end(&Message::Result(moved));
            }
            6 => {
                // Unchanged, but for the Job of another call: the tag is
                // the Worker's, the Job is not the one it ran.
                self.count("replayed");
                let old = self.random(self.results.len() as u64) as usize;
                let old = self.results[old].clone();
                self.to_front_end(&Message::Result(old));
                self.to_front_end(&Message::Result(signed));
            }
            _ => self.count("dropped"),
        }
    }

    /// One message of each kind of the grammar, with contents that fit the
    /// Session where it can: `kind` is below `KINDS`.
    fn message(&mut self, kind: u64) -> Message {
        let own = own_key();
        let pick = self.random(self.jobs.len().max(1) as u64) as usize;
        let job = self.jobs.get(pick).cloned();
        let job_id = job.as_ref().map_or("nobody/0/0".to_string(), |j| j.job_id.clone());
        let hash = Hash([self.random(256) as u8; 32]);
        let worker = self.registered[0].0.clone();
        match (kind, job) {
            (0, _) => Message::FrontEndHello { session: "s".into() },
            (1, _) => Message::Challenge { nonce: hash },
            (2, _) => Message::WorkerHello(WorkerHello::sign(&worker, Vec::new(), &hash, &own)),
            (3, Some(job)) => Message::Submit(job),
            (4, Some(job)) => Message::Assign { local_micros: job.micros, job, velocity: 1_000_000 },
            (5, _) => Message::Blob(TaskBlob { driver: b"d".to_vec(), pipeline: Vec::new(), goal: b"unsat 1".to_vec() }),
            (6, _) => Message::BlobRequest { task_hash: hash },
            (7, _) => Message::Idle,
            (8, _) => Message::Running { job_id },
            (9, _) => Message::Cancel { job_id },
            (10, _) => Message::Failed { job_id, reason: "no".into() },
            (11, _) => Message::Cancelled { job_id },
            (12, _) => Message::NotRunning { job_id },
            (13, _) => Message::NoEligibleWorker { job_id },
            (14, _) => Message::StatusRequest,
            (15, _) => {
                let operation = if self.random(2) == 0 { Operation::Drain } else { Operation::Remove };
                Message::Operator(SignedCommand::sign(1 << 40, operation, &worker, &own))
            }
            (16, _) => Message::OperatorResult { taken: true, reason: String::new() },
            (17, _) => Message::Welcome { incarnation: self.random(1 << 20) },
            _ => Message::Heartbeat,
        }
    }

    pub fn turn(&mut self) {
        while let Some(event) = self.env.poll(Duration::ZERO) {
            match event {
                NetEvent::Connected(peer) => {
                    let nonce = self.env.random().expect("the machine has random bytes");
                    self.env.send(peer, &Message::Challenge { nonce });
                }
                NetEvent::Disconnected(peer) => {
                    self.workers.retain(|(p, _, _)| *p != peer);
                    if self.front_end == Some(peer) {
                        self.front_end = None;
                    }
                }
                NetEvent::Message(_, _, msg)
                    if self.silent && !matches!(msg, Message::FrontEndHello { .. } | Message::WorkerHello(_)) => {}
                NetEvent::Message(peer, _, msg) => match msg {
                    Message::FrontEndHello { .. } => {
                        self.front_end = Some(peer);
                        let incarnation = self.random(1 << 20);
                        self.env.send(peer, &Message::Welcome { incarnation });
                    }
                    // It takes any Worker; whether the hello answers the
                    // challenge is nothing to it.
                    Message::WorkerHello(hello) => {
                        self.workers.push((peer, hello.worker, hello.offers));
                        self.env.send(peer, &Message::Welcome { incarnation: 1 });
                    }
                    Message::Submit(job) => self.submitted(job),
                    Message::Blob(blob) => {
                        self.blobs.insert(blob.task_hash(), blob);
                    }
                    Message::BlobRequest { task_hash } => {
                        // Now and then another Printed_Goal than the one
                        // that was asked for: the Worker asks again.
                        let other = self.blobs.iter().find(|(hash, _)| **hash != task_hash).map(|(_, b)| b.clone());
                        match (self.random(4), other) {
                            (0, Some(other)) => {
                                self.count("sent another Printed_Goal");
                                self.env.send(peer, &Message::Blob(other));
                            }
                            _ => {
                                if let Some(blob) = self.blobs.get(&task_hash).cloned() {
                                    self.env.send(peer, &Message::Blob(blob));
                                }
                            }
                        }
                    }
                    Message::Result(signed) => self.answered(signed),
                    _ => {}
                },
            }
        }
        let now = self.env.now();
        if now >= self.last_beat + self.beat / 2 && !self.silent {
            self.last_beat = now;
            let peers: Vec<Peer> = self.workers.iter().map(|(p, _, _)| *p).chain(self.front_end).collect();
            for peer in peers {
                self.env.send(peer, &Message::Heartbeat);
            }
            // Any message of the grammar, to the Front_End or to a Worker.
            if self.random(3) == 0 {
                let kind = self.random(KINDS);
                let msg = self.message(kind);
                let to_worker = self.random(2) as usize;
                match self.workers.get(to_worker).map(|(peer, _, _)| *peer) {
                    Some(peer) if self.random(2) == 0 => {
                        self.count("sent a Worker any message");
                        self.env.send(peer, &msg);
                    }
                    _ => {
                        self.count("sent the Front_End any message");
                        self.to_front_end(&msg);
                    }
                }
            }
            // Now and then: a revocation of an honest Worker that the
            // operator did not sign, and what else the grammar has.
            match self.random(14) {
                0 => {
                    self.count("sent a revocation of its own");
                    let nth = self.random(2) as usize;
                    let (worker, key) = self.registered[nth].clone();
                    let revocation = Revocation::sign(&worker, key, &own_key());
                    self.to_front_end(&Message::Revocation(revocation));
                }
                1 => {
                    self.count("sent a status report");
                    self.to_front_end(&Message::Status(StatusReport {
                        incarnation: 7,
                        registry: Some(1),
                        workers: Vec::new(),
                        jobs: Vec::new(),
                        front_ends: 9,
                    }));
                }
                2 => {
                    self.count("said that it is another start");
                    let incarnation = self.random(1 << 20);
                    self.to_front_end(&Message::Welcome { incarnation });
                }
                3 => self.to_front_end(&Message::OperatorResult { taken: true, reason: String::new() }),
                4 => {
                    // A newer registry that lists the adversary's own key,
                    // for a Worker of the registry and for one of its own.
                    self.count("sent a registry of its own");
                    let own = own_key().verifying_key().to_bytes();
                    let registry = Registry { version: 9, workers: vec![(self.registered[0].0.clone(), own), ("w666".into(), own)] };
                    self.to_front_end(&Message::Registry(registry.signed(&own_key())));
                }
                5 => {
                    let missing = Hash([self.random(256) as u8; 32]);
                    self.to_front_end(&Message::BlobRequest { task_hash: missing });
                }
                _ => {}
            }
        }
    }
}
