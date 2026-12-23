//! The messages of the dp protocol (R7.10): what arrives on a connection at
//! the Coordinator, at a Worker and at the Front_End, each with the
//! identifier that its sender gave it.
//!
//! - A message that decodes encodes to the value that it was decoded from,
//!   and decodes again to itself: no two byte strings are one message.
//! - With its identifier it is read as the same message.
//! - The Task_Hash of a Printed_Goal that arrives is computed from its
//!   bytes, so one blob never stands for another.

use dp_formats::{
    cluster::{
        Envelope, Job, JobKind, JobRegistration, Message, Offer, Operation, Registry, Revocation, SignedCommand, TaskBlob,
        WorkerHello,
    },
    hash::{task_hash, Hash},
    provenance::LemmaMessage,
    sexp,
};
use ed25519_dalek::SigningKey;

fn key() -> SigningKey {
    SigningKey::from_bytes(&[5; 32])
}

pub fn run(data: &[u8]) {
    let Ok(value) = sexp::parse(data, crate::LIMIT) else { return };
    assert_eq!(sexp::print(&value), data, "the parser accepted a print that is not canonical");
    if let Ok(envelope) = Envelope::decode(&value) {
        assert_eq!(envelope.encode(), value, "two encodings of one message");
        assert_eq!(Message::decode(&envelope.message.encode()).as_ref(), Ok(&envelope.message));
        assert!(Message::decode(&value).is_err(), "a message with its identifier is a message without one");
    }
    let Ok(message) = Message::decode(&value) else { return };
    assert_eq!(message.encode(), value, "two encodings of one message");
    assert_eq!(Message::decode(&value).as_ref(), Ok(&message));
    let envelope = Envelope { id: data.len() as u64, message };
    assert_eq!(Envelope::decode(&envelope.encode()).as_ref(), Ok(&envelope));
    if let Message::Blob(blob) = &envelope.message {
        assert_eq!(blob.task_hash(), task_hash(&blob.goal, &blob.driver, &blob.pipeline));
    }
}

fn messages() -> Vec<Message> {
    let job = Job { partition: None,
        kind: JobKind::Prove,
        job_id: "s1/7/0".into(),
        goal: "a.mlw/T/g".into(),
        goal_hash: Hash([6; 32]),
        prover: "z3@4.13".into(),
        binaries: vec![Hash([2; 32]), Hash([4; 32])],
        task_hash: Hash([1; 32]),
        extension: ".smt2".into(),
        micros: 5_000_000,
        seed: None,
        config: Default::default(),
        sharing: Some(dp_formats::cluster::JobSharing { session: "s1".into(), base_task_hash: Hash([1; 32]), group: None, import: true }),
    };
    let job_id = || "s1/7/0".to_string();
    let offers = vec![Offer { prover: "z3@4.13".into(), binary: Hash([2; 32]), velocity: 1_000_000 }];
    let registry = Registry { version: 2, workers: vec![("w1".into(), [7; 32])] };
    let lemma = LemmaMessage { text: b"(= x y)".to_vec(), record: b"(provenance-record)".to_vec(), id: Hash([8; 32]), tag: [9; 64] };
    vec![
        Message::FrontEndHello { session: "s1".into() },
        Message::Challenge { nonce: Hash([8; 32]) },
        Message::WorkerHello(WorkerHello::sign("w1", offers, &Hash([8; 32]), &key())),
        Message::Submit(job.clone()),
        Message::Blob(TaskBlob { driver: b"driver".to_vec(), pipeline: b"inline_trivial".to_vec(), goal: b"(assert false)\n(check-sat)\n".to_vec() }),
        Message::BlobRequest { task_hash: Hash([1; 32]) },
        Message::Assign { job: Job { kind: JobKind::Certify, seed: Some(1), ..job }, local_micros: 9, velocity: 2 },
        Message::Heartbeat,
        Message::Idle,
        Message::Running { job_id: job_id() },
        Message::NoEligibleWorker { job_id: job_id() },
        Message::Cancel { job_id: job_id() },
        Message::Cancelled { job_id: job_id() },
        Message::NotRunning { job_id: job_id() },
        Message::Failed { job_id: job_id(), reason: "not run".into() },
        Message::StatusRequest,
        Message::Status(crate::status_report::report()),
        Message::Welcome { incarnation: 2 },
        Message::Operator(SignedCommand::sign(4, Operation::Drain, "w1", &key())),
        Message::OperatorResult { taken: false, reason: "no".into() },
        Message::Registry(registry.signed(&key())),
        Message::Revocation(Revocation::sign("w1", [7; 32], &key())),
        // The messages of the Lemma_Pool.
        Message::PoolRegister(JobRegistration {
            job_id: "s1/7/0".into(),
            session: "s1".into(),
            goal: "a.mlw/T/g".into(),
            goal_hash: Hash([6; 32]),
            base_task_hash: Hash([1; 32]),
            driver_hash: vec![2; 32],
            pipeline_hash: vec![3; 32],
            group: Some("a.mlw/T".into()),
            import: true,
        }),
        Message::PoolJobEnd { job_id: "s1/7/0".into() },
        Message::SessionEnd { session: "s1".into() },
        Message::SessionDrop { session: "s1".into() },
        Message::PoolLemma(lemma.clone()),
        Message::PoolForward { job_id: "s1/7/1".into(), lemma: lemma.clone() },
        Message::PoolRead { session: "s1".into(), id: lemma.id },
        Message::PoolMissing { id: lemma.id },
        Message::PoolFound(lemma),
    ]
}

pub fn seeds() -> Vec<Vec<u8>> {
    let mut seeds = crate::result_message::seeds();
    for (id, message) in (1u64..).zip(messages()) {
        // Every other one as it is on a connection.
        seeds.push(sexp::print(&if id % 2 == 0 { message.encode() } else { Envelope { id, message }.encode() }));
    }
    seeds
}
