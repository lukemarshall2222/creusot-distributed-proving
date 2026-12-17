//! Messages of the dp protocol (Properties 3 and 34): every kind, with
//! Jobs of both kinds, signed Results, operator commands, Worker
//! registries, revocations and the status report.

use dp_formats::{cluster::*, hash::Hash, status::{JobPlace, JobStatus, StatusReport, WorkerStatus}};
use proptest::prelude::*;

use super::result::{blob, configuration, fields, key, text as s};

fn hashes() -> impl Strategy<Value = Vec<Hash>> {
    proptest::collection::vec(any::<[u8; 32]>().prop_map(Hash), 0..3)
}

pub fn job() -> impl Strategy<Value = Job> {
    (any::<bool>(), s(), s(), any::<[u8; 32]>(), s(), hashes(), any::<[u8; 32]>(), s(), any::<u64>(), (any::<Option<u64>>(), configuration())).prop_map(
        |(certify, job_id, goal, goal_hash, prover, binaries, task_hash, extension, micros, (seed, config))| Job {
            kind: if certify { JobKind::Certify } else { JobKind::Prove },
            job_id,
            goal,
            goal_hash: Hash(goal_hash),
            prover,
            binaries,
            task_hash: Hash(task_hash),
            extension,
            micros,
            seed,
            config,
        },
    )
}

pub fn command() -> impl Strategy<Value = SignedCommand> {
    (any::<u64>(), 0usize..3, s(), key()).prop_map(|(serial, op, worker, key)| {
        SignedCommand::sign(serial, [Operation::Register, Operation::Drain, Operation::Remove][op], &worker, &key)
    })
}

pub fn offers() -> impl Strategy<Value = Vec<Offer>> {
    proptest::collection::vec((s(), any::<[u8; 32]>(), any::<u64>()), 0..4).prop_map(|offers| {
        offers.into_iter().map(|(prover, binary, velocity)| Offer { prover, binary: Hash(binary), velocity }).collect()
    })
}

/// A Worker registry: some identities, each with one key.
pub fn registry() -> impl Strategy<Value = Registry> {
    (any::<u64>(), proptest::collection::btree_map(s(), any::<[u8; 32]>(), 0..5))
        .prop_map(|(version, workers)| Registry { version, workers: workers.into_iter().collect() })
}

/// The revocation of any credential.
pub fn revocation() -> impl Strategy<Value = Revocation> {
    (s(), any::<[u8; 32]>(), key()).prop_map(|(worker, credential, operator)| Revocation::sign(&worker, credential, &operator))
}

/// A status report of any content, also one that no Coordinator writes.
pub fn status_report() -> impl Strategy<Value = StatusReport> {
    let flags = || (any::<bool>(), any::<bool>(), any::<bool>(), any::<bool>());
    let worker = (s(), flags(), any::<u64>(), offers()).prop_map(
        |(worker, (connected, eligible, drained, revoked), running, offers)| WorkerStatus {
            worker, connected, eligible, drained, revoked, running, offers,
        },
    );
    let place = prop_oneof![Just(JobPlace::Queued), Just(JobPlace::NoEligibleWorker), s().prop_map(JobPlace::Running)];
    let job = (s(), s(), any::<[u8; 32]>(), s(), hashes(), any::<Option<u64>>(), any::<u64>(), place).prop_map(
        |(job_id, goal, goal_hash, prover, binaries, seed, micros, place)| JobStatus {
            job_id, goal, goal_hash: Hash(goal_hash), prover, binaries, seed, micros, place,
        },
    );
    (
        any::<u64>(), any::<Option<u64>>(), proptest::collection::vec(worker, 0..3), proptest::collection::vec(job, 0..3),
        any::<u64>(),
    )
        .prop_map(|(incarnation, registry, workers, jobs, front_ends)| StatusReport {
            incarnation, registry, workers, jobs, front_ends,
        })
}

pub fn envelope() -> impl Strategy<Value = Envelope> {
    (any::<u64>(), message()).prop_map(|(id, message)| Envelope { id, message })
}

pub fn message() -> impl Strategy<Value = Message> {
    prop_oneof![
        s().prop_map(|session| Message::FrontEndHello { session }),
        any::<[u8; 32]>().prop_map(|nonce| Message::Challenge { nonce: Hash(nonce) }),
        (s(), offers(), any::<[u8; 32]>(), key()).prop_map(|(worker, offers, nonce, key)| {
            Message::WorkerHello(WorkerHello::sign(&worker, offers, &Hash(nonce), &key))
        }),
        (blob(), blob(), blob())
            .prop_map(|(driver, pipeline, goal)| Message::Blob(TaskBlob { driver, pipeline, goal })),
        any::<[u8; 32]>().prop_map(|hash| Message::BlobRequest { task_hash: Hash(hash) }),
        Just(Message::Heartbeat),
        Just(Message::Idle),
        s().prop_map(|job_id| Message::Running { job_id }),
        s().prop_map(|job_id| Message::NoEligibleWorker { job_id }),
        Just(Message::StatusRequest),
        any::<u64>().prop_map(|incarnation| Message::Welcome { incarnation }),
        status_report().prop_map(Message::Status),
        command().prop_map(Message::Operator),
        (registry(), key()).prop_map(|(registry, key)| Message::Registry(registry.signed(&key))),
        revocation().prop_map(Message::Revocation),
        (any::<bool>(), s()).prop_map(|(taken, reason)| Message::OperatorResult { taken, reason }),
        job().prop_map(Message::Submit),
        (job(), any::<u64>(), any::<u64>())
            .prop_map(|(job, local_micros, velocity)| Message::Assign { job, local_micros, velocity }),
        s().prop_map(|job_id| Message::Cancel { job_id }),
        (fields(), key()).prop_map(|(f, k)| Message::Result(SignedResult::sign(f, &k))),
        (s(), s()).prop_map(|(job_id, reason)| Message::Failed { job_id, reason }),
        s().prop_map(|job_id| Message::Cancelled { job_id }),
        s().prop_map(|job_id| Message::NotRunning { job_id }),
    ]
}
