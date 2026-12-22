//! Provenance_Records and Lemma messages (R3.2 criteria 1, 3, 4 and 7,
//! R7.10): they come from Workers that nobody trusts.
//!
//! - Reading must not panic. What a parser accepts is the canonical print
//!   of what it reads, and no input is both a record and a message.
//! - The names of a record that is read are Canonical_Names of the kinds
//!   of their fields, in ascending order without repeats.
//! - A message that is read gives its text and its record back as they
//!   are; its identifier is the hash of them only if nothing of them was
//!   changed, and its tag verifies only for a message that the Worker
//!   signed: the seeds, and nothing that the fuzzer made of them.
//! - The facts that the shell computes for the Admission_Checker are
//!   computed of any message without a panic.

use dp_formats::{
    cluster::Configuration,
    hash::Hash,
    provenance::{name_kind, LemmaMessage, NameKind, ProvenanceRecord},
};
use ed25519_dalek::SigningKey;

/// The key of the Worker of the seeds.
fn key() -> SigningKey {
    SigningKey::from_bytes(&[9; 32])
}

fn name(kind: char, n: u8) -> String {
    let digit = char::from(b'a' + n % 26);
    format!("dp_{kind}_{digit}bcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst")
}

fn record(partitions: Vec<String>, used: Vec<Hash>, honest: bool) -> ProvenanceRecord {
    ProvenanceRecord {
        goal: "m.T.goal".into(),
        goal_hash: Hash([1; 32]),
        job: "j1".into(),
        base_task_hash: Hash([2; 32]),
        partitions,
        logic: "ALL".into(),
        prover: "z3".into(),
        seed: Some(3),
        config: Configuration {
            name: "z3".into(),
            version: "5.3.2".into(),
            options: vec!["-smt2".into()],
            driver: None,
            pipeline: vec!["split_vc".into()],
        },
        driver_hash: vec![4; 32],
        binary_hash: Hash([5; 32]),
        worker: "w1".into(),
        deps: vec![name('f', 0), name('g', 0), name('h', 1), name('s', 2)],
        used,
        neg_goal: name('g', 0),
        neg_goal_in_deps: honest,
    }
}

pub fn run(data: &[u8]) {
    let record = ProvenanceRecord::parse(data, crate::LIMIT);
    let message = LemmaMessage::parse(data, crate::LIMIT);
    assert!(record.is_err() || message.is_err(), "a record is read as a message");
    if let Ok(record) = &record {
        assert_eq!(record.print(), data, "two prints of one record");
        assert!(record.well_formed());
        assert!(record.partitions.iter().all(|p| name_kind(p) == Some(NameKind::Partition)));
        assert!(record.deps.iter().all(|d| name_kind(d).is_some()));
        assert_eq!(name_kind(&record.neg_goal), Some(NameKind::Goal));
        for names in [&record.partitions, &record.deps] {
            assert!(names.windows(2).all(|pair| pair[0] < pair[1]), "names out of order");
        }
        // The flag is what the record says, true or not.
        let _ = record.neg_goal_in_deps == record.deps.contains(&record.neg_goal);
    }
    if let Ok(message) = &message {
        assert_eq!(message.print(), data, "two prints of one message");
        let genuine = seeds().iter().any(|seed| seed == data);
        assert_eq!(message.verifies(&key().verifying_key()), genuine, "a message that nobody signed");
        if genuine {
            assert_eq!(message.computed_id(), message.id);
            assert!(message.provenance(crate::LIMIT).is_ok());
        }
        let _ = message.provenance(crate::LIMIT);
        let _ = dp_formats::lemma::parse(&message.text, crate::LIMIT);
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    let plain = record(vec![], vec![], true);
    let split = record(vec![name('p', 0), name('p', 1)], vec![Hash([7; 32]), Hash([6; 32])], true);
    let lying = record(vec![], vec![], false);
    vec![
        plain.print(),
        split.print(),
        lying.print(),
        LemmaMessage::sign(b"(= 1 1)".to_vec(), &plain, &key()).print(),
        LemmaMessage::sign(b"true".to_vec(), &split, &key()).print(),
    ]
}
