//! The metadata and the exclusion list of a corpus release (R6.1): files
//! that are downloaded, and that the differential tests and the
//! evaluation read.
//!
//! What decodes encodes to the bytes that it was decoded from, and holds
//! what a release must: no Goal_Version twice, no candidate with two
//! reasons, and the canary flag on the entries without a hardness class
//! and on no other.

use dp_formats::{
    corpus::{Class, Entry, Excluded, Exclusions, Hardness, Metadata, Params, Print, Reason, Status},
    hash::Hash,
};

pub fn run(data: &[u8]) {
    if let Ok(metadata) = Metadata::decode(data, crate::LIMIT) {
        assert_eq!(metadata.encode(), data, "two encodings of one release");
        assert_eq!(Metadata::decode(&metadata.encode(), crate::LIMIT).as_ref(), Ok(&metadata));
        for pair in metadata.entries.windows(2) {
            assert!(pair[0].key() < pair[1].key(), "an entry twice");
        }
        for entry in &metadata.entries {
            assert_eq!(entry.canary.is_some(), entry.hardness.is_none(), "{:?}", entry.key());
            assert_eq!(entry.canary.is_some(), entry.status == Status::Invalid, "{:?}", entry.key());
            assert!(!entry.prints.is_empty());
        }
    }
    if let Ok(exclusions) = Exclusions::decode(data, crate::LIMIT) {
        assert_eq!(exclusions.encode(), data, "two encodings of one exclusion list");
        for pair in exclusions.0.windows(2) {
            let key = |x: &Excluded| (x.project.clone(), x.file.clone(), x.path.clone());
            assert!(key(&pair[0]) < key(&pair[1]), "a candidate with two reasons");
        }
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    let print = |prover: &str| Print {
        prover: prover.to_string(),
        version: "1.0".to_string(),
        driver: b"d41d8c".to_vec(),
        pipeline: Vec::new(),
        task_hash: Hash([7; 32]),
        extension: ".smt2".to_string(),
    };
    let hard = Entry {
        project: "creusat".to_string(),
        commit: "232edff0".to_string(),
        license: "MIT".to_string(),
        file: "verif/CreuSAT_rlib/clause/swap.coma".to_string(),
        krate: "CreuSAT".to_string(),
        module: "clause".to_string(),
        function: "swap".to_string(),
        path: "M_swap.vc_swap".to_string(),
        goal_hash: Hash([5; 32]),
        siblings: "verif/CreuSAT_rlib/clause/swap.coma".to_string(),
        status: Status::Valid,
        creusot: "0.15.0".to_string(),
        why3: "1.8.2".to_string(),
        why3find: "1.3.0".to_string(),
        prints: vec![print("alt-ergo"), print("z3")],
        hardness: Some(Hardness { class: Class::ProvedHard, median_micros: Some(2_500_000), proved: 3 }),
        canary: None,
    };
    let unsolved = Entry {
        path: "M_swap.vc_other".to_string(),
        status: Status::Unknown,
        hardness: Some(Hardness { class: Class::Unsolved, median_micros: None, proved: 0 }),
        ..hard.clone()
    };
    let canary = Entry {
        project: "canaries".to_string(),
        status: Status::Invalid,
        hardness: None,
        canary: Some("tests/canaries/goals/canaries.mlw:Witnesses.Witness_c01".to_string()),
        ..hard.clone()
    };
    let metadata = Metadata {
        params: Params { fast_micros: 200_000, hard_micros: 1_000_000, limit_micros: 5_000_000, repetitions: 3 },
        run_id: "smoke-0001".to_string(),
        raw_hash: Hash([1; 32]),
        config_hash: Hash([2; 32]),
        smoke: true,
        entries: vec![canary, unsolved, hard],
    };
    let mut ordered = metadata.clone();
    ordered.entries.sort_by(|a, b| a.key().cmp(&b.key()));
    let excluded = |path: &str, reason| Excluded {
        project: "creusat".to_string(),
        file: "verif/a.coma".to_string(),
        path: path.to_string(),
        reason,
    };
    vec![
        ordered.encode(),
        Metadata { entries: Vec::new(), smoke: false, ..metadata }.encode(),
        Exclusions(vec![
            excluded("a", Reason::NotHard),
            excluded("b", Reason::ExportFailure),
            excluded("c", Reason::License),
        ])
        .encode(),
        Exclusions(Vec::new()).encode(),
    ]
}
