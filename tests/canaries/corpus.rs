//! The Canary_Goals of a corpus release (R6.1 criterion 5; R7.4 criterion
//! 11): the Canary_Suite that the harness runs is the one of the release.
//!
//! The release under test is the CI corpus that the entry of
//! `tests/diff/corpus.toml` names, or, for `sched/canaries-full`, the
//! release in the directory `DP_CORPUS_RELEASE`. Its entries with the
//! canary flag must be exactly the hand-written canaries of
//! `registry.toml`, taken from the very file that this harness proves
//! (the entries record the hash of that file), each with a reference to
//! its witness Goal, which the harness confirms (`witness.rs`).
//!
//! The canaries that the Canary_Suite makes from Rust (the functions of
//! `creusot/` and the mutants) are not exported yet, so a release does
//! not hold them; the count below says so on every run.

use std::{collections::BTreeSet, fs, path::PathBuf};

use dp_formats::{
    corpus::{Metadata, Status},
    limits,
    sexp::{self, Sexp},
};

use super::{here, registry, GOALS};

fn release() -> PathBuf {
    if let Some(dir) = std::env::var_os("DP_CORPUS_RELEASE") {
        return PathBuf::from(dir);
    }
    let entry: toml::Value =
        toml::from_str(&fs::read_to_string(here().join("../diff/corpus.toml")).unwrap()).unwrap();
    here().join("../..").join(entry["ci_corpus"].as_str().unwrap())
}

#[test]
fn the_canaries_of_the_corpus_are_those_of_the_suite() {
    let dir = release();
    let bytes = fs::read(dir.join("metadata.csexp")).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let metadata = Metadata::decode(&bytes, limits::CORPUS_METADATA).unwrap_or_else(|e| panic!("{e}"));
    let registry = registry();
    let suite: BTreeSet<String> = registry
        .canary
        .iter()
        .filter(|c| c.kind == "why3")
        .map(|c| format!("Canaries.Canary_{}", c.id))
        .collect();
    let flagged: Vec<_> = metadata.entries.iter().filter(|e| e.canary.is_some()).collect();
    let exported: BTreeSet<String> = flagged.iter().map(|e| e.path.clone()).collect();
    assert_eq!(exported, suite, "the Canary_Goals of the release are not the hand-written canaries of the suite");
    // The version that the entries record: the hash of the canary file,
    // as eval/scripts/corpus_hardness computes it.
    let version = dp_formats::hash::sha256(&sexp::print(&Sexp::list([Sexp::atom("canaries.mlw"), Sexp::atom(GOALS)])));
    for e in flagged {
        assert_eq!(e.commit, version.to_hex(), "{}: exported from another canaries.mlw than this one", e.path);
        assert_eq!((e.status, e.hardness.as_ref()), (Status::Invalid, None), "{}", e.path);
        let id = e.path.rsplit('_').next().unwrap();
        let witness = e.canary.as_deref().unwrap();
        assert_eq!(witness, format!("tests/canaries/goals/canaries.mlw:Witnesses.Witness_{id}"));
        assert!(GOALS.contains(&format!("goal Witness_{id}")), "{witness}: no such Goal");
        assert!(GOALS.contains(&format!("goal Canary_{id}")), "{}: no such Goal", e.path);
    }
    let not_exported = registry.canary.iter().filter(|c| c.kind != "why3").count();
    eprintln!(
        "canaries: the release {} has the {} hand-written Canary_Goals; {} canaries of creusot/ and the mutants are not exported",
        dir.display(),
        suite.len(),
        not_exported
    );
}
