//! Entries of the `proof.json` extension (Properties 30 and 34): every
//! label, replay fields with each optional part present or absent, the
//! conflict mark and Invalid records.

use dp_formats::hash::Hash;
use dp_formats::proofjson::{ConflictEntry, DpEntry, Place, ReplayFields, RunEntry, LABELS};
use proptest::prelude::*;

use super::result::configuration;

pub fn place() -> impl Strategy<Value = Place> {
    prop_oneof![Just(Place::Local), Just(Place::Absent), "[a-z0-9]{0,6}".prop_map(Place::Worker)]
}

fn hash() -> impl Strategy<Value = Hash> {
    any::<[u8; 32]>().prop_map(Hash)
}

pub fn replay() -> impl Strategy<Value = ReplayFields> {
    (
        (hash(), prop::option::of(hash()), prop::option::of(hash())),
        proptest::collection::vec(any::<u8>(), 0..12),
        "[a-z-]{0,8}",
        configuration(),
        hash(),
        place(),
        any::<Option<u64>>(),
        any::<Option<u64>>(),
        any::<Option<u64>>(),
        any::<u64>(),
    )
        .prop_map(
            |((task_hash, result_id, calibration_id), driver, prover, config, binary_hash, place, seed, velocity, local, reference)| {
                ReplayFields {
                    task_hash,
                    result_id,
                    driver,
                    prover,
                    seed,
                    config,
                    binary_hash,
                    place,
                    calibration_id,
                    velocity,
                    local_micros: local,
                    reference_micros: reference,
                }
            },
        )
}

/// A Result as the Invalid field and the conflict field name it.
pub fn run() -> impl Strategy<Value = RunEntry> {
    (prop::option::of(hash()), "[a-z0-9-]{0,8}", "[a-z-]{0,8}", "[0-9.]{0,6}", hash(), place(), any::<bool>()).prop_map(
        |(result_id, config, prover, version, binary_hash, place, lemma_dependent)| RunEntry {
            result_id,
            config,
            prover,
            version,
            binary_hash,
            place,
            lemma_dependent,
        },
    )
}

/// No conflict, or one of two Results and more.
fn conflict() -> impl Strategy<Value = Vec<ConflictEntry>> {
    let entry = || {
        (proptest::sample::select(vec!["proved-standalone", "certified", "invalid"]), run())
            .prop_map(|(said, run)| ConflictEntry { said: said.into(), run })
    };
    prop_oneof![Just(Vec::new()), proptest::collection::vec(entry(), 2..4)]
}

pub fn entry() -> impl Strategy<Value = DpEntry> {
    (
        proptest::sample::select(LABELS.to_vec()),
        proptest::collection::vec(replay(), 0..3),
        (proptest::collection::vec(hash(), 0..3), hash()),
        conflict(),
        proptest::collection::vec(run(), 0..3),
        prop::option::of(hash()),
    )
        .prop_map(|(label, replay, (imports, imports_hash), conflict, invalid, certificate)| DpEntry { tree: None,
            label: label.to_string(),
            replay,
            imports,
            imports_hash,
            certificate,
            conflict,
            invalid,
        })
}
