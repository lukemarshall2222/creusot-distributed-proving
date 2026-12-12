//! Values of the corpus formats (R6.1): the metadata of a release and its
//! exclusion list, for the round-trip tests. Every value holds what the
//! codec demands of a release: keys in strict order, a canary flag or a
//! hardness class, and a class that agrees with the repetitions.

use dp_formats::{
    corpus::{Class, Entry, Excluded, Exclusions, Hardness, Metadata, Params, Print, Reason, Status},
    hash::Hash,
};
use proptest::prelude::*;

fn word() -> impl Strategy<Value = String> {
    "[a-zA-Z0-9_./@ é-]{0,10}"
}

fn hash() -> impl Strategy<Value = Hash> {
    any::<[u8; 32]>().prop_map(Hash)
}

pub fn print() -> impl Strategy<Value = Print> {
    (word(), word(), proptest::collection::vec(any::<u8>(), 0..8), proptest::collection::vec(any::<u8>(), 0..4), hash(), word())
        .prop_map(|(prover, version, driver, pipeline, task_hash, extension)| Print {
            prover,
            version,
            driver,
            pipeline,
            task_hash,
            extension,
        })
}

/// The hardness values of a non-canary entry of a measurement with
/// `repetitions` repetitions.
fn hardness(repetitions: u64) -> impl Strategy<Value = Hardness> {
    (0..=repetitions, any::<u64>()).prop_map(move |(proved, median)| Hardness {
        class: if proved < repetitions { Class::Unsolved } else { Class::ProvedHard },
        median_micros: (proved > 0).then_some(median),
        proved,
    })
}

pub fn entry(repetitions: u64) -> impl Strategy<Value = Entry> {
    (
        (word(), word(), word(), word()),
        (word(), word(), word()),
        (word(), hash(), word(), any::<bool>()),
        (word(), word(), word()),
        proptest::collection::btree_map(word(), print(), 1..4),
        hardness(repetitions),
        proptest::option::of(word()),
    )
        .prop_map(|(source, rust, goal, tools, prints, hardness, canary)| Entry {
            project: source.0,
            commit: source.1,
            license: source.2,
            file: source.3,
            krate: rust.0,
            module: rust.1,
            function: rust.2,
            path: goal.0,
            goal_hash: goal.1,
            siblings: goal.2,
            status: match (&canary, goal.3) {
                (Some(_), _) => Status::Invalid,
                (None, true) => Status::Valid,
                (None, false) => Status::Unknown,
            },
            creusot: tools.0,
            why3: tools.1,
            why3find: tools.2,
            prints: prints.into_iter().map(|(prover, print)| Print { prover, ..print }).collect(),
            hardness: canary.is_none().then_some(hardness),
            canary,
        })
}

pub fn metadata() -> impl Strategy<Value = Metadata> {
    (1u64..5, any::<[u64; 3]>(), word(), hash(), hash(), any::<bool>()).prop_flat_map(
        |(repetitions, [fast_micros, hard_micros, limit_micros], run_id, raw_hash, config_hash, smoke)| {
            proptest::collection::vec(entry(repetitions), 0..5).prop_map(move |mut entries| {
                entries.sort_by(|a, b| a.key().cmp(&b.key()));
                entries.dedup_by(|a, b| a.key() == b.key());
                Metadata {
                    params: Params { fast_micros, hard_micros, limit_micros, repetitions },
                    run_id: run_id.clone(),
                    raw_hash,
                    config_hash,
                    smoke,
                    entries,
                }
            })
        },
    )
}

pub fn exclusions() -> impl Strategy<Value = Exclusions> {
    proptest::collection::btree_map((word(), word(), word()), 0u8..3, 0..8).prop_map(|candidates| {
        Exclusions(
            candidates
                .into_iter()
                .map(|((project, file, path), reason)| Excluded {
                    project,
                    file,
                    path,
                    reason: [Reason::NotHard, Reason::ExportFailure, Reason::License][reason as usize],
                })
                .collect(),
        )
    })
}
