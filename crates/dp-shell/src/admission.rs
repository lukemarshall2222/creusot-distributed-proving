//! The facts of the Admission_Checker (design C9): what a shell computes
//! from the bytes of a Lemma message, from its own print of the target and
//! from the Worker registry that it holds, for `dp_core::admission::admit`
//! to decide from.
//!
//! dp-core compares numbers. `Numbers` gives one number to each distinct
//! value of a kind, so two hashes, names, symbols or identifiers are equal
//! as numbers exactly when they are equal as bytes.

use std::collections::BTreeMap;

use dp_core::{
    admission::{Lemma, Reading, Symbol, Target, View},
    provenance::{Name, NameKind, Prov},
};
use dp_formats::{
    hash::Hash,
    lemma::{self, Vocabulary},
    limits,
    provenance::{self, LemmaMessage, ProvenanceRecord},
    registry::Registry,
};

/// One number for each distinct value of each kind.
#[derive(Clone, Debug, Default)]
pub struct Numbers {
    given: BTreeMap<(&'static str, Vec<u8>), u64>,
}

impl Numbers {
    pub fn new() -> Numbers {
        Numbers::default()
    }

    pub fn of(&mut self, kind: &'static str, value: &[u8]) -> u64 {
        let next = self.given.len() as u64;
        *self.given.entry((kind, value.to_vec())).or_insert(next)
    }

    /// The value that a number of a kind stands for.
    pub fn value(&self, kind: &'static str, number: u64) -> Option<&[u8]> {
        self.given.iter().find(|((k, _), n)| *k == kind && **n == number).map(|((_, v), _)| v.as_slice())
    }

    /// A symbol of a Lemma text or of a vocabulary. A Canonical_Name is a
    /// symbol, and has the same number as one.
    pub fn symbol(&mut self, name: &str) -> u64 {
        self.of("symbol", name.as_bytes())
    }

    /// The identifier of a Lemma or an Instantiation_Hint.
    pub fn id(&mut self, id: &Hash) -> u64 {
        self.of("id", &id.0)
    }

    pub fn worker(&mut self, worker: &str) -> u64 {
        self.of("worker", worker.as_bytes())
    }

    pub fn job(&mut self, job: &str) -> u64 {
        self.of("job", job.as_bytes())
    }

    /// A Canonical_Name with the kind that its text encodes. `None`: the
    /// text is no Canonical_Name.
    pub fn name(&mut self, name: &str) -> Option<Name> {
        let kind = match provenance::name_kind(name)? {
            provenance::NameKind::Sort => NameKind::Sort,
            provenance::NameKind::Function => NameKind::Function,
            provenance::NameKind::Hypothesis => NameKind::Hypothesis,
            provenance::NameKind::Goal => NameKind::Goal,
            provenance::NameKind::Partition => NameKind::Partition,
        };
        Some(Name { kind, id: self.symbol(name) })
    }
}

/// The target of an admission, as the shell has it from its own print
/// (R3.4 criterion 5, R4.1 criterion 14).
#[derive(Clone, Debug)]
pub struct TargetFacts<'a> {
    pub goal: &'a str,
    pub goal_hash: Hash,
    pub driver_hash: &'a [u8],
    pub pipeline_hash: &'a [u8],
    /// The `set-logic` line of the Printed_Goal.
    pub logic: &'a str,
    /// The Canonicalizer reported a canonicalization failure.
    pub canon_failed: bool,
    pub vocabulary: &'a Vocabulary,
    /// The Canonical_Names of the declarations and Assertions.
    pub items: &'a [String],
    pub partitioning: bool,
    /// The Canonical_Names of the Job's Partition_Assumptions.
    pub partitions: &'a [String],
    /// `<TBD-12>`.
    pub limit: usize,
}

impl TargetFacts<'_> {
    pub fn target(&self, numbers: &mut Numbers) -> Target {
        Target {
            goal_path: numbers.of("goal", self.goal.as_bytes()),
            goal_hash: numbers.of("hash", &self.goal_hash.0),
            driver: numbers.of("driver", self.driver_hash),
            pipeline: numbers.of("pipeline", self.pipeline_hash),
            logic: numbers.of("logic", self.logic.as_bytes()),
            canon_failed: self.canon_failed,
            vocabulary: self.vocabulary.names().map(|name| numbers.symbol(name)).collect(),
            items: self.items.iter().filter_map(|name| numbers.name(name)).collect(),
            partitioning: self.partitioning,
            partitions: self.partitions.iter().filter_map(|name| numbers.name(name)).collect(),
            limit: self.limit as u64,
        }
    }
}

/// The record as dp-core reads it. `None`: a name of it is no
/// Canonical_Name, which the codec does not let through.
pub fn prov(numbers: &mut Numbers, record: &ProvenanceRecord) -> Option<Prov> {
    Some(Prov {
        goal_path: numbers.of("goal", record.goal.as_bytes()),
        goal_hash: numbers.of("hash", &record.goal_hash.0),
        job: numbers.job(&record.job),
        base_task_hash: numbers.of("hash", &record.base_task_hash.0),
        partitions: record.partitions.iter().map(|name| numbers.name(name)).collect::<Option<_>>()?,
        logic: numbers.of("logic", record.logic.as_bytes()),
        config: numbers.of(
            "config",
            &dp_formats::sexp::print(&dp_formats::sexp::Sexp::list([
                dp_formats::sexp::Sexp::atom(&record.prover),
                dp_formats::sexp::Sexp::atom(record.seed.map(|s| s.to_string()).unwrap_or_default()),
                dp_formats::sexp::Sexp::atom(format!("{:?}", record.config)),
            ])),
        ),
        driver: numbers.of("driver", &record.driver_hash),
        pipeline: numbers.of("pipeline", &record.pipeline_hash()),
        binary: numbers.of("hash", &record.binary_hash.0),
        worker: numbers.worker(&record.worker),
        deps: record.deps.iter().map(|name| numbers.name(name)).collect::<Option<_>>()?,
        used: record.used.iter().map(|id| numbers.id(id)).collect(),
        neg_goal: numbers.name(&record.neg_goal)?,
        neg_goal_in_deps: record.neg_goal_in_deps,
    })
}

/// The reading of a Lemma text for a target. `None`: the text is over the
/// limit, and then nothing of it is read (R3.3 criterion 6), or it is no
/// term of the vocabulary-independent Lemma grammar.
pub fn reading(numbers: &mut Numbers, text: &[u8], vocabulary: &Vocabulary, logic: &str, limit: usize) -> Option<Reading> {
    let term = lemma::parse(text, limit.min(limits::LEMMA_TERM)).ok()?;
    let read = lemma::read(&term, vocabulary, logic);
    Some(Reading {
        symbols: read.symbols.iter().map(|(name, theory)| Symbol { name: numbers.symbol(name), theory: *theory }).collect(),
        quantifier: read.quantifier,
        binder: read.binder,
        annotation: read.annotation,
        free_variable: read.free_variable,
        well_sorted: read.well_sorted(),
        boolean: read.boolean(),
    })
}

/// A Lemma message as `admit` reads it for one target: the text read
/// against the target's vocabulary, the record, the identifier over the
/// received bytes, and whether the tag verifies under the key that the
/// registry holds for the Worker that the record names.
pub fn lemma(numbers: &mut Numbers, message: &LemmaMessage, target: &TargetFacts, registry: &Registry) -> Lemma {
    let record = message.provenance(limits::PROVENANCE_RECORD).ok();
    let signature_valid = record
        .as_ref()
        .and_then(|record| registry.key(&record.worker))
        .is_some_and(|key| message.verifies(&key));
    Lemma {
        id: numbers.id(&message.id),
        size: message.text.len() as u64,
        reading: reading(numbers, &message.text, target.vocabulary, target.logic, target.limit),
        prov: record.as_ref().and_then(|record| prov(numbers, record)),
        hashed: numbers.id(&message.computed_id()),
        signature_valid,
    }
}

/// The registry view: the registered Worker identities, and those of them
/// whose credential is revoked.
pub fn view(numbers: &mut Numbers, registry: &Registry, revoked: &[(String, [u8; 32])]) -> View {
    View {
        registered: registry.workers.iter().map(|(worker, _)| numbers.worker(worker)).collect(),
        revoked: registry
            .workers
            .iter()
            .filter(|(worker, key)| revoked.iter().any(|(w, k)| w == worker && k == key))
            .map(|(worker, _)| numbers.worker(worker))
            .collect(),
    }
}
