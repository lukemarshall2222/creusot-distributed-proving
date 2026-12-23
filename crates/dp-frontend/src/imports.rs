//! The imports of a Lemma_Dependent_Result: their resolution from the
//! Lemma_Pool and the re-admission pass (R3.4 criteria 9 and 10, R5.1
//! criterion 5, R4.1 criterion 14).
//!
//! A Result names what its Job imported by identifier only. Before its
//! certification the Front_End reads every named Lemma from the
//! Lemma_Pool, and every Lemma that one of them used, and takes none whose
//! bytes do not hash to the identifier it asked for. Then it runs the
//! admission rule again over the import list in its order, against a
//! target that it computes from its own print of the Goal and from
//! nothing that a Worker, the Coordinator or the Lemma_Pool sent. A Result
//! with an import that cannot be had, or that the pass rejects, is
//! unchecked.
//!
//! Nothing here is trusted for a label: a Result that passes gets its
//! label from the checker's answer on its certificate.

use std::collections::{BTreeMap, BTreeSet};

use dp_canon::Input;
use dp_core::admission::{readmit, Failure};
use dp_formats::{
    cluster::Registry,
    hash::Hash,
    lemma::Vocabulary,
    limits,
    provenance::LemmaMessage,
};
use dp_shell::admission::{self, Numbers, TargetFacts};

/// The most Lemmas in the import closure of one Result. A working value,
/// not a proposal: it bounds what a Lemma_Pool that invents used Lemmas
/// can make the Front_End read.
pub const MAX_CLOSURE: usize = 4096;

/// The reason category of a Result that is unchecked for its imports.
pub const MISSING_IMPORT: &str = "missing import";

/// What the Front_End has read of the import closure of one Result.
#[derive(Debug)]
pub struct Resolution {
    /// The import list of the Result, in its order.
    imports: Vec<Hash>,
    wanted: BTreeSet<Hash>,
    got: BTreeMap<Hash, LemmaMessage>,
}

/// After a Lemma arrived.
#[derive(Debug, PartialEq, Eq)]
pub enum Step {
    /// Read these too: the used Lemmas of what arrived.
    Ask(Vec<Hash>),
    /// The closure is complete.
    Done,
    /// The Result is unchecked, with this reason category.
    Failed(&'static str),
}

impl Resolution {
    /// The resolution of an import list, and the identifiers to read.
    pub fn new(imports: Vec<Hash>) -> (Resolution, Vec<Hash>) {
        let wanted: BTreeSet<Hash> = imports.iter().copied().collect();
        let ask = wanted.iter().copied().collect();
        (Resolution { imports, wanted, got: BTreeMap::new() }, ask)
    }

    /// The import list, in its order.
    pub fn imports(&self) -> &[Hash] {
        &self.imports
    }

    /// What was read of the import closure, by identifier.
    pub fn closure(&self) -> &BTreeMap<Hash, LemmaMessage> {
        &self.got
    }

    pub fn wants(&self, id: &Hash) -> bool {
        self.wanted.contains(id)
    }

    pub fn complete(&self) -> bool {
        self.wanted.is_empty()
    }

    /// The Lemma_Pool sent a Lemma. It counts only for an identifier that
    /// was asked for, and only when its bytes hash to its identifier (R3.2
    /// criterion 3).
    pub fn found(&mut self, lemma: LemmaMessage) -> Step {
        if !self.wanted.contains(&lemma.id) {
            return Step::Ask(Vec::new());
        }
        if lemma.computed_id() != lemma.id {
            return Step::Failed(MISSING_IMPORT);
        }
        self.wanted.remove(&lemma.id);
        // A record that cannot be read names no used Lemma; the pass
        // rejects its Lemma as malformed.
        let used = lemma.provenance(limits::PROVENANCE_RECORD).map(|record| record.used).unwrap_or_default();
        self.got.insert(lemma.id, lemma);
        let mut ask = Vec::new();
        for id in used {
            if !self.got.contains_key(&id) && self.wanted.insert(id) {
                ask.push(id);
            }
        }
        if self.got.len() + self.wanted.len() > MAX_CLOSURE {
            return Step::Failed(MISSING_IMPORT);
        }
        if self.wanted.is_empty() {
            Step::Done
        } else {
            Step::Ask(ask)
        }
    }
}

/// The Front_End's own print of the Goal for the Job of a Result, with
/// what identifies it.
pub struct LocalPrint<'a> {
    pub print: &'a [u8],
    /// The goal path and the Goal_Hash.
    pub goal: &'a str,
    pub goal_hash: Hash,
    pub driver_hash: &'a [u8],
    pub pipeline_hash: &'a [u8],
}

/// The re-admission pass of a Result of the Job `job_id` whose import
/// closure is `resolution`. The target is computed here, from `local`
/// (R4.1 criterion 14); the registry and the revocations are those that
/// the operator signed. `Err`: the reason category with which the Result
/// is unchecked.
pub fn readmit_local(
    resolution: &Resolution,
    local: &LocalPrint<'_>,
    job_id: &str,
    registry: &Registry,
    revoked: &[(String, [u8; 32])],
) -> Result<(), String> {
    if !resolution.complete() {
        return Err(MISSING_IMPORT.to_string());
    }
    let canon = dp_canon::canonicalize(&Input {
        print: local.print,
        partitions: &[],
        goal_path: local.goal,
        driver_hash: local.driver_hash,
        pipeline_hash: local.pipeline_hash,
    });
    let (vocabulary, mut items, logic) = match &canon {
        Ok(map) => {
            let vocabulary =
                Vocabulary::of_script(map.canonical.as_bytes(), usize::MAX).unwrap_or_else(|_| Vocabulary::new());
            let mut items: Vec<String> = map.vocabulary.keys().cloned().collect();
            items.extend(map.assertions.iter().map(|a| a.name.clone()));
            items.push(map.goal.clone());
            (vocabulary, items, map.logic.clone())
        }
        Err(_) => (Vocabulary::new(), Vec::new(), String::new()),
    };
    items.sort();
    items.dedup();
    let facts = TargetFacts {
        goal: local.goal,
        goal_hash: local.goal_hash,
        driver_hash: local.driver_hash,
        pipeline_hash: local.pipeline_hash,
        logic: &logic,
        canon_failed: canon.is_err(),
        vocabulary: &vocabulary,
        items: &items,
        partitioning: false,
        partitions: &[],
        limit: limits::LEMMA_TERM,
    };
    let mut numbers = Numbers::new();
    let target = facts.target(&mut numbers);
    let view = admission::view(&mut numbers, registry, revoked);
    let resolved: Vec<_> =
        resolution.got.values().map(|message| admission::lemma(&mut numbers, message, &facts, registry)).collect();
    let imports: Vec<u64> = resolution.imports.iter().map(|id| numbers.id(id)).collect();
    // The Job's own exports are available to it from the start: what a
    // Lemma of another Job used of them is no fault of the order.
    let jobs = [numbers.job(job_id)];
    match readmit(&imports, &resolved, &target, &jobs, &view) {
        Ok(_) => Ok(()),
        Err((_, Failure::MissingImport)) => Err(MISSING_IMPORT.to_string()),
        Err((_, Failure::Rejected(reason))) => Err(format!("re-admission: {reason:?}")),
    }
}
