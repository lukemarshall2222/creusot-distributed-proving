// Feature: creusot-distributed-proving, Property 17: Re-admission from the local print
// P-ID: P3.4.10, P5.1.5

//! The resolution of the imports of a Result (R3.4 criterion 10, R5.1
//! criterion 5): the Front_End takes a Lemma only for an identifier that
//! it asked for and only when the bytes hash to it, follows the used
//! Lemmas, and is done exactly when it has the whole closure.

use std::collections::{BTreeMap, BTreeSet};

use dp_formats::{hash::Hash, provenance::LemmaMessage};
use dp_frontend::imports::{Resolution, Step, MAX_CLOSURE, MISSING_IMPORT};
use dp_testkit::gen::provenance::arb_record;
use ed25519_dalek::SigningKey;
use proptest::prelude::*;

/// A pool of Lemmas in which each one used some of those before it.
fn arb_pool() -> impl Strategy<Value = Vec<LemmaMessage>> {
    (arb_record(), prop::collection::vec(prop::collection::vec(any::<prop::sample::Index>(), 0..3), 1..12)).prop_map(
        |(record, shape)| {
            let key = SigningKey::from_bytes(&[7; 32]);
            let mut pool: Vec<LemmaMessage> = Vec::new();
            for (k, used) in shape.iter().enumerate() {
                let mut record = record.clone();
                record.used = if pool.is_empty() {
                    Vec::new()
                } else {
                    let ids: BTreeSet<Hash> = used.iter().map(|i| pool[i.index(pool.len())].id).collect();
                    ids.into_iter().collect()
                };
                pool.push(LemmaMessage::sign(format!("(lemma {k})").into_bytes(), &record, &key));
            }
            pool
        },
    )
}

/// The closure of some identifiers over the used Lemmas.
fn closure(pool: &BTreeMap<Hash, LemmaMessage>, of: &[Hash]) -> BTreeSet<Hash> {
    let mut all = BTreeSet::new();
    let mut todo: Vec<Hash> = of.to_vec();
    while let Some(id) = todo.pop() {
        if all.insert(id) {
            todo.extend(pool[&id].provenance(usize::MAX).expect("a record").used);
        }
    }
    all
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_imports", 128))]

    /// With an honest Lemma_Pool the reads are exactly those of the import
    /// closure, each once, and the resolution is complete after the last.
    #[test]
    fn the_reads_are_the_import_closure(pool in arb_pool(), picks in prop::collection::vec(any::<prop::sample::Index>(), 1..4)) {
        let by_id: BTreeMap<Hash, LemmaMessage> = pool.iter().map(|m| (m.id, m.clone())).collect();
        let imports: Vec<Hash> = picks.iter().map(|i| pool[i.index(pool.len())].id).collect();
        let (mut resolution, first) = Resolution::new(imports.clone());
        let mut asked: Vec<Hash> = first.clone();
        let mut todo = first;
        let mut done = false;
        while let Some(id) = todo.pop() {
            prop_assert!(!done, "a read after the closure was complete");
            prop_assert!(resolution.wants(&id));
            match resolution.found(by_id[&id].clone()) {
                Step::Ask(more) => {
                    asked.extend(more.iter().copied());
                    todo.extend(more);
                }
                Step::Done => done = true,
                Step::Failed(reason) => prop_assert!(false, "failed: {}", reason),
            }
            prop_assert!(!resolution.wants(&id));
        }
        prop_assert!(done && resolution.complete());
        let once: BTreeSet<Hash> = asked.iter().copied().collect();
        prop_assert_eq!(once.len(), asked.len(), "an identifier was read twice");
        prop_assert_eq!(once, closure(&by_id, &imports));
    }

    /// A Lemma whose bytes do not hash to the identifier it comes under
    /// ends the resolution: the Result is unchecked for a missing import.
    #[test]
    fn a_lemma_under_another_identifier_is_no_import(pool in arb_pool(), pick in any::<prop::sample::Index>(), change in 0u8..3) {
        let honest = pool[pick.index(pool.len())].clone();
        let (mut resolution, _) = Resolution::new(vec![honest.id]);
        let mut forged = honest.clone();
        match change {
            0 => forged.text.push(b' '),
            1 => forged.record.push(b' '),
            _ => forged.text = b"(not true)".to_vec(),
        }
        prop_assert_eq!(resolution.found(forged), Step::Failed(MISSING_IMPORT));
    }

    /// What was not asked for changes nothing.
    #[test]
    fn a_lemma_that_was_not_asked_for_is_ignored(pool in arb_pool()) {
        prop_assume!(pool.len() > 1);
        let (mut resolution, _) = Resolution::new(vec![pool[0].id]);
        let other = pool.iter().find(|m| m.id != pool[0].id).expect("two Lemmas").clone();
        prop_assert_eq!(resolution.found(other.clone()), Step::Ask(Vec::new()));
        prop_assert!(!resolution.complete());
        prop_assert!(!resolution.wants(&other.id));
    }
}

/// A Lemma_Pool cannot make the Front_End read without end: a chain of
/// used Lemmas longer than the bound ends the resolution. (Such a chain
/// is built from its end, so each Lemma hashes to its identifier.)
#[test]
fn the_closure_is_bounded() {
    use proptest::strategy::ValueTree;
    let key = SigningKey::from_bytes(&[7; 32]);
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let record = arb_record().new_tree(&mut runner).expect("a record").current();
    let mut chain: Vec<LemmaMessage> = Vec::new();
    for k in 0..MAX_CLOSURE + 8 {
        let mut record = record.clone();
        record.used = chain.last().map(|next| vec![next.id]).unwrap_or_default();
        chain.push(LemmaMessage::sign(format!("(chain {k})").into_bytes(), &record, &key));
    }
    chain.reverse();
    let (mut resolution, _) = Resolution::new(vec![chain[0].id]);
    let mut failed = None;
    for (k, lemma) in chain.into_iter().enumerate() {
        match resolution.found(lemma) {
            Step::Ask(more) => assert_eq!(more.len(), 1),
            Step::Done => panic!("done after {k} of a longer chain"),
            Step::Failed(reason) => {
                failed = Some((k, reason));
                break;
            }
        }
    }
    let (k, reason) = failed.expect("the resolution went on");
    assert_eq!(reason, MISSING_IMPORT);
    assert!(k <= MAX_CLOSURE, "failed after {k} reads");
}
