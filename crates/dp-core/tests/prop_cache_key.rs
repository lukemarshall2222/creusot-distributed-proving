// Feature: creusot-distributed-proving, Property 29: Cache hits reuse only what nothing could have changed
// P-ID: P7.5.1, P7.5.2, P7.5.3, P7.5.5, P7.5.8, P7.5.9

//! Tests of the Cache_Key encoding and of the validation of entries
//! (`cache_key.rs`): two run descriptions have the same encoding only if
//! they are the same, a lookup accepts only its own encoding, and an entry
//! is valid only with a pinned binary, the scaled time limit and the
//! recomputed import-set hash.

use dp_core::{
    cache_key::{encode_key, lookup_ok, validate_entry, LookupFields, Validation, ValidationFacts},
    calibration::scale,
    verdict::{Hash, UnpatchedSolver},
};
use dp_testkit::gen::run_description::{change, lookup_fields, CHANGES};
use proptest::prelude::*;

fn h(n: u64) -> Hash {
    Hash { w0: n, w1: 1, w2: 2, w3: 3 }
}

/// Byte strings of one length that differ in one place, as fields and as
/// options: the encodings differ, and neither is accepted for the other.
#[test]
fn fields_of_equal_length_and_other_contents_are_told_apart() {
    let base = LookupFields {
        goal_path: b"file/Theory/goal".to_vec(),
        task_hash: h(1),
        driver: b"driver".to_vec(),
        pipeline: Vec::new(),
        prover: b"z3".to_vec(),
        version: b"4.13".to_vec(),
        seed: None,
        micros: 1_000_000,
        import_mark: false,
        options: vec![b"--seed".to_vec(), b"42".to_vec()],
    };
    let key = encode_key(&base);
    assert!(lookup_ok(&key, &key));
    let mut variants = Vec::new();
    for i in 0..base.goal_path.len() {
        let mut g = base.clone();
        g.goal_path[i] ^= 1;
        variants.push(g);
    }
    for (o, option) in base.options.iter().enumerate() {
        for i in 0..option.len() {
            let mut g = base.clone();
            g.options[o][i] ^= 1;
            variants.push(g);
        }
    }
    let mut swapped = base.clone();
    swapped.options.swap(0, 1);
    variants.push(swapped);
    for g in variants {
        let other = encode_key(&g);
        assert_ne!(other, key, "{g:?}");
        assert_eq!(other.len(), key.len());
        assert!(!lookup_ok(&other, &key) && !lookup_ok(&key, &other), "{g:?}");
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_cache_key", 500))]

    #[test]
    fn the_encoding_is_a_function_of_the_fields(f in lookup_fields()) {
        let key = encode_key(&f);
        prop_assert_eq!(&encode_key(&f.clone()), &key);
        prop_assert!(lookup_ok(&key, &key));
    }

    #[test]
    fn a_changed_field_changes_the_encoding(f in lookup_fields(), which in any::<u8>()) {
        let g = change(&f, which);
        prop_assume!(g != f);
        let (a, b) = (encode_key(&f), encode_key(&g));
        prop_assert_ne!(&a, &b, "change {}", which % CHANGES);
        prop_assert!(!lookup_ok(&a, &b) && !lookup_ok(&b, &a));
    }

    #[test]
    fn two_descriptions_with_one_encoding_are_one(f in lookup_fields(), g in lookup_fields()) {
        if encode_key(&f) == encode_key(&g) {
            prop_assert_eq!(f, g);
        }
    }

    /// R7.5 criterion 9: an entry is valid exactly with a pinned binary
    /// for its prover and version, the local limit that its Calibration
    /// gives, and the import-set hash of its import list.
    #[test]
    fn an_entry_is_valid_only_with_every_validation_field(
        pinned in prop::bool::weighted(0.7),
        other_prover in prop::bool::weighted(0.2),
        other_version in prop::bool::weighted(0.2),
        micros in 0u64..5_000_000,
        velocity in prop_oneof![Just(1_000_000u64), 1u64..4_000_000],
        limit_off in prop_oneof![3 => Just(0u64), 1 => 1u64..5],
        imports_off in prop::bool::weighted(0.2),
        local in any::<bool>(),
    ) {
        let facts = ValidationFacts {
            prover: if other_prover { 2 } else { 1 },
            version: if other_version { 2 } else { 1 },
            binary_hash: h(if pinned { 1 } else { 9 }),
            velocity,
            local_micros: scale(micros, velocity) + limit_off,
            micros,
            imports: 0,
            imports_hash: h(if imports_off { 5 } else { 0 }),
            recomputed_imports_hash: h(0),
            local,
        };
        let pins = vec![
            UnpatchedSolver { prover: 3, version: 1, binary_hash: h(1) },
            UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) },
        ];
        let listed = pinned && !other_prover && !other_version;
        let expected = if !listed {
            Validation::BinaryMismatch
        } else if limit_off != 0 {
            Validation::LimitMismatch
        } else if imports_off {
            Validation::ImportsMismatch
        } else {
            Validation::Valid
        };
        prop_assert_eq!(validate_entry(&facts, &pins), expected);
        // Without pins nothing is valid.
        prop_assert_eq!(validate_entry(&facts, &Vec::new()), Validation::BinaryMismatch);
    }
}

// ---- The store, under a weak hash (P7.5.5) ----------------------------------

use dp_core::cache_key::Atom;
use std::collections::BTreeMap;

/// A deliberately weak hash of an encoding: a few bits of its lengths and
/// of its first numbers. Many run descriptions share a key.
fn weak_key(encoding: &[Atom]) -> u64 {
    let mut sum = encoding.len() as u64;
    for atom in encoding {
        sum += match atom {
            Atom::Bytes(b) => b.len() as u64,
            Atom::Num(n) => n % 2,
        };
    }
    sum % 4
}

/// The Result_Cache as the Front_End keeps it: one entry per key, which
/// holds its own lookup fields; a lookup takes the entry under its key
/// only if `lookup_ok` accepts those fields (R7.5 criterion 5).
#[derive(Default)]
struct Store {
    /// Key to the stored encoding and what was stored with it.
    slots: BTreeMap<u64, (Vec<Atom>, u32)>,
}

impl Store {
    fn store(&mut self, d: &LookupFields, payload: u32) {
        let encoding = encode_key(d);
        self.slots.insert(weak_key(&encoding), (encoding, payload));
    }

    fn lookup(&self, d: &LookupFields) -> Option<u32> {
        let wanted = encode_key(d);
        let (stored, payload) = self.slots.get(&weak_key(&wanted))?;
        lookup_ok(stored, &wanted).then_some(*payload)
    }

    /// The same without the comparison of the stored fields: what a store
    /// that trusted its keys would answer.
    fn lookup_by_key_alone(&self, d: &LookupFields) -> Option<u32> {
        self.slots.get(&weak_key(&encode_key(d))).map(|(_, payload)| *payload)
    }
}

/// Descriptions that are often the same and often differ in one field.
fn descriptions() -> impl Strategy<Value = Vec<LookupFields>> {
    (lookup_fields(), prop::collection::vec((any::<bool>(), any::<u8>(), any::<u8>()), 1..12)).prop_map(|(base, steps)| {
        let mut all = vec![base.clone()];
        for (from_base, which, again) in steps {
            let from = if from_base { base.clone() } else { all.last().unwrap().clone() };
            let next = change(&from, which);
            all.push(if again % 4 == 0 { from } else { next });
        }
        all
    })
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_cache_key_store", 500))]

    /// P7.5.5: for any sequence of store operations, a lookup never
    /// returns what was stored for another run description, although
    /// under the weak hash most descriptions share their key; and what a
    /// lookup returns is the last thing stored for its own description.
    #[test]
    fn a_lookup_never_returns_another_descriptions_entry(
        ds in descriptions(),
        ops in prop::collection::vec((any::<prop::sample::Index>(), any::<bool>()), 1..40),
    ) {
        let mut store = Store::default();
        // What was last stored for each description, and under which key.
        let mut last: Vec<Option<u32>> = vec![None; ds.len()];
        for (n, (which, is_store)) in ops.iter().enumerate() {
            let i = which.index(ds.len());
            if *is_store {
                store.store(&ds[i], n as u32);
                for (j, d) in ds.iter().enumerate() {
                    if *d == ds[i] {
                        last[j] = Some(n as u32);
                    }
                }
            } else {
                match store.lookup(&ds[i]) {
                    // A hit is the last entry stored for this description.
                    Some(payload) => prop_assert_eq!(Some(payload), last[i], "an entry of another description was returned"),
                    // A miss: nothing was stored for it, or another
                    // description with the same key took its place since.
                    None => {
                        let key = weak_key(&encode_key(&ds[i]));
                        let overwritten = store.slots.get(&key).is_some_and(|(stored, _)| *stored != encode_key(&ds[i]));
                        prop_assert!(last[i].is_none() || overwritten, "an entry that is there was missed");
                    }
                }
            }
        }
    }

    /// P7.5.1 and P7.5.3: the encoding has every lookup field, the import
    /// mark among them, at its own place.
    #[test]
    fn the_import_mark_and_every_other_field_are_in_the_encoding(f in lookup_fields()) {
        let key = encode_key(&f);
        prop_assert_eq!(key.len(), 14 + f.options.len());
        let mut marked = f.clone();
        marked.import_mark = !f.import_mark;
        prop_assert_ne!(encode_key(&marked), key.clone());
        // Each way of changing a description, on the same description.
        for which in 0..CHANGES {
            let g = change(&f, which);
            if g != f {
                prop_assert_ne!(encode_key(&g), key.clone(), "change {}", which);
            }
        }
        // No seed and the seed 0 are two descriptions.
        let (mut none, mut zero) = (f.clone(), f.clone());
        none.seed = None;
        zero.seed = Some(0);
        prop_assert_ne!(encode_key(&none), encode_key(&zero));
    }
}

/// The weak hash does what the test needs: without the comparison of the
/// stored fields, the store answers lookups with other descriptions'
/// entries. So the property above is about `lookup_ok`, and not about a
/// hash that happened to tell the descriptions apart.
#[test]
fn under_the_weak_hash_a_store_that_trusts_its_keys_is_wrong() {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let (mut collisions, mut wrong, mut refused) = (0, 0, 0);
    for _ in 0..300 {
        let ds = descriptions().new_tree(&mut runner).unwrap().current();
        let mut store = Store::default();
        store.store(&ds[0], 0);
        for d in ds.iter().filter(|d| **d != ds[0]) {
            if weak_key(&encode_key(d)) == weak_key(&encode_key(&ds[0])) {
                collisions += 1;
                wrong += u32::from(store.lookup_by_key_alone(d) == Some(0));
                refused += u32::from(store.lookup(d).is_none());
            }
        }
    }
    assert!(collisions > 100, "{collisions} collisions");
    assert_eq!(wrong, collisions);
    assert_eq!(refused, collisions);
}

/// P7.5.9: the key does not depend on certify-all, because no such field
/// is among the lookup fields. The fields are named here one by one: a new
/// field of `LookupFields` does not compile until someone decides whether
/// it belongs in the key.
#[test]
fn the_lookup_fields_are_these_and_certify_all_is_none_of_them() {
    let f = LookupFields {
        goal_path: b"g".to_vec(),
        task_hash: h(1),
        driver: b"d".to_vec(),
        pipeline: b"p".to_vec(),
        prover: b"z3".to_vec(),
        version: b"4".to_vec(),
        seed: Some(3),
        micros: 5,
        import_mark: true,
        options: vec![b"o".to_vec()],
    };
    let LookupFields { goal_path, task_hash, driver, pipeline, prover, version, seed, micros, import_mark, options } = f.clone();
    let key = encode_key(&f);
    // Each field once, in the order of the encoding.
    let expected = vec![
        Atom::Bytes(goal_path),
        Atom::Num(task_hash.w0),
        Atom::Num(task_hash.w1),
        Atom::Num(task_hash.w2),
        Atom::Num(task_hash.w3),
        Atom::Bytes(driver),
        Atom::Bytes(pipeline),
        Atom::Bytes(prover),
        Atom::Bytes(version),
        Atom::Num(1),
        Atom::Num(seed.unwrap()),
        Atom::Num(micros),
        Atom::Num(u64::from(import_mark)),
        Atom::Num(options.len() as u64),
        Atom::Bytes(options[0].clone()),
    ];
    assert_eq!(key, expected);
}
