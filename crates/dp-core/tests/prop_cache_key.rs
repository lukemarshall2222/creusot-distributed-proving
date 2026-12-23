// Feature: creusot-distributed-proving, Property 29: Cache hits reuse only what nothing could have changed
// P-ID: P7.5.1, P7.5.2, P7.5.3, P7.5.5, P7.5.6, P7.5.8, P7.5.9, P7.1.6, P5.5.5, P5.5.7

//! Tests of the Cache_Key encoding and of the validation of entries
//! (`cache_key.rs`): two run descriptions have the same encoding only if
//! they are the same, a lookup accepts only its own encoding, and an entry
//! is valid only with a pinned binary, the scaled time limit and the
//! recomputed import-set hash.

use dp_core::{
    cache_key::{encode_key, lookup_ok, may_need_certification, validate_entry, LookupFields, Validation, ValidationFacts},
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
        checkers: vec![b"ethos".to_vec(), b"signature".to_vec()],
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
    for (c, checker) in base.checkers.iter().enumerate() {
        for i in 0..checker.len() {
            let mut g = base.clone();
            g.checkers[c][i] ^= 1;
            variants.push(g);
        }
    }
    let mut swapped = base.clone();
    swapped.options.swap(0, 1);
    variants.push(swapped);
    let mut swapped = base.clone();
    swapped.checkers.swap(0, 1);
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
        prop_assert_eq!(key.len(), 15 + f.options.len() + f.checkers.len());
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
        checkers: vec![b"c".to_vec(), b"k".to_vec()],
    };
    let LookupFields { goal_path, task_hash, driver, pipeline, prover, version, seed, micros, import_mark, options, checkers } =
        f.clone();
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
        Atom::Num(checkers.len() as u64),
        Atom::Bytes(checkers[0].clone()),
        Atom::Bytes(checkers[1].clone()),
    ];
    assert_eq!(key, expected);
}

// ---- Checker identities (P7.5.6) --------------------------------------------

/// The identity of a pinned checker as the Front_End prints it: the
/// canonical form of name, version, binary hash and option list. Here it
/// is a list with a length before every part, which is as injective.
fn identity(name: &[u8], version: &[u8], binary: u8, options: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut part = |bytes: &[u8]| {
        out.extend((bytes.len() as u32).to_be_bytes());
        out.extend(bytes);
    };
    part(name);
    part(version);
    part(&[binary; 32]);
    part(&(options.len() as u32).to_be_bytes());
    options.iter().for_each(|o| part(o));
    out
}

/// R7.5 criterion 1: which run descriptions may need certification. The
/// rule has two inputs, and certify-all is neither (P7.5.9).
#[test]
fn a_run_description_may_need_certification_by_its_mark_or_its_solver() {
    assert!(!may_need_certification(false, true));
    assert!(may_need_certification(true, true));
    assert!(may_need_certification(false, false));
    assert!(may_need_certification(true, false));
}

/// P7.5.6: for a run description that may need certification, a change of
/// the version, the binary hash or the option list of a pinned checker
/// changes the encoding, and an entry stored before the change is not
/// accepted after it. A run description that cannot need certification
/// has no checker identity, so the same change leaves its key as it is.
#[test]
fn the_identity_of_a_pinned_checker_is_in_the_key_of_what_may_need_it() {
    let options: [&[u8]; 3] = [b"--include=<signature>/Cpc.eo", b"--reference=<input>", b"--require-proof-of-false"];
    let pinned = |ethos: Vec<u8>, second: Vec<u8>| vec![ethos, second];
    let ethos = identity(b"ethos", b"0.2.2", 0xb1, &options);
    // A second checker, as a Lock_File with two would have it.
    let second = identity(b"second", b"1.1", 0xc2, &[b"check", b"--strict"]);
    let description = |import_mark: bool, unpatched_listed: bool, checkers: &[Vec<u8>]| LookupFields {
        goal_path: b"file/Theory/goal".to_vec(),
        task_hash: h(1),
        driver: b"driver".to_vec(),
        pipeline: Vec::new(),
        prover: b"cvc5".to_vec(),
        version: b"1.3".to_vec(),
        seed: None,
        micros: 1_000_000,
        import_mark,
        options: vec![b"--seed".to_vec()],
        checkers: if may_need_certification(import_mark, unpatched_listed) { checkers.to_vec() } else { Vec::new() },
    };
    let changes: Vec<(&str, Vec<Vec<u8>>)> = vec![
        ("version", pinned(identity(b"ethos", b"0.2.3", 0xb1, &options), second.clone())),
        ("binary hash", pinned(identity(b"ethos", b"0.2.2", 0xb2, &options), second.clone())),
        ("an option less", pinned(identity(b"ethos", b"0.2.2", 0xb1, &options[..2]), second.clone())),
        ("another option", pinned(identity(b"ethos", b"0.2.2", 0xb1, &[options[0], b"--reference=<other>", options[2]]), second.clone())),
        ("the order of the options", pinned(identity(b"ethos", b"0.2.2", 0xb1, &[options[1], options[0], options[2]]), second.clone())),
        ("name", pinned(identity(b"ethos2", b"0.2.2", 0xb1, &options), second.clone())),
        ("the other checker", pinned(ethos.clone(), identity(b"second", b"1.2", 0xc2, &[b"check", b"--strict"]))),
        ("a checker less", vec![ethos.clone()]),
        ("the checkers in another order", pinned(second.clone(), ethos.clone())),
        ("no checker", Vec::new()),
    ];
    for (import_mark, unpatched_listed) in [(false, false), (true, true), (true, false)] {
        let before = encode_key(&description(import_mark, unpatched_listed, &pinned(ethos.clone(), second.clone())));
        for (what, checkers) in &changes {
            let after = encode_key(&description(import_mark, unpatched_listed, checkers));
            assert_ne!(after, before, "{what}");
            assert!(!lookup_ok(&before, &after) && !lookup_ok(&after, &before), "{what}");
        }
        // With the same checkers it is the same key.
        assert_eq!(encode_key(&description(import_mark, unpatched_listed, &pinned(ethos.clone(), second.clone()))), before);
    }
    // An Unpatched_Solver without imports: its proofs are proved-standalone
    // with certify-all off, and the checkers have no part in its key.
    let before = encode_key(&description(false, true, &pinned(ethos.clone(), second.clone())));
    for (what, checkers) in &changes {
        assert_eq!(encode_key(&description(false, true, checkers)), before, "{what}");
    }
    // With a pinned checker the two kinds of description share no entry:
    // the list of identities has its length in the encoding.
    let needing = encode_key(&description(false, false, &pinned(ethos.clone(), second.clone())));
    assert!(!lookup_ok(&needing, &before) && !lookup_ok(&before, &needing));
}

// ---- Entries that report a proof and need a certificate (P7.1.6, P5.5.5, P5.5.7)

use dp_core::{
    certification::Limits,
    frontend::{self, Config, Effect, FrontEnd, Input, Pass, Place, Reply, Run, State},
    labels::{Outcome, ProverAnswer},
    machine::{LogEntry, Machine},
    race::HardnessRule,
    verdict::{CheckFacts, Label, ResultFields},
};

/// A Session with certification, the proof limit 5 and the check limit 3,
/// in which the prover 1 is an Unpatched_Solver and the prover 2 is none.
fn certifying(certify_all: bool) -> Config {
    Config { partitioning: false,
        local_jobs: 2,
        seeds: 1,
        portfolio: 0,
        hardness: HardnessRule::EveryEscalated,
        max_open: usize::MAX,
        race_limit: 0,
        fast_remote: false,
        job_margin: 5,
        goal_limit: 0,
        local_racer: false,
        certify: true,
        cert_limits: Limits { proof: 5, check: 3 },
        silence_limit: 0,
        beat_period: u64::MAX,
        certify_all,
        fallback_unresolved: false,
        stop_on_invalid: false,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
        empty_imports_hash: h(0),
        sharing: false,
    }
}

/// What a valid entry of the prover stores: a proof of the Goal as it is
/// printed in this Session.
fn stored_proof(prover: u64) -> frontend::Evidence {
    let fields = ResultFields {
        answer: ProverAnswer::Valid,
        task_hash: h(7),
        partition: false,
        imports: 0,
        imports_hash: h(0),
        prover,
        version: 1,
        binary_hash: h(1),
    };
    frontend::Evidence { fields, local_task_hash: h(7), task_count: 1, binary_mismatch: false, unmarked: false }
}

/// The call 9 on the Goal 5, at the lookup of its run description, and
/// the step that reads the entry at 10.
fn read_entry(certify_all: bool, prover: u64) -> dp_core::machine::Step<State, Effect> {
    let mut state = FrontEnd::init(&certifying(certify_all));
    for input in [
        Input::SessionStart { now: 0, cluster: false },
        Input::GoalAnnounced { now: 0, goal: 5 },
        Input::ProverCall { now: 0, rid: 9, goal: 5, prover, pass: Pass::Fast, micros: 4 },
    ] {
        state = frontend::step(state, input).state;
    }
    assert_eq!(state.calls[0].place, Place::Printing);
    frontend::step(state, Input::CacheHit { now: 10, rid: 9, evidence: stored_proof(prover), remote: None })
}

const ACCEPTED: CheckFacts = CheckFacts {
    produced: true,
    checker_pinned: true,
    signature_pinned: true,
    bound_to_local_print: true,
    accepted: true,
    complete: true,
    stored: true,
    options_listed: true,
    assumptions_asserted: true,
    in_fragment: true,
};

/// The ten ways in which one fact of a check fails.
fn failing_checks() -> Vec<CheckFacts> {
    (0..10)
        .map(|k| {
            let mut bits = [true; 10];
            bits[k] = false;
            let [produced, checker_pinned, signature_pinned, bound_to_local_print, accepted, complete, stored, options_listed, assumptions_asserted, in_fragment] =
                bits;
            CheckFacts {
                produced,
                checker_pinned,
                signature_pinned,
                bound_to_local_print,
                accepted,
                complete,
                stored,
                options_listed,
                assumptions_asserted,
                in_fragment,
            }
        })
        .collect()
}

/// R7.1 criterion 6, P7.1.6, P5.5.5: an entry that reports a proof gets
/// the label of a Result that is received when it is read. Where that
/// Result would need a certificate, the entry gives no answer and no
/// Verdict by itself: a certification starts at the read, and the Verdict
/// is certified only after a check of this Session with every fact. With
/// certify-all off, the entry of an Unpatched_Solver is proved-standalone
/// at once, as its Result would be.
// P-ID: P7.1.6, P5.5.5
#[test]
fn a_stored_proof_is_certified_only_by_a_check_of_this_session() {
    let standalone = read_entry(false, 1);
    assert_eq!(standalone.effects, vec![Effect::Answer { rid: 9, reply: Reply::Valid }]);
    assert_eq!(standalone.log, vec![LogEntry::Proved { call: 9 }]);
    assert_eq!(standalone.state.verdicts.entries[0].label, Label::ProvedStandalone);
    assert_eq!(standalone.state.routes.cached, vec![5]);
    for (certify_all, prover) in [(false, 2), (true, 1), (true, 2)] {
        let read = read_entry(certify_all, prover);
        // No answer and no Verdict from the entry: only the request.
        assert_eq!(read.effects, vec![Effect::Certify { rid: 9, run: Run::Own, local: true }], "{certify_all} {prover}");
        assert_eq!(read.log, vec![LogEntry::Lost { call: 9, outcome: Outcome::Unchecked }]);
        assert!(read.state.verdicts.entries.is_empty() && read.state.routes.cached.is_empty());
        let cert = read.state.calls[0].cert.expect("the certification of the entry");
        // It starts when the entry is read.
        assert!(cert.entry && !cert.proved);
        assert_eq!((cert.by.proof, cert.by.label), (15, 18));
        assert_eq!(read.state.calls[0].place, Place::Certifying);
        // A certificate without the proofs of this Session is none.
        let early = frontend::step(read.state.clone(), Input::Certificate { now: 11, rid: 9, run: Run::Own, facts: ACCEPTED });
        assert!(early.state.verdicts.entries.is_empty(), "{certify_all} {prover}");
        let proved = frontend::step(read.state, Input::Proof { now: 11, rid: 9, run: Run::Own });
        assert_eq!(proved.effects, vec![Effect::Check { rid: 9, run: Run::Own }]);
        let checked = frontend::step(proved.state, Input::Certificate { now: 18, rid: 9, run: Run::Own, facts: ACCEPTED });
        assert_eq!(checked.effects, vec![Effect::Answer { rid: 9, reply: Reply::Valid }]);
        assert_eq!(checked.log, vec![LogEntry::Certified { call: 9 }]);
        assert_eq!(checked.state.verdicts.entries.len(), 1);
        assert_eq!((checked.state.verdicts.entries[0].goal, checked.state.verdicts.entries[0].label), (5, Label::Certified));
    }
}

/// R5.5 criterion 6, P5.5.7: in certify-all mode an entry that reports a
/// proof and does not get the label certified is a miss. Whichever fact of
/// the check fails, and whichever deadline passes: there is no answer and
/// no Verdict from the entry, the Goal is not excluded from the
/// Local_Fast_Pass, and the call is printed and run as if the Result_Cache
/// had nothing. The run that follows is labelled as any run.
// P-ID: P5.5.7, P7.5.9
#[test]
fn in_certify_all_mode_a_stored_proof_without_its_certificate_is_a_miss() {
    for prover in [1, 2] {
        let read = read_entry(true, prover).state;
        let proved = frontend::step(read.clone(), Input::Proof { now: 11, rid: 9, run: Run::Own }).state;
        let mut misses = Vec::new();
        for facts in failing_checks() {
            misses.push((frontend::step(proved.clone(), Input::Certificate { now: 12, rid: 9, run: Run::Own, facts }), false));
        }
        // The check with every fact, after the certification deadline.
        misses.push((frontend::step(proved.clone(), Input::Certificate { now: 19, rid: 9, run: Run::Own, facts: ACCEPTED }), false));
        // The proof deadline without the proofs, and the certification
        // deadline without the check.
        misses.push((frontend::step(read.clone(), Input::Tick { now: 16 }), true));
        misses.push((frontend::step(proved.clone(), Input::Tick { now: 19 }), true));
        assert_eq!(misses.len(), 13);
        for (k, (miss, at_deadline)) in misses.into_iter().enumerate() {
            let print = Effect::Print { rid: 9 };
            let expected =
                if at_deadline { vec![Effect::CancelCertificate { rid: 9, run: Run::Own }, print] } else { vec![print] };
            assert_eq!(miss.effects, expected, "miss {k} of prover {prover}");
            assert_eq!(miss.log, vec![LogEntry::Missed { call: 9 }], "miss {k}");
            let state = miss.state;
            assert!(state.verdicts.entries.is_empty(), "miss {k}");
            assert!(state.routes.cached.is_empty() && state.routes.kept.is_empty(), "miss {k}");
            assert_eq!((state.calls.len(), state.calls[0].place, state.calls[0].cert), (1, Place::Printing, None), "miss {k}");
            // What the certification still sends changes nothing.
            let late = frontend::step(state.clone(), Input::Certificate { now: 13, rid: 9, run: Run::Own, facts: ACCEPTED });
            assert!(late.effects.is_empty() && late.state == state, "miss {k}");
            // The call runs on this machine: the Local_Fast_Pass.
            let printed = frontend::step(state, Input::PrintFacts { now: 20, rid: 9, task_count: 1 });
            assert_eq!(printed.effects, vec![Effect::StartLocal { rid: 9 }], "miss {k}");
            // Its proof needs a certificate of its own, and without one the
            // call is answered: a run is no entry.
            let ran = frontend::step(printed.state, Input::LocalRun { now: 30, rid: 9, evidence: stored_proof(prover) });
            assert_eq!(ran.effects, vec![Effect::Certify { rid: 9, run: Run::Own, local: true }], "miss {k}");
            assert!(!ran.state.calls[0].cert.expect("the certification of the run").entry);
            let unchecked = frontend::step(ran.state, Input::Tick { now: 36 });
            assert_eq!(
                unchecked.effects,
                vec![Effect::CancelCertificate { rid: 9, run: Run::Own }, Effect::Answer { rid: 9, reply: Reply::Unknown }],
                "miss {k}"
            );
            assert!(matches!(unchecked.log[..], [LogEntry::Uncertified { call: 9, late: false, .. }]), "miss {k}");
            assert!(unchecked.state.verdicts.entries.is_empty());
        }
    }
}

/// With certify-all off the same entry is a hit with the label unchecked,
/// as R7.1 criterion 6 gives it: the call has its answer from the entry,
/// and nothing is run for it. The setting is no field of the key (P7.5.9),
/// so it is the same entry that the two modes read.
// P-ID: P7.1.6, P7.5.9
#[test]
fn with_certify_all_off_a_stored_proof_without_its_certificate_is_unchecked() {
    let read = read_entry(false, 2).state;
    let proved = frontend::step(read.clone(), Input::Proof { now: 11, rid: 9, run: Run::Own }).state;
    let answer = Effect::Answer { rid: 9, reply: Reply::Unknown };
    for facts in failing_checks() {
        let out = frontend::step(proved.clone(), Input::Certificate { now: 12, rid: 9, run: Run::Own, facts });
        assert_eq!(out.effects, vec![answer.clone()]);
        assert!(matches!(out.log[..], [LogEntry::Lost { call: 9, .. }]), "{:?}", out.log);
        assert!(out.state.verdicts.entries.is_empty() && out.state.calls.is_empty());
    }
    let out = frontend::step(read, Input::Tick { now: 16 });
    assert_eq!(out.effects, vec![Effect::CancelCertificate { rid: 9, run: Run::Own }, answer]);
    assert!(matches!(out.log[..], [LogEntry::Uncertified { call: 9, late: false, .. }]));
}
