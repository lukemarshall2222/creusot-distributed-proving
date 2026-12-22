// Feature: creusot-distributed-proving, Property 16: Canonical names mean identical declarations
// P-ID: P4.1.1, P4.1.2, P4.1.3, P4.1.4, P4.1.5, P4.1.7, P4.1.8, P4.1.9, P4.1.11, P4.1.14, P4.1.15, P4.1.20

//! The Canonicalizer on generated Printed_Goals (`arb_printed_goal`).
//!
//! The generator draws Printed_Goals from one pool of declarations and
//! knows, without the Canonicalizer, which symbols of two Printed_Goals
//! have identical declarations. The umbrella test compares that with the
//! names: equal names exactly for identical declarations under the same
//! Driver and Transformation_Pipeline hashes. It prints one Printed_Goal
//! in two styles (other bound variables, attributes, labels printed or
//! replaced, other comments) and asks for the same names; and it checks
//! the grammar of the names, the goal marker, the canonical printed
//! form, and the separation of the names of Negated_Goal_Assertions.

use std::collections::{BTreeMap, BTreeSet};

use dp_canon::{
    canon::{bound_name, canonical_name, canonicalize_with, norm, sha256, Digest},
    canonicalize,
    patterns::Patterns,
    script::{Script, Term},
    theory, CanonMap, Collisions, Input, Kind,
};
use dp_testkit::{
    config::cases,
    gen::printed_goal::{arb_named_goal, arb_printed_goal, arb_style, whole_pool, Bound, Marker, PrintedGoal, Style},
};
use proptest::prelude::*;

fn run(goal: &PrintedGoal, text: &str, partitions: &[Vec<u8>]) -> Result<CanonMap, dp_canon::CanonFailure> {
    canonicalize(&Input {
        print: text.as_bytes(),
        partitions,
        goal_path: &goal.goal_path,
        driver_hash: &goal.driver,
        pipeline_hash: &goal.pipeline,
    })
}

fn atoms(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Atom(a) => out.push(a.clone()),
        Term::List(list) => list.iter().for_each(|t| atoms(t, out)),
    }
}

fn tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    atoms(&Term::parse(text.as_bytes(), usize::MAX).expect("a canonical formula is a term"), &mut out);
    out
}

/// Whether `canonical` is `plain` with every declared symbol replaced by
/// its Canonical_Name, and nothing else changed.
fn renamed(plain: &Term, canonical: &Term, map: &CanonMap) -> bool {
    match (plain, canonical) {
        (Term::Atom(a), Term::Atom(b)) => a == b || map.sources.get(b).is_some_and(|(source, _)| source == a),
        (Term::List(a), Term::List(b)) => a.len() == b.len() && a.iter().zip(b).all(|(a, b)| renamed(a, b, map)),
        _ => false,
    }
}

/// What must hold of the names of one Printed_Goal.
fn check_one(goal: &PrintedGoal, text: &str, map: &CanonMap, patterns: &Patterns) -> Result<(), TestCaseError> {
    // Criterion 1: a name for every declared symbol, with the
    // constructors and selectors, and for every Assertion.
    let declared: BTreeSet<(String, char)> = goal.fingerprints().into_keys().collect();
    let named: BTreeSet<(String, char)> = map.names.keys().map(|(name, kind)| (name.clone(), kind.letter())).collect();
    prop_assert_eq!(&named, &declared);
    prop_assert_eq!(map.assertions.len(), goal.assertion_count());
    // The name map is a bijection.
    prop_assert_eq!(map.names.len(), map.sources.len());
    for ((source, kind), name) in &map.names {
        prop_assert_eq!(map.sources.get(name), Some(&(source.clone(), *kind)));
        prop_assert!(map.vocabulary.contains_key(name));
    }
    // Criteria 5 and 8, P4.1.7: every name is of the grammar, with the
    // letter of its kind, and is no word of a theory and no name of a
    // solver.
    let all = map
        .names
        .iter()
        .map(|((_, kind), name)| (name, *kind))
        .chain(map.assertions.iter().chain(&map.partitions).map(|a| (&a.name, a.kind)));
    for (name, kind) in all {
        prop_assert_eq!(canonical_name(name), Some(kind));
        prop_assert!(!theory::is_theory(name) && patterns.matching(name).is_none() && !bound_name(name));
        prop_assert!(map.descriptions.contains_key(name));
    }
    // Criterion 6, P4.1.8: the Negated_Goal_Assertion is the one that
    // the Driver marked.
    let goals: Vec<usize> = map.assertions.iter().enumerate().filter(|(_, a)| a.kind == Kind::Goal).map(|(i, _)| i).collect();
    prop_assert_eq!(&goals, &vec![goal.goal_index()]);
    prop_assert_eq!(&map.assertions[goals[0]].name, &map.goal);
    // P4.1.20: no canonical formula has a label, an attribute other than
    // a pattern, or a source name.
    for assertion in &map.assertions {
        for token in tokens(&assertion.formula) {
            prop_assert!(!goal.label_names().contains(&token.as_str()), "the label {} in {}", token, assertion.formula);
            prop_assert!(!matches!(token.as_str(), ":named" | ":qid" | ":weight" | ":skolemid"), "{}", assertion.formula);
            let declared = map.names.contains_key(&(token.clone(), Kind::Function)) || map.names.contains_key(&(token.clone(), Kind::Sort));
            // A token of the name of a declared symbol is a theory word
            // of the other kind (none in the pool).
            prop_assert!(!declared, "the source name {} in {}", token, assertion.formula);
        }
    }
    // P4.1.4: the canonical printed form is the print without labels
    // and attributes, under the name map.
    let plain = Script::parse(norm(text.as_bytes()).expect("a print that has its names").as_bytes(), usize::MAX).expect("a script");
    let canonical = Script::parse(map.canonical.as_bytes(), usize::MAX).expect("a script");
    prop_assert_eq!(plain.items.len(), canonical.items.len());
    for (a, b) in plain.items.iter().zip(&canonical.items) {
        match (a, b) {
            (dp_canon::script::Item::Command(a), dp_canon::script::Item::Command(b)) => {
                prop_assert!(renamed(a, b, map), "{}\n{}", a.print(), b.print())
            }
            _ => prop_assert!(false, "a comment in a canonical printed form"),
        }
    }
    Ok(())
}

/// A weak hash: `buckets` values.
fn weak<const BUCKETS: u8>(bytes: &[u8]) -> [u8; 32] {
    sha256(&[sha256(bytes)[0] % BUCKETS])
}

proptest! {
    #![proptest_config(cases("prop_canon", 256))]

    #[test]
    fn property_16_canonical_names(
        p in arb_printed_goal(),
        q in arb_printed_goal(),
        style in arb_style(),
        other in arb_style(),
        same_hashes in any::<bool>(),
    ) {
        let patterns = Patterns::pinned().expect("the list of the repository");
        let q = if same_hashes { PrintedGoal { driver: p.driver.clone(), pipeline: p.pipeline.clone(), ..q } } else { q };
        let (text, text_q) = (p.text(&style), q.text(&other));

        // P4.1.8 and criterion 10: names exactly with one Assertion in
        // the goal marker form; a failure names the Task_Hash.
        let (first, second) = (run(&p, &text, &[]), run(&q, &text_q, &[]));
        for (goal, text, result) in [(&p, &text, &first), (&q, &text_q, &second)] {
            prop_assert_eq!(result.is_ok(), goal.well_marked(), "{}\n{:?}", text, result.as_ref().err());
            match result {
                Ok(map) => check_one(goal, text, map, &patterns)?,
                Err(failure) => {
                    prop_assert_eq!(failure.task_hash, dp_formats::hash::task_hash(text.as_bytes(), &goal.driver, &goal.pipeline));
                    prop_assert!(failure.to_string().contains(&failure.task_hash.to_hex()));
                }
            }
            // Criterion 2: the same again.
            prop_assert_eq!(&run(goal, text, &[]), result);
        }

        // P4.1.2, P4.1.20 and the attributes: the same Printed_Goal in
        // another style has the same names and canonical formulas. The
        // name of the Negated_Goal_Assertion has the Task_Hash of the
        // text in it (criterion 7), so it is the same only for the same
        // text.
        if let Ok(map) = &first {
            let again = p.text(&other);
            let map2 = run(&p, &again, &[]).expect("one goal marker in every style");
            prop_assert_eq!(&map.names, &map2.names);
            prop_assert_eq!(&map.vocabulary, &map2.vocabulary);
            prop_assert_eq!(map.assertions.len(), map2.assertions.len());
            for (a, b) in map.assertions.iter().zip(&map2.assertions) {
                prop_assert_eq!(&a.formula, &b.formula);
                prop_assert_eq!(a.kind, b.kind);
                prop_assert_eq!(a.name == b.name, a.kind == Kind::Hypothesis || text == again, "{} {}", a.name, b.name);
            }
            prop_assert_eq!(&map.canonical, &map2.canonical);
            // P4.1.3: the steps without names, done twice, are the steps
            // done once; and they give the same for both styles.
            let once = norm(text.as_bytes()).expect("a print that is read");
            prop_assert_eq!(norm(once.as_bytes()), Ok(once.clone()));
            prop_assert_eq!(norm(again.as_bytes()), Ok(once.clone()));
        }

        let (Ok(mp), Ok(mq)) = (&first, &second) else { return Ok(()) };
        let same = p.driver == q.driver && p.pipeline == q.pipeline;
        // P4.1.1, P4.1.5 and P4.1.15, symbols: equal names exactly for
        // the same hashes, source name and kind, and identical
        // declarations, which the generator knows by the fingerprints.
        let (fp, fq) = (p.fingerprints(), q.fingerprints());
        for ((source, kind), name) in &mp.names {
            for ((source_q, kind_q), name_q) in &mq.names {
                let identical = same
                    && source == source_q
                    && kind == kind_q
                    && fp[&(source.clone(), kind.letter())] == fq[&(source_q.clone(), kind_q.letter())];
                prop_assert_eq!(name == name_q, identical, "{} {} of\n{}\nand {} of\n{}", source, kind.letter(), text, source_q, text_q);
                // P4.1.15: the relation is the same from the other side.
                prop_assert_eq!(mq.sources.get(name).is_some_and(|s| *s == (source_q.clone(), *kind_q)), name == name_q);
            }
        }
        // Assertions: equal names only for equal hashes, kinds and
        // canonical formulas (P4.1.1); Hypotheses with equal canonical
        // formulas under the same hashes have equal names (P4.1.5); and
        // equal canonical formulas only for the same formula of the
        // pool over symbols of the same names.
        let plain = Style { bound: Bound::Short, attributes: false, labels: false, noise: false };
        let (terms_p, terms_q) = (p.terms(&plain), q.terms(&plain));
        for (i, a) in mp.assertions.iter().enumerate() {
            for (j, b) in mq.assertions.iter().enumerate() {
                if a.name == b.name {
                    prop_assert!(same && a.kind == b.kind && a.formula == b.formula);
                    prop_assert_eq!(&terms_p[i], &terms_q[j]);
                }
                if same && a.formula == b.formula && a.kind == Kind::Hypothesis && b.kind == Kind::Hypothesis {
                    prop_assert_eq!(&a.name, &b.name);
                }
                if a.formula == b.formula {
                    prop_assert_eq!(&terms_p[i], &terms_q[j]);
                }
            }
        }
        // P4.1.9: the name of a Negated_Goal_Assertion is a name of the
        // other Printed_Goal only for the same goal path, Task_Hash and
        // hashes.
        let shared = mq.assertions.iter().any(|a| a.name == mp.goal) || mq.sources.contains_key(&mp.goal);
        prop_assert_eq!(shared, same && p.goal_path == q.goal_path && mp.task_hash == mq.task_hash);

        // Criterion 11 for a Session: with SHA-256, no two descriptions
        // of one name.
        let mut session = Collisions::default();
        prop_assert!(session.add(mp).is_empty() && session.add(mq).is_empty());
        prop_assert!(!session.failed(&mp.task_hash) && !session.failed(&mq.task_hash));
    }

    // Criterion 1 and P4.1.5 for Partition_Assumptions: each has a name
    // of its kind, by its canonical formula alone.
    #[test]
    fn partition_assumptions_have_names(p in arb_named_goal(), style in arb_style(), other in arb_style()) {
        let partitions: Vec<Vec<u8>> = p.terms(&style).into_iter().map(String::into_bytes).collect();
        let text = p.text(&style);
        let map = run(&p, &text, &partitions).expect("names");
        prop_assert_eq!(map.partitions.len(), partitions.len());
        let without = run(&p, &text, &[]).expect("names");
        prop_assert_eq!(&map.names, &without.names);
        prop_assert_eq!(&map.assertions, &without.assertions);
        for (partition, assertion) in map.partitions.iter().zip(&map.assertions) {
            prop_assert_eq!(canonical_name(&partition.name), Some(Kind::Partition));
            prop_assert_eq!(partition.kind, Kind::Partition);
            // The canonical formula of the term is that of the Assertion
            // with the same term; the name is another, by its kind.
            prop_assert_eq!(&partition.formula, &assertion.formula);
            prop_assert_ne!(&partition.name[5..], &assertion.name[5..]);
        }
        // The same terms with other bound variables: the same names.
        let renamed: Vec<Vec<u8>> = p.terms(&other).into_iter().map(String::into_bytes).collect();
        prop_assert_eq!(&run(&p, &text, &renamed).expect("names").partitions, &map.partitions);
        // A Partition_Assumption that is no term: a failure.
        let mut bad = partitions.clone();
        bad.push(b"(= 1".to_vec());
        prop_assert!(run(&p, &text, &bad).is_err());
    }

    // P4.1.11: with a weak hash, a name of two descriptions is a
    // canonicalization failure of every Printed_Goal that has it, within
    // one Printed_Goal and across those of a Session.
    #[test]
    fn collisions_are_failures(goals in prop::collection::vec((arb_named_goal(), arb_style()), 1..6), weakness in 0usize..3) {
        let digest: Digest = [weak::<2>, weak::<40>, weak::<251>][weakness];
        let mut session = Collisions::default();
        let mut maps: Vec<CanonMap> = Vec::new();
        for (goal, style) in &goals {
            let text = goal.text(style);
            let input = Input { print: text.as_bytes(), partitions: &[], goal_path: &goal.goal_path, driver_hash: &goal.driver, pipeline_hash: &goal.pipeline };
            match canonicalize_with(&input, digest) {
                // Within one Printed_Goal: names without a collision.
                Ok(map) => {
                    prop_assert_eq!(map.names.len(), map.sources.len());
                    let strong = canonicalize(&input).expect("names");
                    // As many descriptions as with SHA-256: no two share a name.
                    prop_assert_eq!(map.descriptions.len(), strong.descriptions.len());
                    session.add(&map);
                    maps.push(map);
                }
                // A failure only by a name of two descriptions or of
                // two symbols.
                Err(failure) => prop_assert!(failure.reason.contains("is the name of two"), "{}", failure),
            }
        }
        // Across the Printed_Goals: those that have a name of two
        // descriptions, by comparing every pair.
        let mut involved = BTreeSet::new();
        let mut by_name: BTreeMap<&String, Vec<(&Vec<u8>, dp_formats::hash::Hash)>> = BTreeMap::new();
        for map in &maps {
            for (name, description) in &map.descriptions {
                by_name.entry(name).or_default().push((description, map.task_hash));
            }
        }
        for users in by_name.values() {
            if users.iter().any(|(d, _)| *d != users[0].0) {
                involved.extend(users.iter().map(|(_, hash)| *hash));
            }
        }
        for map in &maps {
            prop_assert_eq!(session.failed(&map.task_hash), involved.contains(&map.task_hash));
        }
    }

    // P4.1.14: any bytes get names or a failure.
    #[test]
    fn any_bytes_get_names_or_a_failure(
        bytes in prop_oneof![
            prop::collection::vec(any::<u8>(), 0..300),
            (arb_printed_goal(), arb_style(), any::<prop::sample::Index>(), 0usize..20, "[ ()a-c!:|;\n]{0,6}").prop_map(|(goal, style, at, cut, put)| {
                let text = goal.text(&style).into_bytes();
                let at = at.index(text.len());
                let end = (at + cut).min(text.len());
                [&text[..at], put.as_bytes(), &text[end..]].concat()
            }),
        ],
        partition in "[ ()a-c0-9]{0,12}",
    ) {
        let input = Input { print: &bytes, partitions: &[partition.into_bytes()], goal_path: "g", driver_hash: b"d", pipeline_hash: b"p" };
        match canonicalize(&input) {
            Ok(map) => {
                prop_assert_eq!(map.task_hash, input.task_hash());
                prop_assert!(canonical_name(&map.goal) == Some(Kind::Goal));
            }
            Err(failure) => prop_assert_eq!(failure.task_hash, input.task_hash()),
        }
        let _ = norm(&bytes);
    }
}

fn names(text: &str) -> Result<CanonMap, dp_canon::CanonFailure> {
    canonicalize(&Input { print: text.as_bytes(), partitions: &[], goal_path: "g", driver_hash: b"d", pipeline_hash: b"p" })
}

const GOAL: &str = ";; Goal \"g\"\n(assert (not true))\n";

#[test]
fn the_whole_pool_gets_its_names_in_every_variant() {
    let patterns = Patterns::pinned().unwrap();
    for choice in 0..6 {
        let goal = whole_pool(choice, choice);
        for style in [Style::PLAIN, Style { bound: Bound::Quoted, attributes: false, labels: false, noise: true }] {
            let text = goal.text(&style);
            let map = run(&goal, &text, &[]).unwrap_or_else(|e| panic!("{e}\n{text}"));
            check_one(&goal, &text, &map, &patterns).unwrap_or_else(|e| panic!("{e}\n{text}"));
        }
    }
}

#[test]
fn what_is_no_printed_goal_is_a_failure() {
    for (text, why) in [
        (format!("(declare-const a Int)\n(declare-const a Int)\n{GOAL}"), "declared twice"),
        (format!("(declare-const let Int)\n{GOAL}"), "reserved word"),
        (format!("(push 1)\n{GOAL}"), "no command"),
        (format!("(declare-const v0_1 Int)\n{GOAL}"), "has the form of a name"),
        (format!("(declare-const dp_f_{} Int)\n{GOAL}", "a".repeat(52)), "has the form of a name"),
        (format!("(assert (forall ((x Int)) (! (> x 0) :named n)))\n{GOAL}"), "under a binder"),
        (format!("(assert (! true :named n))\n(assert (! false :named n))\n{GOAL}"), "defined twice"),
        (format!("(declare-const n Bool)\n(assert (! true :named n))\n{GOAL}"), "defined twice"),
        (format!("(assert (! true :named n))\n(declare-const n Bool)\n{GOAL}"), "a label and a declared symbol"),
        (format!("(set-logic ALL)\n(set-logic ALL)\n{GOAL}"), "set twice"),
        ("(assert (not true))\n".to_string(), "no Assertion is in the goal marker form"),
        (format!("{GOAL}{GOAL}"), "2 Assertions are in the goal marker form"),
        (format!("{GOAL}(assert (not"), "not read"),
        (format!("(declare-datatypes ((d 0)) ())\n{GOAL}"), "number of declarations"),
        (format!("(define-funs-rec ((f () Int)) ())\n{GOAL}"), "number of bodies"),
        (format!("(assert (let ((x)) x))\n{GOAL}"), "no binding"),
    ] {
        let failure = names(&text).expect_err(&text);
        assert!(failure.reason.contains(why), "{text}: {failure}");
    }
    // A marker before a command that is no Assertion marks nothing.
    assert!(names(";; Goal \"g\"\n(declare-const a Int)\n(assert (not true))\n").is_err());
    // The marker is the comment of the Driver, not a text like it.
    for comment in [";Goal \"g\"", ";; Goals", "; ; Goal x", ";; goal \"g\"", ";;; Goal x"] {
        assert!(names(&format!("{comment}\n(assert (not true))\n")).is_err(), "{comment}");
    }
    for comment in [";; Goal \"g\"", ";; Goal g", ";; Goal \"g\"\n;; File \"a.rs\", line 1, characters 1-2", ";; Goal g\n\n  ; more"] {
        assert!(names(&format!("{comment}\n(assert (not true))\n")).is_ok(), "{comment}");
    }
}

#[test]
fn a_label_reference_is_the_labelled_term() {
    // Criterion 15: the reference is replaced before the label is removed.
    let with = names(&format!(
        "(declare-fun p (Int) Bool)\n(assert (=> (! (p 1) :named l1) (! (p 2) :named l2 :qid q)))\n(assert (or l1 (and l2 l1)))\n{GOAL}"
    ))
    .unwrap();
    let without = names(&format!("(declare-fun p (Int) Bool)\n(assert (=> (p 1) (p 2)))\n(assert (or (p 1) (and (p 2) (p 1))))\n{GOAL}")).unwrap();
    let formulas = |map: &CanonMap| map.assertions.iter().map(|a| (a.name.clone(), a.formula.clone())).collect::<Vec<_>>();
    assert_eq!(formulas(&with)[..2], formulas(&without)[..2]);
    assert_eq!(with.names, without.names);
    // A label of a label.
    let nested = names(&format!("(assert (! (! true :named a) :named b))\n(assert (and a b))\n{GOAL}")).unwrap();
    assert_eq!(nested.assertions[1].formula, "(and true true)");
    // A bound variable of the name of a label is the variable.
    let bound = names(&format!("(assert (! true :named a))\n(assert (forall ((a Bool)) a))\n{GOAL}")).unwrap();
    assert_eq!(bound.assertions[1].formula, "(forall ((v0_0 Bool)) v0_0)");
}

#[test]
fn bound_variables_are_named_by_their_binders() {
    let map = names(&format!(
        "(declare-fun f (Int Int) Bool)\n(assert (forall ((x Int) (y Int)) (exists ((x Int)) (let ((z x) (x y)) (f x z)))))\n{GOAL}"
    ))
    .unwrap();
    let f = &map.names[&("f".to_string(), Kind::Function)];
    assert_eq!(map.assertions[0].formula, format!("(forall ((v0_0 Int) (v0_1 Int)) (exists ((v1_0 Int)) (let ((v2_0 v1_0) (v2_1 v0_1)) ({f} v2_1 v2_0))))"));
    // Uninterpreted symbols of equal sorts keep distinct names; a sort
    // and a function of one name have two.
    let map = names(&format!("(declare-sort t 0)\n(declare-const a t)\n(declare-const b t)\n(declare-fun t (t) t)\n{GOAL}")).unwrap();
    let all: BTreeSet<&String> = map.names.values().collect();
    assert_eq!(all.len(), 4);
    assert_eq!(map.vocabulary[&map.names[&("t".to_string(), Kind::Function)]], format!("(({0}) {0})", map.names[&("t".to_string(), Kind::Sort)]));
    // A tester has the name of its constructor.
    let map = names(&format!("(declare-datatype d ((c1) (c2 (s1 Int))))\n(declare-const x d)\n(assert ((_ is c2) x))\n{GOAL}")).unwrap();
    let (c2, x) = (&map.names[&("c2".to_string(), Kind::Function)], &map.names[&("x".to_string(), Kind::Function)]);
    assert_eq!(map.assertions[0].formula, format!("((_ is {c2}) {x})"));
}

#[test]
fn a_marker_variant_changes_only_the_goal_name() {
    let goal = whole_pool(0, 1);
    let a = run(&goal, &goal.text(&Style::PLAIN), &[]).unwrap();
    let other = PrintedGoal { marker: Marker::One(false), ..goal.clone() };
    let b = run(&other, &other.text(&Style::PLAIN), &[]).unwrap();
    assert_eq!(a.names, b.names);
    assert_ne!(a.goal, b.goal);
    let moved = PrintedGoal { goal_path: "pool.other".to_string(), ..goal.clone() };
    let c = run(&moved, &moved.text(&Style::PLAIN), &[]).unwrap();
    assert_ne!(a.goal, c.goal);
    for (x, y) in a.assertions.iter().zip(&c.assertions) {
        assert_eq!(x.formula, y.formula);
        assert_eq!(x.name == y.name, x.kind == Kind::Hypothesis);
    }
}
