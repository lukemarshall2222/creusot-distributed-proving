// Feature: creusot-distributed-proving, Property 18: Renaming round-trips and unmapped symbols drop the item
// P-ID: P4.1.17, P4.1.18

//! The names at the border of a Job's solver (`dp_worker::names`, R4.1
//! criteria 13 and 16 to 19) on generated Printed_Goals.
//!
//! A term over the source names of a Printed_Goal and theory symbols is
//! exported in Canonical_Names and delivered back as the same term, and
//! a term over the Canonical_Vocabulary is delivered in source names and
//! exported back as the same term (P4.1.17). A term with a symbol that
//! the name map does not have is not passed in either direction, and the
//! log lists exactly the unmapped symbols (P4.1.18). Nothing passes for
//! a Job whose Printed_Goal has a canonicalization failure. A term that
//! one Job exports is delivered to another Job exactly if the other has
//! every symbol of it with an identical declaration.

use std::collections::BTreeSet;

use dp_canon::{canon::canonical_name, script::Term, theory, Input, Kind};
use dp_testkit::{
    config::cases,
    gen::printed_goal::{arb_named_goal, arb_printed_goal_with, arb_style, Marker, PrintedGoal, Style},
};
use dp_worker::names::{JobNames, Shared};
use proptest::prelude::*;

fn job(goal: &PrintedGoal, text: &str) -> JobNames {
    JobNames::of(&Input {
        print: text.as_bytes(),
        partitions: &[],
        goal_path: &goal.goal_path,
        driver_hash: &goal.driver,
        pipeline_hash: &goal.pipeline,
    })
}

fn terms(texts: &[String]) -> Vec<Term> {
    texts.iter().map(|text| Term::parse(text.as_bytes(), usize::MAX).expect("a term")).collect()
}

fn atoms(term: &Term, out: &mut Vec<String>) {
    match term {
        Term::Atom(a) => out.push(a.clone()),
        Term::List(list) => list.iter().for_each(|t| atoms(t, out)),
    }
}

/// The term with the atom at place `at` (among its atoms, counted in
/// order) replaced.
fn with_atom(term: &Term, at: &mut usize, new: &str) -> Term {
    match term {
        Term::Atom(_) => {
            let here = *at == 0;
            *at = at.wrapping_sub(1);
            if here { Term::atom(new) } else { term.clone() }
        }
        Term::List(list) => Term::List(list.iter().map(|t| with_atom(t, at, new)).collect()),
    }
}

proptest! {
    #![proptest_config(cases("prop_rename", 256))]

    #[test]
    fn property_18_renaming_round_trips(
        p in arb_named_goal(),
        q in arb_named_goal(),
        style in arb_style(),
        other in arb_style(),
        what in prop_oneof![Just(Shared::Lemma), Just(Shared::Hint)],
        strangers in prop::collection::btree_set("zz_[a-z]{1,4}|k![0-9]{1,2}|@sk_[0-9]|\\|new [a-z]\\|", 1..4),
        places in prop::collection::vec(any::<prop::sample::Index>(), 4),
    ) {
        let text = p.text(&style);
        let mut names = job(&p, &text);
        // Criterion 16: the solver reads the print as it is.
        prop_assert_eq!(names.solver_input(), text.as_bytes());
        let map = names.names().clone().expect("one goal marker");
        prop_assert!(names.take_log().is_empty());

        // P4.1.17, from source names: there and back.
        let source = terms(&p.terms(&other));
        let exported = names.export(what, &source).expect("every symbol is of the Printed_Goal or of a theory");
        prop_assert_eq!(exported.len(), source.len());
        for (there, here) in exported.iter().zip(&source) {
            // No source name of a declared symbol is left: an atom is a
            // Canonical_Name of the map, a theory symbol or literal, or
            // a variable that the term binds, which the source has at
            // the same place.
            let (mut renamed, mut original) = (Vec::new(), Vec::new());
            atoms(there, &mut renamed);
            atoms(here, &mut original);
            prop_assert_eq!(renamed.len(), original.len());
            for (new, old) in renamed.iter().zip(&original) {
                match map.sources.get(new) {
                    Some((name, _)) => prop_assert_eq!(name, old),
                    None => prop_assert_eq!(new, old),
                }
                prop_assert!(new == old || !theory::is_theory(old), "the theory symbol {} was renamed", old);
            }
        }
        prop_assert_eq!(names.deliver(what, &exported), Some(source.clone()));
        // From the Canonical_Vocabulary: the canonical formulas of the
        // Printed_Goal, back and there.
        let canonical: Vec<Term> = terms(&map.assertions.iter().map(|a| a.formula.clone()).collect::<Vec<_>>());
        let delivered = names.deliver(what, &canonical).expect("every name is of the name map");
        for term in &delivered {
            let mut all = Vec::new();
            atoms(term, &mut all);
            prop_assert!(all.iter().all(|a| canonical_name(a).is_none()), "a Canonical_Name is left in {}", term.print());
        }
        prop_assert_eq!(names.export(what, &delivered), Some(canonical.clone()));
        prop_assert!(names.take_log().is_empty());

        // P4.1.18: symbols that the name map does not have, put in the
        // place of atoms of the terms. Nothing passes, and the log
        // lists exactly these symbols.
        let strangers: Vec<String> = strangers.into_iter().collect();
        for (direction, clean) in [(0, &source), (1, &canonical)] {
            let mut dirty = clean.clone();
            let mut put = BTreeSet::new();
            for (k, stranger) in strangers.iter().enumerate() {
                let which = places[k].index(dirty.len());
                let mut all = Vec::new();
                atoms(&dirty[which], &mut all);
                // In the place of a declared symbol that stays one: not
                // `c`, which a formula of the pool also binds, and no
                // constructor without arguments, whose place in a
                // pattern of a `match` is the place of a variable.
                let stays = |source: &str| !["c", "nil", "leaf", "fnil"].contains(&source);
                let known = |a: &String| {
                    if direction == 0 {
                        map.names.contains_key(&(a.clone(), Kind::Function)) && stays(a)
                    } else {
                        map.sources.get(a).is_some_and(|(source, kind)| *kind == Kind::Function && stays(source))
                    }
                };
                let candidates: Vec<usize> = all.iter().enumerate().filter(|(_, a)| known(a)).map(|(i, _)| i).collect();
                if candidates.is_empty() {
                    continue;
                }
                let mut at = candidates[places[3].index(candidates.len())];
                dirty[which] = with_atom(&dirty[which], &mut at, stranger);
                put.insert(stranger.clone());
            }
            if put.is_empty() {
                continue;
            }
            let passed = if direction == 0 { names.export(what, &dirty) } else { names.deliver(what, &dirty) };
            prop_assert_eq!(passed, None);
            let log = names.take_log();
            prop_assert_eq!(log.len(), 1);
            let listed = log[0].split_once("unmapped symbols: ").map(|(_, list)| list.to_string());
            let expected = put.iter().cloned().collect::<Vec<_>>().join(" ");
            prop_assert_eq!(listed.as_deref(), Some(expected.as_str()), "{}", log[0]);
            let word = if what == Shared::Lemma { "Lemma dropped" } else { "Instantiation_Hint dropped" };
            prop_assert!(log[0].contains(word));
        }

        // From one Job to another: a term is delivered exactly if the
        // other Job has every declared symbol of it under the same
        // Canonical_Name, that is, with an identical declaration; and
        // then it is the term in the other Job's source names, which
        // are the same names.
        let text_q = q.text(&other);
        let mut there = job(&q, &text_q);
        let map_q = there.names().clone().expect("one goal marker");
        for (term, original) in exported.iter().zip(&source) {
            let mut all = Vec::new();
            atoms(term, &mut all);
            let missing: BTreeSet<String> =
                all.iter().filter(|a| canonical_name(a).is_some() && !map_q.sources.contains_key(*a)).cloned().collect();
            let delivered = there.deliver(what, std::slice::from_ref(term));
            let log = there.take_log();
            if missing.is_empty() {
                prop_assert_eq!(delivered, Some(vec![original.clone()]));
                prop_assert!(log.is_empty());
            } else {
                prop_assert_eq!(delivered, None);
                let expected = missing.into_iter().collect::<Vec<_>>().join(" ");
                prop_assert_eq!(log, vec![format!("{} dropped, not delivered: unmapped symbols: {expected}", if what == Shared::Lemma { "Lemma" } else { "Instantiation_Hint" })]);
            }
        }
    }

    // Criterion 13: nothing leaves or enters a Job whose Printed_Goal
    // has a canonicalization failure, and the failure is logged.
    #[test]
    fn nothing_passes_for_a_job_with_a_canonicalization_failure(
        p in arb_printed_goal_with(prop_oneof![Just(Marker::Missing), Just(Marker::Two), Just(Marker::Misplaced)]),
        style in arb_style(),
    ) {
        let text = p.text(&style);
        let mut names = job(&p, &text);
        let hash = dp_formats::hash::task_hash(text.as_bytes(), &p.driver, &p.pipeline).to_hex();
        let log = names.take_log();
        prop_assert_eq!(log.len(), 1);
        prop_assert!(log[0].contains("canonicalization failure") && log[0].contains(&hash), "{}", log[0]);
        prop_assert_eq!(names.solver_input(), text.as_bytes());
        let source = terms(&p.terms(&style));
        for what in [Shared::Lemma, Shared::Hint] {
            prop_assert_eq!(names.export(what, &source), None);
            prop_assert_eq!(names.export(what, &[]), None);
            prop_assert_eq!(names.deliver(what, &[Term::atom("true")]), None);
            let log = names.take_log();
            prop_assert_eq!(log.len(), 3);
            prop_assert!(log.iter().all(|line| line.contains("canonicalization failure") && line.contains(&hash)));
        }
    }
}

#[test]
fn a_name_that_a_binder_would_capture_drops_the_term() {
    let text = "(declare-fun x () Int)\n(declare-fun f (Int) Bool)\n;; Goal g\n(assert (not (f x)))\n";
    let goal_names = |text: &str| {
        JobNames::of(&Input { print: text.as_bytes(), partitions: &[], goal_path: "g", driver_hash: b"d", pipeline_hash: b"p" })
    };
    let mut names = goal_names(text);
    let map = names.names().clone().unwrap();
    let (x, f) = (&map.names[&("x".to_string(), Kind::Function)], &map.names[&("f".to_string(), Kind::Function)]);
    // In Canonical_Names the bound variable `x` and the symbol are two
    // things; in source names they would be one.
    let lemma = Term::parse(format!("(forall ((x Int)) (=> (f x) ({f} {x})))").as_bytes(), usize::MAX).unwrap();
    assert_eq!(names.deliver(Shared::Lemma, &[lemma]), None);
    let log = names.take_log();
    assert_eq!(log, vec![format!("Lemma dropped, not delivered: unmapped symbols: f; names that a binder of the term would capture: x")]);
    // With another bound variable it is delivered, and exported back.
    let lemma = Term::parse(format!("(forall ((y Int)) (=> ({f} y) ({f} {x})))").as_bytes(), usize::MAX).unwrap();
    let delivered = names.deliver(Shared::Lemma, std::slice::from_ref(&lemma)).unwrap();
    assert_eq!(delivered[0].print(), "(forall ((y Int)) (=> (f y) (f x)))");
    assert_eq!(names.export(Shared::Lemma, &delivered), Some(vec![lemma]));
    // Theory symbols, literals, keywords, indexed identifiers and
    // testers stay; sorts are renamed as sorts.
    let text = "(declare-sort f 0)\n(declare-fun f (f) f)\n(declare-datatype d ((c (s f))))\n;; Goal g\n(assert (not true))\n";
    let mut names = goal_names(text);
    let map = names.names().clone().unwrap();
    let term = Term::parse(b"(forall ((v f) (w d)) (! (and ((_ is c) w) (= (f v) (s w)) (= ((_ extract 3 1) #b1010) #b101) (< 1 2.5)) :pattern ((f v)) :qid f))", usize::MAX).unwrap();
    let exported = names.export(Shared::Hint, std::slice::from_ref(&term)).unwrap();
    let (sort, function) = (&map.names[&("f".to_string(), Kind::Sort)], &map.names[&("f".to_string(), Kind::Function)]);
    let printed = exported[0].print();
    assert!(printed.starts_with(&format!("(forall ((v {sort}) (w dp_s_")), "{printed}");
    assert!(printed.contains(&format!("(= ({function} v) (dp_f_")) && printed.contains("((_ extract 3 1) #b1010)") && printed.ends_with(":qid f))"), "{printed}");
    assert_eq!(names.deliver(Shared::Hint, &exported), Some(vec![term]));
    let _ = Style::PLAIN;
}
