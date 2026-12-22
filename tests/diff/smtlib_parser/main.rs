// Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
// P-ID: P7.10.5 (the Lemma term parser against the parser of cvc5)

//! The Lemma term parser of `dp_formats::lemma` against the parser of the
//! pinned cvc5 (R7.10 criterion 7), on generated terms and on terms by
//! hand, over the declarations of `dp_testkit::gen::lemma::Pool`.
//!
//! - Acceptance. For a term without a binder and without an annotation,
//!   the Lemma parser says that it is a well-sorted term of sort `Bool`
//!   over the vocabulary and the theories exactly when cvc5 reads
//!   `(assert (not term))` after the declarations. cvc5 runs with
//!   `--strict-parsing`: without it cvc5 takes mixed integer and real
//!   arithmetic, which SMT-LIB and the Lemma parser do not. A term with a
//!   binder or an annotation is outside the grammar that is admitted, and
//!   so is one over a theory that the sort check does not know: the
//!   Lemma parser gives it no sort, whatever cvc5 says.
//! - The parsed term. For a term that both read, the tree that the Lemma
//!   parser read is written again with a definition for every
//!   application, of the sort that the sort check gives it, and cvc5
//!   says that the term and the root definition cannot differ. A tree
//!   with another nesting or another sort anywhere is another script,
//!   which cvc5 refuses or satisfies.
//!
//! Without a solver: the vocabulary that the Lemma parser reads from the
//! canonical text of a Printed_Goal of the CI corpus has the names of
//! the Canonical_Vocabulary of the Canonicalizer, and the theory symbols
//! of the Lemma parser are theory symbols for the Canonicalizer.
//!
//! The comparison needs the pinned solvers of the development shell
//! (`DP_CREUSOT_HOME`). Without them it passes with a notice; with
//! `DP_REQUIRE_TOOLS` it fails.

use std::collections::BTreeSet;

use dp_canon::{canonicalize, theory, Input};
use dp_diff::{corpus_prints, solve, solvers};
use dp_formats::lemma::{self, Reading, Sort, Term, Theories, Vocabulary};
use dp_testkit::gen::lemma::{arb_lemma, Pool, LOGIC};
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::TestRunner,
};

const TERMS: usize = 400;

fn script(pool: &Pool) -> String {
    format!("(set-logic {LOGIC})\n{}", pool.script())
}

/// The reading of a text, if it is a term.
fn reading(text: &str, vocabulary: &Vocabulary) -> Option<(Term, Reading)> {
    let term = lemma::parse(text.as_bytes(), usize::MAX).ok()?;
    let reading = lemma::read(&term, vocabulary, LOGIC);
    Some((term, reading))
}

/// A well-sorted term of sort `Bool` over the vocabulary and the theories.
fn sorted(reading: &Reading, vocabulary: &Vocabulary) -> bool {
    reading.foreign(vocabulary).is_empty() && !reading.free_variable && reading.boolean()
}

fn cvc5_reads(cvc5: &std::path::Path, script: &str, text: &str) -> bool {
    // Under `not`: when cvc5 only parses, it does not ask that the term
    // of an `assert` is of sort `Bool`.
    let input = format!("{script}(assert (not {text}))\n");
    let said = solve(cvc5, &["--parse-only", "--strict-parsing"], input.as_bytes(), "lemma.smt2");
    assert!(said.is_empty() || said.contains("(error"), "cvc5 said {said:?} of {text}");
    said.is_empty()
}

fn print_sort(sort: &Sort) -> String {
    // A sort prints as the constant of its name does when it has
    // arguments of terms: through a quantifier that binds one variable.
    let term = Term::Quantified(lemma::Binder::Forall, vec![("x".to_string(), sort.clone())], Box::new(Term::Literal("0".to_string())));
    let text = term.print();
    text["(forall ((x ".len()..text.len() - ")) 0)".len()].to_string()
}

/// Writes a definition for every application of the tree whose sort the
/// sort check gives, innermost first, and gives the term over the
/// definitions.
fn define(term: &Term, vocabulary: &Vocabulary, out: &mut String, count: &mut usize) -> Term {
    let Term::Apply(function, arguments) = term else { return term.clone() };
    if arguments.is_empty() {
        return term.clone();
    }
    let over = Term::Apply(function.clone(), arguments.iter().map(|a| define(a, vocabulary, out, count)).collect());
    match lemma::read(term, vocabulary, LOGIC).sort {
        Some(sort) => {
            let name = format!("dpn_{count}");
            *count += 1;
            out.push_str(&format!("(define-fun {name} () {} {})\n", print_sort(&sort), over.print()));
            Term::Apply(lemma::Identifier::simple(&name), Vec::new())
        }
        None => over,
    }
}

/// Terms of the fragment and next to it, with whether they are
/// well-sorted of sort `Bool`.
fn by_hand(pool: &Pool) -> Vec<(String, bool)> {
    let [i, j] = &pool.ints;
    let [r] = &pool.reals;
    let [b, _] = &pool.bools;
    let Pool { boxed, wrap, unwrap, wrapped, array, successor, relation, nil, cons, head, tail, list, .. } = pool;
    let l = &pool.lists[0];
    [
        (format!("(= {i} 1)"), true),
        (format!("(= {i} 1.5)"), false),
        (format!("(< {i} 1 2)"), true),
        (format!("(= (- {i}) {j})"), true),
        (format!("(= (+ {i}) {j})"), false),
        (format!("(= (to_real {i}) 1.5)"), true),
        (format!("(= (/ {i} 2) 1.5)"), false),
        (format!("(= (/ {r} 2.0) 1.5)"), true),
        (format!("(= (div {i} 2) (mod {i} 2) (abs {j}))"), true),
        (format!("(distinct {i})"), false),
        (format!("(distinct {i} 1 2)"), true),
        (format!("(= {i})"), false),
        ("(and true)".to_string(), false),
        ("(or)".to_string(), false),
        ("(=> true)".to_string(), false),
        ("(=> true false true)".to_string(), true),
        ("(xor true false true)".to_string(), true),
        ("(not true true)".to_string(), false),
        (format!("(= (ite {b} {i} 2) {j})"), true),
        (format!("(= (ite {b} 1 1.5) {r})"), false),
        (format!("(ite {i} {b} {b})"), false),
        ("(is_int 1.5)".to_string(), true),
        (format!("(= (to_int {r}) {i})"), true),
        (format!("(= (- {r}) 2.0)"), true),
        (format!("(= (* {i} 1.5) 2.0)"), false),
        ("(<= 1 1.5)".to_string(), false),
        (format!("(> {r} 1.0 0.5)"), true),
        (format!("(= (- {i} 1 2) (* {i} {i} {j}))"), true),
        (format!("(= (select {array} 1) true)"), true),
        (format!("(select {array} {i})"), true),
        (format!("(select {array} {r})"), false),
        (format!("(= (store {array} 1 true) {array})"), true),
        (format!("(= (store {array} 1 1) {array})"), false),
        (format!("((_ is {wrap}) {boxed})"), true),
        (format!("((_ is {cons}) {l})"), true),
        (format!("((_ is {cons}) {boxed})"), false),
        (format!("(= ({wrap} 1) {boxed})"), true),
        (format!("(= ((as {wrap} ({wrapped} Int)) 1) {boxed})"), true),
        (format!("(= ({wrap} 1) ({wrap} true))"), false),
        (format!("(= ({unwrap} ({wrap} 1.5)) {r})"), true),
        (format!("(= ({unwrap} {boxed}) {i})"), true),
        (format!("(= ({head} ({cons} 1 {nil})) ({successor} {i}))"), true),
        (format!("(= ({tail} {l}) (as {nil} {list}))"), true),
        (format!("(= ({cons} {nil} {nil}) {l})"), false),
        (format!("({relation} {i} {j})"), true),
        (format!("({relation} {i})"), false),
        (format!("({successor} {i})"), false),
        (format!("(= {i} 01)"), false),
        ("(= 1.5 1.50)".to_string(), true),
        (format!("(= {i} x!1)"), false),
        (format!("(= {i} {i}x)"), false),
        ("true".to_string(), true),
        (i.to_string(), false),
    ]
    .into_iter()
    .collect()
}

#[test]
fn the_lemma_parser_and_cvc5_read_the_same_terms() {
    let Some(solvers) = solvers() else { return };
    let pool = Pool::new();
    let vocabulary = pool.vocabulary();
    let script = script(&pool);
    // The declarations are a script of cvc5.
    assert!(cvc5_reads(&solvers.cvc5, &script, "true"));

    let mut texts: Vec<(String, Option<bool>)> = by_hand(&pool).into_iter().map(|(text, sorted)| (text, Some(sorted))).collect();
    let mut runner = TestRunner::deterministic();
    let strategy = arb_lemma(&pool);
    for _ in 0..TERMS {
        texts.push((strategy.new_tree(&mut runner).expect("a text").current().text(), None));
    }

    let (mut both, mut neither, mut outside, mut compared) = (0, 0, 0, 0);
    for (text, expected) in &texts {
        let Some((term, reading)) = reading(text, &vocabulary) else {
            // No term of the grammar: an application without arguments.
            assert_eq!(*expected, Some(false), "{text} is no term");
            assert!(!cvc5_reads(&solvers.cvc5, &script, text), "cvc5 reads {text}");
            neither += 1;
            continue;
        };
        let ours = sorted(&reading, &vocabulary);
        if let Some(expected) = expected {
            assert_eq!(ours, *expected, "{text}");
        }
        if reading.quantifier || reading.binder || reading.annotation {
            // Not admitted, whatever its sort is.
            outside += 1;
            continue;
        }
        let theirs = cvc5_reads(&solvers.cvc5, &script, text);
        assert_eq!(ours, theirs, "the Lemma parser and cvc5 differ on {text}");
        if !ours {
            neither += 1;
            continue;
        }
        both += 1;
        // The parsed term: the tree with a definition for every
        // application.
        let (mut definitions, mut count) = (String::new(), 0);
        let root = define(&term, &vocabulary, &mut definitions, &mut count);
        if count == 0 {
            continue;
        }
        let input = format!("{script}{definitions}(assert (not (= {text} {})))\n(check-sat)\n", root.print());
        let said = solve(&solvers.cvc5, &["--strict-parsing"], input.as_bytes(), "tree.smt2");
        assert_eq!(said.trim(), "unsat", "cvc5 reads another term than {text}:\n{input}");
        compared += 1;
    }
    eprintln!("terms: {both} read by both, {neither} by neither, {outside} outside the grammar; {compared} trees compared");
    assert!(both >= 150 && neither >= 60 && outside >= 40 && compared >= 120, "{both} {neither} {outside} {compared}");
}

#[test]
fn the_vocabulary_of_a_canonical_text_is_the_canonical_vocabulary() {
    let mut names = 0;
    let prints = corpus_prints();
    assert!(prints.len() >= 50, "{} prints", prints.len());
    for (file, text) in prints {
        let input = Input { print: &text, partitions: &[], goal_path: &file, driver_hash: b"driver", pipeline_hash: b"pipeline" };
        let map = canonicalize(&input).unwrap_or_else(|e| panic!("{file}: {e}"));
        let vocabulary = Vocabulary::of_script(map.canonical.as_bytes(), usize::MAX).unwrap_or_else(|e| panic!("{file}: {e}"));
        let read: BTreeSet<&str> = vocabulary.names().collect();
        let canonical: BTreeSet<&str> = map.vocabulary.keys().map(String::as_str).collect();
        assert_eq!(read, canonical, "{file}");
        names += read.len();
    }
    assert!(names > 1000, "{names} names");
}

#[test]
fn a_theory_symbol_of_the_lemma_parser_is_one_of_the_canonicalizer() {
    let mut words = 0;
    for word in Theories::all_words() {
        assert!(theory::is_theory(word), "{word}");
        words += 1;
    }
    assert!(words > 150, "{words} words");
    // And the Lemma parser has every function symbol and every sort
    // symbol of the Canonicalizer: the other words are the reserved words
    // and the command names.
    let all = lemma::theories("ALL");
    let mut others = 0;
    for word in theory::words().filter(|w| !all.function(w) && !all.sort(w)) {
        assert!(theory::RESERVED.contains(&word), "{word}");
        others += 1;
    }
    assert_eq!(others, theory::RESERVED.len());
    for word in lemma::RESERVED {
        assert!(theory::RESERVED.contains(word), "{word}");
    }
}
