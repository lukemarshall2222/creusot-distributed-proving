//! The Lemma term parser (R3.3 criteria 1 and 6, R7.10): the text of a
//! Lemma is written by a solver on a Worker that nobody trusts.
//!
//! Reading must not panic, and an error names a byte within the input. A
//! text over the size limit is refused as such. What is read prints to a
//! text that reads as the same term and prints to itself, and the print
//! is the input but for white space. Reading the term against a
//! vocabulary must not panic either, and says of it what holds together:
//! a term of sort Bool is well-sorted, and a free variable is a symbol
//! that is neither of the vocabulary nor of the theories. The reader of
//! the declarations of a script takes the same bytes without a panic.

use dp_formats::lemma::{self, Vocabulary, TOO_LONG};

/// The vocabulary that the terms are read against.
fn vocabulary() -> Vocabulary {
    Vocabulary::of_script(SCRIPT.as_bytes(), crate::LIMIT).expect("the script")
}

const F: &str = "dp_f_abcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst";
const C: &str = "dp_f_bbcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst";
const S: &str = "dp_s_abcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst";

const SCRIPT: &str = "(set-logic ALL)\n\
(declare-sort dp_s_abcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst 0)\n\
(declare-fun dp_f_abcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst (Int) Int)\n\
(declare-const dp_f_bbcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst Int)\n";

fn without_space(bytes: &[u8]) -> Vec<u8> {
    bytes.iter().copied().filter(|b| !matches!(b, b' ' | b'\t' | b'\r' | b'\n')).collect()
}

pub fn run(data: &[u8]) {
    // The declarations of a script, from any bytes.
    if let Err(error) = Vocabulary::of_script(data, crate::LIMIT) {
        assert!(error.offset <= data.len().max(crate::LIMIT), "an offset outside the input");
    }
    if !data.is_empty() {
        let over = lemma::parse(data, data.len() - 1).expect_err("a text over the size limit");
        assert_eq!(over.what, TOO_LONG);
    }
    let term = match lemma::parse(data, crate::LIMIT) {
        Ok(term) => term,
        Err(error) => {
            assert!(error.offset <= data.len(), "an offset outside the input");
            return;
        }
    };
    assert!(term.well_formed(), "a term that does not read back");
    let printed = term.print();
    assert_eq!(lemma::parse(printed.as_bytes(), crate::LIMIT).as_ref(), Ok(&term));
    // A string literal and a quoted symbol keep their white space, so the
    // comparison is of the texts without any.
    assert_eq!(without_space(printed.as_bytes()), without_space(data), "the print is another text");

    let vocabulary = vocabulary();
    for logic in ["ALL", "QF_UF", "QF_LIA", "QF_AUFLIRA"] {
        let reading = lemma::read(&term, &vocabulary, logic);
        assert!(!reading.boolean() || reading.well_sorted());
        let foreign = reading.foreign(&vocabulary);
        assert!(foreign.iter().all(|name| !vocabulary.has(name)));
        if reading.free_variable {
            assert!(!foreign.is_empty(), "a free variable that is no foreign symbol");
        }
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    [
        "true".to_string(),
        format!("(= ({F} {C}) 0)"),
        format!("(and (<= 0 {C}) (not (= ({F} (+ {C} 1)) (- 2))))"),
        format!("(forall ((x Int)) (= ({F} x) x))"),
        format!("(let ((x {C})) (= x x))"),
        format!("(! (= {C} 1) :named n :pattern (({F} {C})))"),
        format!("(exists ((y {S})) (= y y))"),
        "(= ((as const (Array Int Int)) 0) |a b|)".to_string(),
        "(=> (= \"a\"\"b\" x!1) (bvult #x0f #b0101))".to_string(),
        "(match l ((nil 0) ((cons h t) h)))".to_string(),
        "(=   1.5\n(/ 3 2))".to_string(),
        "((_ extract 3 0) k!7)".to_string(),
    ]
    .into_iter()
    .map(String::into_bytes)
    .collect()
}
