// Feature: creusot-distributed-proving, Property 14: Admitted Lemmas are hygienic
// P-ID: P3.3.1, P3.3.2, P3.3.3, P3.3.5, P3.3.6, P4.3.1, P4.3.4, P4.3.6

//! Import hygiene over generated Lemma texts (R3.3): what the reader says
//! of a text is what the generator put into it; `hygiene_ok` passes
//! exactly the closed, binder-free, annotation-free, well-sorted `Bool`
//! terms over the vocabulary and the theory symbols; the log of a
//! rejection lists exactly the foreign symbols; a text over the limit is
//! malformed and is not read; hygiene is monotone in the vocabulary; and
//! the Worker's export filter drops exactly the texts with foreign
//! symbols, binders, annotations or free variables.

use std::collections::BTreeSet;

use dp_core::admission::{export_filter, foreign, hygiene_ok, is_ground_lemma, Hygiene, Reading, Symbol};
use dp_formats::lemma::{self, Theories, Token, Vocabulary};
use dp_shell::admission::{reading, Numbers};
use dp_testkit::gen::lemma::{
    arb_foreign_name, arb_lemma, arb_lemma_with, arb_no_term, arb_oversized, Expected, Fault, LemmaText, Pool, LOGIC,
};
use proptest::prelude::*;

/// A limit that no text of `arb_lemma` reaches.
const LIMIT: usize = 1 << 16;

struct Read {
    numbers: Numbers,
    vocabulary: Vec<u64>,
    reading: Option<Reading>,
}

/// The facts of a text for a vocabulary, as a shell computes them.
fn facts(text: &[u8], vocabulary: &Vocabulary, limit: usize) -> Read {
    let mut numbers = Numbers::new();
    let names: Vec<u64> = vocabulary.names().map(|name| numbers.symbol(name)).collect();
    let reading = reading(&mut numbers, text, vocabulary, LOGIC, limit);
    Read { numbers, vocabulary: names, reading }
}

impl Read {
    fn hygiene(&self, size: usize, limit: usize) -> Hygiene {
        hygiene_ok(size as u64, limit as u64, &self.reading, &self.vocabulary)
    }

    /// The names of the symbols that the log lists.
    fn logged(&self) -> BTreeSet<String> {
        let reading = self.reading.as_ref().expect("a reading");
        foreign(reading, &self.vocabulary)
            .iter()
            .map(|n| String::from_utf8(self.numbers.value("symbol", *n).expect("a symbol").to_vec()).expect("text"))
            .collect()
    }
}

/// The tokens of a printed term, without a parser: what stands between
/// parentheses and spaces. The texts of the generators have no string
/// literal, and a quoted symbol of theirs has spaces only inside bars.
fn tokens(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut current = String::new();
    let mut quoted = false;
    for c in text.chars() {
        if c == '|' {
            quoted = !quoted;
            current.push(c);
        } else if !quoted && (c == '(' || c == ')' || c == ' ') {
            if !current.is_empty() {
                out.push(std::mem::take(&mut current));
            }
        } else {
            current.push(c);
        }
    }
    if !current.is_empty() {
        out.push(current);
    }
    out
}

const BINDER_WORDS: [&str; 6] = ["forall", "exists", "let", "match", "lambda", "!"];

/// What P3.3.1 and P3.3.3 say of a text that passes, checked on the text
/// itself: every symbol is of the vocabulary or the theories, and no word
/// of a binder or of an annotation is in it.
fn passes_by_its_text(text: &str, pool: &Pool) -> Result<(), String> {
    let names: BTreeSet<String> = pool.names().into_iter().collect();
    let theory: BTreeSet<&str> = Theories::all_words().collect();
    for token in tokens(text) {
        if BINDER_WORDS.contains(&token.as_str()) {
            return Err(format!("the word `{token}`"));
        }
        let symbol = matches!(lemma::token(token.as_bytes()), Some(Token::Symbol | Token::Quoted));
        if symbol && token != "_" && !names.contains(&token) && !theory.contains(token.as_str()) {
            return Err(format!("the symbol `{token}`"));
        }
    }
    Ok(())
}

fn check_reading(lemma: &LemmaText, pool: &Pool) -> Result<(), TestCaseError> {
    let text = lemma.text();
    let vocabulary = pool.vocabulary();
    let read = facts(text.as_bytes(), &vocabulary, LIMIT);
    let Some(reading) = &read.reading else {
        return Err(TestCaseError::fail(format!("no reading of `{text}`")));
    };
    let expected = &lemma.expected;
    prop_assert_eq!(read.logged(), expected.foreign.clone(), "the foreign symbols of `{}`", text);
    prop_assert_eq!(reading.quantifier, expected.quantifier, "quantifier in `{}`", text);
    prop_assert_eq!(reading.binder, expected.binder, "binder in `{}`", text);
    prop_assert_eq!(reading.annotation, expected.annotation, "annotation in `{}`", text);
    prop_assert_eq!(reading.free_variable, expected.free_variable, "free variable in `{}`", text);
    prop_assert_eq!(reading.well_sorted, expected.well_sorted, "well-sorted `{}`", text);
    prop_assert_eq!(reading.boolean, expected.boolean, "Bool `{}`", text);

    // `hygiene_ok` passes exactly the texts with nothing put in.
    let verdict = read.hygiene(text.len(), LIMIT);
    prop_assert_eq!(verdict == Hygiene::Ok, expected.passes(), "`{}`", text);
    prop_assert_eq!(verdict == Hygiene::Unhygienic, !expected.passes());
    if verdict == Hygiene::Ok {
        // P3.3.1, P3.3.3, on the text itself.
        prop_assert_eq!(passes_by_its_text(&text, pool), Ok(()), "`{}`", text);
        // P3.3.4: the text is read back to the term.
        prop_assert_eq!(lemma::parse(text.as_bytes(), LIMIT), Ok(lemma.term.clone()));
    } else {
        prop_assert!(
            !expected.foreign.is_empty()
                || passes_by_its_text(&text, pool).is_err()
                || !expected.well_sorted
                || !expected.boolean
        );
    }
    // P3.3.2: a text with a foreign symbol does not pass, and the log has
    // exactly the foreign symbols.
    if !expected.foreign.is_empty() {
        prop_assert_eq!(verdict, Hygiene::Unhygienic);
    }

    // R4.3: a Ground_Lemma is closed, quantifier-free and over the
    // vocabulary; the export filter drops exactly the texts with foreign
    // symbols, binders, annotations or free variables (R4.3 criterion 5),
    // and every text of a Job with a canonicalization failure (R4.1
    // criterion 13).
    let ground = expected.foreign.is_empty() && !expected.quantifier && !expected.free_variable;
    prop_assert_eq!(is_ground_lemma(reading, &read.vocabulary), ground);
    let exported = ground && !expected.binder && !expected.annotation;
    prop_assert_eq!(export_filter(false, reading, &read.vocabulary), exported, "`{}`", text);
    prop_assert!(!export_filter(true, reading, &read.vocabulary));
    Ok(())
}

/// Hygiene as R3.3 states it, without dp-core.
fn stated(size: u64, limit: u64, reading: &Option<Reading>, vocabulary: &[u64]) -> Hygiene {
    if size > limit {
        return Hygiene::Malformed;
    }
    let Some(r) = reading else { return Hygiene::Malformed };
    let foreign = r.symbols.iter().any(|s| !s.theory && !vocabulary.contains(&s.name));
    if foreign || r.quantifier || r.binder || r.annotation || r.free_variable || !r.well_sorted || !r.boolean {
        Hygiene::Unhygienic
    } else {
        Hygiene::Ok
    }
}

fn arb_reading() -> impl Strategy<Value = Reading> {
    let symbol = (0u64..12, proptest::bool::weighted(0.3)).prop_map(|(name, theory)| Symbol { name, theory });
    let rarely = || proptest::bool::weighted(0.1);
    let mostly = || proptest::bool::weighted(0.9);
    (proptest::collection::vec(symbol, 0..8), rarely(), rarely(), rarely(), rarely(), mostly(), mostly()).prop_map(
        |(symbols, quantifier, binder, annotation, free_variable, well_sorted, boolean)| Reading {
            symbols,
            quantifier,
            binder,
            annotation,
            free_variable,
            well_sorted,
            boolean,
        },
    )
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_hygiene", 400))]

    #[test]
    fn a_text_is_read_as_what_was_put_into_it(lemma in arb_lemma(&Pool::new())) {
        check_reading(&lemma, &Pool::new())?;
    }

    #[test]
    fn every_binder_and_every_annotation_is_rejected(
        fault in proptest::sample::select(vec![
            Fault::Forall, Fault::Exists, Fault::Let, Fault::Match, Fault::Lambda, Fault::Annotation,
        ]),
        seed in any::<u64>(),
    ) {
        // Decision D-14: `let` is rejected like every other binder.
        let pool = Pool::new();
        let mut runner = proptest::test_runner::TestRunner::new_with_rng(
            ProptestConfig::default(),
            proptest::test_runner::TestRng::from_seed(proptest::test_runner::RngAlgorithm::ChaCha, &{
                let mut bytes = [0u8; 32];
                bytes[..8].copy_from_slice(&seed.to_le_bytes());
                bytes
            }),
        );
        let lemma = arb_lemma_with(&pool, fault).new_tree(&mut runner).expect("a text").current();
        let text = lemma.text();
        let read = facts(text.as_bytes(), &pool.vocabulary(), LIMIT);
        prop_assert_eq!(read.hygiene(text.len(), LIMIT), Hygiene::Unhygienic, "`{}`", text);
        check_reading(&lemma, &pool)?;
    }

    #[test]
    fn the_decision_is_the_one_that_is_stated(
        reading in proptest::option::weighted(0.9, arb_reading()),
        vocabulary in proptest::collection::vec(0u64..12, 0..10),
        size in 0u64..40,
        limit in 0u64..40,
    ) {
        let verdict = hygiene_ok(size, limit, &reading, &vocabulary);
        prop_assert_eq!(verdict, stated(size, limit, &reading, &vocabulary));
        if let Some(r) = &reading {
            // The log: exactly the foreign symbols, whatever else is wrong.
            let logged: BTreeSet<u64> = foreign(r, &vocabulary).into_iter().collect();
            let wanted: BTreeSet<u64> =
                r.symbols.iter().filter(|s| !s.theory && !vocabulary.contains(&s.name)).map(|s| s.name).collect();
            prop_assert_eq!(&logged, &wanted);
            if !wanted.is_empty() {
                prop_assert_ne!(verdict, Hygiene::Ok);
            }
            let ground = wanted.is_empty() && !r.quantifier && !r.free_variable;
            prop_assert_eq!(is_ground_lemma(r, &vocabulary), ground);
            for failed in [false, true] {
                prop_assert_eq!(export_filter(failed, r, &vocabulary), !failed && ground && !r.binder && !r.annotation);
            }
        }
    }

    #[test]
    fn a_text_over_the_limit_is_malformed_and_is_not_read(
        (limit, text) in (60usize..400).prop_flat_map(|limit| (Just(limit), arb_oversized(&Pool::new(), limit))),
        garbage in proptest::collection::vec(any::<u8>(), 0..40),
    ) {
        // P3.3.6. The text would pass if it were read: with a higher limit
        // it does.
        let pool = Pool::new();
        let vocabulary = pool.vocabulary();
        prop_assert!(text.len() > limit);
        prop_assert_eq!(facts(text.as_bytes(), &vocabulary, LIMIT).hygiene(text.len(), LIMIT), Hygiene::Ok);
        let read = facts(text.as_bytes(), &vocabulary, limit);
        prop_assert!(read.reading.is_none());
        prop_assert_eq!(read.hygiene(text.len(), limit), Hygiene::Malformed);
        // Whatever was read of it, it is malformed.
        let read_anyway = facts(text.as_bytes(), &vocabulary, LIMIT);
        prop_assert_eq!(read_anyway.hygiene(text.len(), limit), Hygiene::Malformed);
        // The reader says so before it reads: bytes that are no term get
        // the same answer as a term, at the same place.
        let too_long = lemma::Error { offset: limit, what: lemma::TOO_LONG };
        prop_assert_eq!(lemma::parse(text.as_bytes(), limit), Err(too_long.clone()));
        let mut bytes = garbage;
        bytes.resize(limit + 1, b'(');
        prop_assert_eq!(lemma::parse(&bytes, limit), Err(too_long));
        // At the limit a text is read.
        prop_assert!(lemma::parse(text.as_bytes(), text.len()).is_ok());
    }

    #[test]
    fn no_bytes_make_the_reader_panic(
        bytes in prop_oneof![
            proptest::collection::vec(any::<u8>(), 0..200),
            arb_no_term(&Pool::new()),
            "[ ()a-z0-9_!|:#\"=<>+*/.-]{0,80}".prop_map(String::into_bytes),
        ],
    ) {
        // P3.3.3: the reader ends, and gives a term or an error whose
        // offset is in the text.
        let pool = Pool::new();
        let vocabulary = pool.vocabulary();
        match lemma::parse(&bytes, LIMIT) {
            Ok(term) => {
                prop_assert_eq!(lemma::parse(term.print().as_bytes(), LIMIT), Ok(term.clone()));
                let _ = lemma::read(&term, &vocabulary, LOGIC);
            }
            Err(e) => prop_assert!(e.offset <= bytes.len()),
        }
        let read = facts(&bytes, &vocabulary, LIMIT);
        if read.hygiene(bytes.len(), LIMIT) == Hygiene::Ok {
            let text = String::from_utf8(bytes.clone()).expect("a term is text");
            let canonical = lemma::parse(&bytes, LIMIT).expect("a term").print();
            prop_assert_eq!(passes_by_its_text(&canonical, &pool), Ok(()), "`{}`", text);
        }
    }

    #[test]
    fn bytes_that_are_no_term_are_malformed(bytes in arb_no_term(&Pool::new())) {
        let vocabulary = Pool::new().vocabulary();
        prop_assert!(lemma::parse(&bytes, LIMIT).is_err(), "{:?}", String::from_utf8_lossy(&bytes));
        let read = facts(&bytes, &vocabulary, LIMIT);
        prop_assert!(read.reading.is_none());
        prop_assert_eq!(read.hygiene(bytes.len(), LIMIT), Hygiene::Malformed);
    }

    #[test]
    fn hygiene_is_monotone_in_the_vocabulary(
        lemma in arb_lemma(&Pool::new()),
        more in proptest::collection::btree_set(arb_foreign_name(), 0..4),
    ) {
        // P3.3.5: a vocabulary with more symbols, in which every symbol of
        // the smaller one has its sort signature, and the same logic.
        let pool = Pool::new();
        let small = pool.vocabulary();
        let mut script = pool.script();
        for name in &more {
            script.push_str(&format!("(declare-const {name} Int)\n"));
        }
        // A foreign constant of the text may be one of the new symbols.
        for name in &lemma.expected.foreign {
            if lemma.fault == Fault::ForeignConstant || lemma.fault == Fault::FreeVariable {
                script.push_str(&format!("(declare-const {name} Int)\n"));
            }
        }
        let large = Vocabulary::of_script(script.as_bytes(), usize::MAX).expect("a script");
        prop_assert!(small.within(&large));
        let text = lemma.text();
        let in_small = facts(text.as_bytes(), &small, LIMIT).hygiene(text.len(), LIMIT);
        let in_large = facts(text.as_bytes(), &large, LIMIT).hygiene(text.len(), LIMIT);
        if in_small == Hygiene::Ok {
            prop_assert_eq!(in_large, Hygiene::Ok, "`{}`", text);
        }
        // And the larger vocabulary admits what the smaller one lacked a
        // symbol for.
        if matches!(lemma.fault, Fault::ForeignConstant | Fault::FreeVariable) {
            prop_assert_eq!(in_small, Hygiene::Unhygienic);
            prop_assert_eq!(in_large, Hygiene::Ok, "`{}`", text);
        }
    }

    #[test]
    fn property_14_admitted_lemmas_hygienic(
        case in prop_oneof![
            4 => arb_lemma(&Pool::new()).prop_map(|l| (l.text().into_bytes(), Some(l.expected))),
            1 => arb_oversized(&Pool::new(), 300).prop_map(|t| (t.into_bytes(), None)),
            1 => arb_no_term(&Pool::new()).prop_map(|b| (b, None)),
            1 => proptest::collection::vec(any::<u8>(), 0..120).prop_map(|b| (b, None)),
        ],
    ) {
        // The size limit of this test: under it are the texts of
        // `arb_lemma` that it reads, over it those of `arb_oversized`.
        let limit = 300;
        let (bytes, expected): (Vec<u8>, Option<Expected>) = case;
        let pool = Pool::new();
        let vocabulary = pool.vocabulary();
        let read = facts(&bytes, &vocabulary, limit);
        let verdict = read.hygiene(bytes.len(), limit);
        if bytes.len() > limit {
            // Malformed, without being read.
            prop_assert_eq!(verdict, Hygiene::Malformed);
            prop_assert!(read.reading.is_none());
            return Ok(());
        }
        match verdict {
            Hygiene::Ok => {
                // Closed, binder-free, annotation-free, well-sorted, of
                // sort Bool, over the vocabulary and the theories.
                let term = lemma::parse(&bytes, limit).expect("a term");
                let canonical = term.print();
                prop_assert_eq!(passes_by_its_text(&canonical, &pool), Ok(()));
                let said = lemma::read(&term, &vocabulary, LOGIC);
                prop_assert!(said.boolean() && said.foreign(&vocabulary).is_empty());
                prop_assert!(!said.quantifier && !said.binder && !said.annotation && !said.free_variable);
                // Well-formed Lemmas round-trip.
                prop_assert_eq!(lemma::parse(canonical.as_bytes(), limit), Ok(term));
                if let Some(expected) = &expected {
                    prop_assert!(expected.passes());
                }
            }
            Hygiene::Unhygienic => {
                // A term of the grammar; the log lists exactly its
                // foreign symbols.
                let term = lemma::parse(&bytes, limit).expect("a term");
                let said = lemma::read(&term, &vocabulary, LOGIC);
                let foreign: BTreeSet<String> = said.foreign(&vocabulary).into_iter().map(str::to_string).collect();
                prop_assert_eq!(read.logged(), foreign.clone());
                if let Some(expected) = &expected {
                    prop_assert!(!expected.passes());
                    prop_assert_eq!(&foreign, &expected.foreign);
                }
            }
            Hygiene::Malformed => {
                prop_assert!(lemma::parse(&bytes, limit).is_err());
                prop_assert!(expected.is_none());
            }
        }
    }
}

#[test]
fn hand_cases_of_the_reader() {
    let pool = Pool::new();
    let vocabulary = pool.vocabulary();
    let int = &pool.ints[0];
    let cases: Vec<(String, Hygiene)> = vec![
        (format!("(= {int} 1)"), Hygiene::Ok),
        ("true".to_string(), Hygiene::Ok),
        (format!("(let ((x {int})) (= x x))"), Hygiene::Unhygienic),
        (format!("(forall ((x Int)) (= x {int}))"), Hygiene::Unhygienic),
        (format!("(exists ((x Int)) (= x {int}))"), Hygiene::Unhygienic),
        (format!("(! (= {int} 1) :named a)"), Hygiene::Unhygienic),
        (format!("(= {int} k!1)"), Hygiene::Unhygienic),
        (format!("(= ({} {int}) {int})", pool.successor), Hygiene::Ok),
        (format!("((_ is {}) {})", pool.cons, pool.lists[0]), Hygiene::Ok),
        // A tester of a selector is none.
        (format!("((_ is {}) {})", pool.head, pool.lists[0]), Hygiene::Unhygienic),
        // The parametric datatype: the parameter is fixed by the argument,
        // or by `as`.
        (format!("(= ({} {}) {int})", pool.unwrap, pool.boxed), Hygiene::Ok),
        (format!("(= ({} {int}) {})", pool.wrap, pool.boxed), Hygiene::Ok),
        (format!("(= ({} true) {})", pool.wrap, pool.boxed), Hygiene::Unhygienic),
        (format!("(= (as {} {}) {})", pool.nil, pool.list, pool.lists[0]), Hygiene::Ok),
        (format!("(select {} {int})", pool.array), Hygiene::Ok),
        (format!("(select (store {} {int} true) 2)", pool.array), Hygiene::Ok),
        (format!("(select {} true)", pool.array), Hygiene::Unhygienic),
        // An operation that the sort check does not know is not admitted.
        ("(= #b01 #b01)".to_string(), Hygiene::Unhygienic),
        ("(= \"a\" \"a\")".to_string(), Hygiene::Unhygienic),
        // Not of sort Bool.
        (int.clone(), Hygiene::Unhygienic),
        ("(= 1 1) ".to_string(), Hygiene::Malformed),
        ("(= 1 1".to_string(), Hygiene::Malformed),
        (String::new(), Hygiene::Malformed),
    ];
    for (text, wanted) in cases {
        let read = facts(text.as_bytes(), &vocabulary, LIMIT);
        assert_eq!(read.hygiene(text.len(), LIMIT), wanted, "`{text}`");
    }
    // The theory symbols are those of the logic: `select` is no symbol of
    // a logic without arrays.
    let mut numbers = Numbers::new();
    let text = format!("(select {} {int})", pool.array);
    let names: Vec<u64> = vocabulary.names().map(|name| numbers.symbol(name)).collect();
    let read = reading(&mut numbers, text.as_bytes(), &vocabulary, "QF_UFLIA", LIMIT).expect("a term");
    assert_eq!(foreign(&read, &names), vec![numbers.symbol("select")]);
}
