// Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
// P-ID: P4.1.13, P4.1.14, P7.10.1, P7.10.2, P7.10.4, P7.10.6

//! The three formats of the Canonicalizer as exchanged formats (R7.10
//! criterion 7): the SMT-LIB script grammar, the Canonical_Name grammar,
//! and the list of the solver-introduced name patterns. For each: a
//! value is printed and read back as the same value, a text that is read
//! is printed to a text that is read to the same value, any bytes are
//! read or refused without a panic, and a text over the size limit is
//! refused.

use dp_canon::{
    canon::{self, base32, canonical_name},
    patterns::{self, Pattern, Patterns, Regex},
    script::{self, token, Item, Script, Term},
    Kind,
};
use dp_testkit::{
    config::cases,
    gen::printed_goal::{arb_printed_goal, arb_style},
};
use proptest::prelude::*;

fn atom() -> impl Strategy<Value = String> {
    prop_oneof![
        6 => "[a-zA-Z~!@$%^&*_+=<>.?/-][a-zA-Z0-9~!@$%^&*_+=<>.?/-]{0,8}",
        2 => "0|[1-9][0-9]{0,5}",
        1 => "(0|[1-9][0-9]{0,3})\\.[0-9]{1,4}",
        1 => "#x[0-9a-fA-F]{1,6}",
        1 => "#b[01]{1,8}",
        1 => "\"([ !#-~äλ\n]|\"\"){0,8}\"",
        2 => "\\|[ -\\[\\]-{}~äλ\n;()\"]{0,8}\\|",
        2 => ":[a-zA-Z0-9~!@$%^&*_+=<>.?/-]{1,8}",
    ]
}

fn term() -> impl Strategy<Value = Term> {
    atom().prop_map(Term::Atom).prop_recursive(6, 64, 6, |inner| prop::collection::vec(inner, 0..6).prop_map(Term::List))
}

fn script_value() -> impl Strategy<Value = Script> {
    let item = prop_oneof![
        1 => "[ -~\tä]{0,20}".prop_map(Item::Comment),
        4 => prop::collection::vec(term(), 0..6).prop_map(|items| Item::Command(Term::List(items))),
    ];
    prop::collection::vec(item, 0..8).prop_map(|items| Script { items })
}

/// A text with a piece cut out, doubled or replaced.
fn damaged(text: String) -> impl Strategy<Value = Vec<u8>> {
    let n = text.len().max(1);
    (0..n, 0..12usize, 0..4u8, any::<u8>()).prop_map(move |(at, len, how, byte)| {
        let bytes = text.as_bytes();
        let end = (at + len).min(bytes.len());
        let at = at.min(end);
        let mut out = bytes[..at].to_vec();
        match how {
            0 => {}
            1 => {
                out.extend_from_slice(&bytes[at..end]);
                out.extend_from_slice(&bytes[at..end]);
            }
            2 => out.push(byte),
            _ => out.extend_from_slice(b"(|"),
        }
        out.extend_from_slice(&bytes[end..]);
        out
    })
}

fn regex_text() -> impl Strategy<Value = String> {
    let piece = prop_oneof![
        3 => "[a-z_!@]{1,3}",
        1 => Just("[0-9]+".to_string()),
        1 => Just("[a-z2-7]{3}".to_string()),
        1 => Just(".*".to_string()),
        1 => Just("(a|b_)?".to_string()),
        1 => Just("\\.".to_string()),
    ];
    prop::collection::vec(piece, 1..5).prop_map(|pieces| pieces.concat())
}

fn pattern_list() -> impl Strategy<Value = Patterns> {
    let pattern = (prop_oneof![Just("z3"), Just("cvc5")], "[ -~ä]{0,20}", regex_text())
        .prop_map(|(solver, what, regex)| Pattern { solver: solver.to_string(), what, regex });
    prop::collection::vec(pattern, 0..5).prop_map(|pattern| Patterns { pattern })
}

proptest! {
    #![proptest_config(cases("canon_roundtrip", 256))]

    // P4.1.13, first half: parse(print(v)) = v.
    #[test]
    fn a_script_value_is_printed_and_read_back(value in script_value()) {
        prop_assert!(value.well_formed());
        let text = value.print();
        prop_assert_eq!(Script::parse(&text, script::LIMIT), Ok(value));
    }

    // P4.1.13, second half, and P4.1.14 for the reader: any bytes are
    // read or refused, and what is read is printed to a text that is
    // read to the same value.
    #[test]
    fn a_text_is_read_or_refused(
        (text, bytes) in prop_oneof![
            (arb_printed_goal(), arb_style()).prop_map(|(goal, style)| goal.text(&style)).prop_flat_map(|text| (Just(text.clone()), damaged(text))),
            prop::collection::vec(any::<u8>(), 0..200).prop_map(|bytes| (String::new(), bytes)),
            "[ ()a-c|\";:#0-2\n]{0,60}".prop_map(|text| (String::new(), text.into_bytes())),
        ],
    ) {
        for input in [text.as_bytes(), &bytes] {
            match Script::parse(input, script::LIMIT) {
                Ok(value) => {
                    prop_assert!(value.well_formed());
                    let printed = value.print();
                    prop_assert_eq!(Script::parse(&printed, script::LIMIT), Ok(value.clone()));
                    // The canonical text is printed as itself.
                    prop_assert_eq!(Script::parse(&printed, script::LIMIT).map(|v| v.print()), Ok(printed));
                }
                Err(e) => prop_assert!(e.offset <= input.len()),
            }
            // One byte under the size: refused before it is read.
            if !input.is_empty() {
                prop_assert_eq!(Script::parse(input, input.len() - 1).map_err(|e| e.what), Err("the text is over the size limit"));
            }
            // A term is read by the same rules.
            if let Ok(term) = Term::parse(input, script::LIMIT) {
                prop_assert!(term.well_formed(0));
                prop_assert_eq!(Term::parse(term.print().as_bytes(), script::LIMIT), Ok(term));
            }
        }
    }

    // The Canonical_Name grammar: a name is made of a kind and a digest,
    // read back as the kind, and nothing else is read as a name.
    #[test]
    fn a_canonical_name_is_made_and_read_back(digest in any::<[u8; 32]>(), letter in "[sfhgp]", other in "[a-z2-7_dp]{50,60}|dp_[a-z]_[a-z0-9]{52}") {
        let kind = Kind::of_letter(letter.as_bytes()[0]).expect("a letter of a kind");
        prop_assert_eq!(kind.letter().to_string(), letter.clone());
        let name = format!("dp_{letter}_{}", base32(&digest));
        prop_assert_eq!(name.len(), dp_formats::limits::CANONICAL_NAME);
        prop_assert_eq!(canonical_name(&name), Some(kind));
        prop_assert_eq!(token(name.as_bytes()), Some(script::Token::Symbol));
        // The grammar as a regular expression says the same of any text.
        let grammar = Regex::parse(patterns::CANONICAL_NAME).expect("the grammar");
        prop_assert!(grammar.is_match(name.as_bytes()));
        prop_assert_eq!(canonical_name(&other).is_some(), grammar.is_match(other.as_bytes()), "{}", other);
        for cut in [&name[1..], &name[..56]] {
            prop_assert_eq!(canonical_name(cut), None);
        }
        let longer = format!("{name}a");
        prop_assert_eq!(canonical_name(&longer), None);
        prop_assert!(!canon::bound_name(&name));
    }

    // The pattern list.
    #[test]
    fn a_pattern_list_is_printed_and_read_back(list in pattern_list(), bytes in prop::collection::vec(any::<u8>(), 0..80)) {
        let text = list.print();
        prop_assert_eq!(Patterns::parse(text.as_bytes(), patterns::LIMIT), Ok(list.clone()));
        prop_assert_eq!(Patterns::parse(text.as_bytes(), patterns::LIMIT).map(|l| l.print()), Ok(text.clone()));
        if !text.is_empty() {
            prop_assert!(Patterns::parse(text.as_bytes(), text.len() - 1).is_err());
        }
        // Any bytes are read or refused; an expression outside the
        // dialect is refused.
        if let Ok(read) = Patterns::parse(&bytes, patterns::LIMIT) {
            prop_assert_eq!(Patterns::parse(read.print().as_bytes(), patterns::LIMIT), Ok(read));
        }
        let _ = Regex::parse(&String::from_utf8_lossy(&bytes));
        let bad = format!("{text}\n[[pattern]]\nsolver = \"z3\"\nwhat = \"\"\nregex = \"a(\"\n");
        prop_assert!(Patterns::parse(bad.as_bytes(), patterns::LIMIT).is_err());
        let other = text.replace("solver = \"z3\"", "solver = \"yices\"");
        prop_assert_eq!(Patterns::parse(other.as_bytes(), patterns::LIMIT).is_ok(), other == text);
    }
}

#[test]
fn the_pinned_pattern_list_is_read_and_printed_and_read_again() {
    let list = Patterns::pinned().expect("the list of the repository");
    assert!(list.pattern.len() >= 3);
    assert_eq!(Patterns::parse(list.print().as_bytes(), patterns::LIMIT), Ok(list));
}

#[test]
fn the_size_limits_are_those_of_the_registry() {
    assert_eq!(script::LIMIT, dp_formats::limits::of("smtlib-script").expect("registered"));
    assert_eq!(patterns::LIMIT, dp_formats::limits::of("solver-names").expect("registered"));
    assert_eq!(dp_formats::limits::of("canonical-name"), Some(57));
}
