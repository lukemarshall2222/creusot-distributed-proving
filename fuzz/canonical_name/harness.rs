//! The Canonical_Name grammar (R4.1 criteria 5 and 8): names come in
//! Lemmas, hints and messages from Workers.
//!
//! Reading must not panic. The reader and the grammar as a regular
//! expression say the same of any bytes; a name that is read has 57
//! bytes, is a simple symbol of SMT-LIB, has the letter of its kind, is
//! no reserved word, no theory symbol, no name of a bound variable and
//! no match of a solver-introduced name pattern; and the name made of
//! its kind and its digest characters is the name.

use dp_canon::{
    canon::{bound_name, canonical_name},
    patterns::{Patterns, Regex, CANONICAL_NAME},
    script::{token, Token},
    theory,
};

pub fn run(data: &[u8]) {
    let grammar = Regex::parse(CANONICAL_NAME).expect("the grammar");
    let read = std::str::from_utf8(data).ok().and_then(canonical_name);
    assert_eq!(read.is_some(), grammar.is_match(data), "the reader and the grammar differ");
    let Some(kind) = read else { return };
    let name = std::str::from_utf8(data).expect("a name is text");
    assert_eq!(name.len(), dp_formats::limits::CANONICAL_NAME);
    assert_eq!(token(data), Some(Token::Symbol));
    assert_eq!(format!("dp_{}_{}", kind.letter(), &name[5..]), name);
    assert!(!theory::is_theory(name) && !bound_name(name));
    assert!(Patterns::pinned().expect("the list of this build").matching(name).is_none());
}

pub fn seeds() -> Vec<Vec<u8>> {
    let digits = "abcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst";
    vec![
        format!("dp_f_{digits}").into_bytes(),
        format!("dp_s_{digits}").into_bytes(),
        format!("dp_g_{digits}").into_bytes(),
        format!("dp_x_{digits}").into_bytes(),
        format!("dp_f_{digits}a").into_bytes(),
        format!("dp_h_{}", digits.replace('2', "1")).into_bytes(),
        b"v0_0".to_vec(),
        b"k!12".to_vec(),
    ]
}
