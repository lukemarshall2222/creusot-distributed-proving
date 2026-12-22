//! The list of the solver-introduced name patterns (R4.1 criterion 9):
//! a file of the repository, read by the Canonicalizer's tests and by
//! the Workers.
//!
//! Reading must not panic. A list that is read has only expressions of
//! the dialect and solvers that are pinned, is printed and read back as
//! the same list, and its printed text is printed as itself; matching a
//! name against it, and comparing an expression of it with the
//! Canonical_Name grammar, end. A text over the size limit is refused.

use dp_canon::patterns::{Patterns, Regex, CANONICAL_NAME, SOLVER_NAMES};

const LIMIT: usize = 1 << 12;

pub fn run(data: &[u8]) {
    let list = Patterns::parse(data, LIMIT);
    if data.len() > LIMIT {
        assert!(list.is_err(), "a list over the size limit was read");
        return;
    }
    // Any text as an expression.
    if let Ok(text) = std::str::from_utf8(data) {
        if let Ok(regex) = Regex::parse(text) {
            let _ = regex.is_match(data);
        }
    }
    let Ok(list) = list else { return };
    let grammar = Regex::parse(CANONICAL_NAME).expect("the grammar");
    for pattern in &list.pattern {
        assert!(matches!(pattern.solver.as_str(), "z3" | "cvc5"));
        let regex = Regex::parse(&pattern.regex).expect("an expression of a list that was read");
        let _ = regex.intersects(&grammar);
        let _ = regex.is_match(pattern.what.as_bytes());
    }
    let _ = list.matching("k!1");
    let printed = list.print();
    assert_eq!(Patterns::parse(printed.as_bytes(), usize::MAX).as_ref(), Ok(&list), "{printed}");
    assert_eq!(Patterns::parse(printed.as_bytes(), usize::MAX).map(|l| l.print()), Ok(printed));
}

pub fn seeds() -> Vec<Vec<u8>> {
    let pinned = Patterns::pinned().expect("the list of this build");
    vec![
        SOLVER_NAMES.as_bytes().to_vec(),
        pinned.print().into_bytes(),
        b"[[pattern]]\nsolver = \"z3\"\nwhat = \"w\"\nregex = \"(a|b)*c{12}[^x-z]+.?\\\\.\"\n".to_vec(),
        b"[[pattern]]\nsolver = \"yices\"\nwhat = \"w\"\nregex = \"a\"\n".to_vec(),
        b"[[pattern]]\nsolver = \"cvc5\"\nwhat = \"w\"\nregex = \"a(\"\n".to_vec(),
        b"(a|b)*c{12}[^x-z]+.?".to_vec(),
    ]
}
