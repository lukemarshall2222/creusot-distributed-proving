// Feature: creusot-distributed-proving, Property 13: The admission procedure is the specified function
// P-ID: P3.4.3 (the Rust `admit` is the Lean reference definition)

//! `dp_core::admission::admit` against the executable Lean reference
//! `admit` of `proofs/lean/DP/Admission.lean`, on generated cases: the
//! decision, with the reason of a rejection, is the same.
//!
//! The cases are those of `dp_testkit::gen::provenance::arb_case`, the
//! same on every run: Lemmas that are admitted, ones with one, two or
//! four changes, and ones with anything in every field. The test says how
//! often each outcome came, and fails if one of them never did: a
//! reference that is only ever asked about admitted Lemmas says nothing
//! about the reasons, or about their order.
//!
//! Needs `DP_LEAN_REF`, the path of the `dp-lean-ref` executable
//! (`ci/jobs/lean.sh` builds it). Without it the test passes with a
//! notice; with `DP_REQUIRE_LEAN` it fails.

use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Stdio},
};

use dp_core::admission::admit;
use dp_formats::sexp;
use dp_testkit::gen::provenance::{admit_request, arb_case, decision_text};
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::TestRunner,
};

const CASES: usize = 20_000;

#[test]
fn the_rust_decision_is_the_decision_of_the_lean_reference() {
    let Some(reference) = std::env::var_os("DP_LEAN_REF") else {
        assert!(std::env::var_os("DP_REQUIRE_LEAN").is_none(), "DP_LEAN_REF is not set");
        eprintln!("DP_LEAN_REF is not set: the comparison with the Lean reference is skipped");
        return;
    };
    let mut runner = TestRunner::deterministic();
    let strategy = arb_case();
    let mut requests: Vec<(String, String)> = (0..CASES)
        .map(|_| {
            let c = strategy.new_tree(&mut runner).expect("a case").current();
            let decision = admit(&c.lemma, &c.target, &c.admitted, &c.exports, &c.view);
            (String::from_utf8(sexp::print(&admit_request(&c))).unwrap(), decision_text(decision))
        })
        .collect();
    // What the reference does not read is an error, not a guess.
    for unread in ["(5:admit)", "(5:admit1:11:11:11:11:1)", "(5:admit()()()()())"] {
        requests.push((unread.to_string(), "error".to_string()));
    }

    let mut child = Command::new(&reference).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("dp-lean-ref starts");
    let input: String = requests.iter().map(|(request, _)| format!("{request}\n")).collect();
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()).unwrap());
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    assert!(out.status.success());
    let answers: Vec<String> = out
        .stdout
        .split(|b| *b == b'\n')
        .filter(|line| !line.is_empty())
        .map(|line| {
            let answer = sexp::parse(line, 1 << 16).expect("an answer is a canonical S-expression");
            answer.as_str().expect("an answer is an atom").to_string()
        })
        .collect();
    assert_eq!(answers.len(), requests.len(), "one answer per request");
    let mut seen: BTreeMap<&str, usize> = BTreeMap::new();
    for ((request, rust), lean) in requests.iter().zip(&answers) {
        assert_eq!(rust, lean, "{request}");
        *seen.entry(lean.as_str()).or_default() += 1;
    }
    eprintln!("outcomes: {seen:?}");
    for outcome in [
        "admitted",
        "rejected malformed",
        "rejected authentication",
        "rejected hygiene",
        "rejected pipeline-mismatch",
        "rejected partition",
        "rejected missing-dependency",
        "rejected used-lemma-order",
    ] {
        assert!(seen.get(outcome).copied().unwrap_or(0) >= 100, "{outcome}: {:?}", seen.get(outcome));
    }
}
