// Feature: creusot-distributed-proving, Property 16: Canonical names mean identical declarations
// P-ID: P4.1.4 (the pinned solvers on a Printed_Goal and on its canonical printed form)

//! A Printed_Goal and its canonical printed form before the pinned Z3
//! and cvc5 (R4.1, P4.1.4; the theorem is `canon_equisat` of
//! `proofs/lean/DP/Canon.lean`): both read the canonical printed form
//! without an error, and none answers `sat` for the one and `unsat` for
//! the other. An answer `unknown` or no answer in the time limit decides
//! nothing: a solver may find a proof or a model under the one naming
//! and not under the other.
//!
//! The Printed_Goals are those of the generator, which are well sorted
//! and small, in every style of text, with labels and references to
//! them; and those of the CI corpus, each before the solver of its
//! Driver, for the time of a short limit.
//!
//! Needs the pinned solvers of the development shell
//! (`DP_CREUSOT_HOME`). Without them the test passes with a notice; with
//! `DP_REQUIRE_TOOLS` it fails.

use dp_canon::{canonicalize, Input};
use dp_diff::{corpus_prints, solve, solvers};
use dp_testkit::gen::printed_goal::{arb_named_goal, arb_style, whole_pool, Style};
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, TestRunner},
};

/// The number of errors that a run reports.
fn errors(output: &str) -> usize {
    output.matches("(error").count() + output.matches("Parse Error").count()
}

/// The answer of a run that must have no error: `sat`, `unsat`, or
/// nothing decided.
fn answer(output: &str, what: &str) -> Option<bool> {
    assert_eq!(errors(output), 0, "{what}:\n{output}");
    decided(output)
}

fn decided(output: &str) -> Option<bool> {
    match output.lines().next().map(str::trim) {
        Some("sat") => Some(true),
        Some("unsat") => Some(false),
        _ => None,
    }
}

#[test]
fn the_solvers_answer_the_same_for_a_goal_and_its_canonical_form() {
    let Some(solvers) = solvers() else { return };
    let mut goals: Vec<_> = (0..6).map(|choice| (whole_pool(choice, choice), Style::PLAIN)).collect();
    let mut runner = TestRunner::new(Config::default());
    let cases = dp_testkit::config::cases("canon_equisat", 40).cases;
    for _ in 0..cases {
        goals.push((arb_named_goal(), arb_style()).new_tree(&mut runner).unwrap().current());
    }
    let (mut sat, mut unsat, mut undecided) = (0, 0, 0);
    for (goal, style) in &goals {
        let text = goal.text(style);
        let input =
            Input { print: text.as_bytes(), partitions: &[], goal_path: &goal.goal_path, driver_hash: &goal.driver, pipeline_hash: &goal.pipeline };
        let map = canonicalize(&input).unwrap_or_else(|e| panic!("{e}\n{text}"));
        for (program, limit) in [(&solvers.z3, "-T:2"), (&solvers.cvc5, "--tlimit=2000")] {
            let source = answer(&solve(program, &[limit], text.as_bytes(), "source.smt2"), &text);
            let canonical = answer(&solve(program, &[limit], map.canonical.as_bytes(), "canonical.smt2"), &map.canonical);
            match (source, canonical) {
                (Some(a), Some(b)) => {
                    assert_eq!(a, b, "{}:\n{text}\n{}", program.display(), map.canonical);
                    if a { sat += 1 } else { unsat += 1 }
                }
                _ => undecided += 1,
            }
        }
    }
    eprintln!("{} Printed_Goals before two solvers: {sat} times sat for both forms, {unsat} times unsat, {undecided} times not decided", goals.len());
    assert!(sat >= 5 && unsat >= 5, "too few answers to compare");
}

#[test]
fn the_solvers_read_the_canonical_forms_of_the_ci_corpus() {
    let Some(solvers) = solvers() else { return };
    let (mut read, mut decided_same) = (0, 0);
    for (file, text) in corpus_prints() {
        let input = Input { print: &text, partitions: &[], goal_path: &file, driver_hash: b"driver", pipeline_hash: b"pipeline" };
        let map = canonicalize(&input).unwrap_or_else(|e| panic!("{file}: {e}"));
        // A print without a logic is one of the Z3 Driver. The others
        // are of the Driver for CVC4 and its successors, whose logic
        // `ALL_SUPPORTED` the pinned cvc5 knows as `ALL`.
        let (program, limit) = if map.logic.is_empty() { (&solvers.z3, "-T:1") } else { (&solvers.cvc5, "--tlimit=1000") };
        let adapt = |script: &[u8]| String::from_utf8_lossy(script).replacen("(set-logic ALL_SUPPORTED)", "(set-logic ALL)", 1).into_bytes();
        // A print may ask for what the solver refuses after its answer
        // (`get-info :reason-unknown` after `sat`), and the pinned Z3
        // refuses three prints as they are. The canonical printed form
        // has the errors of the print and no other.
        let source = solve(program, &[limit], &adapt(&text), "source.smt2");
        let canonical = solve(program, &[limit], &adapt(map.canonical.as_bytes()), "canonical.smt2");
        assert_eq!(errors(&canonical), errors(&source), "{file}:\n{canonical}");
        if errors(&source) == 0 {
            read += 1;
        }
        if let (Some(a), Some(b)) = (decided(&source), decided(&canonical)) {
            assert_eq!(a, b, "{file}");
            decided_same += 1;
        }
    }
    eprintln!("{read} canonical printed forms of the CI corpus read without an error, {decided_same} decided the same way in the time limit");
    assert!(read >= 40 && decided_same >= 10);
}
