// Feature: creusot-distributed-proving, Property 16: Canonical names mean identical declarations
// P-ID: P4.1.16 (dp-canon computes what the Lean reference `canon` computes)

//! The Canonicalizer against the executable Lean reference `canon` of
//! `proofs/lean/DP/Ref/Canon.lean` (R7.1 criterion 5, P4.1.16): the name
//! of every declared symbol, the name and the canonical formula of every
//! Assertion and Partition_Assumption, the name of the
//! Negated_Goal_Assertion, and whether there is a canonicalization
//! failure, on generated Printed_Goals (with the goal marker right and
//! wrong, in every style of text), on every Printed_Goal of the CI
//! corpus, and on texts that are no Printed_Goal.
//!
//! `canon_injective` is proved about the names that the reference
//! gives. This test is what ties the Rust function that runs to it.
//!
//! The reference gets the Printed_Goal as the script grammar reads it:
//! the commands and the comments between them. The reader of the text is
//! tested by its round trip (P4.1.13).
//!
//! Needs `DP_LEAN_REF`, the path of the `dp-lean-ref` executable
//! (`ci/jobs/lean.sh` builds it). Without it the test passes with a
//! notice; with `DP_REQUIRE_LEAN` it fails.

use std::{
    io::{BufRead, BufReader, Read, Write},
    path::PathBuf,
    process::{Child, ChildStdin, ChildStdout, Command, Stdio},
};

use dp_canon::{
    canonicalize,
    script::{Item, Script, Term},
    Input,
};
use dp_formats::sexp::{self, Sexp};
use dp_testkit::gen::printed_goal::{arb_printed_goal, arb_style, whole_pool, Style};
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, TestRunner},
};

struct Reference {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Reference {
    fn start() -> Option<Reference> {
        let Some(path) = std::env::var_os("DP_LEAN_REF") else {
            assert!(std::env::var_os("DP_REQUIRE_LEAN").is_none(), "DP_LEAN_REF is not set");
            eprintln!("DP_LEAN_REF is not set: the comparison with the Lean reference is skipped");
            return None;
        };
        let mut child = Command::new(path).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("dp-lean-ref starts");
        let stdin = child.stdin.take().expect("a pipe");
        let stdout = BufReader::new(child.stdout.take().expect("a pipe"));
        Some(Reference { child, stdin, stdout })
    }

    /// The answer to a request: an atom, which may have several lines.
    fn ask(&mut self, request: &[u8]) -> String {
        assert!(!request.contains(&b'\n'), "a request is one line");
        self.stdin.write_all(request).unwrap();
        self.stdin.write_all(b"\n").unwrap();
        self.stdin.flush().unwrap();
        let mut length = Vec::new();
        self.stdout.read_until(b':', &mut length).unwrap();
        let length: usize = std::str::from_utf8(&length[..length.len() - 1]).unwrap().parse().expect("the length of an atom");
        let mut answer = vec![0; length + 1];
        self.stdout.read_exact(&mut answer).unwrap();
        assert_eq!(answer.pop(), Some(b'\n'));
        String::from_utf8(answer).unwrap()
    }
}

impl Drop for Reference {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn term(term: &Term) -> Sexp {
    match term {
        Term::Atom(a) => Sexp::atom(a.as_str()),
        Term::List(items) => Sexp::list(items.iter().map(self::term)),
    }
}

/// The request for a text, if the script grammar reads it, the
/// Partition_Assumptions are terms, and no token has a line break.
fn request(input: &Input) -> Option<Vec<u8>> {
    let script = Script::parse(input.print, usize::MAX).ok()?;
    let items = script.items.iter().map(|item| match item {
        Item::Command(command) => Sexp::list([Sexp::atom("c"), term(command)]),
        Item::Comment(text) => Sexp::list([Sexp::atom("m"), Sexp::atom(text.as_str())]),
    });
    let partitions: Vec<Sexp> =
        input.partitions.iter().map(|text| Term::parse(text, usize::MAX).ok().map(|t| term(&t))).collect::<Option<_>>()?;
    let out = sexp::print(&Sexp::list([
        Sexp::atom("canon"),
        Sexp::Atom(input.driver_hash.to_vec()),
        Sexp::Atom(input.pipeline_hash.to_vec()),
        Sexp::atom(input.goal_path),
        Sexp::atom(input.task_hash().to_hex()),
        Sexp::list(items),
        Sexp::list(partitions),
    ]));
    (out.is_ascii() && !out.contains(&b'\n')).then_some(out)
}

/// Compares the two on one input. The answer: whether there are names.
fn compare(reference: &mut Reference, input: &Input, what: &str) -> Option<bool> {
    let request = request(input)?;
    let rust = canonicalize(input);
    let ours = rust.as_ref().map_or_else(|_| "failure".to_string(), |map| map.summary());
    let theirs = reference.ask(&request);
    assert_eq!(ours, theirs, "{what}: dp-canon (left) and the Lean reference (right); {:?}", rust.as_ref().err());
    Some(rust.is_ok())
}

#[test]
fn canon_is_the_lean_reference_on_generated_goals() {
    let Some(mut reference) = Reference::start() else { return };
    let cases = dp_testkit::config::cases("canon_lean_vs_rust", 300).cases;
    let mut runner = TestRunner::new(Config::default());
    let strategy = (arb_printed_goal(), arb_style(), arb_style(), 0usize..3);
    let (mut named, mut failed) = (0, 0);
    for _ in 0..cases {
        let (goal, style, other, parts) = strategy.new_tree(&mut runner).unwrap().current();
        let text = goal.text(&style);
        let partitions: Vec<Vec<u8>> = goal.terms(&other).into_iter().take(parts).map(String::into_bytes).collect();
        let input = Input {
            print: text.as_bytes(),
            partitions: &partitions,
            goal_path: &goal.goal_path,
            driver_hash: &goal.driver,
            pipeline_hash: &goal.pipeline,
        };
        match compare(&mut reference, &input, &text).expect("a generated text is read") {
            true => named += 1,
            false => failed += 1,
        }
    }
    eprintln!("{named} Printed_Goals with names, {failed} with a canonicalization failure");
    assert!(named >= cases / 2 && failed >= cases / 20);
    // Every declaration of the pool, in every variant.
    for choice in 0..6 {
        let goal = whole_pool(choice, choice);
        let text = goal.text(&Style::PLAIN);
        let partitions: Vec<Vec<u8>> = goal.terms(&Style::PLAIN).into_iter().map(String::into_bytes).collect();
        let input =
            Input { print: text.as_bytes(), partitions: &partitions, goal_path: "pool", driver_hash: b"d", pipeline_hash: b"p" };
        assert_eq!(compare(&mut reference, &input, &text), Some(true));
    }
}

#[test]
fn canon_is_the_lean_reference_on_texts_that_are_no_printed_goal() {
    let Some(mut reference) = Reference::start() else { return };
    const GOAL: &str = ";; Goal \"g\"\n(assert (not true))\n";
    let failures = [
        "(declare-const a Int)\n(declare-const a Int)\n",
        "(declare-sort a 0)\n(declare-sort a 0)\n",
        "(declare-const let Int)\n",
        "(declare-sort par 0)\n",
        "(push 1)\n",
        "(declare-const v0_1 Int)\n",
        "(declare-const dp_f_aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa Int)\n",
        "(assert (forall ((x Int)) (! (> x 0) :named n)))\n",
        "(assert (! true :named n))\n(assert (! false :named n))\n",
        "(assert (! true :named n :named m))\n",
        "(declare-const n Bool)\n(assert (! true :named n))\n",
        "(assert (! true :named n))\n(declare-const n Bool)\n",
        "(assert (! true :named))\n",
        "(assert (! true :named 3))\n",
        "(assert (! true :named assert))\n",
        "(assert (! true :pattern))\n",
        "(assert (! true :pattern x))\n",
        "(assert (! true x))\n",
        "(assert (!))\n",
        "(set-logic ALL)\n(set-logic ALL)\n",
        "(set-logic 3)\n",
        "(declare-datatypes ((d 0)) ())\n",
        "(declare-datatypes ((d 1)) (((c))))\n",
        "(declare-datatypes ((d x)) (((c))))\n",
        "(declare-datatype d (()))\n",
        "(declare-datatype d ((c (s))))\n",
        "(define-funs-rec ((f () Int)) ())\n",
        "(define-funs-rec ((f Int)) (1))\n",
        "(assert (let ((x)) x))\n",
        "(assert (forall (x) x))\n",
        "(assert (forall x))\n",
        "(assert (match 1 ((() 2))))\n",
        "(assert (match 1 (3)))\n",
        "(assert (match 1 ((3 4))))\n",
        "(declare-sort s x)\n",
        "(declare-fun f Int Int)\n",
        "(define-sort s (3) Int)\n",
        "(assert true false)\n",
        "(assert)\n",
        "()\n",
        "((assert true))\n",
        "(declare-fun 3 () Int)\n",
        "(declare-fun :k () Int)\n",
    ];
    let names = [
        "(set-option :produce-models true)\n(set-info :status sat)\n(check-sat)\n(get-model)\n(exit)\n",
        "(declare-const |a b| Int)\n(assert (> |a b| 0))\n",
        "(declare-sort s 2)\n(declare-fun f ((s Int Bool) (_ BitVec 8)) (s (s Int Int) Real))\n(assert (= f f))\n",
        "(declare-datatype d (par (A B) ((c (s1 A) (s2 (d B A))) (e))))\n(declare-const x (d Int Bool))\n(assert (match x ((e true) ((c y z) ((_ is e) z)) (w false))))\n",
        "(declare-datatype d ((e) (c)))\n(declare-const x d)\n(assert (match x ((e 1) (y 2))))\n(assert (forall ((e d)) (match e ((e 1)))))\n",
        "(define-fun-rec f ((x Int)) Int (f x))\n(define-funs-rec ((g ((x Int)) Int) (h ((x Int)) Int) (k ((x Int)) Int)) ((h x) (g x) (f (g x))))\n",
        "(assert (! (! true :named a) :named b :pattern (a b) :no-pattern b :weight 3 :qid))\n(assert (and a b))\n(assert (forall ((a Bool)) a))\n",
        "(define-sort m (A B) (Array A B))\n(declare-const x (m Int Int))\n(assert (= x ((as const (m Int Int)) 0)))\n(assert (= (as x (m Int Int)) x))\n",
        "(declare-fun f (Int) Int)\n(assert (let ((x 1) (y (f 2))) (let ((x y) (y x)) (lambda ((z Int)) (f x)))))\n(assert ((_ extract 3 1) #b1010))\n(assert (forall () true))\n(assert ())\n",
    ];
    for (texts, good) in [(&failures[..], false), (&names[..], true)] {
        for text in texts {
            let text = format!("{text}{GOAL}");
            let input = Input { print: text.as_bytes(), partitions: &[], goal_path: "g", driver_hash: b"d", pipeline_hash: b"p" };
            assert_eq!(compare(&mut reference, &input, &text), Some(good), "{text}");
        }
    }
    // The goal marker.
    for (text, good) in [
        ("(assert (not true))\n", false),
        (";; Goal g\n(assert (not true))\n;; Goal h\n(assert (not false))\n", false),
        (";; Goal g\n(set-info :a b)\n(assert (not true))\n", false),
        (";;; Goal g\n(assert (not true))\n", false),
        (";; Goal g\n;; File x\n\n(assert (not true))\n(assert true)\n", true),
    ] {
        let input = Input { print: text.as_bytes(), partitions: &[b"(= 1 2)".to_vec()], goal_path: "g", driver_hash: b"d", pipeline_hash: b"p" };
        assert_eq!(compare(&mut reference, &input, text), Some(good), "{text}");
    }
}

#[test]
fn canon_is_the_lean_reference_on_the_ci_corpus() {
    let Some(mut reference) = Reference::start() else { return };
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../eval/corpus/ci/goals");
    let mut files: Vec<PathBuf> =
        std::fs::read_dir(&dir).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "smt2")).collect();
    files.sort();
    let mut compared = 0;
    for file in &files {
        let text = std::fs::read(file).unwrap();
        let name = file.file_name().unwrap().to_string_lossy().into_owned();
        let input = Input { print: &text, partitions: &[], goal_path: &name, driver_hash: b"driver", pipeline_hash: b"pipeline" };
        if let Some(good) = compare(&mut reference, &input, &name) {
            assert!(good, "{name}");
            compared += 1;
        }
    }
    eprintln!("{compared} of {} Printed_Goals of the CI corpus compared", files.len());
    assert!(compared >= 80 && compared == files.len());
}
