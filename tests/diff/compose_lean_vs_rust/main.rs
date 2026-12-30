// Feature: creusot-distributed-proving, Property 24: Composed certificates follow the plan and derive false from B's Assertions
// P-ID: P5.2.8 (the Rust `compose_plan` is the Lean reference definition)

//! `dp_core::compose_plan::compose_plan` against the executable Lean
//! reference `composePlan` of `proofs/lean/DP/Ref/ComposePlan.lean`, on
//! generated composition problems: the plan, with its order and every
//! source, or the reason for which there is none, is the same.
//!
//! The problems are those of `dp_testkit::gen::proofs`, the same on every
//! run, and a few by hand. The test says how often each outcome came, and
//! fails if one of them never did: a reference that is only ever asked
//! about plans says nothing about the reasons.
//!
//! Needs `DP_LEAN_REF`, the path of the `dp-lean-ref` executable
//! (`ci/jobs/lean.sh` builds it). Without it the test passes with a
//! notice; with `DP_REQUIRE_LEAN` it fails.

use std::{
    collections::BTreeMap,
    io::Write,
    process::{Command, Stdio},
};

use dp_core::{
    certification::{Assertion, Element, Kind},
    compose_plan::{LemmaProof, Skeleton},
    fragment::{Command as ProofCommand, CommandKind, Format},
};
use dp_formats::sexp;
use dp_testkit::gen::proofs::{compose_request, compositions, plan_text, Composition};

const PROBLEMS: usize = 20_000;

fn skeleton(open: &[u64]) -> Skeleton {
    Skeleton {
        parsed: true,
        format: Format::Cpc,
        commands: vec![ProofCommand { kind: CommandKind::Step, rule_pinned: true, closed: false, nested: false }],
        open: open.to_vec(),
    }
}

/// Problems that the generator makes rarely or never: the order of the
/// justifications when the import list, the identifiers and the pool
/// disagree, an identifier twice in the pool and in the lists, and a
/// cycle of one.
fn by_hand() -> Vec<Composition> {
    let lemma = |id, used: &[u64]| Element { id, kind: Kind::Lemma, text: 100 + id, deps: vec![1], used: used.to_vec(), names: vec![] };
    let hint = |id| Element { id, kind: Kind::Hint, text: 100 + id, deps: vec![], used: vec![9], names: vec![] };
    let proof = |id, open: &[u64]| LemmaProof { lemma: id, negation: 200 + id, proof: skeleton(open) };
    let base = Composition {
        target: skeleton(&[11, 105, 103, 104]),
        proofs: vec![proof(5, &[102, 205]), proof(3, &[11]), proof(2, &[101, 11, 202]), proof(1, &[]), proof(3, &[999])],
        imports: vec![5, 4, 3, 5],
        pool: vec![lemma(5, &[2]), lemma(3, &[]), lemma(2, &[1, 4]), lemma(1, &[]), hint(4), lemma(3, &[5])],
        local: vec![Assertion { name: 1, text: 11 }, Assertion { name: 2, text: 12 }],
        assumed: vec![],
        declared: vec![1, 2],
        at: 0,
        deadline: 1,
    };
    let mut out = vec![base.clone()];
    // A Lemma that uses itself, and two that use each other.
    let mut own = base.clone();
    own.pool[3] = lemma(1, &[1]);
    out.push(own);
    let mut pair = base.clone();
    pair.pool[3] = lemma(1, &[5]);
    out.push(pair);
    // An Assertion that the Dependency_Set does not name, and a formula
    // that nothing has.
    let mut outside = base.clone();
    outside.proofs[1] = proof(3, &[12]);
    out.push(outside);
    let mut unknown = base.clone();
    unknown.proofs[1] = proof(3, &[998]);
    out.push(unknown);
    // Nothing imported, and nothing at all.
    let mut alone = base.clone();
    alone.target = skeleton(&[11]);
    out.push(alone);
    out.push(Composition { target: skeleton(&[]), proofs: vec![], imports: vec![], pool: vec![], ..base });
    out
}

#[test]
fn the_rust_plan_is_the_plan_of_the_lean_reference() {
    let Some(reference) = std::env::var_os("DP_LEAN_REF") else {
        assert!(std::env::var_os("DP_REQUIRE_LEAN").is_none(), "DP_LEAN_REF is not set");
        eprintln!("DP_LEAN_REF is not set: the comparison with the Lean reference is skipped");
        return;
    };
    let mut problems = by_hand();
    problems.extend(compositions(PROBLEMS));
    let mut requests: Vec<(String, String)> = problems
        .iter()
        .map(|c| (String::from_utf8(sexp::print(&compose_request(c))).unwrap(), plan_text(&c.plan())))
        .collect();
    // What the reference does not read is an error, not a guess.
    for unread in ["(12:compose-plan)", "(12:compose-plan1:11:11:11:11:11:11:11:11:1)"] {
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
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for ((request, rust), lean) in requests.iter().zip(&answers) {
        assert_eq!(rust, lean, "{request}");
        // The outcome without its numbers.
        let outcome: String = lean.split(' ').take(if lean.starts_with("plan") { 1 } else { 2 }).collect::<Vec<_>>().join(" ");
        *seen.entry(outcome).or_default() += 1;
    }
    eprintln!("outcomes: {seen:?}");
    // A format mismatch has no case: the System has one proof format.
    for outcome in [
        "plan",
        "abort malformed-proof",
        "abort banned-command",
        "abort missing-import",
        "abort target-mismatch",
        "abort unmapped-symbol",
        "abort dependency-cycle",
        "abort missing-proof",
        "abort lemma-mismatch",
        "abort provenance-mismatch",
        "abort composition-timeout",
    ] {
        assert!(seen.get(outcome).copied().unwrap_or(0) >= 20, "{outcome}: {:?}", seen.get(outcome));
    }
    // Plans with something in them: a Lemma that is justified, and a hint.
    let with = |mark: &str| answers.iter().filter(|a| a.starts_with("plan") && a.contains(mark)).count();
    assert!(with(":L:") >= 500 && with(":H:") >= 100 && with(":n") >= 100 && with(",e") >= 100, "{} {}", with(":L:"), with(":H:"));
}
