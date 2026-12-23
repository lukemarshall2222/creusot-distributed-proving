// Feature: creusot-distributed-proving, Property 24: Composed certificates follow the plan and derive false from B's Assertions
// P-ID: P5.2.12, P5.2.1, P5.1.7, P5.1.9 (real proofs, real checker, the Front_End's own functions)

//! The certificate of a Lemma_Dependent_Result with the real tools (R5.1,
//! R5.2), made as the Front_End makes it (`dp_frontend::extended`): from
//! its own print of the Goal and the Lemmas of the Result's import
//! closure it prints the extended problem; the pinned cvc5 proves that;
//! what the proof assumes of the imports is the obligation; cvc5 refutes
//! the Lemma problem of each Lemma of the obligation; the composition
//! closes each refutation with a scope step (P5.2.12); and the pinned
//! Ethos accepts the certificate against the print, which has no Lemma in
//! it.
//!
//! The checker is what says that a certificate proves the Goal, so the
//! cases have their counterparts: the target proof alone is not accepted,
//! a Lemma that does not follow has no Lemma proof, and the refutation of
//! another Lemma in its place makes no certificate that is accepted.
//!
//! Needs the development shell: `DP_ETHOS`, `DP_CPC_SIGNATURE`, and cvc5
//! in `DP_CREUSOT_HOME/bin`.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    time::Duration,
};

use dp_canon::{canonicalize, rename::to_canon, script::Term, CanonMap, Input};
use dp_cert::{assumptions_asserted, produce, Checker};
use dp_core::fragment::Format;
use dp_formats::{
    cluster::Configuration,
    hash::Hash,
    provenance::{LemmaMessage, ProvenanceRecord},
};
use dp_frontend::extended::Extended;
use ed25519_dalek::SigningKey;

const LIMIT: Duration = Duration::from_secs(60);
const SIZE: usize = 1 << 24;

/// The print of the Goal: x is above 3, f is above the identity, and (the
/// negated goal) f x is not above 2.
const PRINT: &str = "(set-logic ALL)\n\
    (declare-fun x () Int)\n\
    (declare-fun f (Int) Int)\n\
    ;; \"H1\"\n\
    (assert (> x 3))\n\
    ;; \"H2\"\n\
    (assert (forall ((z Int)) (> (f z) z)))\n\
    ;; Goal \"g\"\n\
    ;; File \"a.mlw\", line 1, characters 0-1\n\
    (assert (not (> (f x) 2)))\n\
    (check-sat)\n";

struct Tools {
    cvc5: PathBuf,
    checker: Checker,
    tmp: PathBuf,
}

/// The tools, or `None` with a notice when the development shell is
/// missing; with `DP_REQUIRE_TOOLS` that is a failure.
fn tools(name: &str) -> Option<Tools> {
    let var = |name: &str| std::env::var_os(name).map(PathBuf::from);
    match (var("DP_CREUSOT_HOME"), var("DP_ETHOS"), var("DP_CPC_SIGNATURE")) {
        (Some(home), Some(ethos), Some(signature)) if home.join("bin/cvc5").exists() => {
            let tmp = std::env::temp_dir().join(format!("dp-certs-lemmas-{}-{name}", std::process::id()));
            let _ = std::fs::remove_dir_all(&tmp);
            std::fs::create_dir_all(&tmp).unwrap();
            Some(Tools { cvc5: home.join("bin/cvc5"), checker: Checker { ethos, signature }, tmp })
        }
        _ => {
            assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "cvc5, DP_ETHOS or DP_CPC_SIGNATURE missing");
            eprintln!("cvc5, DP_ETHOS or DP_CPC_SIGNATURE missing: test skipped");
            None
        }
    }
}

fn canon() -> CanonMap {
    canonicalize(&Input { print: PRINT.as_bytes(), partitions: &[], goal_path: "a.mlw/T/g", driver_hash: b"d", pipeline_hash: b"" })
        .expect("a print that the Canonicalizer reads")
}

/// A Lemma of a Job on the print: `text` in the names of the print, with
/// the Assertions of `deps` by their place and the used Lemmas, as the
/// Lemma_Pool sends it.
fn lemma(text: &str, deps: &[usize], used: &[Hash]) -> LemmaMessage {
    let map = canon();
    let mut names: Vec<String> = deps.iter().map(|k| map.assertions[*k].name.clone()).collect();
    names.sort();
    let record = ProvenanceRecord {
        goal: "a.mlw/T/g".into(),
        goal_hash: Hash([1; 32]),
        job: "s/0/0".into(),
        base_task_hash: map.task_hash,
        partitions: Vec::new(),
        logic: map.logic.clone(),
        prover: "cvc5".into(),
        seed: None,
        config: Configuration { name: "cvc5".into(), version: "1".into(), options: Vec::new(), driver: None, pipeline: Vec::new() },
        driver_hash: b"d".to_vec(),
        binary_hash: Hash([2; 32]),
        worker: "w1".into(),
        neg_goal_in_deps: names.contains(&map.goal),
        deps: names,
        used: used.to_vec(),
        neg_goal: map.goal.clone(),
    };
    let term = to_canon(&map, &Term::parse(text.as_bytes(), SIZE).expect("a term")).expect("names of the print");
    LemmaMessage::sign(term.print().into_bytes(), &record, &SigningKey::from_bytes(&[7; 32]))
}

fn closure(lemmas: &[&LemmaMessage]) -> BTreeMap<Hash, LemmaMessage> {
    lemmas.iter().map(|m| (m.id, (*m).clone())).collect()
}

fn prove(t: &Tools, problem: &[u8], limit: Duration) -> Option<Vec<u8>> {
    produce(&t.cvc5, problem, ".smt2", limit, &t.tmp).unwrap()
}

fn accepted(t: &Tools, proof: &[u8]) -> bool {
    t.checker.check(PRINT.as_bytes(), ".smt2", proof, LIMIT, &t.tmp).unwrap()
}

/// The Lemma `f x > 2` is the Goal itself: it follows from the second
/// Assertion with the Lemma `x > 2`, which follows from the first. A
/// Result that imported it has a target proof that assumes it.
#[test]
fn a_result_with_imports_gets_a_certificate_that_ethos_accepts_for_the_print() {
    let Some(t) = tools("accepted") else { return };
    let rules: BTreeSet<String> = t.checker.rules().unwrap();
    let first = lemma("(> x 2)", &[0], &[]);
    let second = lemma("(> (f x) 2)", &[1], &[first.id]);
    let extended = Extended::new(PRINT.as_bytes(), &canon(), &[second.id], &closure(&[&first, &second]));
    assert!(extended.has_lemmas() && extended.left_out.is_empty(), "{:?}", extended.left_out);
    let problem = String::from_utf8(extended.problem.clone()).unwrap();
    assert!(problem.contains("(assert (> (f x) 2))") && !problem.contains("(assert (> x 2))"), "{problem}");

    // The target proof, of the extended problem.
    let target = prove(&t, &extended.problem, LIMIT).expect("cvc5 proves the extended problem with a proof");
    let target_text = String::from_utf8_lossy(&target).into_owned();
    // P5.1.7: it assumes the import, so the import and what that used
    // have Lemma proofs.
    let obligation = extended.obligation(&target, &rules, SIZE).expect("an obligation");
    let wanted: BTreeSet<Hash> = obligation.iter().copied().collect();
    assert_eq!(wanted, [first.id, second.id].into_iter().collect(), "the target proof assumes no import:\n{target_text}");
    // On its own it is no certificate of the print: it assumes a formula
    // that the print does not assert.
    assert!(assumptions_asserted(Format::Cpc, &target, PRINT.as_bytes(), SIZE).is_err(), "{target_text}");
    assert!(!accepted(&t, &target), "the target proof alone is accepted for the print:\n{target_text}");

    // The Lemma proofs: refutations of the Lemma problems (P5.1.9).
    let mut proofs = Vec::new();
    for id in &obligation {
        let lemma_problem = extended.lemma_problem(id).expect("a Lemma problem");
        let text = String::from_utf8_lossy(&lemma_problem).into_owned();
        let proof = prove(&t, &lemma_problem, LIMIT).unwrap_or_else(|| panic!("cvc5 does not refute the Lemma problem:\n{text}"));
        proofs.push((*id, proof));
    }
    let of_second = String::from_utf8(extended.lemma_problem(&second.id).unwrap()).unwrap();
    assert!(of_second.contains("(assert (> x 2))") && of_second.contains("(assert (not (> (f x) 2)))"), "{of_second}");
    assert!(!of_second.contains("(assert (> x 3))"), "an Assertion outside the Dependency_Set:\n{of_second}");

    // The certificate: every refutation is closed by a scope step, and the
    // whole assumes Assertions of the print only (P5.2.12).
    let certificate = extended.compose(&target, &proofs, &rules, SIZE).expect("a certificate");
    let text = String::from_utf8(certificate.clone()).unwrap();
    // A refutation by cvc5 may open scopes of its own, so the count is of
    // the negated Lemmas, which the composition names `@l<k>.n`.
    let negated = text.lines().filter(|l| l.starts_with("(assume-push @l") && l.split(' ').nth(1).is_some_and(|n| n.ends_with(".n")));
    assert_eq!(negated.count(), 2, "{text}");
    assert!(text.matches(":rule scope").count() >= 2, "{text}");
    assert!(assumptions_asserted(Format::Cpc, &certificate, PRINT.as_bytes(), SIZE).is_ok(), "{text}");
    assert!(accepted(&t, &certificate), "the certificate is not accepted:\n{text}");

    // The refutations in each other's places: no certificate, or one that
    // the checker does not accept.
    let swapped = [(proofs[0].0, proofs[1].1.clone()), (proofs[1].0, proofs[0].1.clone())];
    if let Ok(forged) = extended.compose(&target, &swapped, &rules, SIZE) {
        assert!(!accepted(&t, &forged), "a certificate from swapped Lemma proofs is accepted");
    }
    // And one refutation alone is not enough for the composition.
    assert!(extended.compose(&target, &proofs[..1], &rules, SIZE).is_err());
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

/// A Lemma that does not follow from its Dependency_Set: f x is above
/// 100, with the second Assertion. A solver that was given it may well
/// have used it, and so does the target proof; its Lemma problem has a
/// model, so there is no Lemma proof, and no refutation of another Lemma
/// makes a certificate in its place.
#[test]
fn a_lemma_that_does_not_follow_has_no_lemma_proof_and_no_certificate() {
    let Some(t) = tools("refused") else { return };
    let rules: BTreeSet<String> = t.checker.rules().unwrap();
    let wrong = lemma("(> (f x) 100)", &[1], &[]);
    let extended = Extended::new(PRINT.as_bytes(), &canon(), &[wrong.id], &closure(&[&wrong]));
    assert!(extended.has_lemmas());
    let target = prove(&t, &extended.problem, LIMIT).expect("cvc5 proves the extended problem with a proof");
    let obligation = extended.obligation(&target, &rules, SIZE).expect("an obligation");
    if obligation.is_empty() {
        // The proof did without the Lemma: it is the certificate.
        assert!(accepted(&t, &target));
        eprintln!("the target proof assumes no import: nothing to refuse");
        return;
    }
    assert_eq!(obligation, [wrong.id]);
    assert!(!accepted(&t, &target), "a proof that assumes the wrong Lemma is accepted for the print");
    let lemma_problem = extended.lemma_problem(&wrong.id).expect("a Lemma problem");
    assert_eq!(prove(&t, &lemma_problem, Duration::from_secs(5)), None, "cvc5 refutes a Lemma problem that has a model");
    // The refutation of the true Lemma `f x > 2`, under the name of the
    // wrong one.
    let other = lemma("(> (f x) 2)", &[0, 1], &[]);
    let honest = Extended::new(PRINT.as_bytes(), &canon(), &[other.id], &closure(&[&other]));
    let refutation = prove(&t, &honest.lemma_problem(&other.id).unwrap(), LIMIT).expect("cvc5 refutes the true Lemma's problem");
    match extended.compose(&target, &[(wrong.id, refutation)], &rules, SIZE) {
        Err(_) => {}
        Ok(forged) => assert!(!accepted(&t, &forged), "a certificate with a refutation of another Lemma is accepted"),
    }
    std::fs::remove_dir_all(&t.tmp).unwrap();
}
