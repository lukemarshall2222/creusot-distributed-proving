// Feature: creusot-distributed-proving, Property 24: Composed certificates follow the plan and derive false from B's Assertions
// P-ID: P5.2.1, P5.2.2, P5.2.4, P5.2.12 (real proofs, real checker)

//! Composed_Certificates with the real tools (R5.2, AS-6, AS-23): cvc5
//! refutes a Lemma problem and proves a target with the Lemma among its
//! assertions; the plan and the certificate are made from the two proofs;
//! and the pinned Ethos checks the certificate against the print of the
//! Goal, which has no Lemma in it.
//!
//! The checker is what says that a certificate proves the Goal. So each
//! case has its counterpart: the target proof alone is not accepted, a
//! Lemma that does not follow is not accepted whatever plan is forged for
//! it, and an instance that the Assertion does not have is not accepted.

use std::{collections::BTreeMap, time::Duration};

use dp_cert::{
    compose::{compose, Instance, Parts},
    produce,
    proof::{parse_term, parse_terms, skeleton, Keys, Proof, Term},
};
use dp_certs_tests::{tools, Tools};
use dp_core::{
    certification::{Assertion, Element, Kind},
    compose_plan::{compose_plan, Abort, LemmaProof, Plan, Skeleton, Source, Step},
    fragment::Format,
};

const LIMIT: Duration = Duration::from_secs(60);
const SIZE: usize = 1 << 24;

const DECLARATIONS: &str = "(set-logic ALL)\n(declare-const x Int)\n(declare-const y Int)\n(declare-fun f (Int) Int)\n";

/// The Assertions of the Goal B: x is above 3, f is above the identity,
/// and (the negated goal) f x is not above 2.
const ASSERTIONS: [&str; 3] = ["(> x 3)", "(forall ((z Int)) (> (f z) z))", "(not (> (f x) 2))"];

fn problem(assertions: &[&str]) -> String {
    let asserts: String = assertions.iter().map(|a| format!("(assert {a})\n")).collect();
    format!("{DECLARATIONS}{asserts}(check-sat)\n")
}

fn term(text: &str) -> Term {
    parse_term(text.as_bytes(), SIZE).unwrap()
}

fn check(t: &Tools, reference: &str, proof: &[u8]) -> bool {
    t.checker.check(reference.as_bytes(), ".smt2", proof, LIMIT, &t.tmp).unwrap()
}

/// What the Front_End has of a Session with the Goal B: the numbers of
/// its formulas, and the received proofs.
struct Session<'a> {
    t: &'a Tools,
    keys: Keys,
    local: Vec<Assertion>,
}

impl<'a> Session<'a> {
    fn new(t: &'a Tools) -> Session<'a> {
        let mut keys = Keys::new();
        // The Assertions are read from the print itself.
        let print = problem(&ASSERTIONS);
        let local: Vec<Assertion> = parse_terms(print.as_bytes(), SIZE)
            .unwrap()
            .iter()
            .filter_map(|command| match command {
                Term::List(items) if items.len() == 2 && items[0].as_atom() == Some("assert") => Some(&items[1]),
                _ => None,
            })
            .enumerate()
            .map(|(name, formula)| Assertion { name: name as u64, text: keys.of(formula) })
            .collect();
        assert_eq!(local.len(), ASSERTIONS.len());
        Session { t, keys, local }
    }

    /// cvc5's proof of a problem, as it was received.
    fn prove(&mut self, assertions: &[&str]) -> (Skeleton, Proof, Vec<u8>) {
        let text = produce(&self.t.cvc5, problem(assertions).as_bytes(), ".smt2", LIMIT, &self.t.tmp)
            .unwrap()
            .expect("cvc5 proves the problem with a proof");
        let rules = self.t.checker.rules().unwrap();
        let (shape, proof) = skeleton(Format::Cpc, &text, &rules, SIZE, &mut self.keys);
        (shape, proof.unwrap_or_else(|| panic!("no proof of the fragment: {}", String::from_utf8_lossy(&text))), text)
    }

    fn plan(&self, target: &Skeleton, proofs: &[LemmaProof], imports: &[u64], pool: &[Element]) -> Result<Plan, Abort> {
        compose_plan(target, proofs, imports, pool, &self.local, &[], &[0, 1, 2], 0, 1)
    }
}

/// The Lemma `x > 2`, which follows from the first Assertion alone.
const LEMMA: &str = "(> x 2)";

fn lemma(s: &mut Session<'_>, id: u64, text: &str, deps: &[u64]) -> Element {
    Element { id, kind: Kind::Lemma, text: s.keys.of(&term(text)), deps: deps.to_vec(), used: vec![], names: vec![] }
}

fn negation(s: &mut Session<'_>, text: &str) -> u64 {
    s.keys.of(&term(&format!("(not {text})")))
}

fn printed(plan: &Plan, target: &Proof, proofs: &[Proof], lemmas: &[(u64, &str)], hints: &[(u64, Instance)]) -> Vec<u8> {
    let lemmas: BTreeMap<u64, Term> = lemmas.iter().map(|(id, text)| (*id, term(text))).collect();
    let hints: BTreeMap<u64, Instance> = hints.iter().cloned().collect();
    compose(&Parts { plan, target, proofs, lemmas: &lemmas, hints: &hints }).unwrap().print()
}

#[test]
fn a_certificate_with_a_lemma_sub_proof_is_accepted_for_the_goal() {
    let Some(t) = tools("compose-lemma") else { return };
    let mut s = Session::new(&t);
    let goal = problem(&ASSERTIONS);
    // The Lemma proof: a refutation of the first Assertion and the negated
    // Lemma. The target proof: of the Goal with the Lemma for its first
    // Assertion.
    let (lemma_shape, lemma_proof, _) = s.prove(&[ASSERTIONS[0], &format!("(not {LEMMA})")]);
    let (target_shape, target_proof, target_text) = s.prove(&[LEMMA, ASSERTIONS[1], ASSERTIONS[2]]);
    let pool = [lemma(&mut s, 7, LEMMA, &[0])];
    let proofs = [LemmaProof { lemma: 7, negation: negation(&mut s, LEMMA), proof: lemma_shape }];
    let plan = s.plan(&target_shape, &proofs, &[7], &pool).unwrap();
    assert_eq!(plan.steps.len(), 1);
    assert!(plan.steps[0].sources.contains(&Source::Negation) && plan.steps[0].sources.contains(&Source::Local));
    assert!(plan.target.contains(&Source::Earlier(7)));

    let certificate = printed(&plan, &target_proof, &[lemma_proof.clone()], &[(7, LEMMA)], &[]);
    let text = String::from_utf8(certificate.clone()).unwrap();
    assert!(check(&t, &goal, &certificate), "the certificate is not accepted:\n{text}");
    // It assumes Assertions of the Goal and nothing else, and declares
    // nothing.
    assert!(!text.contains("(declare") && !text.contains(&format!("(assume @a1 {LEMMA})")), "{text}");
    assert!(text.contains("(assume-push @l7.n (not (> x 2)))") && text.contains(":rule not_not_elim"), "{text}");

    // The target proof alone assumes the Lemma, which the Goal does not
    // assert.
    assert!(!check(&t, &goal, &target_text), "the target proof is accepted without the Lemma's sub-proof");
    // For the Goal without the Assertion that the Lemma rests on, the
    // certificate proves nothing.
    assert!(!check(&t, &problem(&ASSERTIONS[1..]), &certificate));

    // A Lemma that does not follow: x > 5, with the proof of x > 2 given
    // for it. The plan has no place for that proof's assumption...
    let false_lemma = "(> x 5)";
    let (weak_shape, weak_proof, _) = s.prove(&[false_lemma, ASSERTIONS[1], ASSERTIONS[2]]);
    let pool = [lemma(&mut s, 8, false_lemma, &[0])];
    let forged = [LemmaProof { lemma: 8, negation: negation(&mut s, false_lemma), proof: proofs[0].proof.clone() }];
    let refused = s.plan(&weak_shape, &forged, &[8], &pool);
    assert_eq!(refused, Err(Abort::LemmaMismatch));
    // ...and if a plan is forged for it, the checker does not accept what
    // is printed: the scope discharges another formula than the body
    // assumes.
    let sources = plan.steps[0].sources.clone();
    let forged_plan = Plan {
        format: Format::Cpc,
        steps: vec![Step { id: 8, kind: Kind::Lemma, proof: 0, sources }],
        target: weak_shape.open.iter().map(|f| if *f == pool[0].text { Source::Earlier(8) } else { Source::Local }).collect(),
    };
    let forged_certificate = printed(&forged_plan, &weak_proof, &[lemma_proof], &[(8, false_lemma)], &[]);
    assert!(!check(&t, &goal, &forged_certificate), "a Lemma that does not follow is accepted");
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

/// Criterion 20: the scope discharges the negated Lemma also when the
/// refutation does not use it.
#[test]
fn a_refutation_that_does_not_use_the_negated_lemma_is_closed_all_the_same() {
    let Some(t) = tools("compose-unused") else { return };
    let mut s = Session::new(&t);
    let goal = problem(&ASSERTIONS);
    // The Lemma is the Goal's own conclusion, and its "refutation" is a
    // proof of the Goal that never assumes the Lemma's negation: the three
    // Assertions are unsatisfiable by themselves.
    let own = "(> y y)";
    let (refutation, refutation_proof, _) = s.prove(&ASSERTIONS);
    let (target_shape, target_proof, _) = s.prove(&[own, "(not (> y y))"]);
    let negated = negation(&mut s, own);
    assert!(!refutation.open.contains(&negated));
    let plan = Plan {
        format: Format::Cpc,
        steps: vec![Step { id: 3, kind: Kind::Lemma, proof: 0, sources: vec![Source::Local; refutation.open.len()] }],
        target: target_shape.open.iter().map(|f| if *f == negated { Source::Local } else { Source::Earlier(3) }).collect(),
    };
    // The target here needs `(not (> y y))` as an Assertion.
    let with = problem(&[ASSERTIONS[0], ASSERTIONS[1], ASSERTIONS[2], "(not (> y y))"]);
    let certificate = printed(&plan, &target_proof, &[refutation_proof], &[(3, own)], &[]);
    let text = String::from_utf8(certificate.clone()).unwrap();
    assert!(text.contains("(assume-push @l3.n (not (> y y)))"), "{text}");
    assert!(check(&t, &with, &certificate), "the certificate is not accepted:\n{text}");
    assert!(!check(&t, &goal, &certificate), "accepted without the Assertion that the target assumes");
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

/// Criterion 2 (AS-6): the instance of an Instantiation_Hint is justified
/// by a universal-instantiation step from the Assertion, which the checker
/// checks against the Assertion and the terms.
#[test]
fn an_instance_is_justified_by_an_instantiation_step() {
    let Some(t) = tools("compose-hint") else { return };
    let mut s = Session::new(&t);
    let goal = problem(&ASSERTIONS);
    let instance = "(> (f x) x)";
    // The target proof of the Goal with the instance in the place of the
    // quantified Assertion.
    let (target_shape, target_proof, target_text) = s.prove(&[ASSERTIONS[0], instance, ASSERTIONS[2]]);
    let hint = Element { id: 4, kind: Kind::Hint, text: s.keys.of(&term(instance)), deps: vec![1], used: vec![], names: vec![] };
    let plan = s.plan(&target_shape, &[], &[4], &[hint]).unwrap();
    assert_eq!(plan.steps.iter().map(|s| (s.id, s.kind)).collect::<Vec<_>>(), [(4, Kind::Hint)]);
    let given = |terms: &str, instance: &str| Instance {
        assertion: term(ASSERTIONS[1]),
        terms: vec![term(terms)],
        instance: term(instance),
    };
    let certificate = printed(&plan, &target_proof, &[], &[], &[(4, given("x", instance))]);
    let text = String::from_utf8(certificate.clone()).unwrap();
    assert!(text.contains(":rule instantiate"), "{text}");
    assert!(check(&t, &goal, &certificate), "the certificate is not accepted:\n{text}");
    assert!(!check(&t, &goal, &target_text), "the target proof is accepted without the instantiation step");
    // An instance that is not the Assertion at these terms: at y, and
    // with a stronger conclusion.
    for (terms, claimed) in [("y", instance), ("x", "(> (f x) (+ x 1))")] {
        let wrong = printed(&plan, &target_proof, &[], &[], &[(4, given(terms, claimed))]);
        assert!(!check(&t, &goal, &wrong), "accepted with the terms {terms} and the instance {claimed}");
    }
    std::fs::remove_dir_all(&t.tmp).unwrap();
}
