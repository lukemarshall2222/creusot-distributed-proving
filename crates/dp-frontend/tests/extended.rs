// Feature: creusot-distributed-proving, Property 17: Certification inputs are re-derived locally
// P-ID: P5.1.4, P5.1.7, P5.1.9

//! The extended problem, the obligation, the Lemma problems and the
//! certificate of a Result with imports (R5.1 criteria 1 to 3, R5.2), as
//! the Front_End prints them from its own print and the Lemma texts.

use std::collections::{BTreeMap, BTreeSet};

use dp_canon::{canonicalize, rename::to_canon, script::Term, CanonMap, Input};
use dp_core::fragment::Format;
use dp_formats::{hash::Hash, provenance::LemmaMessage};
use dp_frontend::extended::Extended;
use dp_testkit::gen::provenance::arb_record;
use ed25519_dalek::SigningKey;
use proptest::{strategy::{Strategy, ValueTree}, test_runner::TestRunner};

const PRINT: &str = "(set-logic ALL)\n\
    (declare-fun p () Bool)\n\
    (declare-fun q () Bool)\n\
    (declare-fun r () Bool)\n\
    ;; \"H1\"\n\
    (assert (=> p q))\n\
    ;; \"H2\"\n\
    (assert (=> q r))\n\
    ;; Goal \"g\"\n\
    ;; File \"a.mlw\", line 1, characters 0-1\n\
    (assert (not (=> p r)))\n\
    (check-sat)\n";

const LIMIT: usize = 1 << 20;

fn canon(driver: &[u8]) -> CanonMap {
    canonicalize(&Input { print: PRINT.as_bytes(), partitions: &[], goal_path: "a.mlw/T/g", driver_hash: driver, pipeline_hash: b"" })
        .expect("a print that the Canonicalizer reads")
}

/// A Lemma of a Job on the print with the Driver `driver`: `text` in the
/// names of the print, with the Assertions of `deps` by index and the used
/// Lemmas.
fn lemma(driver: &[u8], text: &str, deps: &[usize], used: &[Hash]) -> LemmaMessage {
    let map = canon(driver);
    let mut record = arb_record().new_tree(&mut TestRunner::deterministic()).expect("a record").current();
    let mut names: Vec<String> = deps.iter().map(|k| map.assertions[*k].name.clone()).collect();
    names.sort();
    record.neg_goal = map.goal.clone();
    record.neg_goal_in_deps = names.contains(&map.goal);
    record.deps = names;
    record.used = used.to_vec();
    let term = to_canon(&map, &Term::parse(text.as_bytes(), LIMIT).expect("a term")).expect("names of the print");
    LemmaMessage::sign(term.print().into_bytes(), &record, &SigningKey::from_bytes(&[7; 32]))
}

fn rules() -> BTreeSet<String> {
    ["resolution", "implies_elim", "not_implies_elim1", "not_implies_elim2", "scope", "process_scope", "not_not_elim", "contra"]
        .iter()
        .map(|r| r.to_string())
        .collect()
}

fn closure(lemmas: &[&LemmaMessage]) -> BTreeMap<Hash, LemmaMessage> {
    lemmas.iter().map(|m| (m.id, (*m).clone())).collect()
}

fn asserts(problem: &[u8]) -> Vec<String> {
    String::from_utf8(problem.to_vec()).unwrap().lines().filter(|l| l.starts_with("(assert")).map(str::to_string).collect()
}

/// The Lemmas of the import list are asserted in the symbols of the
/// print, after its Assertions; what they used is not.
#[test]
fn the_extended_problem_asserts_the_imports_in_the_symbols_of_the_print() {
    let first = lemma(b"d", "(or (not p) q)", &[0], &[]);
    let second = lemma(b"d", "(or (not p) r)", &[1], &[first.id]);
    let extended = Extended::new(PRINT.as_bytes(), &canon(b"d"), &[second.id], &closure(&[&first, &second]));
    assert!(extended.has_lemmas() && extended.left_out.is_empty());
    assert_eq!(
        asserts(&extended.problem),
        ["(assert (=> p q))", "(assert (=> q r))", "(assert (not (=> p r)))", "(assert (or (not p) r))"]
    );
    let text = String::from_utf8(extended.problem.clone()).unwrap();
    assert!(text.find("(assert (or (not p) r))").unwrap() < text.find("(check-sat)").unwrap());
    // R3.2 criterion 10: the record of every Lemma of the closure.
    assert_eq!(extended.records.len(), 2);
    // P5.1.4: the same texts, the same problem, whatever else was sent.
    let again = Extended::new(PRINT.as_bytes(), &canon(b"d"), &[second.id], &closure(&[&second, &first]));
    assert_eq!(again.problem, extended.problem);
}

/// A Lemma of a Job on another Driver has no names in the print: it is
/// left out, and so is a Lemma that used it. The problem is the print.
#[test]
fn a_lemma_without_names_in_the_print_is_left_out() {
    let foreign = lemma(b"another driver", "(or (not p) q)", &[0], &[]);
    let user = lemma(b"d", "(or (not p) r)", &[1], &[foreign.id]);
    let extended = Extended::new(PRINT.as_bytes(), &canon(b"d"), &[foreign.id, user.id], &closure(&[&foreign, &user]));
    assert!(!extended.has_lemmas());
    assert_eq!(extended.problem, PRINT.as_bytes());
    assert_eq!(extended.left_out.len(), 2);
    assert!(extended.left_out[0].1.starts_with("unmapped symbol"), "{:?}", extended.left_out);
    assert!(extended.left_out[1].1.contains("used Lemma"), "{:?}", extended.left_out);
    // An identifier without a Lemma is left out too.
    let extended = Extended::new(PRINT.as_bytes(), &canon(b"d"), &[Hash([9; 32])], &BTreeMap::new());
    assert_eq!(extended.left_out, vec![(Hash([9; 32]), "missing import".to_string())]);
}

const TARGET_WITHOUT: &str = "(assume @p1 (=> p q))\n(assume @p2 (=> q r))\n(assume @p3 (not (=> p r)))\n\
    (step @p4 false :rule resolution :premises (@p1 @p2 @p3))\n";

const TARGET_WITH: &str = "(assume @p1 (or (not p) r))\n(assume @p2 (not (=> p r)))\n\
    (step @p3 false :rule resolution :premises (@p1 @p2))\n";

/// P5.1.7: the obligation is what the target proof assumes of the
/// imports, with what those used; an import that it does not assume has
/// no Lemma proof.
#[test]
fn the_obligation_is_what_the_target_proof_assumes() {
    let first = lemma(b"d", "(or (not p) q)", &[0], &[]);
    let second = lemma(b"d", "(or (not p) r)", &[1], &[first.id]);
    let third = lemma(b"d", "(or (not q) r)", &[1], &[]);
    let extended =
        Extended::new(PRINT.as_bytes(), &canon(b"d"), &[second.id, third.id], &closure(&[&first, &second, &third]));
    assert_eq!(extended.obligation(TARGET_WITHOUT.as_bytes(), &rules(), LIMIT), Ok(Vec::new()));
    let wanted: BTreeSet<Hash> = extended.obligation(TARGET_WITH.as_bytes(), &rules(), LIMIT).unwrap().into_iter().collect();
    assert_eq!(wanted, [first.id, second.id].into_iter().collect());
    assert!(extended.obligation(b"(reset)", &rules(), LIMIT).is_err());
}

/// P5.1.9: a Lemma problem has the declarations, the Assertions that the
/// Dependency_Set names, the used Lemmas and the negation, and nothing
/// else.
#[test]
fn a_lemma_problem_has_the_named_assertions_the_used_lemmas_and_the_negation() {
    let first = lemma(b"d", "(or (not p) q)", &[0], &[]);
    let second = lemma(b"d", "(or (not p) r)", &[1], &[first.id]);
    let extended = Extended::new(PRINT.as_bytes(), &canon(b"d"), &[second.id], &closure(&[&first, &second]));
    let problem = extended.lemma_problem(&second.id).expect("a Lemma problem");
    assert_eq!(asserts(&problem), ["(assert (=> q r))", "(assert (or (not p) q))", "(assert (not (or (not p) r)))"]);
    let text = String::from_utf8(problem).unwrap();
    assert!(text.contains("(declare-fun r () Bool)") && text.ends_with("(check-sat)\n"), "{text}");
    let problem = extended.lemma_problem(&first.id).expect("a Lemma problem");
    assert_eq!(asserts(&problem), ["(assert (=> p q))", "(assert (not (or (not p) q)))"]);
    assert!(extended.lemma_problem(&Hash([9; 32])).is_none());
}

/// R5.2: the certificate assumes only Assertions of the print; each Lemma
/// stands before what uses it, in a scope that discharges its negation.
#[test]
fn the_certificate_assumes_only_assertions_of_the_print() {
    let first = lemma(b"d", "(or (not p) q)", &[0], &[]);
    let second = lemma(b"d", "(or (not p) r)", &[1], &[first.id]);
    let extended = Extended::new(PRINT.as_bytes(), &canon(b"d"), &[second.id], &closure(&[&first, &second]));
    let order = extended.obligation(TARGET_WITH.as_bytes(), &rules(), LIMIT).unwrap();
    let proof_of = |id: &Hash| -> Vec<u8> {
        if *id == first.id {
            b"(assume @p1 (=> p q))\n(assume @p2 (not (or (not p) q)))\n(step @p3 false :rule resolution :premises (@p1 @p2))\n".to_vec()
        } else {
            b"(assume @p1 (=> q r))\n(assume @p2 (or (not p) q))\n(assume @p3 (not (or (not p) r)))\n\
              (step @p4 false :rule resolution :premises (@p1 @p2 @p3))\n"
                .to_vec()
        }
    };
    let proofs: Vec<(Hash, Vec<u8>)> = order.iter().map(|id| (*id, proof_of(id))).collect();
    let certificate = extended.compose(TARGET_WITH.as_bytes(), &proofs, &rules(), LIMIT).expect("a certificate");
    let text = String::from_utf8(certificate.clone()).unwrap();
    dp_cert::assumptions_asserted(Format::Cpc, &certificate, PRINT.as_bytes(), LIMIT).expect(&text);
    assert!(dp_cert::fragment::in_fragment(&certificate, &rules()), "{text}");
    assert_eq!(text.matches("(assume-push ").count(), 2, "{text}");
    assert!(text.find("(not (or (not p) q))").unwrap() < text.find("(not (or (not p) r))").unwrap(), "{text}");
    // The target proof alone assumes a Lemma, which the print does not
    // assert: it is no certificate.
    assert!(dp_cert::assumptions_asserted(Format::Cpc, TARGET_WITH.as_bytes(), PRINT.as_bytes(), LIMIT).is_err());

    // Without a Lemma proof, with a Lemma proof that assumes what the
    // record of its Lemma does not name, and with a target proof that
    // assumes what the problem does not assert, there is no certificate.
    assert!(extended.compose(TARGET_WITH.as_bytes(), &proofs[..1], &rules(), LIMIT).is_err());
    let mut lying = proofs.clone();
    for (id, proof) in &mut lying {
        if *id == first.id {
            *proof = b"(assume @p1 (=> q r))\n(assume @p2 (not (or (not p) q)))\n(step @p3 false :rule resolution :premises (@p1 @p2))\n".to_vec();
        }
    }
    let refused = extended.compose(TARGET_WITH.as_bytes(), &lying, &rules(), LIMIT).unwrap_err();
    assert!(refused.contains("ProvenanceMismatch"), "{refused}");
    let foreign = "(assume @p1 (=> r p))\n(step @p2 false :rule resolution :premises (@p1))\n";
    let refused = extended.compose(foreign.as_bytes(), &[], &rules(), LIMIT).unwrap_err();
    assert!(refused.contains("TargetMismatch"), "{refused}");
}
