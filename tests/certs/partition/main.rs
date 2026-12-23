// Feature: creusot-distributed-proving, Property 26: Partitioned Goal_Versions are proved only by a checked cover
// P-ID: P3.5.2, P3.5.4, P5.2.7, P5.2.15 (real proofs, real checker)

//! The Composed_Certificate of a partitioned Goal_Version with the real
//! tools (R3.5 criterion 2, R5.2 criteria 10 to 12 and 21): cvc5 proves
//! the problem of every leaf Partition, which is the print of the Goal with
//! the Partition_Assumptions of the leaf; the certificate is printed from
//! the leaf proofs and the recorded split tree; and the pinned Ethos checks
//! it against the print of the Goal, which has no Partition_Assumption in
//! it.
//!
//! The checker is what says that a certificate proves the Goal. So each
//! case has its counterpart: a tree with a leaf that has no proof gives no
//! certificate, the proof of one leaf does not stand for another leaf, the
//! proof of a leaf alone is not accepted for the Goal, and a Goal that the
//! cases do not prove is not proved by them.

use std::{collections::BTreeMap, time::Duration};

use dp_cert::{
    compose::{ComposeError, Parts},
    partition::{compose_leaves, compose_partition, plain_plan, INCOMPLETE_COVER},
    produce,
    proof::{parse_term, parse_terms, skeleton, Keys, Proof, Term},
};
use dp_certs_tests::{tools, Tools};
use dp_core::{
    certification::{Assertion, Element, Kind},
    compose_plan::{compose_plan, LemmaProof, Source},
    fragment::Format,
};
use dp_formats::{
    hash::Hash,
    partition::{self, Node, PartitionTree},
};

const LIMIT: Duration = Duration::from_secs(60);
const SIZE: usize = 1 << 24;

const DECLARATIONS: &str = "(set-logic ALL)\n(declare-const x Int)\n(declare-const y Int)\n(declare-const p Bool)\n(declare-fun f (Int) Int)\n";

/// The Assertions of the Goal B: f is positive where its argument is not
/// negative, and where it is negative; and (the negated goal) f y is not
/// positive. The Goal is proved by the two cases of `(>= y 0)`.
const ASSERTIONS: [&str; 3] =
    ["(forall ((z Int)) (=> (>= z 0) (> (f z) 0)))", "(forall ((z Int)) (=> (< z 0) (> (f z) 0)))", "(not (> (f y) 0))"];

fn print_of(assertions: &[&str]) -> String {
    let asserts: String = assertions.iter().map(|a| format!("(assert {a})\n")).collect();
    format!("{DECLARATIONS}{asserts}(check-sat)\n")
}

fn leaf(id: u64) -> Box<Node> {
    Box::new(Node::Leaf(id))
}

fn split(literal: &str, positive: Box<Node>, negative: Box<Node>) -> Box<Node> {
    Box::new(Node::Split { literal: literal.as_bytes().to_vec(), positive, negative })
}

fn tree(root: Box<Node>) -> PartitionTree {
    PartitionTree {
        goal: "b.rs:T.g".into(),
        goal_hash: Hash([1; 32]),
        driver_hash: b"driver".to_vec(),
        pipeline_hash: b"pipeline".to_vec(),
        root: *root,
    }
}

/// cvc5's proof of the problem of a leaf: the print with the leaf's
/// Partition_Assumptions; nothing when cvc5 does not prove it.
fn leaf_proof(t: &Tools, print: &str, assumptions: &[Vec<u8>]) -> Option<Vec<u8>> {
    let problem = partition::problem(print.as_bytes(), assumptions).expect("a print with check-sat");
    produce(&t.cvc5, &problem, ".smt2", LIMIT, &t.tmp).unwrap()
}

fn leaf_proofs(t: &Tools, print: &str, tree: &PartitionTree) -> BTreeMap<u64, Vec<u8>> {
    tree.leaves().iter().filter_map(|(id, assumptions)| Some((*id, leaf_proof(t, print, assumptions)?))).collect()
}

fn check(t: &Tools, reference: &str, proof: &[u8]) -> bool {
    t.checker.check(reference.as_bytes(), ".smt2", proof, LIMIT, &t.tmp).unwrap()
}

fn count(text: &str, word: &str) -> usize {
    text.matches(word).count()
}

#[test]
fn the_certificate_of_a_cover_is_accepted_for_the_goal() {
    let Some(t) = tools("partition-cover") else { return };
    let goal = print_of(&ASSERTIONS);
    // Three leaves: y >= 0; y < 0 and p; y < 0 and not p.
    let tree = tree(split("(>= y 0)", leaf(1), split("p", leaf(2), leaf(3))));
    let proofs = leaf_proofs(&t, &goal, &tree);
    assert_eq!(proofs.keys().copied().collect::<Vec<_>>(), [1, 2, 3], "cvc5 proves every leaf");
    let certificate = compose_leaves(&tree, &proofs, SIZE).unwrap();
    let text = String::from_utf8(certificate.clone()).unwrap();
    assert!(check(&t, &goal, &certificate), "the certificate is not accepted:\n{text}");

    // P5.2.15: one proof of l or not l for each internal node, with its
    // literal; the Partition_Assumptions are assumptions of scopes and of
    // nothing else; and the certificate declares nothing.
    assert_eq!(count(&text, ":rule split "), 2, "{text}");
    assert!(text.contains("(step @s0.em (or (>= y 0) (not (>= y 0))) :rule split :args ((>= y 0)))"), "{text}");
    assert!(text.contains("(step @s1.em (or p (not p)) :rule split :args (p))"), "{text}");
    assert!(text.contains("(assume-push @s0.p (>= y 0))") && text.contains("(assume-push @s0.n (not (>= y 0)))"), "{text}");
    assert!(text.contains("(assume-push @s1.p p)") && text.contains("(assume-push @s1.n (not p))"), "{text}");
    assert!(!text.contains("(declare"), "{text}");
    for line in text.lines().filter(|l| l.starts_with("(assume ")) {
        assert!(ASSERTIONS.iter().any(|a| {
            let cpc = dp_cert::proof::in_cpc(&parse_term(a.as_bytes(), SIZE).unwrap()).print();
            line.ends_with(&format!(" {cpc})"))
        }), "an assumption that the Goal does not assert: {line}");
    }
    // The independent check of the Front_End agrees (R5.3 criterion 9).
    assert_eq!(dp_cert::assumptions_asserted(Format::Cpc, &certificate, goal.as_bytes(), SIZE), Ok(()));

    // For a Goal without an Assertion that a case rests on, it proves
    // nothing.
    assert!(!check(&t, &print_of(&ASSERTIONS[1..]), &certificate));
    // The proof of one leaf alone assumes a Partition_Assumption, which
    // the Goal does not assert.
    let alone = &proofs[&3];
    if String::from_utf8_lossy(alone).contains("(not p)") || String::from_utf8_lossy(alone).contains("(>= y 0)") {
        assert!(!check(&t, &goal, alone), "the proof of one leaf is accepted for the Goal");
    }
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

/// A Goal that is not valid: x is above 3, and (the negated goal) x is not
/// below 10. The leaf with `x < 0` is refuted, with its assumption; the
/// other leaf has a model.
const OPEN: [&str; 2] = ["(> x 3)", "(not (< x 10))"];

#[test]
fn a_tree_with_a_leaf_that_has_no_proof_gives_no_certificate() {
    let Some(t) = tools("partition-incomplete") else { return };
    let goal = print_of(&OPEN);
    let tree = tree(split("(< x 0)", leaf(1), leaf(2)));
    let proofs = leaf_proofs(&t, &goal, &tree);
    assert_eq!(proofs.keys().copied().collect::<Vec<_>>(), [1], "only the leaf with x < 0 is refuted");
    // R5.2 criterion 12: no certificate, with the reason incomplete cover.
    let refused = compose_leaves(&tree, &proofs, SIZE).unwrap_err();
    assert!(refused.starts_with(INCOMPLETE_COVER), "{refused}");

    // The proof of the first leaf in the place of the second: its
    // assumption `(< x 0)` is no Partition_Assumption of that leaf, so the
    // certificate assumes it at the top, and the checker does not find it
    // in the print of the Goal.
    let mut forged = proofs.clone();
    forged.insert(2, proofs[&1].clone());
    let certificate = compose_leaves(&tree, &forged, SIZE).unwrap();
    let text = String::from_utf8(certificate.clone()).unwrap();
    assert!(text.lines().any(|l| l.starts_with("(assume ") && l.ends_with(" (< x 0))")), "{text}");
    assert!(!check(&t, &goal, &certificate), "a cover with a forged leaf is accepted:\n{text}");
    assert!(dp_cert::assumptions_asserted(Format::Cpc, &certificate, goal.as_bytes(), SIZE).is_err());

    // A plan that is forged for it, which calls the assumption one of the
    // leaf, is not printed: that leaf has no such scope.
    let proof = Proof::parse(Format::Cpc, &proofs[&1], SIZE).unwrap();
    let honest = plain_plan(&proof, &[parse_term(b"(< x 0)", SIZE).unwrap()]);
    assert!(honest.target.contains(&Source::Assumed));
    let (lemmas, hints) = (BTreeMap::new(), BTreeMap::new());
    let parts = |plan| Parts { plan, target: &proof, proofs: &[], lemmas: &lemmas, hints: &hints };
    let both: BTreeMap<u64, Parts<'_>> = [(1, parts(&honest)), (2, parts(&honest))].into_iter().collect();
    assert_eq!(
        compose_partition(&tree.root, &both).unwrap_err(),
        ComposeError("a Partition_Assumption needs the scope of its leaf")
    );
    // And a tree whose two branches add the same literal is no split tree:
    // printed as one, the checker does not accept it.
    let same = format!(
        "{}",
        String::from_utf8(compose_partition(&tree.root, &[(1, parts(&honest)), (2, parts(&plain_plan(&proof, &[])))].into_iter().collect()).unwrap().print())
            .unwrap()
            .replace("(assume-push @s0.n (not (< x 0)))", "(assume-push @s0.n (< x 0))")
    );
    assert!(!check(&t, &goal, same.as_bytes()), "two branches with one literal are accepted:\n{same}");
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

/// R5.2 criterion 21 (P5.2.15): the sub-proof of a Lemma that rests on a
/// Partition_Assumption of a leaf stands inside the scope of that leaf,
/// where the assumption is discharged.
#[test]
fn a_lemma_of_a_leaf_is_proved_inside_the_scope_of_the_leaf() {
    let Some(t) = tools("partition-lemma") else { return };
    let goal = print_of(&ASSERTIONS);
    let tree = tree(split("(>= y 0)", leaf(1), leaf(2)));
    let rules = t.checker.rules().unwrap();
    let mut keys = Keys::new();
    let local: Vec<Assertion> = parse_terms(goal.as_bytes(), SIZE)
        .unwrap()
        .iter()
        .filter_map(|command| match command {
            Term::List(items) if items.len() == 2 && items[0].as_atom() == Some("assert") => Some(&items[1]),
            _ => None,
        })
        .enumerate()
        .map(|(name, formula)| Assertion { name: name as u64, text: keys.of(formula) })
        .collect();
    let prove = |assertions: &[&str], keys: &mut Keys| {
        let text = produce(&t.cvc5, print_of(assertions).as_bytes(), ".smt2", LIMIT, &t.tmp).unwrap().expect("a proof");
        let (shape, proof) = skeleton(Format::Cpc, &text, &rules, SIZE, keys);
        (shape, proof.expect("a proof of the fragment"))
    };
    // The leaf 1 has the Partition_Assumption y >= 0, under the name 100.
    // The Lemma `f y > 0` follows from the first Assertion and that
    // assumption; with it, the target proof of the leaf needs only the
    // negated goal.
    let lemma_text = "(> (f y) 0)";
    let assumed = [Assertion { name: 100, text: keys.of(&parse_term(b"(>= y 0)", SIZE).unwrap()) }];
    let (lemma_shape, lemma_proof) = prove(&[ASSERTIONS[0], "(>= y 0)", &format!("(not {lemma_text})")], &mut keys);
    let (target_shape, target_proof) = prove(&[lemma_text, ASSERTIONS[2]], &mut keys);
    let text_of = |text: &str, keys: &mut Keys| keys.of(&parse_term(text.as_bytes(), SIZE).unwrap());
    let pool = [Element { id: 7, kind: Kind::Lemma, text: text_of(lemma_text, &mut keys), deps: vec![0, 100], used: vec![], names: vec![] }];
    let proofs = [LemmaProof { lemma: 7, negation: text_of(&format!("(not {lemma_text})"), &mut keys), proof: lemma_shape }];
    let plan = compose_plan(&target_shape, &proofs, &[7], &pool, &local, &assumed, &[0, 1, 2, 100], 0, 1).unwrap();
    assert!(plan.steps[0].sources.contains(&Source::Assumed), "{plan:?}");

    // The other leaf has a proof without imports.
    let other = Proof::parse(Format::Cpc, &leaf_proof(&t, &goal, &tree.assumptions(2).unwrap()).unwrap(), SIZE).unwrap();
    let other_plan = plain_plan(&other, &[parse_term(b"(not (>= y 0))", SIZE).unwrap()]);
    let lemmas: BTreeMap<u64, Term> = [(7, parse_term(lemma_text.as_bytes(), SIZE).unwrap())].into_iter().collect();
    let (none, hints) = (BTreeMap::new(), BTreeMap::new());
    let lemma_proofs = [lemma_proof];
    let leaves: BTreeMap<u64, Parts<'_>> = [
        (1, Parts { plan: &plan, target: &target_proof, proofs: &lemma_proofs, lemmas: &lemmas, hints: &hints }),
        (2, Parts { plan: &other_plan, target: &other, proofs: &[], lemmas: &none, hints: &hints }),
    ]
    .into_iter()
    .collect();
    let certificate = compose_partition(&tree.root, &leaves).unwrap().print();
    let text = String::from_utf8(certificate.clone()).unwrap();
    assert!(check(&t, &goal, &certificate), "the certificate is not accepted:\n{text}");
    // The scope of the Lemma is opened after the scope of the leaf, and
    // closed before it.
    let at = |word: &str| text.find(word).unwrap_or_else(|| panic!("no {word} in:\n{text}"));
    assert!(at("(assume-push @s0.p (>= y 0))") < at("(assume-push @p1.l7.n (not (> (f y) 0)))"));
    assert!(at("(step @p1.l7 ") < at("(step-pop @s0.ps "));
    assert!(!text.lines().any(|l| l.starts_with("(assume ") && l.contains("(>= y 0)")), "{text}");

    // The same Lemma in the other leaf, where its assumption does not
    // hold, has no plan: the open assumption is none of that leaf.
    let other_assumed = [Assertion { name: 101, text: text_of("(not (>= y 0))", &mut keys) }];
    assert!(compose_plan(&target_shape, &proofs, &[7], &pool, &local, &other_assumed, &[0, 1, 2, 100, 101], 0, 1).is_err());
    std::fs::remove_dir_all(&t.tmp).unwrap();
}
