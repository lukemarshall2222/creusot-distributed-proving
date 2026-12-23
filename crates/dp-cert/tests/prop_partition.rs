// Feature: creusot-distributed-proving, Property 26: Partitioned Goal_Versions are proved only by a checked cover
// P-ID: P3.5.2, P3.5.4, P5.2.15, P5.2.2 (leaf scopes)

//! The certificate of a partitioned Goal_Version (R3.5 criterion 2, R5.2
//! criteria 10 to 12) over generated Partition trees and generated leaf
//! proofs: some leaves have no proof, and some proofs assume what neither
//! the print asserts nor the tree gives their leaf.
//!
//! Each case goes the way of a Session: the cover check of the
//! composition plan (`cover_plan`), the composition of the leaf proofs
//! (`compose_leaves`), the independent assumption check against the print
//! (`assumptions_asserted`), and the label of the leaf-Result set from the
//! label of a checker run (`label_of_leaf_set`). The property is that the
//! set is certified only for a complete cover whose certificate assumes
//! nothing but the print and which the checker accepted; and a certificate
//! that is printed is read here as its checker reads it: one proof of
//! `l or not l` for each internal node, every Partition_Assumption an
//! assumption of a scope and of nothing else, every scope closed, and no
//! step that names what is out of its scope.
//!
//! That a printed certificate is a proof is not tested here. The pinned
//! checker says that, in `tests/certs/partition/`.

use std::collections::{BTreeMap, BTreeSet};

use dp_cert::{
    assumptions_asserted,
    fragment::in_fragment,
    partition::{compose_leaves, INCOMPLETE_COVER},
    proof::{in_cpc, key, parse_term, CpcCommand, CpcProof, Term},
};
use dp_core::{
    compose_plan::{cover_plan, Abort},
    fragment::Format,
    labels::Outcome,
    verdict::{label_of_leaf_set, Label},
};
use dp_formats::partition::{Node, PartitionTree};
use dp_testkit::gen::partition::{arb_partition_tree, PRINT};
use proptest::{prelude::*, test_runner::TestCaseError};

const SIZE: usize = 1 << 20;

/// The Assertion of `PRINT`.
const ASSERTION: &str = "(not (= x x))";

/// Formulas that `PRINT` does not assert and that no tree of the generator
/// has as a Partition_Assumption.
const FOREIGN: [&str; 2] = ["(= x 7)", "(> y 3)"];

const RULES: [&str; 5] = ["contra", "scope", "process_scope", "split", "resolution"];

fn term(text: &[u8]) -> Term {
    in_cpc(&parse_term(text, SIZE).unwrap())
}

/// The proof that a leaf Result's certification gets.
#[derive(Clone, Copy, Debug, PartialEq)]
enum LeafProof {
    /// None: the leaf has no Result that reports a proof.
    Missing,
    /// A proof from the Assertion of the print, if `assertion`, and from
    /// the Partition_Assumptions of the leaf that `mask` picks.
    Honest { assertion: bool, mask: u8 },
    /// A proof that also assumes a formula that is neither.
    Forged(usize),
}

fn leaf_proof() -> impl Strategy<Value = LeafProof> {
    prop_oneof![
        1 => Just(LeafProof::Missing),
        12 => (any::<bool>(), any::<u8>()).prop_map(|(assertion, mask)| LeafProof::Honest { assertion, mask }),
        1 => (0..FOREIGN.len()).prop_map(LeafProof::Forged),
    ]
}

fn checker_label() -> impl Strategy<Value = Label> {
    prop_oneof![
        6 => Just(Label::Certified),
        1 => Just(Label::NonProof(Outcome::Unchecked)),
        1 => Just(Label::NonProof(Outcome::CheckedIncomplete)),
        1 => Just(Label::ProvedStandalone),
    ]
}

/// The text of a leaf proof: its assumptions, and one step from all of
/// them. With no assumption picked, it is from the Assertion.
fn proof_text(assumptions: &[Vec<u8>], proof: LeafProof) -> Option<Vec<u8>> {
    let (assertion, mask, foreign) = match proof {
        LeafProof::Missing => return None,
        LeafProof::Honest { assertion, mask } => (assertion, mask, None),
        LeafProof::Forged(k) => (true, u8::MAX, Some(FOREIGN[k])),
    };
    let picked: Vec<&Vec<u8>> = assumptions.iter().enumerate().filter(|(j, _)| mask >> (j % 8) & 1 == 1).map(|(_, a)| a).collect();
    let mut formulas: Vec<String> = Vec::new();
    if assertion || picked.is_empty() {
        formulas.push(term(ASSERTION.as_bytes()).print());
    }
    formulas.extend(picked.iter().map(|a| term(a).print()));
    formulas.extend(foreign.map(|f| term(f.as_bytes()).print()));
    let mut text = String::new();
    for (j, formula) in formulas.iter().enumerate() {
        text.push_str(&format!("(assume @a{j} {formula})\n"));
    }
    let premises: Vec<String> = (0..formulas.len()).map(|j| format!("@a{j}")).collect();
    text.push_str(&format!("(step @t1 false :rule contra :premises ({}))\n", premises.join(" ")));
    Some(text.into_bytes())
}

/// The split literals of the internal nodes, each after those of its
/// branches: the case analysis of a node follows its two scopes.
fn literals(node: &Node, out: &mut Vec<String>) {
    if let Node::Split { literal, positive, negative } = node {
        literals(positive, out);
        literals(negative, out);
        out.push(key(&term(literal)));
    }
}

/// A certificate, read as its checker reads it (P5.2.15, P5.2.2).
fn check_certificate(tree: &PartitionTree, certificate: &[u8], forged: bool) -> Result<(), TestCaseError> {
    let text = String::from_utf8_lossy(certificate).into_owned();
    let proof = CpcProof::parse(certificate, SIZE).map_err(|e| TestCaseError::fail(format!("not read: {e}\n{text}")))?;
    let rules: BTreeSet<String> = RULES.iter().map(|r| r.to_string()).collect();
    prop_assert!(in_fragment(certificate, &rules), "outside the fragment:\n{}", text);
    let assertion = key(&term(ASSERTION.as_bytes()));
    let cubes: BTreeSet<String> =
        tree.leaves().iter().flat_map(|(_, path)| path.iter().map(|a| key(&term(a))).collect::<Vec<_>>()).collect();
    // The scopes that are open, each with the names given in it.
    let mut scopes: Vec<BTreeSet<String>> = vec![BTreeSet::new()];
    let (mut excluded_middle, mut pushed) = (Vec::new(), Vec::new());
    for command in &proof.0 {
        match command {
            CpcCommand::Assume { name, formula } => {
                // What the certificate assumes outright is an Assertion of
                // the print, and never a Partition_Assumption.
                prop_assert_eq!(scopes.len(), 1, "an assumption inside a scope:\n{}", text);
                prop_assert!(forged || key(formula) == assertion, "assumes {}:\n{}", formula.print(), text);
                prop_assert!(!cubes.contains(&key(formula)), "a Partition_Assumption is assumed outright:\n{}", text);
                scopes[0].insert(name.clone());
            }
            CpcCommand::AssumePush { name, formula } => {
                prop_assert!(cubes.contains(&key(formula)), "a scope for {}:\n{}", formula.print(), text);
                pushed.push(key(formula));
                scopes.push(BTreeSet::from([name.clone()]));
            }
            CpcCommand::Step(step) | CpcCommand::StepPop(step) => {
                for premise in step.premises.iter().flatten().filter_map(Term::as_atom) {
                    prop_assert!(scopes.iter().any(|s| s.contains(premise)), "{} names {premise}, which is not in scope:\n{}", step.name, text);
                }
                if matches!(command, CpcCommand::StepPop(_)) {
                    prop_assert!(scopes.len() > 1, "a step-pop without a scope:\n{}", text);
                    scopes.pop();
                }
                if step.rule == "split" {
                    let args = step.args.clone().unwrap_or_default();
                    prop_assert_eq!(args.len(), 1);
                    let l = &args[0];
                    let stated = Term::list([Term::atom("or"), l.clone(), Term::list([Term::atom("not"), l.clone()])]);
                    prop_assert_eq!(step.conclusion.as_ref(), Some(&stated));
                    excluded_middle.push(key(l));
                }
                scopes.last_mut().expect("the outermost scope").insert(step.name.clone());
            }
        }
    }
    prop_assert_eq!(scopes.len(), 1, "a scope is left open:\n{}", text);
    // One proof of l or not l for each internal node, with its literal;
    // and the two scopes of each, with l and with its negation.
    let mut of_tree = Vec::new();
    literals(&tree.root, &mut of_tree);
    prop_assert_eq!(&excluded_middle, &of_tree, "{}", text);
    prop_assert_eq!(pushed.len(), 2 * of_tree.len());
    prop_assert_eq!(text.matches(":rule split ").count(), tree.splits());
    // It ends with false.
    match proof.0.last() {
        Some(CpcCommand::Step(last)) => prop_assert_eq!(last.conclusion.as_ref().and_then(Term::as_atom), Some("false"), "{}", text),
        other => prop_assert!(false, "the certificate ends with {other:?}"),
    }
    Ok(())
}

/// What a case came to.
#[derive(Debug, Default)]
struct Seen {
    certified: u64,
    incomplete: u64,
    forged: u64,
    refused_by_the_checker: u64,
    with_splits: u64,
}

fn check(tree: &PartitionTree, given: &[LeafProof], checker: Label, seen: &mut Seen) -> Result<(), TestCaseError> {
    let leaves = tree.leaves();
    let of = |k: usize| given[k % given.len()];
    let proofs: BTreeMap<u64, Vec<u8>> =
        leaves.iter().enumerate().filter_map(|(k, (id, path))| Some((*id, proof_text(path, of(k))?))).collect();
    let complete = proofs.len() == leaves.len();
    let forged = (0..leaves.len()).any(|k| matches!(of(k), LeafProof::Forged(_)));
    // Step 7 of the composition plan: an exact cover, or the abort.
    let of_tree: Vec<u64> = leaves.iter().map(|(id, _)| *id).collect();
    let proved: Vec<u64> = proofs.keys().copied().collect();
    prop_assert_eq!(cover_plan(&of_tree, &proved), if complete { None } else { Some(Abort::IncompleteCover) });
    let composed = compose_leaves(tree, &proofs, SIZE);
    let label = match &composed {
        // R5.2 criterion 12: no certificate, and the reason.
        Err(reason) => {
            prop_assert!(!complete, "a complete cover is not composed: {reason}");
            prop_assert!(reason.starts_with(INCOMPLETE_COVER), "{reason}");
            Label::NonProof(Outcome::Unchecked)
        }
        Ok(certificate) => {
            prop_assert!(complete, "a certificate from an incomplete cover");
            check_certificate(tree, certificate, forged)?;
            // R5.3 criterion 9: what it assumes, the print asserts.
            let asserted = assumptions_asserted(Format::Cpc, certificate, PRINT.as_bytes(), SIZE);
            prop_assert_eq!(asserted.is_ok(), !forged, "{:?}", asserted);
            // A certificate that fails is not given to the checker.
            if asserted.is_ok() { checker } else { Label::NonProof(Outcome::Unchecked) }
        }
    };
    let of_set = label_of_leaf_set(complete, label);
    // P3.5.2 and P3.5.4: certified, and only for a complete cover that
    // assumes the print alone and that the checker accepted.
    prop_assert_ne!(of_set, Label::ProvedStandalone);
    prop_assert_eq!(of_set == Label::Certified, complete && !forged && checker == Label::Certified);
    seen.certified += u64::from(of_set == Label::Certified);
    seen.incomplete += u64::from(!complete);
    seen.forged += u64::from(complete && forged);
    seen.refused_by_the_checker += u64::from(complete && !forged && checker != Label::Certified);
    seen.with_splits += u64::from(tree.splits() >= 2 && of_set == Label::Certified);
    Ok(())
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_partition", 400))]

    /// Property 26, the part that is tested: a proof label from the leaf
    /// Results of a partitioned Goal_Version is certified, and rests on a
    /// certificate of the complete cover that the checker accepted.
    #[test]
    fn property_26_checked_cover(
        tree in arb_partition_tree(),
        given in proptest::collection::vec(leaf_proof(), 1..9),
        checker in checker_label(),
    ) {
        check(&tree, &given, checker, &mut Seen::default())?;
    }
}

/// The generator reaches every way in which a case ends.
#[test]
fn the_generated_covers_end_in_every_way() {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let strategy = (arb_partition_tree(), proptest::collection::vec(leaf_proof(), 1..9), checker_label());
    let mut seen = Seen::default();
    for _ in 0..600 {
        let (tree, given, checker) = strategy.new_tree(&mut runner).unwrap().current();
        check(&tree, &given, checker, &mut seen).unwrap();
    }
    assert!(seen.certified > 20 && seen.incomplete > 20 && seen.forged > 5, "{seen:?}");
    assert!(seen.refused_by_the_checker > 5 && seen.with_splits > 5, "{seen:?}");
}

/// The cases of R5.2 criterion 12 by hand: a leaf without a proof, a proof
/// for a leaf that the tree does not have, and a tree with one identifier
/// at two leaves.
#[test]
fn an_incomplete_cover_has_no_certificate() {
    let leaf = |id| Box::new(Node::Leaf(id));
    let split = |positive, negative| Node::Split { literal: b"p".to_vec(), positive, negative };
    let tree = |root| PartitionTree {
        goal: "g".into(),
        goal_hash: dp_formats::hash::Hash([0; 32]),
        driver_hash: Vec::new(),
        pipeline_hash: Vec::new(),
        root,
    };
    let two = tree(split(leaf(1), leaf(2)));
    let proof = |assumption: &str| proof_text(&[assumption.as_bytes().to_vec()], LeafProof::Honest { assertion: true, mask: 1 }).unwrap();
    let both: BTreeMap<u64, Vec<u8>> = [(1, proof("p")), (2, proof("(not p)"))].into();
    let certificate = compose_leaves(&two, &both, SIZE).unwrap();
    check_certificate(&two, &certificate, false).unwrap();
    assert_eq!(assumptions_asserted(Format::Cpc, &certificate, PRINT.as_bytes(), SIZE), Ok(()));
    for proofs in [
        BTreeMap::from([(1, proof("p"))]),
        BTreeMap::from([(2, proof("(not p)"))]),
        BTreeMap::new(),
        BTreeMap::from([(1, proof("p")), (2, proof("(not p)")), (3, proof("p"))]),
        BTreeMap::from([(1, proof("p")), (3, proof("(not p)"))]),
    ] {
        let reason = compose_leaves(&two, &proofs, SIZE).unwrap_err();
        assert!(reason.starts_with(INCOMPLETE_COVER), "{reason}");
    }
    // One identifier at two leaves: one proof would stand for both cubes.
    let twice = tree(split(leaf(1), leaf(1)));
    let reason = compose_leaves(&twice, &BTreeMap::from([(1, proof("p"))]), SIZE).unwrap_err();
    assert!(reason.starts_with(INCOMPLETE_COVER), "{reason}");
    // A leaf proof that assumes the cube of the other leaf: the certificate
    // would assume it outright, and the print does not assert it.
    let swapped: BTreeMap<u64, Vec<u8>> = [(1, proof("(not p)")), (2, proof("p"))].into();
    match compose_leaves(&two, &swapped, SIZE) {
        Ok(certificate) => assert!(assumptions_asserted(Format::Cpc, &certificate, PRINT.as_bytes(), SIZE).is_err()),
        Err(reason) => assert!(!reason.is_empty()),
    }
}
