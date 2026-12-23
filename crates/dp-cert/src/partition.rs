//! Printing the Composed_Certificate of a partitioned Goal_Version (R3.5
//! criterion 2, R5.2 criteria 10 to 12 and 21; design C12, step 7).
//!
//! The certificate follows the recorded split tree. A leaf is the
//! composition of its leaf Result as `compose` prints it for a
//! Goal_Version that is not partitioned: the justifications of the
//! Result's imports, then its target proof, which derives false from the
//! Assertions of the local print and the Partition_Assumptions of the
//! leaf. An internal node that splits on the literal `l` is
//!
//! ```text
//! (assume-push @sK.p l)          the positive branch, which derives false
//! (step-pop @sK.ps :rule scope …)            (=> l false)
//! (step @sK.pn :rule process_scope …)        (not l)
//! (assume-push @sK.n (not l))    the negative branch, which derives false
//! (step-pop @sK.ns :rule scope …)            (=> (not l) false)
//! (step @sK.nn :rule process_scope …)        (not (not l))
//! (step @sK.em (or l (not l)) :rule split :args (l))
//! (step @sK.r :rule resolution :premises (@sK.em @sK.pn) …)   (not l)
//! (step @sK.c false :rule resolution :premises (@sK.r @sK.nn) …)
//! ```
//!
//! so the Partition_Assumptions of a leaf are the assumptions of the
//! scopes that it stands in (criterion 10), every internal node has exactly
//! one proof of `l ∨ ¬l` (criterion 11, P5.2.15), and the sub-proof of a
//! Lemma of a leaf Result stands inside the scope of that leaf (criterion
//! 21). An open assumption of a leaf that is a Partition_Assumption of it
//! refers to the assumption of its scope; every other one is an `assume`
//! of the certificate, which the checker holds against the local print.
//! Nothing here says that the certificate is a proof: the pinned checker
//! does, against the print of the Goal_Version, which has no
//! Partition_Assumption in it.
//!
//! This is the shape of `composePartition` of `proofs/lean/DP/Partition.lean`
//! (`compose_partition_sound`, P5.2.7).

use std::collections::{BTreeMap, BTreeSet};

use dp_core::{
    compose_plan::{cover_plan, Plan, Source},
    fragment::Format,
};
use dp_formats::partition::{Node, PartitionTree};

use crate::{
    compose::{cpc_justified, cpc_rule, not, Assertions, ComposeError, Names, Parts},
    proof::{in_cpc, key, parse_term, CpcCommand, CpcProof, Proof, Term},
};

/// The reason of R5.2 criterion 12.
pub const INCOMPLETE_COVER: &str = "incomplete cover";

const LITERAL: &str = "a split literal of the recorded tree is no term";

/// The Partition_Assumptions that are in scope, innermost last: the
/// canonical form of each and the name of its scope's assumption.
type Path = Vec<(String, String)>;

fn literal(text: &[u8]) -> Result<Term, ComposeError> {
    parse_term(text, text.len() + 1).map(|t| in_cpc(&t)).map_err(|_| ComposeError(LITERAL))
}

fn node(
    n: &Node,
    leaves: &BTreeMap<u64, Parts<'_>>,
    path: &mut Path,
    splits: &mut usize,
    assertions: &mut Assertions,
    out: &mut Vec<CpcCommand>,
) -> Result<String, ComposeError> {
    match n {
        Node::Leaf(id) => {
            let parts = leaves.get(id).ok_or(ComposeError(INCOMPLETE_COVER))?;
            // An assumption that stands twice on the path is discharged by
            // its innermost scope.
            let assumed: BTreeMap<String, String> = path.iter().cloned().collect();
            let names = Names { sigil: "@", leaf: format!("p{id}.") };
            cpc_justified(&names, parts, &assumed, assertions, out)
        }
        Node::Split { literal: text, positive, negative } => {
            let k = *splits;
            *splits += 1;
            let l = literal(text)?;
            let name = |part: &str| format!("@s{k}.{part}");
            let mut branch = |formula: Term, part: &str, child: &Node, out: &mut Vec<CpcCommand>| {
                let scope = name(part);
                out.push(CpcCommand::AssumePush { name: scope.clone(), formula: formula.clone() });
                path.push((key(&formula), scope));
                let last = node(child, leaves, path, splits, assertions, out);
                path.pop();
                let closed = name(&format!("{part}s"));
                let refuted = name(&format!("{part}n"));
                out.push(CpcCommand::StepPop(cpc_rule(closed.clone(), None, "scope", vec![last?], None)));
                out.push(CpcCommand::Step(cpc_rule(
                    refuted.clone(),
                    None,
                    "process_scope",
                    vec![closed],
                    Some(vec![Term::atom("false")]),
                )));
                Ok::<String, ComposeError>(refuted)
            };
            let not_l = branch(l.clone(), "p", positive, out)?;
            let not_not_l = branch(not(l.clone()), "n", negative, out)?;
            // The case analysis: l or not l, and neither.
            let (middle, resolved, closed) = (name("em"), name("r"), name("c"));
            out.push(CpcCommand::Step(crate::proof::CpcStep {
                name: middle.clone(),
                conclusion: Some(Term::list([Term::atom("or"), l.clone(), not(l.clone())])),
                rule: "split".into(),
                premises: None,
                args: Some(vec![l.clone()]),
            }));
            out.push(CpcCommand::Step(cpc_rule(
                resolved.clone(),
                None,
                "resolution",
                vec![middle, not_l],
                Some(vec![Term::atom("true"), l.clone()]),
            )));
            out.push(CpcCommand::Step(cpc_rule(
                closed.clone(),
                Some(Term::atom("false")),
                "resolution",
                vec![resolved, not_not_l],
                Some(vec![Term::atom("true"), not(l)]),
            )));
            Ok(closed)
        }
    }
}

fn identifiers(n: &Node, out: &mut Vec<u64>) {
    match n {
        Node::Leaf(id) => out.push(*id),
        Node::Split { positive, negative, .. } => {
            identifiers(positive, out);
            identifiers(negative, out);
        }
    }
}

/// The certificate of a partitioned Goal_Version: one proof in the
/// supported fragment, from the composition of every leaf Result, by the
/// identifier of its leaf. It aborts with the reason incomplete cover
/// unless the leaves that have one are exactly the leaves of the tree
/// (R5.2 criterion 12, `cover_plan`).
pub fn compose_partition(root: &Node, leaves: &BTreeMap<u64, Parts<'_>>) -> Result<Proof, ComposeError> {
    let mut of_tree = Vec::new();
    identifiers(root, &mut of_tree);
    let proved: Vec<u64> = leaves.keys().copied().collect();
    let distinct: BTreeSet<u64> = of_tree.iter().copied().collect();
    if cover_plan(&of_tree, &proved).is_some() || distinct.len() != of_tree.len() {
        return Err(ComposeError(INCOMPLETE_COVER));
    }
    let mut assertions = Assertions::default();
    let mut body = Vec::new();
    node(root, leaves, &mut Vec::new(), &mut 0, &mut assertions, &mut body)?;
    let mut out: Vec<CpcCommand> =
        assertions.order.into_iter().map(|(name, formula)| CpcCommand::Assume { name, formula }).collect();
    out.append(&mut body);
    Ok(Proof::Cpc(CpcProof(out)))
}

/// The plan of a leaf Result without imports: no justification, and each
/// open assumption of its target proof is a Partition_Assumption of the
/// leaf, if it is one of `assumptions`, and otherwise an Assertion of the
/// local print, which the checker holds against that print.
pub fn plain_plan(target: &Proof, assumptions: &[Term]) -> Plan {
    let assumed: BTreeSet<String> = assumptions.iter().map(|a| key(&in_cpc(a))).collect();
    let target =
        target.assumed().into_iter().map(|f| if assumed.contains(&key(f)) { Source::Assumed } else { Source::Local });
    Plan { format: Format::Cpc, steps: Vec::new(), target: target.collect() }
}

/// The certificate of a partitioned Goal_Version from the target proofs of
/// its leaf Results as they were received, none of which has imports:
/// `proofs` has the proof for each leaf by its identifier. `Err` is the
/// reason for the log; the first word of an incomplete cover is
/// `INCOMPLETE_COVER`.
pub fn compose_leaves(tree: &PartitionTree, proofs: &BTreeMap<u64, Vec<u8>>, limit: usize) -> Result<Vec<u8>, String> {
    let leaves = tree.leaves();
    let proved: Vec<u64> = proofs.keys().copied().collect();
    let of_tree: Vec<u64> = leaves.iter().map(|(id, _)| *id).collect();
    if cover_plan(&of_tree, &proved).is_some() {
        return Err(format!("{INCOMPLETE_COVER}: the tree has the leaves {of_tree:?}, and proofs came for {proved:?}"));
    }
    let mut read = BTreeMap::new();
    for (id, assumptions) in &leaves {
        let proof = Proof::parse(Format::Cpc, &proofs[id], limit)
            .map_err(|e| format!("the target proof of the leaf {id} is not read: {e}"))?;
        let assumptions: Vec<Term> = assumptions
            .iter()
            .map(|a| parse_term(a, a.len() + 1))
            .collect::<Result<_, _>>()
            .map_err(|e| format!("a Partition_Assumption of the leaf {id} is no term: {e}"))?;
        let plan = plain_plan(&proof, &assumptions);
        read.insert(*id, (plan, proof));
    }
    let (lemmas, hints) = (BTreeMap::new(), BTreeMap::new());
    let parts: BTreeMap<u64, Parts<'_>> = read
        .iter()
        .map(|(id, (plan, proof))| (*id, Parts { plan, target: proof, proofs: &[], lemmas: &lemmas, hints: &hints }))
        .collect();
    compose_partition(&tree.root, &parts).map(|proof| proof.print()).map_err(|e| match e {
        // The proofs are those of the leaves, so this is a tree in which
        // one identifier names two leaves.
        ComposeError(reason) if reason == INCOMPLETE_COVER => {
            format!("{INCOMPLETE_COVER}: an identifier names two leaves of the tree {of_tree:?}")
        }
        e => e.to_string(),
    })
}
