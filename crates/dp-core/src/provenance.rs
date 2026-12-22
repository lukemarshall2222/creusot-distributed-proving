//! Provenance_Records (R3.2): what a Lemma says about where it comes from,
//! whether that record is well-formed, and the Dependency_Set of a Lemma
//! whose solver reports none.
//!
//! Hashes, Canonical_Names, identifiers and texts are numbers that the
//! shell assigns, one number for each distinct value, so that two of them
//! are equal exactly when their numbers are. The kind of a Canonical_Name
//! is the kind that its text encodes (R4.1 criterion 5); the shell reads it
//! from the text. Nothing here is trusted for soundness: a record is what a
//! Worker claims, and the certificate of a Result is checked against the
//! local print of its Goal (R3.2 Trust).

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

/// The kind that a Canonical_Name encodes (R4.1 criterion 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum NameKind {
    Sort,
    /// A function or a constant.
    Function,
    Hypothesis,
    /// The Negated_Goal_Assertion.
    Goal,
    /// A Partition_Assumption.
    Partition,
}

/// A Canonical_Name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Name {
    pub kind: NameKind,
    pub id: u64,
}

/// A Provenance_Record that parsed with every field (R3.2 criterion 1).
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Prov {
    /// The source Goal_Version: its goal path and its Goal_Hash.
    pub goal_path: u64,
    pub goal_hash: u64,
    /// The source Job.
    pub job: u64,
    /// The base Task_Hash of the source Job.
    pub base_task_hash: u64,
    /// The Partition_Assumptions of the source Job.
    pub partitions: Vec<Name>,
    /// The SMT-LIB logic of the source Printed_Goal.
    pub logic: u64,
    /// The Solver_Configuration, and of it the Driver hash and the
    /// Transformation_Pipeline hash.
    pub config: u64,
    pub driver: u64,
    pub pipeline: u64,
    /// The hash of the solver binary.
    pub binary: u64,
    /// The Worker identity.
    pub worker: u64,
    /// The Dependency_Set.
    pub deps: Vec<Name>,
    /// The used Lemmas, in delivery order.
    pub used: Vec<u64>,
    /// The Canonical_Name of the source's Negated_Goal_Assertion.
    pub neg_goal: Name,
    /// The flag: the Dependency_Set has that name.
    pub neg_goal_in_deps: bool,
}

/// `x` is one of `s`.
#[logic(open)]
pub fn has(s: Seq<Name>, x: Name) -> bool {
    pearlite! { exists<i> 0 <= i && i < s.len() && s[i] == x }
}

#[ensures(result == (a == b))]
pub fn same_name(a: Name, b: Name) -> bool {
    let kinds = match (a.kind, b.kind) {
        (NameKind::Sort, NameKind::Sort) => true,
        (NameKind::Function, NameKind::Function) => true,
        (NameKind::Hypothesis, NameKind::Hypothesis) => true,
        (NameKind::Goal, NameKind::Goal) => true,
        (NameKind::Partition, NameKind::Partition) => true,
        _ => false,
    };
    kinds && a.id == b.id
}

#[ensures(result == has(s@, x))]
pub fn holds(s: &[Name], x: Name) -> bool {
    let mut k = 0;
    #[invariant(k@ <= s@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> s[i] != x)]
    while k < s.len() {
        if same_name(s[k], x) {
            return true;
        }
        k += 1;
    }
    false
}

/// Every name of `s` is the name of a Partition_Assumption.
#[logic(open)]
pub fn all_partitions(s: Seq<Name>) -> bool {
    pearlite! { forall<i> 0 <= i && i < s.len() ==> s[i].kind == NameKind::Partition }
}

#[ensures(result == all_partitions(s@))]
fn partitions_only(s: &[Name]) -> bool {
    let mut k = 0;
    #[invariant(k@ <= s@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> s[i].kind == NameKind::Partition)]
    while k < s.len() {
        match s[k].kind {
            NameKind::Partition => {}
            _ => return false,
        }
        k += 1;
    }
    true
}

/// The record is well-formed (R3.2 criterion 6, P3.2.1): its flag says what
/// its Dependency_Set says, the name of the Negated_Goal_Assertion is one,
/// and its Partition_Assumptions are names of Partition_Assumptions. That
/// it parsed and has every field is what it is to be a `Prov`.
#[logic(open)]
pub fn wf(p: Prov) -> bool {
    pearlite! {
        p.neg_goal_in_deps == has(p.deps@, p.neg_goal)
            && p.neg_goal.kind == NameKind::Goal
            && all_partitions(p.partitions@)
    }
}

#[ensures(result == wf(*p))]
pub fn prov_wf(p: &Prov) -> bool {
    let goal = match p.neg_goal.kind {
        NameKind::Goal => true,
        _ => false,
    };
    p.neg_goal_in_deps == holds(&p.deps, p.neg_goal) && goal && partitions_only(&p.partitions)
}

/// `out` with the names of `more` at its end.
#[ensures(result@.len() == out@.len() + more@.len())]
#[ensures(forall<i> 0 <= i && i < out@.len() ==> result[i] == out[i])]
#[ensures(forall<i> 0 <= i && i < more@.len() ==> result[out@.len() + i] == more[i])]
fn append(out: Vec<Name>, more: &[Name]) -> Vec<Name> {
    let _old = snapshot! { out };
    let mut out = out;
    let mut k = 0;
    #[invariant(k@ <= more@.len())]
    #[invariant(out@.len() == _old@.len() + k@)]
    #[invariant(forall<i> 0 <= i && i < _old@.len() ==> out[i] == _old[i])]
    #[invariant(forall<i> 0 <= i && i < k@ ==> out[_old@.len() + i] == more[i])]
    while k < more.len() {
        out.push(more[k]);
        k += 1;
    }
    out
}

/// The Dependency_Set of a Lemma whose solver reports none (R3.2 criterion
/// 2, P3.2.3): the names of every declaration, Assertion and
/// Partition_Assumption of the source Job's Printed_Goal. The
/// Negated_Goal_Assertion is one of the Assertions, so the flag of such a
/// record is set. The used Lemmas of such a record are all that were
/// delivered before the export, which the Worker has as a list.
#[ensures(forall<x: Name> has(result@, x)
    == (has(declarations@, x) || has(assertions@, x) || has(partitions@, x)))]
#[ensures(result@.len() == declarations@.len() + assertions@.len() + partitions@.len())]
pub fn default_deps(declarations: &[Name], assertions: &[Name], partitions: &[Name]) -> Vec<Name> {
    let a = append(Vec::new(), declarations);
    proof_assert! { forall<x: Name> has(a@, x) == has(declarations@, x) };
    let b = append(a, assertions);
    proof_assert! { forall<i> 0 <= i && i < assertions@.len() ==> b[declarations@.len() + i] == assertions[i] };
    proof_assert! { forall<x: Name> has(assertions@, x) ==> has(b@, x) };
    proof_assert! { forall<x: Name> has(declarations@, x) ==> has(b@, x) };
    proof_assert! { forall<x: Name> has(b@, x) ==> has(declarations@, x) || has(assertions@, x) };
    let _b = snapshot! { b };
    let c = append(b, partitions);
    proof_assert! { forall<i> 0 <= i && i < partitions@.len() ==> c[_b@.len() + i] == partitions[i] };
    proof_assert! { forall<x: Name> has(partitions@, x) ==> has(c@, x) };
    proof_assert! { forall<x: Name> has(_b@, x) ==> has(c@, x) };
    proof_assert! { forall<x: Name> has(c@, x) ==> has(_b@, x) || has(partitions@, x) };
    c
}
