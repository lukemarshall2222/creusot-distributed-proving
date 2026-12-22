//! The Admission_Checker for Lemmas (R3.3, R3.4, R4.1 criterion 12; design
//! C9): import hygiene, the admission rule with its one reason category,
//! the Worker's export filter, and the re-admission pass of the Front_End.
//!
//! Every decision is a function of its arguments (R3.4 criterion 5). The
//! shell supplies facts: it reads the bytes of a Lemma under the
//! vocabulary-independent grammar and against the target's
//! Canonical_Vocabulary (`dp_formats::lemma`), hashes the received bytes,
//! and verifies the tag. What is decided from those facts is decided here.
//! Hashes, Canonical_Names, symbols and identifiers are numbers that the
//! shell assigns, one number for each distinct value.
//!
//! Nothing here is trusted for soundness (R3.3 and R3.4, Trust): admission
//! is a filter, and the certificate of a Lemma_Dependent_Result is checked
//! against the local print of its Goal. The Lean theorems of
//! `proofs/lean/DP/Admission.lean` say what an admitted Lemma follows from.
//!
//! The limit `<TBD-12>` is an argument; this module has no value for it.

#[allow(unused_imports)] // `Int` is used by logic functions only
use creusot_std::logic::Int;
use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

#[cfg(creusot)]
use crate::certification::among;
#[cfg(creusot)]
use crate::provenance::{has, wf};
use crate::{
    certification::contains,
    provenance::{holds, prov_wf, Name, NameKind, Prov},
};

// ---- What the shell read -------------------------------------------------------

/// A function, constant or sort symbol of a Lemma text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Symbol {
    pub name: u64,
    /// It is a theory symbol, an indexed identifier or a literal of the
    /// SMT-LIB logic that the text was read for.
    pub theory: bool,
}

/// What the shell read from a Lemma text that is a term of the
/// vocabulary-independent Lemma grammar, against a Canonical_Vocabulary
/// and the theory symbols of an SMT-LIB logic (R3.3 criterion 1).
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Reading {
    /// Every function, constant and sort symbol of the text that no binder
    /// of the text binds.
    pub symbols: Vec<Symbol>,
    /// The text has `forall` or `exists`.
    pub quantifier: bool,
    /// The text has `let`, `match` or `lambda`.
    pub binder: bool,
    /// The text has an attribute annotation, `!`.
    pub annotation: bool,
    /// The text has a variable that nothing binds.
    pub free_variable: bool,
    /// The text is well-sorted against the signature of the vocabulary.
    pub well_sorted: bool,
    /// Its sort is `Bool`.
    pub boolean: bool,
}

/// A Lemma message as the shell read it for one target.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Lemma {
    /// The identifier that the message states.
    pub id: u64,
    /// The length of the Lemma text in bytes.
    pub size: u64,
    /// The reading of the text. `None`: the text is no term of the
    /// vocabulary-independent Lemma grammar, or it was not read because it
    /// is over the size limit (R3.3 criterion 6).
    pub reading: Option<Reading>,
    /// The Provenance_Record. `None`: it does not parse, or lacks a field.
    pub prov: Option<Prov>,
    /// The hash of the received bytes of the text and of the record (R3.2
    /// criterion 3).
    pub hashed: u64,
    /// The tag verifies under the verification key that the registry view
    /// holds for the Worker that the record names.
    pub signature_valid: bool,
}

/// The target Job (R3.4 criterion 5).
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Target {
    /// The target Goal_Version: its goal path and its Goal_Hash.
    pub goal_path: u64,
    pub goal_hash: u64,
    pub driver: u64,
    pub pipeline: u64,
    /// The SMT-LIB logic of the Printed_Goal.
    pub logic: u64,
    /// The Canonicalizer reported a canonicalization failure for the
    /// Printed_Goal (R4.1 criterion 12).
    pub canon_failed: bool,
    /// The Canonical_Vocabulary.
    pub vocabulary: Vec<u64>,
    /// The names of the declarations and Assertions of the Printed_Goal.
    pub items: Vec<Name>,
    /// Partitioning is enabled.
    pub partitioning: bool,
    /// The Partition_Assumptions of the Job.
    pub partitions: Vec<Name>,
    /// `<TBD-12>`: the most bytes that a Lemma text may have.
    pub limit: u64,
}

/// The Worker registry as the caller holds it: the registered Worker
/// identities, and those whose credential is revoked.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct View {
    pub registered: Vec<u64>,
    pub revoked: Vec<u64>,
}

/// The reason categories of a rejection (R3.4 criterion 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Reason {
    Malformed,
    Authentication,
    /// Also the target canonicalization failure (R4.1 criterion 12).
    Hygiene,
    PipelineMismatch,
    Partition,
    /// Also a cross-goal Lemma with the negated-goal flag (criterion 11).
    MissingDependency,
    UsedLemmaOrder,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Decision {
    Admitted,
    Rejected(Reason),
}

// ---- Hygiene (R3.3) ------------------------------------------------------------

/// The symbol is neither of the vocabulary nor of the theories.
#[logic(open)]
pub fn foreign_symbol(vocabulary: Seq<u64>, s: Symbol) -> bool {
    pearlite! { !s.theory && !among(vocabulary, s.name) }
}

/// `symbols(L) ⊆ CV(T) ∪ theory(logic(T))` (P3.3.1).
#[logic(open)]
pub fn clean(r: Reading, vocabulary: Seq<u64>) -> bool {
    pearlite! { forall<i> 0 <= i && i < r.symbols@.len() ==> !foreign_symbol(vocabulary, r.symbols[i]) }
}

/// The text is a Ground_Lemma: closed, quantifier-free, and over the
/// vocabulary and the theory symbols.
#[logic(open)]
pub fn ground(r: Reading, vocabulary: Seq<u64>) -> bool {
    pearlite! { clean(r, vocabulary) && !r.quantifier && !r.free_variable }
}

/// The text passes import hygiene (R3.3 criteria 2 to 5).
#[logic(open)]
pub fn hygienic(r: Reading, vocabulary: Seq<u64>) -> bool {
    pearlite! { ground(r, vocabulary) && !r.binder && !r.annotation && r.well_sorted && r.boolean }
}

/// `x` is a foreign symbol among the first `n` symbols of the reading.
#[logic(open)]
pub fn foreign_before(r: Reading, vocabulary: Seq<u64>, n: Int, x: u64) -> bool {
    pearlite! { exists<i> 0 <= i && i < n && r.symbols[i].name == x && foreign_symbol(vocabulary, r.symbols[i]) }
}

#[ensures(result == clean(*r, vocabulary@))]
fn is_clean(r: &Reading, vocabulary: &[u64]) -> bool {
    let mut k = 0;
    #[invariant(k@ <= r.symbols@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !foreign_symbol(vocabulary@, r.symbols[i]))]
    while k < r.symbols.len() {
        let s = r.symbols[k];
        if !s.theory && !contains(vocabulary, s.name) {
            return false;
        }
        k += 1;
    }
    true
}

/// The symbols that the log of a hygiene rejection lists (R3.3 criterion
/// 2, P3.3.2): exactly `symbols(L) ∖ (CV(T) ∪ theory(logic(T)))`.
#[ensures(forall<x: u64> among(result@, x) == foreign_before(*r, vocabulary@, r.symbols@.len(), x))]
pub fn foreign(r: &Reading, vocabulary: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= r.symbols@.len())]
    #[invariant(forall<x: u64> among(out@, x) == foreign_before(*r, vocabulary@, k@, x))]
    while k < r.symbols.len() {
        let s = r.symbols[k];
        if !s.theory && !contains(vocabulary, s.name) {
            let _before = snapshot! { out };
            out.push(s.name);
            proof_assert! { out[_before@.len()] == s.name };
            proof_assert! { forall<i> 0 <= i && i < _before@.len() ==> out[i] == _before[i] };
            proof_assert! { forall<x: u64> among(out@, x) == (among(_before@, x) || x == s.name) };
        }
        k += 1;
    }
    out
}

/// Whether the text is a Ground_Lemma (R3.3 criterion 4, R4.3).
#[ensures(result == ground(*r, vocabulary@))]
pub fn is_ground_lemma(r: &Reading, vocabulary: &[u64]) -> bool {
    is_clean(r, vocabulary) && !r.quantifier && !r.free_variable
}

#[ensures(result == hygienic(*r, vocabulary@))]
fn is_hygienic(r: &Reading, vocabulary: &[u64]) -> bool {
    is_ground_lemma(r, vocabulary) && !r.binder && !r.annotation && r.well_sorted && r.boolean
}

/// What import hygiene says of a text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Hygiene {
    Ok,
    /// Over the size limit, or no term of the vocabulary-independent
    /// grammar: the reason category malformed.
    Malformed,
    /// The reason category hygiene. `foreign` gives the symbols to log.
    Unhygienic,
}

#[logic(open)]
pub fn hygiene(size: u64, limit: u64, reading: Option<Reading>, vocabulary: Seq<u64>) -> Hygiene {
    pearlite! {
        if size > limit {
            Hygiene::Malformed
        } else {
            match reading {
                None => Hygiene::Malformed,
                Some(r) => if hygienic(r, vocabulary) { Hygiene::Ok } else { Hygiene::Unhygienic },
            }
        }
    }
}

/// Import hygiene of a Lemma text of `size` bytes for a vocabulary (R3.3).
/// A text over the limit is malformed whatever was read of it (criterion
/// 6, P3.3.6); a text that passes mentions only symbols of the vocabulary
/// and of the theories (P3.3.1), and one with any other symbol does not
/// pass (P3.3.2).
#[ensures(result == hygiene(size, limit, *reading, vocabulary@))]
#[ensures(size > limit ==> result == Hygiene::Malformed)]
#[ensures(result == Hygiene::Ok ==> match *reading { None => false, Some(r) => clean(r, vocabulary@) })]
#[ensures(forall<r: Reading, i: Int> *reading == Some(r) && 0 <= i && i < r.symbols@.len()
    && foreign_symbol(vocabulary@, r.symbols[i]) ==> result != Hygiene::Ok)]
pub fn hygiene_ok(size: u64, limit: u64, reading: &Option<Reading>, vocabulary: &[u64]) -> Hygiene {
    if size > limit {
        return Hygiene::Malformed;
    }
    match reading {
        None => Hygiene::Malformed,
        Some(r) => {
            if is_hygienic(r, vocabulary) {
                Hygiene::Ok
            } else {
                Hygiene::Unhygienic
            }
        }
    }
}

// ---- The export filter (R4.1 criteria 13 and 19, R4.3 criterion 5) ---------------

/// A Worker sends the Lemma to the Lemma_Pool: its Job's Printed_Goal has
/// no canonicalization failure, and the text, read against that
/// Printed_Goal's own vocabulary after renaming, has no symbol outside the
/// vocabulary and the theories (which includes every symbol that the name
/// map lacks), no binder, no annotation and no free variable.
#[logic(open)]
pub fn exportable(canon_failed: bool, r: Reading, vocabulary: Seq<u64>) -> bool {
    pearlite! { !canon_failed && ground(r, vocabulary) && !r.binder && !r.annotation }
}

#[ensures(result == exportable(canon_failed, *r, vocabulary@))]
pub fn export_filter(canon_failed: bool, r: &Reading, vocabulary: &[u64]) -> bool {
    !canon_failed && is_ground_lemma(r, vocabulary) && !r.binder && !r.annotation
}

// ---- The checks of the admission rule (R3.4) -------------------------------------

/// Check 2: the tag verifies, and the Worker is registered and its
/// credential is not revoked (R3.2 criterion 7).
#[logic(open)]
pub fn authentic(signature_valid: bool, worker: u64, view: View) -> bool {
    pearlite! { signature_valid && among(view.registered@, worker) && !among(view.revoked@, worker) }
}

/// Check 4: equal Driver hash, Transformation_Pipeline hash and SMT-LIB
/// logic (criterion 4).
#[logic(open)]
pub fn same_pipeline(p: Prov, t: Target) -> bool {
    pearlite! { p.driver == t.driver && p.pipeline == t.pipeline && p.logic == t.logic }
}

/// Check 6: every Partition_Assumption of the Dependency_Set is one of the
/// target Job's (criterion 3).
#[logic(open)]
pub fn partitions_within(deps: Seq<Name>, partitions: Seq<Name>) -> bool {
    pearlite! { forall<i> 0 <= i && i < deps.len() && deps[i].kind == NameKind::Partition ==> has(partitions, deps[i]) }
}

/// Check 7: the source Goal_Version is another one than the target's, by
/// goal path and Goal_Hash (criterion 11).
#[logic(open)]
pub fn cross_goal(p: Prov, t: Target) -> bool {
    pearlite! { p.goal_path != t.goal_path || p.goal_hash != t.goal_hash }
}

/// The name is that of a declaration, an Assertion or a
/// Partition_Assumption of the target problem, of the kind that the name
/// encodes: the kind is part of the name.
#[logic(open)]
pub fn in_problem(t: Target, x: Name) -> bool {
    pearlite! { has(t.items@, x) || (t.partitioning && has(t.partitions@, x)) }
}

/// Check 8: every element of the Dependency_Set, and the source's
/// Negated_Goal_Assertion when the flag is set, is in the target problem
/// (criteria 1 and 2).
#[logic(open)]
pub fn deps_present(p: Prov, t: Target) -> bool {
    pearlite! {
        (forall<i> 0 <= i && i < p.deps@.len() ==> in_problem(t, p.deps[i]))
            && (p.neg_goal_in_deps ==> in_problem(t, p.neg_goal))
    }
}

/// Check 9: every used Lemma was admitted into the target Job or exported
/// by it (criterion 7).
#[logic(open)]
pub fn used_available(used: Seq<u64>, admitted: Seq<u64>, exports: Seq<u64>) -> bool {
    pearlite! { forall<i> 0 <= i && i < used.len() ==> among(admitted, used[i]) || among(exports, used[i]) }
}

/// The admission rule: the checks in the order of R3.4 criterion 6, with
/// the reason category of the first one that fails (P3.4.8, P3.4.9).
#[logic(open)]
pub fn decision(l: Lemma, t: Target, admitted: Seq<u64>, exports: Seq<u64>, view: View) -> Decision {
    pearlite! {
        match l.prov {
            None => Decision::Rejected(Reason::Malformed),
            Some(p) => match l.reading {
                None => Decision::Rejected(Reason::Malformed),
                Some(r) => {
                    if l.size > t.limit || !wf(p) || l.id != l.hashed {
                        Decision::Rejected(Reason::Malformed)
                    } else if !authentic(l.signature_valid, p.worker, view) {
                        Decision::Rejected(Reason::Authentication)
                    } else if t.canon_failed {
                        Decision::Rejected(Reason::Hygiene)
                    } else if !same_pipeline(p, t) {
                        Decision::Rejected(Reason::PipelineMismatch)
                    } else if !hygienic(r, t.vocabulary@) {
                        Decision::Rejected(Reason::Hygiene)
                    } else if t.partitioning && !partitions_within(p.deps@, t.partitions@) {
                        Decision::Rejected(Reason::Partition)
                    } else if cross_goal(p, t) && p.neg_goal_in_deps {
                        Decision::Rejected(Reason::MissingDependency)
                    } else if !deps_present(p, t) {
                        Decision::Rejected(Reason::MissingDependency)
                    } else if !used_available(p.used@, admitted, exports) {
                        Decision::Rejected(Reason::UsedLemmaOrder)
                    } else {
                        Decision::Admitted
                    }
                }
            },
        }
    }
}

#[ensures(result == partitions_within(deps@, partitions@))]
fn check_partitions(deps: &[Name], partitions: &[Name]) -> bool {
    let mut k = 0;
    #[invariant(k@ <= deps@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ && deps[i].kind == NameKind::Partition ==> has(partitions@, deps[i]))]
    while k < deps.len() {
        let partition = match deps[k].kind {
            NameKind::Partition => true,
            _ => false,
        };
        if partition && !holds(partitions, deps[k]) {
            return false;
        }
        k += 1;
    }
    true
}

#[ensures(result == in_problem(*t, x))]
fn problem_has(t: &Target, x: Name) -> bool {
    holds(&t.items, x) || (t.partitioning && holds(&t.partitions, x))
}

#[ensures(result == deps_present(*p, *t))]
fn check_deps(p: &Prov, t: &Target) -> bool {
    let mut k = 0;
    #[invariant(k@ <= p.deps@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> in_problem(*t, p.deps[i]))]
    while k < p.deps.len() {
        if !problem_has(t, p.deps[k]) {
            return false;
        }
        k += 1;
    }
    !p.neg_goal_in_deps || problem_has(t, p.neg_goal)
}

#[ensures(result == used_available(used@, admitted@, exports@))]
fn check_used(used: &[u64], admitted: &[u64], exports: &[u64]) -> bool {
    let mut k = 0;
    #[invariant(k@ <= used@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> among(admitted@, used[i]) || among(exports@, used[i]))]
    while k < used.len() {
        if !contains(admitted, used[k]) && !contains(exports, used[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// Admits or rejects a Lemma for a target Job (R3.4, design C9). `admitted`
/// is the sequence of Lemmas and Instantiation_Hints already admitted into
/// the Job, `exports` the identifiers that the Job has exported.
///
/// Beyond being the specified function: a Lemma is never admitted when a
/// Partition_Assumption of its Dependency_Set is not the target's (P3.4.2),
/// when Driver, pipeline or logic differ (P3.4.6), when a used Lemma is
/// not available (P3.4.7), when it comes from another Goal_Version with the
/// negated-goal flag set (P3.4.13), or when the target has a
/// canonicalization failure (P4.1.10).
#[ensures(result == decision(*l, *t, admitted@, exports@, *view))]
#[ensures(forall<p: Prov, i: Int> l.prov == Some(p) && t.partitioning && 0 <= i && i < p.deps@.len()
    && p.deps[i].kind == NameKind::Partition && !has(t.partitions@, p.deps[i]) ==> result != Decision::Admitted)]
#[ensures(forall<p: Prov> l.prov == Some(p) && !same_pipeline(p, *t) ==> result != Decision::Admitted)]
#[ensures(forall<p: Prov> l.prov == Some(p) && !used_available(p.used@, admitted@, exports@)
    ==> result != Decision::Admitted)]
#[ensures(forall<p: Prov> l.prov == Some(p) && cross_goal(p, *t) && p.neg_goal_in_deps
    ==> result != Decision::Admitted)]
#[ensures(t.canon_failed ==> result != Decision::Admitted)]
pub fn admit(l: &Lemma, t: &Target, admitted: &[u64], exports: &[u64], view: &View) -> Decision {
    let p = match &l.prov {
        None => return Decision::Rejected(Reason::Malformed),
        Some(p) => p,
    };
    let r = match &l.reading {
        None => return Decision::Rejected(Reason::Malformed),
        Some(r) => r,
    };
    if l.size > t.limit || !prov_wf(p) || l.id != l.hashed {
        return Decision::Rejected(Reason::Malformed);
    }
    if !(l.signature_valid && contains(&view.registered, p.worker) && !contains(&view.revoked, p.worker)) {
        return Decision::Rejected(Reason::Authentication);
    }
    if t.canon_failed {
        return Decision::Rejected(Reason::Hygiene);
    }
    if !(p.driver == t.driver && p.pipeline == t.pipeline && p.logic == t.logic) {
        return Decision::Rejected(Reason::PipelineMismatch);
    }
    if !is_hygienic(r, &t.vocabulary) {
        return Decision::Rejected(Reason::Hygiene);
    }
    if t.partitioning && !check_partitions(&p.deps, &t.partitions) {
        return Decision::Rejected(Reason::Partition);
    }
    if (p.goal_path != t.goal_path || p.goal_hash != t.goal_hash) && p.neg_goal_in_deps {
        return Decision::Rejected(Reason::MissingDependency);
    }
    if !check_deps(p, t) {
        return Decision::Rejected(Reason::MissingDependency);
    }
    if !check_used(&p.used, admitted, exports) {
        return Decision::Rejected(Reason::UsedLemmaOrder);
    }
    Decision::Admitted
}

// ---- The re-admission pass (R3.4 criteria 9 and 10) -------------------------------

/// Why the re-admission pass of a Result stopped.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Failure {
    /// The Front_End has no Lemma and record whose hash is the identifier.
    MissingImport,
    Rejected(Reason),
}

/// `resolved[i]` is the Lemma that the identifier stands for: the first one
/// with it.
#[logic(open)]
pub fn lemma_for(resolved: Seq<Lemma>, id: u64, i: Int) -> bool {
    pearlite! {
        0 <= i && i < resolved.len() && resolved[i].id == id
            && forall<j> 0 <= j && j < i ==> resolved[j].id != id
    }
}

#[logic(open)]
pub fn unresolved(resolved: Seq<Lemma>, id: u64) -> bool {
    pearlite! { forall<i> 0 <= i && i < resolved.len() ==> resolved[i].id != id }
}

/// The source Job of the Lemma is one of `jobs`.
#[logic(open)]
pub fn own(l: Lemma, jobs: Seq<u64>) -> bool {
    pearlite! {
        match l.prov {
            None => false,
            Some(p) => among(jobs, p.job),
        }
    }
}

/// `x` is the identifier of one of the first `n` resolved Lemmas, whose
/// source Job is one of `jobs`.
#[logic(open)]
pub fn own_before(resolved: Seq<Lemma>, jobs: Seq<u64>, n: Int, x: u64) -> bool {
    pearlite! { exists<i> 0 <= i && i < n && resolved[i].id == x && own(resolved[i], jobs) }
}

#[ensures(match result {
    Some(i) => lemma_for(resolved@, id, i@),
    None => unresolved(resolved@, id),
})]
fn find(resolved: &[Lemma], id: u64) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= resolved@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> resolved[i].id != id)]
    while k < resolved.len() {
        if resolved[k].id == id {
            return Some(k);
        }
        k += 1;
    }
    None
}

#[ensures(result == own(*l, jobs@))]
fn is_own(l: &Lemma, jobs: &[u64]) -> bool {
    match &l.prov {
        None => false,
        Some(p) => contains(jobs, p.job),
    }
}

/// The exports that the pass counts as available: the identifiers of the
/// resolved Lemmas whose record names as source Job one of `jobs`, the
/// Jobs of the Session with the Result's goal path, Solver_Configuration
/// and Partition (R3.4, introduction).
#[ensures(forall<x: u64> among(result@, x) == own_before(resolved@, jobs@, resolved@.len(), x))]
pub fn own_exports(resolved: &[Lemma], jobs: &[u64]) -> Vec<u64> {
    let mut out = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= resolved@.len())]
    #[invariant(forall<x: u64> among(out@, x) == own_before(resolved@, jobs@, k@, x))]
    while k < resolved.len() {
        if is_own(&resolved[k], jobs) {
            let _before = snapshot! { out };
            out.push(resolved[k].id);
            proof_assert! { out[_before@.len()] == resolved[k@].id };
            proof_assert! { forall<i> 0 <= i && i < _before@.len() ==> out[i] == _before[i] };
            proof_assert! { forall<x: u64> among(out@, x) == (among(_before@, x) || x == resolved[k@].id) };
        }
        k += 1;
    }
    out
}

/// The import at position `k` is resolved, and admitted after the imports
/// before it.
#[logic(open)]
pub fn passes(imports: Seq<u64>, resolved: Seq<Lemma>, t: Target, exports: Seq<u64>, view: View, k: Int) -> bool {
    pearlite! {
        exists<i> lemma_for(resolved, imports[k], i)
            && decision(resolved[i], t, imports.subsequence(0, k), exports, view) == Decision::Admitted
    }
}

/// The re-admission pass of a Result (R3.4 criteria 9 and 10, P3.4.10): one
/// pass over the import list in its order, with one admitted sequence,
/// against the target that the Front_End built from its own print.
/// `resolved` holds what the Front_End obtained for the identifiers, each
/// hash-checked against its identifier and read against that target.
///
/// `Ok`: every import was admitted, and the admitted sequence is the import
/// list. `Err`: the first identifier that is not resolved or not admitted,
/// with which the Result is unchecked.
///
/// Instantiation_Hints join the pass with `admit_hint` (R4.4).
#[ensures(match result {
    Ok(s) => s@ == imports@
        && forall<k> 0 <= k && k < imports@.len()
            ==> passes(imports@, resolved@, *t, exports@, *view, k),
    Err((id, Failure::MissingImport)) => among(imports@, id) && unresolved(resolved@, id),
    Err((id, Failure::Rejected(reason))) => exists<k, i> 0 <= k && k < imports@.len() && imports@[k] == id
        && (forall<j> 0 <= j && j < k ==> passes(imports@, resolved@, *t, exports@, *view, j))
        && lemma_for(resolved@, id, i)
        && decision(resolved@[i], *t, imports@.subsequence(0, k), exports@, *view) == Decision::Rejected(reason),
})]
pub fn readmit_with(
    imports: &[u64],
    resolved: &[Lemma],
    t: &Target,
    exports: &[u64],
    view: &View,
) -> Result<Vec<u64>, (u64, Failure)> {
    let mut admitted: Vec<u64> = Vec::new();
    let mut k = 0;
    proof_assert! { admitted@.ext_eq(imports@.subsequence(0, 0)) };
    #[invariant(k@ <= imports@.len())]
    #[invariant(admitted@ == imports@.subsequence(0, k@))]
    #[invariant(forall<j> 0 <= j && j < k@ ==> passes(imports@, resolved@, *t, exports@, *view, j))]
    while k < imports.len() {
        let id = imports[k];
        let i = match find(resolved, id) {
            None => return Err((id, Failure::MissingImport)),
            Some(i) => i,
        };
        match admit(&resolved[i], t, &admitted, exports, view) {
            Decision::Rejected(reason) => return Err((id, Failure::Rejected(reason))),
            Decision::Admitted => {}
        }
        admitted.push(id);
        proof_assert! { admitted@.ext_eq(imports@.subsequence(0, k@ + 1)) };
        k += 1;
    }
    proof_assert! { admitted@.ext_eq(imports@) };
    Ok(admitted)
}

/// The re-admission pass with the exports that it counts as available:
/// those of `jobs` (design C9).
#[ensures(match result {
    Ok(s) => s@ == imports@,
    Err((id, _)) => among(imports@, id),
})]
pub fn readmit(
    imports: &[u64],
    resolved: &[Lemma],
    t: &Target,
    jobs: &[u64],
    view: &View,
) -> Result<Vec<u64>, (u64, Failure)> {
    let exports = own_exports(resolved, jobs);
    readmit_with(imports, resolved, t, &exports, view)
}
