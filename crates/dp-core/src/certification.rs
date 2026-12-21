//! Certification of Results (R5.1): which Results need it, what has to be
//! proved for one, from what each problem is built, and by when.
//!
//! Formulas, Canonical_Names and identifiers are numbers that the shell
//! assigns, one number for each distinct text. The shell computes a formula
//! from its own print of the Goal, the recorded Partition tree, the text of
//! an imported Lemma, or the instance that it recomputes for an
//! Instantiation_Hint. No argument of a function here carries a formula or a
//! name that a Worker, the Coordinator or the Lemma_Pool supplies for a
//! problem (criterion 3).
//!
//! The two limits, `<TBD-14>` and `<TBD-15>`, are arguments; this module has
//! no value for either.

#[allow(unused_imports)] // `Int` is used by logic functions only
use creusot_std::logic::Int;
use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

#[cfg(creusot)]
use crate::verdict::lemma_dependent;
use crate::{
    frontend::Time,
    labels::ProverAnswer,
    verdict::{is_lemma_dependent, same_hash, Context, Hash, ResultFields},
};

// ---- Which Results ---------------------------------------------------------

/// `r` reports a proof that only a certificate can give a proof label: it is
/// a Lemma_Dependent_Result, the Result of a leaf Partition, whose Goal is
/// certified as one unit, or any at all in certify-all mode.
#[logic(open)]
pub fn needs(r: ResultFields, ctx: Context) -> bool {
    pearlite! { r.answer == ProverAnswer::Valid && (lemma_dependent(r, ctx) || r.partition || ctx.certify_all) }
}

#[ensures(result == needs(r, *ctx))]
pub fn needs_cert(r: ResultFields, ctx: &Context) -> bool {
    let proof = match r.answer {
        ProverAnswer::Valid => true,
        _ => false,
    };
    proof && (is_lemma_dependent(r, ctx) || r.partition || ctx.certify_all)
}

// ---- The imports -----------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Kind {
    Lemma,
    /// An Instantiation_Hint.
    Hint,
}

/// A Lemma or an Instantiation_Hint that the Front_End resolved: it has the
/// text, and a Provenance_Record whose hash is the identifier (criterion 5).
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Element {
    pub id: u64,
    pub kind: Kind,
    /// The Lemma text, or the instance recomputed from the local print.
    pub text: u64,
    /// The Dependency_Set: Canonical_Names of assertions.
    pub deps: Vec<u64>,
    /// The used Lemmas that its Provenance_Record names. Those of a hint are
    /// kept for audit and are no edges.
    pub used: Vec<u64>,
    /// The Canonical_Names that its text uses, or the terms of a hint.
    pub names: Vec<u64>,
}

/// `x` is one of `s`.
#[logic(open)]
pub fn among(s: Seq<u64>, x: u64) -> bool {
    pearlite! { exists<i> 0 <= i && i < s.len() && s[i] == x }
}

/// `pool[i]` is the element that the identifier `id` stands for: the first
/// one with it.
#[logic(open)]
pub fn stands_for(pool: Seq<Element>, id: u64, i: Int) -> bool {
    pearlite! {
        0 <= i && i < pool.len() && pool[i].id == id
            && forall<j> 0 <= j && j < i ==> pool[j].id != id
    }
}

/// The pool has no element for `id`.
#[logic(open)]
pub fn missing(pool: Seq<Element>, id: u64) -> bool {
    pearlite! { forall<i> 0 <= i && i < pool.len() ==> pool[i].id != id }
}

/// `s` has every used Lemma of `pool[i]`, if `pool[i]` is a Lemma.
#[logic(open)]
pub fn has_used(pool: Seq<Element>, s: Seq<u64>, i: Int) -> bool {
    pearlite! { pool[i].kind == Kind::Lemma
        ==> forall<u> 0 <= u && u < pool[i].used@.len() ==> among(s, pool[i].used[u]) }
}

/// `s` is closed under the used-Lemma edges, whose sources are Lemmas.
#[logic(open)]
pub fn closed(pool: Seq<Element>, s: Seq<u64>) -> bool {
    pearlite! { forall<i> 0 <= i && i < pool.len() && among(s, pool[i].id) && stands_for(pool, pool[i].id, i)
        ==> has_used(pool, s, i) }
}

#[logic(open)]
pub fn within(a: Seq<u64>, b: Seq<u64>) -> bool {
    pearlite! { forall<i> 0 <= i && i < a.len() ==> among(b, a[i]) }
}

/// `s` is the least closed set that holds `roots`: `closure_U(roots)`.
#[logic(open)]
pub fn closure_of(pool: Seq<Element>, roots: Seq<u64>, s: Seq<u64>) -> bool {
    pearlite! {
        within(roots, s) && closed(pool, s)
            && forall<t: Seq<u64>> within(roots, t) && closed(pool, t) ==> within(s, t)
    }
}

/// The closure of `roots` has `id`.
#[logic(open)]
pub fn reaches(pool: Seq<Element>, roots: Seq<u64>, id: u64) -> bool {
    pearlite! { forall<t: Seq<u64>> within(roots, t) && closed(pool, t) ==> among(t, id) }
}

#[ensures(result == among(s@, x))]
pub(crate) fn contains(s: &[u64], x: u64) -> bool {
    let mut k = 0;
    #[invariant(k@ <= s@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> s[i] != x)]
    while k < s.len() {
        if s[k] == x {
            return true;
        }
        k += 1;
    }
    false
}

/// The position of the element that `id` stands for.
#[ensures(match result {
    Some(i) => stands_for(pool@, id, i@),
    None => missing(pool@, id),
})]
pub(crate) fn resolve(pool: &[Element], id: u64) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= pool@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> pool[i].id != id)]
    while k < pool.len() {
        if pool[k].id == id {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// `seen` with the identifiers of `more` that it lacks at its end.
#[ensures(seen@.len() <= result@.len())]
#[ensures(forall<i> 0 <= i && i < seen@.len() ==> result[i] == seen[i])]
#[ensures(within(more@, result@))]
#[ensures(forall<i> seen@.len() <= i && i < result@.len() ==> among(more@, result[i]))]
fn with_all(seen: Vec<u64>, more: &[u64]) -> Vec<u64> {
    let _old = snapshot! { seen };
    let mut seen = seen;
    let mut k = 0;
    #[invariant(k@ <= more@.len())]
    #[invariant(_old@.len() <= seen@.len())]
    #[invariant(forall<i> 0 <= i && i < _old@.len() ==> seen[i] == _old[i])]
    #[invariant(forall<i> 0 <= i && i < k@ ==> among(seen@, more[i]))]
    #[invariant(forall<i> _old@.len() <= i && i < seen@.len() ==> among(more@, seen[i]))]
    while k < more.len() {
        if !contains(&seen, more[k]) {
            let _before = snapshot! { seen };
            seen.push(more[k]);
            proof_assert! { seen[_before@.len()] == more[k@] };
            proof_assert! { forall<i> 0 <= i && i < _before@.len() ==> seen[i] == _before[i] };
            proof_assert! { forall<x> among(_before@, x) ==> among(seen@, x) };
        }
        k += 1;
    }
    seen
}

/// The closure of `roots` under the used-Lemma edges, in the order in which
/// its members are found, or an identifier of it that the pool lacks.
#[ensures(match result {
    Ok(s) => closure_of(pool@, roots@, s@) && forall<i> 0 <= i && i < s@.len() ==> !missing(pool@, s[i]),
    Err(id) => missing(pool@, id) && reaches(pool@, roots@, id),
})]
fn closure(roots: &[u64], pool: &[Element]) -> Result<Vec<u64>, u64> {
    let mut seen = with_all(Vec::new(), roots);
    let mut k = 0;
    #[invariant(k@ <= seen@.len())]
    #[invariant(within(roots@, seen@))]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !missing(pool@, seen[i]))]
    #[invariant(forall<j, i> 0 <= j && j < k@ && stands_for(pool@, seen[j], i) ==> has_used(pool@, seen@, i))]
    #[invariant(forall<t: Seq<u64>> within(roots@, t) && closed(pool@, t) ==> within(seen@, t))]
    while k < seen.len() {
        let id = seen[k];
        match resolve(pool, id) {
            None => return Err(id),
            Some(i) => match pool[i].kind {
                Kind::Lemma => {
                    let _before = snapshot! { seen };
                    seen = with_all(seen, &pool[i].used);
                    proof_assert! { forall<x> among(_before@, x) ==> among(seen@, x) };
                }
                Kind::Hint => {}
            },
        }
        k += 1;
    }
    Ok(seen)
}

/// `imports*(r)` for the import list of a Result: the list and every Lemma
/// and hint that used-Lemma edges reach from it. `Err`: an identifier of it
/// that the Front_End could not resolve, with which the Result is unchecked
/// for the reason missing import (criterion 5).
#[ensures(match result {
    Ok(s) => closure_of(pool@, imports@, s@) && forall<i> 0 <= i && i < s@.len() ==> !missing(pool@, s[i]),
    Err(id) => missing(pool@, id) && reaches(pool@, imports@, id),
})]
pub fn import_closure(imports: &[u64], pool: &[Element]) -> Result<Vec<u64>, u64> {
    closure(imports, pool)
}

/// The import `id` is matched: its text is an open assumption of the target
/// proof.
#[logic(open)]
pub fn opened(pool: Seq<Element>, open: Seq<u64>, id: u64) -> bool {
    pearlite! { exists<i> stands_for(pool, id, i) && among(open, pool[i].text) }
}

/// `s` are the imports that the target proof has as open assumptions.
#[logic(open)]
pub fn matched(pool: Seq<Element>, imports: Seq<u64>, open: Seq<u64>, s: Seq<u64>) -> bool {
    pearlite! { forall<x> among(s, x) == (among(imports, x) && opened(pool, open, x)) }
}

/// The imports whose text is one of `open`.
#[ensures(matched(pool@, imports@, open@, result@))]
fn matching(imports: &[u64], pool: &[Element], open: &[u64]) -> Vec<u64> {
    let mut out: Vec<u64> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= imports@.len())]
    #[invariant(forall<i> 0 <= i && i < out@.len() ==> among(imports@, out[i]) && opened(pool@, open@, out[i]))]
    #[invariant(forall<i> 0 <= i && i < k@ && opened(pool@, open@, imports[i]) ==> among(out@, imports[i]))]
    while k < imports.len() {
        let hit = match resolve(pool, imports[k]) {
            Some(i) => contains(open, pool[i].text),
            None => false,
        };
        proof_assert! { hit == opened(pool@, open@, imports[k@]) };
        if hit {
            let _before = snapshot! { out };
            out.push(imports[k]);
            proof_assert! { out[_before@.len()] == imports[k@] };
            proof_assert! { forall<i> 0 <= i && i < _before@.len() ==> out[i] == _before[i] };
            proof_assert! { forall<x> among(_before@, x) ==> among(out@, x) };
        }
        k += 1;
    }
    out
}

/// `oblig(r)`: the imports that the target proof uses, `open` being its open
/// assumptions, and what used-Lemma edges reach from them (P5.1.7). It is
/// within `imports*(r)`, and no other function here reads it: whether a
/// Result is a Lemma_Dependent_Result depends on its whole import list.
#[ensures(match result {
    Ok(s) => (exists<m: Seq<u64>> matched(pool@, imports@, open@, m) && closure_of(pool@, m, s@))
        && (forall<t: Seq<u64>> closure_of(pool@, imports@, t) ==> within(s@, t))
        && (forall<i> 0 <= i && i < s@.len() ==> !missing(pool@, s[i])),
    Err(id) => missing(pool@, id) && reaches(pool@, imports@, id),
})]
pub fn oblig(imports: &[u64], pool: &[Element], open: &[u64]) -> Result<Vec<u64>, u64> {
    let roots = matching(imports, pool, open);
    proof_assert! { forall<i> 0 <= i && i < roots@.len() ==> among(roots@, roots[i]) };
    proof_assert! { within(roots@, imports@) };
    proof_assert! { forall<t: Seq<u64>> within(imports@, t) ==> within(roots@, t) };
    closure(&roots, pool)
}

// ---- The problems ----------------------------------------------------------

/// A named assertion of the local print, or a Partition_Assumption that the
/// recorded Partition tree gives the Result's Partition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Assertion {
    pub name: u64,
    pub text: u64,
}

/// `x` is the text of one of `s`.
#[logic(open)]
pub fn asserted(s: Seq<Assertion>, x: u64) -> bool {
    pearlite! { exists<i> 0 <= i && i < s.len() && s[i].text == x }
}

/// `x` is the text of an assertion of `s` whose name is one of `names`.
#[logic(open)]
pub fn named(s: Seq<Assertion>, names: Seq<u64>, x: u64) -> bool {
    pearlite! { exists<i> 0 <= i && i < s.len() && s[i].text == x && among(names, s[i].name) }
}

/// `x` is the text of an element that one of `ids` stands for.
#[logic(open)]
pub fn text_of(pool: Seq<Element>, ids: Seq<u64>, x: u64) -> bool {
    pearlite! { exists<k, i> 0 <= k && k < ids.len() && stands_for(pool, ids[k], i) && pool[i].text == x }
}

/// The texts of `ids`, or the first of them that the pool lacks.
#[ensures(match result {
    Ok(s) => forall<x> among(s@, x) == text_of(pool@, ids@, x),
    Err(id) => missing(pool@, id) && among(ids@, id),
})]
fn texts(ids: &[u64], pool: &[Element]) -> Result<Vec<u64>, u64> {
    let mut out: Vec<u64> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= ids@.len() && out@.len() == k@)]
    #[invariant(forall<j> 0 <= j && j < k@ ==> exists<i> stands_for(pool@, ids[j], i) && pool[i].text == out[j])]
    while k < ids.len() {
        match resolve(pool, ids[k]) {
            Some(i) => out.push(pool[i].text),
            None => return Err(ids[k]),
        }
        k += 1;
    }
    Ok(out)
}

/// `out` and then the texts of `all` whose name is one of `names`, or of all
/// of them without `names`.
#[ensures(forall<x> among(result@, x) == (among(out@, x) || match names {
    Some(names) => named(all@, names@, x),
    None => asserted(all@, x),
}))]
fn with_assertions(out: Vec<u64>, all: &[Assertion], names: Option<&[u64]>) -> Vec<u64> {
    let _old = snapshot! { out };
    let mut out = out;
    let mut k = 0;
    #[invariant(k@ <= all@.len())]
    #[invariant(forall<x> among(_old@, x) ==> among(out@, x))]
    #[invariant(forall<i> 0 <= i && i < out@.len() ==> among(_old@, out[i]) || match names {
        Some(names) => named(all@, names@, out[i]),
        None => asserted(all@, out[i]),
    })]
    #[invariant(forall<i> 0 <= i && i < k@ && match names {
        Some(names) => among(names@, all[i].name),
        None => true,
    } ==> among(out@, all[i].text))]
    while k < all.len() {
        let take = match names {
            Some(names) => contains(names, all[k].name),
            None => true,
        };
        if take {
            let _before = snapshot! { out };
            out.push(all[k].text);
            proof_assert! { out[_before@.len()] == all[k@].text };
            proof_assert! { forall<i> 0 <= i && i < _before@.len() ==> out[i] == _before[i] };
            proof_assert! { forall<x> among(_before@, x) ==> among(out@, x) };
        }
        k += 1;
    }
    out
}

/// `a` and then `b`.
#[ensures(forall<x> among(result@, x) == (among(a@, x) || among(b@, x)))]
fn both(a: Vec<u64>, b: &[u64]) -> Vec<u64> {
    let _old = snapshot! { a };
    let mut out = a;
    let mut k = 0;
    #[invariant(k@ <= b@.len() && out@.len() == _old@.len() + k@)]
    #[invariant(forall<i> 0 <= i && i < _old@.len() ==> out[i] == _old[i])]
    #[invariant(forall<i> 0 <= i && i < k@ ==> out[_old@.len() + i] == b[i])]
    while k < b.len() {
        out.push(b[k]);
        k += 1;
    }
    proof_assert! { forall<i> 0 <= i && i < b@.len() ==> among(out@, b[i]) };
    out
}

/// The assertions of the extended problem of a Result (P5.1.4): those of the
/// local print, the Partition_Assumptions of its Partition (none for a
/// Result of a whole Goal_Version), and the Lemma texts and recomputed
/// instances of its import list. Its declarations are those of the local
/// print.
#[ensures(match result {
    Ok(s) => forall<x> among(s@, x)
        == (asserted(local@, x) || asserted(assumed@, x) || text_of(pool@, imports@, x)),
    Err(id) => missing(pool@, id) && among(imports@, id),
})]
pub fn extended_problem(
    local: &[Assertion],
    assumed: &[Assertion],
    imports: &[u64],
    pool: &[Element],
) -> Result<Vec<u64>, u64> {
    match texts(imports, pool) {
        Ok(texts) => {
            let out = with_assertions(Vec::new(), local, None);
            let out = with_assertions(out, assumed, None);
            Ok(both(out, &texts))
        }
        Err(id) => Err(id),
    }
}

/// The problem whose refutation is a Lemma proof: the assertions, and the
/// formula whose negation it also asserts. Its declarations are those of the
/// local print.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct LemmaProblem {
    pub assertions: Vec<u64>,
    pub negated: u64,
}

/// The Lemma problem of `lemma` (P5.1.9), or an identifier that the pool
/// lacks: the assertions of the local print and the Partition_Assumptions
/// that its Dependency_Set names, the texts of its used Lemmas, the
/// recomputed instances of its used hints, and its negation.
#[ensures(match result {
    Ok(p) => exists<l> stands_for(pool@, lemma, l) && p.negated == pool[l].text
        && forall<x> among(p.assertions@, x) == (named(local@, pool[l].deps@, x)
            || named(assumed@, pool[l].deps@, x) || text_of(pool@, pool[l].used@, x)),
    Err(id) => missing(pool@, id) && (id == lemma
        || exists<l> stands_for(pool@, lemma, l) && among(pool[l].used@, id)),
})]
pub fn lemma_problem(
    local: &[Assertion],
    assumed: &[Assertion],
    pool: &[Element],
    lemma: u64,
) -> Result<LemmaProblem, u64> {
    let l = match resolve(pool, lemma) {
        Some(l) => l,
        None => return Err(lemma),
    };
    match texts(&pool[l].used, pool) {
        Ok(used) => {
            let out = with_assertions(Vec::new(), local, Some(&pool[l].deps));
            let out = with_assertions(out, assumed, Some(&pool[l].deps));
            Ok(LemmaProblem { assertions: both(out, &used), negated: pool[l].text })
        }
        Err(id) => Err(id),
    }
}

// ---- The leaf Results of a partitioned Goal ----------------------------------

/// The recorded Partition tree, as far as it decides which Results count.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Tree {
    pub driver: Hash,
    pub pipeline: Hash,
}

/// An accepted Result for a leaf Partition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct LeafResult {
    /// Its number in the order of acceptance.
    pub result: u64,
    pub accepted: Time,
    /// It reports a proof.
    pub proof: bool,
    pub driver: Hash,
    pub pipeline: Hash,
}

/// The Result counts for its leaf: it reports a proof, made with the Driver
/// and the Transformation_Pipeline of the tree.
#[logic(open)]
pub fn eligible(tree: Tree, r: LeafResult) -> bool {
    pearlite! { r.proof && r.driver == tree.driver && r.pipeline == tree.pipeline }
}

/// The leaf-Result set after `r` was accepted for the leaf number `leaf`
/// (criterion 10, P5.1.11): one place for each leaf of the tree, which keeps
/// the first eligible Result.
#[ensures(result@.len() == set@.len())]
#[ensures(forall<i> 0 <= i && i < set@.len() && i != leaf@ ==> result[i] == set[i])]
#[ensures(leaf@ < set@.len() ==> result[leaf@] == match set[leaf@] {
    Some(first) => Some(first),
    None => if eligible(tree, r) { Some(r) } else { None },
})]
pub fn leaf_select(tree: Tree, set: Vec<Option<LeafResult>>, leaf: usize, r: LeafResult) -> Vec<Option<LeafResult>> {
    let mut set = set;
    if leaf < set.len() {
        match set[leaf] {
            Some(_) => {}
            None => {
                if r.proof && same_hash(r.driver, tree.driver) && same_hash(r.pipeline, tree.pipeline) {
                    set[leaf] = Some(r);
                }
            }
        }
    }
    set
}

// ---- The deadlines -----------------------------------------------------------

/// The certification start of a Result (P5.1.5): its acceptance, or the
/// deadline of its Race if that is earlier. `race` is `None` for a Result
/// that is of no Race; `accepted` is the read of the entry for a
/// Result_Cache entry.
#[ensures(result@ <= accepted@)]
#[ensures(match race {
    Some(deadline) => result@ <= deadline@ && (result == accepted || result == deadline),
    None => result == accepted,
})]
pub fn cert_start(accepted: Time, race: Option<Time>) -> Time {
    match race {
        Some(deadline) if deadline < accepted => deadline,
        _ => accepted,
    }
}

/// The certification start of the leaf-Result set of a partitioned Goal: the
/// acceptance that completed it, or the Race deadline if that is earlier or
/// a leaf has no Result.
#[ensures(result@ <= race@)]
#[ensures(result == race || (forall<i> 0 <= i && i < set@.len() ==> match set[i] {
    Some(r) => r.accepted@ <= result@,
    None => false,
}) && (result@ == 0 || exists<i, r: LeafResult> 0 <= i && i < set@.len() && set[i] == Some(r) && r.accepted == result))]
#[ensures((forall<i> 0 <= i && i < set@.len() ==> match set[i] {
    Some(r) => r.accepted@ < race@,
    None => false,
}) && race@ > 0 ==> result@ < race@)]
pub fn leaves_start(set: &[Option<LeafResult>], race: Time) -> Time {
    let mut last: Time = 0;
    let mut k = 0;
    #[invariant(k@ <= set@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> match set[i] { Some(r) => r.accepted@ <= last@, None => false })]
    #[invariant(last@ == 0
        || exists<i, r: LeafResult> 0 <= i && i < k@ && set[i] == Some(r) && r.accepted == last)]
    while k < set.len() {
        match set[k] {
            Some(r) => {
                if r.accepted > last {
                    last = r.accepted;
                }
            }
            None => return race,
        }
        k += 1;
    }
    if last < race {
        last
    } else {
        race
    }
}

/// The two limits of certification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Limits {
    /// `<TBD-14>`: from the certification start to the proof deadline. Zero:
    /// there is no proof deadline, and so no certification deadline.
    pub proof: Time,
    /// `<TBD-15>`: from the proof deadline to the certification deadline.
    /// Zero: there is no certification deadline.
    pub check: Time,
}

/// By when the proofs and the label of a Result are there. The largest time
/// stands for no deadline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Deadlines {
    /// The proof deadline.
    pub proof: Time,
    /// The certification deadline.
    pub label: Time,
}

/// `at + limit`, or the largest time without a limit or where that does not
/// fit.
#[logic(open)]
pub fn after(at: Time, limit: Time) -> Int {
    pearlite! { if limit@ == 0 || at@ + limit@ > u64::MAX@ { u64::MAX@ } else { at@ + limit@ } }
}

#[ensures(result@ == after(at, limit))]
fn later(at: Time, limit: Time) -> Time {
    if limit == 0 || at > u64::MAX - limit {
        u64::MAX
    } else {
        at + limit
    }
}

/// The deadlines of a Result whose certification starts at `start` (P5.1.3):
/// with both limits given the label is there by `start + <TBD-14> +
/// <TBD-15>`.
#[ensures(result.proof@ == after(start, limits.proof))]
#[ensures(result.label@ == after(result.proof, limits.check))]
#[ensures(start@ <= result.proof@ && result.proof@ <= result.label@)]
#[ensures(limits.proof@ > 0 && limits.check@ > 0 ==> result.label@ <= start@ + limits.proof@ + limits.check@)]
pub fn deadlines(start: Time, limits: Limits) -> Deadlines {
    let proof = later(start, limits.proof);
    Deadlines { proof, label: later(proof, limits.check) }
}

/// Whether the Front_End certifies a Result that needs it, at its acceptance
/// at `now` (criteria 1 and 9, P5.1.8). If not, the Result is unchecked at
/// once, and no proof producer and no checker runs for it. `ended`: its Race
/// had ended. `going`: a certification of the same Goal goes on, which the
/// Result joins. Without one, a Result that comes when its proof deadline
/// has passed has no proofs by then (criterion 4).
#[ensures(result == (!ended && now@ <= by.label@ && (going || now@ < by.proof@)))]
pub fn may_certify(ended: bool, going: bool, by: Deadlines, now: Time) -> bool {
    !ended && now <= by.label && (going || now < by.proof)
}

/// Which deadline labels a Result unchecked.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Overdue {
    /// Its proofs are missing at the proof deadline (criterion 4).
    Proof,
    /// It has no label at the certification deadline (criterion 7).
    Label,
}

/// The deadline that has passed for a Result that still awaits its label.
/// `proved`: its proofs were obtained. At the certification deadline the
/// answer is never `None`, so no Result awaits its label after it.
#[ensures(now@ >= by.label@ ==> result != None)]
#[ensures(now@ >= by.proof@ && !proved ==> result != None)]
#[ensures(now@ < by.label@ && (proved || now@ < by.proof@) ==> result == None)]
#[ensures(result == Some(Overdue::Proof) ==> !proved)]
pub fn missed(by: Deadlines, proved: bool, now: Time) -> Option<Overdue> {
    if !proved && now >= by.proof {
        Some(Overdue::Proof)
    } else if now >= by.label {
        Some(Overdue::Label)
    } else {
        None
    }
}
