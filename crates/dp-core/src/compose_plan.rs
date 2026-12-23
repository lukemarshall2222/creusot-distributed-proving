//! The composition plan of a Composed_Certificate (R5.2; design C12, steps
//! 1 to 6 and 8).
//!
//! The plan says in which order the Lemmas and Instantiation_Hints of a
//! certification obligation are justified, and where every open assumption
//! of the target proof and of every Lemma proof comes from. The shell prints
//! the certificate from it. Nothing here is trusted: the checker reads the
//! printed certificate against the local print of the Goal.
//!
//! A proof is here as its skeleton: whether it was read, its format, its
//! commands for the supported-fragment check, and the formulas that it
//! assumes. Formulas, Canonical_Names and identifiers are numbers that the
//! shell assigns, one number for each distinct canonical printed form, so
//! that two formulas match (R5.2) exactly when their numbers are equal.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

#[cfg(creusot)]
use crate::certification::{among, asserted, closed, closure_of, has_used, matched, missing, named, stands_for, text_of, within};
#[cfg(creusot)]
use crate::fragment::allowed;
use crate::{
    certification::{contains, import_closure, oblig, resolve, Assertion, Element, Kind},
    fragment::{fragment_ok, Command, Format},
    frontend::Time,
};

// ---- What goes in and what comes out -----------------------------------------

/// A proof that was received for composition, as far as the plan reads it.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Skeleton {
    /// The text is a proof of its format, within the size limit.
    pub parsed: bool,
    pub format: Format,
    /// Its commands, for the supported-fragment check.
    pub commands: Vec<Command>,
    /// The formulas of its `assume` commands.
    pub open: Vec<u64>,
}

/// The Lemma proof of a Lemma: a refutation of its Lemma problem (R5.1).
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct LemmaProof {
    /// The identifier of the Lemma.
    pub lemma: u64,
    /// The negation of the Lemma text, as the Lemma problem asserts it.
    pub negation: u64,
    pub proof: Skeleton,
}

/// Why there is no plan. The Result is unchecked with this reason (P5.2.6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Abort {
    /// A proof is no proof of its format, or is over the size limit.
    MalformedProof,
    /// A proof has a command outside the supported fragment.
    BannedCommand,
    /// A Lemma proof is in another format than the target proof.
    FormatMismatch,
    /// The Front_End has no text for this identifier (R5.1 criterion 5).
    MissingImport(u64),
    /// The target proof assumes a formula outside the extended problem.
    TargetMismatch,
    /// A name of the obligation has no symbol in the local print.
    UnmappedSymbol,
    /// The used-Lemma graph of the obligation has a cycle.
    DependencyCycle,
    /// No Lemma proof was given for this Lemma of the obligation. The
    /// proofs are complete before composition starts (R5.2 criterion 1),
    /// so this is a fault of the caller.
    MissingProof(u64),
    /// A Lemma proof assumes a formula that the Session does not know.
    LemmaMismatch,
    /// A Lemma proof assumes a formula that the Session knows and that the
    /// Lemma's Provenance_Record does not allow it.
    ProvenanceMismatch,
    /// The proof deadline has come.
    CompositionTimeout,
    /// The leaf Partitions with a proof-reporting Result are not exactly
    /// the leaves of the recorded Partition tree (R5.2 criterion 12).
    IncompleteCover,
}

/// Where an open assumption comes from.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Source {
    /// An Assertion of the local print.
    Local,
    /// A Partition_Assumption of the Result's leaf Partition.
    Assumed,
    /// The justification of this Lemma or Instantiation_Hint, which stands
    /// earlier in the certificate.
    Earlier(u64),
    /// The negation of the Lemma itself, which its scope discharges.
    Negation,
}

/// One justification: the scoped sub-proof of a Lemma, or the
/// universal-instantiation step of an Instantiation_Hint.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Step {
    pub id: u64,
    pub kind: Kind,
    /// For a Lemma: which of the given Lemma proofs is its sub-proof.
    pub proof: usize,
    /// For a Lemma: the source of each open assumption of that proof, in
    /// the order of the skeleton.
    pub sources: Vec<Source>,
}

/// The composition plan.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Plan {
    pub format: Format,
    /// The justifications in the order of the certificate. The target proof
    /// follows them.
    pub steps: Vec<Step>,
    /// The source of each open assumption of the target proof.
    pub target: Vec<Source>,
}

// ---- Step 1: the received proofs ----------------------------------------------

/// The proof was read, is in the supported fragment and is of `format`.
#[logic(open)]
pub fn received_ok(format: Format, s: Skeleton) -> bool {
    pearlite! {
        s.parsed && s.format == format
            && forall<i> 0 <= i && i < s.commands@.len() ==> allowed(format, s.commands[i])
    }
}

#[ensures(match result {
    None => received_ok(format, *s),
    Some(a) => (a == Abort::MalformedProof && !s.parsed)
        || (a == Abort::BannedCommand && s.parsed)
        || (a == Abort::FormatMismatch && s.parsed && s.format != format),
})]
fn received_one(s: &Skeleton, format: Format) -> Option<Abort> {
    if !s.parsed {
        return Some(Abort::MalformedProof);
    }
    if !fragment_ok(s.format, &s.commands) {
        return Some(Abort::BannedCommand);
    }
    // The System has one Checkable_Proof_Format, so two proofs that were
    // read are of the same one; the comparison stays for criterion 18.
    let same = match (s.format, format) {
        (Format::Cpc, Format::Cpc) => true,
    };
    if !same {
        return Some(Abort::FormatMismatch);
    }
    None
}

/// The first fault of the received proofs, the target proof first.
#[ensures(match result {
    None => received_ok(target.format, *target)
        && forall<i> 0 <= i && i < proofs@.len() ==> received_ok(target.format, proofs[i].proof),
    Some(a) => match a {
        Abort::MalformedProof => !target.parsed || exists<i> 0 <= i && i < proofs@.len() && !proofs[i].proof.parsed,
        Abort::BannedCommand => true,
        Abort::FormatMismatch => exists<i> 0 <= i && i < proofs@.len() && proofs[i].proof.format != target.format,
        _ => false,
    },
})]
fn received(target: &Skeleton, proofs: &[LemmaProof]) -> Option<Abort> {
    match received_one(target, target.format) {
        Some(a) => return Some(a),
        None => {}
    }
    let mut k = 0;
    #[invariant(k@ <= proofs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> received_ok(target.format, proofs[i].proof))]
    while k < proofs.len() {
        match received_one(&proofs[k].proof, target.format) {
            Some(a) => return Some(a),
            None => {}
        }
        k += 1;
    }
    None
}

// ---- Step 2: the target proof -------------------------------------------------

#[ensures(result == asserted(s@, x))]
fn is_asserted(s: &[Assertion], x: u64) -> bool {
    let mut k = 0;
    #[invariant(k@ <= s@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> s[i].text != x)]
    while k < s.len() {
        if s[k].text == x {
            return true;
        }
        k += 1;
    }
    false
}

#[ensures(result == named(s@, names@, x))]
fn is_named(s: &[Assertion], names: &[u64], x: u64) -> bool {
    let mut k = 0;
    #[invariant(k@ <= s@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !(s[i].text == x && among(names@, s[i].name)))]
    while k < s.len() {
        if s[k].text == x && contains(names, s[k].name) {
            return true;
        }
        k += 1;
    }
    false
}

/// The first of `ids` whose text is `x`.
#[ensures(match result {
    Some(id) => among(ids@, id) && exists<i> stands_for(pool@, id, i) && pool[i].text == x,
    None => !text_of(pool@, ids@, x),
})]
fn with_text(ids: &[u64], pool: &[Element], x: u64) -> Option<u64> {
    let mut k = 0;
    #[invariant(k@ <= ids@.len())]
    #[invariant(forall<j, i> 0 <= j && j < k@ && stands_for(pool@, ids[j], i) ==> pool[i].text != x)]
    while k < ids.len() {
        match resolve(pool, ids[k]) {
            Some(i) => {
                if pool[i].text == x {
                    return Some(ids[k]);
                }
            }
            None => {}
        }
        k += 1;
    }
    None
}

/// `s` is a source of the open assumption `f` of the target proof: `f` is
/// an element of the extended problem (R5.1), and `s` says which.
#[logic(open)]
pub fn target_source(
    pool: Seq<Element>,
    local: Seq<Assertion>,
    assumed: Seq<Assertion>,
    imports: Seq<u64>,
    f: u64,
    s: Source,
) -> bool {
    pearlite! {
        match s {
            Source::Local => asserted(local, f),
            Source::Assumed => asserted(assumed, f),
            Source::Earlier(id) => among(imports, id) && exists<i> stands_for(pool, id, i) && pool[i].text == f,
            Source::Negation => false,
        }
    }
}

/// `f` is outside the extended problem.
#[logic(open)]
pub fn foreign(pool: Seq<Element>, local: Seq<Assertion>, assumed: Seq<Assertion>, imports: Seq<u64>, f: u64) -> bool {
    pearlite! { !asserted(local, f) && !asserted(assumed, f) && !text_of(pool, imports, f) }
}

/// A source for each open assumption of the target proof, or `None` if one
/// matches no element of the extended problem.
#[ensures(match result {
    Some(s) => s@.len() == open@.len()
        && forall<j> 0 <= j && j < open@.len() ==> target_source(pool@, local@, assumed@, imports@, open[j], s[j]),
    None => exists<j> 0 <= j && j < open@.len() && foreign(pool@, local@, assumed@, imports@, open[j]),
})]
fn target_sources(
    open: &[u64],
    local: &[Assertion],
    assumed: &[Assertion],
    imports: &[u64],
    pool: &[Element],
) -> Option<Vec<Source>> {
    let mut out: Vec<Source> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= open@.len() && out@.len() == k@)]
    #[invariant(forall<j> 0 <= j && j < k@ ==> target_source(pool@, local@, assumed@, imports@, open[j], out[j]))]
    while k < open.len() {
        let f = open[k];
        let source = if is_asserted(local, f) {
            Source::Local
        } else if is_asserted(assumed, f) {
            Source::Assumed
        } else {
            match with_text(imports, pool, f) {
                Some(id) => Source::Earlier(id),
                None => return None,
            }
        };
        out.push(source);
        k += 1;
    }
    Some(out)
}

// ---- Step 3: the names --------------------------------------------------------

#[ensures(result == within(a@, b@))]
fn subset(a: &[u64], b: &[u64]) -> bool {
    let mut k = 0;
    #[invariant(k@ <= a@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> among(b@, a[i]))]
    while k < a.len() {
        if !contains(b, a[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// Every name that `pool[i]` uses is declared.
#[logic(open)]
pub fn mapped(pool: Seq<Element>, declared: Seq<u64>, i: Int) -> bool {
    pearlite! { within(pool[i].names@, declared) && within(pool[i].deps@, declared) }
}

/// Whether every name that the elements of `ids` and their Dependency_Sets
/// use is declared in the local print.
#[ensures(result == forall<k, i> 0 <= k && k < ids@.len() && stands_for(pool@, ids[k], i) ==> mapped(pool@, declared@, i))]
fn all_mapped(ids: &[u64], pool: &[Element], declared: &[u64]) -> bool {
    let mut k = 0;
    #[invariant(k@ <= ids@.len())]
    #[invariant(forall<j, i> 0 <= j && j < k@ && stands_for(pool@, ids[j], i) ==> mapped(pool@, declared@, i))]
    while k < ids.len() {
        match resolve(pool, ids[k]) {
            Some(i) => {
                if !(subset(&pool[i].names, declared) && subset(&pool[i].deps, declared)) {
                    return false;
                }
            }
            None => {}
        }
        k += 1;
    }
    true
}

// ---- Step 4: the order --------------------------------------------------------

/// `x` stands before position `k` of `order`.
#[logic(open)]
pub fn before(order: Seq<u64>, k: Int, x: u64) -> bool {
    pearlite! { exists<j> 0 <= j && j < k && order[j] == x }
}

/// Every used Lemma and used hint of a Lemma of `order` stands before it.
#[logic(open)]
pub fn topological(pool: Seq<Element>, order: Seq<u64>) -> bool {
    pearlite! {
        forall<k, i> 0 <= k && k < order.len() && stands_for(pool, order[k], i) && pool[i].kind == Kind::Lemma
            ==> forall<u> 0 <= u && u < pool[i].used@.len() ==> before(order, k, pool[i].used[u])
    }
}

#[logic(open)]
pub fn distinct(s: Seq<u64>) -> bool {
    pearlite! { forall<i, j> 0 <= i && i < j && j < s.len() ==> s[i] != s[j] }
}

/// The justification of `x` can stand next: it is a hint, or a Lemma whose
/// used Lemmas and hints are all placed.
#[logic(open)]
pub fn ready(pool: Seq<Element>, placed: Seq<u64>, x: u64) -> bool {
    pearlite! { exists<i> stands_for(pool, x, i) && (pool[i].kind == Kind::Hint || within(pool[i].used@, placed)) }
}

/// A set that shows a cycle: it is not empty, and each of its members is a
/// Lemma that uses a member of it.
#[logic(open)]
pub fn stuck(pool: Seq<Element>, s: Seq<u64>) -> bool {
    pearlite! {
        s.len() > 0 && forall<k> 0 <= k && k < s.len() ==> exists<i, u> stands_for(pool, s[k], i)
            && pool[i].kind == Kind::Lemma && 0 <= u && u < pool[i].used@.len() && among(s, pool[i].used[u])
    }
}

/// The justification of `x` cannot stand next: the pool has no element for
/// it, or it is a Lemma that uses something that is not placed.
#[logic(open)]
pub fn blocked(pool: Seq<Element>, placed: Seq<u64>, x: u64) -> bool {
    pearlite! {
        missing(pool, x)
            || exists<i> stands_for(pool, x, i) && pool[i].kind == Kind::Lemma && !within(pool[i].used@, placed)
    }
}

#[ensures(result == ready(pool@, placed@, x))]
#[ensures(!result ==> blocked(pool@, placed@, x))]
fn is_ready(pool: &[Element], placed: &[u64], x: u64) -> bool {
    match resolve(pool, x) {
        None => false,
        Some(i) => match pool[i].kind {
            Kind::Hint => true,
            Kind::Lemma => subset(&pool[i].used, placed),
        },
    }
}

/// The place of `x` in the import list, or the length of the list.
#[ensures(result@ <= imports@.len())]
fn position(imports: &[u64], x: u64) -> usize {
    let mut k = 0;
    #[invariant(k@ <= imports@.len())]
    while k < imports.len() {
        if imports[k] == x {
            return k;
        }
        k += 1;
    }
    k
}

/// The member of `todo` whose justification stands next: of those that are
/// ready, the first in the import list, and among those outside the list
/// (or at one place of it) the one with the least identifier.
#[ensures(match result {
    Some(x) => among(todo@, x) && ready(pool@, placed@, x),
    None => forall<k> 0 <= k && k < todo@.len() ==> blocked(pool@, placed@, todo[k]),
})]
fn pick(todo: &[u64], placed: &[u64], imports: &[u64], pool: &[Element]) -> Option<u64> {
    let mut found = false;
    let mut rank: usize = 0;
    let mut best: u64 = 0;
    let mut k = 0;
    #[invariant(k@ <= todo@.len())]
    #[invariant(found ==> among(todo@, best) && ready(pool@, placed@, best))]
    #[invariant(!found ==> forall<j> 0 <= j && j < k@ ==> blocked(pool@, placed@, todo[j]))]
    while k < todo.len() {
        let x = todo[k];
        if is_ready(pool, placed, x) {
            let at = position(imports, x);
            if !found || at < rank || (at == rank && x < best) {
                found = true;
                rank = at;
                best = x;
            }
        }
        k += 1;
    }
    if found {
        Some(best)
    } else {
        None
    }
}

/// `s` without `x`.
#[ensures(forall<y> among(result@, y) == (among(s@, y) && y != x))]
fn without(s: &[u64], x: u64) -> Vec<u64> {
    let mut out: Vec<u64> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= s@.len())]
    #[invariant(forall<i> 0 <= i && i < out@.len() ==> among(s@, out[i]) && out[i] != x)]
    #[invariant(forall<i> 0 <= i && i < k@ && s[i] != x ==> among(out@, s[i]))]
    while k < s.len() {
        if s[k] != x {
            let _before = snapshot! { out };
            out.push(s[k]);
            proof_assert! { out[_before@.len()] == s[k@] };
            proof_assert! { forall<i> 0 <= i && i < _before@.len() ==> out[i] == _before[i] };
            proof_assert! { forall<y> among(_before@, y) ==> among(out@, y) };
        }
        k += 1;
    }
    out
}

/// The order of the justifications of `ob` (R5.2 criteria 3 and 4): each
/// Lemma after what it uses. `Err`: members that show a cycle.
#[requires(forall<i> 0 <= i && i < ob@.len() ==> !missing(pool@, ob[i]))]
#[requires(closed(pool@, ob@))]
#[ensures(match result {
    Ok(order) => (forall<x> among(order@, x) == among(ob@, x)) && distinct(order@) && topological(pool@, order@),
    Err(s) => within(s@, ob@) && stuck(pool@, s@),
})]
fn arrange(ob: &[u64], imports: &[u64], pool: &[Element]) -> Result<Vec<u64>, Vec<u64>> {
    let mut order: Vec<u64> = Vec::new();
    // What is still to place: at first all of it.
    let mut todo: Vec<u64> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= ob@.len())]
    #[invariant(forall<i> 0 <= i && i < todo@.len() ==> among(ob@, todo[i]))]
    #[invariant(forall<i> 0 <= i && i < k@ ==> among(todo@, ob[i]))]
    while k < ob.len() {
        let _before = snapshot! { todo };
        todo.push(ob[k]);
        proof_assert! { todo[_before@.len()] == ob[k@] };
        proof_assert! { forall<i> 0 <= i && i < _before@.len() ==> todo[i] == _before[i] };
        proof_assert! { forall<y> among(_before@, y) ==> among(todo@, y) };
        k += 1;
    }
    proof_assert! { forall<x> among(ob@, x) ==> among(todo@, x) };
    proof_assert! { forall<x> among(todo@, x) ==> among(ob@, x) };
    proof_assert! { forall<x> !among(order@, x) };
    #[invariant(forall<x> among(ob@, x) == (among(order@, x) || among(todo@, x)))]
    #[invariant(forall<i> 0 <= i && i < order@.len() ==> !among(todo@, order[i]))]
    #[invariant(distinct(order@))]
    #[invariant(topological(pool@, order@))]
    while todo.len() > 0 {
        match pick(&todo, &order, imports, pool) {
            None => {
                proof_assert! { forall<k> 0 <= k && k < todo@.len() ==> among(ob@, todo[k]) };
                proof_assert! { forall<k> 0 <= k && k < todo@.len() ==> exists<i> stands_for(pool@, todo[k], i)
                    && pool[i].kind == Kind::Lemma && !within(pool[i].used@, order@) };
                proof_assert! { forall<i> 0 <= i && i < pool@.len() && among(ob@, pool[i].id)
                    && stands_for(pool@, pool[i].id, i) ==> has_used(pool@, ob@, i) };
                proof_assert! { forall<k, i> 0 <= k && k < todo@.len() && stands_for(pool@, todo[k], i)
                    ==> 0 <= i && i < pool@.len() && pool[i].id == todo[k] && among(ob@, pool[i].id) };
                proof_assert! { forall<k, i> 0 <= k && k < todo@.len() && stands_for(pool@, todo[k], i)
                    ==> has_used(pool@, ob@, i) };
                proof_assert! { forall<k, i> 0 <= k && k < todo@.len() && stands_for(pool@, todo[k], i)
                    && pool[i].kind == Kind::Lemma ==> forall<u> 0 <= u && u < pool[i].used@.len() ==> among(ob@, pool[i].used[u]) };
                proof_assert! { forall<k> 0 <= k && k < todo@.len() ==> exists<i, u> stands_for(pool@, todo[k], i)
                    && pool[i].kind == Kind::Lemma && 0 <= u && u < pool[i].used@.len()
                    && !among(order@, pool[i].used[u]) && among(ob@, pool[i].used[u]) };
                proof_assert! { forall<k> 0 <= k && k < todo@.len() ==> exists<i, u> stands_for(pool@, todo[k], i)
                    && pool[i].kind == Kind::Lemma && 0 <= u && u < pool[i].used@.len()
                    && among(todo@, pool[i].used[u]) };
                proof_assert! { within(todo@, ob@) };
                proof_assert! { stuck(pool@, todo@) };
                return Err(todo);
            }
            Some(x) => {
                let _order = snapshot! { order };
                proof_assert! { exists<j> 0 <= j && j < todo@.len() && todo[j] == x };
                proof_assert! { forall<i> 0 <= i && i < order@.len() ==> order[i] != x };
                proof_assert! { !among(order@, x) };
                order.push(x);
                proof_assert! { order[_order@.len()] == x };
                proof_assert! { forall<i> 0 <= i && i < _order@.len() ==> order[i] == _order[i] };
                proof_assert! { forall<y> among(order@, y) == (among(_order@, y) || y == x) };
                proof_assert! { forall<k, y> 0 <= k && k <= _order@.len() && before(_order@, k, y) ==> before(order@, k, y) };
                proof_assert! { forall<y> among(_order@, y) ==> before(order@, _order@.len(), y) };
                todo = without(&todo, x);
            }
        }
    }
    proof_assert! { forall<x> !among(todo@, x) };
    proof_assert! { forall<x> among(order@, x) == among(ob@, x) };
    Ok(order)
}

// ---- Steps 5 and 6: the justifications ------------------------------------------

/// `s` is a source of the open assumption `f` of the Lemma proof of
/// `pool[l]` that the open-assumption rule allows (R5.2 criterion 5). That
/// a used Lemma or hint stands earlier is what the order gives.
#[logic(open)]
pub fn lemma_source(
    pool: Seq<Element>,
    local: Seq<Assertion>,
    assumed: Seq<Assertion>,
    l: Int,
    negation: u64,
    f: u64,
    s: Source,
) -> bool {
    pearlite! {
        match s {
            Source::Local => named(local, pool[l].deps@, f),
            Source::Assumed => named(assumed, pool[l].deps@, f),
            Source::Earlier(id) => among(pool[l].used@, id) && exists<i> stands_for(pool, id, i) && pool[i].text == f,
            Source::Negation => f == negation,
        }
    }
}

/// A source for each open assumption of the Lemma proof of `pool[l]`.
/// `known`: the identifiers of the obligation. A formula without a source
/// is a provenance mismatch if the Session knows it (an Assertion, a
/// Partition_Assumption, or the text of a member of the obligation), and a
/// lemma mismatch if not.
#[requires(l@ < pool@.len())]
#[ensures(match result {
    Ok(s) => s@.len() == open@.len()
        && forall<j> 0 <= j && j < open@.len() ==> lemma_source(pool@, local@, assumed@, l@, negation, open[j], s[j]),
    Err(a) => a == Abort::ProvenanceMismatch || a == Abort::LemmaMismatch,
})]
fn lemma_sources(
    open: &[u64],
    negation: u64,
    local: &[Assertion],
    assumed: &[Assertion],
    pool: &[Element],
    l: usize,
    known: &[u64],
) -> Result<Vec<Source>, Abort> {
    let mut out: Vec<Source> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= open@.len() && out@.len() == k@)]
    #[invariant(forall<j> 0 <= j && j < k@ ==> lemma_source(pool@, local@, assumed@, l@, negation, open[j], out[j]))]
    while k < open.len() {
        let f = open[k];
        let source = if is_named(local, &pool[l].deps, f) {
            Source::Local
        } else if is_named(assumed, &pool[l].deps, f) {
            Source::Assumed
        } else {
            match with_text(&pool[l].used, pool, f) {
                Some(id) => Source::Earlier(id),
                None => {
                    if f == negation {
                        Source::Negation
                    } else if is_asserted(local, f) || is_asserted(assumed, f) {
                        return Err(Abort::ProvenanceMismatch);
                    } else {
                        match with_text(known, pool, f) {
                            Some(_) => return Err(Abort::ProvenanceMismatch),
                            None => return Err(Abort::LemmaMismatch),
                        }
                    }
                }
            }
        };
        out.push(source);
        k += 1;
    }
    Ok(out)
}

/// The first of the proofs that is for the Lemma `id`.
#[ensures(match result {
    Some(p) => p@ < proofs@.len() && proofs[p@].lemma == id,
    None => forall<i> 0 <= i && i < proofs@.len() ==> proofs[i].lemma != id,
})]
fn proof_of(proofs: &[LemmaProof], id: u64) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= proofs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> proofs[i].lemma != id)]
    while k < proofs.len() {
        if proofs[k].lemma == id {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// The justification `s` is one of the element that its identifier stands
/// for, and for a Lemma its sources are allowed (P5.2.2).
#[logic(open)]
pub fn justified(
    pool: Seq<Element>,
    local: Seq<Assertion>,
    assumed: Seq<Assertion>,
    proofs: Seq<LemmaProof>,
    s: Step,
) -> bool {
    pearlite! {
        exists<i> stands_for(pool, s.id, i) && pool[i].kind == s.kind
            && (s.kind == Kind::Lemma ==> s.proof@ < proofs.len() && proofs[s.proof@].lemma == s.id
                && s.sources@.len() == proofs[s.proof@].proof.open@.len()
                && forall<j> 0 <= j && j < s.sources@.len() ==> lemma_source(pool, local, assumed, i,
                    proofs[s.proof@].negation, proofs[s.proof@].proof.open[j], s.sources[j]))
    }
}

/// The justifications in the given order.
#[ensures(match result {
    Ok(steps) => steps@.len() == order@.len() && forall<k> 0 <= k && k < order@.len() ==> steps[k].id == order[k]
        && justified(pool@, local@, assumed@, proofs@, steps[k]),
    Err(a) => match a {
        Abort::MissingImport(id) => missing(pool@, id),
        Abort::MissingProof(id) => forall<i> 0 <= i && i < proofs@.len() ==> proofs[i].lemma != id,
        Abort::ProvenanceMismatch => true,
        Abort::LemmaMismatch => true,
        _ => false,
    },
})]
fn justify(
    order: &[u64],
    pool: &[Element],
    proofs: &[LemmaProof],
    local: &[Assertion],
    assumed: &[Assertion],
) -> Result<Vec<Step>, Abort> {
    let mut steps: Vec<Step> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= order@.len() && steps@.len() == k@)]
    #[invariant(forall<j> 0 <= j && j < k@ ==> steps[j].id == order[j]
        && justified(pool@, local@, assumed@, proofs@, steps[j]))]
    while k < order.len() {
        let id = order[k];
        let i = match resolve(pool, id) {
            Some(i) => i,
            None => return Err(Abort::MissingImport(id)),
        };
        let step = match pool[i].kind {
            Kind::Hint => Step { id, kind: Kind::Hint, proof: 0, sources: Vec::new() },
            Kind::Lemma => {
                let p = match proof_of(proofs, id) {
                    Some(p) => p,
                    None => return Err(Abort::MissingProof(id)),
                };
                match lemma_sources(&proofs[p].proof.open, proofs[p].negation, local, assumed, pool, i, order) {
                    Ok(sources) => Step { id, kind: Kind::Lemma, proof: p, sources },
                    Err(a) => return Err(a),
                }
            }
        };
        proof_assert! { justified(pool@, local@, assumed@, proofs@, step) };
        steps.push(step);
        k += 1;
    }
    Ok(steps)
}

// ---- The plan -------------------------------------------------------------------

/// The plan has a justification for `x`.
#[logic(open)]
pub fn placed(steps: Seq<Step>, x: u64) -> bool {
    pearlite! { exists<k> 0 <= k && k < steps.len() && steps[k].id == x }
}

/// `plan` is a composition plan for the target proof and the Lemma proofs
/// (P5.2.2 to P5.2.4, P5.2.12 to P5.2.14):
///
/// - every received proof was read, is in the supported fragment and is of
///   the plan's format;
/// - every open assumption of the target proof is an element of the
///   extended problem;
/// - the justifications are those of `oblig(r)`, each once;
/// - every name that they use is declared in the local print;
/// - each is the scoped sub-proof of a Lemma, whose open assumptions the
///   open-assumption rule allows, or the instantiation step of a hint;
/// - every used Lemma and hint of a Lemma is justified before it.
#[logic(open)]
pub fn planned(
    plan: Plan,
    target: Skeleton,
    proofs: Seq<LemmaProof>,
    imports: Seq<u64>,
    pool: Seq<Element>,
    local: Seq<Assertion>,
    assumed: Seq<Assertion>,
    declared: Seq<u64>,
) -> bool {
    pearlite! {
        plan.format == target.format && received_ok(plan.format, target)
        && (forall<i> 0 <= i && i < proofs.len() ==> received_ok(plan.format, proofs[i].proof))
        && plan.target@.len() == target.open@.len()
        && (forall<j> 0 <= j && j < target.open@.len()
            ==> target_source(pool, local, assumed, imports, target.open[j], plan.target[j]))
        && (exists<m: Seq<u64>, ob: Seq<u64>> matched(pool, imports, target.open@, m) && closure_of(pool, m, ob)
            && forall<x> placed(plan.steps@, x) == among(ob, x))
        && (forall<j, k> 0 <= j && j < k && k < plan.steps@.len() ==> plan.steps[j].id != plan.steps[k].id)
        && (forall<k> 0 <= k && k < plan.steps@.len() ==> justified(pool, local, assumed, proofs, plan.steps[k]))
        && (forall<k, i> 0 <= k && k < plan.steps@.len() && stands_for(pool, plan.steps[k].id, i)
            ==> mapped(pool, declared, i))
        && (forall<k, i> 0 <= k && k < plan.steps@.len() && stands_for(pool, plan.steps[k].id, i)
            && pool[i].kind == Kind::Lemma ==> forall<u> 0 <= u && u < pool[i].used@.len()
                ==> exists<j> 0 <= j && j < k && plan.steps[j].id == pool[i].used[u])
    }
}

/// The composition plan of a Result (design C12), or why there is none.
///
/// `target` and `proofs` are the received proofs; `imports` is the import
/// list of the Result and `pool` what the Front_End resolved; `local` are
/// the Assertions of the local print and `assumed` the Partition_Assumptions
/// of the Result's Partition; `declared` are the Canonical_Names that the
/// local print declares; `at` is the time and `deadline` the proof deadline
/// of the Result.
///
/// The faults are looked for in the order of the design's steps, and the
/// first one found is the reason.
#[ensures(match result {
    Ok(plan) => planned(plan, *target, proofs@, imports@, pool@, local@, assumed@, declared@) && at@ < deadline@,
    Err(a) => match a {
        Abort::MalformedProof => !target.parsed || exists<i> 0 <= i && i < proofs@.len() && !proofs[i].proof.parsed,
        Abort::BannedCommand => true,
        Abort::FormatMismatch => exists<i> 0 <= i && i < proofs@.len() && proofs[i].proof.format != target.format,
        Abort::MissingImport(id) => missing(pool@, id),
        Abort::TargetMismatch => exists<j> 0 <= j && j < target.open@.len()
            && foreign(pool@, local@, assumed@, imports@, target.open[j]),
        Abort::UnmappedSymbol => exists<i> 0 <= i && i < pool@.len() && !mapped(pool@, declared@, i),
        Abort::DependencyCycle => exists<s: Seq<u64>> stuck(pool@, s),
        Abort::MissingProof(id) => forall<i> 0 <= i && i < proofs@.len() ==> proofs[i].lemma != id,
        Abort::LemmaMismatch => true,
        Abort::ProvenanceMismatch => true,
        Abort::CompositionTimeout => at@ >= deadline@,
        // Of `cover_plan` only.
        Abort::IncompleteCover => false,
    },
})]
pub fn compose_plan(
    target: &Skeleton,
    proofs: &[LemmaProof],
    imports: &[u64],
    pool: &[Element],
    local: &[Assertion],
    assumed: &[Assertion],
    declared: &[u64],
    at: Time,
    deadline: Time,
) -> Result<Plan, Abort> {
    match received(target, proofs) {
        Some(a) => return Err(a),
        None => {}
    }
    match import_closure(imports, pool) {
        Err(id) => return Err(Abort::MissingImport(id)),
        Ok(_) => {}
    }
    let sources = match target_sources(&target.open, local, assumed, imports, pool) {
        Some(sources) => sources,
        None => return Err(Abort::TargetMismatch),
    };
    let ob = match oblig(imports, pool, &target.open) {
        Ok(ob) => ob,
        Err(id) => return Err(Abort::MissingImport(id)),
    };
    if !all_mapped(&ob, pool, declared) {
        return Err(Abort::UnmappedSymbol);
    }
    let order = match arrange(&ob, imports, pool) {
        Ok(order) => order,
        Err(_) => return Err(Abort::DependencyCycle),
    };
    let steps = match justify(&order, pool, proofs, local, assumed) {
        Ok(steps) => steps,
        Err(a) => return Err(a),
    };
    if at >= deadline {
        return Err(Abort::CompositionTimeout);
    }
    proof_assert! { forall<x> placed(steps@, x) == among(order@, x) };
    Ok(Plan { format: target.format, steps, target: sources })
}

// ---- Step 7: the cover of a partitioned Goal_Version (R5.2 criterion 12) ------

/// The leaf Partitions with a proof-reporting Result, `proved`, are exactly
/// the leaves of the recorded Partition tree, `leaves`.
#[logic(open)]
pub fn exact_cover(leaves: Seq<u64>, proved: Seq<u64>) -> bool {
    pearlite! {
        (forall<i> 0 <= i && i < leaves.len() ==> among(proved, leaves[i]))
        && (forall<i> 0 <= i && i < proved.len() ==> among(leaves, proved[i]))
    }
}

#[ensures(result == among(s@, x))]
fn is_among(s: &[u64], x: u64) -> bool {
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

#[ensures(result == forall<i> 0 <= i && i < a@.len() ==> among(b@, a[i]))]
fn all_among(a: &[u64], b: &[u64]) -> bool {
    let mut k = 0;
    #[invariant(k@ <= a@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> among(b@, a[i]))]
    while k < a.len() {
        if !is_among(b, a[k]) {
            return false;
        }
        k += 1;
    }
    true
}

/// Step 7 of the composition plan, where partitioning is enabled (R5.2
/// criterion 12, P3.5.2): composition for a partitioned Goal_Version goes
/// on only if a proof-reporting Result was accepted for every leaf of the
/// recorded Partition tree, and for no Partition that the tree does not
/// have. Otherwise it aborts with the reason incomplete cover, and the
/// Results of the leaf-Result set are unchecked.
///
/// The plan of each leaf is `compose_plan` of that leaf's Result, with the
/// Partition_Assumptions of the leaf as `assumed`: an open assumption that
/// is one of them has the source `Source::Assumed`, which the printer
/// discharges in the scope of that leaf, where the sub-proofs of the
/// leaf's Lemmas stand too (criteria 10 and 21).
#[ensures((result == None) == exact_cover(leaves@, proved@))]
#[ensures(result == None || result == Some(Abort::IncompleteCover))]
pub fn cover_plan(leaves: &[u64], proved: &[u64]) -> Option<Abort> {
    if all_among(leaves, proved) && all_among(proved, leaves) {
        None
    } else {
        Some(Abort::IncompleteCover)
    }
}
