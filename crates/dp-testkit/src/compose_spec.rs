//! R5.2 restated for the tests, without `compose_plan`: the reason for
//! which a certification obligation has no plan, or the order of its
//! justifications, and what a plan may say. The property tests of
//! `compose_plan` (dp-core) and of the certificate printer (dp-cert)
//! compare the function with this restatement.

use std::collections::BTreeSet;

use dp_core::{
    certification::{Element, Kind},
    compose_plan::{Abort, Plan, Source},
    fragment::{CommandKind, Format},
};
use proptest::prelude::*;

use crate::gen::proofs::Composition;

/// What a reason is without its number.
pub fn reason(a: Abort) -> &'static str {
    match a {
        Abort::MalformedProof => "malformed proof",
        Abort::BannedCommand => "banned command",
        Abort::FormatMismatch => "format mismatch",
        Abort::MissingImport(_) => "missing import",
        Abort::TargetMismatch => "target mismatch",
        Abort::UnmappedSymbol => "unmapped symbol",
        Abort::DependencyCycle => "dependency cycle",
        Abort::MissingProof(_) => "missing proof",
        Abort::LemmaMismatch => "lemma mismatch",
        Abort::ProvenanceMismatch => "provenance mismatch",
        Abort::CompositionTimeout => "composition timeout",
        Abort::IncompleteCover => "incomplete cover",
    }
}

pub fn resolve(c: &Composition, id: u64) -> Option<&Element> {
    c.pool.iter().find(|e| e.id == id)
}

/// The closure of `roots` under the used-Lemma edges, or `None` if the
/// Front_End has no text for a member.
fn closure(c: &Composition, roots: &[u64]) -> Option<BTreeSet<u64>> {
    let mut set: BTreeSet<u64> = BTreeSet::new();
    let mut pending: Vec<u64> = roots.to_vec();
    while let Some(id) = pending.pop() {
        if set.insert(id) {
            let e = resolve(c, id)?;
            if e.kind == Kind::Lemma {
                pending.extend(&e.used);
            }
        }
    }
    Some(set)
}

fn in_fragment(format: Format, k: &dp_core::fragment::Command) -> bool {
    match (format, k.kind) {
        (Format::Cpc, CommandKind::Assume) => k.closed && !k.nested,
        (Format::Cpc, CommandKind::AssumePush) => k.closed,
        (Format::Cpc, CommandKind::Step | CommandKind::StepPop) => k.rule_pinned,
        (Format::Cpc, CommandKind::Other) => false,
    }
}

/// The formulas that a Lemma proof of `e` may assume (criterion 5).
fn allowed(c: &Composition, e: &Element, negation: u64) -> BTreeSet<u64> {
    let mut out: BTreeSet<u64> =
        c.local.iter().chain(&c.assumed).filter(|a| e.deps.contains(&a.name)).map(|a| a.text).collect();
    out.extend(e.used.iter().filter_map(|u| resolve(c, *u)).map(|u| u.text));
    out.insert(negation);
    out
}

/// The order of the justifications (criteria 3 and 4, design step 4): the
/// next is, of those whose used Lemmas and hints all stand already, the
/// first in the import list, and then the one of the least identifier.
fn order(c: &Composition, obligation: &BTreeSet<u64>) -> Option<Vec<u64>> {
    let mut placed: Vec<u64> = Vec::new();
    while placed.len() < obligation.len() {
        let rank = |id: &u64| (c.imports.iter().position(|i| i == id).unwrap_or(c.imports.len()), *id);
        let next = obligation
            .iter()
            .filter(|id| !placed.contains(id))
            .filter(|id| {
                let e = resolve(c, **id).expect("the obligation is resolved");
                e.kind == Kind::Hint || e.used.iter().all(|u| placed.contains(u))
            })
            .min_by_key(|id| rank(id))?;
        placed.push(*next);
    }
    Some(placed)
}

/// The reason for which there is no plan, or the order of its
/// justifications.
pub fn required(c: &Composition) -> Result<Vec<u64>, &'static str> {
    // Step 1, the target proof first.
    for (s, lemma) in std::iter::once((&c.target, false)).chain(c.proofs.iter().map(|p| (&p.proof, true))) {
        if !s.parsed {
            return Err("malformed proof");
        }
        if !s.commands.iter().all(|k| in_fragment(s.format, k)) {
            return Err("banned command");
        }
        if lemma && s.format != c.target.format {
            return Err("format mismatch");
        }
    }
    // R5.1 criterion 5: every import has a text.
    closure(c, &c.imports).ok_or("missing import")?;
    // Step 2.
    let mut extended: BTreeSet<u64> = c.local.iter().chain(&c.assumed).map(|a| a.text).collect();
    extended.extend(c.imports.iter().filter_map(|i| resolve(c, *i)).map(|e| e.text));
    if !c.target.open.iter().all(|f| extended.contains(f)) {
        return Err("target mismatch");
    }
    let matched: Vec<u64> =
        c.imports.iter().copied().filter(|i| c.target.open.contains(&resolve(c, *i).expect("resolved").text)).collect();
    let obligation = closure(c, &matched).ok_or("missing import")?;
    let members: Vec<&Element> = obligation.iter().map(|id| resolve(c, *id).expect("resolved")).collect();
    // Step 3.
    if !members.iter().all(|e| e.names.iter().chain(&e.deps).all(|n| c.declared.contains(n))) {
        return Err("unmapped symbol");
    }
    // Step 4.
    let order = order(c, &obligation).ok_or("dependency cycle")?;
    // Step 5, in the order of the certificate.
    let known: BTreeSet<u64> =
        c.local.iter().chain(&c.assumed).map(|a| a.text).chain(members.iter().map(|e| e.text)).collect();
    for id in &order {
        let e = resolve(c, *id).expect("resolved");
        if e.kind == Kind::Hint {
            continue;
        }
        let proof = c.proofs.iter().find(|p| p.lemma == *id).ok_or("missing proof")?;
        let allowed = allowed(c, e, proof.negation);
        if let Some(f) = proof.proof.open.iter().find(|f| !allowed.contains(f)) {
            return Err(if known.contains(f) { "provenance mismatch" } else { "lemma mismatch" });
        }
    }
    // Step 8.
    if c.at >= c.deadline {
        return Err("composition timeout");
    }
    Ok(order)
}

/// A plan says no more than R5.2 allows (P5.2.2, P5.2.4, P5.2.13).
pub fn check_plan(c: &Composition, plan: &Plan) -> Result<(), TestCaseError> {
    prop_assert_eq!(plan.format, c.target.format);
    prop_assert_eq!(plan.target.len(), c.target.open.len());
    let placed: Vec<u64> = plan.steps.iter().map(|s| s.id).collect();
    let text = |id: &u64| resolve(c, *id).map(|e| e.text);
    for (f, source) in c.target.open.iter().zip(&plan.target) {
        let ok = match source {
            Source::Local => c.local.iter().any(|a| a.text == *f),
            Source::Assumed => c.assumed.iter().any(|a| a.text == *f),
            Source::Earlier(id) => c.imports.contains(id) && placed.contains(id) && text(id) == Some(*f),
            Source::Negation => false,
        };
        prop_assert!(ok, "target: {f} from {source:?}");
    }
    for (at, step) in plan.steps.iter().enumerate() {
        let e = resolve(c, step.id).expect("a justification is of a resolved element");
        prop_assert_eq!(e.kind, step.kind);
        if e.kind == Kind::Hint {
            prop_assert!(step.sources.is_empty());
            continue;
        }
        let proof = &c.proofs[step.proof];
        prop_assert_eq!(proof.lemma, step.id);
        prop_assert_eq!(step.sources.len(), proof.proof.open.len());
        // What a Lemma uses stands before it.
        prop_assert!(e.used.iter().all(|u| placed[..at].contains(u)), "{} before its used", step.id);
        for (f, source) in proof.proof.open.iter().zip(&step.sources) {
            let named = |list: &[dp_core::certification::Assertion]| list.iter().any(|a| a.text == *f && e.deps.contains(&a.name));
            let ok = match source {
                Source::Local => named(&c.local),
                Source::Assumed => named(&c.assumed),
                Source::Earlier(id) => e.used.contains(id) && placed[..at].contains(id) && text(id) == Some(*f),
                Source::Negation => *f == proof.negation,
            };
            prop_assert!(ok, "Lemma {}: {f} from {source:?}", step.id);
        }
    }
    Ok(())
}
