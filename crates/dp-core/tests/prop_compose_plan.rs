// Feature: creusot-distributed-proving, Property 24: Composed certificates follow the plan and derive false from B's Assertions
// P-ID: P5.2.2, P5.2.3, P5.2.4, P5.2.11, P5.2.12, P5.2.13, P5.2.14

//! `compose_plan` against the restatement of R5.2 in
//! `dp_testkit::compose_spec`, over the generated certification
//! obligations: the same reason, or a plan in the required order whose
//! every source is one that the requirement allows. The certificates that
//! are printed from the plans are tested in
//! `crates/dp-cert/tests/prop_compose.rs`; this file is what the tests of
//! dp-core themselves say of the function (R7.13: its mutants are judged
//! by them).

use std::collections::BTreeMap;

use dp_core::{
    certification::{Assertion, Element, Kind},
    compose_plan::{compose_plan, Abort, LemmaProof, Plan, Skeleton, Source, Step},
    fragment::{Command, CommandKind, Format},
};
use dp_testkit::{
    compose_spec::{check_plan, reason, required},
    gen::proofs::{arb_composition, compositions, Composition},
};
use proptest::prelude::*;

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_compose_plan", 4000))]

    // Feature: creusot-distributed-proving, Property 24: Composed certificates follow the plan and derive false from B's Assertions
    #[test]
    fn the_plan_is_what_r5_2_requires(c in arb_composition()) {
        match (c.plan(), required(&c)) {
            (Err(a), Err(wanted)) => prop_assert_eq!(reason(a), wanted),
            (Ok(plan), Ok(order)) => {
                prop_assert_eq!(plan.steps.iter().map(|s| s.id).collect::<Vec<_>>(), order);
                check_plan(&c, &plan)?;
            }
            (got, wanted) => prop_assert!(false, "{got:?}, and R5.2 asks for {wanted:?}"),
        }
    }
}

/// The same over a fixed list of obligations, in which every reason and
/// every kind of plan comes up: a run does not depend on what the random
/// cases of the day happen to be.
#[test]
fn every_reason_and_every_kind_of_plan_on_a_fixed_list() {
    let mut seen: BTreeMap<&'static str, usize> = BTreeMap::new();
    for c in compositions(8000) {
        match (c.plan(), required(&c)) {
            (Err(a), Err(wanted)) => {
                assert_eq!(reason(a), wanted, "{c:?}");
                *seen.entry(wanted).or_default() += 1;
            }
            (Ok(plan), Ok(order)) => {
                assert_eq!(plan.steps.iter().map(|s| s.id).collect::<Vec<_>>(), order, "{c:?}");
                check_plan(&c, &plan).unwrap_or_else(|e| panic!("{e}: {c:?}"));
                *seen.entry("plan").or_default() += 1;
            }
            (got, wanted) => panic!("{got:?}, and R5.2 asks for {wanted:?}: {c:?}"),
        }
    }
    // A format mismatch has no case: the System has one proof format.
    for wanted in [
        "plan",
        "malformed proof",
        "banned command",
        "missing import",
        "target mismatch",
        "unmapped symbol",
        "dependency cycle",
        "missing proof",
        "lemma mismatch",
        "provenance mismatch",
        "composition timeout",
    ] {
        assert!(seen.get(wanted).copied().unwrap_or(0) >= 10, "{wanted}: {seen:?}");
    }
}

fn skeleton(open: &[u64]) -> Skeleton {
    Skeleton {
        parsed: true,
        format: Format::Cpc,
        commands: vec![Command { kind: CommandKind::Step, rule_pinned: true, closed: false, nested: false }],
        open: open.to_vec(),
    }
}

fn lemma(id: u64, deps: &[u64], used: &[u64]) -> Element {
    Element { id, kind: Kind::Lemma, text: 100 + id, deps: deps.to_vec(), used: used.to_vec(), names: vec![] }
}

fn hint(id: u64, used: &[u64]) -> Element {
    Element { id, kind: Kind::Hint, text: 100 + id, deps: vec![1], used: used.to_vec(), names: vec![] }
}

/// An obligation with the Assertions 1 (text 11) and 2 (text 12) and the
/// Partition_Assumption 3 (text 13); the text of an element is 100 more
/// than its identifier and its negation 200 more.
fn obligation(target: &[u64], proofs: &[(u64, &[u64])], imports: &[u64], pool: Vec<Element>) -> Composition {
    Composition {
        target: skeleton(target),
        proofs: proofs.iter().map(|(id, open)| LemmaProof { lemma: *id, negation: 200 + id, proof: skeleton(open) }).collect(),
        imports: imports.to_vec(),
        pool,
        local: vec![Assertion { name: 1, text: 11 }, Assertion { name: 2, text: 12 }],
        assumed: vec![Assertion { name: 3, text: 13 }],
        declared: vec![1, 2, 3],
        at: 0,
        deadline: 1,
    }
}

fn ids(plan: &Plan) -> Vec<u64> {
    plan.steps.iter().map(|s| s.id).collect()
}

/// The plan itself, whole, for one obligation with everything in it.
#[test]
fn a_plan_by_hand() {
    // Lemma 5 uses Lemma 6 and the hint 4; the hint's own used Lemma 9 is
    // no part of the obligation. The import 8 is not assumed by the
    // target, and so it is not justified.
    let c = obligation(
        &[11, 105, 13, 104],
        &[(6, &[12]), (5, &[205, 106, 104, 11, 13]), (8, &[11])],
        &[8, 5, 4],
        vec![lemma(5, &[1, 3], &[6, 4]), lemma(6, &[2], &[]), hint(4, &[9]), lemma(8, &[1], &[]), lemma(9, &[1], &[])],
    );
    assert_eq!(
        c.plan(),
        Ok(Plan {
            format: Format::Cpc,
            steps: vec![
                Step { id: 4, kind: Kind::Hint, proof: 0, sources: vec![] },
                Step { id: 6, kind: Kind::Lemma, proof: 0, sources: vec![Source::Local] },
                Step {
                    id: 5,
                    kind: Kind::Lemma,
                    proof: 1,
                    sources: vec![Source::Negation, Source::Earlier(6), Source::Earlier(4), Source::Local, Source::Assumed],
                },
            ],
            target: vec![Source::Local, Source::Earlier(5), Source::Assumed, Source::Earlier(4)],
        })
    );
}

/// Each reason by hand, at the edge where it begins.
#[test]
fn each_reason_by_hand() {
    let base = || obligation(&[11, 105], &[(5, &[205, 11])], &[5], vec![lemma(5, &[1], &[])]);
    assert_eq!(ids(&base().plan().unwrap()), [5]);
    let with = |change: &dyn Fn(&mut Composition)| {
        let mut c = base();
        change(&mut c);
        c.plan()
    };
    let banned = Command { kind: CommandKind::Other, rule_pinned: true, closed: true, nested: false };
    // An assumption of a formula with a free variable, and an `assume`
    // inside a scope: each is outside the fragment as well.
    let open = Command { kind: CommandKind::AssumePush, rule_pinned: false, closed: false, nested: false };
    let inside = Command { kind: CommandKind::Assume, rule_pinned: false, closed: true, nested: true };
    for unsound in [open, inside] {
        assert_eq!(with(&|c| c.target.commands.push(unsound)), Err(Abort::BannedCommand));
        assert_eq!(with(&|c| c.proofs[0].proof.commands.push(unsound)), Err(Abort::BannedCommand));
    }
    // Step 1: the target proof and every Lemma proof, used or not.
    assert_eq!(with(&|c| c.target.parsed = false), Err(Abort::MalformedProof));
    assert_eq!(with(&|c| c.proofs[0].proof.parsed = false), Err(Abort::MalformedProof));
    assert_eq!(with(&|c| c.target.commands.push(banned)), Err(Abort::BannedCommand));
    assert_eq!(with(&|c| c.proofs[0].proof.commands.push(banned)), Err(Abort::BannedCommand));
    // The System has one Checkable_Proof_Format: no two proofs that were
    // read differ in it, and the plan is in it.
    assert_eq!(with(&|_| {}).map(|p| p.format), Ok(Format::Cpc));
    // The unread proof is named before the banned command of another.
    assert_eq!(
        with(&|c| {
            c.target.commands.push(banned);
            c.proofs[0].proof.parsed = false;
        }),
        Err(Abort::BannedCommand)
    );
    // An import without a text, also one that the target does not assume
    // and one behind a used edge.
    assert_eq!(with(&|c| c.imports.push(7)), Err(Abort::MissingImport(7)));
    assert_eq!(with(&|c| c.pool[0].used = vec![7]), Err(Abort::MissingImport(7)));
    // Step 2: the target assumes what nothing has; the negation of a
    // Lemma is nothing that a target may assume.
    assert_eq!(with(&|c| c.target.open.push(999)), Err(Abort::TargetMismatch));
    assert_eq!(with(&|c| c.target.open.push(205)), Err(Abort::TargetMismatch));
    // A Lemma that is in the pool and not imported is no source.
    assert_eq!(
        with(&|c| {
            c.pool.push(lemma(6, &[1], &[]));
            c.target.open.push(106);
        }),
        Err(Abort::TargetMismatch)
    );
    // Step 3: a name of a formula or of a Dependency_Set that the local
    // print does not declare; not for an element outside the obligation.
    assert_eq!(with(&|c| c.pool[0].names = vec![1, 77]), Err(Abort::UnmappedSymbol));
    assert_eq!(with(&|c| c.pool[0].deps = vec![1, 77]), Err(Abort::UnmappedSymbol));
    let outside = with(&|c| {
        let mut other = lemma(6, &[1], &[]);
        other.names = vec![77];
        c.pool.push(other);
        c.imports.push(6);
    });
    assert_eq!(outside.map(|p| ids(&p)), Ok(vec![5]));
    // Step 4.
    assert_eq!(with(&|c| c.pool[0].used = vec![5]), Err(Abort::DependencyCycle));
    assert_eq!(
        with(&|c| {
            c.pool[0].used = vec![6];
            c.pool.push(lemma(6, &[1], &[5]));
            c.proofs.push(LemmaProof { lemma: 6, negation: 206, proof: skeleton(&[]) });
        }),
        Err(Abort::DependencyCycle)
    );
    // Step 5.
    assert_eq!(with(&|c| c.proofs[0].lemma = 6), Err(Abort::MissingProof(5)));
    assert_eq!(with(&|c| c.proofs[0].proof.open.push(999)), Err(Abort::LemmaMismatch));
    // The negation of another Lemma is no formula of the Session.
    assert_eq!(with(&|c| c.proofs[0].proof.open.push(206)), Err(Abort::LemmaMismatch));
    // An Assertion and a Partition_Assumption outside the Dependency_Set,
    // and the Lemma's own text.
    assert_eq!(with(&|c| c.proofs[0].proof.open.push(12)), Err(Abort::ProvenanceMismatch));
    assert_eq!(with(&|c| c.proofs[0].proof.open.push(13)), Err(Abort::ProvenanceMismatch));
    assert_eq!(with(&|c| c.proofs[0].proof.open.push(105)), Err(Abort::ProvenanceMismatch));
    // With the name in the Dependency_Set, the same proofs are planned.
    let named = with(&|c| {
        c.pool[0].deps = vec![1, 2, 3];
        c.proofs[0].proof.open.extend([12, 13]);
    });
    assert_eq!(
        named.map(|p| p.steps[0].sources.clone()),
        Ok(vec![Source::Negation, Source::Local, Source::Local, Source::Assumed])
    );
    // Step 8: the deadline is the first instant that is too late.
    assert_eq!(with(&|c| c.at = 1), Err(Abort::CompositionTimeout));
    assert_eq!(with(&|c| (c.at, c.deadline) = (4, 5)).map(|p| ids(&p)), Ok(vec![5]));
    assert_eq!(with(&|c| (c.at, c.deadline) = (6, 5)), Err(Abort::CompositionTimeout));
    // A reason of the proofs comes before the deadline's.
    assert_eq!(
        with(&|c| {
            c.at = 1;
            c.proofs[0].proof.open.push(999);
        }),
        Err(Abort::LemmaMismatch)
    );
}

/// The order of the justifications: used before user, then the place in
/// the import list, then the identifier.
#[test]
fn the_order_by_hand() {
    let free = |id: u64| (id, &[11u64][..]);
    // Imported in the order 9, 3, 6; all ready at once.
    let c = obligation(
        &[109, 103, 106],
        &[free(3), free(6), free(9)],
        &[9, 3, 6],
        vec![lemma(3, &[1], &[]), lemma(6, &[1], &[]), lemma(9, &[1], &[])],
    );
    assert_eq!(ids(&c.plan().unwrap()), [9, 3, 6]);
    // 9 waits for 6, which waits for the unimported 7 and 2: those two
    // come by identifier, behind the imported 3.
    let c = obligation(
        &[109, 103],
        &[free(3), (6, &[107, 102]), (9, &[106]), free(7), free(2)],
        &[9, 3],
        vec![lemma(3, &[1], &[]), lemma(6, &[1], &[7, 2]), lemma(9, &[1], &[6]), lemma(7, &[1], &[]), lemma(2, &[1], &[])],
    );
    let plan = c.plan().unwrap();
    assert_eq!(ids(&plan), [3, 2, 7, 6, 9]);
    assert_eq!(plan.steps.iter().map(|s| s.proof).collect::<Vec<_>>(), [0, 4, 3, 1, 2]);
    assert_eq!(plan.steps[3].sources, [Source::Earlier(7), Source::Earlier(2)]);
    // An element that is imported twice and listed twice in the pool is
    // justified once, by its first entry.
    let mut c = obligation(&[103], &[free(3)], &[3, 3], vec![lemma(3, &[1], &[]), lemma(3, &[], &[])]);
    assert_eq!(ids(&c.plan().unwrap()), [3]);
    // The first of two proofs of a Lemma is the one that is used.
    c.proofs.push(LemmaProof { lemma: 3, negation: 203, proof: skeleton(&[999]) });
    assert_eq!(c.plan().map(|p| p.steps[0].proof), Ok(0));
    // The function itself, not through the generator's shorthand.
    assert_eq!(
        compose_plan(&c.target, &c.proofs, &c.imports, &c.pool, &c.local, &c.assumed, &c.declared, c.at, c.deadline),
        c.plan()
    );
}
