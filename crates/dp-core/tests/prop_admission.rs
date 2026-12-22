// Feature: creusot-distributed-proving, Property 13: The admission procedure is the specified function
// P-ID: P3.4.2, P3.4.4, P3.4.6, P3.4.7, P3.4.8, P3.4.9, P3.4.11, P3.4.13, P4.1.10, P3.2.4

//! `admit` over generated cases (R3.4): it is the function that criterion
//! 6 states, the first failing check with its reason category; a Lemma
//! that passes every check is admitted; and a Lemma is rejected when
//! Driver, pipeline or logic differ, a used Lemma is not available, a
//! Partition_Assumption of its Dependency_Set is not the target's, it
//! comes from another Goal_Version with the negated-goal flag set, or the
//! target has a canonicalization failure. Admission is monotone in the
//! target problem. The Lemmas admitted into one Job form no cycle. The
//! re-admission pass is one pass with one admitted sequence.

use dp_core::{
    admission::{admit, own_exports, readmit, readmit_with, Decision, Failure, Lemma, Reason, Target, View},
    provenance::{default_deps, Name, NameKind, Prov},
};
use dp_testkit::gen::provenance::{arb_admitted_case, arb_any_case, arb_arrivals, arb_case, change, Case, CHANGES};
use proptest::prelude::*;

fn decide(c: &Case) -> Decision {
    admit(&c.lemma, &c.target, &c.admitted, &c.exports, &c.view)
}

/// The checks of R3.4 criterion 6 in their order, each with the reason
/// category of its failure, restated without dp-core.
fn checks(c: &Case) -> Vec<(bool, Reason)> {
    let (l, t) = (&c.lemma, &c.target);
    let (Some(p), Some(r)) = (&l.prov, &l.reading) else { return vec![(false, Reason::Malformed)] };
    let in_problem = |n: &Name| t.items.contains(n) || (t.partitioning && t.partitions.contains(n));
    let flag_agrees = p.neg_goal_in_deps == p.deps.contains(&p.neg_goal);
    let record_ok =
        flag_agrees && p.neg_goal.kind == NameKind::Goal && p.partitions.iter().all(|n| n.kind == NameKind::Partition);
    let foreign = r.symbols.iter().any(|s| !s.theory && !t.vocabulary.contains(&s.name));
    let hygienic =
        !foreign && !r.quantifier && !r.binder && !r.annotation && !r.free_variable && r.well_sorted && r.boolean;
    let cross = p.goal_path != t.goal_path || p.goal_hash != t.goal_hash;
    vec![
        (l.size <= t.limit && record_ok && l.id == l.hashed, Reason::Malformed),
        (
            l.signature_valid && c.view.registered.contains(&p.worker) && !c.view.revoked.contains(&p.worker),
            Reason::Authentication,
        ),
        (!t.canon_failed, Reason::Hygiene),
        (p.driver == t.driver && p.pipeline == t.pipeline && p.logic == t.logic, Reason::PipelineMismatch),
        (hygienic, Reason::Hygiene),
        (
            !t.partitioning || p.deps.iter().all(|d| d.kind != NameKind::Partition || t.partitions.contains(d)),
            Reason::Partition,
        ),
        (!(cross && p.neg_goal_in_deps), Reason::MissingDependency),
        (p.deps.iter().all(in_problem) && (!p.neg_goal_in_deps || in_problem(&p.neg_goal)), Reason::MissingDependency),
        (p.used.iter().all(|u| c.admitted.contains(u) || c.exports.contains(u)), Reason::UsedLemmaOrder),
    ]
}

fn stated(c: &Case) -> Decision {
    match checks(c).into_iter().find(|(ok, _)| !ok) {
        Some((_, reason)) => Decision::Rejected(reason),
        None => Decision::Admitted,
    }
}

/// The place of a check in the order of criterion 6, for a change of
/// `dp_testkit::gen::provenance::change`.
fn check_of(which: u8) -> Option<usize> {
    Some(match which % CHANGES {
        0..=4 => 0,
        5..=7 => 1,
        8 => 2,
        9..=11 => 3,
        12 | 13 => 4,
        14 => 5,
        15 => 6,
        17 => 7,
        20 => 8,
        _ => return None,
    })
}

fn prov(c: &Case) -> &Prov {
    c.lemma.prov.as_ref().expect("a record")
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_admission", 1000))]

    #[test]
    fn the_decision_is_the_first_failing_check(c in arb_case()) {
        // P3.4.9, and P3.4.8 when no check fails.
        prop_assert_eq!(decide(&c), stated(&c));
    }

    #[test]
    fn a_lemma_that_passes_every_check_is_admitted(c in arb_admitted_case()) {
        // P3.4.8. The case has ground terms that no Assertion of the
        // target has, and nothing says whether the target has quantified
        // Assertions: neither is an input (R4.3 criteria 1 and 4).
        prop_assert!(checks(&c).iter().all(|(ok, _)| *ok));
        prop_assert_eq!(decide(&c), Decision::Admitted);
        // What no check reads does not matter.
        prop_assert_eq!(decide(&change(&c, 22, 0)), Decision::Admitted);
    }

    #[test]
    fn one_failing_check_rejects_with_its_reason(c in arb_admitted_case(), which in 0..CHANGES, salt in any::<u64>()) {
        let changed = change(&c, which, salt);
        let decision = decide(&changed);
        prop_assert_eq!(decision, stated(&changed));
        let Some(place) = check_of(which) else { return Ok(()) };
        let expected = checks(&changed)[place].1;
        // Change 14 puts a Partition_Assumption into the Dependency_Set
        // that the target does not have: the reason partition where
        // partitioning is enabled (P3.4.2), and missing dependency where
        // it is not, since the target problem has no such assumption.
        let expected = if which == 14 && !changed.target.partitioning { Reason::MissingDependency } else { expected };
        prop_assert_eq!(decision, Decision::Rejected(expected), "change {}", which);
    }

    #[test]
    fn of_two_failing_checks_the_earlier_one_gives_the_reason(
        c in arb_admitted_case(),
        first in 0..CHANGES,
        second in 0..CHANGES,
        salt in any::<u64>(),
    ) {
        // P3.4.9.
        let (Some(a), Some(b)) = (check_of(first), check_of(second)) else { return Ok(()) };
        let once = change(&c, first, salt);
        if once.lemma.prov.is_none() || once.lemma.reading.is_none() {
            return Ok(());
        }
        let twice = change(&once, second, salt);
        let failing: Vec<usize> = checks(&twice).iter().enumerate().filter(|(_, (ok, _))| !ok).map(|(k, _)| k).collect();
        let Some(earliest) = failing.first() else { return Ok(()) };
        prop_assert!(*earliest <= a.min(b) || !failing.contains(&a.min(b)));
        prop_assert_eq!(decide(&twice), Decision::Rejected(checks(&twice)[*earliest].1));
    }

    #[test]
    fn the_named_rejections(c in arb_any_case()) {
        let decision = decide(&c);
        let Some(p) = &c.lemma.prov else {
            prop_assert_eq!(decision, Decision::Rejected(Reason::Malformed));
            return Ok(());
        };
        let t = &c.target;
        // P3.4.6.
        if p.driver != t.driver || p.pipeline != t.pipeline || p.logic != t.logic {
            prop_assert_ne!(decision, Decision::Admitted);
        }
        // P3.4.7.
        if p.used.iter().any(|u| !c.admitted.contains(u) && !c.exports.contains(u)) {
            prop_assert_ne!(decision, Decision::Admitted);
        }
        // P3.4.2.
        if t.partitioning && p.deps.iter().any(|d| d.kind == NameKind::Partition && !t.partitions.contains(d)) {
            prop_assert_ne!(decision, Decision::Admitted);
        }
        // P3.4.13, also for a Goal_Version with the same goal path.
        if p.neg_goal_in_deps && (p.goal_path != t.goal_path || p.goal_hash != t.goal_hash) {
            prop_assert_ne!(decision, Decision::Admitted);
        }
        // P4.1.10.
        if t.canon_failed {
            prop_assert_ne!(decision, Decision::Admitted);
        }
        // Criterion 1: an admitted Lemma depends on names of the target
        // problem only, each with its kind.
        if decision == Decision::Admitted {
            for d in &p.deps {
                prop_assert!(t.items.contains(d) || (t.partitioning && t.partitions.contains(d)));
            }
        }
    }

    #[test]
    fn a_cross_goal_lemma_with_the_flag_is_a_missing_dependency(c in arb_admitted_case(), same_path in any::<bool>()) {
        // P3.4.13: another Goal_Version, also one with the same goal path
        // and base Task_Hash, with every earlier check passing.
        let mut other = c.clone();
        let p = other.lemma.prov.as_mut().expect("a record");
        if same_path {
            p.goal_path = c.target.goal_path;
            p.goal_hash = c.target.goal_hash + 1;
        } else {
            p.goal_path = c.target.goal_path + 1;
            p.goal_hash = c.target.goal_hash;
        }
        if !p.neg_goal_in_deps {
            p.neg_goal_in_deps = true;
            p.deps.push(p.neg_goal);
            // The target has an Assertion of that name: the check of the
            // flag fails before the check of the names.
            other.target.items.push(p.neg_goal);
        }
        prop_assert_eq!(decide(&other), Decision::Rejected(Reason::MissingDependency));
        // Without the flag, such a Lemma is admitted like any other.
        let mut plain = other.clone();
        let p = plain.lemma.prov.as_mut().expect("a record");
        p.neg_goal_in_deps = false;
        let goal = p.neg_goal;
        p.deps.retain(|d| *d != goal);
        prop_assert_eq!(decide(&plain), Decision::Admitted);
    }

    #[test]
    fn admission_is_monotone_in_the_target_problem(
        c in arb_admitted_case(),
        more_items in proptest::collection::vec((0u64..3, 30u64..40), 0..4),
        more_exports in proptest::collection::vec(0u64..12, 0..4),
    ) {
        // P3.4.4: a target with the same Driver, pipeline, logic, view and
        // admitted sequence, more exports, and a target problem that has
        // the first one.
        let mut larger = c.clone();
        for (kind, id) in more_items {
            let kind = [NameKind::Sort, NameKind::Function, NameKind::Hypothesis][kind as usize];
            larger.target.items.push(Name { kind, id });
        }
        if larger.target.partitioning {
            larger.target.partitions.push(Name { kind: NameKind::Partition, id: 77 });
        }
        larger.exports.extend(more_exports);
        prop_assert_eq!(decide(&c), Decision::Admitted);
        prop_assert_eq!(decide(&larger), Decision::Admitted);
    }

    #[test]
    fn a_default_export_is_admitted_into_a_job_of_its_goal(
        c in arb_admitted_case(),
        declarations in proptest::collection::vec((0u64..2, 0u64..9), 0..5),
        hypotheses in proptest::collection::vec(0u64..9, 0..5),
        extra in proptest::collection::vec(40u64..44, 0..3),
    ) {
        // P3.2.3 and P3.4.11: a Lemma that a Job a of a Goal_Version
        // exports without solver-reported dependencies depends on every
        // declaration, Assertion and Partition_Assumption of a, the
        // Negated_Goal_Assertion included; a Job b of the same
        // Goal_Version with the same pipeline, at least the
        // Partition_Assumptions of a, and the used Lemmas available,
        // admits it.
        let declarations: Vec<Name> = declarations
            .into_iter()
            .map(|(kind, id)| Name { kind: [NameKind::Sort, NameKind::Function][kind as usize], id })
            .collect();
        let goal = Name { kind: NameKind::Goal, id: 7 };
        let mut assertions: Vec<Name> = hypotheses.into_iter().map(|id| Name { kind: NameKind::Hypothesis, id }).collect();
        assertions.push(goal);
        let partitions_a = c.target.partitions.clone();
        let deps = default_deps(&declarations, &assertions, if c.target.partitioning { &partitions_a } else { &[] });
        // The default Dependency_Set is the names of all three, and no
        // other.
        for name in declarations.iter().chain(&assertions) {
            prop_assert!(deps.contains(name));
        }
        if c.target.partitioning {
            for name in &partitions_a {
                prop_assert!(deps.contains(name));
            }
        }
        for name in &deps {
            prop_assert!(declarations.contains(name) || assertions.contains(name) || partitions_a.contains(name));
        }
        prop_assert!(deps.contains(&goal));

        let mut b = c.clone();
        let mut items = declarations.clone();
        items.extend(assertions.iter().copied());
        b.target.items = items;
        // b has the Partition_Assumptions of a, and maybe more.
        b.target.partitions.extend(extra.into_iter().map(|id| Name { kind: NameKind::Partition, id }));
        let p = b.lemma.prov.as_mut().expect("a record");
        p.goal_path = b.target.goal_path;
        p.goal_hash = b.target.goal_hash;
        p.deps = deps;
        p.neg_goal = goal;
        p.neg_goal_in_deps = true;
        // The used Lemmas of a default export: all that were delivered
        // before it, which b has admitted or exported.
        p.used = b.admitted.iter().chain(&b.exports).copied().collect();
        prop_assert_eq!(decide(&b), Decision::Admitted);
    }

    #[test]
    fn the_lemmas_admitted_into_a_job_form_no_cycle((lemmas, order) in arb_arrivals(), c in arb_admitted_case()) {
        // P3.2.4. A delivery handler as R3.1 criteria 6 and 8 state it: a
        // Lemma that the Job exported, or that it has already, is
        // discarded; another one is delivered if `admit` admits it.
        let exports: Vec<u64> = lemmas.iter().filter(|l| l.own).map(|l| l.id).collect();
        let mut admitted: Vec<u64> = Vec::new();
        for index in order {
            let arriving = &lemmas[index];
            if arriving.own || admitted.contains(&arriving.id) {
                continue;
            }
            let mut lemma = c.lemma.clone();
            lemma.id = arriving.id;
            lemma.hashed = arriving.id;
            lemma.prov.as_mut().expect("a record").used = arriving.used.clone();
            let decision = admit(&lemma, &c.target, &admitted, &exports, &c.view);
            let available = arriving.used.iter().all(|u| admitted.contains(u) || exports.contains(u));
            prop_assert_eq!(decision == Decision::Admitted, available);
            if !available {
                prop_assert_eq!(decision, Decision::Rejected(Reason::UsedLemmaOrder));
            }
            if decision == Decision::Admitted {
                admitted.push(arriving.id);
            }
        }
        // No export of the Job is admitted into it, and every edge from an
        // admitted Lemma to an admitted Lemma goes back in the order of
        // admission: the graph has no cycle.
        for (place, id) in admitted.iter().enumerate() {
            prop_assert!(!exports.contains(id));
            for used in &lemmas[*id as usize].used {
                if let Some(at) = admitted.iter().position(|a| a == used) {
                    prop_assert!(at < place, "{} uses {}", id, used);
                }
            }
        }
    }

    #[test]
    fn the_readmission_pass_is_one_pass_with_one_sequence(
        c in arb_admitted_case(),
        (lemmas, order) in arb_arrivals(),
        unresolved in proptest::collection::btree_set(0u64..8, 0..2),
        faulty in proptest::collection::btree_map(0u64..8, 0..CHANGES, 0..2),
        jobs in proptest::collection::vec(0u64..4, 0..3),
    ) {
        // P3.4.10. The resolved Lemmas: those of the sequence but a few,
        // some of them with a fault, each with its used Lemmas.
        let mut base = c.clone();
        base.admitted.clear();
        base.exports.clear();
        base.lemma.prov.as_mut().expect("a record").used.clear();
        let resolved: Vec<Lemma> = lemmas
            .iter()
            .filter(|l| !unresolved.contains(&l.id))
            .map(|l| {
                let mut case = base.clone();
                case.lemma.id = l.id;
                case.lemma.hashed = l.id;
                let p = case.lemma.prov.as_mut().expect("a record");
                p.used = l.used.clone();
                // A Job's own exports: the record names one of `jobs`.
                p.job = if l.own { jobs.first().copied().unwrap_or(9) } else { 20 };
                match faulty.get(&l.id) {
                    Some(which) if check_of(*which).is_some_and(|k| k != 8) => change(&case, *which, 0).lemma,
                    _ => case.lemma,
                }
            })
            .collect();
        let imports: Vec<u64> = order.iter().map(|i| lemmas[*i].id).collect();
        let (t, view): (&Target, &View) = (&base.target, &base.view);

        // The exports that the pass counts: the resolved Lemmas whose
        // source Job is one of the Jobs.
        let exports = own_exports(&resolved, &jobs);
        for l in &resolved {
            let own = l.prov.as_ref().is_some_and(|p| jobs.contains(&p.job));
            prop_assert_eq!(exports.contains(&l.id), resolved.iter().any(|x| x.id == l.id && x.prov.as_ref().is_some_and(|p| jobs.contains(&p.job))));
            if own {
                prop_assert!(exports.contains(&l.id));
            }
        }

        // The pass, restated: in import-list order, with one sequence.
        let mut admitted: Vec<u64> = Vec::new();
        let mut expected: Result<(), (u64, Failure)> = Ok(());
        for id in &imports {
            let Some(lemma) = resolved.iter().find(|l| l.id == *id) else {
                expected = Err((*id, Failure::MissingImport));
                break;
            };
            match admit(lemma, t, &admitted, &exports, view) {
                Decision::Admitted => admitted.push(*id),
                Decision::Rejected(reason) => {
                    expected = Err((*id, Failure::Rejected(reason)));
                    break;
                }
            }
        }
        let result = readmit(&imports, &resolved, t, &jobs, view);
        match expected {
            Ok(()) => prop_assert_eq!(result.clone(), Ok(imports.clone())),
            Err(e) => prop_assert_eq!(result.clone(), Err(e)),
        }
        prop_assert_eq!(readmit_with(&imports, &resolved, t, &exports, view), result);
    }

    #[test]
    fn property_13_admission_function(c in arb_case()) {
        let decision = decide(&c);
        // The specified function, with the first failing check as the
        // reason, and admission when every check passes.
        let all = checks(&c);
        match all.iter().find(|(ok, _)| !ok) {
            None => prop_assert_eq!(decision, Decision::Admitted),
            Some((_, reason)) => prop_assert_eq!(decision, Decision::Rejected(*reason)),
        }
        // Monotone in the target problem.
        if decision == Decision::Admitted {
            let mut larger = c.clone();
            larger.target.items.push(Name { kind: NameKind::Hypothesis, id: 999 });
            larger.exports.push(999);
            prop_assert_eq!(decide(&larger), Decision::Admitted);
            // Rejected when Driver, pipeline or logic differ, when a used
            // Lemma is not available, when a Partition_Assumption of the
            // Dependency_Set is not the target's, when the flag is set
            // across Goal_Versions, and when the target has a
            // canonicalization failure.
            for (which, reason) in [
                (9, Reason::PipelineMismatch),
                (10, Reason::PipelineMismatch),
                (11, Reason::PipelineMismatch),
                (20, Reason::UsedLemmaOrder),
                (15, Reason::MissingDependency),
                (8, Reason::Hygiene),
            ] {
                prop_assert_eq!(decide(&change(&c, which, 0)), Decision::Rejected(reason), "change {}", which);
            }
            let unshared = change(&c, 14, 0);
            let reason = if c.target.partitioning { Reason::Partition } else { Reason::MissingDependency };
            prop_assert_eq!(decide(&unshared), Decision::Rejected(reason));
            let _ = prov(&c);
        }
    }
}
