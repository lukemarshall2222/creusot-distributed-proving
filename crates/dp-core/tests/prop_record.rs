// Feature: creusot-distributed-proving, Property 1: Proof labels come only from the two routes
// P-ID: P1.5.1, P7.1.1, P7.2.4, P7.2.8

//! Recording of Verdicts (`record_verdict`, `verdict_of`, `final_label`,
//! `conflict`): the record of a Session is a function from Goals to
//! labels in which the first Verdict of a Goal stays, and the label of a
//! Goal at the end of a Session is a proof label only if one was recorded.

use std::collections::BTreeMap;

use dp_core::{
    frontend::verdict_of,
    labels::{most_informative, Outcome},
    verdict::{conflict, final_label, record_verdict, Label, Verdict, Verdicts},
};
use proptest::prelude::*;

const OUTCOMES: [Outcome; 8] = [
    Outcome::StandaloneInvalid,
    Outcome::CheckedIncomplete,
    Outcome::Unchecked,
    Outcome::DependentInvalid,
    Outcome::Timeout,
    Outcome::Unknown,
    Outcome::Failed,
    Outcome::Unresolved,
];

fn outcome() -> impl Strategy<Value = Outcome> {
    (0usize..8).prop_map(|i| OUTCOMES[i])
}

fn any_label() -> impl Strategy<Value = Label> {
    prop_oneof![Just(Label::ProvedStandalone), Just(Label::Certified), outcome().prop_map(Label::NonProof)]
}

/// Goals from a small set, so that a Goal is recorded more than once, and
/// from the whole range.
fn goal() -> impl Strategy<Value = u64> {
    prop_oneof![4 => 0u64..6, 1 => any::<u64>()]
}

fn records() -> impl Strategy<Value = Vec<(u64, Label)>> {
    prop::collection::vec((goal(), any_label()), 0..30)
}

fn record_all(records: &[(u64, Label)]) -> Verdicts {
    records.iter().fold(Verdicts { entries: Vec::new() }, |v, (goal, label)| record_verdict(v, *goal, *label))
}

/// The record as a map: the first label of each Goal.
fn model(records: &[(u64, Label)]) -> BTreeMap<u64, Label> {
    let mut first = BTreeMap::new();
    for (goal, label) in records {
        first.entry(*goal).or_insert(*label);
    }
    first
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_record", 500))]

    /// R1.5 criterion 1: one Verdict per Goal, and the first one stays.
    #[test]
    fn a_verdict_is_final(records in records()) {
        let mut verdicts = Verdicts { entries: Vec::new() };
        let mut first: BTreeMap<u64, Label> = BTreeMap::new();
        for (goal, label) in records {
            let before = verdicts.clone();
            verdicts = record_verdict(verdicts, goal, label);
            let had = first.contains_key(&goal);
            first.entry(goal).or_insert(label);
            // Increasing by Goal: at most one Verdict per Goal.
            prop_assert!(verdicts.entries.windows(2).all(|w| w[0].goal < w[1].goal));
            let recorded: BTreeMap<u64, Label> = verdicts.entries.iter().map(|v| (v.goal, v.label)).collect();
            prop_assert_eq!(&recorded, &first);
            // A Goal that had its Verdict: nothing changes at all.
            if had {
                prop_assert_eq!(&verdicts, &before);
            } else {
                prop_assert_eq!(verdicts.entries.len(), before.entries.len() + 1);
            }
            // Recording the same again changes nothing.
            prop_assert_eq!(&record_verdict(verdicts.clone(), goal, label), &verdicts);
        }
    }

    /// The record depends on which Verdict of a Goal came first, and on
    /// nothing else of the order: Verdicts of different Goals commute.
    #[test]
    fn verdicts_of_different_goals_commute(records in records(), order in any::<u64>()) {
        // The same records, with those of different Goals in another order
        // and those of one Goal in their own: a stable sort by a key that
        // depends on the Goal.
        let mut other = records.clone();
        other.sort_by_key(|(goal, _)| goal.wrapping_mul(order | 1).rotate_left(17));
        prop_assert_eq!(record_all(&other), record_all(&records));
        // And the result is the model's, whatever the order of insertion
        // into the sorted list was.
        let expected: Vec<Verdict> = model(&records).into_iter().map(|(goal, label)| Verdict { goal, label }).collect();
        prop_assert_eq!(record_all(&records).entries, expected);
    }

    /// `verdict_of` finds exactly what was recorded.
    #[test]
    fn a_recorded_verdict_is_found_and_no_other(records in records(), asked in goal()) {
        let verdicts = record_all(&records);
        let first = model(&records);
        for goal in first.keys().copied().chain([asked]) {
            let found = verdict_of(&verdicts, goal);
            prop_assert_eq!(found, first.get(&goal).map(|label| Verdict { goal, label: *label }));
        }
    }

    /// The label of a Goal at the end of a Session (R7.2 criterion 5): its
    /// recorded Verdict, and otherwise the most informative outcome of its
    /// runs, which is never a proof label, however many runs there were and
    /// whatever they said.
    #[test]
    fn a_proof_label_at_the_end_was_recorded(
        records in records(), asked in goal(), outcomes in prop::collection::vec(outcome(), 0..10), shift in 0usize..10,
    ) {
        let verdicts = record_all(&records);
        let recorded = verdict_of(&verdicts, asked).map(|v| v.label);
        let last = final_label(recorded, &outcomes);
        match recorded {
            Some(label) => prop_assert_eq!(last, label),
            None => {
                prop_assert_eq!(last, Label::NonProof(most_informative(&outcomes)));
                prop_assert!(!matches!(last, Label::ProvedStandalone | Label::Certified));
            }
        }
        // The order of the runs does not matter.
        let mut rotated = outcomes.clone();
        if !rotated.is_empty() {
            let by = shift % rotated.len();
            rotated.rotate_left(by);
        }
        prop_assert_eq!(final_label(recorded, &rotated), last);
        let mut reversed = outcomes.clone();
        reversed.reverse();
        prop_assert_eq!(final_label(recorded, &reversed), last);
    }

    /// The conflict mark (R7.2 criterion 8): a proof label together with an
    /// Invalid answer of another run, and nothing else.
    #[test]
    fn a_conflict_is_a_proof_label_with_an_invalid_answer(label in any_label(), invalid in prop_oneof![Just(0u64), 1u64..5, any::<u64>()]) {
        let proof = matches!(label, Label::ProvedStandalone | Label::Certified);
        prop_assert_eq!(conflict(label, invalid), proof && invalid > 0);
    }
}

// The edges of the sorted list: before the first, after the last, between.
#[test]
fn a_verdict_is_put_in_its_place() {
    let p = Label::ProvedStandalone;
    let goals = |v: &Verdicts| v.entries.iter().map(|e| e.goal).collect::<Vec<_>>();
    let mut v = record_all(&[(5, p)]);
    v = record_verdict(v, 9, p);
    v = record_verdict(v, 1, p);
    v = record_verdict(v, 7, p);
    v = record_verdict(v, 0, p);
    v = record_verdict(v, u64::MAX, p);
    assert_eq!(goals(&v), [0, 1, 5, 7, 9, u64::MAX]);
    // Each again, with another label: nothing moves and nothing changes.
    for goal in [0, 1, 5, 7, 9, u64::MAX] {
        assert_eq!(record_verdict(v.clone(), goal, Label::Certified), v);
    }
    assert_eq!(verdict_of(&v, 6), None);
    assert_eq!(verdict_of(&Verdicts { entries: Vec::new() }, 0), None);
}
