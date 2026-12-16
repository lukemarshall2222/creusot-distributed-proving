//! Kani harnesses for the recording of Verdicts (R1.5, P1.5.1, P1.5.6), on
//! single transitions: one call of `record_verdict`, which is the only
//! function that adds a Verdict to a Session. They are a module of dp-core
//! under `cfg(kani)`; `ci/jobs/kani.sh` runs them.
//!
//! Creusot proves the contract of `record_verdict` for lists of any length.
//! These harnesses check the compiled function within recorded bounds, from
//! every list of Verdicts that a Session can hold within them: the state
//! after the transition is again such a list, so the properties hold after
//! every sequence of transitions within the bounds.

use crate::{
    labels::Outcome,
    verdict::{record_verdict, Label, Verdict, Verdicts},
};

// The bounds: a Session with up to two Verdicts, so that the new one can
// come before, between and after them. Each length is a case of its own:
// with a variable length of up to three, Kani's solver does not decide the
// insertion into the vector in ten minutes.

fn any_label() -> Label {
    match kani::any::<u8>() {
        0 => Label::ProvedStandalone,
        1 => Label::Certified,
        2 => Label::NonProof(Outcome::Unchecked),
        3 => Label::NonProof(Outcome::StandaloneInvalid),
        _ => Label::NonProof(Outcome::Unresolved),
    }
}

/// Any list of `N` Verdicts of a Session: strictly increasing by Goal.
fn any_verdicts<const N: usize>() -> Verdicts {
    let mut entries: Vec<Verdict> = Vec::with_capacity(N + 1);
    let mut last = None;
    for _ in 0..N {
        let goal: u64 = kani::any();
        kani::assume(last.is_none() || last < Some(goal));
        last = Some(goal);
        entries.push(Verdict { goal, label: any_label() });
    }
    Verdicts { entries }
}

/// How many Verdicts the Goal has.
fn count(verdicts: &Verdicts, goal: u64) -> usize {
    let mut n = 0;
    for k in 0..verdicts.entries.len() {
        if verdicts.entries[k].goal == goal {
            n += 1;
        }
    }
    n
}

fn label_of(verdicts: &Verdicts, goal: u64) -> Option<Label> {
    for k in 0..verdicts.entries.len() {
        if verdicts.entries[k].goal == goal {
            return Some(verdicts.entries[k].label);
        }
    }
    None
}

/// P1.5.1: after the transition every Goal has at most one Verdict, the
/// recorded Goal has exactly one, and the list is increasing again.
fn at_most_one<const N: usize>() {
    let goal: u64 = kani::any();
    let after = record_verdict(any_verdicts::<N>(), goal, any_label());
    let any_goal: u64 = kani::any();
    assert!(count(&after, any_goal) <= 1);
    assert!(count(&after, goal) == 1);
    for k in 1..after.entries.len() {
        assert!(after.entries[k - 1].goal < after.entries[k].goal);
    }
}

/// P1.5.6: a Verdict that is recorded stays as it is, whatever is recorded
/// after it, and a Goal other than the recorded one gets no Verdict.
fn is_final<const N: usize>() {
    let before = any_verdicts::<N>();
    let (goal, label): (u64, Label) = (kani::any(), any_label());
    let any_goal: u64 = kani::any();
    let was = label_of(&before, any_goal);
    let is = label_of(&record_verdict(before, goal, label), any_goal);
    match was {
        Some(_) => assert!(is == was),
        None if any_goal == goal => assert!(is == Some(label)),
        None => assert!(is.is_none()),
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn a_goal_has_at_most_one_verdict_after_none() {
    at_most_one::<0>();
}

#[kani::proof]
#[kani::unwind(5)]
fn a_goal_has_at_most_one_verdict_after_one() {
    at_most_one::<1>();
}

#[kani::proof]
#[kani::unwind(5)]
fn a_goal_has_at_most_one_verdict_after_two() {
    at_most_one::<2>();
}

#[kani::proof]
#[kani::unwind(5)]
fn a_verdict_is_final_after_none() {
    is_final::<0>();
}

#[kani::proof]
#[kani::unwind(5)]
fn a_verdict_is_final_after_one() {
    is_final::<1>();
}

#[kani::proof]
#[kani::unwind(5)]
fn a_verdict_is_final_after_two() {
    is_final::<2>();
}
