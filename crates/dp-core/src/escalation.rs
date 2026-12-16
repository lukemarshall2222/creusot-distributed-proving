//! Escalation: which Goals leave the developer's machine (R1.2).
//!
//! The Local_Fast_Pass is why3find's first sequential pass. A Goal that it
//! proves, and a Goal that the Result_Cache proves, stays on this machine;
//! every other Goal is escalated when the pass has ended, whatever its
//! non-proof outcomes were.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

#[cfg(creusot)]
use crate::labels::Outcome;
use crate::verdict::Label;

/// A run of the Local_Fast_Pass of one Goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum FastRun {
    /// It waits for a solver slot or its solver runs.
    Running,
    /// It reported a proof that needs a certificate, and the machine of the
    /// developer is certifying it (criterion 8). With certify-all every
    /// accepted report of a proof passes through here before it is labelled.
    Certifying,
    /// The Verdict_Recorder labelled it.
    Ended(Label),
}

/// Where a Goal is proved. Exactly one holds for a Goal at any time
/// (P1.2.4), and only `Open` ever changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Route {
    /// The Result_Cache proves it: neither a Local_Fast_Pass nor a
    /// submission (criterion 4).
    Cached,
    /// Its Local_Fast_Pass proved it: no submission (criterion 2).
    Kept,
    /// Its Local_Fast_Pass has not ended: no submission yet (criterion 1).
    Open,
    /// An Escalated_Goal (criteria 3 and 9).
    Escalated,
}

/// The label is a proof label.
#[logic(open)]
pub fn proof_label(label: Label) -> bool {
    pearlite! { label == Label::ProvedStandalone || label == Label::Certified }
}

/// The run ended with a proof label.
#[logic(open)]
pub fn proved_by(run: FastRun) -> bool {
    pearlite! { match run { FastRun::Ended(label) => proof_label(label), _ => false } }
}

/// The run ended, and with a non-proof outcome.
#[logic(open)]
pub fn lost(run: FastRun) -> bool {
    pearlite! { exists<o: Outcome> run == FastRun::Ended(Label::NonProof(o)) }
}

#[ensures(result == proof_label(label))]
fn is_proof(label: Label) -> bool {
    match label {
        Label::ProvedStandalone | Label::Certified => true,
        Label::NonProof(_) => false,
    }
}

/// Whether the Result_Cache keeps a Goal out of the Local_Fast_Pass and off
/// the Cluster (criterion 4): `entries` are the labels that the
/// Verdict_Recorder gives its entries in this Session, and one of them is a
/// proof label. An entry with a non-proof label excludes nothing.
#[ensures(result == exists<i> 0 <= i && i < entries@.len() && proof_label(entries[i]))]
pub fn cache_excludes(entries: &[Label]) -> bool {
    let mut k = 0;
    #[invariant(k@ <= entries@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !proof_label(entries[i]))]
    while k < entries.len() {
        if is_proof(entries[k]) {
            return true;
        }
        k += 1;
    }
    false
}

/// Where a Goal is proved, given whether the Result_Cache excludes it and
/// the runs of its Local_Fast_Pass. A strategy without a first sequential
/// pass has no runs, and its pass has ended as soon as it is asked for.
///
/// - P1.2.1: a Goal with a proof-labelled run is not escalated.
/// - P1.2.2: an escalated Goal has no run that still goes on or waits for
///   its certificate, so with certify-all every run that reported a proof
///   was labelled first; and no run of it has a proof label.
/// - P1.2.3: a Goal that the Result_Cache proves is `Cached`, whatever else
///   holds.
/// - P1.2.4: the result is one of the four routes, and a Goal whose runs
///   have all ended is not `Open`.
/// - P1.2.7: a run that is being certified keeps the Goal `Open`, unless
///   another run proved it, and a certified run keeps it for good.
#[ensures((result == Route::Cached) == cached)]
#[ensures((result == Route::Kept)
    == (!cached && exists<i> 0 <= i && i < runs@.len() && proved_by(runs[i])))]
#[ensures((result == Route::Escalated)
    == (!cached && forall<i> 0 <= i && i < runs@.len() ==> lost(runs[i])))]
#[ensures(result == Route::Open ==> exists<i> 0 <= i && i < runs@.len()
    && (runs[i] == FastRun::Running || runs[i] == FastRun::Certifying))]
pub fn escalate(cached: bool, runs: &[FastRun]) -> Route {
    if cached {
        return Route::Cached;
    }
    let mut open = false;
    let mut k = 0;
    #[invariant(k@ <= runs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !proved_by(runs[i]))]
    #[invariant(!open ==> forall<i> 0 <= i && i < k@ ==> lost(runs[i]))]
    #[invariant(open ==> exists<i> 0 <= i && i < k@
        && (runs[i] == FastRun::Running || runs[i] == FastRun::Certifying))]
    while k < runs.len() {
        match runs[k] {
            FastRun::Running | FastRun::Certifying => open = true,
            FastRun::Ended(label) => {
                if is_proof(label) {
                    return Route::Kept;
                }
            }
        }
        k += 1;
    }
    if open {
        Route::Open
    } else {
        Route::Escalated
    }
}
