//! Which Jobs a pool item may be forwarded to (design C7; R3.1 criteria 3
//! and 11). The Lemma_Pool decides from the Job registration messages of
//! the two Jobs (R3.1 criterion 12) and from nothing else.
//!
//! Here is the rule for two Jobs of one Goal_Version. The rule for Jobs of
//! two Sibling_Goals (R4.2 criteria 2 to 4) and the rule for
//! Instantiation_Hints (R4.4 criterion 6) join it with cross-goal sharing
//! and with the hints.
//!
//! The Lemma_Pool is not trusted, and neither is this rule: the
//! Admission_Checker of the receiving Worker decides what a solver gets
//! (R3.4). The rule keeps Lemmas from Jobs that could never admit them.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

pub type JobId = u64;

/// What a Job registration message says (R3.1 criterion 12). The numbers
/// stand for the identifiers and hashes of the message; the shell assigns
/// them, equal numbers for equal values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Registration {
    pub job: JobId,
    pub session: u64,
    /// The goal path and the Goal_Hash.
    pub goal_version: u64,
    /// The Task_Hash of the Printed_Goal without Partition_Assumptions.
    pub base_task_hash: u64,
    pub driver: u64,
    pub pipeline: u64,
    /// The sibling group; none where cross-goal sharing is disabled.
    pub group: Option<u64>,
    pub import_mark: bool,
}

/// R3.1 criterion 3: two different Jobs of one Session and one
/// Goal_Version, the receiver with the import mark, with equal base
/// Task_Hash. The Driver and the Transformation_Pipeline, which an equal
/// base Task_Hash fixes for Jobs that say the truth, are compared as well:
/// a registration is what a Worker says.
#[logic(open)]
pub fn same_goal_scope(a: Registration, b: Registration) -> bool {
    pearlite! {
        a.job != b.job
            && a.session == b.session
            && b.import_mark
            && a.goal_version == b.goal_version
            && a.base_task_hash == b.base_task_hash
            && a.driver == b.driver
            && a.pipeline == b.pipeline
    }
}

/// R3.1 criteria 2 and 18: the import mark of a Job at its submission. The
/// within-goal sharing option is enabled (`within_goal`) and lists the
/// Solver_Configuration of the Job as importing (`listed`), and the prover
/// of that Solver_Configuration is not Alt-Ergo, which has no
/// Sharing_Solver (design decision D-18).
#[ensures(result == (within_goal && listed && !alt_ergo))]
// P3.1.15: whatever the option says.
#[ensures(alt_ergo ==> !result)]
pub fn import_mark(within_goal: bool, listed: bool, alt_ergo: bool) -> bool {
    within_goal && listed && !alt_ergo
}

/// R3.1 criterion 19: whether a Worker runs a Job with a Lemma socket,
/// exports of its solver to the Lemma_Pool and deliveries to its solver.
/// `shared`: the Job was submitted for the exchange. A Job of Alt-Ergo
/// runs as a Job of an Unpatched_Solver, whatever its submission says.
#[ensures(result == (shared && !alt_ergo))]
#[ensures(alt_ergo ==> !result)]
pub fn exchanges(shared: bool, alt_ergo: bool) -> bool {
    shared && !alt_ergo
}

/// Whether the Lemma_Pool forwards a Lemma that Job `a` exported to Job
/// `b`.
#[ensures(result == same_goal_scope(*a, *b))]
// P3.1.2.
#[ensures(result ==> a.job != b.job && a.session == b.session && b.import_mark
    && a.goal_version == b.goal_version && a.base_task_hash == b.base_task_hash
    && a.driver == b.driver && a.pipeline == b.pipeline)]
pub fn forward_ok(a: &Registration, b: &Registration) -> bool {
    a.job != b.job
        && a.session == b.session
        && b.import_mark
        && a.goal_version == b.goal_version
        && a.base_task_hash == b.base_task_hash
        && a.driver == b.driver
        && a.pipeline == b.pipeline
}
