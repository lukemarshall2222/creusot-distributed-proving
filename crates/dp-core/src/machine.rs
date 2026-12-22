//! The machine interface that every state machine of dp-core implements
//! (design: "Machine interface").

use crate::{
    certification::Overdue,
    frontend::Run,
    labels::Outcome,
    trace::TlaAction,
    verdict::{Acceptance, Label},
};
#[allow(unused_imports)] // Creusot's derives need the prelude in scope
use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

/// A deterministic state machine. The I/O shell computes facts, passes them
/// in as fields of an input, and carries out the effects that a step returns.
pub trait Machine {
    type Config;
    type State: Clone + Eq;
    /// One event: a parsed message with shell-computed facts, a timer tick or
    /// a process exit. Every input carries the shell's clock reading.
    type Input;
    /// One I/O request for the shell.
    type Effect;

    fn init(cfg: &Self::Config) -> Self::State;
    fn step(s: Self::State, i: Self::Input) -> Step<Self::State, Self::Effect>;
}

/// The result of one step.
pub struct Step<S, E> {
    pub state: S,
    pub effects: Vec<E>,
    /// The one TLA+ action that this step is (R1.5 criterion 10).
    pub action: TlaAction,
    /// Discards, rejections with a reason category, and warnings.
    pub log: Vec<LogEntry>,
}

/// A log entry of a step.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum LogEntry {
    /// The input did not apply in the current state and changed nothing.
    Discarded,
    /// A run of the call was accepted and labelled with a proof label.
    Proved { call: u64 },
    /// The pinned checker accepted a certificate for the call's Goal.
    Certified { call: u64 },
    /// A run of the call was accepted and labelled with a non-proof outcome.
    Lost { call: u64, outcome: Outcome },
    /// A run of the call was not accepted, for this reason (R1.3).
    Rejected { call: u64, reason: Acceptance },
    /// A Result of a Race that has ended got this label (R2.2 criteria 18
    /// and 26), or a certification that outlived its Race gave it (criterion
    /// 23). It changes no Verdict.
    Late { call: u64, label: Label },
    /// The certification for this run of the call ended at a deadline: the
    /// Results that waited for it are unchecked (R5.1 criteria 4 and 7).
    /// `late`: it had outlived its Race, or the answer of its call.
    Uncertified { call: u64, run: Run, why: Overdue, late: bool },
    /// The Goal was escalated and classified (R2.2 criterion 1).
    Classified { goal: u64, hard: bool },
    /// In certify-all mode, the Result_Cache entry that was read for the
    /// call reports a proof and did not get the label certified: the lookup
    /// is a miss, and the call is run (R5.5 criterion 6).
    Missed { call: u64 },
}
