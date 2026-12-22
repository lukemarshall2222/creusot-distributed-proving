//! The names at the border between the solver of a Job and the
//! Lemma_Pool (R4.1 criteria 13 and 16 to 19).
//!
//! The solver of a Job reads the Job's Printed_Goal as the Driver
//! printed it, with source names (criterion 16). What the solver exports
//! is renamed to Canonical_Names with the name map of that Printed_Goal
//! before it leaves the Worker (criterion 17), and what the Worker
//! delivers to the solver is renamed back (criterion 18). A Lemma or an
//! Instantiation_Hint with a symbol that the name map does not have and
//! that is no theory symbol is dropped: it goes neither to the
//! Lemma_Pool nor to the solver, and the log names every such symbol
//! (criterion 19). From a Job whose Printed_Goal has a canonicalization
//! failure nothing is exported, and nothing is delivered to it
//! (criterion 13).
//!
//! The exchange itself (the solver channel, the Lemma_Pool messages) is
//! built in the later sharing tasks; they pass every term through here.

use dp_canon::{
    canonicalize,
    rename::{self, Outcome},
    script::Term,
    CanonFailure, CanonMap, Input,
};

/// What crosses the border: a Lemma, or the terms of an
/// Instantiation_Hint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shared {
    Lemma,
    Hint,
}

impl Shared {
    fn word(self) -> &'static str {
        match self {
            Shared::Lemma => "Lemma",
            Shared::Hint => "Instantiation_Hint",
        }
    }
}

/// The names of one Job.
#[derive(Clone, Debug)]
pub struct JobNames {
    print: Vec<u8>,
    names: Result<CanonMap, CanonFailure>,
    /// The lines for the Worker log that were not taken yet.
    log: Vec<String>,
}

impl JobNames {
    /// Canonicalizes the Printed_Goal of a Job. A canonicalization
    /// failure is logged here, once.
    pub fn of(input: &Input) -> JobNames {
        let names = canonicalize(input);
        let mut log = Vec::new();
        if let Err(failure) = &names {
            log.push(format!("{failure}: no Lemma and no Instantiation_Hint leaves or enters the Job"));
        }
        JobNames { print: input.print.to_vec(), names, log }
    }

    /// What the solver of the Job reads: the Printed_Goal as the Driver
    /// printed it (criterion 16).
    pub fn solver_input(&self) -> &[u8] {
        &self.print
    }

    /// The names, or the canonicalization failure.
    pub fn names(&self) -> &Result<CanonMap, CanonFailure> {
        &self.names
    }

    /// The terms of something that the solver exports, in
    /// Canonical_Names: what goes to the Lemma_Pool. `None`: nothing
    /// goes, and the log says why.
    pub fn export(&mut self, what: Shared, terms: &[Term]) -> Option<Vec<Term>> {
        let outcome = rename::export(&self.names, terms);
        self.pass(what, "exported", outcome)
    }

    /// The terms of something from the Lemma_Pool, in the source names
    /// of the Job: what goes to the solver. `None`: nothing goes, and
    /// the log says why.
    pub fn deliver(&mut self, what: Shared, terms: &[Term]) -> Option<Vec<Term>> {
        let outcome = rename::deliver(&self.names, terms);
        self.pass(what, "delivered", outcome)
    }

    fn pass(&mut self, what: Shared, done: &str, outcome: Outcome) -> Option<Vec<Term>> {
        match outcome {
            Outcome::Renamed(terms) => Some(terms),
            Outcome::Dropped(dropped) => {
                let mut line = format!("{} dropped, not {done}:", what.word());
                if !dropped.unmapped.is_empty() {
                    line.push_str(&format!(" unmapped symbols: {}", dropped.unmapped.join(" ")));
                }
                if !dropped.captured.is_empty() {
                    let lead = if dropped.unmapped.is_empty() { "" } else { ";" };
                    line.push_str(&format!("{lead} names that a binder of the term would capture: {}", dropped.captured.join(" ")));
                }
                self.log.push(line);
                None
            }
            Outcome::Failed => {
                let hash = self.names.as_ref().err().map(|failure| failure.task_hash.to_hex()).unwrap_or_default();
                self.log.push(format!("{} not {done}: canonicalization failure for the Task_Hash {hash}", what.word()));
                None
            }
        }
    }

    /// The log lines since the last call.
    pub fn take_log(&mut self) -> Vec<String> {
        std::mem::take(&mut self.log)
    }
}
