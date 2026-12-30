//! The supported fragment of a certificate (R5.2 criteria 15 and 16, R5.3
//! criterion 19; design: "Supported fragment").
//!
//! A certificate is a list of proof commands. The checker takes a proof
//! file as a script, and some commands of a script change what the checker
//! accepts: one that declares a rule adds a rule, and a proof that states
//! its own rule proves anything. So a certificate goes to the checker only
//! if every command of it is one of the proof commands of its format, and
//! every step names a rule of the pinned signature.
//!
//! An assumption can change what the checker accepts as well. The rules of
//! the pinned signature generalise over a variable without asking whether
//! an open assumption speaks of it, so a proof that assumes something of a
//! free variable derives it of everything, and with that false from
//! nothing. And the checker compares an `assume` with the reference only
//! outside every scope; inside one it takes any formula. So an assumption
//! is in the fragment only if its formula has no free variable, and an
//! `assume` only if it stands in no scope (both found 2026-12-22; R5.3
//! criterion 19).
//!
//! The shell reads the commands of a proof, looks each rule up in the
//! pinned signature files and reads each assumption; this module decides.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

/// A Checkable_Proof_Format.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Format {
    /// The Cooperating Proof Calculus, which Ethos checks.
    Cpc,
}

/// What a proof command is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum CommandKind {
    /// `assume`: an assertion of the reference.
    Assume,
    /// `step`: a rule applied to earlier steps.
    Step,
    /// `assume-push`: an assumption that opens a scope.
    AssumePush,
    /// `step-pop`: a rule that closes a scope.
    StepPop,
    /// Any other command, and anything that is no command.
    Other,
}

/// One command of a certificate, as the shell read it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Command {
    pub kind: CommandKind,
    /// The command names a rule, and the pinned signature of the format
    /// has a rule of that name. Read for the kinds of step only.
    pub rule_pinned: bool,
    /// The formula of the command has no free variable, and nothing that
    /// the checker computes a term from. Read for the assumptions only.
    pub closed: bool,
    /// The command stands inside a scope that an `assume-push` opened and
    /// no `step-pop` has closed. Read for `assume` only.
    pub nested: bool,
}

/// A command of the supported fragment of a format (R5.2): for CPC
/// `assume` of a closed formula outside every scope, `assume-push` of a
/// closed formula, and `step` and `step-pop` with a pinned rule.
#[logic(open)]
pub fn allowed(format: Format, c: Command) -> bool {
    pearlite! {
        match format {
            Format::Cpc => match c.kind {
                CommandKind::Assume => c.closed && !c.nested,
                CommandKind::AssumePush => c.closed,
                CommandKind::Step => c.rule_pinned,
                CommandKind::StepPop => c.rule_pinned,
                CommandKind::Other => false,
            },
        }
    }
}

/// Whether one command is in the supported fragment of the format.
#[ensures(result == allowed(format, c))]
pub fn command_ok(format: Format, c: Command) -> bool {
    match format {
        Format::Cpc => match c.kind {
            CommandKind::Assume => c.closed && !c.nested,
            CommandKind::AssumePush => c.closed,
            CommandKind::Step | CommandKind::StepPop => c.rule_pinned,
            CommandKind::Other => false,
        },
    }
}

/// The supported-fragment check (P5.2.11): every command is allowed. A
/// certificate that fails it is not given to the checker, and its Result
/// stays unchecked with the reason banned command (R5.3 criterion 19).
#[ensures(result == forall<i> 0 <= i && i < commands@.len() ==> allowed(format, commands[i]))]
pub fn fragment_ok(format: Format, commands: &[Command]) -> bool {
    let mut i = 0;
    #[invariant(i@ <= commands@.len())]
    #[invariant(forall<j> 0 <= j && j < i@ ==> allowed(format, commands[j]))]
    while i < commands.len() {
        if !command_ok(format, commands[i]) {
            return false;
        }
        i += 1;
    }
    true
}
