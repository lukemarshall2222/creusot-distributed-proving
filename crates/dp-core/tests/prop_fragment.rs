// Feature: creusot-distributed-proving, Property 25: Certificates stay inside the supported fragment
// P-ID: P5.2.11, P5.3.1

//! `fragment_ok` over generated command lists: it holds exactly when every
//! command is a proof command of CPC and every step names a pinned
//! rule; one banned command anywhere fails the whole list.

use dp_core::fragment::{command_ok, fragment_ok, Command, CommandKind, Format};
use dp_testkit::gen::proofs::{arb_command, KINDS};
use proptest::prelude::*;

/// A command of the fragment of `format`.
fn good(format: Format) -> BoxedStrategy<Command> {
    let free = |kind| any::<bool>().prop_map(move |rule_pinned| Command { kind, rule_pinned });
    let pinned = |kind| Just(Command { kind, rule_pinned: true });
    match format {
        Format::Cpc => prop_oneof![
            free(CommandKind::Assume),
            free(CommandKind::AssumePush),
            pinned(CommandKind::Step),
            pinned(CommandKind::StepPop),
        ]
        .boxed(),
    }
}

/// A command outside it.
fn banned(format: Format) -> BoxedStrategy<Command> {
    let free = |kind| any::<bool>().prop_map(move |rule_pinned| Command { kind, rule_pinned });
    let unpinned = |kind| Just(Command { kind, rule_pinned: false });
    match format {
        Format::Cpc => prop_oneof![
            free(CommandKind::Other),
            unpinned(CommandKind::Step),
            unpinned(CommandKind::StepPop),
        ]
        .boxed(),
    }
}

/// The allow-lists of R5.2, restated without dp-core.
fn allowed(format: Format, c: &Command) -> bool {
    match (format, c.kind) {
        (Format::Cpc, CommandKind::Assume | CommandKind::AssumePush) => true,
        (Format::Cpc, CommandKind::Step | CommandKind::StepPop) => c.rule_pinned,
        (Format::Cpc, CommandKind::Other) => false,
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_fragment", 1000))]

    #[test]
    fn the_check_holds_exactly_when_every_command_is_allowed(
        format in Just(Format::Cpc),
        commands in proptest::collection::vec(arb_command(), 0..40),
    ) {
        prop_assert_eq!(fragment_ok(format, &commands), commands.iter().all(|c| allowed(format, c)));
        for c in &commands {
            prop_assert_eq!(command_ok(format, *c), allowed(format, c));
        }
    }

    #[test]
    fn a_list_of_good_commands_passes(
        (format, commands) in Just(Format::Cpc).prop_flat_map(|f| (Just(f), proptest::collection::vec(good(f), 0..40))),
    ) {
        prop_assert!(fragment_ok(format, &commands));
    }

    // One banned command, wherever it stands, fails the list.
    #[test]
    fn one_banned_command_anywhere_fails_the_list(
        (format, commands, bad) in Just(Format::Cpc)
            .prop_flat_map(|f| (Just(f), proptest::collection::vec(good(f), 0..40), banned(f))),
        at in any::<prop::sample::Index>(),
    ) {
        let mut commands = commands;
        let at = at.index(commands.len() + 1);
        commands.insert(at, bad);
        prop_assert!(!fragment_ok(format, &commands));
        // Without it the list passes again.
        commands.remove(at);
        prop_assert!(fragment_ok(format, &commands));
    }
}

#[test]
fn every_kind_is_decided() {
    for format in [Format::Cpc] {
        for kind in KINDS {
            for rule_pinned in [false, true] {
                let c = Command { kind, rule_pinned };
                assert_eq!(command_ok(format, c), allowed(format, &c), "{format:?} {c:?}");
                assert_eq!(fragment_ok(format, &[c]), allowed(format, &c), "{format:?} {c:?}");
            }
        }
        assert!(fragment_ok(format, &[]));
    }
    // A scope needs no rule to open, and one to close.
    let open = Command { kind: CommandKind::AssumePush, rule_pinned: false };
    let close = Command { kind: CommandKind::StepPop, rule_pinned: false };
    assert!(command_ok(Format::Cpc, open) && !command_ok(Format::Cpc, close));
}
