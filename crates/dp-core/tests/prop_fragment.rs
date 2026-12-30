// Feature: creusot-distributed-proving, Property 25: Certificates stay inside the supported fragment
// P-ID: P5.2.11, P5.3.1

//! `fragment_ok` over generated command lists: it holds exactly when every
//! command is a proof command of CPC, every step names a pinned rule,
//! every assumption is of a closed formula and no `assume` stands in a
//! scope; one banned command anywhere fails the whole list.

use dp_core::fragment::{command_ok, fragment_ok, Command, CommandKind, Format};
use dp_testkit::gen::proofs::{arb_command, KINDS};
use proptest::prelude::*;

/// A command of the fragment of `format`.
fn good(format: Format) -> BoxedStrategy<Command> {
    let any_rule = |kind, closed: bool, nested: Option<bool>| {
        (any::<bool>(), any::<bool>())
            .prop_map(move |(rule_pinned, n)| Command { kind, rule_pinned, closed, nested: nested.unwrap_or(n) })
    };
    let pinned = |kind| (any::<bool>(), any::<bool>()).prop_map(move |(closed, nested)| Command { kind, rule_pinned: true, closed, nested });
    match format {
        Format::Cpc => prop_oneof![
            any_rule(CommandKind::Assume, true, Some(false)),
            any_rule(CommandKind::AssumePush, true, None),
            pinned(CommandKind::Step),
            pinned(CommandKind::StepPop),
        ]
        .boxed(),
    }
}

/// A command outside it.
fn banned(format: Format) -> BoxedStrategy<Command> {
    let with = |kind, rule_pinned: Option<bool>, closed: Option<bool>, nested: Option<bool>| {
        (any::<bool>(), any::<bool>(), any::<bool>()).prop_map(move |(r, c, n)| Command {
            kind,
            rule_pinned: rule_pinned.unwrap_or(r),
            closed: closed.unwrap_or(c),
            nested: nested.unwrap_or(n),
        })
    };
    match format {
        Format::Cpc => prop_oneof![
            with(CommandKind::Other, None, None, None),
            with(CommandKind::Step, Some(false), None, None),
            with(CommandKind::StepPop, Some(false), None, None),
            // An assumption of a formula that is not closed, and an
            // `assume` inside a scope.
            with(CommandKind::Assume, None, Some(false), None),
            with(CommandKind::AssumePush, None, Some(false), None),
            with(CommandKind::Assume, None, None, Some(true)),
        ]
        .boxed(),
    }
}

/// The allow-lists of R5.2, restated without dp-core.
fn allowed(format: Format, c: &Command) -> bool {
    match (format, c.kind) {
        (Format::Cpc, CommandKind::Assume) => c.closed && !c.nested,
        (Format::Cpc, CommandKind::AssumePush) => c.closed,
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
            for bits in 0..8u8 {
                let c = Command { kind, rule_pinned: bits & 1 != 0, closed: bits & 2 != 0, nested: bits & 4 != 0 };
                assert_eq!(command_ok(format, c), allowed(format, &c), "{format:?} {c:?}");
                assert_eq!(fragment_ok(format, &[c]), allowed(format, &c), "{format:?} {c:?}");
            }
        }
        assert!(fragment_ok(format, &[]));
    }
    // A scope needs no rule to open, and one to close.
    let open = Command { kind: CommandKind::AssumePush, rule_pinned: false, closed: true, nested: false };
    let close = Command { kind: CommandKind::StepPop, rule_pinned: false, closed: true, nested: true };
    assert!(command_ok(Format::Cpc, open) && !command_ok(Format::Cpc, close));
    // An assumption about a free variable opens no scope, and an `assume`
    // stands in none (found 2026-12-22: the pinned checker says `correct`
    // to a proof of false from nothing with either).
    let free = Command { closed: false, ..open };
    let inside = Command { kind: CommandKind::Assume, rule_pinned: false, closed: true, nested: true };
    let outside = Command { nested: false, ..inside };
    assert!(!command_ok(Format::Cpc, free) && !command_ok(Format::Cpc, inside) && command_ok(Format::Cpc, outside));
    assert!(!command_ok(Format::Cpc, Command { closed: false, ..outside }));
}
