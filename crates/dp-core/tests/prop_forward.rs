// Feature: creusot-distributed-proving, Property 20: Lemmas flow only within their scope
// P-ID: P3.1.2, P4.2.2, P3.1.10

//! The forwarding rule of the Lemma_Pool over generated Job registrations
//! (R3.1 criteria 3 and 11 to 13): `forward_ok` is the function that
//! criterion 3 states for two Jobs of one Goal_Version; a Lemma_Pool
//! forwards a stored Lemma to every registered Job that the rule allows and
//! to no other; and nothing is forwarded to a Job after its end.
//!
//! This is the forwarding part of Property 20. The parts about a Worker's
//! deliveries come with the delivery handler, and the rule for
//! Sibling_Goals with cross-goal sharing.

use dp_core::{
    forward::{forward_ok, Registration},
    pool::{self, Config, Effect, Input, Kind, Received, State},
    trace::TlaAction,
};
use proptest::prelude::*;

/// Registrations from few values, so that two of them often agree.
fn arb_registration() -> impl Strategy<Value = Registration> {
    ((0u64..6, 0u64..2, 0u64..2, 0u64..2), (0u64..2, 0u64..2, proptest::option::of(0u64..2)), prop::bool::weighted(0.8)).prop_map(
        |((job, session, goal_version, base_task_hash), (driver, pipeline, group), import_mark)| Registration {
            job,
            session,
            goal_version,
            base_task_hash,
            driver,
            pipeline,
            group,
            import_mark,
        },
    )
}

/// R3.1 criterion 3 for one Goal_Version, restated without dp-core. An equal
/// base Task_Hash is the hash of one Printed_Goal under one Driver and one
/// Transformation_Pipeline; the registrations say all three, and a
/// Lemma_Pool that follows the rule asks for all three.
fn in_scope(a: &Registration, b: &Registration) -> bool {
    a.job != b.job
        && a.session == b.session
        && b.import_mark
        && a.goal_version == b.goal_version
        && a.base_task_hash == b.base_task_hash
        && a.driver == b.driver
        && a.pipeline == b.pipeline
}

const CONFIG: Config = Config { max_items: 3, max_lemma_bytes: 100, max_hint_bytes: 100, max_total_bytes: 1000, max_jobs: 4 };

fn arb_input() -> impl Strategy<Value = Input> {
    let item = (0u64..8, any::<bool>(), 0u64..6, 0u64..8).prop_map(|(id, lemma, job, content)| {
        Input::Item(Received {
            id,
            kind: if lemma { Kind::Lemma } else { Kind::Hint },
            job,
            text_size: 10,
            size: 20,
            parsed: true,
            id_matches: true,
            content,
        })
    });
    prop_oneof![
        4 => arb_registration().prop_map(Input::Register),
        4 => item,
        1 => (0u64..6).prop_map(|job| Input::JobEnd { job }),
        1 => (0u64..2).prop_map(|session| Input::SessionEnd { session }),
        1 => (0u64..2).prop_map(|session| Input::SessionDrop { session }),
        1 => (0u64..2, 0u64..8).prop_map(|(session, id)| Input::Read { session, id }),
        1 => Just(Input::Restart),
    ]
}

fn registration_of(state: &State, job: u64) -> Option<Registration> {
    state.jobs.iter().copied().find(|r| r.job == job)
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_forward", 1000))]

    /// Property 20, the forwarding part: whatever a Lemma_Pool was sent, an
    /// item that it forwards from Job a to Job b is a Lemma that it stored
    /// in this step, a and b are registered, differ and share the Session,
    /// b has the import mark, and both have the same Goal_Version and base
    /// Task_Hash (P3.1.2); so nothing goes to another Goal_Version
    /// (P4.2.2). Every registered Job that the rule allows gets the item,
    /// once, in the step that stores it (R3.1 criterion 11).
    #[test]
    fn property_20_lemma_scope(inputs in prop::collection::vec(arb_input(), 0..40)) {
        let mut state = pool::restart(&CONFIG);
        for input in inputs {
            let before = state.clone();
            let out = pool::step(state, input);
            state = out.state;
            let forwards: Vec<(u64, u64, u64)> = out
                .effects
                .iter()
                .filter_map(|e| match e {
                    Effect::Forward { session, id, to } => Some((*session, *id, *to)),
                    _ => None,
                })
                .collect();
            let Input::Item(r) = input else {
                prop_assert!(forwards.is_empty(), "{input:?} forwards {forwards:?}");
                continue;
            };
            if out.action != TlaAction::PoolStore || r.kind == Kind::Hint {
                prop_assert!(forwards.is_empty(), "{input:?} forwards {forwards:?}");
                continue;
            }
            // A stored item comes from a registered Job.
            let a = registration_of(&before, r.job).expect("the source of a stored item is registered");
            prop_assert_eq!(&state.jobs, &before.jobs);
            let mut expected = Vec::new();
            for b in &state.jobs {
                if in_scope(&a, b) {
                    prop_assert!(a.job != b.job && a.session == b.session && b.import_mark);
                    prop_assert!(a.goal_version == b.goal_version && a.base_task_hash == b.base_task_hash);
                    expected.push((a.session, r.id, b.job));
                }
            }
            prop_assert_eq!(forwards, expected);
        }
    }

    /// `forward_ok` is the restated rule.
    #[test]
    fn the_rule_is_the_stated_one(a in arb_registration(), b in arb_registration()) {
        prop_assert_eq!(forward_ok(&a, &b), in_scope(&a, &b));
    }

    /// From two Jobs in scope, a change of one fact of the registration of
    /// either ends it: the same Job, another Session, no import mark,
    /// another Goal_Version, base Task_Hash, Driver or pipeline. The sibling
    /// group and the import mark of the source do not matter.
    #[test]
    fn each_fact_is_needed(a in arb_registration(), job in 6u64..9, change in 0usize..9) {
        let b = Registration { job, import_mark: true, ..a };
        prop_assert!(forward_ok(&a, &b));
        let (changed, still) = match change {
            0 => (Registration { job: a.job, ..b }, false),
            1 => (Registration { session: b.session + 1, ..b }, false),
            2 => (Registration { import_mark: false, ..b }, false),
            3 => (Registration { goal_version: b.goal_version + 1, ..b }, false),
            4 => (Registration { base_task_hash: b.base_task_hash + 1, ..b }, false),
            5 => (Registration { driver: b.driver + 1, ..b }, false),
            6 => (Registration { pipeline: b.pipeline + 1, ..b }, false),
            7 => (Registration { group: Some(b.group.map_or(0, |g| g + 1)), ..b }, true),
            _ => (b, true),
        };
        prop_assert_eq!(forward_ok(&a, &changed), still);
        // The source needs no import mark of its own.
        let source = Registration { import_mark: !a.import_mark, ..a };
        prop_assert!(forward_ok(&source, &b));
    }

    /// After a Job-end message (R3.1 criterion 13), and after the end of the
    /// Session, nothing is forwarded to the Job.
    #[test]
    fn nothing_goes_to_an_ended_job(
        a in arb_registration(),
        ended_by_session in any::<bool>(),
        ids in prop::collection::vec(0u64..100, 1..4),
    ) {
        let b = Registration { job: a.job + 1, import_mark: true, ..a };
        let mut state = pool::restart(&CONFIG);
        for r in [a, b] {
            state = pool::step(state, Input::Register(r)).state;
        }
        prop_assert_eq!(state.jobs.len(), 2);
        let item = |id: u64, job: u64| {
            Input::Item(Received { id, kind: Kind::Lemma, job, text_size: 1, size: 1, parsed: true, id_matches: true, content: id })
        };
        let first = pool::step(state, item(1000, a.job));
        prop_assert_eq!(&first.effects[1..], &[Effect::Forward { session: a.session, id: 1000, to: b.job }][..]);
        state = first.state;
        if ended_by_session {
            // The Session of both: the registration of the source is gone too.
            state = pool::step(state, Input::SessionEnd { session: a.session }).state;
            state = pool::step(state, Input::Register(a)).state;
            prop_assert!(state.jobs.is_empty(), "a Job of an ended Session is not registered");
        } else {
            state = pool::step(state, Input::JobEnd { job: b.job }).state;
        }
        for id in ids {
            let out = pool::step(state, item(id, a.job));
            prop_assert!(out.effects.iter().all(|e| !matches!(e, Effect::Forward { .. })), "{:?}", out.effects);
            state = out.state;
        }
    }
}
