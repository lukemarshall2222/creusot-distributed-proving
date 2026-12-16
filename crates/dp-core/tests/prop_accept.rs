// Feature: creusot-distributed-proving, Property 3: Accepted Results are bound to the local print, the submission and an authentic Worker
// P-ID: P1.3.1, P1.3.2, P1.3.4, P1.3.5, P1.3.6, P1.3.7, P1.3.8, P1.3.9, P1.3.10, P1.3.11, P1.4.4, P1.7.2

//! Tests of `accept_result`, `accept_remote` and `decide`: a Result is
//! accepted only when every fact holds, each fact alone decides, and what
//! is not accepted proves nothing. The umbrella test of Property 3 signs
//! real Results, registries and revocations, and takes the facts from the
//! Front_End's own `accept.rs`.

use std::collections::BTreeSet;

use dp_core::{
    calibration::limits_match,
    frontend::{decide, Decision, Evidence},
    labels::ProverAnswer,
    verdict::{
        accept_remote, accept_result, ends_job, label, registry_in_use, Acceptance, Context, Hash, HeldRegistry, Label,
        RemoteFacts, ResultFields, UnpatchedSolver,
    },
};
use dp_formats::{cluster::Operation, hash::imports_hash};
use dp_frontend::accept::{core_hash, result_facts, Authority};
use dp_testkit::gen::result::{arrival, mutate, operator, Arrival, FIELDS, JOB, MICROS, PROVER, SEED, TASK};
use proptest::{prelude::*, strategy::ValueTree};

fn h(n: u64) -> Hash {
    Hash { w0: n, w1: n.rotate_left(7), w2: !n, w3: 3 }
}

fn fields(task: u64) -> ResultFields {
    ResultFields {
        answer: ProverAnswer::Valid,
        task_hash: h(task),
        partition: false,
        imports: 0,
        imports_hash: h(0),
        prover: 1,
        version: 1,
        binary_hash: h(1),
    }
}

fn context(local_task: u64, task_count: u64) -> Context {
    Context {
        certify_all: false,
        import_mark: false,
        local_task_hash: h(local_task),
        task_count,
        empty_imports_hash: h(0),
        local_binary_mismatch: false,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
    }
}

fn facts(bits: u32) -> RemoteFacts {
    let bit = |i: u32| bits & (1 << i) != 0;
    RemoteFacts {
        signature_valid: bit(0),
        registered: bit(1),
        revoked: !bit(2),
        submitted: bit(3),
        limits_consistent: bit(4),
        imports_consistent: bit(5),
    }
}

const ALL: u32 = (1 << 6) - 1;

#[test]
fn a_remote_result_is_accepted_only_with_every_fact() {
    for bits in 0..=ALL {
        for (task, count) in [(7, 1), (8, 1), (7, 0), (7, 2)] {
            let bound = task == 7 && count == 1;
            let got = accept_remote(fields(task), &context(7, count), facts(bits));
            assert_eq!(got == Acceptance::Accepted, bits == ALL && bound, "{bits:06b} task {task} count {count}");
        }
    }
}

#[test]
fn each_missing_fact_has_its_reason() {
    let reason = |missing: u32| accept_remote(fields(7), &context(7, 1), facts(ALL & !(1 << missing)));
    assert_eq!(reason(0), Acceptance::BadSignature);
    assert_eq!(reason(1), Acceptance::UnknownWorker);
    assert_eq!(reason(2), Acceptance::UnknownWorker); // revoked
    assert_eq!(reason(3), Acceptance::NotSubmitted);
    assert_eq!(reason(4), Acceptance::LimitMismatch);
    assert_eq!(reason(5), Acceptance::WrongImportsHash);
    assert_eq!(accept_remote(fields(8), &context(7, 1), facts(ALL)), Acceptance::WrongTaskHash);
    assert_eq!(accept_remote(fields(7), &context(7, 2), facts(ALL)), Acceptance::NotOneTask);
    assert_eq!(accept_result(fields(8), &context(7, 1)), Acceptance::WrongTaskHash);
    assert_eq!(accept_result(fields(7), &context(7, 0)), Acceptance::NotOneTask);
    assert_eq!(accept_result(fields(7), &context(7, 1)), Acceptance::Accepted);
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_accept", 500))]

    /// A Task_Hash that differs from the local one in any word is not
    /// accepted (P1.3.1).
    #[test]
    fn any_difference_of_the_task_hash_is_a_discard(word in 0usize..4, change in 1u64..) {
        let mut r = fields(7);
        match word {
            0 => r.task_hash.w0 ^= change,
            1 => r.task_hash.w1 ^= change,
            2 => r.task_hash.w2 ^= change,
            _ => r.task_hash.w3 ^= change,
        }
        prop_assert_eq!(accept_result(r, &context(7, 1)), Acceptance::WrongTaskHash);
        prop_assert_eq!(accept_remote(r, &context(7, 1), facts(ALL)), Acceptance::WrongTaskHash);
    }

    /// `decide` gives a proof only for an accepted Result that is
    /// standalone; a discard carries the reason of the acceptance, and a
    /// Result that is not accepted is never labelled (P1.3.4, P7.1.1).
    #[test]
    fn nothing_that_is_discarded_proves(
        bits in 0u32..=ALL,
        remote in any::<bool>(),
        task in prop_oneof![3 => Just(7u64), 1 => Just(8u64)],
        count in prop_oneof![4 => Just(1u64), 1 => Just(0u64), 1 => Just(2u64)],
        valid in prop::bool::weighted(0.8),
        pinned in prop::bool::weighted(0.8),
    ) {
        let mut r = fields(task);
        r.answer = if valid { ProverAnswer::Valid } else { ProverAnswer::Unknown };
        if !pinned {
            r.binary_hash = h(9);
        }
        let ctx = context(7, count);
        let evidence = Evidence { fields: r, local_task_hash: ctx.local_task_hash, task_count: count, binary_mismatch: false };
        let remote_facts = remote.then(|| facts(bits));
        let acceptance = match remote_facts {
            Some(f) => accept_remote(r, &ctx, f),
            None => accept_result(r, &ctx),
        };
        match decide(evidence, &ctx, remote_facts) {
            Decision::Discarded(reason) => {
                prop_assert_ne!(acceptance, Acceptance::Accepted);
                prop_assert_eq!(reason, acceptance);
            }
            Decision::Proved => {
                prop_assert_eq!(acceptance, Acceptance::Accepted);
                prop_assert!(valid && pinned && task == 7 && count == 1);
                prop_assert!(!remote || bits == ALL);
                prop_assert_eq!(dp_core::verdict::label(r, &ctx), Label::ProvedStandalone);
            }
            Decision::Lost(_) => {
                prop_assert_eq!(acceptance, Acceptance::Accepted);
                prop_assert!(!(valid && pinned));
            }
        }
    }
    // P-ID: P1.3.9, P1.3.11
    /// The registry in use is the newest one that the operator signed, and
    /// the order of arrival does not matter.
    #[test]
    fn the_newest_signed_registry_is_in_use(
        held in prop::collection::vec((0u64..6, any::<bool>()), 0..6), order in any::<prop::sample::Index>(),
    ) {
        let held: Vec<HeldRegistry> = held.into_iter().map(|(version, signed)| HeldRegistry { version, signed }).collect();
        let newest = held.iter().filter(|r| r.signed).map(|r| r.version).max();
        let version = |of: &[HeldRegistry]| registry_in_use(of).map(|k| {
            assert!(of[k].signed, "an unsigned registry is in use");
            of[k].version
        });
        prop_assert_eq!(version(&held), newest);
        let mut other = held.clone();
        if !other.is_empty() {
            let by = order.index(other.len());
            other.rotate_left(by);
        }
        prop_assert_eq!(version(&other), newest);
        // One after the other, as the Front_End hears of them.
        let mut in_use: Option<HeldRegistry> = None;
        for arrived in &held {
            let both: Vec<HeldRegistry> = in_use.iter().chain([arrived]).copied().collect();
            in_use = registry_in_use(&both).map(|k| both[k]);
        }
        prop_assert_eq!(in_use.map(|r| r.version), newest);
    }

    /// The umbrella of Property 3.
    #[test]
    fn property_3_result_binding(arrival in arrival(), which in 0u8..FIELDS) {
        let (got, facts, wanted) = decide_arrival(&arrival);
        prop_assert_eq!(got == Acceptance::Accepted, wanted.accepted, "{:?}", got);
        prop_assert_eq!(ends_job(facts), wanted.ends, "{:?}", facts);
        if wanted.accepted {
            // P1.3.8: no field of it can be changed.
            let mut changed = arrival.clone();
            changed.result.fields = mutate(&changed.result.fields, which);
            changed.untouched = false;
            let (got, facts, _) = decide_arrival(&changed);
            prop_assert!(got != Acceptance::Accepted && !ends_job(facts), "field {} of an accepted Result was changed", which);
        }
    }
}

struct Wanted {
    accepted: bool,
    ends: bool,
}

/// What the Front_End makes of the arrival, and what the requirements say,
/// from the flags of the generator and the plain fields.
fn decide_arrival(a: &Arrival) -> (Acceptance, RemoteFacts, Wanted) {
    let mut authority = Authority::new(Some(operator().verifying_key()));
    for registry in &a.registries {
        authority.registry_arrived(&registry.file);
    }
    for (command, _) in &a.commands {
        authority.revocation_arrived(command);
    }
    let f = &a.result.fields;
    let submitted = f.job_id == JOB && f.prover == PROVER && f.seed == SEED;
    let facts = RemoteFacts {
        limits_consistent: limits_match(MICROS, MICROS, f.velocity, f.local_micros),
        ..result_facts(&a.result, &authority, submitted)
    };
    let r = ResultFields {
        answer: ProverAnswer::Valid,
        task_hash: core_hash(f.task_hash),
        partition: false,
        imports: 0,
        imports_hash: core_hash(f.imports_hash),
        prover: 1,
        version: 1,
        binary_hash: core_hash(f.binary_hash),
    };
    let ctx = Context {
        local_task_hash: core_hash(TASK),
        task_count: a.task_count,
        empty_imports_hash: core_hash(imports_hash(&[])),
        ..context(7, 1)
    };
    let got = accept_remote(r, &ctx, facts);
    // P1.3.5: the Lock_File does not list this binary, so the Result is a
    // Lemma_Dependent_Result and proves nothing by itself.
    assert_eq!(label(r, &ctx), Label::NonProof(dp_core::labels::Outcome::Unchecked));

    // P1.3.9, P1.3.11: the newest registry with the operator's signature.
    let registry = a.registries.iter().filter(|r| r.signed).max_by_key(|r| r.version);
    let key = registry.and_then(|r| r.keys.iter().find(|(w, _)| *w == f.worker)).map(|(_, k)| *k);
    let revoked: BTreeSet<&str> = a
        .commands
        .iter()
        .filter(|(c, signed)| *signed && c.operation == Operation::Revoke)
        .map(|(c, _)| c.worker.as_str())
        .collect();
    let authentic = key == Some(a.signed_with) && a.untouched;
    let ends = authentic && submitted;
    let limits = u128::from(f.local_micros) == u128::from(MICROS) * u128::from(f.velocity) / 1_000_000;
    let accepted = ends
        && !revoked.contains(f.worker.as_str())
        && limits
        && f.imports_hash == imports_hash(&[])
        && f.task_hash == TASK
        && a.task_count == 1;
    (got, facts, Wanted { accepted, ends })
}

/// The arrivals are accepted often enough, refused for every reason, and
/// some refused ones end their Job.
#[test]
fn the_generated_arrivals_reach_every_decision() {
    let mut runner = proptest::test_runner::TestRunner::deterministic();
    let (mut reasons, mut revoked) = (std::collections::BTreeMap::<String, u64>::new(), 0);
    for _ in 0..2000 {
        let (got, facts, _) = decide_arrival(&arrival().new_tree(&mut runner).unwrap().current());
        *reasons.entry(format!("{got:?}")).or_default() += 1;
        revoked += u64::from(facts.revoked && ends_job(facts));
    }
    for reason in [
        "Accepted", "WrongTaskHash", "NotOneTask", "BadSignature", "UnknownWorker", "NotSubmitted", "LimitMismatch",
        "WrongImportsHash",
    ] {
        assert!(reasons.get(reason).is_some_and(|n| *n >= 20), "{reason}: {reasons:?}");
    }
    assert!(revoked >= 20, "{revoked}");
}
