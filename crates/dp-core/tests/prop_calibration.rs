// Feature: creusot-distributed-proving, Property 7: Calibration scaling is exact, monotone and never overflows
// Feature: creusot-distributed-proving, Property 8: Coordinator protocol safety
// P-ID: P1.4.1, P1.4.2, P1.4.3, P1.4.4, P1.4.6

//! Tests of Calibrations (R1.4): the local time limit of a reference limit
//! on a machine of a given velocity; what the Coordinator machine assigns,
//! to whom and with which limit, over generated runs of it; and which
//! Results the Front_End accepts by their time limits.

use std::collections::{BTreeMap, BTreeSet};

use dp_core::{
    calibration::{calibration_ok, limits_match, scale},
    coord::{self, Coordinator, Effect, Input, Offer},
    frontend::{self, FrontEnd},
    machine::{LogEntry, Machine},
    trace::TlaAction,
    verdict::{Acceptance, Hash},
};
use dp_testkit::gen::{coordinator_ops, session_events::{evidence, h}};
use proptest::{prelude::*, test_runner::TestCaseError};

/// The definition, in arithmetic that cannot overflow.
fn reference(micros: u64, velocity: u64) -> u64 {
    let exact = u128::from(micros) * u128::from(velocity) / 1_000_000;
    u64::try_from(exact).unwrap_or(u64::MAX)
}

fn value() -> impl Strategy<Value = u64> {
    prop_oneof![
        3 => 0u64..10_000_000,
        2 => any::<u64>(),
        1 => (0u32..64).prop_map(|s| 1u64 << s),
        1 => (0u32..64, 0u64..3).prop_map(|(s, d)| (1u64 << s).wrapping_sub(d)),
        1 => Just(u64::MAX),
        1 => Just(1_000_000u64),
    ]
}

#[test]
fn the_reference_machine_keeps_every_limit() {
    for micros in [0, 1, 999_999, 1_000_000, 1_000_001, u64::MAX / 2, u64::MAX] {
        assert_eq!(scale(micros, 1_000_000), micros);
        assert_eq!(scale(micros, 0), 0);
    }
    assert_eq!(scale(1_000_000, 2_500_000), 2_500_000);
    assert_eq!(scale(3, 500_000), 1); // rounded down
    assert_eq!(scale(u64::MAX, 2_000_000), u64::MAX); // the largest time
    // At the edges of the two overflow checks: the whole seconds times the
    // velocity just fit, and do not.
    assert_eq!(scale(1_000_000, 1 << 63), 1 << 63);
    assert_eq!(scale(2_000_000, 1 << 63), u64::MAX);
    assert_eq!(scale(1_000_000, u64::MAX), u64::MAX);
    assert_eq!(scale(1_999_999, u64::MAX), u64::MAX);
    assert_eq!(scale(999_999, u64::MAX), reference(999_999, u64::MAX));
    assert_eq!(scale(3_000_000, u64::MAX / 3), u64::MAX / 3 * 3);
    assert_eq!(scale(3_000_001, u64::MAX / 3), reference(3_000_001, u64::MAX / 3));
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_calibration", 2000))]

    #[test]
    fn scale_is_the_rounded_down_product_or_the_largest_time(micros in value(), velocity in value()) {
        prop_assert_eq!(scale(micros, velocity), reference(micros, velocity));
    }

    /// P1.4.3: a longer reference limit never gives a shorter local limit,
    /// nor does a slower machine.
    #[test]
    fn scale_is_monotone(a in value(), b in value(), velocity in value()) {
        let (low, high) = (a.min(b), a.max(b));
        prop_assert!(scale(low, velocity) <= scale(high, velocity));
        prop_assert!(scale(velocity, low) <= scale(velocity, high));
    }
}

/// The Calibration with which the offer lets a Worker run a Job for
/// `prover`, from the text of R1.1 criterion 4 and R1.4 criterion 3: the
/// first positive one with a listed binary.
fn usable(offers: &[Offer], prover: u64, listed: &[Hash]) -> Option<u64> {
    offers.iter().filter(|o| o.prover == prover && listed.contains(&o.binary)).find_map(|o| o.velocity.filter(|v| *v > 0))
}

/// What a run did, so that a test can see that it did something.
#[derive(Default, Debug)]
struct Seen {
    assigned: u64,
    reported: u64,
    /// Reports although a Worker has the prover and a listed binary: only
    /// its Calibration was missing or zero.
    reported_for_calibration: u64,
    discarded_copies: u64,
}

/// Runs the Coordinator and checks P1.4.1, P1.4.2 and P1.4.6 at every step,
/// from the offers and submissions that it was sent.
fn check_run(inputs: &[Input]) -> Result<Seen, TestCaseError> {
    let mut state = Coordinator::init(&coord::Config {
        silence_limit: 1_000_000, front_end_silence: 1_000_000, beat_period: 1_000_000, retries: 2, serial: 0, incarnation: 1, registry: Vec::new(),
    });
    let mut seen = Seen::default();
    // The last offer of each connection, and each Job as it was submitted.
    let mut offers: BTreeMap<u64, Vec<Offer>> = BTreeMap::new();
    let mut jobs: BTreeMap<(u64, u64), (u64, Vec<Hash>, u64)> = BTreeMap::new();
    // The queued Jobs whose Front_End knows that no Worker is eligible.
    let mut told: BTreeSet<(u64, u64)> = BTreeSet::new();
    for input in inputs {
        let before = state.clone();
        let out = coord::step(state, input.clone());
        state = out.state;
        match input {
            Input::WorkerHello { peer, offers: offer, .. } if out.action == TlaAction::WorkerJoined => {
                offers.insert(*peer, offer.clone());
            }
            Input::Submit { peer, job, prover, listed, micros, .. } if out.action == TlaAction::Submit => {
                jobs.insert((*peer, *job), (*prover, listed.clone(), *micros));
            }
            _ => {}
        }
        seen.discarded_copies += u64::from(out.action == TlaAction::Discard && state == before);
        for effect in &out.effects {
            match effect {
                Effect::Assign { worker, job, local_micros, velocity } => {
                    // The machine's own record says whose Job it is.
                    let assigned = state.workers.iter().find(|w| w.peer == *worker).and_then(|w| w.busy.as_ref());
                    let assigned = assigned.expect("the Worker has the Job");
                    prop_assert_eq!(assigned.id, *job);
                    let (prover, listed, micros) = &jobs[&(assigned.front_end, *job)];
                    prop_assert_eq!((&assigned.prover, &assigned.listed, &assigned.micros), (prover, listed, micros));
                    let calibration = usable(&offers[worker], *prover, listed);
                    prop_assert!(calibration.is_some(), "P1.4.2: assigned without a usable offer: {:?}", offers[worker]);
                    prop_assert_eq!(calibration, Some(*velocity));
                    prop_assert_eq!(*local_micros, scale(*micros, *velocity), "P1.4.1");
                    told.remove(&(assigned.front_end, *job));
                    seen.assigned += 1;
                }
                Effect::NoEligible { front_end, job } => {
                    let queued = state.queue.iter().any(|j| j.front_end == *front_end && j.id == *job);
                    prop_assert!(queued, "a Job without an eligible Worker left the queue");
                    prop_assert!(told.insert((*front_end, *job)), "the Front_End was told twice");
                    seen.reported += 1;
                }
                _ => {}
            }
        }
        // P1.4.6: exactly the queued Jobs that no Worker in service can run
        // are the ones that the Front_End was told of.
        let in_service: Vec<u64> =
            state.workers.iter().filter(|w| coord::eligible(&state.registry, w)).map(|w| w.peer).collect();
        for job in &state.queue {
            let id = (job.front_end, job.id);
            let runs = in_service.iter().any(|p| usable(&offers[p], job.prover, &job.listed).is_some());
            if runs {
                // Somebody can run it now: the next time is told again.
                told.remove(&id);
            }
            prop_assert_eq!(told.contains(&id), !runs, "the Job {:?}", id);
            let only_calibration = in_service
                .iter()
                .any(|p| offers[p].iter().any(|o| o.prover == job.prover && job.listed.contains(&o.binary)));
            seen.reported_for_calibration += u64::from(!runs && only_calibration);
        }
        told.retain(|(front_end, job)| state.queue.iter().any(|j| j.front_end == *front_end && j.id == *job));
    }
    Ok(seen)
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_calibration_runs", 1000))]

    // P-ID: P1.4.1, P1.4.2, P1.4.6
    #[test]
    fn jobs_go_to_calibrated_workers_with_the_scaled_limit(inputs in coordinator_ops::run()) {
        check_run(&inputs)?;
    }

    // P-ID: P1.4.2
    #[test]
    fn a_calibration_is_usable_exactly_when_it_is_positive(calibration in prop::option::of(prop_oneof![0u64..3, any::<u64>()])) {
        prop_assert_eq!(calibration_ok(calibration), calibration.unwrap_or(0) != 0);
    }

    // P-ID: P1.4.4
    #[test]
    fn the_limits_of_a_result_match_only_as_submitted_and_scaled(
        submitted in value(), reference in value(), velocity in value(), local in value(),
        (same_reference, same_local) in any::<(bool, bool)>(),
    ) {
        let reference = if same_reference { submitted } else { reference };
        let local = if same_local { scale(submitted, velocity) } else { local };
        prop_assert_eq!(
            limits_match(submitted, reference, velocity, local),
            velocity != 0 && reference == submitted && local == self::reference(submitted, velocity)
        );
    }

    /// P1.4.4: the Front_End discards an authentic Result whose local limit
    /// is not the scaling of the submitted limit with the Calibration that
    /// its Worker signed, so nothing of it is stored; any other Result is
    /// not discarded for its limits.
    #[test]
    fn a_result_with_other_limits_is_rejected(
        e in evidence(),
        micros in 1u64..1_000,
        velocity in prop_oneof![Just(0u64), Just(1_000_000u64), 1u64..5_000_000],
        wrong in prop::option::of(0u64..5_000),
    ) {
        let local_micros = wrong.unwrap_or(scale(micros, velocity));
        let mut state = FrontEnd::init(&frontend::Config { partitioning: false,
            local_jobs: 1, seeds: 1, portfolio: 0, hardness: dp_core::race::HardnessRule::EveryEscalated, max_open: usize::MAX, race_limit: 0, fast_remote: false, job_margin: 10, goal_limit: 0, cert_limits: dp_core::certification::Limits { proof: 0, check: 0 }, local_racer: false, certify: false,
            silence_limit: 0, beat_period: u64::MAX, certify_all: false, fallback_unresolved: false,
            stop_on_invalid: false,
            unpatched: vec![dp_core::verdict::UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
            empty_imports_hash: h(0),
            sharing: false,
        });
        let mut log = Vec::new();
        for input in [
            frontend::Input::SessionStart { now: 0, cluster: true },
            frontend::Input::GoalAnnounced { now: 0, goal: 1 },
            frontend::Input::ProverCall { now: 0, rid: 1, goal: 1, prover: 1, pass: frontend::Pass::Later, micros },
            frontend::Input::PrintFacts { now: 0, rid: 1, task_count: 1 },
            frontend::Input::RemoteResult {
                now: 0, rid: 1, seed: 0, prover: 1, evidence: e, signature_valid: true, registered: true,
                revoked: false, velocity, reference_micros: micros, local_micros, imports_consistent: true,
            },
        ] {
            let out = frontend::step(state, input);
            state = out.state;
            log = out.log;
        }
        let matches = velocity > 0 && local_micros == scale(micros, velocity);
        let rejected = matches!(log[..], [LogEntry::Rejected { reason: Acceptance::LimitMismatch, .. }]);
        // A Result for another task or of a split print is rejected for that.
        let bound = !matches!(log[..], [LogEntry::Rejected { reason, .. }] if reason != Acceptance::LimitMismatch);
        prop_assert!(!rejected || !matches);
        prop_assert!(matches || rejected || !bound, "{:?}", log);
        prop_assert!(matches || state.verdicts.entries.is_empty());
    }
}

/// The generated runs reach what the properties are about.
#[test]
fn the_generated_runs_assign_report_and_discard() {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let mut total = Seen::default();
    for _ in 0..300 {
        let seen = check_run(&coordinator_ops::run().new_tree(&mut runner).unwrap().current()).unwrap();
        total.assigned += seen.assigned;
        total.reported += seen.reported;
        total.reported_for_calibration += seen.reported_for_calibration;
        total.discarded_copies += seen.discarded_copies;
    }
    assert!(total.assigned > 200 && total.reported > 200 && total.reported_for_calibration > 30, "{total:?}");
    assert!(total.discarded_copies > 100, "{total:?}");
}
