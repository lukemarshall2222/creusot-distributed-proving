//! `arb_session_events`: event sequences of the Front_End machine
//! (Properties 1, 6, 7 and 23): Goals, prover calls of both passes, print
//! facts, local runs and remote Results in any order, with evidence that
//! mostly satisfies the acceptance conditions and breaks each of them some
//! of the time, Jobs that were not run, cancelled calls, the loss of the
//! Cluster, ticks and the end of why3find.
//!
//! The context of the evidence: the pinned solver is prover 1, version 1,
//! with the binary hash `h(1)`; the local print of every Goal has the Task
//! hash `h(7)`; the hash of the empty import set is `h(0)`.

use dp_core::{
    frontend::{Evidence, Input, Pass, Run},
    labels::ProverAnswer,
    verdict::{CheckFacts, Hash, RemoteFacts, ResultFields},
};
use proptest::prelude::*;

/// A hash that stands for the number `n`.
pub fn h(n: u64) -> Hash {
    Hash { w0: n, w1: 0, w2: 0, w3: 0 }
}

/// Evidence that mostly satisfies R7.1 criterion 2, with each condition
/// broken some of the time.
pub fn evidence() -> impl Strategy<Value = Evidence> {
    (
        prop_oneof![
            4 => Just(ProverAnswer::Valid),
            1 => Just(ProverAnswer::Invalid),
            1 => Just(ProverAnswer::Timeout),
            1 => Just(ProverAnswer::Unknown),
            1 => Just(ProverAnswer::HighFailure),
        ],
        prop_oneof![6 => Just(7u64), 1 => Just(8u64)], // task hash; the local print is 7
        prop::bool::weighted(0.1),                     // partition
        prop_oneof![8 => Just(0u64), 1 => Just(1u64)], // imports
        prop_oneof![8 => Just(0u64), 1 => Just(5u64)], // imports hash
        prop_oneof![8 => Just(1u64), 1 => Just(2u64)], // prover
        prop_oneof![8 => Just(1u64), 1 => Just(2u64)], // version
        prop_oneof![8 => Just(1u64), 1 => Just(9u64)], // binary hash
        prop_oneof![8 => Just(1u64), 1 => Just(2u64)], // task count
        prop::bool::weighted(0.1),                     // binary mismatch
    )
        .prop_map(|(answer, task, partition, imports, imports_hash, prover, version, binary, task_count, binary_mismatch)| {
            Evidence {
                fields: ResultFields {
                    answer,
                    task_hash: h(task),
                    partition,
                    imports,
                    imports_hash: h(imports_hash),
                    prover,
                    version,
                    binary_hash: h(binary),
                },
                local_task_hash: h(7),
                task_count,
                binary_mismatch,
            }
        })
}

/// One input of the machine. Calls are the numbers 0 to 3, Goals 0 to 2,
/// seeds 0 to 3, and times stay below 60.
pub fn input() -> impl Strategy<Value = Input> {
    let rid = 0u64..4;
    let goal = 0u64..3;
    let seed = 0u64..4;
    let now = 0u64..60;
    prop_oneof![
        1 => (now.clone(), any::<bool>()).prop_map(|(now, cluster)| Input::SessionStart { now, cluster }),
        3 => (now.clone(), goal.clone()).prop_map(|(now, goal)| Input::GoalAnnounced { now, goal }),
        6 => (now.clone(), rid.clone(), goal, 1u64..3, any::<bool>(), prop_oneof![Just(5u64), Just(10u64)]).prop_map(
            |(now, rid, goal, prover, fast, micros)| Input::ProverCall {
                now, rid, goal, prover, pass: if fast { Pass::Fast } else { Pass::Later }, micros,
            }
        ),
        6 => (now.clone(), rid.clone(), prop_oneof![5 => Just(1u64), 1 => Just(0u64), 1 => Just(2u64)])
            .prop_map(|(now, rid, task_count)| Input::PrintFacts { now, rid, task_count }),
        6 => (now.clone(), rid.clone(), evidence()).prop_map(|(now, rid, evidence)| Input::LocalRun { now, rid, evidence }),
        8 => (now.clone(), rid.clone(), seed.clone(), 1u64..3, evidence(),
              prop::bool::weighted(0.85), prop::bool::weighted(0.85), prop::bool::weighted(0.1),
              prop_oneof![4 => Just(1_000_000u64), 1 => Just(2_000_000u64)],
              prop_oneof![
                  3 => Just((5u64, 5u64)), 3 => Just((10, 10)), 1 => Just((10, 20)), 1 => Just((5, 10)),
              ],
              prop::bool::weighted(0.9))
            .prop_map(|(now, rid, seed, prover, evidence, signature_valid, registered, revoked, velocity, (reference_micros, local_micros), imports_consistent)| Input::RemoteResult {
                now, rid, seed, prover, evidence, signature_valid, registered, revoked, velocity, reference_micros, local_micros, imports_consistent,
            }),
        2 => (now.clone(), rid.clone(), seed, any::<bool>()).prop_map(|(now, rid, seed, queued)| {
            if queued { Input::NoEligibleWorker { now, rid, seed } } else { Input::JobNotRun { now, rid, seed } }
        }),
        2 => (now.clone(), rid).prop_map(|(now, rid)| Input::CancelCall { now, rid }),
        1 => (now.clone(), 0u64..3, 0u64..3)
            .prop_map(|(now, connection, incarnation)| Input::ClusterJoined { now, connection, incarnation }),
        1 => now.clone().prop_map(|now| Input::ClusterLost { now }),
        2 => now.clone().prop_map(|now| Input::Tick { now }),
        1 => now.prop_map(|now| Input::Why3findDone { now }),
    ]
}

/// Starts most Sessions, so that most sequences do something.
pub fn session() -> impl Strategy<Value = Vec<Input>> {
    (any::<bool>(), proptest::collection::vec(input(), 0..80)).prop_map(|(cluster, mut inputs)| {
        // Every Goal is announced first, so that prover calls are accepted and
        // the sequences reach the states that matter.
        let mut all = vec![Input::SessionStart { now: 0, cluster }];
        all.extend((0..3).map(|goal| Input::GoalAnnounced { now: 0, goal }));
        all.append(&mut inputs);
        all
    })
}

/// The facts of a checker run: mostly an acceptance that certifies, with
/// each fact failing some of the time.
pub fn check_facts() -> impl Strategy<Value = CheckFacts> {
    let mostly = || prop::bool::weighted(0.93);
    let often = || prop::bool::weighted(0.97);
    (
        (mostly(), mostly(), mostly(), mostly(), mostly(), mostly(), mostly()),
        // The binding checks of the Front_End itself fail more rarely.
        (often(), often(), often(), often()),
    )
        .prop_map(
        |((produced, checker_pinned, signature_pinned, bound_to_local_print, accepted, complete, stored), (options_listed, assumptions_asserted, in_fragment, no_hole))| CheckFacts {
            produced,
            checker_pinned,
            signature_pinned,
            bound_to_local_print,
            accepted,
            complete,
            stored,
            options_listed,
            assumptions_asserted,
            in_fragment,
            no_hole,
        },
    )
}

/// The facts of a stored Result of a Worker, checked again in this Session.
pub fn remote_facts() -> impl Strategy<Value = RemoteFacts> {
    let mostly = || prop::bool::weighted(0.93);
    (mostly(), mostly(), prop::bool::weighted(0.07), mostly(), mostly(), mostly()).prop_map(
        |(signature_valid, registered, revoked, submitted, limits_consistent, imports_consistent)| RemoteFacts {
            signature_valid,
            registered,
            revoked,
            submitted,
            limits_consistent,
            imports_consistent,
        },
    )
}

/// One input of a Session with a Result_Cache and certification: those of
/// `input`, and cache hits of local and of Workers' entries with every
/// kind of evidence, the outcomes of checker runs, and signs of life of
/// the Coordinator.
pub fn full_input() -> impl Strategy<Value = Input> {
    let rid = 0u64..4;
    let now = 0u64..60;
    prop_oneof![
        12 => input(),
        3 => (now.clone(), rid.clone(), evidence(), prop::option::weighted(0.4, remote_facts()))
            .prop_map(|(now, rid, evidence, remote)| Input::CacheHit { now, rid, evidence, remote }),
        4 => (now.clone(), rid, prop_oneof![2 => Just(Run::Own), 1 => (0u64..4).prop_map(Run::Job)], check_facts())
            .prop_map(|(now, rid, run, facts)| Input::Certificate { now, rid, run, facts }),
        3 => (now.clone(), 0u64..4, prop_oneof![2 => Just(Run::Own), 1 => (0u64..4).prop_map(Run::Job)])
            .prop_map(|(now, rid, run)| Input::Proof { now, rid, run }),
        1 => now.clone().prop_map(|now| Input::ClusterHeard { now }),
        // An authentic Result of the first seed, run with the limit that
        // the reference Calibration gives: `input` alone seldom makes one
        // that every check of the Front_End lets through.
        3 => (now, 0u64..4, 1u64..3, evidence(), prop_oneof![Just(5u64), Just(10u64)]).prop_map(
            |(now, rid, prover, evidence, local_micros)| Input::RemoteResult {
                now, rid, seed: 0, prover, evidence, signature_valid: true, registered: true, revoked: false,
                velocity: 1_000_000, reference_micros: local_micros, local_micros, imports_consistent: true,
            }
        ),
    ]
}

/// The life of one call, in order: the call, its print or a cache hit,
/// some ends of its runs, and the outcome of a checker run. Inputs in any
/// order seldom take a call this far.
fn episode() -> impl Strategy<Value = Vec<Input>> {
    let now = 0u64..60;
    (
        (now.clone(), 0u64..4, 0u64..3, 1u64..3, prop::bool::weighted(0.3), prop_oneof![Just(5u64), Just(10u64)]),
        prop::bool::weighted(0.25),
        (evidence(), prop::option::weighted(0.4, remote_facts())),
        proptest::collection::vec((0u8..6, evidence(), 0u64..3, prop::bool::weighted(0.9)), 0..4),
        prop::option::weighted(0.8, check_facts()),
    )
        .prop_map(|((now, rid, goal, prover, fast, micros), cached, (hit, hit_remote), ends, checked)| {
            let pass = if fast { Pass::Fast } else { Pass::Later };
            let mut out = vec![Input::ProverCall { now, rid, goal, prover, pass, micros }];
            if cached {
                out.push(Input::CacheHit { now, rid, evidence: hit, remote: hit_remote });
            } else {
                out.push(Input::PrintFacts { now, rid, task_count: 1 });
            }
            for (kind, evidence, seed, authentic) in ends {
                out.push(match kind {
                    0 | 1 => Input::LocalRun { now, rid, evidence },
                    2 | 3 | 4 => Input::RemoteResult {
                        now, rid, seed, prover, evidence,
                        signature_valid: authentic, registered: true, revoked: false,
                        // The limit that the reference Calibration gives.
                        velocity: 1_000_000, reference_micros: micros, local_micros: micros, imports_consistent: true,
                    },
                    _ => Input::JobNotRun { now, rid, seed },
                });
            }
            // Whichever run asked for it: the others wait for none.
            if let Some(facts) = checked {
                let runs = [Run::Own, Run::Job(0), Run::Job(1), Run::Job(2)];
                out.extend(runs.map(|run| Input::Proof { now, rid, run }));
                out.extend(runs.map(|run| Input::Certificate { now, rid, run, facts }));
            }
            out
        })
}

/// A Session with a Result_Cache and certification: the lives of some
/// calls one after the other, with `full_input`s in any order between
/// their steps, started as `session` starts one.
pub fn full_session() -> impl Strategy<Value = Vec<Input>> {
    let part = prop_oneof![
        3 => episode(),
        2 => proptest::collection::vec(full_input(), 0..6),
    ];
    (any::<bool>(), proptest::collection::vec((part, proptest::collection::vec(full_input(), 0..3)), 0..12)).prop_map(
        |(cluster, parts)| {
            let mut all = vec![Input::SessionStart { now: 0, cluster }];
            all.extend((0..3).map(|goal| Input::GoalAnnounced { now: 0, goal }));
            for (part, noise) in parts {
                // The noise goes between the steps of the part.
                let mut noise = noise.into_iter();
                for input in part {
                    all.push(input);
                    all.extend(noise.next());
                }
                all.extend(noise);
            }
            all
        },
    )
}

/// One run of a call that stays on this machine: its print, the end of its
/// solver, and the outcome of a checker run for the case that it needs a
/// certificate; or a hit of the Result_Cache in place of the run.
fn local_run(now: u64, rid: u64) -> BoxedStrategy<Vec<Input>> {
    (
        prop::bool::weighted(0.15),
        evidence(),
        prop::option::weighted(0.4, remote_facts()),
        prop::option::weighted(0.9, check_facts()),
    )
        .prop_map(move |(hit, evidence, remote, checked)| {
            let mut out = if hit {
                vec![Input::CacheHit { now, rid, evidence, remote }]
            } else {
                vec![Input::PrintFacts { now, rid, task_count: 1 }, Input::LocalRun { now, rid, evidence }]
            };
            if let Some(facts) = checked {
                let run = Run::Own;
                out.extend([Input::Proof { now, rid, run }, Input::Certificate { now, rid, run, facts }]);
            }
            out
        })
        .boxed() // on the heap: four of these for each Goal of a Session
}

/// What why3find's strategy does with one Goal: the calls of the first
/// sequential pass one after the other, then those of the parallel pass at
/// once, each with a limit of its own. Whether an earlier call proved the
/// Goal is not looked at, so a machine that escalates a proved Goal shows.
/// `first` is the first of the four call numbers that the Goal uses.
fn strategy(goal: u64, first: u64) -> BoxedStrategy<Vec<Input>> {
    let now = 1u64;
    let call = move |rid: u64, prover: u64, pass: Pass| Input::ProverCall {
        now,
        rid: first + rid,
        goal,
        prover,
        pass,
        micros: if pass == Pass::Fast { 5 } else { 10 },
    };
    (
        proptest::collection::vec(any::<bool>(), 2),
        local_run(now, first),
        local_run(now, first + 1),
        local_run(now, first + 2),
        local_run(now, first + 3),
        (evidence(), prop::bool::weighted(0.8)),
    )
        .prop_map(move |(fast, a, b, c, d, (evidence, finish))| {
            let mut out = Vec::new();
            for (used, (rid, run)) in fast.into_iter().zip([(0, a), (1, b)]) {
                if used {
                    out.push(call(rid, rid + 1, Pass::Fast));
                    out.extend(run);
                }
            }
            out.push(call(2, 1, Pass::Later));
            out.push(call(3, 2, Pass::Later));
            out.extend(c);
            out.extend(d);
            if finish {
                out.push(Input::RemoteResult {
                    now, rid: first + 2, seed: 0, prover: 1, evidence,
                    signature_valid: true, registered: true, revoked: false,
                    velocity: 1_000_000, reference_micros: 10, local_micros: 10, imports_consistent: true,
                });
            }
            out
        })
        .boxed()
}

/// A Session in which why3find's strategy proves three Goals, their steps
/// mixed, with `full_input`s in any order in between: `full_input` uses the
/// call numbers 0 to 3, which the first Goal uses too.
pub fn strategy_session() -> impl Strategy<Value = Vec<Input>> {
    (
        prop::bool::weighted(0.8),
        (strategy(0, 0), strategy(1, 4), strategy(2, 8)),
        proptest::collection::vec((0usize..4, full_input()), 0..70),
        prop::bool::weighted(0.5),
    )
        .prop_map(|(cluster, (a, b, c), order, noisy)| {
            let mut all = vec![Input::SessionStart { now: 0, cluster }];
            all.extend((0..3).map(|goal| Input::GoalAnnounced { now: 0, goal }));
            let mut goals = [a.into_iter(), b.into_iter(), c.into_iter()];
            for (which, noise) in order {
                match goals.get_mut(which) {
                    Some(goal) => all.extend(goal.next()),
                    None if noisy => all.push(noise),
                    None => {}
                }
            }
            for goal in goals {
                all.extend(goal);
            }
            all
        })
}
