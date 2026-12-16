// Feature: creusot-distributed-proving, Property 35: The decision core is pure, deterministic and exercised
// P-ID: P7.3.1 (simulation part: the machines with their shells)

//! Two runs of a whole Cluster with equal seeds and inputs take the same
//! decisions: every component writes the same trace, byte for byte, which
//! has the action, the input and the effects of each step, and why3find
//! gets the same answers at the same times.

use std::{collections::BTreeMap, path::PathBuf};

use dp_sim::{Call, Cluster, Reply, Setup, MARGIN, OTHER_PROVER, PROVER, SILENCE};
use dp_testkit::{
    gen::fault_schedule::{network, schedule, Fault},
    sim::{Faults, Happened},
};
use proptest::prelude::*;

type Run = (Vec<Option<(Reply, u64)>>, BTreeMap<PathBuf, Vec<u8>>, Vec<(u64, Happened)>);

fn run(seed: u64, faults: Faults, script: &[Call], schedule: &[(u64, Fault)], setup: &Setup) -> Run {
    let mut cluster = Cluster::with(seed, faults, 3, 0, script.to_vec(), Setup { traced: true, ..setup.clone() });
    cluster.let_why3find_end();
    cluster.schedule(schedule);
    let end = script.iter().map(|c| c.at + 4 * (3 * c.micros + MARGIN)).max().unwrap_or(0).max(400_000) + 3 * SILENCE;
    cluster.run_until(end);
    let answers = (0..script.len()).map(|i| cluster.answer(i)).collect();
    let log = cluster.world.borrow().log.clone();
    (answers, cluster.traces(), log)
}

fn script() -> impl Strategy<Value = Vec<Call>> {
    let text = (prop::sample::select(vec!["unsat", "unknown", "sat"]), 1_000u64..60_000).prop_map(|(a, t)| format!("{a} {t}"));
    let call = (0u64..200_000, 0u64..4, prop::sample::select(vec![PROVER, OTHER_PROVER]), text, 20_000u64..80_000);
    prop::collection::vec(call, 1..7).prop_map(|mut calls| {
        calls.sort_by_key(|c| c.0);
        // One print for a Goal and a prover.
        let mut prints: BTreeMap<(u64, &str), String> = BTreeMap::new();
        let calls = calls.into_iter().map(|(at, goal, prover, text, micros)| {
            let text = prints.entry((goal, prover)).or_insert(text).clone().into_bytes();
            Call { at, goal, prover: prover.into(), text, micros }
        });
        calls.collect()
    })
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("sim_determinism", 100))]

    // P-ID: P7.3.1
    #[test]
    fn property_35_equal_seeds_and_inputs_give_equal_traces(
        seed in any::<u64>(),
        faults in network(),
        script in script(),
        schedule in schedule(),
        seeds in 1u64..3,
        local_member in any::<bool>(),
        cache in any::<bool>(),
    ) {
        let setup = Setup { seeds, local_member, cache, ..Setup::plain() };
        let (answers, traces, log) = run(seed, faults, &script, &schedule, &setup);
        // There is something to compare: a trace of every component, with
        // the Session's decisions in it.
        let front_end = &traces[&PathBuf::from("front-end.1.trace")];
        prop_assert!(traces.len() >= 5 && front_end.len() > 1_000, "{:?}", traces.keys());
        let (answers2, traces2, log2) = run(seed, faults, &script, &schedule, &setup);
        prop_assert_eq!(answers, answers2);
        for (name, trace) in &traces {
            prop_assert!(traces2.get(name) == Some(trace), "{:?} differs", name);
        }
        prop_assert_eq!(traces.len(), traces2.len());
        // And the network saw the same messages, with their signatures.
        prop_assert_eq!(format!("{log:?}"), format!("{log2:?}"));
    }
}

/// The seed matters: with another one, the messages of a lossy network
/// differ, and so do the traces.
#[test]
fn another_seed_gives_another_run() {
    let script = vec![Call { at: 0, goal: 0, prover: PROVER.into(), text: b"unsat 30000".to_vec(), micros: 80_000 }];
    let faults = Faults { loss: 100_000, duplicate: 100_000, min_delay: 50, max_delay: 5_000 };
    let (_, one, _) = run(1, faults, &script, &[], &Setup::plain());
    let (_, two, _) = run(2, faults, &script, &[], &Setup::plain());
    assert_ne!(one, two);
}
