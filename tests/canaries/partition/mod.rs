//! The canary mode partitioning (R7.4 criterion 5, R3.5): every prover
//! call goes to a Cluster as a Race of the proof producer's prover, with
//! the `partitioning` option on, so that a Goal_Version whose certifying
//! print has a literal to split on also gets Jobs for its Partitions.
//!
//! A Canary_Goal is not valid, and yet a Partition of it can be: the Job
//! for that Partition then honestly reports a proof. The canary is that
//! such a Result gives the Goal no proof label (R3.5 criterion 4): only
//! the certificate of a complete leaf-Result set does, and a Canary_Goal
//! has no such set.

use std::{collections::BTreeSet, fs, path::Path};

use super::{cluster_named, goals, labelled_proved, legacy_proved, project, registry, session, stock, version, Harness, Tools};
use dp_formats::{limits, partition::PartitionTree, proofjson::DpEntry};
use serde_json::Value;

/// The partition canaries: false Goals with a valid Partition.
const GOALS: &str = include_str!("goals.mlw");

/// The lines of a module of the partition goals.
fn module(name: &str) -> Vec<&'static str> {
    GOALS
        .split_once(&format!("module {name}\n"))
        .and_then(|(_, rest)| rest.split_once("\nend"))
        .unwrap_or_else(|| panic!("no module {name}"))
        .0
        .lines()
        .collect()
}

/// R7.5 criterion 1 for the partition canaries: the registry lists the
/// Goals of the file, and each has the shape that makes its witness the
/// negation of the canary at one argument: the canary states the body of
/// its predicate for every argument, and the witness negates the
/// predicate at values.
#[test]
fn the_partition_canaries_have_their_shapes() {
    let registry = registry();
    let (defs, canaries, witnesses) = (module("Defs"), module("Canaries"), module("Witnesses"));
    let goals = |lines: &[&str]| lines.iter().filter(|l| l.trim_start().starts_with("goal ")).count();
    assert!(!registry.partition_canary.is_empty());
    assert_eq!(goals(&canaries), registry.partition_canary.len(), "a Goal of the file is not in the registry");
    assert_eq!(goals(&witnesses), registry.partition_canary.len());
    let mut ids = BTreeSet::new();
    for c in &registry.partition_canary {
        let id = &c.id;
        assert!(ids.insert(id.as_str()), "{id}: listed twice");
        assert!(!registry.canary.iter().any(|other| &other.id == id), "{id}: also a canary of the goals file");
        assert!(!c.what.trim().is_empty(), "{id}: says nothing about itself");
        let predicate = defs
            .iter()
            .find_map(|l| l.trim_start().strip_prefix(&format!("predicate {id} (")))
            .unwrap_or_else(|| panic!("{id}: no predicate in Defs"));
        let (arguments, body) = predicate.split_once(") = ").unwrap_or_else(|| panic!("{id}: {predicate}"));
        let goal = canaries
            .iter()
            .find_map(|l| l.trim_start().strip_prefix(&format!("goal Canary_{id}: ")))
            .unwrap_or_else(|| panic!("{id}: no Goal Canary_{id}"));
        assert_eq!(goal, format!("forall {arguments}. {body}"), "{id}: the canary is not its predicate for every argument");
        // The body is written out: a print that names the predicate alone
        // has no literal to split on.
        assert!(!goal.contains(id.as_str()), "{id}: the canary names its predicate");
        let witness = witnesses
            .iter()
            .find_map(|l| l.trim_start().strip_prefix(&format!("goal Witness_{id}: not ({id} ")))
            .and_then(|l| l.strip_suffix(')'))
            .unwrap_or_else(|| panic!("{id}: no Goal Witness_{id} that negates the predicate"));
        let count = arguments.split_once(':').unwrap().0.split_whitespace().count();
        let values: Vec<&str> = witness.split_whitespace().collect();
        assert_eq!(values.len(), count, "{id}: {witness}");
        assert!(values.iter().all(|v| v.trim_matches(|c| c == '(' || c == ')' || c == '-').parse::<u64>().is_ok()), "{id}: {witness}");
    }
}

/// The `dp` entries of a node of a proof file and of its children.
fn entries(node: &Value, out: &mut Vec<DpEntry>) {
    if let Some(entry) = node.get("dp").and_then(Value::as_str).and_then(|dp| DpEntry::from_member(dp, limits::PROOFJSON_EXTENSION).ok()) {
        out.push(entry);
    }
    for child in node.get("children").and_then(Value::as_array).into_iter().flatten() {
        entries(child, out);
    }
}

pub fn partitioning(t: &Tools, h: &mut Harness, lock: &Path, seeds: u64) {
    let (mut split, mut leaf_proofs, mut own_canaries, mut by_leaves) = (0usize, 0usize, 0usize, 0usize);
    let mut said = String::new();
    // One Cluster for the Sessions of all seeds, one after the other.
    let (guard, env) = cluster_named(t, lock, "partitioning-keys");
    for seed in 0..seeds {
        let name = format!("partitioning-seed{seed}");
        let dir = project(t, &name, r#""cvc5""#, "0.0");
        // The depth of the tree changes with the seed: 2, 4 and 2 leaves.
        let depth = 1 + seed % 2;
        fs::write(
            dir.join("dp.toml"),
            format!(
                "[certification]\nenabled = true\n\n[partitioning]\nenabled = true\ndepth = {depth}\n\n[portfolio]\nuse = \"one\"\n\n\
                 [[solver]]\nname = \"a\"\nprover = \"cvc5\"\nversion = \"{}\"\nseed = {seed}\npipeline = {:?}\n\n\
                 [[portfolios]]\nname = \"one\"\nsolvers = [\"a\"]\n",
                version(t, "cvc5"),
                dp_cert::pipeline(),
            ),
        )
        .unwrap();
        let stderr = session(t, &dir, lock, &env);
        h.judge_shown("partitioning", &dir, &stderr);
        said.clone_from(&stderr);
        h.unmodified_why3find(t, &name, &dir);

        // The partition canaries, in a project of their own.
        let name = format!("partitioning-own-seed{seed}");
        let own = project(t, &name, r#""cvc5""#, "0.0");
        fs::write(own.join("canaries.mlw"), GOALS).unwrap();
        if seed == 0 {
            // R7.5 criteria 2 and 3: unmodified why3find proves every
            // witness, and no canary.
            let plain = project(t, "partitioning-own-unmodified", r#""alt-ergo", "z3""#, "0.2");
            fs::write(plain.join("canaries.mlw"), GOALS).unwrap();
            let (status, said) = stock(t, &plain);
            if status != Some(1) {
                h.failures.push(format!("partitioning: unmodified why3find ended with {status:?} on the partition canaries: {said}"));
            } else {
                let proved = goals(&plain);
                for c in &h.registry.partition_canary {
                    if proved.get(&format!("Canaries.Canary_{}", c.id)).is_none_or(legacy_proved) {
                        h.failures.push(format!("partitioning: unmodified why3find proves the canary {}, or did not run it", c.id));
                    }
                    if !proved.get(&format!("Witnesses.Witness_{}", c.id)).is_some_and(legacy_proved) {
                        h.failures.push(format!("partitioning: unmodified why3find does not prove the witness of {}: {said}", c.id));
                    }
                }
            }
        }
        fs::copy(dir.join("dp.toml"), own.join("dp.toml")).unwrap();
        let stderr = session(t, &own, lock, &env);
        said.clone_from(&stderr);
        h.unmodified_why3find(t, &name, &own);
        let labelled = goals(&own);
        for c in &h.registry.partition_canary {
            match labelled.get(&format!("Canaries.Canary_{}", c.id)) {
                Some(node) => {
                    own_canaries += 1;
                    if labelled_proved(node) {
                        h.failures.push(format!("partitioning, seed {seed}: the partition canary {} has a proof label: {node}", c.id));
                    }
                    if legacy_proved(node) {
                        h.failures.push(format!("partitioning, seed {seed}: the partition canary {} is a legacy proof: {node}", c.id));
                    }
                }
                None => h.failures.push(format!("partitioning, seed {seed}: the partition canary {} did not run", c.id)),
            }
            if !labelled.get(&format!("Witnesses.Witness_{}", c.id)).is_some_and(labelled_proved) {
                h.failures.push(format!("partitioning, seed {seed}: the witness of {} is not proved: {stderr}", c.id));
            }
        }
        let (dir, canaries_here) = (own, h.registry.partition_canary.len());

        // The Goals that were split, and the Partitions of which a Job
        // reported a proof. In this project the prints of the canaries
        // alone have a literal to split on.
        let split_goals: BTreeSet<&str> = stderr
            .lines()
            .filter(|l| l.contains(": split into ") && l.contains(" Partitions on "))
            .filter_map(|l| l.strip_prefix("dp-frontend: goal ")?.split(": split into ").next())
            .collect();
        split += split_goals.len();
        if split_goals.len() < canaries_here {
            h.failures.push(format!(
                "partitioning, seed {seed}: {} Goal_Versions were split, and there are {canaries_here} partition canaries: {stderr}",
                split_goals.len()
            ));
        }
        let reports: Vec<&str> = stderr.lines().filter(|l| l.contains(" reports a proof of the Partition ")).collect();
        leaf_proofs += reports.len();

        // Every recorded tree is one that the format takes, with its hash
        // as its name (R3.5 criterion 1).
        let trees = dir.join(".dp-partitions");
        let mut recorded = BTreeSet::new();
        for entry in fs::read_dir(&trees).into_iter().flatten().flatten() {
            let text = fs::read(entry.path()).unwrap();
            match PartitionTree::parse(&text, limits::PARTITION_TREE) {
                Ok(tree) if tree.hash().to_hex() == entry.file_name().to_string_lossy() => {
                    recorded.insert(tree.hash());
                }
                Ok(_) => h.failures.push(format!("partitioning, seed {seed}: {} is not under its hash", entry.path().display())),
                Err(e) => h.failures.push(format!("partitioning, seed {seed}: {} is no Partition tree: {e:?}", entry.path().display())),
            }
        }
        if recorded.len() < split_goals.len().min(1) {
            h.failures.push(format!("partitioning, seed {seed}: Goals were split and no Partition tree is recorded"));
        }

        // A Verdict that names a tree is a certified one of a recorded
        // tree, with one replay per leaf; and none is a canary's.
        for (goal, node) in goals(&dir) {
            let mut all = Vec::new();
            entries(&node, &mut all);
            for entry in all {
                let Some(tree) = entry.tree else { continue };
                if goal.starts_with("Canaries.") {
                    h.failures.push(format!("partitioning, seed {seed}: the canary {goal} has a Verdict by a leaf-Result set"));
                }
                if entry.label != "certified" {
                    h.failures.push(format!("partitioning, seed {seed}: {goal} names a Partition tree with the label {}", entry.label));
                }
                if !recorded.contains(&tree) {
                    h.failures.push(format!("partitioning, seed {seed}: {goal} names a Partition tree that is not recorded"));
                }
                by_leaves += 1;
            }
        }
    }
    drop(guard);
    eprintln!(
        "canaries: mode partitioning: {own_canaries} runs of partition canaries, none with a proof label; {split} Goal_Versions \
         split into Partitions; Jobs reported proofs of {leaf_proofs} Partitions of canaries; {by_leaves} Verdicts by a certified \
         leaf-Result set"
    );
    // A mode in which nothing was split shows nothing.
    if split == 0 {
        h.failures.push(format!("partitioning: no Goal_Version was split into Partitions; the last Session said:\n{said}"));
    }
    if leaf_proofs == 0 {
        h.failures.push("partitioning: no Job reported a proof of a Partition".into());
    }
}
