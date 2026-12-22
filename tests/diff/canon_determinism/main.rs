// Feature: creusot-distributed-proving, Property 16: Canonical names mean identical declarations
// P-ID: P4.1.6 (two runs give the same names)

//! The Canonicalizer is a function of its input alone (R4.1 criterion 2,
//! P4.1.6): this process and two more processes compute the names of
//! every Printed_Goal of the CI corpus and of Printed_Goals of the
//! generator's pool, and the three results are the same; and they are
//! the result that is recorded in `names.sha256`, which was computed on
//! another run and is the same on every machine.
//!
//! The other processes are this test program, started again. A process
//! has its own seed for the iteration order of hash maps; dp-canon keeps
//! its names in ordered maps (R4.1, sorted iteration only), so no seed
//! reaches a name.
//!
//! The Front_End and the Workers run the same crate: there is one
//! Canonicalizer, not one for each.

use std::process::Command;

use dp_canon::{canonicalize, Input};
use dp_diff::corpus_prints;
use dp_formats::hash::sha256;
use dp_testkit::gen::printed_goal::{whole_pool, Bound, Style};

const RECORDED: &str = include_str!("names.sha256");
const CHILD: &str = "DP_CANON_DETERMINISM_CHILD";

/// One hash for the names of all the inputs.
fn names() -> String {
    let mut all = String::new();
    for (file, text) in corpus_prints() {
        let input = Input { print: &text, partitions: &[], goal_path: &file, driver_hash: b"driver", pipeline_hash: b"pipeline" };
        let map = canonicalize(&input).unwrap_or_else(|e| panic!("{file}: {e}"));
        all.push_str(&map.summary());
        all.push_str(&map.canonical);
        all.push_str(&format!("{:?}\n", map.vocabulary));
    }
    for choice in 0..6 {
        let goal = whole_pool(choice, choice);
        for style in [Style::PLAIN, Style { bound: Bound::Quoted, attributes: false, labels: false, noise: true }] {
            let text = goal.text(&style);
            let partitions: Vec<Vec<u8>> = goal.terms(&style).into_iter().map(String::into_bytes).collect();
            let input = Input {
                print: text.as_bytes(),
                partitions: &partitions,
                goal_path: &goal.goal_path,
                driver_hash: &goal.driver,
                pipeline_hash: &goal.pipeline,
            };
            all.push_str(&canonicalize(&input).unwrap_or_else(|e| panic!("{e}")).summary());
        }
    }
    sha256(all.as_bytes()).to_hex()
}

#[test]
fn the_names_are_the_same_in_every_process() {
    let here = names();
    if std::env::var_os(CHILD).is_some() {
        println!("names {here}");
        return;
    }
    for run in 0..2 {
        let out = Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "the_names_are_the_same_in_every_process", "--nocapture"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        let there = text.lines().find_map(|line| line.strip_prefix("names ")).unwrap_or_else(|| panic!("run {run}: {text}"));
        assert_eq!(there, here, "run {run}");
    }
    assert_eq!(here, RECORDED.trim(), "the names are not those of the recorded run (tests/diff/canon_determinism/names.sha256)");
}
