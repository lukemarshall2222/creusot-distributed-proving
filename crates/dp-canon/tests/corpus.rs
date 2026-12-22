// Feature: creusot-distributed-proving, Property 16: Canonical names mean identical declarations
// P-ID: P4.1.8 (the goal marker of the pinned Drivers), P4.1.13, P4.1.19

//! The Printed_Goals of the CI corpus (`eval/corpus/ci/goals/*.smt2`):
//! each is read by the script grammar and printed back to a text that is
//! read to the same script, each has exactly one Assertion in the goal
//! marker form, which is its last (AS-24), each gets Canonical_Names, and
//! no source name of it matches a solver-introduced name pattern.

use std::{collections::BTreeSet, fs, path::PathBuf};

use dp_canon::{canonicalize, patterns::Patterns, script::Script, Input, Kind};

fn prints() -> Vec<(String, Vec<u8>)> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../eval/corpus/ci/goals");
    let mut out: Vec<(String, Vec<u8>)> = fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "smt2"))
        .map(|path| (path.file_name().unwrap().to_string_lossy().into_owned(), fs::read(&path).unwrap()))
        .collect();
    out.sort();
    out
}

#[test]
fn every_print_of_the_ci_corpus_gets_its_names() {
    let prints = prints();
    assert!(prints.len() >= 80, "{} prints", prints.len());
    let patterns = Patterns::pinned().unwrap();
    let (mut symbols, mut assertions) = (0, 0);
    let mut goals = BTreeSet::new();
    for (file, text) in &prints {
        let script = Script::parse(text, usize::MAX).unwrap_or_else(|e| panic!("{file}: {e}"));
        assert!(script.well_formed(), "{file}");
        assert_eq!(Script::parse(&script.print(), usize::MAX).as_ref(), Ok(&script), "{file}");
        let input = Input { print: text, partitions: &[], goal_path: file, driver_hash: b"driver", pipeline_hash: b"pipeline" };
        let map = canonicalize(&input).unwrap_or_else(|e| panic!("{file}: {e}"));
        // The Negated_Goal_Assertion is the last Assertion, and the only
        // one of its kind.
        assert_eq!(map.assertions.last().map(|a| (a.kind, &a.name)), Some((Kind::Goal, &map.goal)), "{file}");
        assert_eq!(map.assertions.iter().filter(|a| a.kind == Kind::Goal).count(), 1, "{file}");
        assert_eq!(map.names.len(), map.sources.len(), "{file}");
        for (source, _) in map.names.keys() {
            assert!(patterns.matching(source).is_none(), "{file}: the source name {source} matches a solver-introduced name pattern");
        }
        // The canonical printed form is a script, with the names of the
        // same shape.
        let canonical = Script::parse(map.canonical.as_bytes(), usize::MAX).unwrap_or_else(|e| panic!("{file}: {e}"));
        assert_eq!(canonical.items.len(), script.items.iter().filter(|i| matches!(i, dp_canon::script::Item::Command(_))).count());
        symbols += map.names.len();
        assertions += map.assertions.len();
        assert!(goals.insert(map.goal.clone()), "{file}: the goal name of another print");
    }
    eprintln!("{} prints, {symbols} declared symbols, {assertions} Assertions", prints.len());
    assert!(symbols > 1000 && assertions > 1000);
}
