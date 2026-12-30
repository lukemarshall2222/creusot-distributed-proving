// Feature: creusot-distributed-proving, Property 37: Every requirement is mechanically verified and the tests catch bugs
// P-ID: P7.13.1, P7.13.2, P7.13.7 (the mutation gate on a real run)

//! The self-test of the mutation gate on a fixture crate
//! (`tests/fixture/`): cargo-mutants runs on a copy of it, and the gate
//! judges the outcomes that the run wrote.
//!
//! - A surviving mutant of a soundness-critical target fails the gate.
//! - The same mutant with an exclusion whose Kani artifact holds for the
//!   mutant passes.
//! - An exclusion whose Kani artifact does not hold for its mutant fails.
//! - A crate whose score is below its threshold fails.
//!
//! Needs cargo-mutants and Kani (the default Nix shell has both; the
//! shell of the push jobs does not). Without them the test passes with a
//! notice; with `DP_REQUIRE_MUTANTS`, which `sched/mutants-weekly` sets,
//! it fails.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
};

use mutants_gate::{gate, outcomes, Mutant};

fn have(args: &[&str]) -> bool {
    let found = Command::new("cargo").args(args).output().map(|o| o.status.success()).unwrap_or(false);
    if !found {
        assert!(std::env::var_os("DP_REQUIRE_MUTANTS").is_none(), "cargo {} does not run", args.join(" "));
        eprintln!("cargo {} does not run: the self-test of the mutation gate is skipped", args.join(" "));
    }
    found
}

fn copy(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            copy(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

const FILE: &str = "crates/fixture/src/lib.rs";

/// The files of the gate in the copy: the target list and the exclusions.
fn configure(root: &Path, targets: &str, exclusions: &str) {
    fs::create_dir_all(root.join("tools/mutants")).unwrap();
    fs::write(root.join("tools/mutants/targets.toml"), targets).unwrap();
    fs::write(root.join("tools/mutants/exclusions.toml"), exclusions).unwrap();
}

fn targets(functions: &[&str], crate_threshold: Option<f64>) -> String {
    let mut text = String::from("packages = [\"fixture\"]\nthreshold = 1.0\n");
    for function in functions {
        text.push_str(&format!("\n[[target]]\nfile = \"{FILE}\"\nfunction = \"{function}\"\n"));
    }
    if let Some(threshold) = crate_threshold {
        text.push_str(&format!("\n[[crate]]\nname = \"fixture\"\ntests = [\"fixture\"]\nthreshold = {threshold}\n"));
    }
    text
}

/// The text of the line that a mutant changes, as an exclusion names it:
/// the entry has no line number.
fn code_of(mutant: &Mutant) -> String {
    let source = fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixture").join(FILE)).unwrap();
    source.lines().nth(mutant.line as usize - 1).unwrap().trim().to_string()
}

fn exclusion(mutant: &Mutant, diff: &str, harness: &str) -> String {
    format!(
        "[[exclusion]]\nfile = \"{FILE}\"\nfunction = \"{}\"\nmutant = \"{}\"\ncode = \"{}\"\nreason = \"the mutant computes the same function\"\n\
         artifact = \"the Kani harness {harness}, for all pairs of u8\"\n\n\
         [exclusion.kani]\ndiff = \"{diff}\"\npackage = \"fixture\"\nharness = \"{harness}\"\n",
        mutant.function,
        mutant.description,
        code_of(mutant)
    )
}

fn problems(root: &Path, mutants: &[Mutant]) -> Vec<String> {
    gate(root, mutants).unwrap().2
}

#[test]
fn the_gate_judges_a_real_run_on_the_fixture_crate() {
    if !have(&["mutants", "--version"]) || !have(&["kani", "--version"]) {
        return;
    }
    let root: PathBuf = std::env::temp_dir().join(format!("mutants-gate-fixture-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    copy(&Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixture"), &root);

    // The run. cargo-mutants ends with a status of its own when mutants
    // survive; the gate decides, from the outcomes.
    let run = Command::new("cargo")
        .args(["mutants", "--no-shuffle", "--file", FILE, "-o"])
        .arg(&root)
        .current_dir(&root)
        .env_remove("CARGO_TARGET_DIR")
        .output()
        .unwrap();
    let out = root.join("mutants.out");
    let json = fs::read_to_string(out.join("outcomes.json"))
        .unwrap_or_else(|e| panic!("no outcomes ({e}): {}", String::from_utf8_lossy(&run.stderr)));
    let mutants = outcomes(&json).unwrap();

    // What the run showed: each function has mutants, and the tests miss
    // exactly one of each, the comparison that also holds at equality.
    let missed: Vec<&Mutant> = mutants.iter().filter(|m| m.summary == "MissedMutant").collect();
    let caught = mutants.iter().filter(|m| m.summary == "CaughtMutant").count();
    assert_eq!(missed.len(), 2, "{mutants:#?}");
    assert!(caught >= 6, "{mutants:#?}");
    let of = |function: &str| *missed.iter().find(|m| m.function == function).unwrap_or_else(|| panic!("{function}: {missed:#?}"));
    let (larger, over) = (of("larger"), of("over"));
    assert_eq!(larger.description, "replace > with >= in larger");
    assert_eq!(over.description, "replace > with >= in over");

    // The mutants as diffs, where cargo-mutants wrote them.
    let diff_of = |mutant: &Mutant| -> String {
        let wanted = format!("+++ {}", mutant.description);
        let found = fs::read_dir(out.join("diff"))
            .unwrap()
            .flatten()
            .map(|e| e.path())
            .find(|p| fs::read_to_string(p).is_ok_and(|text| text.lines().nth(1) == Some(wanted.as_str())))
            .unwrap_or_else(|| panic!("no diff of {}", mutant.description));
        format!("mutants.out/diff/{}", found.file_name().unwrap().to_string_lossy())
    };
    let (larger_diff, over_diff) = (diff_of(larger), diff_of(over));

    // 1. A surviving mutant of a soundness-critical target: the gate fails,
    //    and names the mutant.
    configure(&root, &targets(&["larger", "over"], None), "");
    let found = problems(&root, &mutants);
    assert_eq!(found.len(), 3, "{found:#?}");
    assert!(found.iter().any(|p| p.contains(&format!("{FILE}:{}: the tests do not catch: replace > with >= in larger", larger.line))));
    assert!(found.iter().any(|p| p.contains("the tests do not catch: replace > with >= in over")));
    assert!(found.iter().any(|p| p.contains("mutants of the targets were caught; the threshold is 100 %")));

    // 2. The mutant of `larger` with a matching exclusion whose Kani
    //    artifact holds for the mutant: the gate passes.
    configure(&root, &targets(&["larger"], None), &exclusion(larger, &larger_diff, "larger_is_the_maximum"));
    let (verdict, _, found) = gate(&root, &mutants).unwrap();
    assert_eq!(found, Vec::<String>::new());
    assert_eq!((verdict.missed, verdict.excluded), (0, 1));

    // 3. The mutant of `over` with an exclusion whose artifact does not
    //    hold for it: the gate fails, on the artifact.
    configure(&root, &targets(&["over"], None), &exclusion(over, &over_diff, "over_is_greater_than"));
    let found = problems(&root, &mutants);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert!(found[0].contains("Kani does not verify the harness over_is_greater_than for the mutant"), "{found:#?}");
    //    The harness is not at fault: for the unchanged function it holds,
    //    as the harness of `larger` holds for its mutant above. And an
    //    artifact that is of another mutant is refused before Kani runs.
    let unchanged = Command::new("cargo")
        .args(["kani", "-p", "fixture", "--harness", "over_is_greater_than"])
        .current_dir(&root)
        .output()
        .unwrap();
    assert!(unchanged.status.success(), "{}", String::from_utf8_lossy(&unchanged.stdout));
    configure(&root, &targets(&["larger"], None), &exclusion(larger, &over_diff, "over_is_greater_than"));
    assert!(problems(&root, &mutants).iter().any(|p| p.contains("Kani does not verify")));
    configure(&root, &targets(&["larger"], None), &exclusion(larger, "mutants.out/diff/none.diff", "larger_is_the_maximum"));
    assert!(problems(&root, &mutants).iter().any(|p| p.contains("none.diff")));

    // 4. A score below the threshold: the gate fails; at the score of the
    //    run it passes.
    let judged = (caught + missed.len()) as f64;
    let score = caught as f64 / judged;
    let excluded = exclusion(larger, &larger_diff, "larger_is_the_maximum");
    configure(&root, &targets(&["larger"], Some(score + 0.01)), &excluded);
    let found = problems(&root, &mutants);
    assert_eq!(found.len(), 1, "{found:#?}");
    assert!(found[0].contains(&format!("crate fixture: {caught} of {} mutants were caught", caught + missed.len())), "{found:#?}");
    configure(&root, &targets(&["larger"], Some(score)), &excluded);
    assert_eq!(problems(&root, &mutants), Vec::<String>::new());

    fs::remove_dir_all(root).unwrap();
}
