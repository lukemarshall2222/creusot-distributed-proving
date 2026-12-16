// Feature: creusot-distributed-proving, Property 6: Easy goals stay local
// P-ID: P1.2.5, P1.2.6

//! The time budget of the Local_Fast_Pass (R1.2 criteria 5 to 7), seen on
//! the command lines of the solvers that the Front_End starts.
//!
//! A module of the suite `cluster`.

use super::*;
use config::{change_nothing, dp_toml, Rejected};
use stub::{stub, SLOW};

/// why3find asks for `fast` seconds in its first pass and for 8 in the
/// next one. A budget below `fast` is the limit of the first pass, one
/// above it changes nothing, and the next pass has its 8 seconds always.
///
/// The budget is a reference time, like every time limit of a project; the
/// project has no profile, so local time is reference time here.
#[test]
fn no_solver_of_the_first_pass_starts_with_more_than_the_budget() {
    let Some(e) = env() else { return };
    // (what why3find asks for, the variable, dp.toml, what the run gets)
    let cases: [(f64, Option<&str>, Option<&str>, f64); 5] = [
        (1.0, None, None, 1.0),
        (2.0, Some("0.5"), None, 0.5),
        (2.0, None, Some("0.75"), 0.75),
        (2.0, Some("0.25"), Some("0.75"), 0.25),
        (0.5, Some("2"), None, 0.5),
    ];
    for (k, (fast, variable, file, expected)) in cases.into_iter().enumerate() {
        let s = setup(&e, &format!("budget-{k}"));
        let goal = format!("module Arith\n  use int.Int\n  goal Slow: forall x: int. x + {SLOW} = {SLOW} + x\nend\n");
        s.project_with_fast_pass(&goal, &["alt-ergo", "z3"], fast, 8.0);
        let (e, stub) = stub(&e, &s);
        let mut command = prove_command(&e, &s, free_port());
        command.env_remove("DP_CLUSTER");
        if let Some(seconds) = variable {
            command.env("DP_FAST_PASS_SECONDS", seconds);
        }
        if let Some(seconds) = file {
            fs::write(s.dir.join("dp.toml"), format!("[local]\nfast_pass_seconds = {seconds}\n")).unwrap();
        }
        let out = command.output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(0), "case {k}: {stderr}");
        assert_eq!(stub.limits("slow"), [expected, 8.0], "case {k}: {stderr}");
        // Z3 is told whole seconds, and stopped at the limit.
        assert_eq!(stub.limits("z3-slow"), [expected.ceil(), 8.0], "case {k}: {stderr}");
        let proof = &entries(&s)[0].replay[0];
        assert_eq!((proof.reference_micros, proof.local_micros), (8_000_000, Some(8_000_000)), "case {k}");
        fs::remove_dir_all(&s.dir).unwrap();
    }
}

/// Criterion 7: a budget that is no positive time stops the Session.
#[test]
fn a_budget_that_is_not_positive_changes_nothing() {
    let mut runs: Vec<Rejected> = Vec::new();
    // Four numbers that are no positive number of microseconds, and texts
    // that are no time at all; the error names each as it was given.
    let shown = |value: &str| if ["0", "0.0", "-0", "1e-9"].contains(&value) { value.to_string() } else { format!("{value:?}") };
    for value in ["0", "0.0", "-0", "1e-9", "-1", "-0.2", "NaN", "inf", "", "fast", "0.2s", "0,2"] {
        let expected = format!("local.fast_pass_seconds (DP_FAST_PASS_SECONDS) = {}: ", shown(value));
        runs.push((expected, Box::new(move |command, _| {
            command.env("DP_FAST_PASS_SECONDS", value);
        })));
    }
    let in_file = [
        ("0", "fast_pass_seconds (dp.toml) = 0: "),
        ("0.0", "fast_pass_seconds (dp.toml) = 0: "),
        ("-1.0", "fast_pass_seconds = -1: "),
        ("-0.2", "fast_pass_seconds = -0.2: "),
        ("nan", "fast_pass_seconds = NaN: "),
        ("inf", "fast_pass_seconds = inf: "),
        ("\"0.2\"", "fast_pass_seconds = \"0.2\"`: "),
    ];
    for (value, expected) in in_file {
        runs.push((expected.to_string(), dp_toml(format!("[local]\nfast_pass_seconds = {value}\n"))));
    }
    change_nothing("bad-budget", runs);
}
