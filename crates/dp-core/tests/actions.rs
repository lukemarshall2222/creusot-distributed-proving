// Feature: creusot-distributed-proving, Property 10: Traces of the implementation are behaviours of the specification
// P-ID: P1.5.10

//! `verification/tla/actions.toml`: the table from the action names of
//! dp-core to the actions of `Cluster.tla`, which trace validation reads.
//! It is generated from `TlaAction` here (written again with
//! `DP_BLESS=1`); this test fails when the file is not current, when a
//! name is there twice, and when the table names an action that the
//! specification does not define.

use std::path::Path;

use dp_core::trace::TlaAction;

fn generated() -> String {
    let mut out = String::from(
        "# Generated from dp-core's TlaAction by crates/dp-core/tests/actions.rs\n\
         # (DP_BLESS=1 cargo test -p dp-core --test actions); do not edit.\n\
         #\n\
         # name: the action that a step of a machine returns and the trace records.\n\
         # spec: the action of verification/tla/Cluster.tla that such a step is;\n\
         #       empty for a step that is no action of the specification.\n",
    );
    for action in TlaAction::ALL {
        out.push_str(&format!("\n[[action]]\nname = \"{}\"\nspec = \"{}\"\n", action.name(), action.spec()));
    }
    out
}

#[test]
fn the_action_table_is_current_and_names_actions_of_the_specification() {
    let tla = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../verification/tla");
    let path = tla.join("actions.toml");
    if std::env::var_os("DP_BLESS").is_some() {
        std::fs::write(&path, generated()).unwrap();
    }
    let kept = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e} (write it with DP_BLESS=1)", path.display()));
    assert_eq!(kept, generated(), "verification/tla/actions.toml is not current; run with DP_BLESS=1");

    // Every name once.
    let mut names: Vec<&str> = TlaAction::ALL.iter().map(|a| a.name()).collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), TlaAction::ALL.len());

    // Every action that the table names is defined by the specification.
    let specification = std::fs::read_to_string(tla.join("Cluster.tla")).unwrap();
    let defined = |name: &str| {
        specification.lines().any(|l| {
            l.strip_prefix(name).is_some_and(|rest| rest.starts_with('(') || rest.trim_start().starts_with("=="))
        })
    };
    let mut mapped = 0;
    for action in TlaAction::ALL {
        let spec = action.spec();
        if !spec.is_empty() {
            assert!(defined(spec), "{}: Cluster.tla defines no action {spec}", action.name());
            mapped += 1;
        }
    }
    assert!(mapped >= 9, "{mapped} actions of the specification");
    // Every name is an action of the protocol model as well.
    let protocol = std::fs::read_to_string(tla.join("Coordinator.tla")).unwrap();
    for action in TlaAction::ALL {
        let name = action.name();
        let defined = protocol
            .lines()
            .any(|l| l.strip_prefix(name).is_some_and(|rest| rest.starts_with('(') || rest.trim_start().starts_with("==")));
        assert!(defined, "Coordinator.tla defines no action {name}");
    }
    // The steps that every Coordinator trace has are among them.
    for (action, spec) in [(TlaAction::Submit, "Submit"), (TlaAction::Assign, "Assign"), (TlaAction::PeerLost, "PeerLost")] {
        assert_eq!(action.spec(), spec);
    }
}
