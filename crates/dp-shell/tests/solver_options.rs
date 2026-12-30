//! OQ-N37 (no P-ID; audit item 4 of 2026-12-22): the lists of options that
//! a solver is started with, against the pinned solvers' own listings.
//! Every name is an option of the pinned version, and the options that the
//! audit found are options of it too, outside the lists.

use std::path::PathBuf;
use std::process::Command;

use dp_shell::solver::{option_allowed, ALT_ERGO_OPTIONS, CVC5_OPTIONS, Z3_OPTIONS};

fn tools() -> Option<PathBuf> {
    match std::env::var_os("DP_CREUSOT_HOME") {
        Some(home) => Some(PathBuf::from(home).join("bin")),
        None => {
            assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_CREUSOT_HOME is not set");
            None
        }
    }
}

fn listing(program: PathBuf, args: &[&str]) -> String {
    let out = Command::new(&program).args(args).output().unwrap_or_else(|e| panic!("{}: {e}", program.display()));
    String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr)
}

#[test]
fn every_listed_option_is_an_option_of_the_pinned_solver() {
    let Some(bin) = tools() else { return };
    // Z3 lists `name (type)` under `[module] smt`.
    let z3 = listing(bin.join("z3"), &["-pd"]);
    let smt: Vec<&str> = z3.lines().skip_while(|l| !l.starts_with("[module] smt,")).skip(1).take_while(|l| !l.starts_with("[module]")).collect();
    assert!(smt.len() > 100, "{z3}");
    let kind = |name: &str| {
        smt.iter().find_map(|l| l.trim_start().strip_prefix(&format!("{name} (")).map(|rest| rest.split(')').next().unwrap().to_string()))
    };
    for name in Z3_OPTIONS {
        let short = name.strip_prefix("smt.").unwrap_or_else(|| panic!("{name} is no parameter of the smt module"));
        let kind = kind(short).unwrap_or_else(|| panic!("the pinned Z3 has no parameter {name}"));
        assert!(["bool", "unsigned int", "double"].contains(&kind.as_str()), "{name}: {kind}");
        let value = if kind == "bool" { "true" } else { "1" };
        assert!(option_allowed("z3 %f", "z3", &format!("{name}={value}")), "{name}");
    }
    // What changes the problem or names a file is a parameter too, and no
    // listed one.
    assert_eq!(kind("arith.ignore_int").as_deref(), Some("bool"));
    assert!(!option_allowed("z3 %f", "z3", "smt.arith.ignore_int=true"));

    let cvc5 = listing(bin.join("cvc5"), &["--help"]);
    let has = |text: &str, name: &str| {
        text.lines().any(|l| {
            l.trim_start().split([' ', ',', '|']).any(|w| w == format!("--{name}") || w.starts_with(&format!("--{name}=")) || w.starts_with(&format!("--{name}[")))
        })
    };
    for name in CVC5_OPTIONS {
        assert!(has(&cvc5, name), "the pinned cvc5 has no option --{name}");
    }
    assert!(has(&cvc5, "regular-channel") || has(&cvc5, "out"), "{cvc5}");
    assert!(!option_allowed("cvc5 %f", "cvc5", "--out=file"));

    let alt_ergo = listing(bin.join("alt-ergo"), &["--help=plain"]);
    for name in ALT_ERGO_OPTIONS {
        assert!(has(&alt_ergo, name), "the pinned Alt-Ergo has no option --{name}");
    }
    for name in ["add-parser", "prelude", "inequalities-plugin"] {
        assert!(has(&alt_ergo, name), "{name}");
        assert!(!option_allowed("alt-ergo %f", "alt-ergo", &format!("--{name}=x")), "{name}");
    }
}
