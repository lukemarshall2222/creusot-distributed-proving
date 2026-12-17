// Feature: creusot-distributed-proving, Property 5: Invalid configurations and pin mismatches fail closed
// P-ID: P1.1.6, P1.1.8, P1.1.9, P2.1.1, P2.1.3, P2.1.4

//! The `dp.toml` format over generated texts: a text of the format reads
//! back as what was written, and a text with an option that the format
//! does not have, a value of the wrong type or an impossible time is
//! refused with a message that names it. And the declared
//! Solver_Configurations and Portfolios against a Lock_File: what is
//! accepted is what R2.1 allows, and an error names the entries that it is
//! about.

use std::collections::BTreeSet;

use dp_formats::{
    dptoml::{cluster_address, cluster_option, ClusterSource, ProjectConfig, SolverOption},
    why3names,
};
use dp_shell::solver_config;
use dp_testkit::gen::config_text::{project_config, refused_text, sound_declarations, test_lock, unsound_declarations, UNSOUND};
use proptest::prelude::*;

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_config", 500))]

    #[test]
    fn a_text_of_the_format_reads_back(config in project_config()) {
        let text = config.print();
        let parsed = ProjectConfig::parse(&text);
        prop_assert_eq!(parsed.as_ref(), Ok(&config), "{}", text);
    }

    #[test]
    fn a_fault_is_refused_and_named(refused in refused_text()) {
        match ProjectConfig::parse(&refused.text) {
            Ok(config) => prop_assert!(false, "accepted {:?} as {:?}", refused.text, config),
            Err(error) => prop_assert!(error.what.contains(&refused.names), "{:?} does not name {:?}", error.what, refused.names),
        }
    }

    // Reading is total: no text makes it panic.
    #[test]
    fn no_text_makes_the_reader_panic(text in "\\PC{0,200}") {
        let _ = ProjectConfig::parse(&text);
    }
}

// ---- Declared Solver_Configurations and Portfolios (R2.1) -------------------

/// What R2.1 criteria 3 to 5 and P2.1.4 ask of declarations, restated from
/// the requirement and not from the validator.
fn allowed(config: &ProjectConfig) -> bool {
    let lock = test_lock();
    let why3 = why3names::pinned();
    let listed = |s: &SolverOption| {
        lock.tool.iter().any(|t| t.prover.as_ref() == Some(&s.prover) && t.version == s.version)
    };
    let solvers_ok = config.solver.iter().all(|s| {
        listed(s)
            && s.driver.iter().all(|d| why3.drivers.contains(d))
            && s.pipeline.iter().all(|t| why3.transformations.contains(t) && !why3.splitting.contains(t))
    });
    let distinct = |names: Vec<&String>| names.iter().collect::<BTreeSet<_>>().len() == names.len();
    let portfolios_ok = config.portfolios.iter().all(|p| {
        let runs: Vec<String> = p
            .solvers
            .iter()
            .filter_map(|n| config.solver.iter().find(|s| &s.name == n))
            .map(|s| format!("{:?}", SolverOption { name: String::new(), ..s.clone() }))
            .collect();
        // Every member is declared, there is one, and no two are one run;
        // two of one name are one run too.
        !p.solvers.is_empty() && runs.len() == p.solvers.len() && distinct(runs.iter().collect())
    });
    let selected_ok = config.portfolio.selected.iter().all(|n| config.portfolios.iter().any(|p| &p.name == n));
    solvers_ok
        && distinct(config.solver.iter().map(|s| &s.name).collect())
        && distinct(config.portfolios.iter().map(|p| &p.name).collect())
        && portfolios_ok
        && selected_ok
}

fn chosen(config: &ProjectConfig) -> Result<Vec<SolverOption>, String> {
    let shown = format!("portfolio.use = {:?}", config.portfolio.selected.as_deref().unwrap_or_default());
    let option = config.portfolio.selected.as_deref().map(|name| (name, shown.as_str()));
    solver_config::portfolio(config, option, &test_lock(), &why3names::pinned())
        .map(|members| members.into_iter().cloned().collect())
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_config_solvers", 500))]

    /// Sound declarations are accepted, also from their text, and the
    /// Session's Portfolio is the one that the option names: its members as
    /// they were declared, in its order (R2.1 criteria 1 and 2).
    #[test]
    fn sound_declarations_give_the_portfolio_that_the_option_names(config in sound_declarations()) {
        prop_assert!(allowed(&config), "the generator: {:?}", config);
        let read = ProjectConfig::parse(&config.print()).unwrap();
        let members = match chosen(&read) {
            Ok(members) => members,
            Err(e) => return Err(TestCaseError::fail(format!("refused: {e}\n{}", config.print()))),
        };
        match &config.portfolio.selected {
            None => prop_assert!(members.is_empty()),
            Some(name) => {
                let portfolio = config.portfolios.iter().find(|p| &p.name == name).unwrap();
                let names: Vec<&String> = members.iter().map(|m| &m.name).collect();
                prop_assert_eq!(names, portfolio.solvers.iter().collect::<Vec<_>>());
                prop_assert!(members.iter().all(|m| config.solver.contains(m)));
            }
        }
    }

    /// P2.1.3 (the decision), P2.1.4: each way of breaking a condition of
    /// criteria 3 to 5 is refused, and the error names the entries.
    #[test]
    fn unsound_declarations_are_refused_and_the_entries_are_named(unsound in unsound_declarations()) {
        prop_assert!(!allowed(&unsound.config), "the generator: {:?}", unsound);
        let read = ProjectConfig::parse(&unsound.config.print()).unwrap();
        match chosen(&read) {
            Ok(_) => return Err(TestCaseError::fail(format!("{}: accepted\n{}", unsound.what, unsound.config.print()))),
            Err(error) => for name in &unsound.names {
                prop_assert!(error.contains(&format!("{name:?}")), "{}: {:?} does not name {:?}", unsound.what, error, name);
            }
        }
    }

    /// Any declarations at all: accepted exactly when R2.1 allows them.
    #[test]
    fn declarations_are_accepted_exactly_when_the_requirement_allows_them(
        config in prop_oneof![project_config(), sound_declarations(), unsound_declarations().prop_map(|u| u.config)],
    ) {
        prop_assert_eq!(chosen(&config).is_ok(), allowed(&config), "{:?}", chosen(&config));
    }
}

/// Every way of `unsound_declarations` is tried, and each is reported as
/// an error of its own.
#[test]
fn every_unsound_declaration_is_reached() {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let mut seen = BTreeSet::new();
    for _ in 0..2_000 {
        seen.insert(unsound_declarations().new_tree(&mut runner).unwrap().current().what);
    }
    assert_eq!(seen.len(), UNSOUND, "{seen:?}");
}

/// Two members that differ in one field only, whichever it is, are two
/// Solver_Configurations (criterion 5): no field is left out of the
/// comparison.
#[test]
fn members_that_differ_in_one_field_are_accepted_together() {
    let base = SolverOption { name: "a".into(), prover: "z3".into(), version: "5.3.2".into(), ..SolverOption::default() };
    let b = || SolverOption { name: "b".into(), ..base.clone() };
    let others = [
        SolverOption { prover: "cvc5".into(), version: "1.4.1".into(), ..b() },
        SolverOption { version: "4.12.2".into(), ..b() },
        SolverOption { seed: Some(0), ..b() },
        SolverOption { options: vec!["-a b".into()], ..b() },
        SolverOption { driver: Some("z3".into()), ..b() },
        SolverOption { pipeline: vec!["inline_trivial".into()], ..b() },
    ];
    let with = |other: &SolverOption| ProjectConfig {
        solver: vec![base.clone(), other.clone()],
        portfolios: vec![dp_formats::dptoml::PortfolioDeclaration { name: "p".into(), solvers: vec!["a".into(), "b".into()] }],
        ..ProjectConfig::default()
    };
    for other in &others {
        assert_eq!(chosen(&with(other)), Ok(Vec::new()), "{other:?}");
    }
    assert!(chosen(&with(&b())).unwrap_err().contains("equal in prover"));
    // One option of two words is not two options.
    let (mut one, mut two) = (with(&others[3]), others[3].clone());
    two.options = vec!["-a".into(), "b".into()];
    one.solver[0] = SolverOption { name: "a".into(), ..two };
    assert!(chosen(&one).is_ok());
}

// ---- The cluster option (P1.1.8) and the address grammar (P1.1.9) ------------

/// A host of each kind that the grammar has.
fn host() -> impl Strategy<Value = String> {
    let label = "[a-z0-9]([a-z0-9-]{0,10}[a-z0-9])?";
    prop_oneof![
        // A DNS name with a letter in it.
        (proptest::collection::vec(label, 0..3), "[a-z]([a-z0-9-]{0,6}[a-z0-9])?", proptest::collection::vec(label, 0..2))
            .prop_map(|(before, with_letter, after)| {
                before.into_iter().chain([with_letter]).chain(after).collect::<Vec<_>>().join(".")
            }),
        // An IPv4 literal.
        any::<[u8; 4]>().prop_map(|o| format!("{}.{}.{}.{}", o[0], o[1], o[2], o[3])),
        // A bracketed IPv6 literal, as the standard library writes it.
        any::<[u16; 8]>().prop_map(|g| format!("[{}]", std::net::Ipv6Addr::new(g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7]))),
    ]
}

/// The grammar of `docs/formats/cluster-address.abnf`, written again
/// without the parser: by the shape of the text.
fn in_grammar(s: &str) -> bool {
    let Some(rest) = s.strip_prefix("tcp://") else { return false };
    let Some((host, port)) = rest.rsplit_once(':') else { return false };
    let port_ok = !port.is_empty()
        && port.len() <= 5
        && port.chars().all(|c| c.is_ascii_digit())
        && !port.starts_with('0')
        && port.parse::<u32>().is_ok_and(|p| (1..=65535).contains(&p));
    let numbers: Vec<&str> = host.split('.').collect();
    let all_numbers = numbers.iter().all(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()));
    let host_ok = if host.starts_with('[') {
        host.ends_with(']')
            && host.len() > 2
            && host[1..host.len() - 1].chars().all(|c| c.is_ascii_hexdigit() || c == ':' || c == '.')
            && host[1..host.len() - 1].parse::<std::net::Ipv6Addr>().is_ok()
    } else if all_numbers {
        numbers.len() == 4 && numbers.iter().all(|n| (*n == "0" || !n.starts_with('0')) && n.parse::<u32>().is_ok_and(|v| v <= 255))
    } else {
        host.len() <= 253
            && host.split('.').all(|l| {
                (1..=63).contains(&l.len())
                    && l.chars().all(|c| c.is_ascii_alphanumeric() || c == '-')
                    && !l.starts_with('-')
                    && !l.ends_with('-')
            })
    };
    port_ok && host_ok
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_config_address", 1000))]

    /// P1.1.9: every address of the grammar is accepted, and what a
    /// connection is made to is the address without its scheme.
    #[test]
    fn an_address_of_the_grammar_is_accepted(host in host(), port in 1u32..=65535) {
        let text = format!("tcp://{host}:{port}");
        prop_assert!(in_grammar(&text), "{}", text);
        prop_assert_eq!(cluster_address(&text), Some(format!("{host}:{port}")));
    }

    /// P1.1.9: the parser accepts exactly the grammar, on addresses with
    /// one thing changed and on any text.
    #[test]
    fn exactly_the_grammar_is_accepted(
        host in host(), port in 0u32..70_000,
        change in 0u8..12, at in any::<prop::sample::Index>(), c in prop::sample::select(":/.-_[]% 0aZ@\t+".chars().collect::<Vec<_>>()),
        any_text in "\\PC{0,30}",
    ) {
        let good = format!("tcp://{host}:{port}");
        let mut chars: Vec<char> = good.chars().collect();
        let i = at.index(chars.len() + 1);
        let changed: String = match change {
            0 => good.clone(),
            1 => good["tcp://".len()..].to_string(),
            2 => good.replacen("tcp://", "TCP://", 1),
            3 => format!("{good}/"),
            4 => format!("tcp://{host}"),
            5 => format!("tcp://{host}:0{port}"),
            6 => format!("tcp://{host}.:{port}"),
            7 => format!("tcp://-{host}:{port}"),
            8 => { chars.insert(i, c); chars.into_iter().collect() }
            9 => { if i < chars.len() { chars.remove(i); } chars.into_iter().collect() }
            10 => { if i < chars.len() { chars[i] = c; } chars.into_iter().collect() }
            _ => any_text,
        };
        prop_assert_eq!(cluster_address(&changed).is_some(), in_grammar(&changed), "{:?}", changed);
        if let Some(connect) = cluster_address(&changed) {
            prop_assert_eq!(format!("tcp://{connect}"), changed);
        }
    }

    /// P1.1.8: the cluster option is the flag if it is set, otherwise the
    /// variable if it is set, otherwise the file if it is set there, and
    /// not configured otherwise; whatever the values are, malformed or not.
    #[test]
    fn the_first_source_that_sets_the_option_wins(
        flag in prop::option::of("\\PC{0,12}"), variable in prop::option::of("\\PC{0,12}"), file in prop::option::of("\\PC{0,12}"),
    ) {
        let got = cluster_option(flag.as_deref(), variable.as_deref(), file.as_deref());
        let expected = if let Some(f) = &flag {
            Some((ClusterSource::Flag, f.as_str()))
        } else if let Some(e) = &variable {
            Some((ClusterSource::Environment, e.as_str()))
        } else {
            file.as_deref().map(|d| (ClusterSource::File, d))
        };
        prop_assert_eq!(got, expected);
        // Not configured exactly when none of the three sets it.
        prop_assert_eq!(got.is_none(), flag.is_none() && variable.is_none() && file.is_none());
    }
}
