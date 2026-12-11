// Feature: creusot-distributed-proving, Property 5: Invalid configurations and pin mismatches fail closed
// P-ID: P1.1.6, P1.1.8, P1.1.9, P2.1.3

//! The `dp.toml` format over generated texts: a text of the format reads
//! back as what was written, and a text with an option that the format
//! does not have, a value of the wrong type or an impossible time is
//! refused with a message that names it.

use dp_formats::dptoml::{cluster_address, cluster_option, ClusterSource, ProjectConfig};
use dp_testkit::gen::config_text::{print, project_config, refused_text};
use proptest::prelude::*;

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_config", 500))]

    #[test]
    fn a_text_of_the_format_reads_back(config in project_config()) {
        let text = print(&config);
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
