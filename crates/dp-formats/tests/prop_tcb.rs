// Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
// P-ID: P7.10.1, P7.10.2, P7.10.4, P7.10.6, P5.3.11, P7.8.5

//! The checker entries and checker tables of the TCB_Document as an
//! exchanged format (R7.10, R7.8 criteria 3 and 4): what `tcb::print`
//! writes, `tcb::checkers` and `tcb::tables` read back as the same values;
//! the tables of the repository's own document are read and printed and
//! read again unchanged; any text is read or refused without a panic, and
//! what is read has no problem; a document over the size limit is refused
//! before it is read; and no entry that is read has a banned option in
//! its option list.

use dp_formats::tcb::{self, CheckerEntry, OutcomeLabel, OutputRow, Tables};
use proptest::prelude::*;

fn word() -> impl Strategy<Value = String> {
    "[a-z][a-z0-9-]{0,8}"
}

/// A checker entry without a problem: the reference once, the
/// requirement of false for cpc, signature files that the options load,
/// and banned options that the list does not have.
fn entry(format: &'static str) -> impl Strategy<Value = CheckerEntry> {
    (
        word(),
        prop::collection::btree_set("[A-Z][a-z]{0,5}(/[a-z]{1,4})?\\.eo", 0..3),
        prop::collection::btree_set("--x-[a-z]{1,6}(=[a-z0-9\"\\\\ä]{0,4})?", 0..3),
        prop::collection::btree_set("--banned-[a-z]{1,6}", 0..3),
        any::<bool>(),
        0usize..4,
    )
        .prop_map(move |(name, files, extra, banned, confirmed, place)| {
            let mut options: Vec<String> = files.iter().map(|f| format!("--include={}/{f}", tcb::SIGNATURE)).collect();
            // One option of a name: the set may hold two values of one.
            let mut names: Vec<String> = Vec::new();
            for option in extra {
                let name = tcb::option_name(&option).to_string();
                if !names.contains(&name) && !option.contains(' ') {
                    names.push(name);
                    options.push(option);
                }
            }
            let at = place.min(options.len());
            options.insert(at, format!("--reference={}", tcb::INPUT));
            if format == "cpc" {
                options.push("--require-proof-of-false".to_string());
            }
            CheckerEntry {
                format: format.to_string(),
                name,
                options,
                signature_files: files.into_iter().collect(),
                banned_options: banned.into_iter().collect(),
                carcara_part_confirmed: (format == "alethe").then_some(confirmed),
            }
        })
}

fn entries() -> impl Strategy<Value = Vec<CheckerEntry>> {
    (prop::option::of(entry("cpc")), prop::option::of(entry("alethe")), any::<bool>()).prop_map(|(cpc, alethe, swap)| {
        let mut out: Vec<CheckerEntry> = cpc.into_iter().chain(alethe).collect();
        if swap {
            out.reverse();
        }
        out
    })
}

/// Tables without a problem: for each checker, rows that accept by an
/// exit status and a word, and the row for everything else last.
fn tables() -> impl Strategy<Value = Tables> {
    let rows = prop::collection::btree_map((0u32..300, "[a-z][a-z \"\\\\é]{0,8}[a-z]"), 0usize..3, 0..4);
    prop::collection::btree_map(word(), rows, 0..3).prop_map(|checkers| {
        let mut checker_output = Vec::new();
        for (checker, rows) in checkers {
            for ((status, output), outcome) in rows {
                let outcome = [tcb::ACCEPT, tcb::ACCEPT_WITH_TRUST_STEPS, tcb::REJECT][outcome];
                if output != tcb::ANY {
                    checker_output.push(OutputRow { checker: checker.clone(), status: status.to_string(), output, outcome: outcome.to_string() });
                }
            }
            checker_output.push(OutputRow {
                checker,
                status: tcb::ANY.to_string(),
                output: tcb::ANY.to_string(),
                outcome: tcb::REJECT.to_string(),
            });
        }
        let outcome_label =
            tcb::OUTCOME_LABELS.iter().map(|(o, l)| OutcomeLabel { outcome: o.to_string(), label: l.to_string() }).collect();
        Tables { checker_output, outcome_label }
    })
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_tcb", 600))]

    // Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
    #[test]
    fn the_checker_entries_and_tables_are_read_back_from_their_print(
        entries in entries(),
        tables in tables(),
        junk in prop::collection::vec(any::<u8>(), 0..200),
        at in any::<prop::sample::Index>(),
    ) {
        for e in &entries {
            prop_assert_eq!(e.problems(), Vec::<String>::new());
        }
        prop_assert_eq!(tables.problems(), Vec::<String>::new());
        let printed = tcb::print(&entries, &tables);
        let bytes = printed.as_bytes();
        let read_entries = tcb::checkers(bytes, bytes.len());
        let read_tables = tcb::tables(bytes, bytes.len());
        prop_assert_eq!(read_entries.as_ref(), Ok(&entries), "{}", printed);
        prop_assert_eq!(read_tables.as_ref(), Ok(&tables), "{}", printed);
        // The print of what was read is the print.
        prop_assert_eq!(tcb::print(&read_entries.unwrap(), &read_tables.unwrap()), printed.clone());
        // The size limit is checked before anything is read.
        if !bytes.is_empty() {
            prop_assert!(tcb::checkers(bytes, bytes.len() - 1).is_err());
            prop_assert!(tcb::tables(bytes, bytes.len() - 1).is_err());
        }
        // An unknown key in an entry or a row is refused, not ignored.
        if !entries.is_empty() {
            let with = printed.replacen("[[checker]]\n", "[[checker]]\nextra = \"x\"\n", 1);
            prop_assert!(tcb::checkers(with.as_bytes(), with.len()).is_err());
        }
        if !tables.checker_output.is_empty() {
            let with = printed.replacen("[[checker_output]]\n", "[[checker_output]]\nextra = \"x\"\n", 1);
            prop_assert!(tcb::tables(with.as_bytes(), with.len()).is_err());
        }
        // A banned option in an option list makes the document unusable
        // (P5.3.11).
        for (i, e) in entries.iter().enumerate() {
            let mut with = entries.clone();
            with[i].banned_options.push("--reference".to_string());
            let text = tcb::print(&with, &tables);
            prop_assert!(tcb::checkers(text.as_bytes(), text.len()).is_err(), "{:?}", e);
        }
        // Any bytes, and the print with a part cut out: read or refused,
        // and what is read has no problem.
        let mut cut = bytes.to_vec();
        if !cut.is_empty() {
            let i = at.index(cut.len());
            cut.truncate(i);
        }
        for text in [junk, cut] {
            if let Ok(read) = tcb::checkers(&text, 1 << 16) {
                for e in &read {
                    prop_assert_eq!(e.problems(), Vec::<String>::new());
                    prop_assert!(!e.options.iter().any(|o| e.banned_options.iter().any(|b| b == tcb::option_name(o))));
                }
            }
            if let Ok(read) = tcb::tables(&text, 1 << 16) {
                prop_assert_eq!(read.problems(), Vec::<String>::new());
            }
        }
    }
}

/// The repository's TCB_Document: its entries and tables are read,
/// printed in the form of the grammar, and read again as the same.
#[test]
fn the_tables_of_the_repository_are_read_printed_and_read_again() {
    let document = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/tcb.toml")).unwrap();
    let entries = tcb::checkers(&document, tcb::LIMIT).unwrap();
    let tables = tcb::tables(&document, tcb::LIMIT).unwrap();
    assert!(entries.iter().any(|e| e.format == "cpc"));
    let printed = tcb::print(&entries, &tables);
    assert_eq!(tcb::checkers(printed.as_bytes(), tcb::LIMIT).unwrap(), entries);
    assert_eq!(tcb::tables(printed.as_bytes(), tcb::LIMIT).unwrap(), tables);
    assert!(printed.starts_with("[[checker]]\nformat = \"cpc\"\nname = \"ethos\"\n"), "{printed}");
    // The limit of the format is that of the document.
    assert_eq!(dp_formats::limits::of("tcb-checker-entries"), Some(tcb::LIMIT));
    // Agreement of the tables with the labels of the requirements
    // (P7.8.5): accept is certified, and nothing else is.
    for (outcome, label) in tcb::OUTCOME_LABELS {
        assert_eq!(tables.label(outcome), label);
    }
    assert_eq!(tables.classify("ethos", Some(0), b"correct\n"), tcb::ACCEPT);
    assert_eq!(tables.classify("ethos", Some(0), b"incomplete\n"), tcb::ACCEPT_WITH_TRUST_STEPS);
    for (status, output) in [(Some(1), "correct\n"), (None, "correct\n"), (Some(0), "correct\nmore\n"), (Some(0), ""), (Some(0), "Correct\n")] {
        assert_eq!(tables.classify("ethos", status, output.as_bytes()), tcb::REJECT, "{status:?} {output:?}");
    }
    assert_eq!(tables.classify("another", Some(0), b"correct\n"), tcb::REJECT);
}
