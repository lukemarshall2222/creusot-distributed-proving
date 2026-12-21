//! The checker entries and the checker tables of a TCB_Document (R7.8
//! criteria 3 and 4, R5.3 criteria 2, 13 and 16): the document decides
//! with which options a checker runs and what its answers mean.
//!
//! Reading must not panic. What is read is usable as it stands: no entry
//! has a banned option in its option list (P5.3.11), every entry gives
//! the reference exactly once, a CPC entry requires a proof of false, the
//! classifier accepts only by a row that names an exit status and the
//! checker's word, and the labels of the outcomes are those of the
//! requirements. And what is read is written and read back as the same
//! values.

use dp_formats::tcb::{self, CheckerEntry, Tables};

const LIMIT: usize = 1 << 16;

pub fn run(data: &[u8]) {
    let entries = tcb::checkers(data, LIMIT);
    let tables = tcb::tables(data, LIMIT);
    if data.len() > LIMIT {
        assert!(entries.is_err() && tables.is_err(), "a document over the size limit was read");
    }
    if let Ok(entries) = &entries {
        for (i, entry) in entries.iter().enumerate() {
            assert!(entry.problems().is_empty(), "an entry with a problem was read");
            assert!(entries[..i].iter().all(|e| e.format != entry.format), "two entries for one format");
            for option in &entry.options {
                let name = tcb::option_name(option);
                assert!(!entry.banned_options.iter().any(|b| b == name), "a banned option in an option list");
            }
            let arguments = entry.arguments("/signature", "/reference.smt2");
            assert_eq!(arguments.iter().filter(|a| *a == "--reference=/reference.smt2").count(), 1);
            assert!(entry.format != "cpc" || arguments.iter().any(|a| a == "--require-proof-of-false"));
            // Every signature file that a run loads is one of the entry.
            for argument in arguments.iter().filter(|a| a.contains("/signature")) {
                let file = argument.strip_prefix("--include=/signature/").expect("a signature file is loaded by --include");
                assert!(entry.signature_files.iter().any(|f| f == file));
            }
        }
    }
    if let Ok(tables) = &tables {
        assert!(tables.problems().is_empty(), "tables with a problem were read");
        for (outcome, label) in tcb::OUTCOME_LABELS {
            assert_eq!(tables.label(outcome), label);
        }
        // An acceptance is given by a row with an exit status and a word:
        // never to a run without an exit status, and never to no output.
        for row in &tables.checker_output {
            assert_eq!(tables.classify(&row.checker, None, row.output.as_bytes()), tcb::REJECT);
            assert_eq!(tables.classify(&row.checker, row.status.parse().ok(), b""), tcb::REJECT);
            assert_eq!(tables.classify(&row.checker, row.status.parse().ok(), b"\n \n"), tcb::REJECT);
        }
    }
    if let (Ok(entries), Ok(tables)) = (entries, tables) {
        round_trip(&entries, &tables);
    }
}

fn round_trip(entries: &[CheckerEntry], tables: &Tables) {
    let printed = tcb::print(entries, tables);
    assert_eq!(tcb::checkers(printed.as_bytes(), printed.len()).as_deref(), Ok(entries), "{printed}");
    assert_eq!(tcb::tables(printed.as_bytes(), printed.len()).as_ref(), Ok(tables), "{printed}");
}

pub fn seeds() -> Vec<Vec<u8>> {
    let document = dp_cert::TCB_DOCUMENT.as_bytes();
    let entries = tcb::checkers(document, tcb::LIMIT).expect("the TCB_Document of this build");
    let tables = tcb::tables(document, tcb::LIMIT).expect("the TCB_Document of this build");
    let printed = tcb::print(&entries, &tables);
    vec![
        printed.clone().into_bytes(),
        printed.replace("--require-proof-of-false", "--reference-define-fun").into_bytes(),
        printed.replace("status = \"0\"", "status = \"any\"").into_bytes(),
        format!("{printed}\n[[checker]]\nformat = \"alethe\"\nname = \"carcara\"\noptions = [\"--reference=<input>\"]\nsignature_files = []\nbanned_options = [\"--ignore-unknown-rules\"]\ncarcara_part_confirmed = false\n").into_bytes(),
        b"[[checker_output]]\nchecker = \"c\"\nstatus = \"any\"\noutput = \"any\"\noutcome = \"reject\"\n".to_vec(),
    ]
}
