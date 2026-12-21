//! The checker entries of the TCB_Document `docs/tcb.toml` (R7.8 criterion
//! 4, R5.3 criteria 2, 13 and 16; TB-11).
//!
//! An entry records, for one Checkable_Proof_Format, the Certificate_Checker
//! and the exact option list of a check. The Front_End runs a checker with
//! this list and with no other option. Two words of an option stand for
//! what a run supplies: `<signature>` is the directory of the pinned
//! signature files, and `<input>` is the reference file, the Front_End's
//! own print of the Goal.
//!
//! The document also has the two tables that turn what a checker did into
//! a label (R7.8 criterion 3, R5.3): the checker-output table, from a
//! checker's exit status and output to a checker outcome, and the
//! outcome-to-label table. The classifier of this module reads the first
//! table, so what a Session does with a checker's output is what the
//! document says.
//!
//! The rest of the document (items, tools, the information order) is read
//! by `tools/tcb-check` and is not decoded here.

use std::fmt;

use serde::{Deserialize, Serialize};

/// Size limit of the document.
pub const LIMIT: usize = crate::limits::TCB_DOCUMENT;

pub const SIGNATURE: &str = "<signature>";
pub const INPUT: &str = "<input>";

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CheckerEntry {
    /// The Checkable_Proof_Format: `cpc` or `alethe`.
    pub format: String,
    /// The name of the checker's Lock_File entry.
    pub name: String,
    /// The option list of a check, in order.
    pub options: Vec<String>,
    /// The signature files that the options name, as paths in the pinned
    /// signature directory.
    pub signature_files: Vec<String>,
    /// Options that no run may have (R5.3 criterion 16), by name, without
    /// a value.
    pub banned_options: Vec<String>,
    /// Alethe only: whether the Carcara part of AS-6 is confirmed.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub carcara_part_confirmed: Option<bool>,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Error(pub String);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TCB_Document checker entries: {}", self.0)
    }
}

impl std::error::Error for Error {}

/// The name of an option: its text up to `=`.
pub fn option_name(option: &str) -> &str {
    option.split('=').next().unwrap_or(option)
}

impl CheckerEntry {
    /// What is wrong with the entry; nothing for an entry that a Session
    /// may use.
    pub fn problems(&self) -> Vec<String> {
        let mut out = Vec::new();
        let mut say = |text: String| out.push(format!("checker entry {:?}: {text}", self.format));
        if !matches!(self.format.as_str(), "cpc" | "alethe") {
            say("the format is neither cpc nor alethe".to_string());
        }
        if self.name.is_empty() {
            say("no checker name".to_string());
        }
        if self.carcara_part_confirmed.is_some() != (self.format == "alethe") {
            say("carcara_part_confirmed belongs to the alethe entry, and only to it".to_string());
        }
        let mut seen = Vec::new();
        for option in &self.options {
            let name = option_name(option);
            if !name.starts_with('-') || option.chars().any(|c| c.is_whitespace() || c == '\'' || c == '%') {
                say(format!("{option:?} is not one option"));
            }
            if self.banned_options.iter().any(|b| b == name) {
                say(format!("the option list has the banned option {name}"));
            }
            if seen.contains(&name) && name != "--include" {
                say(format!("the option {name} is given twice"));
            }
            seen.push(name);
            // Only the two words that a run supplies stand in an option.
            let rest = option.replace(SIGNATURE, "").replace(INPUT, "");
            if rest.contains('<') || rest.contains('>') {
                say(format!("{option:?} has a word that no run supplies"));
            }
            if option.contains(INPUT) && option != &format!("--reference={INPUT}") {
                say(format!("{option:?}: the reference is given by --reference={INPUT} and by nothing else"));
            }
        }
        if self.options.iter().filter(|o| o.contains(INPUT)).count() != 1 {
            say(format!("the option list does not have --reference={INPUT} exactly once"));
        }
        // Without it the checker accepts a proof of anything.
        if self.format == "cpc" && !self.options.iter().any(|o| o == "--require-proof-of-false") {
            say("the option list does not have --require-proof-of-false".to_string());
        }
        // The signature files are those that the options name, and no others.
        let named: Vec<String> = self
            .options
            .iter()
            .filter_map(|o| o.split_once(&format!("{SIGNATURE}/")).map(|(_, file)| file.to_string()))
            .collect();
        for option in self.options.iter().filter(|o| o.contains(SIGNATURE)) {
            if !option.starts_with(&format!("--include={SIGNATURE}/")) {
                say(format!("{option:?}: a signature file is loaded by --include={SIGNATURE}/<file> and by nothing else"));
            }
        }
        for file in &named {
            if !self.signature_files.contains(file) {
                say(format!("the options load {file}, which is not among the signature files"));
            }
        }
        for file in &self.signature_files {
            if file.is_empty() || file.starts_with('/') || file.split('/').any(|part| part == ".." || part.is_empty()) {
                say(format!("{file:?} is not a path in the signature directory"));
            }
            if !named.contains(file) {
                say(format!("the signature file {file} is loaded by no option"));
            }
        }
        for banned in &self.banned_options {
            if !banned.starts_with('-') || banned.contains('=') {
                say(format!("{banned:?} is not the name of an option"));
            }
        }
        out
    }

    /// The options of one run: `signature` is the directory of the
    /// signature files and `reference` the reference file.
    pub fn arguments(&self, signature: &str, reference: &str) -> Vec<String> {
        self.options.iter().map(|o| o.replace(SIGNATURE, signature).replace(INPUT, reference)).collect()
    }
}

/// The checker entries of a TCB_Document. The size is checked before
/// anything is parsed; an entry with a problem, or two entries for one
/// format, make the whole document unusable.
pub fn checkers(text: &[u8], limit: usize) -> Result<Vec<CheckerEntry>, Error> {
    #[derive(Deserialize)]
    struct Document {
        #[serde(default)]
        checker: Vec<CheckerEntry>,
    }
    if text.len() > limit {
        return Err(Error(format!("{} bytes, the limit is {limit}", text.len())));
    }
    let text = std::str::from_utf8(text).map_err(|e| Error(format!("byte {}: not UTF-8", e.valid_up_to())))?;
    let document: Document = toml::from_str(text).map_err(|e| {
        let at = e.span().map_or(String::new(), |s| format!("byte {}: ", s.start));
        Error(format!("{at}{}", e.message()))
    })?;
    let mut problems: Vec<String> = document.checker.iter().flat_map(CheckerEntry::problems).collect();
    for (i, entry) in document.checker.iter().enumerate() {
        if document.checker[..i].iter().any(|e| e.format == entry.format) {
            problems.push(format!("two checker entries for the format {:?}", entry.format));
        }
    }
    if problems.is_empty() {
        Ok(document.checker)
    } else {
        Err(Error(problems.join("; ")))
    }
}

/// One row of the checker-output table: what a checker did, and the
/// checker outcome that it stands for. Rows are tried in their order and
/// the first that fits decides.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct OutputRow {
    /// The name of the checker's Lock_File entry.
    pub checker: String,
    /// The exit status as a decimal number, or `any`, which also fits a
    /// run that ended without an exit status.
    pub status: String,
    /// The last line of the output that is not empty, exactly, or `any`.
    pub output: String,
    pub outcome: String,
}

/// One row of the outcome-to-label table.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct OutcomeLabel {
    pub outcome: String,
    pub label: String,
}

/// The checker outcomes: the checker accepted the certificate, accepted
/// it with steps that it took on trust, or anything else.
pub const ACCEPT: &str = "accept";
pub const ACCEPT_WITH_TRUST_STEPS: &str = "accept-with-trust-steps";
pub const REJECT: &str = "reject";

/// The outcomes with the labels that R7.8 criterion 3 gives them.
pub const OUTCOME_LABELS: [(&str, &str); 3] =
    [(ACCEPT, "certified"), (ACCEPT_WITH_TRUST_STEPS, "checked-incomplete"), (REJECT, "unchecked")];

pub const ANY: &str = "any";

/// The two tables of a TCB_Document.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tables {
    pub checker_output: Vec<OutputRow>,
    pub outcome_label: Vec<OutcomeLabel>,
}

impl OutputRow {
    fn fits(&self, checker: &str, status: Option<u32>, last_line: Option<&str>) -> bool {
        self.checker == checker
            && (self.status == ANY || status.is_some_and(|s| self.status == s.to_string()))
            && (self.output == ANY || last_line == Some(self.output.as_str()))
    }
}

impl Tables {
    /// What is wrong with the tables; nothing for tables that a Session
    /// may use. They fail closed: whatever no row names is a rejection,
    /// and only an acceptance without steps taken on trust is certified.
    pub fn problems(&self) -> Vec<String> {
        let mut out = Vec::new();
        let known = |outcome: &str| OUTCOME_LABELS.iter().any(|(o, _)| *o == outcome);
        let mut checkers: Vec<&str> = Vec::new();
        for (i, row) in self.checker_output.iter().enumerate() {
            let shown = format!("checker_output row {} ({}, {}, {:?})", i + 1, row.checker, row.status, row.output);
            if row.checker.is_empty() {
                out.push(format!("{shown}: no checker"));
            }
            if !known(&row.outcome) {
                out.push(format!("{shown}: {:?} is no checker outcome", row.outcome));
            }
            // The number is written in one way, so that it is compared as text.
            if row.status != ANY && row.status.parse::<u32>().map(|n| n.to_string()) != Ok(row.status.clone()) {
                out.push(format!("{shown}: the status is neither an exit status nor {ANY}"));
            }
            if row.output != ANY && (row.output.trim().is_empty() || row.output.contains(['\n', '\r'])) {
                out.push(format!("{shown}: the output is neither one line that is not empty nor {ANY}"));
            }
            let earlier = &self.checker_output[..i];
            if earlier.iter().any(|e| e.checker == row.checker && e.status == ANY && e.output == ANY) {
                out.push(format!("{shown}: a row after the row for everything else is never reached"));
            }
            if earlier.iter().any(|e| (&e.checker, &e.status, &e.output) == (&row.checker, &row.status, &row.output)) {
                out.push(format!("{shown}: the row is there twice"));
            }
            let all = row.status == ANY && row.output == ANY;
            // An acceptance is named by the exit status and the word.
            if row.outcome != REJECT && (row.status == ANY || row.output == ANY) {
                out.push(format!("{shown}: an acceptance needs an exit status and the checker's word"));
            }
            if all && row.outcome != REJECT {
                out.push(format!("{shown}: everything else must be {REJECT}"));
            }
            if !checkers.contains(&row.checker.as_str()) {
                checkers.push(&row.checker);
            }
        }
        for checker in checkers {
            let last = self.checker_output.iter().filter(|r| r.checker == checker).next_back();
            if !last.is_some_and(|r| r.status == ANY && r.output == ANY) {
                out.push(format!("checker_output: the rows of {checker} do not end with a row for everything else"));
            }
        }
        for (outcome, label) in OUTCOME_LABELS {
            let rows: Vec<&OutcomeLabel> = self.outcome_label.iter().filter(|r| r.outcome == outcome).collect();
            match rows.as_slice() {
                [row] if row.label == label => {}
                [row] => out.push(format!("outcome_label: {outcome} gives {:?}, the requirements give {label}", row.label)),
                [] => out.push(format!("outcome_label: no row for {outcome}")),
                _ => out.push(format!("outcome_label: two rows for {outcome}")),
            }
        }
        for row in self.outcome_label.iter().filter(|r| !known(&r.outcome)) {
            out.push(format!("outcome_label: {:?} is no checker outcome", row.outcome));
        }
        out
    }

    /// The checker-output classifier: the outcome of the first row that
    /// fits what the checker did, and a rejection when none does. The
    /// output may be any bytes.
    pub fn classify(&self, checker: &str, status: Option<u32>, output: &[u8]) -> &str {
        let said = String::from_utf8_lossy(output);
        let last = said.lines().filter(|l| !l.trim().is_empty()).next_back();
        self.checker_output.iter().find(|row| row.fits(checker, status, last)).map_or(REJECT, |row| row.outcome.as_str())
    }

    /// The label of an outcome; unchecked for one that the table lacks.
    pub fn label(&self, outcome: &str) -> &str {
        self.outcome_label.iter().find(|r| r.outcome == outcome).map_or("unchecked", |r| r.label.as_str())
    }
}

/// The two tables of a TCB_Document. The size is checked before anything
/// is parsed; a problem of a table makes the whole document unusable.
pub fn tables(text: &[u8], limit: usize) -> Result<Tables, Error> {
    #[derive(Deserialize)]
    struct Document {
        #[serde(default)]
        checker_output: Vec<OutputRow>,
        #[serde(default)]
        outcome_label: Vec<OutcomeLabel>,
    }
    if text.len() > limit {
        return Err(Error(format!("{} bytes, the limit is {limit}", text.len())));
    }
    let text = std::str::from_utf8(text).map_err(|e| Error(format!("byte {}: not UTF-8", e.valid_up_to())))?;
    let document: Document = toml::from_str(text).map_err(|e| {
        let at = e.span().map_or(String::new(), |s| format!("byte {}: ", s.start));
        Error(format!("{at}{}", e.message()))
    })?;
    let tables = Tables { checker_output: document.checker_output, outcome_label: document.outcome_label };
    let problems = tables.problems();
    if problems.is_empty() {
        Ok(tables)
    } else {
        Err(Error(problems.join("; ")))
    }
}

/// The checker entries and the two tables as a document of their own, in
/// the one form in which this program writes them
/// (`docs/formats/tcb-checker-entries.abnf`). The readers above take it
/// back to the same values; they also read a TCB_Document that people
/// wrote, with its other tables.
pub fn print(entries: &[CheckerEntry], tables: &Tables) -> String {
    #[derive(Serialize)]
    struct Document<'a> {
        checker: &'a [CheckerEntry],
        checker_output: &'a [OutputRow],
        outcome_label: &'a [OutcomeLabel],
    }
    toml::to_string(&Document { checker: entries, checker_output: &tables.checker_output, outcome_label: &tables.outcome_label })
        .expect("strings, lists of strings and one boolean are TOML")
}

/// The entry of a format, which a Session that checks certificates of
/// that format must have.
pub fn checker<'a>(entries: &'a [CheckerEntry], format: &str) -> Result<&'a CheckerEntry, Error> {
    entries.iter().find(|e| e.format == format).ok_or_else(|| Error(format!("no checker entry for the format {format:?}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn cpc() -> CheckerEntry {
        CheckerEntry {
            format: "cpc".into(),
            name: "ethos".into(),
            options: vec![
                "--include=<signature>/Cpc.eo".into(),
                "--reference=<input>".into(),
                "--require-proof-of-false".into(),
            ],
            signature_files: vec!["Cpc.eo".into()],
            banned_options: vec!["--reference-define-fun".into()],
            carcara_part_confirmed: None,
        }
    }

    fn document(entries: &[CheckerEntry]) -> String {
        #[derive(Serialize)]
        struct Document<'a> {
            information_order: Vec<String>,
            checker: &'a [CheckerEntry],
        }
        toml::to_string_pretty(&Document { information_order: vec!["timeout".into()], checker: entries }).unwrap()
    }

    // P-ID: P5.3.8
    #[test]
    fn an_entry_is_read_as_written_and_gives_the_options_of_a_run() {
        let text = document(&[cpc()]);
        let entries = checkers(text.as_bytes(), LIMIT).unwrap();
        assert_eq!(entries, vec![cpc()]);
        assert_eq!(
            checker(&entries, "cpc").unwrap().arguments("/sig", "/tmp/reference.smt2"),
            ["--include=/sig/Cpc.eo", "--reference=/tmp/reference.smt2", "--require-proof-of-false"]
        );
        assert!(checker(&entries, "alethe").is_err());
        // Other tables of the document are not this codec's.
        let more = format!("{text}\n[[tool]]\nname = \"z3\"\n");
        assert_eq!(checkers(more.as_bytes(), LIMIT).unwrap(), vec![cpc()]);
        // A document without entries has none.
        assert_eq!(checkers(b"information_order = []\n", LIMIT).unwrap(), vec![]);
    }

    // P-ID: P5.3.8
    #[test]
    fn an_entry_that_a_session_must_not_use_is_refused() {
        let refused = |change: &dyn Fn(&mut CheckerEntry), expected: &str| {
            let mut entry = cpc();
            change(&mut entry);
            let error = checkers(document(&[entry]).as_bytes(), LIMIT).unwrap_err().to_string();
            assert!(error.contains(expected), "{expected:?} not in {error:?}");
        };
        refused(&|e| e.format = "lfsc".into(), "neither cpc nor alethe");
        refused(&|e| e.name.clear(), "no checker name");
        refused(&|e| e.options.push("--reference-define-fun".into()), "banned option --reference-define-fun");
        refused(&|e| e.options.retain(|o| o != "--require-proof-of-false"), "--require-proof-of-false");
        refused(&|e| e.options.retain(|o| !o.contains(INPUT)), "exactly once");
        refused(&|e| e.options.push("--reference=<input>".into()), "exactly once");
        refused(&|e| e.options.push("--include=<input>".into()), "by nothing else");
        refused(&|e| e.options.push("--include=<signature>/Other.eo".into()), "not among the signature files");
        refused(&|e| e.signature_files.push("Other.eo".into()), "loaded by no option");
        refused(&|e| e.signature_files = vec!["../Cpc.eo".into()], "not a path in the signature directory");
        refused(&|e| e.options.push("--stats=<level>".into()), "a word that no run supplies");
        refused(&|e| e.options.push("--stats --no-parse-let".into()), "is not one option");
        refused(&|e| e.options.push("proof.cpc".into()), "is not one option");
        refused(&|e| e.options.push("--require-proof-of-false".into()), "given twice");
        refused(&|e| e.options.push("--plugin=<signature>/Cpc.eo".into()), "--include=<signature>/<file>");
        refused(&|e| e.banned_options.push("--x=1".into()), "not the name of an option");
        refused(&|e| e.carcara_part_confirmed = Some(false), "belongs to the alethe entry");
        // Two entries for one format.
        let error = checkers(document(&[cpc(), cpc()]).as_bytes(), LIMIT).unwrap_err().to_string();
        assert!(error.contains("two checker entries"), "{error}");
    }

    #[test]
    fn what_is_not_a_document_is_refused_with_the_place() {
        let text = document(&[cpc()]);
        assert!(checkers(text.as_bytes(), 10).unwrap_err().to_string().contains("the limit is 10"));
        let error = checkers(b"[[checker]]\nformat = 1\n", LIMIT).unwrap_err().to_string();
        assert!(error.starts_with("TCB_Document checker entries: byte "), "{error}");
        // A member that no entry has.
        let unknown = text.replace("name = \"ethos\"", "name = \"ethos\"\nextra = 1");
        assert!(checkers(unknown.as_bytes(), LIMIT).unwrap_err().to_string().contains("extra"));
        assert!(checkers(&[0xff, 0xfe], LIMIT).unwrap_err().to_string().contains("not UTF-8"));
    }

    fn row(checker: &str, status: &str, output: &str, outcome: &str) -> OutputRow {
        OutputRow { checker: checker.into(), status: status.into(), output: output.into(), outcome: outcome.into() }
    }

    fn ethos_tables() -> Tables {
        Tables {
            checker_output: vec![
                row("ethos", "0", "correct", ACCEPT),
                row("ethos", "0", "incomplete", ACCEPT_WITH_TRUST_STEPS),
                row("ethos", ANY, ANY, REJECT),
            ],
            outcome_label: OUTCOME_LABELS
                .iter()
                .map(|(outcome, label)| OutcomeLabel { outcome: outcome.to_string(), label: label.to_string() })
                .collect(),
        }
    }

    #[test]
    fn the_classifier_gives_the_first_row_that_fits_and_rejects_everything_else() {
        let t = ethos_tables();
        assert_eq!(t.problems(), Vec::<String>::new());
        assert_eq!(t.classify("ethos", Some(0), b"correct\n"), ACCEPT);
        assert_eq!(t.classify("ethos", Some(0), b"a note\ncorrect\n\n  \n"), ACCEPT);
        assert_eq!(t.classify("ethos", Some(0), b"incomplete\n"), ACCEPT_WITH_TRUST_STEPS);
        for (status, output) in [
            (Some(1), &b"correct\n"[..]),
            (None, b"correct\n"),
            (Some(0), b""),
            (Some(0), b"incorrect\n"),
            (Some(0), b"correct\nError: more\n"),
            (Some(0), b"correct!\n"),
            (Some(0), b" correct\n"),
            (Some(0), b"\xff\xfe"),
            (Some(256), b"correct\n"),
        ] {
            assert_eq!(t.classify("ethos", status, output), REJECT, "{status:?} {output:?}");
        }
        // A checker that the table does not have accepts nothing.
        assert_eq!(t.classify("carcara", Some(0), b"correct\n"), REJECT);
        assert_eq!(Tables::default().classify("ethos", Some(0), b"correct\n"), REJECT);
        for (outcome, label) in OUTCOME_LABELS {
            assert_eq!(t.label(outcome), label);
        }
        assert_eq!(t.label("something"), "unchecked");
        assert_eq!(Tables::default().label(ACCEPT), "unchecked");
    }

    #[test]
    fn tables_that_do_not_fail_closed_are_refused() {
        #[track_caller]
        fn refused(change: impl FnOnce(&mut Tables), expected: &str) {
            let mut t = ethos_tables();
            change(&mut t);
            let problems = t.problems();
            assert!(problems.iter().any(|p| p.contains(expected)), "{expected:?} is not among {problems:?}");
        }
        refused(|t| t.checker_output[2].outcome = ACCEPT.into(), "everything else must be reject");
        refused(|t| t.checker_output[0].status = ANY.into(), "an acceptance needs an exit status");
        refused(|t| t.checker_output[1].output = ANY.into(), "an acceptance needs an exit status");
        refused(|t| drop(t.checker_output.pop()), "do not end with a row for everything else");
        refused(|t| t.checker_output.push(row("ethos", "0", "fine", ACCEPT)), "never reached");
        refused(|t| t.checker_output.insert(0, row("ethos", "0", "correct", ACCEPT)), "there twice");
        refused(|t| t.checker_output[0].outcome = "certified".into(), "no checker outcome");
        refused(|t| t.checker_output[0].status = "00".into(), "neither an exit status");
        refused(|t| t.checker_output[0].status = "-1".into(), "neither an exit status");
        refused(|t| t.checker_output[0].output = " ".into(), "neither one line");
        refused(|t| t.checker_output[0].output = "a\nb".into(), "neither one line");
        refused(|t| t.checker_output[0].checker = String::new(), "no checker");
        refused(|t| t.checker_output.push(row("carcara", "0", "valid", ACCEPT)), "rows of carcara do not end");
        refused(|t| t.outcome_label[1].label = "certified".into(), "the requirements give checked-incomplete");
        refused(|t| t.outcome_label[2].label = "certified".into(), "the requirements give unchecked");
        refused(|t| t.outcome_label[0].label = "proved-standalone".into(), "the requirements give certified");
        refused(|t| drop(t.outcome_label.remove(0)), "no row for accept");
        refused(|t| t.outcome_label.push(t.outcome_label[0].clone()), "two rows for accept");
        refused(|t| t.outcome_label.push(OutcomeLabel { outcome: "maybe".into(), label: "certified".into() }), "no checker outcome");
    }

    #[test]
    fn the_tables_are_read_from_a_document() {
        let text = "[[checker_output]]\nchecker = \"ethos\"\nstatus = \"0\"\noutput = \"correct\"\noutcome = \"accept\"\n\n\
            [[checker_output]]\nchecker = \"ethos\"\nstatus = \"any\"\noutput = \"any\"\noutcome = \"reject\"\n\n\
            [[outcome_label]]\noutcome = \"accept\"\nlabel = \"certified\"\n\n\
            [[outcome_label]]\noutcome = \"accept-with-trust-steps\"\nlabel = \"checked-incomplete\"\n\n\
            [[outcome_label]]\noutcome = \"reject\"\nlabel = \"unchecked\"\n";
        let t = tables(text.as_bytes(), LIMIT).unwrap();
        assert_eq!(t.checker_output.len(), 2);
        assert_eq!(t.classify("ethos", Some(0), b"correct"), ACCEPT);
        // Other parts of the document are passed over; a document without
        // the tables, one over the limit and one with an unknown field are
        // refused.
        assert!(tables(format!("information_order = []\n{text}").as_bytes(), LIMIT).is_ok());
        assert!(tables(b"", LIMIT).unwrap_err().0.contains("no row for accept"));
        assert!(tables(text.as_bytes(), 10).unwrap_err().0.contains("the limit is 10"));
        assert!(tables(text.replace("label = \"unchecked\"", "label = \"unchecked\"\nwhy = \"x\"").as_bytes(), LIMIT).is_err());
    }
}
