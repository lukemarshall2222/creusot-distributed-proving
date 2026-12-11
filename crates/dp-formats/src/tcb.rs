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
//! The rest of the document (items, tools, the information order) is read
//! by `tools/tcb-check` and is not decoded here.

use std::fmt;

use serde::{Deserialize, Serialize};

/// Size limit of the document. A working value, not a proposal for
/// `<TBD-22>`.
pub const LIMIT: usize = 1 << 20;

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
}
