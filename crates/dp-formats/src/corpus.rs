//! The metadata and the exclusion list of a corpus release (R6.1 criteria
//! 2, 4 and 6; design C19).
//!
//! The Corpus_Exporter (`eval/corpus/`) writes both files, as canonical
//! S-expressions; this module is their codec. A release is published and
//! compared by its content hash, so only the canonical print of a value is
//! read. What a release must hold of itself is part of the format, and a
//! file that breaks it is refused:
//!
//! - the entries are in the strict order of their keys (source project,
//!   file, goal path), so no Goal_Version is there twice, and so are the
//!   candidates of an exclusion list, so each has one reason;
//! - the prints of an entry are in the strict order of their provers, and
//!   there is at least one;
//! - an entry is a Canary_Goal, with a reference to its invalidity witness
//!   and the known status invalid, or it has a hardness class and another
//!   status, never both;
//! - a proved-hard entry has a proof in every repetition and a median
//!   time, and an unsolved one lacks a proof in at least one.

use crate::{
    hash::Hash,
    sexp::{self, Fault, Sexp},
};

/// The name of the metadata format in the format registry.
pub const METADATA: &str = "corpus-metadata";
/// The name of the exclusion-list format in the format registry.
pub const EXCLUSIONS: &str = "corpus-exclusions";

/// One Printed_Goal of an entry: the print for one Driver and
/// Transformation_Pipeline of the reference Portfolio. Its file in the
/// release is `goals/<task hash in hex><extension>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Print {
    pub prover: String,
    /// The pinned version of the solver.
    pub version: String,
    /// The Driver hash: why3find's digest of the prover configuration.
    pub driver: Vec<u8>,
    /// The Transformation_Pipeline hash; empty for no transformation.
    pub pipeline: Vec<u8>,
    pub task_hash: Hash,
    /// The extension of the file that the solver reads, with its dot.
    pub extension: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    ProvedHard,
    Unsolved,
}

/// The hardness-measurement values of an entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hardness {
    pub class: Class,
    /// The median time to a proof over the repetitions with one, in
    /// reference microseconds; none when no repetition has a proof.
    pub median_micros: Option<u64>,
    /// The number of repetitions with a proof.
    pub proved: u64,
}

/// The known status of a Goal_Version.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Valid,
    Unknown,
    Invalid,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    // The source.
    pub project: String,
    pub commit: String,
    /// The license identifier of the source project.
    pub license: String,
    /// The file of the Goal in the project.
    pub file: String,
    // Where the Goal is in the Rust source.
    pub krate: String,
    pub module: String,
    pub function: String,
    // The Goal.
    /// why3find's goal path.
    pub path: String,
    pub goal_hash: Hash,
    /// The Sibling_Goals group.
    pub siblings: String,
    pub status: Status,
    // The versions of the tools that generated the Goal.
    pub creusot: String,
    pub why3: String,
    pub why3find: String,
    pub prints: Vec<Print>,
    /// None for a Canary_Goal, which is not selected by hardness.
    pub hardness: Option<Hardness>,
    /// The canary flag: the reference to the invalidity witness.
    pub canary: Option<String>,
}

impl Entry {
    /// What a release has one entry for.
    pub fn key(&self) -> (&str, &str, &str) {
        (&self.project, &self.file, &self.path)
    }
}

/// The parameters of the selection (R6.1 criterion 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    /// `<TBD-1>`: the budget of the Local_Fast_Pass, in microseconds.
    pub fast_micros: u64,
    /// `<TBD-16>`: the median time above which a proved Goal is hard.
    pub hard_micros: u64,
    /// `<TBD-36>`: the reference time limit per Goal.
    pub limit_micros: u64,
    /// `<TBD-17>`: the number of repetitions.
    pub repetitions: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Metadata {
    pub params: Params,
    /// The run identifier of the hardness measurement.
    pub run_id: String,
    /// The hash of the raw data of that run.
    pub raw_hash: Hash,
    /// The hash of the corpus configuration.
    pub config_hash: Hash,
    /// The measurement was a smoke run: its values are test values and
    /// the release is evidence for nothing.
    pub smoke: bool,
    pub entries: Vec<Entry>,
}

/// Why a candidate is not in the release (R6.1 criterion 6).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    NotHard,
    ExportFailure,
    License,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Excluded {
    pub project: String,
    pub file: String,
    pub path: String,
    pub reason: Reason,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exclusions(pub Vec<Excluded>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodeError {
    pub format: &'static str,
    pub fault: Fault,
}

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}: {}", self.format, self.fault)
    }
}

impl std::error::Error for DecodeError {}

type Decoded<T> = Result<T, Fault>;

fn bad<T>(s: &Sexp, what: &str) -> Decoded<T> {
    Err(Fault::at(s, what))
}

fn text(s: &Sexp) -> Decoded<String> {
    s.as_str().map(str::to_string).ok_or_else(|| Fault::at(s, "text"))
}

fn bytes(s: &Sexp) -> Decoded<Vec<u8>> {
    s.as_atom().map(<[u8]>::to_vec).ok_or_else(|| Fault::at(s, "bytes"))
}

fn number(s: &Sexp) -> Decoded<u64> {
    let t = s.as_str().ok_or_else(|| Fault::at(s, "number"))?;
    let canonical =
        !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()) && (t == "0" || !t.starts_with('0'));
    match t.parse() {
        Ok(v) if canonical => Ok(v),
        _ => bad(s, "number"),
    }
}

fn hash32(s: &Sexp) -> Decoded<Hash> {
    s.as_atom().and_then(|b| <[u8; 32]>::try_from(b).ok()).map(Hash).ok_or_else(|| Fault::at(s, "hash"))
}

/// The items of the list `s` after its tag `tag`.
fn tagged<'a>(s: &'a Sexp, tag: &str) -> Decoded<&'a [Sexp]> {
    match s.as_list() {
        Some([first, rest @ ..]) if first.as_str() == Some(tag) => Ok(rest),
        _ => bad(s, tag),
    }
}

fn num(v: u64) -> Sexp {
    Sexp::atom(v.to_string())
}

fn group<const N: usize>(tag: &str, items: [Sexp; N]) -> Sexp {
    Sexp::List(std::iter::once(Sexp::atom(tag)).chain(items).collect())
}

impl Class {
    pub fn name(self) -> &'static str {
        match self {
            Class::ProvedHard => "proved-hard",
            Class::Unsolved => "unsolved",
        }
    }
}

impl Status {
    pub fn name(self) -> &'static str {
        match self {
            Status::Valid => "valid",
            Status::Unknown => "unknown",
            Status::Invalid => "invalid",
        }
    }
}

impl Reason {
    pub fn name(self) -> &'static str {
        match self {
            Reason::NotHard => "not-hard",
            Reason::ExportFailure => "export-failure",
            Reason::License => "license",
        }
    }
}

impl Print {
    fn to_sexp(&self) -> Sexp {
        Sexp::list([
            Sexp::atom(&self.prover),
            Sexp::atom(&self.version),
            Sexp::atom(&self.driver),
            Sexp::atom(&self.pipeline),
            Sexp::atom(self.task_hash.0),
            Sexp::atom(&self.extension),
        ])
    }

    fn of_sexp(s: &Sexp) -> Decoded<Print> {
        let Some([prover, version, driver, pipeline, task_hash, extension]) = s.as_list() else {
            return bad(s, "print");
        };
        Ok(Print {
            prover: text(prover)?,
            version: text(version)?,
            driver: bytes(driver)?,
            pipeline: bytes(pipeline)?,
            task_hash: hash32(task_hash)?,
            extension: text(extension)?,
        })
    }
}

impl Entry {
    fn to_sexp(&self) -> Sexp {
        group(
            "entry",
            [
                group(
                    "source",
                    [Sexp::atom(&self.project), Sexp::atom(&self.commit), Sexp::atom(&self.license), Sexp::atom(&self.file)],
                ),
                group("rust", [Sexp::atom(&self.krate), Sexp::atom(&self.module), Sexp::atom(&self.function)]),
                group(
                    "goal",
                    [
                        Sexp::atom(&self.path),
                        Sexp::atom(self.goal_hash.0),
                        Sexp::atom(&self.siblings),
                        Sexp::atom(self.status.name()),
                    ],
                ),
                group("tools", [Sexp::atom(&self.creusot), Sexp::atom(&self.why3), Sexp::atom(&self.why3find)]),
                Sexp::List(std::iter::once(Sexp::atom("prints")).chain(self.prints.iter().map(Print::to_sexp)).collect()),
                match &self.hardness {
                    None => group("hardness", []),
                    Some(h) => group(
                        "hardness",
                        [Sexp::atom(h.class.name()), Sexp::list(h.median_micros.map(num)), num(h.proved)],
                    ),
                },
                match &self.canary {
                    None => group("canary", []),
                    Some(witness) => group("canary", [Sexp::atom(witness)]),
                },
            ],
        )
    }

    fn of_sexp(s: &Sexp, repetitions: u64) -> Decoded<Entry> {
        let [source, rust, goal, tools, prints, hardness, canary] = tagged(s, "entry")? else {
            return bad(s, "entry");
        };
        let [project, commit, license, file] = tagged(source, "source")? else { return bad(source, "source") };
        let [krate, module, function] = tagged(rust, "rust")? else { return bad(rust, "rust") };
        let [path, goal_hash, siblings, status] = tagged(goal, "goal")? else { return bad(goal, "goal") };
        let [creusot, why3, why3find] = tagged(tools, "tools")? else { return bad(tools, "tools") };
        let status_value = match status.as_str() {
            Some("valid") => Status::Valid,
            Some("unknown") => Status::Unknown,
            Some("invalid") => Status::Invalid,
            _ => return bad(status, "status"),
        };
        let print_items = tagged(prints, "prints")?;
        let print_values = print_items.iter().map(Print::of_sexp).collect::<Decoded<Vec<_>>>()?;
        if print_values.is_empty() {
            return bad(prints, "an entry without a print");
        }
        for (pair, item) in print_values.windows(2).zip(print_items.iter().skip(1)) {
            if pair[0].prover >= pair[1].prover {
                return bad(item, "prints out of order");
            }
        }
        let hardness_value = match tagged(hardness, "hardness")? {
            [] => None,
            [class, median, proved] => {
                let class_value = match class.as_str() {
                    Some("proved-hard") => Class::ProvedHard,
                    Some("unsolved") => Class::Unsolved,
                    _ => return bad(class, "hardness class"),
                };
                let median_micros = match median.as_list() {
                    Some([]) => None,
                    Some([m]) => Some(number(m)?),
                    _ => return bad(median, "median"),
                };
                let proved_value = number(proved)?;
                // The class is what the repetitions say (R6.1, the rule
                // hard): unsolved when one of them has no proof.
                if proved_value > repetitions || (class_value == Class::Unsolved) != (proved_value < repetitions) {
                    return bad(proved, "repetitions with a proof against the class");
                }
                if median_micros.is_some() != (proved_value > 0) {
                    return bad(median, "median against the repetitions with a proof");
                }
                Some(Hardness { class: class_value, median_micros, proved: proved_value })
            }
            _ => return bad(hardness, "hardness"),
        };
        let canary_value = match tagged(canary, "canary")? {
            [] => None,
            [witness] => Some(text(witness)?),
            _ => return bad(canary, "canary"),
        };
        if hardness_value.is_some() == canary_value.is_some() {
            return bad(canary, "a canary flag and a hardness class, or neither");
        }
        if canary_value.is_some() != (status_value == Status::Invalid) {
            return bad(status, "status against the canary flag");
        }
        Ok(Entry {
            project: text(project)?,
            commit: text(commit)?,
            license: text(license)?,
            file: text(file)?,
            krate: text(krate)?,
            module: text(module)?,
            function: text(function)?,
            path: text(path)?,
            goal_hash: hash32(goal_hash)?,
            siblings: text(siblings)?,
            status: status_value,
            creusot: text(creusot)?,
            why3: text(why3)?,
            why3find: text(why3find)?,
            prints: print_values,
            hardness: hardness_value,
            canary: canary_value,
        })
    }
}

/// Reads `input` as the canonical print of a value of `format`.
fn decode<T>(
    format: &'static str,
    input: &[u8],
    limit: usize,
    of_sexp: impl Fn(&Sexp) -> Decoded<T>,
    encode: impl Fn(&T) -> Vec<u8>,
) -> Result<T, DecodeError> {
    let s = sexp::parse(input, limit).map_err(|e| DecodeError { format, fault: e.into() })?;
    let value = of_sexp(&s).map_err(|e| DecodeError { format, fault: e.within(&s).located(&s) })?;
    crate::canonical_check::check(format, input, &encode(&value)).map_err(|e| DecodeError { format, fault: e.into() })?;
    Ok(value)
}

impl Metadata {
    pub fn encode(&self) -> Vec<u8> {
        let p = &self.params;
        sexp::print(&group(
            METADATA,
            [
                group("params", [num(p.fast_micros), num(p.hard_micros), num(p.limit_micros), num(p.repetitions)]),
                group(
                    "measurement",
                    [
                        Sexp::atom(&self.run_id),
                        Sexp::atom(self.raw_hash.0),
                        Sexp::atom(self.config_hash.0),
                        Sexp::atom(if self.smoke { "smoke" } else { "full" }),
                    ],
                ),
                Sexp::List(std::iter::once(Sexp::atom("entries")).chain(self.entries.iter().map(Entry::to_sexp)).collect()),
            ],
        ))
    }

    /// Parses the metadata of a release. Only the canonical print of a
    /// value that holds what the module states is read.
    pub fn decode(input: &[u8], limit: usize) -> Result<Metadata, DecodeError> {
        decode(METADATA, input, limit, Metadata::of_sexp, Metadata::encode)
    }

    fn of_sexp(s: &Sexp) -> Decoded<Metadata> {
        let [params, measurement, entries] = tagged(s, METADATA)? else { return bad(s, METADATA) };
        let [fast, hard, limit, repetitions] = tagged(params, "params")? else { return bad(params, "params") };
        let [run_id, raw_hash, config_hash, smoke] = tagged(measurement, "measurement")? else {
            return bad(measurement, "measurement");
        };
        let params_value = Params {
            fast_micros: number(fast)?,
            hard_micros: number(hard)?,
            limit_micros: number(limit)?,
            repetitions: number(repetitions)?,
        };
        if params_value.repetitions == 0 {
            return bad(repetitions, "no repetition");
        }
        let items = tagged(entries, "entries")?;
        let values =
            items.iter().map(|e| Entry::of_sexp(e, params_value.repetitions)).collect::<Decoded<Vec<_>>>()?;
        for (pair, item) in values.windows(2).zip(items.iter().skip(1)) {
            if pair[0].key() >= pair[1].key() {
                return bad(item, "entries out of order");
            }
        }
        Ok(Metadata {
            params: params_value,
            run_id: text(run_id)?,
            raw_hash: hash32(raw_hash)?,
            config_hash: hash32(config_hash)?,
            smoke: match smoke.as_str() {
                Some("smoke") => true,
                Some("full") => false,
                _ => return bad(smoke, "smoke flag"),
            },
            entries: values,
        })
    }
}

impl Exclusions {
    pub fn encode(&self) -> Vec<u8> {
        sexp::print(&Sexp::List(
            std::iter::once(Sexp::atom(EXCLUSIONS))
                .chain(self.0.iter().map(|x| {
                    Sexp::list([
                        Sexp::atom(&x.project),
                        Sexp::atom(&x.file),
                        Sexp::atom(&x.path),
                        Sexp::atom(x.reason.name()),
                    ])
                }))
                .collect(),
        ))
    }

    /// Parses the exclusion list of a release. A candidate is there once.
    pub fn decode(input: &[u8], limit: usize) -> Result<Exclusions, DecodeError> {
        decode(EXCLUSIONS, input, limit, Exclusions::of_sexp, Exclusions::encode)
    }

    fn of_sexp(s: &Sexp) -> Decoded<Exclusions> {
        let items = tagged(s, EXCLUSIONS)?;
        let values = items
            .iter()
            .map(|x| {
                let Some([project, file, path, reason]) = x.as_list() else { return bad(x, "excluded candidate") };
                Ok(Excluded {
                    project: text(project)?,
                    file: text(file)?,
                    path: text(path)?,
                    reason: match reason.as_str() {
                        Some("not-hard") => Reason::NotHard,
                        Some("export-failure") => Reason::ExportFailure,
                        Some("license") => Reason::License,
                        _ => return bad(reason, "reason"),
                    },
                })
            })
            .collect::<Decoded<Vec<_>>>()?;
        for (pair, item) in values.windows(2).zip(items.iter().skip(1)) {
            if (&pair[0].project, &pair[0].file, &pair[0].path) >= (&pair[1].project, &pair[1].file, &pair[1].path) {
                return bad(item, "candidates out of order");
            }
        }
        Ok(Exclusions(values))
    }
}

/// The version identifier of a release (R6.1 criterion 9): the hash of
/// its canonical printed form, which is the print of its metadata, the
/// print of its exclusion list and its Printed_Goals. The Printed_Goals
/// are named by their Task_Hashes in the metadata, so the two files stand
/// for the whole release.
pub fn version(metadata: &[u8], exclusions: &[u8]) -> Hash {
    crate::hash::h(TAG_CORPUS, &[Sexp::atom(metadata), Sexp::atom(exclusions)])
}

/// The domain tag of a release's version identifier.
pub const TAG_CORPUS: &str = "dp/corpus/v1";
