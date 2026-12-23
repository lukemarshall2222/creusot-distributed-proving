//! The `proof.json` extension (R2.3, R7.2; design: Data Models).
//!
//! Each Goal entry of a proof file gets one member `"dp"`: a JSON string
//! holding the base64 (RFC 4648, padded) encoding of the canonical
//! S-expression of a [`DpEntry`]. The string is opaque to a legacy writer,
//! and the canonical-input check has exact bytes to check (R7.10
//! criterion 8).
//!
//! As built: the label, the replay fields of the run that proved the Goal,
//! the Invalid field (the runs on the Goal that answered Invalid, R7.2
//! criterion 11), the conflict field (the Results of the Goal with a proof
//! label and those that answered Invalid, when it has both, R7.2 criterion
//! 7), and the import list, which is
//! empty, and for the label certified the content hash of the certificate's
//! entry in the Certificate_Store. For a label recorded from the leaf
//! Results of a partitioned Goal_Version it has the replay fields of every
//! leaf Result and the hash of the recorded Partition tree (R2.3 criterion
//! 6); otherwise the tree hash is the atom `absent`.

use std::path::{Path, PathBuf};

use crate::{
    cluster::Configuration,
    hash::Hash,
    sexp::{self, Fault, Sexp},
};

/// The labels of R7.2, by their names in `proof.json` and in reports.
pub const LABELS: [&str; 11] = [
    "proved-standalone",
    "certified",
    "invalid",
    "checked-incomplete",
    "unchecked",
    "timeout",
    "unknown",
    "failed",
    "unresolved",
    // Reserved for Lemma_Dependent_Results and Partitions.
    "proved-with-lemmas",
    "partition-proved",
];

/// Where the run of a replay entry took place.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Place {
    Local,
    Worker(String),
    /// The Result came from the Result_Cache; the entry says where it ran.
    Absent,
}

/// What a replay needs to run the proving run again (R2.3 criterion 1). A
/// field that the recorded Result has no value for is `None`, and the entry
/// has the marker absent in its place (criterion 7).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayFields {
    pub task_hash: Hash,
    pub result_id: Option<Hash>,
    /// The Driver, as why3find's digest of the prover configuration.
    pub driver: Vec<u8>,
    pub prover: String,
    /// The solver seed of the Solver_Configuration; `None` when it has none,
    /// and the prover ran with that of its prover configuration.
    pub seed: Option<u64>,
    /// The rest of the Solver_Configuration, with the pinned version.
    pub config: Configuration,
    pub binary_hash: Hash,
    pub place: Place,
    pub calibration_id: Option<Hash>,
    /// The Calibration value in millionths.
    pub velocity: Option<u64>,
    pub local_micros: Option<u64>,
    pub reference_micros: u64,
}

impl ReplayFields {
    /// The first field of R2.3 criterion 1 that has the marker absent: the
    /// entry is not replayable then (criterion 8).
    pub fn absent(&self) -> Option<&'static str> {
        [
            (self.result_id.is_none(), "Result identifier"),
            (self.place == Place::Absent, "Worker identity"),
            (self.calibration_id.is_none(), "Calibration identifier"),
            (self.velocity.is_none(), "Calibration value"),
            (self.local_micros.is_none(), "local time limit"),
        ]
        .into_iter()
        .find_map(|(absent, name)| absent.then_some(name))
    }
}

/// An accepted Result as the Invalid field and the conflict field name it
/// (R7.2 criteria 7 and 11).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunEntry {
    pub result_id: Option<Hash>,
    /// The name of its Solver_Configuration.
    pub config: String,
    pub prover: String,
    pub version: String,
    pub binary_hash: Hash,
    pub place: Place,
    /// It is a Lemma_Dependent_Result.
    pub lemma_dependent: bool,
}

/// A Result of a conflict: its proof label or, for an Invalid answer, the
/// word `invalid`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConflictEntry {
    pub said: String,
    pub run: RunEntry,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpEntry {
    pub label: String,
    /// One entry for a proof label (one for each leaf Result of a
    /// partitioned Goal_Version, with `tree`), none otherwise.
    pub replay: Vec<ReplayFields>,
    /// The identifiers of the Lemmas that the Result of a proof label
    /// imported, in the order of its import list (R2.3 criterion 3).
    pub imports: Vec<Hash>,
    /// The import-set hash of R1.3 criterion 1: that of `imports`.
    pub imports_hash: Hash,
    /// For the label certified: the content hash of the entry of the
    /// Certificate_Store that holds the certificate (R5.4 criterion 2).
    pub certificate: Option<Hash>,
    /// For a proof label recorded from the leaf Results of a partitioned
    /// Goal_Version: the hash of the canonical print of the recorded
    /// Partition tree, and `replay` has the fields of every leaf Result in
    /// the order of the tree (R2.3 criterion 6).
    pub tree: Option<Hash>,
    /// The Results of the conflict of the Goal (R7.2 criterion 7): those
    /// with a proof label, then those that answered Invalid. Empty when it
    /// has none.
    pub conflict: Vec<ConflictEntry>,
    /// The Results that answered Invalid (criterion 11).
    pub invalid: Vec<RunEntry>,
}

fn place_sexp(place: &Place) -> Sexp {
    match place {
        Place::Local => Sexp::list([Sexp::atom("local")]),
        Place::Worker(name) => Sexp::list([Sexp::atom("worker"), Sexp::atom(name)]),
        Place::Absent => Sexp::atom(ABSENT),
    }
}

fn place_of(place: &Sexp) -> Result<Place, DecodeError> {
    match place.as_list() {
        Some([tag]) if tag.as_str() == Some("local") => Ok(Place::Local),
        Some([tag, name]) if tag.as_str() == Some("worker") => Ok(Place::Worker(text(name)?)),
        None if place.as_str() == Some(ABSENT) => Ok(Place::Absent),
        _ => err_at(place, "place"),
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecodeError(pub Fault);

impl From<DecodeError> for Fault {
    fn from(e: DecodeError) -> Fault {
        e.0
    }
}

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "not a dp member of proof.json: {}", self.0)
    }
}

/// An error about the value `s`.
fn err_at<T>(s: &Sexp, what: &str) -> Result<T, DecodeError> {
    Err(DecodeError(Fault::at(s, what)))
}

const ABSENT: &str = "absent";

fn opt_num(v: Option<u64>) -> Sexp {
    match v {
        Some(v) => Sexp::list([Sexp::atom(v.to_string())]),
        None => Sexp::atom(ABSENT),
    }
}

fn number(s: &Sexp) -> Result<u64, DecodeError> {
    let t = s.as_str().ok_or_else(|| DecodeError(Fault::at(s, "number")))?;
    let canonical =
        !t.is_empty() && t.bytes().all(|b| b.is_ascii_digit()) && (t == "0" || !t.starts_with('0'));
    match t.parse() {
        Ok(v) if canonical => Ok(v),
        _ => err_at(s, "number"),
    }
}

fn opt_number(s: &Sexp) -> Result<Option<u64>, DecodeError> {
    match s.as_list() {
        Some([v]) => Ok(Some(number(v)?)),
        None if s.as_str() == Some(ABSENT) => Ok(None),
        _ => err_at(s, "optional number"),
    }
}

fn hash32(s: &Sexp) -> Result<Hash, DecodeError> {
    s.as_atom().and_then(|b| <[u8; 32]>::try_from(b).ok()).map(Hash).ok_or_else(|| DecodeError(Fault::at(s, "hash")))
}

fn text(s: &Sexp) -> Result<String, DecodeError> {
    s.as_str().map(str::to_string).ok_or_else(|| DecodeError(Fault::at(s, "text")))
}

fn opt_hash(v: Option<Hash>) -> Sexp {
    match v {
        Some(h) => Sexp::list([Sexp::atom(h.0)]),
        None => Sexp::atom(ABSENT),
    }
}

fn optional_hash(s: &Sexp) -> Result<Option<Hash>, DecodeError> {
    match s.as_list() {
        Some([h]) => Ok(Some(hash32(h)?)),
        None if s.as_str() == Some(ABSENT) => Ok(None),
        _ => err_at(s, "optional hash"),
    }
}

const LEMMA_DEPENDENT: &str = "lemma-dependent";
const STANDALONE: &str = "standalone";

impl RunEntry {
    fn sexp(&self) -> Sexp {
        Sexp::list([
            opt_hash(self.result_id),
            Sexp::atom(&self.config),
            Sexp::atom(&self.prover),
            Sexp::atom(&self.version),
            Sexp::atom(self.binary_hash.0),
            place_sexp(&self.place),
            Sexp::atom(if self.lemma_dependent { LEMMA_DEPENDENT } else { STANDALONE }),
        ])
    }

    fn from_sexp(s: &Sexp) -> Result<RunEntry, DecodeError> {
        match s.as_list() {
            Some([result_id, config, prover, version, binary_hash, place, kind]) => Ok(RunEntry {
                result_id: optional_hash(result_id)?,
                config: text(config)?,
                prover: text(prover)?,
                version: text(version)?,
                binary_hash: hash32(binary_hash)?,
                place: place_of(place)?,
                lemma_dependent: match kind.as_str() {
                    Some(LEMMA_DEPENDENT) => true,
                    Some(STANDALONE) => false,
                    _ => return err_at(kind, "lemma-dependent or standalone"),
                },
            }),
            _ => err_at(s, "run entry"),
        }
    }
}

impl ConflictEntry {
    fn from_sexp(s: &Sexp) -> Result<ConflictEntry, DecodeError> {
        let Some([said, run]) = s.as_list() else { return err_at(s, "conflict entry") };
        let name = text(said)?;
        if !LABELS.contains(&name.as_str()) {
            return err_at(said, "conflict entry");
        }
        Ok(ConflictEntry { said: name, run: RunEntry::from_sexp(run)? })
    }
}

impl ReplayFields {
    fn sexp(&self) -> Sexp {
        Sexp::list([
            Sexp::atom(self.task_hash.0),
            opt_hash(self.result_id),
            Sexp::atom(&self.driver),
            Sexp::atom(&self.prover),
            Sexp::list(self.seed.map(|seed| Sexp::atom(seed.to_string()))),
            self.config.encode(),
            Sexp::atom(self.binary_hash.0),
            place_sexp(&self.place),
            opt_hash(self.calibration_id),
            opt_num(self.velocity),
            opt_num(self.local_micros),
            Sexp::atom(self.reference_micros.to_string()),
        ])
    }

    fn from_sexp(s: &Sexp) -> Result<ReplayFields, DecodeError> {
        let Some([task_hash, result_id, driver, prover, seed, config, binary_hash, place, calibration_id, velocity, local, reference]) =
            s.as_list()
        else {
            return err_at(s, "replay fields");
        };
        let place = place_of(place)?;
        Ok(ReplayFields {
            task_hash: hash32(task_hash)?,
            driver: driver.as_atom().ok_or_else(|| DecodeError(Fault::at(driver, "driver")))?.to_vec(),
            result_id: optional_hash(result_id)?,
            prover: text(prover)?,
            seed: match seed.as_list() {
                Some([]) => None,
                Some([seed]) => Some(number(seed)?),
                _ => return err_at(seed, "seed"),
            },
            config: Configuration::decode(config).map_err(|e| DecodeError(e.0))?,
            binary_hash: hash32(binary_hash)?,
            place,
            calibration_id: optional_hash(calibration_id)?,
            velocity: opt_number(velocity)?,
            local_micros: opt_number(local)?,
            reference_micros: number(reference)?,
        })
    }
}

impl DpEntry {
    /// The canonical S-expression of the entry.
    pub fn encode(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([
            Sexp::atom("dp-entry"),
            Sexp::atom(&self.label),
            Sexp::list(self.replay.iter().map(ReplayFields::sexp)),
            Sexp::list(self.imports.iter().map(|id| Sexp::atom(id.0))),
            Sexp::atom(self.imports_hash.0),
            match self.certificate {
                Some(content) => Sexp::list([Sexp::atom(content.0)]),
                None => Sexp::atom(ABSENT),
            },
            match self.tree {
                Some(tree) => Sexp::list([Sexp::atom(tree.0)]),
                None => Sexp::atom(ABSENT),
            },
            if self.conflict.is_empty() {
                Sexp::atom(ABSENT)
            } else {
                let entry = |c: &ConflictEntry| Sexp::list([Sexp::atom(&c.said), c.run.sexp()]);
                Sexp::List(std::iter::once(Sexp::atom("conflict")).chain(self.conflict.iter().map(entry)).collect())
            },
            Sexp::list(self.invalid.iter().map(RunEntry::sexp)),
        ]))
    }

    pub fn decode(bytes: &[u8], limit: usize) -> Result<DpEntry, DecodeError> {
        let entry = DpEntry::decode_value(bytes, limit)?;
        crate::canonical_check::check(crate::canonical_check::PROOFJSON_EXTENSION, bytes, &entry.encode())
            .map_err(|e| DecodeError(e.into()))?;
        Ok(entry)
    }

    fn decode_value(bytes: &[u8], limit: usize) -> Result<DpEntry, DecodeError> {
        let s = sexp::parse(bytes, limit).map_err(|e| DecodeError(e.into()))?;
        // The offset of an error is that of the value which it is about,
        // in the print of the entry, which is the input (R7.10 criterion 2).
        DpEntry::of_sexp(&s).map_err(|e| DecodeError(e.0.within(&s).located(&s)))
    }

    fn of_sexp(s: &Sexp) -> Result<DpEntry, DecodeError> {
        let Some([tag, label, replay, imports, imports_hash, certificate, tree, conflict, invalid]) =
            s.as_list()
        else {
            return err_at(s, "entry");
        };
        if tag.as_str() != Some("dp-entry") {
            return err_at(tag, "entry");
        }
        let label_at = label;
        let label = text(label)?;
        if !LABELS.contains(&label.as_str()) {
            return err_at(label_at, "label");
        }
        let absent = |s: &Sexp| s.as_str() == Some(ABSENT);
        let imports = imports
            .as_list()
            .ok_or_else(|| DecodeError(Fault::at(imports, "imports")))?
            .iter()
            .map(hash32)
            .collect::<Result<Vec<_>, _>>()?;
        let tree = match tree.as_list() {
            Some([hash]) => Some(hash32(hash)?),
            None if absent(tree) => None,
            _ => return err_at(tree, "Partition tree hash"),
        };
        let certificate = match certificate.as_list() {
            Some([content]) => Some(hash32(content)?),
            None if absent(certificate) => None,
            _ => return err_at(certificate, "certificate"),
        };
        let conflict = match conflict.as_list() {
            Some([tag, entries @ ..]) if tag.as_str() == Some("conflict") && entries.len() >= 2 => {
                entries.iter().map(ConflictEntry::from_sexp).collect::<Result<Vec<_>, _>>()?
            }
            None if absent(conflict) => Vec::new(),
            _ => return err_at(conflict, "conflict"),
        };
        let invalid = invalid
            .as_list()
            .ok_or_else(|| DecodeError(Fault::at(invalid, "invalid")))?
            .iter()
            .map(RunEntry::from_sexp)
            .collect::<Result<Vec<_>, _>>()?;
        let replay = replay
            .as_list()
            .ok_or_else(|| DecodeError(Fault::at(replay, "replay")))?
            .iter()
            .map(ReplayFields::from_sexp)
            .collect::<Result<Vec<_>, _>>()?;
        Ok(DpEntry { label, replay, imports, imports_hash: hash32(imports_hash)?, certificate, tree, conflict, invalid })
    }

    /// The value of the member `"dp"`.
    pub fn to_member(&self) -> String {
        base64_encode(&self.encode())
    }

    /// Reads the value of a member `"dp"`. A string that is not the base64
    /// of the canonical form of an entry is rejected.
    pub fn from_member(member: &str, limit: usize) -> Result<DpEntry, DecodeError> {
        let bytes = base64_decode(member)
            .ok_or_else(|| DecodeError(Fault::at_byte(base64_fault(member), "base64")))?;
        // An offset in the entry is given as the offset, in the member, of
        // the first character that holds bits of that byte: the member is
        // the input.
        let entry = DpEntry::decode(&bytes, limit).map_err(|e| {
            let at = e.0.offset;
            DecodeError(Fault::at_byte((at / 3 * 4 + at % 3).min(member.len()), e.0.what))
        })?;
        // The base64 text has one form too: its padding bits are zero.
        crate::canonical_check::check(
            crate::canonical_check::PROOFJSON_EXTENSION,
            member.as_bytes(),
            entry.to_member().as_bytes(),
        )
        .map_err(|e| DecodeError(e.into()))?;
        Ok(entry)
    }
}

const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

/// RFC 4648 base64 with padding.
pub fn base64_encode(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let b = [chunk[0], *chunk.get(1).unwrap_or(&0), *chunk.get(2).unwrap_or(&0)];
        let n = u32::from(b[0]) << 16 | u32::from(b[1]) << 8 | u32::from(b[2]);
        let digit = |shift: u32| ALPHABET[(n >> shift & 63) as usize] as char;
        out.push(digit(18));
        out.push(digit(12));
        out.push(if chunk.len() > 1 { digit(6) } else { '=' });
        out.push(if chunk.len() > 2 { digit(0) } else { '=' });
    }
    out
}

/// Decodes RFC 4648 base64 with padding. Only the encoding that
/// [`base64_encode`] gives is accepted: no white space, no missing padding,
/// no non-zero bits after the last byte.
pub fn base64_decode(text: &str) -> Option<Vec<u8>> {
    let bytes = text.as_bytes();
    if bytes.len() % 4 != 0 {
        return None;
    }
    let value = |c: u8| ALPHABET.iter().position(|a| *a == c).map(|p| p as u32);
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    let groups = bytes.len() / 4;
    for (i, group) in bytes.chunks(4).enumerate() {
        let padding = group.iter().rev().take_while(|c| **c == b'=').count();
        if padding > 2 || (padding > 0 && i + 1 != groups) {
            return None;
        }
        let mut n = 0u32;
        for c in &group[..4 - padding] {
            n = n << 6 | value(*c)?;
        }
        n <<= 6 * padding as u32;
        let decoded = [(n >> 16) as u8, (n >> 8) as u8, n as u8];
        let keep = 3 - padding;
        if decoded[keep..].iter().any(|b| *b != 0) {
            return None;
        }
        out.extend_from_slice(&decoded[..keep]);
    }
    Some(out)
}

/// Where a text that `base64_decode` refuses stops being base64: the first
/// character outside the alphabet and the padding, or else the start of
/// the first group of four that does not decode, or else the end of a
/// text whose length is no multiple of four.
fn base64_fault(text: &str) -> usize {
    let bytes = text.as_bytes();
    if let Some(at) = bytes.iter().position(|c| *c != b'=' && !ALPHABET.contains(c)) {
        return at;
    }
    (0..bytes.len() / 4)
        .find(|group| base64_decode(&text[..4 * (group + 1)]).is_none())
        .map_or(bytes.len(), |group| 4 * group)
}

/// The proof file of a source file, as why3find names it: the path of the
/// file below the project directory, without its extension and with dots
/// between its parts, in `why3find.proofs`.
pub fn proof_file(dir: &Path, file: &str) -> PathBuf {
    let file = Path::new(file).with_extension("");
    let absolute = if file.is_absolute() { file } else { dir.join(file) };
    let relative = absolute.strip_prefix(dir).unwrap_or(&absolute).to_path_buf();
    let parts: Vec<_> = relative
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(p) => Some(p.to_string_lossy().into_owned()),
            _ => None,
        })
        .collect();
    dir.join("why3find.proofs").join(format!("{}.json", parts.join(".")))
}

