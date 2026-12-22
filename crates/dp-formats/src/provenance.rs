//! Provenance_Records and Lemma messages (R3.2, R7.10). The grammars are
//! `docs/formats/provenance-record.abnf` and
//! `docs/formats/lemma-message.abnf`.
//!
//! A Lemma message carries the Lemma text and the Provenance_Record as the
//! bytes in which the Worker sent them. The identifier is the hash of
//! those bytes, so every receiver recomputes it without reading the text
//! against any vocabulary (R3.2 criterion 3), and the Lemma_Pool gives the
//! bytes back as it got them (criterion 5). The tag is the Worker's
//! signature over the text, the identifier and the record (criterion 4).
//!
//! Reading a message does not read its record or its text, and does not
//! check its identifier or its tag: the Admission_Checker does
//! (`dp_core::admission`), from the facts that the shell computes with the
//! functions of this module.

use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

use crate::{
    canonical_check,
    cluster::{a, bytes, err, err_at, hash, items, located, n, optional, optional_number, signature, text, Configuration, DecodeError},
    hash::{h, Hash},
    sexp::{self, Sexp},
};

/// The exchanged formats, as the format registry names them.
pub const RECORD_FORMAT: &str = "provenance-record";
pub const MESSAGE_FORMAT: &str = "lemma-message";

/// The tag of the identifier of a Lemma.
pub const TAG_LEMMA: &str = "dp/lemma/v1";
const SIG_LEMMA: &str = "dp/sig/lemma/v1";

/// The kind that a Canonical_Name encodes (R4.1 criterion 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum NameKind {
    Sort,
    Function,
    Hypothesis,
    Goal,
    Partition,
}

/// The kind of a Canonical_Name, if the text is one
/// (`docs/formats/canonical-name.abnf`): `dp_`, the letter of the kind,
/// `_`, and 52 characters of base 32.
pub fn name_kind(name: &str) -> Option<NameKind> {
    let b = name.as_bytes();
    if b.len() != crate::limits::CANONICAL_NAME || &b[..3] != b"dp_" || b[4] != b'_' {
        return None;
    }
    if !b[5..].iter().all(|c| c.is_ascii_lowercase() || (b'2'..=b'7').contains(c)) {
        return None;
    }
    Some(match b[3] {
        b's' => NameKind::Sort,
        b'f' => NameKind::Function,
        b'h' => NameKind::Hypothesis,
        b'g' => NameKind::Goal,
        b'p' => NameKind::Partition,
        _ => return None,
    })
}

/// A Provenance_Record (R3.2 criterion 1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProvenanceRecord {
    /// The source Goal_Version: the goal path and the Goal_Hash.
    pub goal: String,
    pub goal_hash: Hash,
    /// The source Job.
    pub job: String,
    /// The base Task_Hash of the source Job.
    pub base_task_hash: Hash,
    /// The Partition_Assumptions of the source Job, by Canonical_Name, in
    /// ascending order without repeats.
    pub partitions: Vec<String>,
    /// The SMT-LIB logic of the source Printed_Goal.
    pub logic: String,
    /// The Solver_Configuration: the prover, the seed, what the project
    /// declares of it, and the hash of the Driver that it names.
    pub prover: String,
    pub seed: Option<u64>,
    pub config: Configuration,
    pub driver_hash: Vec<u8>,
    /// The hash of the solver binary.
    pub binary_hash: Hash,
    /// The Worker identity.
    pub worker: String,
    /// The Dependency_Set, by Canonical_Name, in ascending order without
    /// repeats.
    pub deps: Vec<String>,
    /// The identifiers of the used Lemmas, in delivery order.
    pub used: Vec<Hash>,
    /// The Canonical_Name of the source's Negated_Goal_Assertion.
    pub neg_goal: String,
    /// The flag: the Dependency_Set has that name. A record whose flag
    /// says otherwise than its Dependency_Set is read; the
    /// Admission_Checker rejects its Lemma as malformed (criterion 6).
    pub neg_goal_in_deps: bool,
}

fn ascending(names: &[String]) -> bool {
    names.windows(2).all(|pair| pair[0] < pair[1])
}

fn flag(s: &Sexp) -> Result<bool, DecodeError> {
    match s.as_str() {
        Some("0") => Ok(false),
        Some("1") => Ok(true),
        _ => err_at(s, "expected a flag"),
    }
}

fn names(s: &Sexp, kind: Option<NameKind>) -> Result<Vec<String>, DecodeError> {
    let mut out = Vec::new();
    for item in items(s)? {
        let name = text(item)?;
        match name_kind(&name) {
            Some(found) if kind.is_none_or(|wanted| wanted == found) => out.push(name),
            _ => return err_at(item, "expected a Canonical_Name of the kind"),
        }
    }
    if !ascending(&out) {
        return err_at(s, "names that are not in ascending order");
    }
    Ok(out)
}

impl ProvenanceRecord {
    /// The pipeline hash of the Solver_Configuration.
    pub fn pipeline_hash(&self) -> Vec<u8> {
        self.config.pipeline_hash()
    }

    pub fn encode(&self) -> Sexp {
        Sexp::list([
            a(&self.goal),
            Sexp::atom(self.goal_hash.0),
            a(&self.job),
            Sexp::atom(self.base_task_hash.0),
            Sexp::list(self.partitions.iter().map(|p| a(p))),
            a(&self.logic),
            a(&self.prover),
            optional(self.seed),
            self.config.encode(),
            Sexp::atom(&self.driver_hash),
            Sexp::atom(self.binary_hash.0),
            a(&self.worker),
            Sexp::list(self.deps.iter().map(|d| a(d))),
            Sexp::list(self.used.iter().map(|u| Sexp::atom(u.0))),
            a(&self.neg_goal),
            n(u64::from(self.neg_goal_in_deps)),
        ])
    }

    pub fn decode(s: &Sexp) -> Result<ProvenanceRecord, DecodeError> {
        let [goal, goal_hash, job, base_task_hash, partitions, logic, prover, seed, config, driver_hash, binary_hash, worker, deps, used, neg_goal, neg_goal_in_deps] =
            items(s)?
        else {
            return err_at(s, "a Provenance_Record has sixteen fields");
        };
        let neg_goal_name = text(neg_goal)?;
        if name_kind(&neg_goal_name) != Some(NameKind::Goal) {
            return err_at(neg_goal, "expected the Canonical_Name of a Negated_Goal_Assertion");
        }
        Ok(ProvenanceRecord {
            goal: text(goal)?,
            goal_hash: hash(goal_hash)?,
            job: text(job)?,
            base_task_hash: hash(base_task_hash)?,
            partitions: names(partitions, Some(NameKind::Partition))?,
            logic: text(logic)?,
            prover: text(prover)?,
            seed: optional_number(seed)?,
            config: Configuration::decode(config)?,
            driver_hash: bytes(driver_hash)?,
            binary_hash: hash(binary_hash)?,
            worker: text(worker)?,
            deps: names(deps, None)?,
            used: items(used)?.iter().map(hash).collect::<Result<_, _>>()?,
            neg_goal: neg_goal_name,
            neg_goal_in_deps: flag(neg_goal_in_deps)?,
        })
    }

    /// The canonical printed form, in which the Worker sends the record.
    pub fn print(&self) -> Vec<u8> {
        sexp::print(&self.encode())
    }

    /// Reads a record of at most `limit` bytes. The input is taken only if
    /// it is the canonical print of what it says.
    pub fn parse(input: &[u8], limit: usize) -> Result<ProvenanceRecord, DecodeError> {
        let s = sexp::parse(input, limit).map_err(|e| DecodeError(e.into()))?;
        let record = located(&s, ProvenanceRecord::decode(&s))?;
        canonical_check::check(RECORD_FORMAT, input, &record.print()).map_err(|e| DecodeError(e.into()))?;
        Ok(record)
    }

    /// Whether the value is one that `parse` gives.
    pub fn well_formed(&self) -> bool {
        ProvenanceRecord::decode(&self.encode()).as_ref() == Ok(self)
    }
}

/// `id = H("dp/lemma/v1", text, record)`, over the bytes as they are.
pub fn lemma_id(lemma: &[u8], record: &[u8]) -> Hash {
    h(TAG_LEMMA, &[Sexp::atom(lemma), Sexp::atom(record)])
}

fn signed_bytes(lemma: &[u8], id: &Hash, record: &[u8]) -> Vec<u8> {
    sexp::print(&Sexp::list([a(SIG_LEMMA), Sexp::atom(lemma), Sexp::atom(id.0), Sexp::atom(record)]))
}

/// A Lemma message: the Lemma text, its Provenance_Record, its identifier
/// and its authentication tag, each as it was received.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LemmaMessage {
    /// The printed Lemma.
    pub text: Vec<u8>,
    /// The printed Provenance_Record.
    pub record: Vec<u8>,
    pub id: Hash,
    pub tag: [u8; 64],
}

impl LemmaMessage {
    /// The message of a Worker for a Lemma that it exports: the identifier
    /// and the tag are computed from the bytes that are sent.
    pub fn sign(text: Vec<u8>, record: &ProvenanceRecord, key: &SigningKey) -> LemmaMessage {
        let record = record.print();
        let id = lemma_id(&text, &record);
        let tag = key.sign(&signed_bytes(&text, &id, &record)).to_bytes();
        LemmaMessage { text, record, id, tag }
    }

    /// The hash of the received bytes of the text and the record.
    pub fn computed_id(&self) -> Hash {
        lemma_id(&self.text, &self.record)
    }

    /// The tag verifies for these exact bytes under `key`.
    pub fn verifies(&self, key: &VerifyingKey) -> bool {
        key.verify_strict(&signed_bytes(&self.text, &self.id, &self.record), &Signature::from_bytes(&self.tag)).is_ok()
    }

    /// The record of the message, if its bytes are one.
    pub fn provenance(&self, limit: usize) -> Result<ProvenanceRecord, DecodeError> {
        ProvenanceRecord::parse(&self.record, limit)
    }

    pub fn encode(&self) -> Vec<Sexp> {
        vec![Sexp::atom(&self.text), Sexp::atom(&self.record), Sexp::atom(self.id.0), Sexp::atom(self.tag)]
    }

    pub fn decode(fields: &[Sexp]) -> Result<LemmaMessage, DecodeError> {
        let [lemma, record, id, tag] = fields else { return err("a Lemma message has four fields") };
        Ok(LemmaMessage { text: bytes(lemma)?, record: bytes(record)?, id: hash(id)?, tag: signature(tag)? })
    }

    pub fn print(&self) -> Vec<u8> {
        sexp::print(&Sexp::List(std::iter::once(a(MESSAGE_FORMAT)).chain(self.encode()).collect()))
    }

    /// Reads a message of at most `limit` bytes.
    pub fn parse(input: &[u8], limit: usize) -> Result<LemmaMessage, DecodeError> {
        let s = sexp::parse(input, limit).map_err(|e| DecodeError(e.into()))?;
        let message = located(
            &s,
            match items(&s) {
                Ok([name, fields @ ..]) if name.as_str() == Some(MESSAGE_FORMAT) => LemmaMessage::decode(fields),
                Ok(_) => err_at(&s, "expected a Lemma message"),
                Err(e) => Err(e),
            },
        )?;
        canonical_check::check(MESSAGE_FORMAT, input, &message.print()).map_err(|e| DecodeError(e.into()))?;
        Ok(message)
    }
}
