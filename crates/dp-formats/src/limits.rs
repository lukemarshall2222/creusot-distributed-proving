//! The size limit of each exchanged format, in bytes (R7.10 criterion 5).
//!
//! These are the values of `<TBD-22>`: one per format, named here, and
//! equal to the `size_limit` of the format's entry in
//! `docs/formats/index.toml` (the test `tests/limits.rs` compares the
//! two). A program that reads a format passes the constant of that format
//! to its codec; no program chooses a limit of its own.

/// One Result message of a Worker.
pub const RESULT_MESSAGE: usize = 1 << 28;
/// One entry of the Result_Cache.
pub const CACHE_ENTRY: usize = 1 << 24;
/// The `dp` member of one node of a proof file.
pub const PROOFJSON_EXTENSION: usize = 1 << 20;
/// The manifest of one entry of the Certificate_Store.
pub const CERTIFICATE_MANIFEST: usize = 1 << 16;
/// One message of the cluster protocol. A Result message is one of them,
/// so this is not smaller than [`RESULT_MESSAGE`].
pub const PROTOCOL_MESSAGES: usize = 1 << 28;
/// One operator status report of the Coordinator.
pub const STATUS_REPORT: usize = 1 << 28;
/// A signed Worker registry or a signed revocation.
pub const WORKER_REGISTRY: usize = 1 << 20;
/// The Lock_File.
pub const LOCK_FILE: usize = 1 << 20;
/// One message between why3find and the Front_End. It holds a whole
/// printed task and its solver's output.
pub const DISPATCH: usize = 1 << 30;
/// One record of an event trace. A record holds the input of a step,
/// which can be a whole cluster message.
pub const EVENT_TRACE: usize = 1 << 28;
/// The project configuration `dp.toml`.
pub const SOLVER_CONFIGURATION: usize = 1 << 20;

/// The metadata of a corpus release: one entry per exported Goal_Version.
pub const CORPUS_METADATA: usize = 1 << 26;
/// The exclusion list of a corpus release: one line per candidate that is
/// not exported.
pub const CORPUS_EXCLUSIONS: usize = 1 << 26;

/// A CPC proof that is received for composition, and one that is printed
/// (R5.2 criterion 13).
pub const CPC_PROOF: usize = 1 << 28;
/// A Composed_Certificate with its input problem: a proof and a print of
/// a Goal.
pub const COMPOSED_CERTIFICATE: usize = 1 << 29;

/// The record of one checker run in an entry of the Certificate_Store:
/// the checker's identity and what it printed.
pub const CHECKER_OUTPUT: usize = 1 << 20;
/// The checker entries and tables of the TCB_Document: the document.
pub const TCB_CHECKER_ENTRIES: usize = TCB_DOCUMENT;

/// A Printed_Goal that the Canonicalizer reads (R4.1 criterion 10).
pub const SMTLIB_SCRIPT: usize = 1 << 28;
/// A Canonical_Name: `dp_`, the letter of the kind, `_` and 52 characters.
pub const CANONICAL_NAME: usize = 57;
/// The list of the solver-introduced name patterns.
pub const SOLVER_NAMES: usize = 1 << 16;

/// One Lemma text. Not smaller than `<TBD-12>`, the configured limit of
/// the Admission_Checker and the Lemma_Pool (R3.3 criterion 6).
pub const LEMMA_TERM: usize = 1 << 20;
/// One Provenance_Record.
pub const PROVENANCE_RECORD: usize = 1 << 20;
/// One Lemma message: a Lemma text, a Provenance_Record, an identifier
/// and a tag.
pub const LEMMA_MESSAGE: usize = 1 << 22;

/// One message of the solver channel: a Lemma text, or the terms of an
/// Instantiation_Hint.
pub const SOLVER_CHANNEL: usize = 1 << 21;
/// A recorded Partition tree (R3.5 criterion 1): its literals are terms of
/// one Printed_Goal. A working value, not a proposal.
pub const PARTITION_TREE: usize = 1 << 20;

/// The formats of the registry by name, with their limits.
pub const REGISTERED: [(&str, usize); 25] = [
    ("result-message", RESULT_MESSAGE),
    ("cache-entry", CACHE_ENTRY),
    ("proofjson-extension", PROOFJSON_EXTENSION),
    ("certificate-manifest", CERTIFICATE_MANIFEST),
    ("protocol-messages", PROTOCOL_MESSAGES),
    ("status-report", STATUS_REPORT),
    ("lock-file", LOCK_FILE),
    ("dispatch", DISPATCH),
    ("event-trace", EVENT_TRACE),
    ("solver-configuration", SOLVER_CONFIGURATION),
    ("corpus-metadata", CORPUS_METADATA),
    ("corpus-exclusions", CORPUS_EXCLUSIONS),
    ("worker-registry", WORKER_REGISTRY),
    ("cpc-proof", CPC_PROOF),
    ("composed-certificate", COMPOSED_CERTIFICATE),
    ("checker-output", CHECKER_OUTPUT),
    ("tcb-checker-entries", TCB_CHECKER_ENTRIES),
    ("smtlib-script", SMTLIB_SCRIPT),
    ("canonical-name", CANONICAL_NAME),
    ("solver-names", SOLVER_NAMES),
    ("lemma-term", LEMMA_TERM),
    ("provenance-record", PROVENANCE_RECORD),
    ("lemma-message", LEMMA_MESSAGE),
    ("solver-channel", SOLVER_CHANNEL),
    ("partition-tree", PARTITION_TREE),
];

// Formats that the registry lists as pending, and files that only the
// program that wrote them reads.

/// The TCB_Document.
pub const TCB_DOCUMENT: usize = 1 << 20;
/// The durable state of a Coordinator, and the revocation list that the
/// Front_End keeps.
pub const LOCAL_STATE: usize = 1 << 24;

/// The limit of a registered format.
pub fn of(format: &str) -> Option<usize> {
    REGISTERED.iter().find(|(name, _)| *name == format).map(|(_, limit)| *limit)
}
