//! Fuzz harnesses (R7.10 criterion 6; design: Testing Strategy).
//!
//! One module per target, in the directory of its name. A harness is a
//! function `run(data)` that feeds the bytes to a parser of untrusted
//! input and asserts what must hold of whatever the parser accepts; it
//! must not panic on any input. `seeds()` gives well-formed inputs to
//! start from.
//!
//! - `smoke.rs` (`ci/fuzz-smoke`) runs every harness on its seeds, on
//!   mutations of them and on random bytes, with fixed seeds.
//! - `<target>/fuzz_target.rs` is the entry for libFuzzer; the package in
//!   `libfuzzer/` builds them (`sched/fuzz-nightly`).

#[path = "cache_entry/harness.rs"]
pub mod cache_entry;
#[path = "canonical_name/harness.rs"]
pub mod canonical_name;
#[path = "canonicalizer/harness.rs"]
pub mod canonicalizer;
#[path = "cert_manifest/harness.rs"]
pub mod cert_manifest;
#[path = "checker_output/harness.rs"]
pub mod checker_output;
#[path = "cjson/harness.rs"]
pub mod cjson;
#[path = "composed_certificate/harness.rs"]
pub mod composed_certificate;
#[path = "config_parser/harness.rs"]
pub mod config_parser;
#[path = "corpus_metadata/harness.rs"]
pub mod corpus_metadata;
#[path = "cpc_proof/harness.rs"]
pub mod cpc_proof;
#[path = "dispatch/harness.rs"]
pub mod dispatch;
#[path = "lemma_parser/harness.rs"]
pub mod lemma_parser;
#[path = "lemma_pool_ingest/harness.rs"]
pub mod lemma_pool_ingest;
#[path = "lock_file/harness.rs"]
pub mod lock_file;
#[path = "proofjson/harness.rs"]
pub mod proofjson;
#[path = "provenance/harness.rs"]
pub mod provenance;
#[path = "protocol_message/harness.rs"]
pub mod protocol_message;
#[path = "result_message/harness.rs"]
pub mod result_message;
#[path = "sexp/harness.rs"]
pub mod sexp;
#[path = "solver_channel/harness.rs"]
pub mod solver_channel;
#[path = "partition_tree/harness.rs"]
pub mod partition_tree;
#[path = "solver_names/harness.rs"]
pub mod solver_names;
#[path = "status_report/harness.rs"]
pub mod status_report;
#[path = "tcb_checkers/harness.rs"]
pub mod tcb_checkers;
#[path = "trace_record/harness.rs"]
pub mod trace_record;
#[path = "worker_registry/harness.rs"]
pub mod worker_registry;

/// Size limit that the harnesses give the parsers.
pub const LIMIT: usize = 1 << 16;

/// A harness and its seeds, by the name of its directory.
pub type Target = (&'static str, fn(&[u8]), fn() -> Vec<Vec<u8>>);

pub const TARGETS: [Target; 26] = [
    ("cjson", cjson::run, cjson::seeds),
    ("dispatch", dispatch::run, dispatch::seeds),
    ("trace_record", trace_record::run, trace_record::seeds),
    ("sexp", sexp::run, sexp::seeds),
    ("lock_file", lock_file::run, lock_file::seeds),
    ("result_message", result_message::run, result_message::seeds),
    ("proofjson", proofjson::run, proofjson::seeds),
    ("cache_entry", cache_entry::run, cache_entry::seeds),
    ("cert_manifest", cert_manifest::run, cert_manifest::seeds),
    ("config_parser", config_parser::run, config_parser::seeds),
    ("checker_output", checker_output::run, checker_output::seeds),
    ("corpus_metadata", corpus_metadata::run, corpus_metadata::seeds),
    ("protocol_message", protocol_message::run, protocol_message::seeds),
    ("status_report", status_report::run, status_report::seeds),
    ("worker_registry", worker_registry::run, worker_registry::seeds),
    ("cpc_proof", cpc_proof::run, cpc_proof::seeds),
    ("composed_certificate", composed_certificate::run, composed_certificate::seeds),
    ("tcb_checkers", tcb_checkers::run, tcb_checkers::seeds),
    ("canonicalizer", canonicalizer::run, canonicalizer::seeds),
    ("canonical_name", canonical_name::run, canonical_name::seeds),
    ("solver_names", solver_names::run, solver_names::seeds),
    ("lemma_parser", lemma_parser::run, lemma_parser::seeds),
    ("provenance", provenance::run, provenance::seeds),
    ("lemma_pool_ingest", lemma_pool_ingest::run, lemma_pool_ingest::seeds),
    ("solver_channel", solver_channel::run, solver_channel::seeds),
    ("partition_tree", partition_tree::run, partition_tree::seeds),
];
