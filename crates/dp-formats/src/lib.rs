//! Format_Codec (design C16, R7.10): one module per exchanged format, each
//! with a strict parser and a canonical printer.

pub mod hash;
pub mod sexp;
pub mod limits;
pub mod dispatch;
pub mod lockfile;
pub mod cluster;
pub mod registry;
pub mod status;
pub mod cache;
pub mod corpus;
pub mod canonical_check;
pub mod cjson;
pub mod proofjson;
pub mod dptoml;
pub mod trace;
pub mod tcb;
pub mod why3names;
pub mod lemma;
pub mod provenance;
pub mod solver_channel;
pub mod partition;

// The Kani harness of the Lemma term parser is a module of the crate, so
// that it reaches what is private to it; compiled only by `cargo kani`.
#[cfg(kani)]
#[path = "../../../verification/kani/parsers.rs"]
mod kani_parsers;
