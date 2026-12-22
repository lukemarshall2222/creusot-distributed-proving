//! Canonicalizer (design C8, R4.1). Not trusted: the Front_End re-derives
//! every Canonical_Name it relies on from its own local print.
//!
//! - `script`: the SMT-LIB script grammar, with the comments between
//!   commands.
//! - `canon`: `canonicalize`, the Canonical_Names and canonical formulas
//!   of a Printed_Goal, and the collision map of a Session or a Job.
//! - `rename`: terms between source names and Canonical_Names.
//! - `theory`: the reserved words and theory symbols, which no name map
//!   has.
//! - `patterns`: the solver-introduced name patterns.

pub mod canon;
pub mod patterns;
pub mod rename;
pub mod script;
pub mod theory;

pub use canon::{canonicalize, canonicalize_with, CanonFailure, CanonMap, Collisions, Input, Kind, Named};
