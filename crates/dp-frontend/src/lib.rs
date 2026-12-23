//! Front_End shell (design C3). Runs why3find in dispatch mode, computes the
//! local acceptance facts and carries out the effects of the dp-core
//! Front_End machine.

pub mod accept;
pub mod cache;
pub mod config;
pub mod extended;
pub mod imports;
pub mod proofs;
pub mod revocations;
pub mod session;
pub mod split;
