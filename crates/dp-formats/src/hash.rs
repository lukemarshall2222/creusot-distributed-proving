//! Domain-separated hashing (design: "Encoding, hashing and authentication",
//! TB-1).
//!
//! `H(tag, x…)` is SHA-256 over the canonical S-expression of a domain tag
//! and the arguments. Domain tags keep a hash of one kind of value from
//! equalling a hash of another kind.

use sha2::{Digest, Sha256};

use crate::sexp::{self, Sexp};

/// A SHA-256 digest.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Hash(pub [u8; 32]);

impl Hash {
    pub fn to_hex(self) -> String {
        self.0.iter().map(|b| format!("{b:02x}")).collect()
    }
}

impl std::fmt::Debug for Hash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "sha256:{}", self.to_hex())
    }
}

pub const TAG_TASK: &str = "dp/task/v1";
pub const TAG_GOAL: &str = "dp/goal/v1";
pub const TAG_IMPORTS: &str = "dp/imports/v1";
pub const TAG_CACHE: &str = "dp/cache/v1";
pub const TAG_RESULT_ID: &str = "dp/result-id/v1";
pub const TAG_CALIBRATION: &str = "dp/calibration/v1";
pub const TAG_TREE: &str = "dp/tree/v1";

/// `H(tag, args…)`.
pub fn h(tag: &str, args: &[Sexp]) -> Hash {
    let mut items = Vec::with_capacity(args.len() + 1);
    items.push(Sexp::atom(tag));
    items.extend_from_slice(args);
    Hash(Sha256::digest(sexp::print(&Sexp::List(items))).into())
}

/// SHA-256 of raw bytes, for content hashes of files such as solver binaries.
pub fn sha256(bytes: &[u8]) -> Hash {
    Hash(Sha256::digest(bytes).into())
}

/// `goal_hash = H("dp/goal/v1", task_print)`.
pub fn goal_hash(task_print: &[u8]) -> Hash {
    h(TAG_GOAL, &[Sexp::atom(task_print)])
}

/// `task_hash = H("dp/task/v1", printed_goal_bytes, driver.hash, pipeline.hash)`.
pub fn task_hash(printed_goal: &[u8], driver_hash: &[u8], pipeline_hash: &[u8]) -> Hash {
    h(TAG_TASK, &[Sexp::atom(printed_goal), Sexp::atom(driver_hash), Sexp::atom(pipeline_hash)])
}

/// What stands for a Transformation_Pipeline in a Task_Hash: the names of
/// its steps, which are words of Why3, with a line end between two.
pub fn pipeline_hash(steps: &[String]) -> Vec<u8> {
    steps.join("\n").into_bytes()
}

/// `imports_hash = H("dp/imports/v1", imports)`.
pub fn imports_hash(imports: &[Hash]) -> Hash {
    h(TAG_IMPORTS, &[Sexp::list(imports.iter().map(|i| Sexp::atom(i.0)))])
}

/// The identifier of a Result (R1.3 criterion 1): its Worker, its Job, the
/// start of the Worker that ran it, a random number, and which Result of
/// that start it is. Two runs of one Job have different identifiers.
pub fn result_id(worker: &str, job_id: &str, start: &Hash, number: u64) -> Hash {
    h(TAG_RESULT_ID, &[Sexp::atom(worker), Sexp::atom(job_id), Sexp::atom(start.0), Sexp::atom(number.to_string())])
}

/// The identifier of a Calibration (R1.4 criterion 2): the Worker, the
/// prover, the solver binary that was measured and the value in millionths.
/// A Calibration that was measured again with another value is another one.
pub fn calibration_id(worker: &str, prover: &str, binary: &Hash, velocity: u64) -> Hash {
    h(
        TAG_CALIBRATION,
        &[Sexp::atom(worker), Sexp::atom(prover), Sexp::atom(binary.0), Sexp::atom(velocity.to_string())],
    )
}

/// `tree_hash = H("dp/tree/v1", canonical(tree))`: the hash of a recorded
/// Partition tree, of its canonical printed form (R2.3 criterion 6).
pub fn tree_hash(canonical: &[u8]) -> Hash {
    h(TAG_TREE, &[Sexp::atom(canonical)])
}
