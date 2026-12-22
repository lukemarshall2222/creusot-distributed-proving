//! The generators of the design's generator table (Testing Strategy), one
//! module per generator. A module is filled by the first task of the plan
//! that names it.
//!
//! | Generator | Module | State |
//! |---|---|---|
//! | `arb_result` | `result` | Results with single-field mutations; Results for one Job with the signed registries and revocations that arrived before |
//! | `arb_cache_entry` | `cache_entry`, `run_description` | entries and run descriptions; one changed field |
//! | `arb_coordinator_ops` | `coordinator_ops` | inputs of the Coordinator machine |
//! | (formats) | `sexp`, `message`, `dispatch`, `proofjson`, `corpus` | values of the exchanged formats, for the round-trip tests |
//! | `arb_checker_tuple` | `checker_tuple` | the facts of a checker run |
//! | `arb_worker_ops` | `worker_ops` | inputs of the Worker machine |
//! | `arb_session_events` | `session_events` | inputs of the Front_End machine with their evidence |
//! | `arb_fault_schedule` | `fault_schedule` | crashes, restarts, partitions, the network; fair schedules |
//! | `arb_config_text` | `config_text` | settings and `dp.toml` texts, valid and invalid |
//! | `arb_proof_skeleton` | `proofs` | proof commands, skeletons of received proofs, and composition problems with each fault of R5.2 |
//! | `arb_printed_goal` | `printed_goal` | Printed_Goals of one pool of declarations, in many styles of text, with the goal marker right and wrong |
//! | `arb_lemma`, `arb_hint`, `arb_provenance`, `arb_partition_tree`, `arb_raw_eval` | | stages 6 to 8 |

pub mod cache_entry;
pub mod checker_tuple;
pub mod config_text;
pub mod coordinator_ops;
pub mod corpus;
pub mod dispatch;
pub mod fault_schedule;
pub mod message;
pub mod printed_goal;
pub mod proofjson;
pub mod proofs;
pub mod result;
pub mod run_description;
pub mod session_events;
pub mod sexp;
pub mod worker_ops;
