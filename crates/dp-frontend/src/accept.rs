//! The facts of acceptance that the Front_End establishes for every Result
//! before dp-core decides (A3 of R1.3, R7.1; design C3).
//!
//! Nothing here accepts or labels. A Result that arrives from the Cluster,
//! or that a stored entry holds, is untrusted bytes; this module computes
//! what is true of it with the Front_End's own data (the operator-signed
//! registry, the revocations held, the hash of the empty import set), and
//! dp-core's `accept_remote` decides from these facts and from the local
//! print. For a Result for a Partition it also computes the facts of R3.5
//! criteria 4 and 5 from the Partition tree that this Session recorded,
//! and dp-core's `accept_partition` decides from them.

use std::collections::BTreeSet;

use dp_core::{
    labels::ProverAnswer,
    verdict::{self, HeldRegistry, PartitionFacts, RemoteFacts},
};
use dp_formats::{
    cache::Entry,
    cluster::{Configuration, Registry, Revocation, SignedRegistry, SignedResult},
    dispatch::DriverAnswer,
    hash::{self, Hash},
    partition::{self, PartitionTree},
};
use ed25519_dalek::VerifyingKey;

/// A hash as dp-core compares it: four words.
pub fn core_hash(h: Hash) -> verdict::Hash {
    let w = |i: usize| u64::from_be_bytes(h.0[8 * i..8 * i + 8].try_into().expect("8 bytes"));
    verdict::Hash { w0: w(0), w1: w(1), w2: w(2), w3: w(3) }
}

/// The answer that the pinned driver read, as dp-core classifies it.
pub fn core_answer(answer: DriverAnswer) -> ProverAnswer {
    match answer {
        DriverAnswer::Valid => ProverAnswer::Valid,
        DriverAnswer::Invalid => ProverAnswer::Invalid,
        DriverAnswer::Timeout => ProverAnswer::Timeout,
        DriverAnswer::OutOfMemory => ProverAnswer::OutOfMemory,
        DriverAnswer::StepLimitExceeded => ProverAnswer::StepLimitExceeded,
        DriverAnswer::Unknown => ProverAnswer::Unknown,
        DriverAnswer::Failure => ProverAnswer::Failure,
        DriverAnswer::HighFailure => ProverAnswer::HighFailure,
    }
}

pub fn driver_answer(answer: ProverAnswer) -> DriverAnswer {
    match answer {
        ProverAnswer::Valid => DriverAnswer::Valid,
        ProverAnswer::Invalid => DriverAnswer::Invalid,
        ProverAnswer::Timeout => DriverAnswer::Timeout,
        ProverAnswer::OutOfMemory => DriverAnswer::OutOfMemory,
        ProverAnswer::StepLimitExceeded => DriverAnswer::StepLimitExceeded,
        ProverAnswer::Unknown => DriverAnswer::Unknown,
        ProverAnswer::Failure => DriverAnswer::Failure,
        ProverAnswer::HighFailure => DriverAnswer::HighFailure,
    }
}

/// What the Front_End holds of the operator's word (R1.3 criterion 9): the
/// Worker registry in use and the credentials that were revoked. Both change
/// only with a valid signature by the operator signing key, whatever channel
/// brought them.
#[derive(Clone, Debug, Default)]
pub struct Authority {
    /// `None`: no cluster option is set, and no signature is valid.
    operator: Option<VerifyingKey>,
    registry: Option<Registry>,
    /// Worker and verification key.
    revoked: BTreeSet<(String, [u8; 32])>,
}

impl Authority {
    pub fn new(operator: Option<VerifyingKey>) -> Authority {
        Authority { operator, registry: None, revoked: BTreeSet::new() }
    }

    /// A registry file arrived. The registry with the highest version that
    /// the operator signed is in use, in whatever order they arrive (R1.3
    /// criterion 11). Returns whether it is this one now.
    pub fn registry_arrived(&mut self, file: &[u8]) -> bool {
        SignedRegistry::parse(file, dp_formats::limits::WORKER_REGISTRY).is_ok_and(|signed| self.signed_registry_arrived(&signed))
    }

    /// As `registry_arrived`, for a registry that was read.
    pub fn signed_registry_arrived(&mut self, signed: &SignedRegistry) -> bool {
        self.operator.as_ref().is_some_and(|key| signed.verifies(key)) && self.hold(signed.registry.clone())
    }

    /// As `registry_arrived`, for a registry whose signature was verified
    /// when it was read.
    pub fn hold(&mut self, arrived: Registry) -> bool {
        let held = |r: &Registry| HeldRegistry { version: r.version, signed: true };
        let all: Vec<HeldRegistry> = self.registry.iter().chain([&arrived]).map(held).collect();
        let changes = verdict::registry_in_use(&all) == Some(all.len() - 1);
        if changes {
            self.registry = Some(arrived);
        }
        changes
    }

    /// A revocation arrived. Returns whether it counts.
    pub fn revocation_arrived(&mut self, revocation: &Revocation) -> bool {
        let counts = self.operator.as_ref().is_some_and(|key| revocation.verifies(key));
        if counts {
            self.revoked.insert((revocation.worker.clone(), revocation.key));
        }
        counts
    }

    /// The revoked credentials, also those that no registry lists any more.
    pub fn revoked(&self) -> &BTreeSet<(String, [u8; 32])> {
        &self.revoked
    }

    /// The registry in use; without one nobody is registered.
    pub fn registry(&self) -> Registry {
        self.registry.clone().unwrap_or(Registry { version: 0, workers: Vec::new() })
    }

    /// The version of the registry in use.
    pub fn version(&self) -> Option<u64> {
        self.registry.as_ref().map(|registry| registry.version)
    }

    /// Whether the Worker that the Result names is registered, whether its
    /// registered credential is revoked, and whether the tag verifies under its registered key.
    fn signer(&self, signed: &SignedResult) -> (bool, bool, bool) {
        let worker = &signed.fields.worker;
        let key = self.registry.as_ref().and_then(|registry| registry.key(worker));
        let revoked = key.is_some_and(|k| self.revoked.contains(&(worker.clone(), k.to_bytes())));
        (key.is_some(), revoked, key.is_some_and(|k| signed.verifies(&k)))
    }
}

/// The import-set hash that a Result carries is the hash of the imports
/// that it lists (R1.3 criterion 7).
fn imports_consistent(signed: &SignedResult) -> bool {
    signed.fields.imports_hash == hash::imports_hash(&signed.fields.imports)
}

/// The facts of a Result that the Coordinator forwarded. `submitted`: it
/// names an open Job and the Solver_Configuration of that Job. Whether it ran
/// with the time limit of the Job dp-core decides itself, from the
/// Calibration and the limit that the shell passes with the Result; that fact
/// is left true here.
pub fn result_facts(signed: &SignedResult, authority: &Authority, submitted: bool) -> RemoteFacts {
    let (registered, revoked, signature_valid) = authority.signer(signed);
    RemoteFacts {
        registered,
        revoked,
        signature_valid,
        submitted,
        limits_consistent: true,
        imports_consistent: imports_consistent(signed),
    }
}

/// The Task_Hash of a Partition of a recorded Partition tree (R3.5
/// criterion 4): of the print that was split, with the
/// Partition_Assumptions that the tree gives the Partition, under the
/// Driver hash and the Transformation_Pipeline hash that the tree records.
/// `None` for a Partition that the tree does not have.
pub fn partition_task_hash(tree: &PartitionTree, print: &[u8], partition: u64) -> Option<Hash> {
    let problem = partition::problem(print, &tree.assumptions(partition)?)?;
    Some(hash::task_hash(&problem, &tree.driver_hash, &tree.pipeline_hash))
}

/// The facts of a Result for a Partition, or for a Job for one (R3.5
/// criteria 4 and 5). `recorded`: the Partition tree that this Session
/// recorded for the Goal_Version, with the print that it split; `job`:
/// the Partition of the open Job that the Result names; `named`: the
/// Partition that the Result names; `driver` and `pipeline`: the Driver
/// hash and the Transformation_Pipeline hash of the Result's
/// Solver_Configuration, as this Session computes them. Nothing of it is
/// taken from the Result but what it names and its Task_Hash.
pub fn partition_facts(
    recorded: Option<(&PartitionTree, &[u8])>,
    job: Option<u64>,
    named: Option<u64>,
    driver: &[u8],
    pipeline: &[u8],
    task_hash: Hash,
) -> PartitionFacts {
    let of = |bytes: &[u8]| core_hash(hash::sha256(bytes));
    let none = core_hash(Hash([0; 32]));
    let local = match (recorded, named) {
        (Some((tree, print)), Some(p)) if named == job => partition_task_hash(tree, print, p),
        _ => None,
    };
    PartitionFacts {
        in_tree: local.is_some(),
        driver: of(driver),
        pipeline: of(pipeline),
        tree_driver: recorded.map_or(none, |(tree, _)| of(&tree.driver_hash)),
        tree_pipeline: recorded.map_or(none, |(tree, _)| of(&tree.pipeline_hash)),
        task_hash: core_hash(task_hash),
        local_task_hash: local.map_or(none, core_hash),
    }
}

/// The facts of a Worker's Result that a Result_Cache entry holds, for a
/// lookup of the run of `prover` with `seed`, the rest `config` of its
/// Solver_Configuration and the reference time limit `micros`. The name of a
/// Solver_Configuration is no part of a lookup, so it may be another one. The Result is checked again
/// with the registry and the revocations of this Session (R7.5 criterion
/// 4): the store is not trusted.
pub fn stored_result_facts(
    signed: &SignedResult,
    authority: &Authority,
    prover: &str,
    seed: Option<u64>,
    config: &Configuration,
    micros: u64,
    entry: &Entry,
) -> RemoteFacts {
    let (registered, revoked, signature_valid) = authority.signer(signed);
    RemoteFacts {
        registered,
        revoked,
        signature_valid,
        // The signed Result is for the run that was looked up, by the
        // binary that the entry's validation fields name.
        submitted: signed.fields.prover == prover
            && signed.fields.seed == seed
            && (Configuration { name: config.name.clone(), ..signed.fields.config.clone() }) == *config
            && signed.fields.binary_hash == entry.binary_hash,
        // The entry's own time limits were validated; the signed ones
        // must be the same.
        limits_consistent: signed.fields.reference_micros == micros
            && signed.fields.velocity == entry.velocity
            && signed.fields.local_micros == entry.local_micros,
        imports_consistent: imports_consistent(signed),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dp_core::verdict::{accept_remote, Acceptance, Context, ResultFields as CoreFields};
    use dp_formats::{
        cache::Origin,
        cluster::ResultFields,
    };
    use ed25519_dalek::SigningKey;

    fn key(n: u8) -> SigningKey {
        SigningKey::from_bytes(&[n; 32])
    }

    fn fields() -> ResultFields {
        ResultFields { partition: None,
            result_id: Hash([4; 32]),
            job_id: "s/1/0".into(),
            goal: "a:T.g".into(),
            task_hash: Hash([1; 32]),
            prover: "z3@".into(),
            seed: None,
            config: Default::default(),
            binary_hash: Hash([2; 32]),
            worker: "w1".into(),
            status: Some(0),
            timed_out: false,
            output: b"unsat\n".to_vec(),
            elapsed_micros: 10,
            calibration_id: Hash([5; 32]),
            velocity: 1_000_000,
            reference_micros: 5,
            local_micros: 5,
            imports: Vec::new(),
            imports_hash: hash::imports_hash(&[]),
        }
    }

    fn registry(version: u64, worker: &str, n: u8) -> Registry {
        Registry { version, workers: vec![(worker.into(), key(n).verifying_key().to_bytes())] }
    }

    /// The operator's key is `key(50)`, and Worker w1 is registered with
    /// `key(1)`.
    fn authority() -> Authority {
        let mut authority = Authority::new(Some(key(50).verifying_key()));
        assert!(authority.registry_arrived(&registry(1, "w1", 1).sign(&key(50))));
        authority
    }

    fn revocation(worker: &str, n: u8, operator: u8) -> Revocation {
        Revocation::sign(worker, key(n).verifying_key().to_bytes(), &key(operator))
    }

    fn revoking(worker: &str) -> Authority {
        let mut authority = authority();
        assert!(authority.revocation_arrived(&revocation(worker, 1, 50)));
        authority
    }

    fn all(f: RemoteFacts) -> bool {
        f.registered && !f.revoked && f.signature_valid && f.submitted && f.limits_consistent && f.imports_consistent
    }

    /// dp-core's decision on the facts, with a Result that is bound to the
    /// local print.
    fn accepted(f: RemoteFacts) -> bool {
        let h = core_hash(Hash([1; 32]));
        let r = CoreFields {
            answer: ProverAnswer::Valid,
            task_hash: h,
            partition: false,
            imports: 0,
            imports_hash: h,
            prover: 1,
            version: 1,
            binary_hash: h,
        };
        let ctx = Context {
            certify_all: false,
            import_mark: false,
            local_task_hash: h,
            task_count: 1,
            empty_imports_hash: h,
            local_binary_mismatch: false,
            unpatched: Vec::new(),
        };
        accept_remote(r, &ctx, f) == Acceptance::Accepted
    }

    #[test]
    fn an_authentic_result_of_a_registered_worker_has_every_fact() {
        let signed = SignedResult::sign(fields(), &key(1));
        let facts = result_facts(&signed, &authority(), true);
        assert!(all(facts) && accepted(facts));
    }

    #[test]
    fn each_way_in_which_a_result_is_not_to_be_believed_is_a_missing_fact() {
        let authority = authority();
        let honest = SignedResult::sign(fields(), &key(1));
        // Signed with a key that the registry does not hold for the Worker.
        let forged = SignedResult::sign(fields(), &key(9));
        let facts = result_facts(&forged, &authority, true);
        assert!(facts.registered && !facts.signature_valid && !accepted(facts));
        // A field changed after signing.
        let mut tampered = honest.clone();
        tampered.fields.output = b"sat\n".to_vec();
        assert!(!result_facts(&tampered, &authority, true).signature_valid);
        // A Worker that the registry does not list, also when the Result
        // verifies under a key of its own.
        let mut stranger = fields();
        stranger.worker = "w7".into();
        let facts = result_facts(&SignedResult::sign(stranger, &key(7)), &authority, true);
        assert!(!facts.registered && !facts.signature_valid && !accepted(facts));
        // No registry: nobody is registered.
        assert!(!result_facts(&honest, &Authority::new(None), true).registered);
        // A revoked Worker, with a valid tag.
        let facts = result_facts(&honest, &revoking("w1"), true);
        assert!(facts.revoked && facts.signature_valid && !accepted(facts));
        // Another credential of the same name was revoked, not this one.
        let mut other = Authority::new(Some(key(50).verifying_key()));
        assert!(other.registry_arrived(&registry(1, "w1", 1).sign(&key(50))));
        assert!(other.revocation_arrived(&revocation("w1", 2, 50)));
        assert!(accepted(result_facts(&honest, &other, true)));
        assert!(verdict::ends_job(facts), "nobody else runs the Job of a Worker that was revoked");
        // For no open Job, or for one with another Solver_Configuration.
        let facts = result_facts(&honest, &authority, false);
        assert!(!accepted(facts) && !verdict::ends_job(facts));
        // An import-set hash that is not the hash of the imports listed,
        // under a valid tag.
        let mut lying = fields();
        lying.imports_hash = Hash([7; 32]);
        let facts = result_facts(&SignedResult::sign(lying, &key(1)), &authority, true);
        assert!(facts.signature_valid && !facts.imports_consistent && !accepted(facts));
    }

    #[test]
    fn a_stored_result_is_for_the_run_that_was_looked_up() {
        let authority = authority();
        let signed = SignedResult::sign(fields(), &key(1));
        let entry = Entry {
            lookup: Vec::new(),
            binary_hash: Hash([2; 32]),
            velocity: 1_000_000,
            local_micros: 5,
            imports_hash: hash::imports_hash(&[]),
            answer: DriverAnswer::Valid,
            micros: 10,
            origin: Origin::Worker(signed.clone()),
        };
        let facts = |prover: &str, seed: Option<u64>, entry: &Entry| {
            stored_result_facts(&signed, &authority, prover, seed, &Default::default(), 5, entry)
        };
        assert!(all(facts("z3@", None, &entry)) && accepted(facts("z3@", None, &entry)));
        // Another prover, another seed, another binary: not this run.
        assert!(!facts("cvc5@", None, &entry).submitted);
        assert!(!facts("z3@", Some(3), &entry).submitted);
        // Another option list, pipeline or version is another run; another
        // name is not.
        let with = |config: Configuration| stored_result_facts(&signed, &authority, "z3@", None, &config, 5, &entry).submitted;
        assert!(with(Configuration { name: "other".into(), ..Default::default() }));
        assert!(!with(Configuration { options: vec!["-x".into()], ..Default::default() }));
        assert!(!with(Configuration { pipeline: vec!["inline_trivial".into()], ..Default::default() }));
        assert!(!with(Configuration { version: "2".into(), ..Default::default() }));
        let other_binary = Entry { binary_hash: Hash([3; 32]), ..entry.clone() };
        assert!(!facts("z3@", None, &other_binary).submitted);
        // Time limits that are not the signed ones.
        let other_limit = Entry { local_micros: 6, ..entry.clone() };
        assert!(!facts("z3@", None, &other_limit).limits_consistent && !accepted(facts("z3@", None, &other_limit)));
        let other_velocity = Entry { velocity: 2_000_000, ..entry.clone() };
        assert!(!facts("z3@", None, &other_velocity).limits_consistent);
        // Another reference time limit than the signed one.
        assert!(!stored_result_facts(&signed, &authority, "z3@", None, &Default::default(), 6, &entry).limits_consistent);
        // A Worker revoked since the entry was stored.
        assert!(stored_result_facts(&signed, &revoking("w1"), "z3@", None, &Default::default(), 5, &entry).revoked);
    }
    // P-ID: P1.3.9, P1.3.11
    #[test]
    fn the_newest_registry_that_the_operator_signed_is_in_use() {
        let honest = SignedResult::sign(fields(), &key(1));
        let registered = |a: &Authority| result_facts(&honest, a, true).registered;
        // A newer one without w1, in either order.
        let (old, new) = (registry(1, "w1", 1).sign(&key(50)), registry(2, "w2", 2).sign(&key(50)));
        for (files, kept) in [([&old, &new], true), ([&new, &old], false)] {
            let mut a = Authority::new(Some(key(50).verifying_key()));
            assert!(a.registry_arrived(files[0]));
            assert_eq!(a.registry_arrived(files[1]), kept);
            assert!(!registered(&a));
        }
        // The same version again, and one that somebody else signed.
        let mut a = authority();
        assert!(!a.registry_arrived(&registry(1, "w2", 2).sign(&key(50))));
        assert!(!a.registry_arrived(&registry(9, "w2", 2).sign(&key(51))));
        assert!(!a.registry_arrived(b"(15:signed-registry)"));
        assert!(registered(&a));
        // Without the operator's key nothing counts.
        let mut nobody = Authority::new(None);
        assert!(!nobody.registry_arrived(&old) && !registered(&nobody));
        // Nor does a revocation that somebody else signed.
        assert!(!a.revocation_arrived(&revocation("w1", 1, 51)));
        assert!(a.revoked().is_empty());
    }
    // P-ID: P3.5.3, P3.5.8
    #[test]
    fn a_result_for_a_partition_is_bound_to_the_recorded_tree() {
        use dp_core::verdict::{accept_partition, PartitionCheck};
        use dp_formats::partition::Node;
        let print = b"(declare-const p Bool)\n(declare-const q Bool)\n(assert (or p q))\n(check-sat)\n".as_slice();
        let leaf = |id| Box::new(Node::Leaf(id));
        let split = |l: &str, positive, negative| Node::Split { literal: l.as_bytes().to_vec(), positive, negative };
        let tree = PartitionTree {
            goal: "a:T.g".into(),
            goal_hash: Hash([7; 32]),
            driver_hash: b"driver".to_vec(),
            pipeline_hash: b"pipeline".to_vec(),
            root: split("p", leaf(1), Box::new(split("q", leaf(2), leaf(3)))),
        };
        // The Task_Hash of a Partition is the one of the print with PA(p).
        let hash_of = |assumptions: &[&str]| {
            let lines: String = assumptions.iter().map(|a| format!("(assert {a})\n")).collect();
            let text = String::from_utf8(print.to_vec()).unwrap().replace("(check-sat)", &format!("{lines}(check-sat)"));
            hash::task_hash(text.as_bytes(), b"driver", b"pipeline")
        };
        let of = |p| partition_task_hash(&tree, print, p);
        assert_eq!(of(1), Some(hash_of(&["p"])));
        assert_eq!(of(2), Some(hash_of(&["(not p)", "q"])));
        assert_eq!(of(3), Some(hash_of(&["(not p)", "(not q)"])));
        assert_eq!((of(0), of(4)), (None, None));

        let recorded = Some((&tree, print));
        let check = |job, named, driver: &[u8], pipeline: &[u8], task_hash| {
            accept_partition(partition_facts(recorded, job, named, driver, pipeline, task_hash))
        };
        let good = |p: u64, task_hash| check(Some(p), Some(p), b"driver", b"pipeline", task_hash);
        for p in 1..=3 {
            assert_eq!(good(p, of(p).unwrap()), PartitionCheck::Bound);
        }
        // Partition_Assumptions added, dropped and swapped, and another
        // Partition's problem: another Task_Hash (criterion 5).
        let forged = [
            hash_of(&["(not p)", "q", "q"]),
            hash_of(&["(not p)"]),
            hash_of(&["q", "(not p)"]),
            hash_of(&[]),
            of(3).unwrap(),
        ];
        for task_hash in forged {
            assert_eq!(good(2, task_hash), PartitionCheck::WrongTaskHash);
        }
        // A Partition that the tree does not have, one that is not the
        // Job's, a Result without one for a Job with one, and the reverse.
        let h = of(2).unwrap();
        assert_eq!(check(Some(4), Some(4), b"driver", b"pipeline", h), PartitionCheck::UnknownPartition);
        assert_eq!(check(Some(2), Some(3), b"driver", b"pipeline", of(3).unwrap()), PartitionCheck::UnknownPartition);
        assert_eq!(check(Some(2), None, b"driver", b"pipeline", h), PartitionCheck::UnknownPartition);
        assert_eq!(check(None, Some(2), b"driver", b"pipeline", h), PartitionCheck::UnknownPartition);
        // Another Driver or another Transformation_Pipeline than the tree
        // records, whatever the Task_Hash (P3.5.8).
        assert_eq!(check(Some(2), Some(2), b"other", b"pipeline", h), PartitionCheck::WrongDriver);
        assert_eq!(check(Some(2), Some(2), b"driver", b"", h), PartitionCheck::WrongDriver);
        // Without a recorded tree no Partition is known.
        let unrecorded = partition_facts(None, Some(2), Some(2), b"driver", b"pipeline", h);
        assert_eq!(accept_partition(unrecorded), PartitionCheck::UnknownPartition);
    }
}
