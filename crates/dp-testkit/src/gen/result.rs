//! `arb_result`: Results as Workers send them, signing keys, and
//! single-field mutations (Properties 3 and 4).

use dp_formats::{
    cluster::{Configuration, Registry, ResultFields, Revocation, SignedResult},
    hash::{self, Hash},
};
use ed25519_dalek::SigningKey;
use proptest::prelude::*;

/// Short texts of the kinds that name Jobs, provers and Workers.
pub fn text() -> impl Strategy<Value = String> {
    "[a-zA-Z0-9@._/ -]{0,12}"
}

pub fn blob() -> impl Strategy<Value = Vec<u8>> {
    proptest::collection::vec(any::<u8>(), 0..40)
}

/// What a Solver_Configuration says beyond its prover and seed.
pub fn configuration() -> impl Strategy<Value = Configuration> {
    let texts = || proptest::collection::vec(text(), 0..3);
    (text(), text(), texts(), any::<Option<bool>>(), texts()).prop_map(|(name, version, options, driver, pipeline)| Configuration {
        name,
        version,
        options,
        driver: driver.map(|d| if d { "z3_471".into() } else { String::new() }),
        pipeline,
    })
}

pub fn key() -> impl Strategy<Value = SigningKey> {
    any::<[u8; 32]>().prop_map(|bytes| SigningKey::from_bytes(&bytes))
}

/// The fields of a Result. The identifiers, the goal path, the Calibration,
/// the limits and the import-set hash are fixed here; `mutate` changes each
/// of them.
pub fn fields() -> impl Strategy<Value = ResultFields> {
    (text(), any::<[u8; 32]>(), text(), any::<Option<u64>>(), any::<[u8; 32]>(), text(), (any::<Option<u32>>(), configuration(), proptest::collection::vec(any::<[u8; 32]>().prop_map(Hash), 0..3), proptest::option::weighted(0.2, 0u64..4)), any::<bool>(), blob(), any::<u64>())
        .prop_map(|(job_id, task_hash, prover, seed, binary_hash, worker, (status, config, imports, partition), timed_out, output, elapsed_micros)| {
            ResultFields { partition,
                result_id: Hash([4; 32]),
                job_id,
                goal: "a:T.g".into(),
                task_hash: Hash(task_hash),
                prover,
                seed,
                config,
                binary_hash: Hash(binary_hash),
                worker,
                status,
                timed_out,
                output,
                elapsed_micros,
                calibration_id: Hash([5; 32]),
                velocity: 1_000_000,
                reference_micros: 7,
                local_micros: 7,
                imports,
                imports_hash: Hash([3; 32]),
            }
        })
}

/// The number of fields that `mutate` can change: every signed field.
pub const FIELDS: u8 = 24;

/// One field of a Result changed: the field `which % FIELDS`.
pub fn mutate(f: &ResultFields, which: u8) -> ResultFields {
    let mut g = f.clone();
    match which % FIELDS {
        0 => g.job_id.push('x'),
        1 => g.task_hash.0[0] ^= 1,
        2 => g.prover.push('x'),
        3 => g.binary_hash.0[31] ^= 0x80,
        4 => g.worker.push('x'),
        5 => g.status = Some(g.status.map_or(0, |s| s.wrapping_add(1))),
        6 => g.timed_out = !g.timed_out,
        7 => g.output.push(b'u'),
        8 => g.elapsed_micros = g.elapsed_micros.wrapping_add(1),
        9 => g.seed = Some(g.seed.map_or(0, |s| s.wrapping_add(1))),
        10 => g.velocity += 1,
        11 => g.local_micros += 1,
        12 => g.result_id.0[3] ^= 1,
        13 => g.goal.push('x'),
        14 => g.calibration_id.0[30] ^= 4,
        15 => g.reference_micros += 1,
        16 => g.config.name.push('x'),
        17 => g.config.version.push('x'),
        18 => g.config.options.push(String::new()),
        19 => g.config.driver = Some(g.config.driver.map_or(String::new(), |d| d + "x")),
        20 => g.config.pipeline.push("x".into()),
        21 => g.imports.push(Hash([9; 32])),
        22 => g.imports_hash.0[7] ^= 2,
        _ => g.partition = Some(g.partition.map_or(1, |p| p + 1)),
    }
    g
}

/// The operator's key, the key of somebody else, and those of the Workers
/// `w0` to `w2`.
pub fn operator() -> SigningKey {
    SigningKey::from_bytes(&[50; 32])
}

pub fn stranger() -> SigningKey {
    SigningKey::from_bytes(&[51; 32])
}

pub fn worker_key(n: u8) -> SigningKey {
    SigningKey::from_bytes(&[1 + n; 32])
}

/// The Job that the Front_End submitted: what a Result must be about.
pub const JOB: &str = "s/7/0";
pub const PROVER: &str = "z3@4.13";
pub const SEED: Option<u64> = Some(3);
pub const MICROS: u64 = 2_000;
pub const TASK: Hash = Hash([7; 32]);

/// A registry as it arrives, with who is in it: for each Worker the number of
/// its key.
#[derive(Clone, Debug)]
pub struct ArrivedRegistry {
    pub file: Vec<u8>,
    pub version: u64,
    pub keys: Vec<(String, u8)>,
    /// The operator signed it.
    pub signed: bool,
}

/// A Result that reaches the Front_End, and what the Front_End has heard
/// before. Each flag says one thing that is as it must be.
#[derive(Clone, Debug)]
pub struct Arrival {
    pub result: SignedResult,
    /// The number of the key that the Result was signed with.
    pub signed_with: u8,
    /// It is as it was signed.
    pub untouched: bool,
    /// The registries, with different versions, in the order of arrival.
    pub registries: Vec<ArrivedRegistry>,
    /// Revocations: the Worker, the number of the key that is revoked, and
    /// whether the operator signed it.
    pub revocations: Vec<(Revocation, u8, bool)>,
    /// Number of tasks of the local print.
    pub task_count: u64,
}

fn registry() -> impl Strategy<Value = (Vec<(String, u8)>, bool)> {
    // Mostly every Worker with its own key; sometimes one is missing, or is
    // registered with the key of another one.
    let entry = || prop_oneof![6 => Just(0u8), 1 => Just(1u8), 1 => Just(2u8)];
    ([entry(), entry(), entry()], prop::bool::weighted(0.8)).prop_map(|(entries, signed)| {
        let keys = (0u8..3)
            .zip(entries)
            .filter(|(_, how)| *how != 1)
            .map(|(w, how)| (format!("w{w}"), if how == 0 { w } else { (w + 1) % 3 }))
            .collect();
        (keys, signed)
    })
}

/// Arrivals of every kind: mostly an authentic Result for the Job, with at
/// most a few things wrong.
pub fn arrival() -> impl Strategy<Value = Arrival> {
    let mostly = || prop::bool::weighted(0.93);
    let fields = (0u8..3, mostly(), mostly(), mostly(), mostly(), (mostly(), mostly()), mostly(), prop::sample::select(vec![500_000u64, 1_000_000, 2_000_000]))
        .prop_map(|(worker, job, task, prover, seed, (limit, reference), imports, velocity)| ResultFields { partition: None,
            result_id: Hash([4; 32]),
            goal: "a:T.g".into(),
            job_id: if job { JOB.into() } else { "s/8/0".into() },
            task_hash: if task { TASK } else { Hash([8; 32]) },
            prover: if prover { PROVER.into() } else { "cvc5@1.3".into() },
            seed: if seed { SEED } else { None },
            config: Configuration::default(),
            binary_hash: Hash([2; 32]),
            worker: format!("w{worker}"),
            status: Some(0),
            timed_out: false,
            output: b"unsat\n".to_vec(),
            elapsed_micros: 10,
            calibration_id: Hash([5; 32]),
            velocity,
            reference_micros: MICROS + u64::from(!reference),
            local_micros: MICROS * velocity / 1_000_000 + u64::from(!limit),
            imports: Vec::new(),
            imports_hash: if imports { hash::imports_hash(&[]) } else { Hash([3; 32]) },
        });
    let registries = prop::collection::vec(registry(), 1..4)
        .prop_map(|all| (1u64..).zip(all).collect::<Vec<_>>())
        .prop_shuffle();
    (
        fields,
        prop_oneof![12 => Just(None), 1 => (0u8..3).prop_map(Some)], // signed with the key of this Worker
        prop::option::weighted(0.1, 0..FIELDS),                      // one field changed after signing
        registries,
        prop::collection::vec((0u8..3, any::<bool>(), prop::bool::weighted(0.7)), 0..2),
        prop_oneof![12 => Just(1u64), 1 => Just(0u64), 1 => Just(2u64)],
    )
        .prop_map(|(fields, other_key, change, registries, revocations, task_count)| {
            let own = fields.worker.as_bytes()[1] - b'0';
            let signed_with = other_key.unwrap_or(own);
            let mut result = SignedResult::sign(fields, &worker_key(signed_with));
            if let Some(which) = change {
                result.fields = mutate(&result.fields, which);
            }
            let registries = registries
                .into_iter()
                .map(|(version, (keys, signed))| {
                    let workers =
                        keys.iter().map(|(w, k)| (w.clone(), worker_key(*k).verifying_key().to_bytes())).collect();
                    let key = if signed { operator() } else { stranger() };
                    ArrivedRegistry { file: Registry { version, workers }.sign(&key), version, keys, signed }
                })
                .collect();
            let revocations = revocations
                .into_iter()
                .map(|(worker, signed, own)| {
                    let revoked = if own { worker } else { (worker + 1) % 3 };
                    let key = if signed { operator() } else { stranger() };
                    let credential = worker_key(revoked).verifying_key().to_bytes();
                    (Revocation::sign(&format!("w{worker}"), credential, &key), revoked, signed)
                })
                .collect();
            Arrival { result, signed_with, untouched: change.is_none(), registries, revocations, task_count }
        })
}

/// What is wrong with a Result for a Partition (R3.5 criteria 4, 5 and 9).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PartitionFault {
    /// Nothing: the Result is for the problem of its Job's Partition.
    None,
    /// The problem that was run has one Partition_Assumption more, one
    /// less, or the last one negated.
    Added,
    Dropped,
    Swapped,
    /// The Result names a Partition that the tree does not have, or another
    /// one than its Job's.
    Unknown,
    /// Its Solver_Configuration has another Driver, or another
    /// Transformation_Pipeline, than the tree records.
    WrongDriver,
    WrongPipeline,
}

/// A Result for a Job for a Partition as it reaches the Front_End: the
/// recorded tree with the print that was split, the Partition of the Job,
/// and what the Result names and carries.
#[derive(Clone, Debug)]
pub struct PartitionArrival {
    pub tree: dp_formats::partition::PartitionTree,
    pub print: Vec<u8>,
    /// The Partition of the open Job.
    pub job: u64,
    /// The Partition that the Result names.
    pub named: u64,
    /// The Driver hash and the Transformation_Pipeline hash of the Result's
    /// Solver_Configuration.
    pub driver: Vec<u8>,
    pub pipeline: Vec<u8>,
    /// The Task_Hash that the Result carries: of the problem that was run.
    pub task_hash: Hash,
    pub fault: PartitionFault,
}

/// Results for Partitions: about half as they must be, the others with one
/// thing wrong. A fault that the tree has no room for (a
/// Partition_Assumption dropped where the Partition has none) is the added
/// assumption.
pub fn partition_arrival() -> impl Strategy<Value = PartitionArrival> {
    use dp_formats::partition;
    let fault = prop_oneof![
        6 => Just(PartitionFault::None),
        1 => Just(PartitionFault::Added),
        1 => Just(PartitionFault::Dropped),
        1 => Just(PartitionFault::Swapped),
        1 => Just(PartitionFault::Unknown),
        1 => Just(PartitionFault::WrongDriver),
        1 => Just(PartitionFault::WrongPipeline),
    ];
    (super::partition::arb_partition_tree(), any::<prop::sample::Index>(), any::<prop::sample::Index>(), fault, any::<bool>()).prop_map(
        |(tree, pick, other, fault, beyond)| {
            let print = super::partition::PRINT.as_bytes().to_vec();
            let leaves = tree.leaves();
            let (job, assumptions) = leaves[pick.index(leaves.len())].clone();
            let mut run = assumptions.clone();
            let fault = match fault {
                PartitionFault::Dropped | PartitionFault::Swapped if run.is_empty() => PartitionFault::Added,
                other => other,
            };
            match fault {
                PartitionFault::Added => run.push(b"(= y y)".to_vec()),
                PartitionFault::Dropped => {
                    run.pop();
                }
                PartitionFault::Swapped => {
                    let last = run.pop().expect("an assumption");
                    run.push(partition::negated(&last));
                }
                _ => {}
            }
            let problem = partition::problem(&print, &run).expect("the print has a check-sat line");
            let task_hash = hash::task_hash(&problem, &tree.driver_hash, &tree.pipeline_hash);
            // Another leaf of the tree, or a number that no leaf has.
            let named = match fault {
                PartitionFault::Unknown => {
                    let another = leaves[other.index(leaves.len())].0;
                    if beyond || another == job { leaves.len() as u64 + 1 + other.index(5) as u64 } else { another }
                }
                _ => job,
            };
            let changed = |bytes: &[u8]| [bytes, b"x".as_slice()].concat();
            let driver = if fault == PartitionFault::WrongDriver { changed(&tree.driver_hash) } else { tree.driver_hash.clone() };
            let pipeline =
                if fault == PartitionFault::WrongPipeline { changed(&tree.pipeline_hash) } else { tree.pipeline_hash.clone() };
            PartitionArrival { tree, print, job, named, driver, pipeline, task_hash, fault }
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_mutation_changes_exactly_one_thing() {
        let f = ResultFields { partition: None,
            result_id: Hash([4; 32]),
            job_id: "j".into(),
            goal: "g".into(),
            task_hash: Hash([1; 32]),
            prover: "p".into(),
            seed: None,
            config: Configuration::default(),
            binary_hash: Hash([2; 32]),
            worker: "w".into(),
            status: None,
            timed_out: false,
            output: Vec::new(),
            elapsed_micros: 0,
            calibration_id: Hash([5; 32]),
            velocity: 1,
            reference_micros: 1,
            local_micros: 1,
            imports: Vec::new(),
            imports_hash: Hash([3; 32]),
        };
        let all: Vec<ResultFields> = (0..FIELDS).map(|which| mutate(&f, which)).collect();
        for (i, g) in all.iter().enumerate() {
            assert_ne!(*g, f, "mutation {i} changes nothing");
            assert!(all.iter().skip(i + 1).all(|h| h != g), "mutation {i} is another one again");
        }
        assert_eq!(mutate(&f, FIELDS), all[0]);
    }
}
