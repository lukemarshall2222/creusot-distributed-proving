// Feature: creusot-distributed-proving, Property 3: Accepted Results are bound to the local print, the submission and an authentic Worker
// P-ID: P3.5.3, P3.5.8 (Partition part)

//! A Result for a Partition is accepted only for the problem that this
//! Session made for the Partition of its Job: the local print with the
//! Partition_Assumptions of the recorded Partition tree, under the Driver
//! and the Transformation_Pipeline that the tree records (R3.5 criteria 4,
//! 5 and 9). One Partition_Assumption added, dropped or swapped, a
//! Partition that the tree does not have or that is not the Job's, another
//! Driver or another pipeline: discarded, each for its reason.

use dp_core::verdict::{accept_partition, PartitionCheck};
use dp_frontend::accept::{partition_facts, partition_task_hash};
use dp_testkit::gen::result::{partition_arrival, PartitionFault};
use proptest::prelude::*;

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_partition_results", 256))]

    #[test]
    fn a_partition_result_is_bound_to_the_recorded_tree(a in partition_arrival()) {
        let facts = partition_facts(Some((&a.tree, &a.print)), Some(a.job), Some(a.named), &a.driver, &a.pipeline, a.task_hash);
        let expected = match a.fault {
            PartitionFault::None => PartitionCheck::Bound,
            PartitionFault::Added | PartitionFault::Dropped | PartitionFault::Swapped => PartitionCheck::WrongTaskHash,
            PartitionFault::Unknown => PartitionCheck::UnknownPartition,
            PartitionFault::WrongDriver | PartitionFault::WrongPipeline => PartitionCheck::WrongDriver,
        };
        prop_assert_eq!(accept_partition(facts), expected, "{:?}", a);
        // The Task_Hash of the honest Result is the one that the Session
        // recomputes, and a faulty problem has another one.
        let local = partition_task_hash(&a.tree, &a.print, a.job).expect("the Job's Partition is a leaf");
        let tampered = matches!(a.fault, PartitionFault::Added | PartitionFault::Dropped | PartitionFault::Swapped);
        prop_assert_eq!(local == a.task_hash, !tampered);

        // Without a recorded tree, and for a Job that is for no Partition,
        // no Result for a Partition is accepted, whatever it carries.
        let unrecorded = partition_facts(None, Some(a.job), Some(a.named), &a.driver, &a.pipeline, a.task_hash);
        prop_assert_eq!(accept_partition(unrecorded), PartitionCheck::UnknownPartition);
        let whole = partition_facts(Some((&a.tree, &a.print)), None, Some(a.named), &a.driver, &a.pipeline, a.task_hash);
        prop_assert_eq!(accept_partition(whole), PartitionCheck::UnknownPartition);
    }
}
