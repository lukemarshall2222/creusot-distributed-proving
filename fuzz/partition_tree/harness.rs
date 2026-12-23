//! The Partition tree (R3.5, R7.10). The Front_End writes the tree of a
//! Goal_Version that it splits and reads no tree of anybody else; the
//! parser is fuzzed like every parser of an exchanged format, and so is
//! the reader of the problem of a Partition, which a Worker runs on a blob
//! that came over the network.
//!
//! - Reading must not panic. What the parser accepts is the canonical
//!   print of a tree that the format has: no two leaves with one
//!   identifier, no path over the depth limit, every literal one line.
//! - The Partition_Assumptions of every leaf are read back from the
//!   problem of that leaf, and from no other number of assumptions is
//!   something else read than what `problem` was given.

use dp_formats::partition::{self, Node, PartitionTree, MAX_DEPTH};

const PRINT: &[u8] = b"(set-logic ALL)\n(declare-const p Bool)\n(assert (not p))\n(check-sat)\n";

pub fn run(data: &[u8]) {
    if let Ok(tree) = PartitionTree::parse(data, crate::LIMIT) {
        assert_eq!(tree.print(), data, "the parser accepted a print that is not canonical");
        assert!(tree.well_formed(), "the parser accepted a tree that the format does not have");
        let leaves = tree.leaves();
        assert_eq!(leaves.len(), tree.splits() + 1);
        for (id, assumptions) in &leaves {
            assert!(assumptions.len() <= MAX_DEPTH);
            assert_eq!(tree.assumptions(*id).as_ref(), Some(assumptions));
            let problem = partition::problem(PRINT, assumptions).expect("the literals of a tree are lines");
            assert_eq!(partition::split_problem(&problem, assumptions.len()), Some((PRINT.to_vec(), assumptions.clone())));
        }
    }
    // Any bytes as the problem of a Partition: what is read is what
    // `problem` gives back.
    for count in 0..3 {
        if let Some((print, assumptions)) = partition::split_problem(data, count) {
            assert_eq!(assumptions.len(), count);
            assert_eq!(partition::problem(&print, &assumptions).as_deref(), Some(data));
        }
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    let leaf = |id| Box::new(Node::Leaf(id));
    let tree = |root| PartitionTree {
        goal: "a.rs:T.g".into(),
        goal_hash: dp_formats::hash::Hash([7; 32]),
        driver_hash: b"driver".to_vec(),
        pipeline_hash: b"pipeline".to_vec(),
        root,
    };
    let two = Node::Split { literal: b"p".to_vec(), positive: leaf(1), negative: leaf(2) };
    let three = Node::Split {
        literal: b"p".to_vec(),
        positive: leaf(1),
        negative: Box::new(Node::Split { literal: b"(< x 0)".to_vec(), positive: leaf(2), negative: leaf(3) }),
    };
    let twice = Node::Split { literal: b"p".to_vec(), positive: leaf(1), negative: leaf(1) };
    let mut seeds = vec![tree(Node::Leaf(1)).print(), tree(two).print(), tree(three).print(), tree(twice).print()];
    seeds.push(partition::problem(PRINT, &[b"p".to_vec(), b"(not q)".to_vec()]).expect("a print with check-sat"));
    seeds.push(PRINT.to_vec());
    seeds
}
