//! `arb_partition_tree`: Partition trees (R3.5), for the round trip of the
//! tree format (P3.5.7) and for the composition of leaf proofs (Property
//! 26).
//!
//! A tree is made over a small pool of literals, so that one literal can
//! stand at several nodes; its leaves are numbered from 1 in the order of
//! the tree, as the Front_End numbers them.

use dp_formats::{
    hash::Hash,
    partition::{Node, PartitionTree},
};
use proptest::prelude::*;

/// The literals of the generated trees: terms over the symbols of
/// `PRINT`, in the syntax of a Printed_Goal.
pub const LITERALS: [&str; 5] = ["p", "q", "(< x 0)", "(= x y)", "(or p (not q))"];

/// A print whose symbols the literals are over.
pub const PRINT: &str = "(set-logic ALL)\n(declare-const p Bool)\n(declare-const q Bool)\n(declare-const x Int)\n(declare-const y Int)\n(assert (not (= x x)))\n(check-sat)\n";

/// The shape of a tree: a leaf, or a split on the literal with this
/// number.
#[derive(Clone, Debug)]
pub enum Shape {
    Leaf,
    Split(usize, Box<Shape>, Box<Shape>),
}

/// Shapes with at most `depth` splits on a path.
pub fn shape(depth: u32) -> BoxedStrategy<Shape> {
    let leaf = Just(Shape::Leaf).boxed();
    if depth == 0 {
        return leaf;
    }
    prop_oneof![
        1 => leaf,
        3 => (0..LITERALS.len(), shape(depth - 1), shape(depth - 1))
            .prop_map(|(literal, positive, negative)| Shape::Split(literal, Box::new(positive), Box::new(negative))),
    ]
    .boxed()
}

fn node(shape: &Shape, next: &mut u64) -> Node {
    match shape {
        Shape::Leaf => {
            *next += 1;
            Node::Leaf(*next)
        }
        Shape::Split(literal, positive, negative) => {
            let positive = Box::new(node(positive, next));
            let negative = Box::new(node(negative, next));
            Node::Split { literal: LITERALS[*literal].as_bytes().to_vec(), positive, negative }
        }
    }
}

/// The tree of a shape, with its leaves numbered from 1 in tree order.
pub fn tree_of(shape: &Shape) -> Node {
    node(shape, &mut 0)
}

/// Partition trees of the Goal `g` with at most three splits on a path.
pub fn arb_partition_tree() -> impl Strategy<Value = PartitionTree> {
    (shape(3), "[a-z:./]{1,12}", any::<[u8; 32]>(), proptest::collection::vec(any::<u8>(), 0..6), proptest::collection::vec(any::<u8>(), 0..6)).prop_map(
        |(shape, goal, goal_hash, driver_hash, pipeline_hash)| PartitionTree {
            goal,
            goal_hash: Hash(goal_hash),
            driver_hash,
            pipeline_hash,
            root: tree_of(&shape),
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::test_runner::{Config, TestRunner};

    #[test]
    fn the_generated_trees_are_trees_of_the_format() {
        let mut runner = TestRunner::new(Config::with_cases(200));
        runner
            .run(&arb_partition_tree(), |tree| {
                prop_assert!(tree.well_formed());
                let ids: Vec<u64> = tree.leaves().iter().map(|(id, _)| *id).collect();
                prop_assert_eq!(ids.clone(), (1..=ids.len() as u64).collect::<Vec<_>>());
                prop_assert_eq!(tree.splits() + 1, ids.len());
                Ok(())
            })
            .unwrap();
    }
}
