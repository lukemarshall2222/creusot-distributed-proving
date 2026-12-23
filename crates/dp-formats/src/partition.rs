//! The `partition-tree` format (R3.5 criterion 1, R7.10): the Partition
//! tree that the Scheduler records for a Goal_Version that it splits. The
//! grammar is `docs/formats/partition-tree.abnf`.
//!
//! A tree names its Goal_Version and the one Driver hash and the one
//! Transformation_Pipeline hash of every Partition of it. A leaf is a
//! Partition, by its identifier; an internal node splits on a literal into
//! the branch that adds the literal and the branch that adds its negation.
//! The Partition_Assumptions of a Partition, `PA(p)`, are the literals on
//! the path from the root to its leaf, negated on the negative branches,
//! in the order of the path.
//!
//! A literal is carried as the text of a term in the names of the
//! Printed_Goal that was split; the codec does not read it as a term. It is
//! one line of text: `problem` writes it into an `assert` command.
//!
//! The tree is the Front_End's own record: nobody else writes one that the
//! Front_End reads. The hash of its canonical print goes to `proof.json`
//! (R2.3 criterion 6).

use std::collections::BTreeSet;

use crate::{
    canonical_check,
    cluster::{a, bytes, err_at, hash, items, located, n, number, text, DecodeError},
    hash::Hash,
    sexp::{self, Sexp},
};

/// The exchanged format, as the format registry names it.
pub const FORMAT: &str = "partition-tree";

/// The most splits on a path from the root to a leaf. A working bound, not
/// a proposal for an open parameter: it bounds the depth to which the
/// codec descends and the number of leaves (`2^MAX_DEPTH`).
pub const MAX_DEPTH: usize = 12;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    /// A Partition, by its identifier.
    Leaf(u64),
    /// A split on `literal`: the positive branch adds it, the negative
    /// branch adds its negation.
    Split { literal: Vec<u8>, positive: Box<Node>, negative: Box<Node> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartitionTree {
    /// The Goal_Version: the goal path, as a Job names it, and the Goal_Hash.
    pub goal: String,
    pub goal_hash: Hash,
    /// The Driver hash and the Transformation_Pipeline hash of the
    /// Printed_Goal that was split, which every Partition of the tree has.
    pub driver_hash: Vec<u8>,
    pub pipeline_hash: Vec<u8>,
    pub root: Node,
}

/// A literal is a line of printable text: it is written into a command of
/// a Printed_Goal as it is.
pub fn literal_ok(literal: &[u8]) -> bool {
    !literal.is_empty() && literal.iter().all(|b| (0x20..0x7f).contains(b))
}

/// The negation of a literal, as a Partition_Assumption of the negative
/// branch.
pub fn negated(literal: &[u8]) -> Vec<u8> {
    [b"(not ".as_slice(), literal, b")"].concat()
}

impl Node {
    fn encode(&self) -> Sexp {
        match self {
            Node::Leaf(id) => Sexp::list([a("leaf"), n(*id)]),
            Node::Split { literal, positive, negative } => {
                Sexp::list([a("split"), Sexp::atom(literal), positive.encode(), negative.encode()])
            }
        }
    }

    fn decode(s: &Sexp, depth: usize) -> Result<Node, DecodeError> {
        match items(s)? {
            [tag, id] if tag.as_str() == Some("leaf") => Ok(Node::Leaf(number(id)?)),
            [tag, literal, positive, negative] if tag.as_str() == Some("split") => {
                if depth >= MAX_DEPTH {
                    return err_at(s, "the tree is deeper than the limit");
                }
                let text = bytes(literal)?;
                if !literal_ok(&text) {
                    return err_at(literal, "a literal is one line of printable text");
                }
                Ok(Node::Split {
                    literal: text,
                    positive: Box::new(Node::decode(positive, depth + 1)?),
                    negative: Box::new(Node::decode(negative, depth + 1)?),
                })
            }
            _ => err_at(s, "expected a leaf or a split"),
        }
    }

    fn depth(&self) -> usize {
        match self {
            Node::Leaf(_) => 0,
            Node::Split { positive, negative, .. } => 1 + positive.depth().max(negative.depth()),
        }
    }

    fn walk(&self, path: &mut Vec<Vec<u8>>, out: &mut Vec<(u64, Vec<Vec<u8>>)>) {
        match self {
            Node::Leaf(id) => out.push((*id, path.clone())),
            Node::Split { literal, positive, negative } => {
                path.push(literal.clone());
                positive.walk(path, out);
                path.pop();
                path.push(negated(literal));
                negative.walk(path, out);
                path.pop();
            }
        }
    }

    fn splits(&self) -> usize {
        match self {
            Node::Leaf(_) => 0,
            Node::Split { positive, negative, .. } => 1 + positive.splits() + negative.splits(),
        }
    }
}

impl PartitionTree {
    /// Whether the value is a tree that the format has: no path is longer
    /// than `MAX_DEPTH`, every literal is one line of printable text, and
    /// no two leaves have one identifier.
    pub fn well_formed(&self) -> bool {
        fn literals_ok(node: &Node) -> bool {
            match node {
                Node::Leaf(_) => true,
                Node::Split { literal, positive, negative } => {
                    literal_ok(literal) && literals_ok(positive) && literals_ok(negative)
                }
            }
        }
        let leaves = self.leaves();
        let distinct: BTreeSet<u64> = leaves.iter().map(|(id, _)| *id).collect();
        self.root.depth() <= MAX_DEPTH && literals_ok(&self.root) && distinct.len() == leaves.len()
    }

    pub fn encode(&self) -> Sexp {
        Sexp::list([
            a(FORMAT),
            a(&self.goal),
            Sexp::atom(self.goal_hash.0),
            Sexp::atom(&self.driver_hash),
            Sexp::atom(&self.pipeline_hash),
            self.root.encode(),
        ])
    }

    pub fn decode(s: &Sexp) -> Result<PartitionTree, DecodeError> {
        let read = (|| {
            let [tag, goal, goal_hash, driver_hash, pipeline_hash, root] = items(s)? else {
                return err_at(s, "a Partition tree has a tag and five fields");
            };
            if tag.as_str() != Some(FORMAT) {
                return err_at(tag, "expected a Partition tree");
            }
            let tree = PartitionTree {
                goal: text(goal)?,
                goal_hash: hash(goal_hash)?,
                driver_hash: bytes(driver_hash)?,
                pipeline_hash: bytes(pipeline_hash)?,
                root: Node::decode(root, 0)?,
            };
            if !tree.well_formed() {
                return err_at(root, "two leaves have one Partition identifier");
            }
            Ok(tree)
        })();
        located(s, read)
    }

    /// The canonical printed form (R7.10).
    pub fn print(&self) -> Vec<u8> {
        sexp::print(&self.encode())
    }

    /// Reads a tree of at most `limit` bytes. Only the canonical print of
    /// a tree is one.
    pub fn parse(input: &[u8], limit: usize) -> Result<PartitionTree, DecodeError> {
        let s = sexp::parse(input, limit).map_err(|e| DecodeError(e.into()))?;
        let tree = PartitionTree::decode(&s)?;
        canonical_check::check(FORMAT, input, &tree.print()).map_err(|e| DecodeError(e.into()))?;
        Ok(tree)
    }

    /// `tree_hash = H("dp/tree/v1", canonical(tree))`.
    pub fn hash(&self) -> Hash {
        crate::hash::tree_hash(&self.print())
    }

    /// The leaf Partitions in the order of the tree, the positive branch
    /// first, each with `PA(p)` in the order of its path.
    pub fn leaves(&self) -> Vec<(u64, Vec<Vec<u8>>)> {
        let mut out = Vec::new();
        self.root.walk(&mut Vec::new(), &mut out);
        out
    }

    /// `PA(p)` of the Partition with this identifier; `None` for a
    /// Partition that the tree does not have (R3.5 criterion 5).
    pub fn assumptions(&self, partition: u64) -> Option<Vec<Vec<u8>>> {
        self.leaves().into_iter().find(|(id, _)| *id == partition).map(|(_, path)| path)
    }

    /// The number of internal nodes: one excluded-middle step each (R5.2
    /// criterion 11).
    pub fn splits(&self) -> usize {
        self.root.splits()
    }
}

/// The line at which the Partition_Assumptions go: the first line that
/// starts a `check-sat` command.
fn check_sat_line(print: &[u8]) -> Option<usize> {
    let mut at = 0;
    for line in print.split_inclusive(|b| *b == b'\n') {
        if line.starts_with(b"(check-sat") {
            return Some(at);
        }
        at += line.len();
    }
    None
}

/// The problem of a Partition: the Printed_Goal with the
/// Partition_Assumptions as assertions before its `check-sat` command, in
/// the order of the tree path, one line each. Its Task_Hash is the
/// Task_Hash of the Partition (R3.5 criterion 4). `None`: the print has no
/// line that starts a `check-sat` command, or an assumption is no line of
/// printable text; such a Goal is not split.
pub fn problem(print: &[u8], assumptions: &[Vec<u8>]) -> Option<Vec<u8>> {
    let at = check_sat_line(print)?;
    if !assumptions.iter().all(|a| literal_ok(a)) {
        return None;
    }
    let mut out = print[..at].to_vec();
    for assumption in assumptions {
        out.extend_from_slice(b"(assert ");
        out.extend_from_slice(assumption);
        out.extend_from_slice(b")\n");
    }
    out.extend_from_slice(&print[at..]);
    Some(out)
}

/// The Printed_Goal and the Partition_Assumptions of the problem of a
/// Partition with `count` assumptions: what `problem` was given. `None`
/// for bytes that `problem` does not give for that many assumptions.
pub fn split_problem(problem: &[u8], count: usize) -> Option<(Vec<u8>, Vec<Vec<u8>>)> {
    let at = check_sat_line(problem)?;
    let mut start = at;
    let mut assumptions = Vec::new();
    for _ in 0..count {
        // The line that ends just before `start`.
        let before = &problem[..start];
        let body = before.strip_suffix(b"\n")?;
        let from = body.iter().rposition(|b| *b == b'\n').map_or(0, |k| k + 1);
        let assumption = body[from..].strip_prefix(b"(assert ")?.strip_suffix(b")")?;
        if !literal_ok(assumption) {
            return None;
        }
        assumptions.push(assumption.to_vec());
        start = from;
    }
    assumptions.reverse();
    let print = [&problem[..start], &problem[at..]].concat();
    // The inverse, exactly: a print with a `check-sat` line among what is
    // taken for assumptions is not one that `problem` was given.
    (self::problem(&print, &assumptions).as_deref() == Some(problem)).then_some((print, assumptions))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree() -> PartitionTree {
        PartitionTree {
            goal: "a.rs:T.g".into(),
            goal_hash: Hash([7; 32]),
            driver_hash: b"driver".to_vec(),
            pipeline_hash: b"split_vc".to_vec(),
            root: Node::Split {
                literal: b"p".to_vec(),
                positive: Box::new(Node::Leaf(1)),
                negative: Box::new(Node::Split {
                    literal: b"(< x 0)".to_vec(),
                    positive: Box::new(Node::Leaf(2)),
                    negative: Box::new(Node::Leaf(3)),
                }),
            },
        }
    }

    #[test]
    fn the_assumptions_of_a_leaf_are_the_literals_of_its_path() {
        let tree = tree();
        assert_eq!(tree.assumptions(1), Some(vec![b"p".to_vec()]));
        assert_eq!(tree.assumptions(3), Some(vec![b"(not p)".to_vec(), b"(not (< x 0))".to_vec()]));
        assert_eq!(tree.assumptions(4), None);
        assert_eq!(tree.splits(), 2);
        assert_eq!(tree.leaves().iter().map(|(id, _)| *id).collect::<Vec<_>>(), [1, 2, 3]);
    }

    #[test]
    fn a_tree_is_read_from_its_print_and_from_nothing_else() {
        let tree = tree();
        let printed = tree.print();
        assert_eq!(PartitionTree::parse(&printed, printed.len()), Ok(tree.clone()));
        assert!(PartitionTree::parse(&printed, printed.len() - 1).is_err());
        // Two leaves with one identifier, a literal of two lines, and a
        // tree that is too deep.
        let twice = PartitionTree {
            root: Node::Split { literal: b"p".to_vec(), positive: Box::new(Node::Leaf(1)), negative: Box::new(Node::Leaf(1)) },
            ..tree.clone()
        };
        assert!(!twice.well_formed() && PartitionTree::parse(&twice.print(), usize::MAX).is_err());
        let lines = PartitionTree {
            root: Node::Split { literal: b"p)\n(assert false".to_vec(), positive: Box::new(Node::Leaf(1)), negative: Box::new(Node::Leaf(2)) },
            ..tree.clone()
        };
        assert!(!lines.well_formed() && PartitionTree::parse(&lines.print(), usize::MAX).is_err());
        let mut deep = Node::Leaf(0);
        for k in 0..=MAX_DEPTH as u64 {
            deep = Node::Split { literal: b"p".to_vec(), positive: Box::new(Node::Leaf(k + 1)), negative: Box::new(deep) };
        }
        let deep = PartitionTree { root: deep, ..tree.clone() };
        assert!(!deep.well_formed() && PartitionTree::parse(&deep.print(), usize::MAX).is_err());
        // The hash is of the print.
        assert_ne!(tree.hash(), PartitionTree { driver_hash: b"other".to_vec(), ..tree.clone() }.hash());
    }

    #[test]
    fn the_problem_of_a_partition_has_its_assumptions_before_check_sat() {
        let print = b"(set-logic ALL)\n(declare-const p Bool)\n(assert (not p))\n(check-sat)\n(get-proof)\n";
        let assumptions = vec![b"p".to_vec(), b"(not q)".to_vec()];
        let problem = problem(print, &assumptions).expect("a print with check-sat");
        assert_eq!(
            problem,
            b"(set-logic ALL)\n(declare-const p Bool)\n(assert (not p))\n(assert p)\n(assert (not q))\n(check-sat)\n(get-proof)\n"
        );
        assert_eq!(split_problem(&problem, 2), Some((print.to_vec(), assumptions)));
        // With no assumption it is the print.
        assert_eq!(super::problem(print, &[]).as_deref(), Some(print.as_slice()));
        assert_eq!(split_problem(print, 0), Some((print.to_vec(), Vec::new())));
        // More assumptions than there are, a print without check-sat, and
        // an assumption of two lines.
        assert_eq!(split_problem(&problem, 4), None);
        assert_eq!(super::problem(b"(assert true)\n", &[b"p".to_vec()]), None);
        assert_eq!(super::problem(print, &[b"p)\n(assert false".to_vec()]), None);
    }
}
