//! How the Scheduler splits a Hard_Goal into Partitions (R3.5 criterion 1).
//!
//! The split is a search heuristic and is trusted for nothing: whatever
//! literals it picks, a Verdict comes from the leaf Results only through a
//! Composed_Certificate that the pinned checker accepts against the print
//! of the Goal (R3.5 criterion 2). A poor choice costs time, and a literal
//! that the composer cannot follow in a leaf proof costs the certificate.
//!
//! The literals are ground Boolean atoms of the Assertions of the print
//! that is split: the operands of `and`, `or`, `not`, `=>` and `xor`
//! outside every binder, with `(! t ...)` read as `t`. An atom that an
//! Assertion states by itself, or negated, or as a member of a top-level
//! conjunction, is no candidate: a branch on it would be closed at once.
//! The candidates are ranked by how often they occur, then by where they
//! occur first, and the first `depth` of them make a complete binary tree:
//! level `i` splits on literal `i`, and the `2^depth` leaves are numbered
//! from 1 in the order of the tree, the positive branch first.

use std::collections::{BTreeMap, BTreeSet};

use dp_cert::{
    proof::{parse_terms, Term},
    reference::without_comments,
};
use dp_formats::{
    hash::Hash,
    partition::{literal_ok, Node, PartitionTree, MAX_DEPTH},
};

/// The longest literal that is split on, in bytes. A working bound, not a
/// proposal for an open parameter.
const MAX_LITERAL: usize = 256;

/// Heads under which a term is not ground for this reader, or is not
/// written as the proof producer will write it.
const NOT_GROUND: [&str; 7] = ["forall", "exists", "let", "lambda", "match", "choice", "!"];

fn mentions(term: &Term, names: &dyn Fn(&str) -> bool) -> bool {
    match term {
        Term::Atom(a) => names(a),
        Term::List(items) => items.iter().any(|t| mentions(t, names)),
    }
}

/// The atoms of a formula, in its order. `stated`: the formula is stated
/// by the Assertion itself, so an atom here is no candidate.
fn atoms(term: &Term, stated: bool, out: &mut Vec<Term>) {
    let head = match term {
        Term::List(items) => items.first().and_then(Term::as_atom),
        Term::Atom(_) => None,
    };
    match (term, head) {
        (Term::List(items), Some("and" | "not")) => items[1..].iter().for_each(|t| atoms(t, stated, out)),
        (Term::List(items), Some("or" | "=>" | "xor")) => items[1..].iter().for_each(|t| atoms(t, false, out)),
        (Term::List(items), Some("!")) => {
            if let Some(t) = items.get(1) {
                atoms(t, stated, out)
            }
        }
        (Term::Atom(a), _) if a == "true" || a == "false" => {}
        _ if !stated => out.push(term.clone()),
        _ => {}
    }
}

/// The split literals of a print, at most `depth` of them (and at most
/// `MAX_DEPTH`), the best first. None for a print that this reader does
/// not parse.
pub fn literals(print: &[u8], depth: usize, limit: usize) -> Vec<Vec<u8>> {
    let Ok(commands) = parse_terms(&without_comments(print), limit) else { return Vec::new() };
    // A name that the print defines is written out by the proof producer:
    // an atom with one would not be found in a leaf proof as it is here.
    let mut defined: BTreeSet<String> = BTreeSet::new();
    let mut found = Vec::new();
    for command in &commands {
        let Term::List(items) = command else { continue };
        match (items.first().and_then(Term::as_atom), items.as_slice()) {
            (Some("define-fun" | "define-fun-rec" | "define-const" | "define-sort"), [_, Term::Atom(name), ..]) => {
                defined.insert(name.clone());
            }
            (Some("define-funs-rec"), [_, Term::List(signatures), ..]) => {
                for signature in signatures {
                    if let Term::List(s) = signature {
                        defined.extend(s.first().and_then(Term::as_atom).map(str::to_string));
                    }
                }
            }
            (Some("assert"), [_, formula]) => atoms(formula, true, &mut found),
            _ => {}
        }
    }
    let usable = |term: &Term| {
        let text = term.print();
        text.len() <= MAX_LITERAL
            && literal_ok(text.as_bytes())
            && !mentions(term, &|a| NOT_GROUND.contains(&a) || defined.contains(a))
    };
    // By text: how often, and where first.
    let mut ranked: BTreeMap<String, (usize, usize)> = BTreeMap::new();
    for (at, term) in found.iter().enumerate().filter(|(_, t)| usable(t)) {
        ranked.entry(term.print()).or_insert((0, at)).0 += 1;
    }
    let mut ranked: Vec<(String, (usize, usize))> = ranked.into_iter().collect();
    ranked.sort_by(|(_, (n, at)), (_, (m, bt))| m.cmp(n).then(at.cmp(bt)));
    ranked.into_iter().take(depth.min(MAX_DEPTH)).map(|(text, _)| text.into_bytes()).collect()
}

fn node(literals: &[Vec<u8>], next: &mut u64) -> Node {
    match literals.split_first() {
        None => {
            *next += 1;
            Node::Leaf(*next)
        }
        Some((literal, rest)) => {
            let positive = Box::new(node(rest, next));
            let negative = Box::new(node(rest, next));
            Node::Split { literal: literal.clone(), positive, negative }
        }
    }
}

/// The Partition tree of a Goal_Version that is split on these literals,
/// for the print with this Driver hash and Transformation_Pipeline hash.
/// `None` without a literal, with one literal twice, or for literals that
/// make no tree of the format: the Goal is not split.
pub fn tree(
    goal: &str,
    goal_hash: Hash,
    driver_hash: &[u8],
    pipeline_hash: &[u8],
    literals: &[Vec<u8>],
) -> Option<PartitionTree> {
    // A literal twice on a path would give a leaf both it and its negation.
    let distinct: BTreeSet<&Vec<u8>> = literals.iter().collect();
    if literals.is_empty() || literals.len() > MAX_DEPTH || distinct.len() != literals.len() {
        return None;
    }
    let tree = PartitionTree {
        goal: goal.to_string(),
        goal_hash,
        driver_hash: driver_hash.to_vec(),
        pipeline_hash: pipeline_hash.to_vec(),
        root: node(literals, &mut 0),
    };
    tree.well_formed().then_some(tree)
}

#[cfg(test)]
mod tests {
    use super::*;

    const PRINT: &str = "(set-logic ALL)\n(declare-const x Int)\n(declare-const p Bool)\n(declare-const q Bool)\n\
        (define-fun d () Bool (> x 3))\n\
        ;; a comment (or p q)\n\
        (assert (forall ((z Int)) (or (> z 0) p)))\n\
        (assert (or (>= x 0) q))\n\
        (assert (=> q (! (>= x 0) :named a)))\n\
        (assert (or d (< x 5)))\n\
        (assert p)\n\
        (assert (and (not q) true))\n\
        (assert (not (=> (>= x 0) (or q (< x 5)))))\n\
        (check-sat)\n";

    fn texts(depth: usize) -> Vec<String> {
        literals(PRINT.as_bytes(), depth, 1 << 20).into_iter().map(|l| String::from_utf8(l).unwrap()).collect()
    }

    #[test]
    fn the_literals_are_the_ground_atoms_by_frequency_then_first_occurrence() {
        // `(>= x 0)` and `q` occur three times, `(>= x 0)` first; `(< x 5)`
        // twice. Not `d`, which the print defines; not `p` alone, which
        // an Assertion states and which occurs elsewhere only under a
        // binder; nothing from the comment.
        assert_eq!(texts(8), ["(>= x 0)", "q", "(< x 5)"]);
        assert_eq!(texts(1), ["(>= x 0)"]);
        assert!(texts(0).is_empty());
        assert!(literals(b"(assert (or p", 3, 1 << 20).is_empty(), "a print that is not read is not split");
    }

    #[test]
    fn the_tree_is_complete_and_numbers_its_leaves_in_order() {
        let literals = literals(PRINT.as_bytes(), 2, 1 << 20);
        let tree = tree("f.rs:T.g", Hash([3; 32]), b"driver", b"pipeline", &literals).unwrap();
        assert_eq!(tree.splits(), 3);
        let leaves = tree.leaves();
        assert_eq!(leaves.iter().map(|(id, _)| *id).collect::<Vec<_>>(), [1, 2, 3, 4]);
        let path = |k: usize| leaves[k].1.iter().map(|a| String::from_utf8(a.clone()).unwrap()).collect::<Vec<_>>();
        assert_eq!(path(0), ["(>= x 0)", "q"]);
        assert_eq!(path(1), ["(>= x 0)", "(not q)"]);
        assert_eq!(path(3), ["(not (>= x 0))", "(not q)"]);
        assert_eq!(PartitionTree::parse(&tree.print(), 1 << 20).unwrap(), tree);
        assert!(super::tree("f.rs:T.g", Hash([3; 32]), b"driver", b"pipeline", &[]).is_none());
        // The same literal twice on a path is no split.
        let twice = vec![b"p".to_vec(), b"p".to_vec()];
        assert!(super::tree("f.rs:T.g", Hash([3; 32]), b"driver", b"pipeline", &twice).is_none());
    }
}
