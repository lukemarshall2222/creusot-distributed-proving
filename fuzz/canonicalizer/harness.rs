//! The Canonicalizer (R4.1, P4.1.13, P4.1.14): the reader of SMT-LIB
//! scripts and `canonicalize`, which read what a Worker or a file gives.
//!
//! Reading must not panic. A script that is read is one of the grammar
//! and is printed to a text that is read as the same script; a text
//! over the size limit is refused. `canonicalize` answers with names or
//! with a canonicalization failure that names the Task_Hash of the
//! bytes; names are of the Canonical_Name grammar with the letters of
//! their kinds, the name map is a bijection, exactly one Assertion is
//! the Negated_Goal_Assertion, the canonical printed form is a script
//! again, and a second run gives the same. A term that is renamed to
//! Canonical_Names and back is the term.

use dp_canon::{
    canon::{canonical_name, norm},
    canonicalize, rename,
    script::{Item, Script, Term},
    Input, Kind,
};

const LIMIT: usize = 1 << 16;

pub fn run(data: &[u8]) {
    let script = Script::parse(data, LIMIT);
    if data.len() > LIMIT {
        assert!(script.is_err(), "a script over the size limit was read");
        return;
    }
    if let Ok(script) = &script {
        assert!(script.well_formed());
        let printed = script.print();
        assert_eq!(Script::parse(&printed, usize::MAX).as_ref(), Ok(script), "the script is not printed as itself");
    }
    // The first line of the input is a Partition_Assumption if it is a term.
    let line = data.split(|b| *b == b'\n').next().unwrap_or_default();
    let partitions: Vec<Vec<u8>> = Term::parse(line, LIMIT).ok().map(|term| term.print().into_bytes()).into_iter().collect();
    let input = Input { print: data, partitions: &[], goal_path: "fuzz", driver_hash: b"driver", pipeline_hash: b"pipeline" };
    let result = canonicalize(&input);
    assert_eq!(canonicalize(&input), result, "two runs differ");
    let _ = canonicalize(&Input { partitions: &partitions, ..input });
    let _ = norm(data);
    match result {
        Err(failure) => assert_eq!(failure.task_hash, input.task_hash()),
        Ok(map) => {
            let script = script.expect("names only for a script that is read");
            assert_eq!(map.task_hash, input.task_hash());
            assert_eq!(map.names.len(), map.sources.len());
            for ((source, kind), name) in &map.names {
                assert_eq!(canonical_name(name), Some(*kind));
                assert!(matches!(kind, Kind::Sort | Kind::Function));
                assert_eq!(map.sources.get(name), Some(&(source.clone(), *kind)));
            }
            for assertion in map.assertions.iter().chain(&map.partitions) {
                assert_eq!(canonical_name(&assertion.name), Some(assertion.kind));
                assert!(Term::parse(assertion.formula.as_bytes(), usize::MAX).is_ok(), "a canonical formula is no term");
            }
            assert_eq!(map.assertions.iter().filter(|a| a.kind == Kind::Goal).map(|a| &a.name).collect::<Vec<_>>(), vec![&map.goal]);
            let commands = script.items.iter().filter(|item| matches!(item, Item::Command(_))).count();
            let canonical = Script::parse(map.canonical.as_bytes(), usize::MAX).expect("the canonical printed form is a script");
            assert_eq!(canonical.items.len(), commands);
            // The terms of the Assertions, to Canonical_Names and back.
            for item in &script.items {
                let Item::Command(Term::List(parts)) = item else { continue };
                let [Term::Atom(head), term] = parts.as_slice() else { continue };
                if head != "assert" {
                    continue;
                }
                if let Ok(there) = rename::to_canon(&map, term) {
                    if let Ok(back) = rename::to_source(&map, &there) {
                        assert_eq!(&back, term, "a term is not renamed back to itself");
                    }
                }
            }
        }
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    [
        ";; Goal \"g\"\n(assert (not true))\n(check-sat)\n",
        "(set-logic ALL)\n(declare-sort t 0)\n(declare-fun f (t t) Bool)\n(declare-const a t)\n(assert (forall ((x t)) (! (f x a) :pattern ((f x a)) :qid q)))\n;; Goal \"g\"\n;; File \"a.rs\", line 1, characters 1-2\n(assert (not (f a a)))\n(check-sat)\n",
        "(declare-datatypes ((lst 1)) ((par (A) ((nil) (cons (head A) (tail (lst A)))))))\n(define-fun-rec len ((l (lst Int))) Int (match l ((nil 0) ((cons h r) (+ 1 (len r))))))\n(assert (! (> (len (as nil (lst Int))) (- 1)) :named l1))\n;; Goal g\n(assert (not (and l1 ((_ is nil) (as nil (lst Int))))))\n",
        "(define-funs-rec ((even ((n Int)) Bool) (odd ((n Int)) Bool)) ((ite (= n 0) true (odd (- n 1))) (ite (= n 0) false (even (- n 1)))))\n(define-sort arr (A) (Array Int A))\n(declare-const |a b| (arr Bool))\n;; Goal g\n(assert (not (let ((x 1) (y #b01)) (or (even x) (select |a b| x) (= y #x1) (= \"a\"\"b\" \"\")))))\n",
        "(assert true)\n(assert (not true))\n",
        ";; Goal g\n(assert (not true))\n;; Goal h\n(assert (not false))\n",
        "(declare-const v0_0 Int)\n;; Goal g\n(assert (not (= v0_0 1.5)))\n",
    ]
    .iter()
    .map(|text| text.as_bytes().to_vec())
    .collect()
}
