//! Alethe proofs (R5.2, P5.2.10): a proof is produced by a solver on a
//! Worker and nothing of it is trusted.
//!
//! Reading must not panic. A text that is read prints to a canonical text
//! that is read to the same proof, and the reader of the
//! supported-fragment check reads it as commands of the fragment's three
//! kinds.

use std::collections::BTreeSet;

use dp_cert::{
    fragment::commands,
    proof::{skeleton, AletheProof, Keys},
};
use dp_core::fragment::{CommandKind, Format};

pub fn run(data: &[u8]) {
    let rules: BTreeSet<String> = ["refl", "subproof", "resolution"].iter().map(|r| r.to_string()).collect();
    let (shape, proof) = skeleton(Format::Alethe, data, &rules, crate::LIMIT, &mut Keys::new());
    match AletheProof::parse(data, crate::LIMIT) {
        Ok(read) => {
            assert!(read.well_formed());
            let text = read.print();
            assert_eq!(AletheProof::parse(&text, usize::MAX).expect("the print of a proof is a proof"), read);
            let kinds = commands(data, &rules).expect("a proof is a sequence of commands");
            assert_eq!(kinds.len(), read.0.len());
            assert!(kinds.iter().all(|k| matches!(k.kind, CommandKind::Assume | CommandKind::Step | CommandKind::Anchor)));
            assert!(shape.parsed);
            // The open assumptions are among the assumptions.
            assert!(read.assumed().len() <= read.0.len());
        }
        Err(e) => {
            assert!(e.offset <= data.len(), "an error outside the text");
            assert!(proof.is_none());
        }
    }
    if data.len() > 1 {
        assert!(AletheProof::parse(data, data.len() - 1).is_err());
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    vec![
        b"(assume a0 (> x 0))\n(anchor :step t3 :args ((x Int)))\n(assume t1 (= x 1))\n(step t2 (cl (not (= x 1)) false) :rule refl :premises (a0 t1) :args (1 1))\n(step t3 (cl (not (= x 1)) false) :rule subproof :discharge (t1))\n(step t4 (cl) :rule resolution :premises (t3 a0))\n".to_vec(),
        b"(define-fun f () Bool false)\n(step t1 (cl) :rule hole)\n".to_vec(),
        b"(step t1 (cl \"a \"\" b\" |c d|) :rule refl)\n".to_vec(),
    ]
}
