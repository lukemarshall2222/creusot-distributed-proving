//! CPC proofs (R5.2, P5.2.10): a proof is produced by a solver on a Worker
//! and nothing of it is trusted.
//!
//! Reading must not panic. A text that is read prints to a canonical text
//! that is read to the same proof, and what the parser of the proofs
//! reads, the reader of the supported-fragment check reads as commands of
//! the fragment's four kinds: no text is a proof for one and something
//! else for the other. The skeleton of any text is made without a panic,
//! and says of a text that is not read that it is not.

use std::collections::BTreeSet;

use dp_cert::{
    fragment::commands,
    proof::{skeleton, CpcProof, Keys},
};
use dp_core::fragment::{CommandKind, Format};

fn rules() -> BTreeSet<String> {
    ["refl", "contra", "scope", "process_scope", "not_not_elim"].iter().map(|r| r.to_string()).collect()
}

pub fn run(data: &[u8]) {
    let rules = rules();
    let (shape, proof) = skeleton(Format::Cpc, data, &rules, crate::LIMIT, &mut Keys::new());
    assert_eq!(shape.format, Format::Cpc);
    match CpcProof::parse(data, crate::LIMIT) {
        Ok(read) => {
            assert!(read.well_formed());
            let text = read.print();
            assert_eq!(CpcProof::parse(&text, usize::MAX).expect("the print of a proof is a proof"), read);
            let kinds = commands(data, &rules).expect("a proof is a sequence of commands");
            assert_eq!(kinds.len(), read.0.len());
            assert!(kinds.iter().all(|k| !matches!(k.kind, CommandKind::Other | CommandKind::Anchor)));
            assert!(shape.parsed);
            assert_eq!(shape.open.len(), if proof.is_some() { read.assumed().len() } else { 0 });
        }
        Err(e) => {
            assert!(e.offset <= data.len(), "an error outside the text");
            assert!(proof.is_none());
        }
    }
    if data.len() > 1 {
        assert!(CpcProof::parse(data, data.len() - 1).is_err());
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    vec![
        b"(assume @p1 (> x 2))\n(assume-push @p2 (= x \"a ) b\"))\n(step @p3 :rule refl :args (x))\n(step @p4 false :rule contra :premises (@p1 @p3))\n(step-pop @p5 (=> (= x 1) false) :rule scope :premises (@p4))\n(step @p6 :rule process_scope :premises (@p5) :args (false))\n(step @p7 :rule not_not_elim :premises (@p6))\n".to_vec(),
        b"(assume @p2 (forall (@list (@var \"z\" Int)) (> (f (@var \"z\" Int)) |a b|)))\n(step @p46 :rule instantiate :premises (@p2) :args ((@list x)))\n".to_vec(),
        b"(declare-rule dp_bad () :conclusion false)\n(step @p1 false :rule dp_bad)\n".to_vec(),
        b"(step @p1 :rule refl) ; (reset)\n".to_vec(),
    ]
}
