//! Composed_Certificates with their input problem (R5.2 criterion 9): the
//! bytes are read from the Certificate_Store, which is not trusted.
//!
//! Reading must not panic. A container that is read is canonical, its
//! Task_Hash is that of its own input problem, and its proof is a proof of
//! its format.

use dp_cert::{
    compose::Composed,
    proof::{CpcProof, Proof},
};
use dp_formats::hash;

pub fn run(data: &[u8]) {
    match Composed::parse(data, crate::LIMIT) {
        Ok(composed) => {
            assert_eq!(composed.print(), data, "a container that is not canonical");
            assert_eq!(composed.task_hash(), hash::task_hash(&composed.input, &composed.driver, &composed.pipeline));
            let proof = Proof::parse(composed.format, &composed.proof, crate::LIMIT).expect("the proof of a container");
            assert_eq!(proof.print(), composed.proof);
        }
        Err(_) => {}
    }
    if data.len() > 1 {
        assert!(Composed::parse(data, data.len() - 1).is_err());
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    let proof = CpcProof::parse(b"(assume @a1 (> x 0))\n(step @t.s1 false :rule contra :premises (@a1 @a1))\n", 1 << 10).unwrap();
    let composed = Composed::new(&Proof::Cpc(proof), b"(assert (> x 0))\n", b"driver", b"pipeline");
    vec![composed.print()]
}
