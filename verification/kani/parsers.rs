//! Kani harnesses for the Lemma term parser (R3.3 criterion 6, P3.3.3,
//! R7.10 criteria 2 and 5, P7.10.4, P7.10.6). They are a module of
//! dp-formats under `cfg(kani)`; `ci/jobs/kani.sh` runs them.
//!
//! The fuzz target `fuzz/lemma_parser/` runs the parser on long inputs
//! that it finds; these harnesses check every input within a recorded
//! bound, any six bytes, for the two functions in which the reader
//! computes indexes into the bytes of a text:
//!
//! - finding the end of the token that starts at any place ends without
//!   a panic, and the end is within the text and not before the start;
//! - telling what kind of token some bytes are ends without a panic, and
//!   a token is not empty and of printable ASCII.
//!
//! Not here: reading a whole text. It builds a tree of vectors, and the
//! model checker did not end on `parse` for texts of even two bytes (it
//! unwinds the nested release of the tree to the bound at every place),
//! nor on `parse` of a text over the size limit, which it follows into
//! the reader although the reader is not reached. The whole reader and
//! the size limit are checked by the fuzz target and by the property
//! tests (`crates/dp-formats/tests/roundtrip.rs`,
//! `crates/dp-core/tests/prop_hygiene.rs`).

use crate::lemma::{token, token_end};

/// The bound: any six bytes.
const ANY: usize = 6;

fn any_bytes<const N: usize>() -> ([u8; N], usize) {
    let bytes: [u8; N] = kani::any();
    let length: usize = kani::any();
    kani::assume(length <= N);
    (bytes, length)
}

#[kani::proof]
#[kani::unwind(8)]
fn lemma_token_does_not_panic() {
    let (bytes, length) = any_bytes::<ANY>();
    let text = &bytes[..length];
    if token(text).is_some() {
        assert!(length > 0);
        let mut k = 0;
        while k < length {
            assert!(text[k] >= 0x20 && text[k] <= 0x7e);
            k += 1;
        }
    }
}

#[kani::proof]
#[kani::unwind(8)]
fn lemma_token_end_is_within_the_text() {
    let (bytes, length) = any_bytes::<ANY>();
    let text = &bytes[..length];
    let start: usize = kani::any();
    kani::assume(start < length);
    match token_end(text, start) {
        Ok(end) => {
            assert!(start <= end && end <= length);
            // A token that is not quoted ends before the byte that ends it.
            if text[start] != b'"' && text[start] != b'|' && end < length {
                let b = text[end];
                assert!(b == b' ' || b == b'\t' || b == b'\r' || b == b'\n' || b == b'(' || b == b')' || b == b'"' || b == b'|' || b == b';');
            }
        }
        Err(error) => assert!(error.offset == length),
    }
}
