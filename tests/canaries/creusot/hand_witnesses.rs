//! The witnesses of the hand-written canary functions of `lib.rs` in the
//! form of definitions (R7.4 criterion 2): each function fixes the model
//! at which the canary's specification is violated and asserts that it is
//! false there. Written by hand, as the canaries are: a canary's own
//! contract is false, so no witness may call the canary; each states what
//! the canary's body computes at the model.

use creusot_std::prelude::*;

/// r01: `r01_post` returns its argument, and promises more.
pub fn wr01() {
    let a: u32 = 5;
    let result = a;
    proof_assert! { !(result@ > a@) };
}

/// r02: `r02_pre` calls `positive` at `R02_ARGUMENT`, which is 0.
pub fn wr02() {
    let x: u32 = 0;
    proof_assert! { !(x@ > 0) };
}

/// r03: the loop of `r03_loop` is entered with `i == 0`; at `n == 0` its
/// invariant `i < n` is false.
pub fn wr03() {
    let n: u32 = 0;
    let i: u32 = 0;
    proof_assert! { !(i@ < n@) };
}

/// r04: `r04_type` wraps `R04_VALUE`, which is 3, in a type whose
/// invariant says even.
pub fn wr04() {
    let value: u32 = 3;
    proof_assert! { !(value@ % 2 == 0) };
}
