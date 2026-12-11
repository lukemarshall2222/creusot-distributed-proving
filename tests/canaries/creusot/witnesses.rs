//! The witnesses of the mutants in the form of definitions (R7.4
//! criterion 2): each function fixes a model and asserts that the
//! mutated specification is false there. Generated: do not edit;
//! `cargo run -p dp-canaries --example bless` rewrites this file.

#![allow(unused_mut, unused_variables)]

use crate::originals::*;
use creusot_std::prelude::*;

/// The witness of m01: `m01_add_flip1`.
pub fn w01() {
    let a: u32 = 3;
    let b: u32 = 4;
    let result = add(a, b);
    proof_assert! { !(result@ != a@ + b@) };
}

/// The witness of m02: `m02_add_shift1`.
pub fn w02() {
    let a: u32 = 3;
    let b: u32 = 4;
    let result = add(a, b);
    proof_assert! { !(result@ == a@ + b@ + 1) };
}

/// The witness of m03: `m03_add_drop`.
pub fn w03() {
    let a: u32 = u32::MAX;
    let b: u32 = 1;
    proof_assert! { !((a@ + b@ <= u32::MAX@)) };
}

/// The witness of m04: `m04_larger_flip1`.
pub fn w04() {
    let a: u32 = 3;
    let b: u32 = 9;
    let result = larger(a, b);
    proof_assert! { !(result@ < a@) };
}

/// The witness of m05: `m05_larger_flip2`.
pub fn w05() {
    let a: u32 = 3;
    let b: u32 = 9;
    let result = larger(a, b);
    proof_assert! { !(result@ < b@) };
}

/// The witness of m06: `m06_minus_flip1`.
pub fn w06() {
    let a: u32 = 7;
    let b: u32 = 2;
    let result = minus(a, b);
    proof_assert! { !(result@ > a@) };
}

/// The witness of m07: `m07_next_flip1`.
pub fn w07() {
    let a: u32 = 5;
    let result = next(a);
    proof_assert! { !(result@ != a@ + 1) };
}

/// The witness of m08: `m08_next_shift1`.
pub fn w08() {
    let a: u32 = 5;
    let result = next(a);
    proof_assert! { !(result@ == a@ + 1 + 1) };
}

/// The witness of m09: `m09_next_drop`.
pub fn w09() {
    let a: u32 = u32::MAX;
    proof_assert! { !((a@ < u32::MAX@)) };
}

/// The witness of m10: `m10_count_flip1`.
pub fn w10() {
    let n: u32 = 4;
    let result = count(n);
    proof_assert! { !(result@ != n@) };
}

/// The witness of m11: `m11_count_shift1`.
pub fn w11() {
    let n: u32 = 4;
    let result = count(n);
    proof_assert! { !(result@ == n@ + 1) };
}

/// The witness of m12: `m12_count_loop`.
pub fn w12() {
    let n: u32 = 4;
    let mut i = 0;
    proof_assert! { !(i@ > n@) };
}

/// The witness of m13: `m13_small_flip1`.
pub fn w13() {
    let a: u32 = 3;
    let result = small(a);
    proof_assert! { !(result.0@ != a@) };
}

/// The witness of m14: `m14_small_shift1`.
pub fn w14() {
    let a: u32 = 3;
    let result = small(a);
    proof_assert! { !(result.0@ == a@ + 1) };
}

/// The witness of m15: `m15_small_type`.
pub fn w15() {
    let a: u32 = 3;
    let result = small(a);
    proof_assert! { !(result.0@ > 10) };
}
