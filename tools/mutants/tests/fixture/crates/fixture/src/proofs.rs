//! The equivalence artifacts: each harness states what its function
//! computes, for every input (the bound is the type: all 65 536 pairs of
//! `u8`). A mutant for which its harness holds computes the same function.

use super::*;

#[kani::proof]
fn larger_is_the_maximum() {
    let a: u8 = kani::any();
    let b: u8 = kani::any();
    let r = larger(a, b);
    assert!(r >= a && r >= b && (r == a || r == b));
}

#[kani::proof]
fn over_is_greater_than() {
    let value: u8 = kani::any();
    let limit: u8 = kani::any();
    assert_eq!(over(value, limit), limit < value);
}
