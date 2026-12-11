//! Two functions whose tests each miss one mutant.
//!
//! The mutant of `larger` that the tests miss (`>` to `>=`) is equivalent
//! to the original: for equal numbers both branches give the same number.
//! The Kani harness `larger_is_the_maximum` holds for it.
//!
//! The mutant of `over` that the tests miss (`>` to `>=`) is a different
//! function: the tests have no case at the limit. The Kani harness
//! `over_is_greater_than` fails for it.

/// The larger of two numbers.
pub fn larger(a: u8, b: u8) -> u8 {
    if a > b {
        a
    } else {
        b
    }
}

/// Whether a value is over a limit.
pub fn over(value: u8, limit: u8) -> bool {
    value > limit
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn larger_gives_the_larger() {
        assert_eq!(larger(1, 2), 2);
        assert_eq!(larger(2, 1), 2);
        assert_eq!(larger(3, 3), 3);
    }

    // No case at the limit: the test that is missing.
    #[test]
    fn over_is_true_above_and_false_below() {
        assert!(over(3, 2));
        assert!(!over(1, 2));
    }
}
