//! What is no declared symbol of a Printed_Goal and no symbol that a
//! solver made up: the reserved words of SMT-LIB 2.6 and the theory
//! symbols of the logics that the pinned Z3 and cvc5 read (R4.1 criteria
//! 9, 17 and 19). One list stands for every logic: it is the union, so a
//! symbol of a theory that a logic does not have is left alone as well.
//! That errs to the side of keeping a Lemma; nothing of soundness reads
//! this list (R4.1 Trust).

use crate::script::{token, Token};

/// The reserved words of SMT-LIB 2.6 (section 3.1), and the command names.
pub const RESERVED: &[&str] = &[
    "!",
    "_",
    "as",
    "BINARY",
    "DECIMAL",
    "exists",
    "HEXADECIMAL",
    "forall",
    "lambda",
    "let",
    "match",
    "NUMERAL",
    "par",
    "STRING",
    "assert",
    "check-sat",
    "check-sat-assuming",
    "declare-const",
    "declare-datatype",
    "declare-datatypes",
    "declare-fun",
    "declare-sort",
    "define-fun",
    "define-fun-rec",
    "define-funs-rec",
    "define-sort",
    "echo",
    "exit",
    "get-assertions",
    "get-assignment",
    "get-info",
    "get-model",
    "get-option",
    "get-proof",
    "get-unsat-assumptions",
    "get-unsat-core",
    "get-value",
    "pop",
    "push",
    "reset",
    "reset-assertions",
    "set-info",
    "set-logic",
    "set-option",
];

/// The sort symbols of the theories.
pub const SORTS: &[&str] = &[
    "Bool",
    "Int",
    "Real",
    "Array",
    "BitVec",
    "String",
    "RegLan",
    "RoundingMode",
    "FloatingPoint",
    "Float16",
    "Float32",
    "Float64",
    "Float128",
    "Seq",
    "Set",
    "Bag",
    "Tuple",
    "->",
];

/// The function symbols of the theories: Core, Ints, Reals, Reals_Ints,
/// ArraysEx, FixedSizeBitVectors with the extensions of the logic QF_BV,
/// Strings, FloatingPoint, and the names that go into an indexed
/// identifier.
pub const FUNCTIONS: &[&str] = &[
    // Core
    "true", "false", "not", "=>", "and", "or", "xor", "=", "distinct", "ite",
    // Ints, Reals, Reals_Ints
    "+", "-", "*", "/", "div", "mod", "abs", "<=", "<", ">=", ">", "to_real", "to_int", "is_int", "divisible",
    // ArraysEx
    "select", "store", "const",
    // FixedSizeBitVectors
    "concat", "extract", "bvnot", "bvneg", "bvand", "bvor", "bvadd", "bvmul", "bvudiv", "bvurem", "bvshl", "bvlshr",
    "bvult", "bvnand", "bvnor", "bvxor", "bvxnor", "bvcomp", "bvsub", "bvsdiv", "bvsrem", "bvsmod", "bvashr",
    "repeat", "zero_extend", "sign_extend", "rotate_left", "rotate_right", "bvule", "bvugt", "bvuge", "bvslt",
    "bvsle", "bvsgt", "bvsge", "bv2nat", "int2bv", "bv2int", "int_to_bv", "ubv_to_int", "sbv_to_int",
    // Strings
    "str.++", "str.len", "str.<", "str.<=", "str.at", "str.substr", "str.prefixof", "str.suffixof", "str.contains",
    "str.indexof", "str.replace", "str.replace_all", "str.replace_re", "str.replace_re_all", "str.is_digit",
    "str.to_code", "str.from_code", "str.to_int", "str.from_int", "str.in_re", "str.to_re", "re.none", "re.all",
    "re.allchar", "re.++", "re.union", "re.inter", "re.*", "re.comp", "re.diff", "re.+", "re.opt", "re.range",
    "re.^", "re.loop", "char",
    // FloatingPoint
    "fp", "fp.abs", "fp.neg", "fp.add", "fp.sub", "fp.mul", "fp.div", "fp.fma", "fp.sqrt", "fp.rem",
    "fp.roundToIntegral", "fp.min", "fp.max", "fp.leq", "fp.lt", "fp.geq", "fp.gt", "fp.eq", "fp.isNormal",
    "fp.isSubnormal", "fp.isZero", "fp.isInfinite", "fp.isNaN", "fp.isNegative", "fp.isPositive", "fp.to_real",
    "to_fp", "to_fp_unsigned", "fp.to_ubv", "fp.to_sbv", "+oo", "-oo", "+zero", "-zero", "NaN", "roundNearestTiesToEven",
    "RNE", "roundNearestTiesToAway", "RNA", "roundTowardPositive", "RTP", "roundTowardNegative", "RTN",
    "roundTowardZero", "RTZ",
    // Datatypes
    "is",
];

/// A bit-vector constant of an indexed identifier: `bv` and digits.
fn bit_vector_constant(text: &str) -> bool {
    text.strip_prefix("bv").is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
}

/// Whether the token is one that no name map has to know: a literal, a
/// keyword, a reserved word, or a theory symbol.
pub fn is_theory(text: &str) -> bool {
    match token(text.as_bytes()) {
        Some(Token::Symbol) => {
            RESERVED.contains(&text) || SORTS.contains(&text) || FUNCTIONS.contains(&text) || bit_vector_constant(text)
        }
        // A quoted symbol is a name, whatever is in it.
        Some(Token::Quoted) => false,
        Some(_) => true,
        None => false,
    }
}

/// Every word of the three lists, for the tests of the name grammar.
pub fn words() -> impl Iterator<Item = &'static str> {
    RESERVED.iter().chain(SORTS).chain(FUNCTIONS).copied()
}
