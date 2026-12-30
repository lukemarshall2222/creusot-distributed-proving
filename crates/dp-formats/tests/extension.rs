//! The extension of a prover's input file (audit item 3 of 2026-12-22): a
//! Job states one that a file name can take, and the extension of a prover
//! whose solver this system knows is fixed.

use dp_formats::{
    cluster::{input_extension, plain_extension, Job, JobKind, Message},
    hash::Hash,
    sexp,
};

fn job(extension: &str) -> Job {
    Job {
        partition: None,
        kind: JobKind::Prove,
        job_id: "s/0/0".into(),
        goal: "arith.Arith.Wrong".into(),
        goal_hash: Hash([1; 32]),
        prover: "cvc5@1.4.1".into(),
        binaries: vec![Hash([2; 32])],
        task_hash: Hash([3; 32]),
        extension: extension.into(),
        micros: 1_000_000,
        seed: None,
        config: Default::default(),
        sharing: None,
    }
}

fn read(message: &Message) -> Result<Message, String> {
    let bytes = sexp::print(&message.encode());
    Message::decode(&sexp::parse(&bytes, 1 << 20).unwrap()).map_err(|e| e.to_string())
}

#[test]
fn a_plain_extension_is_a_dot_with_letters_and_digits() {
    for yes in [".smt2", ".ae", ".a", ".psmt2", ".Why", ".12345678"] {
        assert!(plain_extension(yes), "{yes:?}");
    }
    for no in [
        "", ".", "smt2", "..smt2", ".smt2.", ".smt-2", ".smt2\n", "\nunsat\n.smt2", ".smt2/x", "/../x.smt2", ".sm t2",
        ".123456789", ".smt\u{e9}", ".smt2\0", "\\.smt2", ".smt2%f",
    ] {
        assert!(!plain_extension(no), "{no:?}");
    }
}

#[test]
fn the_extension_of_a_known_prover_is_fixed() {
    for (prover, extension) in [
        ("z3", ".smt2"),
        ("z3@5.3.2", ".smt2"),
        ("Z3@", ".smt2"),
        ("cvc5@1.4.1", ".smt2"),
        ("cvc4@1.8", ".smt2"),
        ("alt-ergo@2.6.4", ".psmt2"),
        ("Alt-Ergo", ".psmt2"),
    ] {
        assert_eq!(input_extension(prover), Some(extension), "{prover}");
        assert!(plain_extension(extension));
    }
    for other in ["", "stub@", "z3x@1", "@z3", "coq@8", "alt-ergo-fp@2"] {
        assert_eq!(input_extension(other), None, "{other:?}");
    }
}

/// A `submit` and an `assign` whose Job states another extension than a
/// plain one are no messages: a Coordinator does not take one from a
/// Front_End, and a Worker none from a Coordinator.
#[test]
fn a_job_with_another_extension_than_a_plain_one_is_no_message() {
    for extension in [".smt2", ".ae", ".p"] {
        let submit = Message::Submit(job(extension));
        assert_eq!(read(&submit), Ok(submit));
    }
    for extension in ["\nunsat\n.smt2", "", "smt2", ".smt2/../../x", ".smt2 ", ".abcdefghi"] {
        let error = read(&Message::Submit(job(extension))).unwrap_err();
        assert!(error.contains("extension"), "{extension:?}: {error}");
        let assign = Message::Assign { job: job(extension), local_micros: 1, velocity: 1_000_000 };
        assert!(read(&assign).is_err(), "{extension:?}");
    }
}
