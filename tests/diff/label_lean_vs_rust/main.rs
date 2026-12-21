// Feature: creusot-distributed-proving, Property 1: Proof labels come only from the two routes
// P-ID: P7.1.1, P7.1.5, P5.3.1 (the Rust decision functions are the Lean reference definitions)

//! The decision functions of dp-core against the executable Lean
//! references of `proofs/lean/DP/Trace.lean` (R7.1 criterion 5), on every
//! input: `label` (8 answers, 9 facts), `label_from_checker_output` (12
//! facts), `accept_remote` (8 facts), `classify` and `validate_entry` (3
//! facts, each way to fail the first); and `most_informative` on every
//! list of at most four outcomes.
//!
//! Requests and answers are canonical S-expressions, one per line.
//!
//! `verdict_sound` is proved about the Lean definitions. This test is what
//! ties the Rust functions that run to them.
//!
//! Needs `DP_LEAN_REF`, the path of the `dp-lean-ref` executable
//! (`ci/jobs/lean.sh` builds it). Without it the test passes with a
//! notice; with `DP_REQUIRE_LEAN` it fails.

use std::{
    io::Write,
    process::{Command, Stdio},
};

use dp_core::{
    cache_key::{validate_entry, Validation, ValidationFacts},
    calibration::scale,
    labels::{classify, most_informative, Outcome, ProverAnswer},
    verdict::{
        accept_remote, label, label_from_checker_output, Acceptance, CheckFacts, Context, Hash, Label, RemoteFacts,
        ResultFields, UnpatchedSolver,
    },
};

use dp_formats::sexp::{self, Sexp};

const ANSWERS: [(ProverAnswer, &str); 8] = [
    (ProverAnswer::Valid, "valid"),
    (ProverAnswer::Invalid, "invalid"),
    (ProverAnswer::Timeout, "timeout"),
    (ProverAnswer::OutOfMemory, "out-of-memory"),
    (ProverAnswer::StepLimitExceeded, "step-limit-exceeded"),
    (ProverAnswer::Unknown, "unknown"),
    (ProverAnswer::Failure, "failure"),
    (ProverAnswer::HighFailure, "high-failure"),
];

const OUTCOMES: [Outcome; 8] = [
    Outcome::StandaloneInvalid,
    Outcome::CheckedIncomplete,
    Outcome::Unchecked,
    Outcome::DependentInvalid,
    Outcome::Timeout,
    Outcome::Unknown,
    Outcome::Failed,
    Outcome::Unresolved,
];

/// A request: the name of a definition and its arguments, as one canonical
/// S-expression.
fn request(name: &str, arguments: impl IntoIterator<Item = String>) -> String {
    let items = std::iter::once(Sexp::atom(name)).chain(arguments.into_iter().map(Sexp::atom));
    String::from_utf8(sexp::print(&Sexp::list(items))).unwrap()
}

fn validation_name(v: Validation) -> &'static str {
    match v {
        Validation::Valid => "valid",
        Validation::BinaryMismatch => "binary-mismatch",
        Validation::LimitMismatch => "limit-mismatch",
        Validation::ImportsMismatch => "imports-mismatch",
    }
}

/// Every list of outcomes of the given length.
fn lists(length: u32) -> Vec<Vec<Outcome>> {
    (0..8usize.pow(length)).map(|n| (0..length).map(|i| OUTCOMES[(n / 8usize.pow(i)) % 8]).collect()).collect()
}

fn h(n: u64) -> Hash {
    Hash { w0: n, w1: 0, w2: 0, w3: 0 }
}

fn outcome_name(o: Outcome) -> &'static str {
    match o {
        Outcome::StandaloneInvalid => "standalone-invalid",
        Outcome::CheckedIncomplete => "checked-incomplete",
        Outcome::Unchecked => "unchecked",
        Outcome::DependentInvalid => "dependent-invalid",
        Outcome::Timeout => "timeout",
        Outcome::Unknown => "unknown",
        Outcome::Failed => "failed",
        Outcome::Unresolved => "unresolved",
    }
}

fn label_name(l: Label) -> &'static str {
    match l {
        Label::ProvedStandalone => "proved-standalone",
        Label::Certified => "certified",
        Label::NonProof(o) => outcome_name(o),
    }
}

fn bits(n: u32, count: u32) -> Vec<String> {
    (0..count).map(|i| if n & (1 << i) != 0 { "1" } else { "0" }.to_string()).collect()
}

/// A Result and its context for the nine facts of the Lean `ResultFacts`,
/// in its order: taskHashMatches, oneTask, partition, importMark,
/// importsEmpty, importsHashEmpty, unpatched, binaryMismatch, certifyAll.
fn result(answer: ProverAnswer, n: u32) -> (ResultFields, Context) {
    let bit = |i: u32| n & (1 << i) != 0;
    let fields = ResultFields {
        answer,
        task_hash: h(if bit(0) { 7 } else { 8 }),
        partition: bit(2),
        imports: u64::from(!bit(4)),
        imports_hash: h(if bit(5) { 0 } else { 5 }),
        prover: 1,
        version: 1,
        binary_hash: h(if bit(6) { 1 } else { 9 }),
    };
    let ctx = Context {
        certify_all: bit(8),
        import_mark: bit(3),
        local_task_hash: h(7),
        task_count: if bit(1) { 1 } else { 2 },
        empty_imports_hash: h(0),
        local_binary_mismatch: bit(7),
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }],
    };
    (fields, ctx)
}

#[test]
fn the_rust_functions_are_the_lean_references() {
    let Some(reference) = std::env::var_os("DP_LEAN_REF") else {
        assert!(std::env::var_os("DP_REQUIRE_LEAN").is_none(), "DP_LEAN_REF is not set");
        eprintln!("DP_LEAN_REF is not set: the comparison with the Lean references is skipped");
        return;
    };
    // Every request, with what the Rust function answers.
    let mut requests: Vec<(String, String)> = Vec::new();
    for (answer, name) in ANSWERS {
        for n in 0..(1 << 9) {
            let (fields, ctx) = result(answer, n);
            let arguments = std::iter::once(name.to_string()).chain(bits(n, 9));
            requests.push((request("label", arguments), label_name(label(fields, &ctx)).to_string()));
        }
        for dependent in [false, true] {
            let rust = classify(answer, dependent).map_or("proof", outcome_name);
            let arguments = [name.to_string(), u8::from(dependent).to_string()];
            requests.push((request("classify", arguments), rust.to_string()));
        }
    }
    for n in 0..(1 << 12) {
        let bit = |i: u32| n & (1 << i) != 0;
        let facts = CheckFacts {
            produced: bit(0),
            checker_pinned: bit(1),
            signature_pinned: bit(2),
            bound_to_local_print: bit(3),
            accepted: bit(4),
            complete: bit(5),
            stored: bit(6),
            options_listed: bit(8),
            assumptions_asserted: bit(9),
            in_fragment: bit(10),
            no_hole: bit(11),
        };
        // The last fact: the outcome came by the deadline.
        let at = if bit(7) { 5 } else { 6 };
        let label = label_from_checker_output(facts, at, 5);
        requests.push((request("checker", bits(n, 12)), label_name(label).to_string()));
    }
    for n in 0..(1 << 8) {
        let bit = |i: u32| n & (1 << i) != 0;
        let facts = RemoteFacts {
            signature_valid: bit(0),
            registered: bit(1),
            revoked: bit(2),
            submitted: bit(3),
            limits_consistent: bit(4),
            imports_consistent: bit(5),
        };
        // Facts 7 and 8: the Task_Hash matches, and the print is one task.
        let (fields, ctx) = result(ProverAnswer::Valid, u32::from(bit(6)) | u32::from(bit(7)) << 1 | 0b0_0111_0000);
        let rust = if accept_remote(fields, &ctx, facts) == Acceptance::Accepted { "accept" } else { "discard" };
        requests.push((request("accept", bits(n, 8)), rust.to_string()));
    }
    // `most_informative`: the empty list and every list of one to four
    // outcomes, so every order of every choice of up to four.
    for length in 0..=4 {
        for list in lists(length) {
            let arguments = list.iter().map(|o| outcome_name(*o).to_string());
            requests.push((request("most-informative", arguments), outcome_name(most_informative(&list)).to_string()));
        }
    }
    // `validate_entry`: the three facts of the Lean `CacheFacts` (listed,
    // limitConsistent, importsConsistent), and for an entry that is not
    // listed each field that can differ from the Lock_File's.
    let pins = vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: h(1) }];
    for n in 0..(1 << 3) {
        let bit = |i: u32| n & (1 << i) != 0;
        let solvers: &[(u64, u64, u64)] = if bit(0) { &[(1, 1, 1)] } else { &[(2, 1, 1), (1, 2, 1), (1, 1, 9)] };
        for (prover, version, binary) in solvers {
            let (micros, velocity) = (3_000_000, 1_500_000);
            let facts = ValidationFacts {
                prover: *prover,
                version: *version,
                binary_hash: h(*binary),
                velocity,
                local_micros: scale(micros, velocity) + u64::from(!bit(1)),
                micros,
                imports: 0,
                imports_hash: h(4),
                recomputed_imports_hash: h(if bit(2) { 4 } else { 5 }),
                local: false,
            };
            requests.push((request("validate", bits(n, 3)), validation_name(validate_entry(&facts, &pins)).to_string()));
        }
    }
    assert_eq!(requests.len(), 8 * 512 + 16 + 4096 + 256 + (1 + 8 + 64 + 512 + 4096) + (4 + 4 * 3));
    // What the reference does not read is an error, not a guess.
    for unread in ["(5:label)", "5:label", "(8:validate1:11:11:2)", "(16:most-informative5:other)", "(05:label)", ""] {
        requests.push((unread.to_string(), "error".to_string()));
    }

    let mut child = Command::new(&reference).stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().expect("dp-lean-ref starts");
    let input: String = requests.iter().map(|(request, _)| format!("{request}\n")).collect();
    let mut stdin = child.stdin.take().unwrap();
    let writer = std::thread::spawn(move || stdin.write_all(input.as_bytes()).unwrap());
    let out = child.wait_with_output().unwrap();
    writer.join().unwrap();
    assert!(out.status.success());
    // Each answer is one canonical S-expression: an atom.
    let answers: Vec<String> = out
        .stdout
        .split(|b| *b == b'\n')
        .filter(|line| !line.is_empty())
        .map(|line| {
            let answer = sexp::parse(line, 1 << 10).expect("an answer is a canonical S-expression");
            answer.as_str().expect("an answer is an atom").to_string()
        })
        .collect();
    assert_eq!(answers.len(), requests.len(), "one answer per request");
    let (mut proofs, mut valid) = (0, 0);
    for ((request, rust), lean) in requests.iter().zip(&answers) {
        assert_eq!(rust, lean, "{request}: Rust {rust}, Lean {lean}");
        proofs += usize::from(lean == "proved-standalone" || lean == "certified");
        valid += usize::from(request.starts_with("(8:validate") && lean == "valid");
    }
    // Exactly one input of each route gives a proof label, and one entry
    // is valid.
    assert_eq!(proofs, 2);
    assert_eq!(valid, 1);
}
