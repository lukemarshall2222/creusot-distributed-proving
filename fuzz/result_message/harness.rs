//! The Result message (R1.3 criterion 8): what a Worker signed, and the
//! Coordinator passed on. The other messages have a target of their own
//! (`protocol_message`).
//!
//! - The S-expression parser is strict: what it accepts is exactly the
//!   canonical print of the value.
//! - A message that decodes encodes to the value that it was decoded
//!   from, and decodes again to itself: no two byte strings are the same
//!   message.
//! - A Result that the fuzzer made does not verify under a Worker's key,
//!   and the Front_End does not accept it. Signed by the Worker, it is
//!   accepted only if it is bound to the local print and the submitted Job
//!   (R1.3 criteria 1 to 7).

use dp_core::{
    calibration::limits_match,
    labels::ProverAnswer,
    verdict::{self, accept_remote, Acceptance, Context, RemoteFacts},
};
use dp_formats::{
    cluster::{Message, Registry, ResultFields, SignedResult},
    hash::{imports_hash, Hash},
    sexp,
};
use dp_frontend::accept::{core_hash, result_facts, Authority};
use ed25519_dalek::SigningKey;

/// The key of the operator and of the Worker `w1`.
fn key() -> SigningKey {
    SigningKey::from_bytes(&[5; 32])
}

const MICROS: u64 = 5_000_000;

/// What the Front_End makes of the Result, as `session.rs` asks.
fn accept(signed: &SignedResult) -> (Acceptance, RemoteFacts) {
    // The same for every input, and a signature takes time.
    static AUTHORITY: std::sync::OnceLock<Authority> = std::sync::OnceLock::new();
    let authority = AUTHORITY.get_or_init(|| {
        let mut authority = Authority::new(Some(key().verifying_key()));
        let workers = [("w1".to_string(), key().verifying_key().to_bytes())].into_iter().collect();
        authority.registry_arrived(&Registry { version: 1, workers }.sign(&key()));
        authority
    });
    let f = &signed.fields;
    let submitted = f.job_id == "s1/7/0" && f.prover == "z3@4.13" && f.seed == Some(3);
    let facts = RemoteFacts {
        limits_consistent: limits_match(MICROS, f.reference_micros, f.velocity, f.local_micros),
        ..result_facts(signed, authority, submitted)
    };
    let fields = verdict::ResultFields {
        answer: ProverAnswer::Valid,
        task_hash: core_hash(f.task_hash),
        partition: false,
        imports: 0,
        imports_hash: core_hash(f.imports_hash),
        prover: 1,
        version: 1,
        binary_hash: core_hash(f.binary_hash),
    };
    let ctx = Context {
        certify_all: false,
        import_mark: false,
        local_task_hash: core_hash(Hash([1; 32])),
        task_count: 1,
        empty_imports_hash: core_hash(imports_hash(&[])),
        local_binary_mismatch: false,
        unpatched: Vec::new(),
    };
    (accept_remote(fields, &ctx, facts), facts)
}

pub fn run(data: &[u8]) {
    let Ok(value) = sexp::parse(data, crate::LIMIT) else { return };
    assert_eq!(sexp::print(&value), data, "the parser accepted a print that is not canonical");
    let Ok(message) = Message::decode(&value) else { return };
    let encoded = message.encode();
    assert_eq!(encoded, value, "two encodings of one message");
    assert_eq!(Message::decode(&encoded).as_ref(), Ok(&message));
    if let Message::Result(signed) = &message {
        // The seeds are signed with this key; any change of a signed field
        // must end that.
        let seed = seeds().iter().any(|s| s == data);
        assert!(seed || !signed.verifies(&key().verifying_key()), "a changed Result verifies");
        let (got, facts) = accept(signed);
        assert_eq!(got == Acceptance::Accepted, seed, "{got:?}");
        assert_eq!(verdict::ends_job(facts), seed, "a Result that nobody signed ends a Job");

        // A registered Worker that signs whatever it likes.
        let f = &signed.fields;
        let limits = f.velocity > 0
            && f.reference_micros == MICROS
            && u128::from(f.local_micros)
                == (u128::from(MICROS) * u128::from(f.velocity) / 1_000_000).min(u128::from(u64::MAX));
        let bound = f.worker == "w1"
            && (f.job_id.as_str(), f.prover.as_str(), f.seed) == ("s1/7/0", "z3@4.13", Some(3))
            && f.task_hash == Hash([1; 32])
            && f.imports_hash == imports_hash(&[])
            && limits;
        let (got, _) = accept(&SignedResult::sign(f.clone(), &key()));
        assert_eq!(got == Acceptance::Accepted, bound, "{got:?}");
    }
}

fn result() -> SignedResult {
    let fields = ResultFields { partition: None,
        result_id: Hash([3; 32]),
        job_id: "s1/7/0".into(),
        goal: "a.mlw/T/g".into(),
        task_hash: Hash([1; 32]),
        prover: "z3@4.13".into(),
        seed: Some(3),
        config: Default::default(),
        binary_hash: Hash([2; 32]),
        worker: "w1".into(),
        status: Some(0),
        timed_out: false,
        output: b"unsat\n".to_vec(),
        elapsed_micros: 1234,
        calibration_id: Hash([4; 32]),
        velocity: 1_000_000,
        reference_micros: MICROS,
        local_micros: MICROS,
        imports: Vec::new(),
        imports_hash: imports_hash(&[]),
    };
    SignedResult::sign(fields, &key())
}

pub fn seeds() -> Vec<Vec<u8>> {
    vec![sexp::print(&Message::Result(result()).encode())]
}
