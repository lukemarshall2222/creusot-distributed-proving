//! The Worker registry and the revocations (R1.3 criterion 9, R1.7 criteria 1
//! and 5): files that come over channels that nobody trusts.
//!
//! - What a parser accepts is the canonical print of what it reads, and no
//!   input is both kinds of file.
//! - No identity is in a registry twice.
//! - The Front_End takes a registry or a revocation only as the operator
//!   signed it: the seeds, and nothing that the fuzzer made of them.

use dp_formats::cluster::{Registry, Revocation, SignedRegistry};
use dp_frontend::accept::Authority;
use ed25519_dalek::SigningKey;

/// The operator signing key.
fn key() -> SigningKey {
    SigningKey::from_bytes(&[5; 32])
}

pub fn run(data: &[u8]) {
    let registry = SignedRegistry::parse(data, crate::LIMIT);
    let revocation = Revocation::parse(data, crate::LIMIT);
    assert!(registry.is_err() || revocation.is_err(), "a registry is read as a revocation");
    let mut authority = Authority::new(Some(key().verifying_key()));
    let signed = || seeds().iter().any(|seed| seed == data);
    if let Ok(signed_registry) = &registry {
        assert_eq!(signed_registry.print(), data, "two prints of one registry");
        let workers = &signed_registry.registry.workers;
        let names: std::collections::BTreeSet<&str> = workers.iter().map(|(name, _)| name.as_str()).collect();
        assert_eq!(names.len(), workers.len(), "an identity is there twice");
        let genuine = signed();
        assert_eq!(authority.signed_registry_arrived(signed_registry), genuine, "a registry that nobody signed");
        assert_eq!(Registry::verify(data, &key().verifying_key(), crate::LIMIT).is_ok(), genuine);
    }
    assert_eq!(authority.version().is_some(), registry.is_ok() && signed());
    if let Ok(revocation) = &revocation {
        assert_eq!(revocation.print(), data, "two prints of one revocation");
        assert_eq!(authority.revocation_arrived(revocation), signed(), "a revocation that nobody signed");
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    let worker = |name: &str, n: u8| (name.to_string(), SigningKey::from_bytes(&[n; 32]).verifying_key().to_bytes());
    let registry = |version, workers| Registry { version, workers }.sign(&key());
    vec![
        registry(1, vec![]),
        registry(12, vec![worker("w1", 1), worker("w2", 2)]),
        Revocation::sign("w1", worker("w1", 1).1, &key()).print(),
    ]
}
