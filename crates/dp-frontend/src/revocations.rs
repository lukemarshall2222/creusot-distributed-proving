//! The revocations that a project has seen (R1.7 criterion 6), kept in
//! `.dp-cache/revocations` so that a later Session refuses the Results of a
//! revoked credential without hearing of the revocation again: from the
//! Result_Cache, and from a Coordinator that has forgotten it.
//!
//! The file is not trusted. Each entry is a revocation as the operator
//! signed it, and only entries whose signature verifies under the operator's key of
//! the current Session count. Removing the file loses revocations, as
//! removing the registry would; it cannot add one.

use std::{io, path::Path};

use dp_formats::{
    cluster::{Revocation, SignedRegistry},
    sexp::{self, Sexp},
};
use dp_shell::env::Env;

fn file(dir: &Path) -> std::path::PathBuf {
    dir.join(".dp-cache").join("revocations")
}

fn read(env: &mut impl Env, dir: &Path) -> Vec<Revocation> {
    let Ok(bytes) = env.read_file(&file(dir)) else { return Vec::new() };
    let Ok(parsed) = sexp::parse(&bytes, dp_formats::limits::LOCAL_STATE) else { return Vec::new() };
    let Some([tag, entries @ ..]) = parsed.as_list() else { return Vec::new() };
    if tag.as_str() != Some("revocations") {
        return Vec::new();
    }
    entries.iter().filter_map(|e| Revocation::decode(e.as_list()?).ok()).collect()
}

/// The stored revocations. Which of them count, `accept::Authority` says.
pub fn load(env: &mut impl Env, dir: &Path) -> Vec<Revocation> {
    read(env, dir)
}

/// Adds a revocation to the file.
pub fn add(env: &mut impl Env, dir: &Path, revocation: &Revocation) -> io::Result<()> {
    let mut entries = read(env, dir);
    if entries.contains(revocation) {
        return Ok(());
    }
    entries.push(revocation.clone());
    let list = std::iter::once(Sexp::atom("revocations")).chain(entries.iter().map(|c| Sexp::List(c.encode())));
    env.write_file(&file(dir), &sexp::print(&Sexp::List(list.collect())))
}

fn registry_file(dir: &Path) -> std::path::PathBuf {
    dir.join(".dp-cache").join("registry")
}

/// The newest Worker registry that a Session of the project got from a
/// Coordinator, as the operator signed it (R1.7 criterion 6). It counts as
/// any other one does: with the signature, and if it is the newest.
pub fn load_registry(env: &mut impl Env, dir: &Path) -> Option<SignedRegistry> {
    SignedRegistry::parse(&env.read_file(&registry_file(dir)).ok()?, dp_formats::limits::WORKER_REGISTRY).ok()
}

pub fn keep_registry(env: &mut impl Env, dir: &Path, registry: &SignedRegistry) -> io::Result<()> {
    env.write_file(&registry_file(dir), &registry.print())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::accept::Authority;
    use ed25519_dalek::{SigningKey, VerifyingKey};

    /// The Workers that the stored revocations revoke under this operator.
    fn revoked(env: &mut impl Env, dir: &Path, operator: &VerifyingKey) -> Vec<String> {
        let mut authority = Authority::new(Some(*operator));
        for revocation in load(env, dir) {
            authority.revocation_arrived(&revocation);
        }
        authority.revoked().iter().map(|(worker, _)| worker.clone()).collect()
    }

    // P-ID: P1.7.6
    #[test]
    fn stored_revocations_count_only_with_the_operators_signature() {
        let dir = std::env::temp_dir().join(format!("dp-revocations-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let operator = SigningKey::from_bytes(&[1; 32]);
        let stranger = SigningKey::from_bytes(&[2; 32]);
        let env = &mut dp_shell::env::OsEnv::new("dp-revocations-test").unwrap();
        assert!(revoked(env, &dir, &operator.verifying_key()).is_empty());
        add(env, &dir, &Revocation::sign("w1", [7; 32], &operator)).unwrap();
        add(env, &dir, &Revocation::sign("w2", [8; 32], &stranger)).unwrap();
        add(env, &dir, &Revocation::sign("w1", [7; 32], &operator)).unwrap();
        assert_eq!(revoked(env, &dir, &operator.verifying_key()), vec!["w1".to_string()]);
        // under another operator key nothing of it counts
        assert_eq!(revoked(env, &dir, &stranger.verifying_key()), vec!["w2".to_string()]);
        // a damaged file adds nothing
        std::fs::write(file(&dir), b"(11:revocations").unwrap();
        assert!(revoked(env, &dir, &operator.verifying_key()).is_empty());
        std::fs::remove_dir_all(dir).unwrap();
    }
}
