//! The Worker registry and the revocations, as the operator signs them with
//! the operator signing key (R1.3 criteria 9 and 11, R1.7 criteria 1 and 5;
//! design decision D-9). The grammar is `docs/formats/worker-registry.abnf`.
//!
//! The key that signs them is offline. The files that it signed can be sent
//! over any channel: whoever receives one checks the signature. Each kind
//! has its own domain tag, so a signature of one is not one of the other.

use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

use crate::{
    cluster::{a, err, err_at, items, key_bytes, located, n, number, signature, text, DecodeError},
    sexp::{self, Fault, Sexp},
};

const SIG_REGISTRY: &str = "dp/sig/registry/v1";
const SIG_REVOCATION: &str = "dp/sig/revocation/v1";

/// The registered Worker identities with their verification keys. Of two
/// registries the one with the higher version holds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Registry {
    pub version: u64,
    /// No identity is there twice.
    pub workers: Vec<(String, [u8; 32])>,
}

impl Registry {
    fn encode(&self) -> Sexp {
        Sexp::list([
            n(self.version),
            Sexp::list(self.workers.iter().map(|(id, key)| Sexp::list([a(id), Sexp::atom(key)]))),
        ])
    }

    fn decode(s: &Sexp) -> Result<Registry, DecodeError> {
        let [version, entries] = items(s)? else { return err_at(s, "registry") };
        let mut workers: Vec<(String, [u8; 32])> = Vec::new();
        let mut names = std::collections::BTreeSet::new();
        for entry in items(entries)? {
            let [id, key] = items(entry)? else { return err_at(entry, "registry entry") };
            let id = text(id)?;
            // Two keys for one identity: which one holds would depend on
            // the reader.
            if !names.insert(id.clone()) {
                return err_at(entry, "a Worker identity that is there twice");
            }
            workers.push((id, key_bytes(key)?));
        }
        Ok(Registry { version: number(version)?, workers })
    }

    fn signed_bytes(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([a(SIG_REGISTRY), self.encode()]))
    }

    /// The registry file: the registry and the operator's signature.
    pub fn sign(&self, operator: &SigningKey) -> Vec<u8> {
        self.signed(operator).print()
    }

    pub fn signed(&self, operator: &SigningKey) -> SignedRegistry {
        SignedRegistry { registry: self.clone(), tag: operator.sign(&self.signed_bytes()).to_bytes() }
    }

    /// Reads a registry file and accepts it only with a valid signature of
    /// the operator signing key.
    pub fn verify(file: &[u8], operator: &VerifyingKey, limit: usize) -> Result<Registry, DecodeError> {
        let s = sexp::parse(file, limit).map_err(|e| DecodeError(e.into()))?;
        let signed = SignedRegistry::of_file(&s)?;
        if signed.verifies(operator) {
            return Ok(signed.registry);
        }
        let tag = s.as_list().and_then(|l| l.get(2)).unwrap_or(&s);
        located(&s, Err(DecodeError(Fault::at(tag, "the registry is not signed by the operator key"))))
    }

    /// The registered verification key of a Worker, as bytes.
    pub fn credential(&self, worker: &str) -> Option<[u8; 32]> {
        self.workers.iter().find(|(id, _)| id == worker).map(|(_, key)| *key)
    }

    /// The verification key of a registered Worker.
    pub fn key(&self, worker: &str) -> Option<VerifyingKey> {
        VerifyingKey::from_bytes(&self.credential(worker)?).ok()
    }
}

/// A registry with a signature that nobody has checked yet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedRegistry {
    pub registry: Registry,
    pub tag: [u8; 64],
}

impl SignedRegistry {
    pub fn verifies(&self, operator: &VerifyingKey) -> bool {
        operator.verify_strict(&self.registry.signed_bytes(), &Signature::from_bytes(&self.tag)).is_ok()
    }

    /// Its fields in a message of the dp protocol and in a file.
    pub fn encode(&self) -> Vec<Sexp> {
        vec![self.registry.encode(), Sexp::atom(self.tag)]
    }

    pub fn decode(fields: &[Sexp]) -> Result<SignedRegistry, DecodeError> {
        let [registry, tag] = fields else { return err("signed registry") };
        Ok(SignedRegistry { registry: Registry::decode(registry)?, tag: signature(tag)? })
    }

    pub fn print(&self) -> Vec<u8> {
        sexp::print(&Sexp::List(std::iter::once(a("signed-registry")).chain(self.encode()).collect()))
    }

    fn of_file(s: &Sexp) -> Result<SignedRegistry, DecodeError> {
        located(s, of_file(s, "signed-registry", SignedRegistry::decode))
    }

    /// Reads a registry file. The signature is the caller's to check.
    pub fn parse(file: &[u8], limit: usize) -> Result<SignedRegistry, DecodeError> {
        SignedRegistry::of_file(&sexp::parse(file, limit).map_err(|e| DecodeError(e.into()))?)
    }
}

fn of_file<T>(s: &Sexp, name: &str, decode: impl Fn(&[Sexp]) -> Result<T, DecodeError>) -> Result<T, DecodeError> {
    match items(s)? {
        [tag, fields @ ..] if tag.as_str() == Some(name) => decode(fields),
        _ => err_at(s, name),
    }
}

/// The revocation of a Worker's credential (R1.7 criterion 5): of the
/// verification key that the identity had. It holds for ever; an identity
/// that gets a new key in a later registry has another credential.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Revocation {
    pub worker: String,
    pub key: [u8; 32],
    pub tag: [u8; 64],
}

impl Revocation {
    fn body(&self) -> Sexp {
        Sexp::list([a(&self.worker), Sexp::atom(self.key)])
    }

    fn signed_bytes(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([a(SIG_REVOCATION), self.body()]))
    }

    pub fn sign(worker: &str, key: [u8; 32], operator: &SigningKey) -> Revocation {
        let mut revocation = Revocation { worker: worker.to_string(), key, tag: [0; 64] };
        revocation.tag = operator.sign(&revocation.signed_bytes()).to_bytes();
        revocation
    }

    /// It carries a signature of the operator signing key.
    pub fn verifies(&self, operator: &VerifyingKey) -> bool {
        operator.verify_strict(&self.signed_bytes(), &Signature::from_bytes(&self.tag)).is_ok()
    }

    /// Its fields in a message of the dp protocol and in a file.
    pub fn encode(&self) -> Vec<Sexp> {
        vec![self.body(), Sexp::atom(self.tag)]
    }

    pub fn decode(fields: &[Sexp]) -> Result<Revocation, DecodeError> {
        let [body, tag] = fields else { return err("signed revocation") };
        let [worker, key] = items(body)? else { return err_at(body, "revocation") };
        Ok(Revocation { worker: text(worker)?, key: key_bytes(key)?, tag: signature(tag)? })
    }

    pub fn print(&self) -> Vec<u8> {
        sexp::print(&Sexp::List(std::iter::once(a("signed-revocation")).chain(self.encode()).collect()))
    }

    /// Reads a revocation file. The signature is the caller's to check.
    pub fn parse(file: &[u8], limit: usize) -> Result<Revocation, DecodeError> {
        let s = sexp::parse(file, limit).map_err(|e| DecodeError(e.into()))?;
        located(&s, of_file(&s, "signed-revocation", Revocation::decode))
    }
}
