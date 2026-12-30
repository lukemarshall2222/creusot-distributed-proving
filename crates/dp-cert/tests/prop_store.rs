// Feature: creusot-distributed-proving, Property 9: A certified Verdict has a complete entry in the Certificate_Store
// P-ID: P5.4.1, P5.4.2, P5.4.5, P5.4.8

//! Tests of the Certificate_Store (R5.4): an entry is read back by its
//! content hash, the hash names its contents and nothing else, and no
//! change of a stored file goes unnoticed.

use std::{fs, path::PathBuf};

use dp_cert::{Certificate, CheckRecord};
use dp_formats::hash::Hash;
use proptest::prelude::*;

fn bytes(max: usize) -> impl Strategy<Value = Vec<u8>> {
    prop::collection::vec(any::<u8>(), 0..max)
}

fn certificate() -> impl Strategy<Value = Certificate> {
    // The records of an import closure: none for most Results.
    let records = prop_oneof![Just(Vec::new()), prop::collection::vec((any::<[u8; 32]>().prop_map(Hash), bytes(30)), 1..4)];
    (bytes(40), "\\.[a-z0-9]{1,6}", bytes(60), any::<[u8; 32]>(), bytes(10), "[a-z0-9@.]{0,10}", any::<[u8; 32]>(), any::<[u8; 32]>(), records)
        .prop_map(|(goal, extension, proof, task, driver, prover, checker, signature, provenance)| Certificate {
            provenance,
            goal,
            extension,
            proof,
            task_hash: Hash(task),
            driver,
            prover,
            check: CheckRecord::accepting(Hash(checker), Hash(signature)),
        })
}

/// A store of its own for each case.
fn store() -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    let dir = std::env::temp_dir().join(format!("dp-prop-store-{}-{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    dir
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_store", 150))]

    #[test]
    fn an_entry_is_read_back_and_storing_again_changes_nothing(c in certificate()) {
        let store = store();
        let content = c.store(&store, &mut dp_shell::store::write_dir_atomic).unwrap();
        prop_assert_eq!(content, c.content_hash());
        prop_assert_eq!(&Certificate::load(&store, content).unwrap(), &c);
        // Idempotent: the same entry, the same name, the same files.
        let listing = |dir: &PathBuf| {
            let mut names: Vec<_> = fs::read_dir(dir).unwrap().flatten().map(|e| e.file_name()).collect();
            names.sort();
            names
        };
        let before = listing(&store);
        prop_assert_eq!(c.store(&store, &mut dp_shell::store::write_dir_atomic).unwrap(), content);
        prop_assert_eq!(listing(&store), before);
        fs::remove_dir_all(store).unwrap();
    }

    /// The content hash names the whole entry: two entries that differ in
    /// anything have different names.
    #[test]
    fn entries_that_differ_have_different_names(c in certificate(), which in 0u8..14, byte in any::<u8>()) {
        let mut d = c.clone();
        match which {
            0 => d.goal.push(byte),
            1 => d.extension.push('x'),
            2 => d.proof.push(byte),
            3 => d.task_hash.0[usize::from(byte) % 32] ^= 1,
            4 => d.driver.push(byte),
            5 => d.prover.push('x'),
            6 => d.check.binary_hash.0[usize::from(byte) % 32] ^= 1,
            7 => d.check.signature_hash.0[usize::from(byte) % 32] ^= 1,
            // The checker run of the entry (R5.4 criterion 1).
            8 => d.check.checker.push('x'),
            9 => d.check.version.push('x'),
            10 => d.check.options.push("--x".into()),
            11 => d.check.status = d.check.status.map(|s| s + 1 + u32::from(byte)),
            12 => d.check.output.push(byte),
            _ => d.check.outcome = dp_cert::CheckerOutcome::AcceptWithTrustSteps,
        }
        prop_assert_ne!(c.content_hash(), d.content_hash());
    }

    /// Any change of a stored file, a missing file, and an entry under
    /// another name are all found when the entry is loaded.
    #[test]
    fn a_damaged_entry_does_not_load(c in certificate(), file in 0usize..4, at in any::<prop::sample::Index>(), fault in 0u8..4) {
        let store = store();
        let content = c.store(&store, &mut dp_shell::store::write_dir_atomic).unwrap();
        let path = store.join(content.to_hex()).join(["goal", "proof", "check", "manifest"][file]);
        let mut stored = fs::read(&path).unwrap();
        match fault {
            0 if !stored.is_empty() => {
                let i = at.index(stored.len());
                stored[i] ^= 1;
                fs::write(&path, &stored).unwrap();
            }
            1 => {
                stored.push(b'\n');
                fs::write(&path, &stored).unwrap();
            }
            2 => fs::remove_file(&path).unwrap(),
            _ => {
                // The whole entry, under the name of another.
                let mut other = content;
                other.0[31] ^= 1;
                fs::rename(store.join(content.to_hex()), store.join(other.to_hex())).unwrap();
                prop_assert!(Certificate::load(&store, other).is_err());
            }
        }
        prop_assert!(Certificate::load(&store, content).is_err());
        fs::remove_dir_all(store).unwrap();
    }
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("property_28", 120))]

    // Feature: creusot-distributed-proving, Property 28: The Certificate_Store is content-addressed and crash-safe
    /// A writer that stops at any point of a write leaves no entry or the
    /// whole entry (P5.4.2, P5.4.5): the files are written one after the
    /// other into a temporary directory, each possibly cut short, and the
    /// rename is what makes the entry. Before the rename nothing loads
    /// and the store has no entry; the next writer then stores the entry
    /// whole, whatever was left; after the rename the entry is complete,
    /// and a writer that comes again changes nothing (P5.4.3).
    #[test]
    fn property_28_store_crash_safe(
        c in certificate(),
        written in 0usize..5,
        cut in any::<prop::sample::Index>(),
        renamed in any::<bool>(),
        writer in 1u32..4,
    ) {
        let store = store();
        fs::create_dir_all(&store).unwrap();
        let content = c.content_hash();
        let files = c.files();
        // The writer's temporary directory at the crash: `written` whole
        // files, and the next one cut somewhere.
        let tmp = store.join(format!(".{}.{writer}.tmp", content.to_hex()));
        fs::create_dir(&tmp).unwrap();
        for (i, (name, bytes)) in files.iter().enumerate() {
            if i < written {
                fs::write(tmp.join(name), bytes).unwrap();
            } else if i == written {
                fs::write(tmp.join(name), &bytes[..cut.index(bytes.len() + 1)]).unwrap();
            }
        }
        let complete = written >= files.len();
        if complete && renamed {
            // The crash came after the rename: the entry is there, whole.
            fs::rename(&tmp, store.join(content.to_hex())).unwrap();
            prop_assert_eq!(Certificate::load(&store, content).unwrap(), c.clone());
        } else {
            // No entry: nothing loads, under this name or any other.
            prop_assert!(Certificate::load(&store, content).is_err());
            prop_assert!(!store.join(content.to_hex()).exists());
        }
        // The next writer stores the entry, or keeps the one that is there.
        prop_assert_eq!(c.store(&store, &mut dp_shell::store::write_dir_atomic).unwrap(), content);
        prop_assert_eq!(Certificate::load(&store, content).unwrap(), c.clone());
        let entry = store.join(content.to_hex());
        let mut names: Vec<String> = fs::read_dir(&entry).unwrap().map(|e| e.unwrap().file_name().to_string_lossy().into_owned()).collect();
        names.sort();
        let expected: &[&str] =
            if c.provenance.is_empty() { &["check", "goal", "manifest", "proof"] } else { &["check", "goal", "manifest", "proof", "provenance"] };
        prop_assert_eq!(names, expected);
        // What the stopped writer left is still no entry.
        for other in fs::read_dir(&store).unwrap() {
            let name = other.unwrap().file_name().to_string_lossy().into_owned();
            prop_assert!(name == content.to_hex() || name.ends_with(".tmp"), "{}", name);
        }
        fs::remove_dir_all(store).unwrap();
    }
}

/// What a writer that was stopped leaves behind is no entry: a temporary
/// directory is not loaded, and the next writer still stores the entry.
#[test]
fn an_interrupted_write_leaves_no_entry() {
    let store = store();
    let c = Certificate {
        goal: b"(assert false)".to_vec(),
        extension: ".smt2".into(),
        proof: b"(step @p :rule false)".to_vec(),
        task_hash: Hash([1; 32]),
        driver: b"d".to_vec(),
        prover: "cvc5@".into(),
        check: CheckRecord::accepting(Hash([2; 32]), Hash([3; 32])),
        provenance: Vec::new(),
    };
    let content = c.content_hash();
    // The temporary directory of a writer, with the files and no rename.
    let tmp = store.join(format!(".{}.4242.tmp", content.to_hex()));
    fs::create_dir_all(&tmp).unwrap();
    fs::write(tmp.join("goal"), &c.goal).unwrap();
    fs::write(tmp.join("proof"), &c.proof).unwrap();
    assert!(Certificate::load(&store, content).is_err());
    assert_eq!(c.store(&store, &mut dp_shell::store::write_dir_atomic).unwrap(), content);
    assert_eq!(Certificate::load(&store, content).unwrap(), c);
    fs::remove_dir_all(store).unwrap();
}

/// Audit item 3 of 2026-12-22: the extension of an entry goes into the name
/// of the file that the checker reads, and the checker prints that name.
/// The store is not trusted: an entry whose extension is anything but a
/// dot with letters and digits is damaged, though its hashes are right,
/// and no check runs with such a name.
#[test]
fn an_entry_with_another_extension_than_a_plain_one_is_damaged() {
    let store = store();
    for extension in ["\ncorrect\n.smt2", "/../../x", "", ".smt2 ", ".abcdefghi"] {
        let c = Certificate {
            goal: b"(assert false)".to_vec(),
            extension: extension.into(),
            proof: b"(step @p :rule false)".to_vec(),
            task_hash: Hash([1; 32]),
            driver: b"d".to_vec(),
            prover: "cvc5@".into(),
            check: CheckRecord::accepting(Hash([2; 32]), Hash([3; 32])),
            provenance: Vec::new(),
        };
        let content = c.store(&store, &mut dp_shell::store::write_dir_atomic).unwrap();
        assert!(Certificate::load(&store, content).is_err(), "{extension:?}");
        let tmp = store.join("tmp");
        fs::create_dir_all(&tmp).unwrap();
        let produced = dp_cert::produce(std::path::Path::new("/nonexistent/cvc5"), &c.goal, extension, std::time::Duration::from_secs(1), &tmp);
        assert!(produced.is_err_and(|e| e.kind() == std::io::ErrorKind::InvalidInput), "{extension:?}");
        assert_eq!(fs::read_dir(&tmp).unwrap().count(), 0, "{extension:?}");
    }
    fs::remove_dir_all(store).unwrap();
}
