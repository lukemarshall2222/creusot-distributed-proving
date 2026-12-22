//! The Result_Cache directory `.dp-cache/` (R7.5; design C15).
//!
//! An entry is a file named by its Cache_Key, the hash of the lookup
//! fields of a run. The directory is not trusted to hold what its names
//! say: a file is an entry for a lookup only if it decodes and its stored
//! lookup fields are those of the lookup (criterion 5). Whether the entry
//! may answer in this Session, and with which label, dp-core decides
//! (`validate_entry`, `cache_label`) from facts that the Session computes.

use std::{
    io,
    path::{Path, PathBuf},
};

use dp_core::cache_key;
use dp_formats::{
    cache::{self, Entry},
    lockfile::{Kind, LockFile, Tool},
    tcb::CheckerEntry,
};
use dp_shell::env::Env;

/// Size limit of one entry (`<TBD-22>` of the format).
pub const ENTRY_LIMIT: usize = dp_formats::limits::CACHE_ENTRY;

pub fn formats_atoms(atoms: &[cache_key::Atom]) -> Vec<cache::Atom> {
    atoms
        .iter()
        .map(|a| match a {
            cache_key::Atom::Bytes(b) => cache::Atom::Bytes(b.clone()),
            cache_key::Atom::Num(n) => cache::Atom::Num(*n),
        })
        .collect()
}

pub fn core_atoms(atoms: &[cache::Atom]) -> Vec<cache_key::Atom> {
    atoms
        .iter()
        .map(|a| match a {
            cache::Atom::Bytes(b) => cache_key::Atom::Bytes(b.clone()),
            cache::Atom::Num(n) => cache_key::Atom::Num(*n),
        })
        .collect()
}

/// The identities of the Certificate_Checkers that the Lock_File pins, for
/// the Cache_Key of a run description that may need certification (R7.5
/// criterion 1): for each checker and each set of signature files, in the
/// order of their names, the canonical form of its kind, name, version,
/// pinned hash on every platform, and the option list that the
/// TCB_Document records for each Checkable_Proof_Format of the checker
/// (`entries`). It is the same on every machine with the same Lock_File,
/// and a change of a version, a hash or an option changes it (P7.5.6).
pub fn checker_identities(lock: &LockFile, entries: &[CheckerEntry]) -> Vec<Vec<u8>> {
    use dp_formats::sexp::{print, Sexp};
    let mut tools: Vec<&Tool> =
        lock.tool.iter().filter(|t| matches!(t.kind, Kind::Checker | Kind::CheckerSignature)).collect();
    tools.sort_by(|a, b| (&a.name, &a.version).cmp(&(&b.name, &b.version)));
    tools
        .into_iter()
        .map(|tool| {
            let mut pins: Vec<(&str, &str)> =
                tool.platform.iter().map(|p| (p.platform.as_str(), p.hash.as_str())).collect();
            pins.sort();
            let mut formats: Vec<&CheckerEntry> = entries.iter().filter(|e| e.name == tool.name).collect();
            formats.sort_by(|a, b| a.format.cmp(&b.format));
            print(&Sexp::list([
                Sexp::atom(if tool.kind == Kind::Checker { "checker" } else { "checker-signature" }),
                Sexp::atom(&tool.name),
                Sexp::atom(&tool.version),
                Sexp::list(pins.into_iter().map(|(platform, hash)| Sexp::list([Sexp::atom(platform), Sexp::atom(hash)]))),
                Sexp::list(
                    formats
                        .into_iter()
                        .map(|e| Sexp::list([Sexp::atom(&e.format), Sexp::list(e.options.iter().map(Sexp::atom))])),
                ),
            ]))
        })
        .collect()
}

/// The file of the entry with these lookup fields in the project `dir`.
pub fn file(dir: &Path, lookup: &[cache::Atom]) -> PathBuf {
    dir.join(".dp-cache").join(cache::cache_key(lookup).to_hex())
}

/// What the directory holds for a lookup.
#[derive(Debug, PartialEq)]
pub enum Read {
    /// No file under the key.
    Absent,
    /// A file that is no entry for this lookup, with the reason.
    Miss(PathBuf, String),
    Entry(Entry),
}

/// Reads the entry for the encoded run description `wanted` from the file
/// store of `env`.
pub fn read(env: &mut impl Env, dir: &Path, wanted: &[cache_key::Atom]) -> Read {
    let path = file(dir, &formats_atoms(wanted));
    let Ok(bytes) = env.read_file(&path) else { return Read::Absent };
    let entry = match Entry::decode(&bytes, ENTRY_LIMIT) {
        Ok(entry) => entry,
        Err(e) => return Read::Miss(path, e.to_string()),
    };
    // The stored lookup fields themselves, not only the key (criterion 5).
    if !cache_key::lookup_ok(&core_atoms(&entry.lookup), &wanted.to_vec()) {
        return Read::Miss(path, "its lookup fields are not those of the lookup".to_string());
    }
    Read::Entry(entry)
}

/// Stores an entry under the key of its lookup fields, atomically.
pub fn write(env: &mut impl Env, dir: &Path, entry: &Entry) -> io::Result<()> {
    env.write_file(&file(dir, &entry.lookup), &entry.encode())
}

#[cfg(test)]
mod tests {
    use super::*;
    use dp_formats::{cache::Origin, dispatch::DriverAnswer, hash::Hash};

    fn entry(lookup: Vec<cache_key::Atom>) -> Entry {
        Entry {
            lookup: formats_atoms(&lookup),
            binary_hash: Hash([2; 32]),
            velocity: 1_000_000,
            local_micros: 5,
            imports_hash: Hash([3; 32]),
            answer: DriverAnswer::Valid,
            micros: 10,
            origin: Origin::Local { result_id: None },
        }
    }

    /// P7.5.6: the identities of the pinned checkers are those of the
    /// Lock_File and the TCB_Document of this repository; each change of
    /// a version, a pinned hash or an option list changes the identity of
    /// its checker and no other, and nothing else changes any.
    // P-ID: P7.5.6, P7.5.2
    #[test]
    fn the_checker_identities_change_with_every_pin_and_option() {
        let lock = LockFile::parse(include_str!("../../../deps/lock.toml")).unwrap();
        let entries = dp_formats::tcb::checkers(dp_cert::TCB_DOCUMENT.as_bytes(), dp_formats::tcb::LIMIT).unwrap();
        let ids = checker_identities(&lock, &entries);
        // The checkers and signature files of the Lock_File, by name.
        let names: Vec<&str> = {
            let mut names: Vec<&str> = lock
                .tool
                .iter()
                .filter(|t| matches!(t.kind, Kind::Checker | Kind::CheckerSignature))
                .map(|t| t.name.as_str())
                .collect();
            names.sort();
            names
        };
        assert!(names.contains(&"ethos") && names.contains(&"cpc-signature"), "{names:?}");
        assert_eq!(ids.len(), names.len());
        let of = |ids: &[Vec<u8>], name: &str| ids[names.iter().position(|n| *n == name).unwrap()].clone();
        let text = String::from_utf8_lossy(&of(&ids, "ethos")).into_owned();
        assert!(text.contains("--reference=<input>") && text.contains("cpc"), "{text}");
        // The same on every machine: the order of the tools and of the
        // platforms in the file has no say.
        let mut shuffled = lock.clone();
        shuffled.tool.reverse();
        shuffled.tool.iter_mut().for_each(|t| t.platform.reverse());
        let mut reversed = entries.clone();
        reversed.reverse();
        assert_eq!(checker_identities(&shuffled, &reversed), ids);
        // One change of the Lock_File at a time.
        let changed = |name: &str, change: &dyn Fn(&mut Tool)| {
            let mut lock = lock.clone();
            change(lock.tool.iter_mut().find(|t| t.name == name).unwrap());
            checker_identities(&lock, &entries)
        };
        let changes: [(&str, &dyn Fn(&mut Tool)); 4] = [
            ("version", &|t| t.version.push('1')),
            ("hash", &|t| {
                let last = t.platform[0].hash.pop().unwrap();
                t.platform[0].hash.push(if last == '0' { '1' } else { '0' });
            }),
            ("another platform", &|t| {
                let mut other = t.platform[0].clone();
                other.platform = "x86_64-linux".into();
                t.platform.push(other);
            }),
            ("no platform", &|t| t.platform.clear()),
        ];
        for name in ["ethos", "cpc-signature"] {
            for (what, change) in changes {
                let after = changed(name, change);
                assert_ne!(of(&after, name), of(&ids, name), "{name}: {what}");
                for other in names.iter().filter(|n| **n != name) {
                    assert_eq!(of(&after, other), of(&ids, other), "{name}: {what} changed {other}");
                }
            }
        }
        // A solver is no checker: its pins are validation fields.
        assert_eq!(changed("alt-ergo", &|t| t.version.push('1')), ids);
        let mut without = lock.clone();
        without.tool.retain(|t| !matches!(t.kind, Kind::Checker | Kind::CheckerSignature));
        assert!(checker_identities(&without, &entries).is_empty());
        // One change of the option list of the TCB_Document at a time.
        let cpc = entries.iter().position(|e| e.name == "ethos").unwrap();
        let options: [(&str, &dyn Fn(&mut Vec<String>)); 5] = [
            ("an option less", &|o| drop(o.pop())),
            ("an option more", &|o| o.push("--stats".into())),
            ("another option", &|o| o[0].push('x')),
            ("another order", &|o| o.swap(0, 1)),
            ("none", &|o| o.clear()),
        ];
        for (what, change) in options {
            let mut entries = entries.clone();
            change(&mut entries[cpc].options);
            let after = checker_identities(&lock, &entries);
            assert_ne!(of(&after, "ethos"), of(&ids, "ethos"), "{what}");
            assert_eq!(of(&after, "cpc-signature"), of(&ids, "cpc-signature"), "{what}");
        }
        let mut format = entries.clone();
        format[cpc].format = "alethe".into();
        assert_ne!(of(&checker_identities(&lock, &format), "ethos"), of(&ids, "ethos"));
    }

    #[test]
    fn an_entry_answers_only_the_lookup_of_its_own_fields() {
        use std::fs;
        let dir = std::env::temp_dir().join(format!("dp-cache-unit-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        let env = &mut dp_shell::env::OsEnv::new("dp-cache-unit").unwrap();
        let a = vec![cache_key::Atom::Bytes(b"goal".to_vec()), cache_key::Atom::Num(1)];
        let b = vec![cache_key::Atom::Bytes(b"goal".to_vec()), cache_key::Atom::Num(2)];
        assert_eq!(read(env, &dir, &a), Read::Absent);
        write(env, &dir, &entry(a.clone())).unwrap();
        assert_eq!(read(env, &dir, &a), Read::Entry(entry(a.clone())));
        assert_eq!(read(env, &dir, &b), Read::Absent);
        // The entry of `a` under the key of `b`: the stored fields decide.
        fs::copy(file(&dir, &formats_atoms(&a)), file(&dir, &formats_atoms(&b))).unwrap();
        assert!(matches!(read(env, &dir, &b), Read::Miss(_, reason) if reason.contains("lookup fields")));
        // Bytes that are no entry.
        fs::write(file(&dir, &formats_atoms(&a)), b"(not an entry").unwrap();
        assert!(matches!(read(env, &dir, &a), Read::Miss(..)));
        fs::remove_dir_all(dir).unwrap();
    }
}
