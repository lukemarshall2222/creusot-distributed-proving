//! Worker Results in the Result_Cache (R7.5 criterion 4): each Session
//! checks a stored Result again with its own registry and the revocations
//! that it holds, so what a Worker once proved counts only while that
//! Worker is registered and not revoked.

use super::*;
use dp_formats::{
    cache::{Entry, Origin},
    dispatch::DriverAnswer,
    proofjson::{DpEntry, Place},
};

/// What a Session says of a stored Result that dp-core did not accept.
const NOT_ACCEPTED: &str = "a Result_Cache entry was not accepted in this Session; it is a miss";

fn cache(s: &Setup) -> PathBuf {
    s.dir.join(".dp-cache")
}

/// The stored entries: file name and contents.
fn stored(s: &Setup) -> Vec<(String, Vec<u8>)> {
    let mut out: Vec<_> = fs::read_dir(cache(s))
        .unwrap()
        .flatten()
        .filter(|f| f.file_name().len() == 64)
        .map(|f| (f.file_name().to_string_lossy().into_owned(), fs::read(f.path()).unwrap()))
        .collect();
    out.sort();
    out
}

/// The project's cache becomes exactly these entries.
fn restore(s: &Setup, entries: &[(String, Vec<u8>)]) {
    let _ = fs::remove_dir_all(cache(s));
    fs::create_dir_all(cache(s)).unwrap();
    for (name, bytes) in entries {
        fs::write(cache(s).join(name), bytes).unwrap();
    }
}

/// Where the proofs of the proof file were found.
fn places(s: &Setup) -> Vec<Place> {
    let mut out = Vec::new();
    for line in proofs(s).lines().filter(|l| l.contains("\"dp\"")) {
        let entry = DpEntry::from_member(line.split('"').nth(3).unwrap(), 1 << 20).unwrap();
        out.extend(entry.replay.into_iter().map(|r| r.place));
    }
    out
}

fn hits(stderr: &str) -> u64 {
    let line = stderr.lines().find(|l| l.contains(" Result_Cache hits")).unwrap_or_else(|| panic!("{stderr}"));
    let end = line.find(" Result_Cache hits").unwrap();
    line[..end].rsplit(|c: char| !c.is_ascii_digit()).next().unwrap().parse().unwrap()
}

// P-ID: P7.5.4
#[test]
fn a_stored_worker_result_counts_only_while_its_worker_is_registered_and_not_revoked() {
    let Some(e) = env() else { return };
    let s = setup(&e, "stored");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let address = format!("127.0.0.1:{port}");
    let coordinator = Command::new(e.bin.join("dp-coordinator"))
        .args(["--listen", &address, "--with-parent", "yes", "--operator-key", &s.operator_key])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let guard = Guard(vec![coordinator]);
    wait_for_port(port);
    let workers = start_workers(&e, &s, port);
    // The Cluster proves; the cache then holds what its Workers signed.
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(all_from_workers(&stderr, 2), "{stderr}");
    let saved = stored(&s);
    let provers_of = |worker: &str| -> Vec<String> {
        saved
            .iter()
            .filter_map(|(_, bytes)| match Entry::decode(bytes, 1 << 24).unwrap() {
                Entry { origin: Origin::Worker(signed), answer: DriverAnswer::Valid, .. }
                    if signed.fields.worker == worker =>
                {
                    Some(signed.fields.prover)
                }
                _ => None,
            })
            .collect()
    };
    // The Worker whose proofs the operator will revoke: one that proved.
    let revoked = if provers_of("w1").is_empty() { "w2" } else { "w1" };
    assert!(!provers_of(revoked).is_empty(), "no stored proof of a Worker");
    // The operator revokes it; a Session then hears of it and keeps the
    // signed command in the project.
    let operator_key = s.dir.join("operator.key").display().to_string();
    let taken = Command::new(e.bin.join("dp-coordinator"))
        .args(["operate", &operator_key, &address, "1", "revoke", revoked])
        .output()
        .unwrap();
    assert!(taken.status.success(), "{taken:?}");
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains(&format!("the operator revoked Worker {revoked:?}")), "{stderr}");
    let revocations = fs::read(cache(&s).join("revocations")).unwrap();
    // From here on there is no Cluster: every Session below proves on this
    // machine whatever the cache does not give it.
    drop(workers);
    drop(guard);
    let offline = || {
        let out = prove(&e, &s, free_port());
        let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(1), "{stderr}");
        assert!(stderr.contains("Theory arith.Arith: ✘ (2/3)"), "{stderr}");
        assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers, "), "{stderr}");
        stderr
    };

    // 1. Registered and not revoked: the stored Results are the proofs.
    restore(&s, &saved);
    let stderr = offline();
    assert!(hits(&stderr) >= 2, "{stderr}");
    assert!(!stderr.contains(NOT_ACCEPTED), "{stderr}");
    let found = places(&s);
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(found.iter().all(|p| matches!(p, Place::Worker(_))), "{found:?}");

    // 2. Revoked: no proof rests on a Result of the revoked Worker, though
    // its signature is as good as before.
    restore(&s, &saved);
    fs::write(cache(&s).join("revocations"), &revocations).unwrap();
    let stderr = offline();
    assert!(stderr.contains(NOT_ACCEPTED), "{stderr}");
    let found = places(&s);
    assert_eq!(found.len(), 2, "{found:?}");
    assert!(!found.contains(&Place::Worker(revoked.to_string())), "{found:?}");

    // 3. A revocation that the operator did not sign revokes nobody: the
    // file is no authority. Here its bytes are damaged.
    restore(&s, &saved);
    let mut damaged = revocations.clone();
    let last = damaged.len() - 2;
    damaged[last] ^= 1;
    fs::write(cache(&s).join("revocations"), &damaged).unwrap();
    let stderr = offline();
    assert!(!stderr.contains(NOT_ACCEPTED), "{stderr}");
    assert!(places(&s).iter().all(|p| matches!(p, Place::Worker(_))), "{stderr}");

    // 4. Not registered: the registry of this Session names neither
    // Worker, so every stored Result of theirs is a miss and the proofs
    // are found here.
    restore(&s, &saved);
    sign_registry(&e, &s, &[("w9", &s.worker_keys[0])]);
    let stderr = offline();
    assert!(stderr.contains(NOT_ACCEPTED), "{stderr}");
    assert_eq!(hits(&stderr), 0, "{stderr}");
    let found = places(&s);
    assert_eq!(found, vec![Place::Local, Place::Local], "{stderr}");

    // 5. And without any registry, as in a Session without the cluster
    // option, nobody is registered.
    restore(&s, &saved);
    let out = Command::new(frontend())
        .args(["prove", "--no-autodetect", "--no-autoload", "-f", "arith.mlw"])
        .current_dir(&s.dir)
        .env("WHY3CONFIG", &e.why3_conf)
        .env("DP_WHY3FIND", &e.why3find)
        .env("DP_LOCK", &e.lock)
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers, "), "{stderr}");
    assert_eq!(places(&s), vec![Place::Local, Place::Local], "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}
