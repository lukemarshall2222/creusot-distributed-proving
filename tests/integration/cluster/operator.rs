//! The operator's view of the Cluster and its commands (R1.7).

use super::*;

/// R1.7: the operator sees the Cluster, and a Worker that it revokes is
/// gone: it gets no Job, and no proof comes from it.
#[test]
fn the_operator_sees_the_cluster_and_revokes_a_worker() {
    use dp_formats::proofjson::{DpEntry, Place};
    let Some(e) = env() else { return };
    let s = setup(&e, "operator");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let address = format!("127.0.0.1:{port}");
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let tool = |args: &[&str]| Command::new(e.bin.join("dp-operator")).args(args).output().unwrap();
    let status = || String::from_utf8_lossy(&tool(&["status", &address]).stdout).into_owned();
    let report = status();
    assert!(report.contains("registry version 1: 0 Front_Ends, 2 Workers, 0 queued Jobs, 0 running Jobs"), "{report}");
    for w in ["w1", "w2"] {
        assert!(report.contains(&format!("worker {w}: connected, eligible, not drained, not revoked, runs 0 Jobs, offers ")), "{report}");
    }
    assert!(report.contains("alt-ergo@"), "{report}");
    // The canonical value reads back to the same text (criterion 12).
    let canonical = dp_formats::status::StatusReport::parse(&tool(&["status", &address, "--canonical"]).stdout, 1 << 20).unwrap();
    assert_eq!(canonical.render(), report);
    let file = |name: &str| s.dir.join(name).display().to_string();
    // Commands: the operator command key signs them, and no other key. Each
    // is taken once, and says why when it is not.
    let refused = |args: &[&str], why: &str| {
        let out = tool(args);
        assert_eq!(out.status.code(), Some(2), "{out:?}");
        assert!(String::from_utf8_lossy(&out.stderr).contains(why), "{why}: {out:?}");
    };
    refused(&["drain", &address, &file("w1.key"), "1", "w2"], "not signed by the operator command key");
    refused(&["drain", &address, &file("operator.key"), "1", "w2"], "not signed by the operator command key");
    refused(&["drain", &address, &file("command.key"), "1", "w9"], "\"w9\" is not registered");
    let taken = tool(&["drain", &address, &file("command.key"), "1", "w2"]);
    assert!(taken.status.success(), "{taken:?}");
    assert!(status().contains("worker w2: connected, not eligible, drained"), "{}", status());
    refused(&["register", &address, &file("command.key"), "1", "w2"], "serial number 1 is not larger");
    assert!(tool(&["register", &address, &file("command.key"), "2", "w2"]).status.success());
    assert!(status().contains("worker w2: connected, eligible, not drained"), "{}", status());
    // A revocation is a file that the operator signing key signed; that key
    // needs no connection.
    for (key, name) in [("command.key", "forged"), ("operator.key", "revocation")] {
        let out = tool(&["revoke", &file(key), "w1", &s.worker_keys[0]]);
        assert!(out.status.success(), "{out:?}");
        fs::write(s.dir.join(name), out.stdout).unwrap();
    }
    refused(&["send", &address, &file("forged")], "not signed by the operator signing key");
    assert!(status().contains("worker w1: connected, eligible"), "{}", status());
    let taken = tool(&["send", &address, &file("revocation")]);
    assert!(taken.status.success(), "{taken:?}");
    let report = status();
    assert!(report.contains("worker w1: not connected, not eligible, not drained, revoked"), "{report}");
    // A key file is never written over.
    refused(&["keygen", &file("operator.key")], "operator.key");
    // A Session started now learns of the revocation and proves with the
    // other Worker.
    let out = prove(&e, &s, port);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("the operator revoked Worker \"w1\""), "{stderr}");
    assert!(all_from_workers(&stderr, 2), "{stderr}");
    for line in proofs(&s).lines().filter(|l| l.contains("\"dp\"")) {
        let entry = DpEntry::from_member(line.split('"').nth(3).unwrap(), 1 << 20).unwrap();
        for replay in entry.replay {
            assert_eq!(replay.place, Place::Worker("w2".into()));
        }
    }
    fs::remove_dir_all(&s.dir).unwrap();
}
