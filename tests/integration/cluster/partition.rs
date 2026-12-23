//! Partitioning on a real Cluster (R3.5): a Goal that the solver does not
//! prove whole and proves in each of two cases. The Race of the Goal has
//! Jobs for the Partitions; the Front_End has the proof producer prove
//! each leaf problem again, composes the leaf proofs with one case split
//! into one certificate, and the pinned checker accepts it for the Goal's
//! own print: the Goal is certified by its leaf-Result set.
//!
//! The solver is a stand-in for cvc5 that is cvc5 but for the problem of
//! the Goal without a Partition_Assumption, on which it says `unknown`:
//! no real solver is that predictable on a hard Goal. Beside the
//! development shell this needs the checker (`DP_ETHOS`,
//! `DP_CPC_SIGNATURE`).

use super::*;
use std::os::unix::fs::PermissionsExt;

/// A number that marks the Goal for the stand-in.
const MARK: &str = "27182818284";

/// `Cases` holds where `y >= 0`, by the first axiom, and where it does
/// not, by the second. After `split_vc` its print states the premise as an
/// assertion of its own, whose literals are what the Front_End splits on.
const CASES: &str = r#"module Arith
  use int.Int

  function f int : int

  axiom pos: forall z: int. z >= 0 -> f z > 0

  axiom neg: forall z: int. z < 0 -> f z > 0

  goal Easy: forall x y: int. x + y = y + x

  goal Cases: forall y: int. (y >= 0 \/ y < 3) -> f y + 27182818284 > 27182818284
end
"#;

/// Puts the stand-in into the project, and a Lock_File that pins it where
/// `e` pins cvc5. On a problem with the mark and with one assertion after
/// the comment that names the Goal, the print as Why3 made it, it answers
/// `unknown`; on every other problem, so on that of a Partition, which has
/// the Partition_Assumptions as assertions after the Goal's, it is cvc5.
fn stand_in(e: &Env, s: &Setup) -> Env {
    let bin = s.dir.join("stand-in");
    fs::create_dir_all(&bin).unwrap();
    let real = dp_shell::solver::find_executable("cvc5").expect("cvc5 is on PATH");
    let pinned = dp_formats::hash::sha256(&fs::read(&real).unwrap()).to_hex();
    let lock = fs::read_to_string(&e.lock).unwrap();
    assert!(lock.contains(&pinned), "the Lock_File does not pin the cvc5 on PATH");
    let script = format!(
        r#"#!/bin/sh
for last; do :; done
if grep -q -e {MARK} -- "$last" 2>/dev/null; then
  after=$(awk '/^\(check-sat/ {{ exit }} /^;; Goal/ {{ seen = 1; n = 0; next }} seen && /^\(assert/ {{ n++ }} END {{ print n + 0 }}' "$last")
  if [ "$after" -lt 2 ]; then
    echo unknown
    exit 0
  fi
fi
exec '{}' "$@"
"#,
        real.display()
    );
    fs::write(bin.join("cvc5"), &script).unwrap();
    fs::set_permissions(bin.join("cvc5"), fs::Permissions::from_mode(0o755)).unwrap();
    let path = s.dir.join("lock.toml");
    fs::write(&path, lock.replace(&pinned, &dp_formats::hash::sha256(script.as_bytes()).to_hex())).unwrap();
    Env { lock: path, path: format!("{}:{}", bin.display(), e.path), ..e.clone() }
}

#[test]
fn a_goal_is_certified_by_the_proofs_of_its_partitions() {
    let Some(e) = env() else { return };
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        eprintln!("the checker is missing: partitioning test skipped");
        return;
    }
    let s = setup(&e, "partition");
    s.unmodelled("partitioning: the Jobs for Partitions and the stand-in solver are not in Coordinator.tla");
    let e = stand_in(&e, &s);
    fs::write(s.dir.join("arith.mlw"), CASES).unwrap();
    fs::write(
        s.dir.join("why3find.json"),
        r#"{ "fast": 0.0, "time": 5.0, "depth": 2, "packages": [], "provers": [ "cvc5" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }"#,
    )
    .unwrap();
    let lock = dp_formats::lockfile::LockFile::parse(&fs::read_to_string(&e.lock).unwrap()).unwrap();
    let version = lock.tool.iter().find(|t| t.prover.as_deref() == Some("cvc5")).expect("cvc5 is pinned").version.clone();
    // The Race of every Goal: the proof producer's prover, on the
    // certifying print. The Partition tree is for that member.
    fs::write(
        s.dir.join("dp.toml"),
        format!(
            "[certification]\nenabled = true\n\n[partitioning]\nenabled = true\n\n[portfolio]\nuse = \"one\"\n\n\
             [[solver]]\nname = \"a\"\nprover = \"cvc5\"\nversion = \"{version}\"\npipeline = {:?}\n\n\
             [[portfolios]]\nname = \"one\"\nsolvers = [\"a\"]\n",
            dp_cert::pipeline()
        ),
    )
    .unwrap();
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0]), ("w2", &s.worker_keys[1])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let _workers = start_workers(&e, &s, port);
    let out = prove_command(&e, &s, port).env("DP_JOB_MARGIN_SECONDS", "5").output().unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    // Both Goals are proved: the Session ends with 0.
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    // On a literal of the premise, as Why3 prints it.
    assert!(stderr.contains("split into 2 Partitions on (<= 0 y)"), "{stderr}");
    // The Result of one Partition was no proof of the Goal.
    assert!(stderr.contains("reports a proof of the Partition 1") && stderr.contains("reports a proof of the Partition 2"), "{stderr}");
    assert!(!stderr.contains("discarded"), "{stderr}");

    // One Verdict is by the leaf-Result set: certified, with the recorded
    // tree and the run of each leaf (R2.3 criterion 6).
    let by_leaves: Vec<_> = entries(&s).into_iter().filter(|entry| entry.tree.is_some()).collect();
    assert_eq!(by_leaves.len(), 1, "{}", proofs(&s));
    let entry = &by_leaves[0];
    assert_eq!(entry.label, "certified");
    assert_eq!(entry.replay.len(), 2, "one run for each leaf");
    let tree_hash = entry.tree.unwrap();
    let text = fs::read(s.dir.join(".dp-partitions").join(tree_hash.to_hex())).expect("the recorded Partition tree");
    let tree = dp_formats::partition::PartitionTree::parse(&text, dp_formats::limits::PARTITION_TREE).unwrap();
    assert_eq!(tree.hash(), tree_hash);
    assert_eq!(tree.leaves().len(), 2);
    assert!(tree.goal.contains("Cases"), "{}", tree.goal);
    // The runs are those of the Jobs for the two Partitions: each has the
    // Task_Hash of the problem of its leaf, and neither that of the print.
    let hashes: std::collections::BTreeSet<_> = entry.replay.iter().map(|r| r.task_hash).collect();
    assert_eq!(hashes.len(), 2);
    // The certificate is one case split over the proofs of the leaves.
    let content = entry.certificate.expect("a certified entry names its certificate");
    let stored = s.dir.join(".dp-certs").join(content.to_hex());
    let certificate = tree_bytes(&stored).into_iter().find(|bytes| String::from_utf8_lossy(bytes).contains(":rule split"));
    assert!(certificate.is_some(), "no certificate with a case split under {}", stored.display());
    // The other proof is of the Goal that needs no split.
    let labels = labels(&s);
    assert!(labels.iter().filter(|l| *l == "certified" || *l == "proved-standalone").count() == 2, "{labels:?}");

    // dp-replay confirms the Session from its files: the leaf problems are
    // made again from the print and the recorded tree, and the checker
    // runs on the stored certificate.
    let replay = e.bin.join("dp-replay");
    if replay.exists() {
        let before = fs::read(s.dir.join("why3find.proofs/arith.json")).unwrap();
        let out = Command::new(&replay)
            .args(["--no-autodetect", "--no-autoload", "arith.mlw"])
            .current_dir(&s.dir)
            .env("PATH", &e.path)
            .env("WHY3CONFIG", &e.why3_conf)
            .env("DP_WHY3FIND", &e.why3find)
            .env("DP_LOCK", &e.lock)
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(0), "{report} {}", String::from_utf8_lossy(&out.stderr));
        assert!(report.contains("2 confirmed, 0 not confirmed, 0 contradicted"), "{report}");
        assert_eq!(fs::read(s.dir.join("why3find.proofs/arith.json")).unwrap(), before);
        // With another tree in the place of the recorded one, the Verdict
        // by the leaf-Result set is not confirmed: the file is not the
        // tree that `proof.json` names.
        let recorded = s.dir.join(".dp-partitions").join(tree_hash.to_hex());
        // The same tree but for the literal, which has the same length.
        let at = text.windows(8).position(|w| w == b"(<= 0 y)").expect("the literal of the split");
        let mut other = text.clone();
        other[at + 4] = b'1';
        fs::write(&recorded, other).unwrap();
        let out = Command::new(&replay)
            .args(["--no-autodetect", "--no-autoload", "arith.mlw"])
            .current_dir(&s.dir)
            .env("PATH", &e.path)
            .env("WHY3CONFIG", &e.why3_conf)
            .env("DP_WHY3FIND", &e.why3find)
            .env("DP_LOCK", &e.lock)
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&out.stdout);
        assert_ne!(out.status.code(), Some(0), "{report}");
        assert!(report.contains("1 confirmed") && !report.contains("2 confirmed"), "{report} {}", String::from_utf8_lossy(&out.stderr));
    } else {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "dp-replay is not built");
    }
    fs::remove_dir_all(&s.dir).unwrap();
}

/// The contents of the files under a directory.
fn tree_bytes(dir: &Path) -> Vec<Vec<u8>> {
    tree(dir).into_values().collect()
}
