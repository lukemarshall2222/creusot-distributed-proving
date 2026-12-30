// Feature: creusot-distributed-proving, Property 31: Offline replay confirms exactly what the evidence supports
// P-ID: P7.6.5, P7.6.6, P5.4.8

//! `dp-replay` on files that were changed after a Session wrote them, or
//! that no Session wrote: nothing that the evidence does not support is
//! confirmed.

use std::{fs, path::PathBuf};

use dp_formats::{cache::Entry, dispatch::DriverAnswer, proofjson::Place};
use dp_replay_tests::*;
use serde_json::Value;

#[test]
fn a_proof_copied_to_another_goal_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("copied");
    prove(&e, &dir);
    // Wrong gets the whole entry of Easy: legacy members and label.
    edit(&dir, |file| {
        let goals = &mut file["proofs"]["Arith"];
        goals["Wrong"] = goals["Easy"].clone();
    });
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("hash-mismatch arith.mlw Arith.Wrong []: the recorded Task_Hash"), "{report}");
    assert!(report.contains("confirmed arith.mlw Arith.Easy"), "{report}");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_legacy_proof_without_a_proof_label_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("unlabelled");
    prove(&e, &dir);
    // Easy keeps its legacy members and loses its label; Wrong gets legacy
    // members and keeps its non-proof label.
    edit(&dir, |file| {
        let goals = file["proofs"]["Arith"].as_object_mut().unwrap();
        let prover = goals["Easy"]["prover"].clone();
        goals["Easy"].as_object_mut().unwrap().remove("dp");
        let wrong = goals["Wrong"].as_object_mut().unwrap();
        wrong.insert("prover".into(), prover);
        wrong.insert("time".into(), 0.01.into());
    });
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("failed arith.mlw Arith.Easy []: unknown label: the entry has no dp member"), "{report}");
    assert!(
        report.contains(
            "failed arith.mlw Arith.Wrong []: the entry is proved for a legacy reader, and its label is unknown"
        ),
        "{report}"
    );
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_damaged_label_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("damaged");
    prove(&e, &dir);
    edit(&dir, |file| {
        let node = &mut file["proofs"]["Arith"]["Easy"];
        // not the canonical text of an entry
        let text = node["dp"].as_str().unwrap().to_string();
        node["dp"] = format!("{text} ").into();
    });
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("failed arith.mlw Arith.Easy []: not a dp member"), "{report}");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_proof_file_of_another_lock_file_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("lock");
    prove(&e, &dir);
    // The same pins in another layout are no Lock_File at all (R7.10
    // criterion 8): the tool reads nothing and confirms nothing.
    let (status, report) = replay(&e, &dir, &format!("{}\n# another Lock_File\n", e.lock));
    assert_eq!(status, Some(2), "{report}");
    assert!(!report.contains("confirmed "), "{report}");
    // A Lock_File with one more pin: the same solvers, and another hash
    // than the recorded one. The mismatch is reported before any entry,
    // and the replay goes on with the local Lock_File (R7.6 criterion 6):
    // its pins are those that the re-runs are checked against.
    let other = format!("{}\n[[tool]]\nname = \"one-more\"\nversion = \"1\"\nkind = \"lean\"\n", e.lock);
    let (status, report) = replay(&e, &dir, &other);
    assert_eq!(status, Some(0), "{report}");
    let mismatch = report.find("lock-mismatch").unwrap_or_else(|| panic!("{report}"));
    assert!(mismatch < report.find("confirmed arith.mlw").unwrap(), "{report}");
    assert!(report.contains("2 confirmed, 0 not confirmed"), "{report}");
    // A Lock_File that does not pin the local solver as an
    // Unpatched_Solver: nothing is confirmed under it.
    let start = e.lock.find("name = \"alt-ergo\"").unwrap();
    let kind = start + e.lock[start..].find("unpatched-solver").unwrap();
    let demoted = format!("{}sharing-solver{}", &e.lock[..kind], &e.lock[kind + "unpatched-solver".len()..]);
    let (status, report) = replay(&e, &dir, &demoted);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("lock-mismatch"), "{report}");
    assert!(
        report.contains("binary-mismatch arith.mlw Arith.Easy []: the local solver binary is not an Unpatched_Solver"),
        "{report}"
    );
    assert!(report.contains("0 confirmed, 2 not confirmed"), "{report}");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_recorded_binary_that_is_not_the_local_one_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("binary");
    prove(&e, &dir);
    edit(&dir, |file| {
        let node = &mut file["proofs"]["Arith"]["Easy"];
        let mut entry = member(node);
        entry.replay[0].binary_hash.0[0] ^= 1;
        node["dp"] = entry.to_member().into();
    });
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(
        report.contains("binary-mismatch arith.mlw Arith.Easy []: the recorded solver binary is not the local pinned one"),
        "{report}"
    );
    fs::remove_dir_all(dir).unwrap();
}

/// The Result_Cache is not authenticated: a local entry is believed. A
/// forged entry gives a Session a proof label for a false Goal; replay does
/// not use the cache, runs the solver, and does not confirm it.
#[test]
fn a_proof_from_a_forged_cache_entry_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("forged-cache");
    prove(&e, &dir);
    // Every stored answer becomes Valid.
    for file in fs::read_dir(dir.join(".dp-cache")).unwrap().flatten() {
        let mut entry = Entry::decode(&fs::read(file.path()).unwrap(), 1 << 24).unwrap();
        entry.answer = DriverAnswer::Valid;
        fs::write(file.path(), entry.encode()).unwrap();
    }
    prove(&e, &dir);
    // The Session took the forged entries: the false Goal has a proof label.
    let file: Value = serde_json::from_str(&fs::read_to_string(proof_path(&dir)).unwrap()).unwrap();
    let wrong = &file["proofs"]["Arith"]["Wrong"];
    assert_eq!(member(wrong).label, "proved-standalone", "{file}");
    assert_eq!(member(wrong).replay[0].place, Place::Local);
    // Replay does not.
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(1), "{report}");
    // The solver does not prove it, within the limit or not.
    assert!(
        report.contains("unknown arith.mlw Arith.Wrong []: alt-ergo answers")
            || report.contains("timed-out arith.mlw Arith.Wrong []: alt-ergo"),
        "{report}"
    );
    assert!(report.contains("confirmed arith.mlw Arith.Easy"), "{report}");
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn a_file_that_unmodified_why3find_wrote_has_nothing_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("legacy");
    prove(&e, &dir);
    // The legacy members alone, as unmodified why3find writes them.
    edit(&dir, |file| {
        file.as_object_mut().unwrap().remove("dp-lock");
        let goals = file["proofs"]["Arith"].as_object_mut().unwrap();
        goals["Easy"].as_object_mut().unwrap().remove("dp");
        goals.insert("Wrong".into(), Value::Null);
    });
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("failed arith.mlw Arith.Easy []: unknown label: the entry has no dp member"), "{report}");
    assert!(report.contains("not-replayed arith.mlw Arith.Wrong [] unknown label"), "{report}");
    fs::remove_dir_all(dir).unwrap();
}

/// The certificates that the entries of a node of the proof file name.
fn certificates(node: &Value) -> Vec<dp_formats::hash::Hash> {
    let own = node.get("dp").map(|_| member(node)).and_then(|entry| entry.certificate);
    let below = node.as_object().into_iter().flat_map(|o| o.values()).chain(node.as_array().into_iter().flatten());
    own.into_iter().chain(below.flat_map(certificates)).collect()
}

// P-ID: P7.6.4, P5.4.3
#[test]
fn a_changed_or_missing_certificate_is_not_confirmed() {
    let Some(e) = env() else { return };
    let Some((dir, lock)) = certified_session(&e, "tampered-certificate") else { return };
    // The entries of the store; its index by Task_Hash is not one.
    let entries: Vec<PathBuf> = fs::read_dir(dir.join(".dp-certs"))
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.join("proof").is_file())
        .collect();
    assert!(!entries.is_empty());
    // A proof that is not the stored one: found by its hash.
    let saved: Vec<Vec<u8>> = entries.iter().map(|d| fs::read(d.join("proof")).unwrap()).collect();
    for dir in &entries {
        fs::write(dir.join("proof"), b"(step @p1 :rule refl :args (x))\n").unwrap();
    }
    let (status, report) = replay(&e, &dir, &lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("hash-mismatch arith.mlw Arith.Easy []: the certificate entry is damaged"), "{report}");
    // The entry of one Goal at another: its fields are not for that Goal.
    for (dir, proof) in entries.iter().zip(&saved) {
        fs::write(dir.join("proof"), proof).unwrap();
    }
    assert_eq!(replay(&e, &dir, &lock).0, Some(0));
    edit(&dir, |file| {
        let goals = file["proofs"]["Arith"].as_object_mut().unwrap();
        let easy = goals["Easy"].clone();
        goals.insert("Wrong".into(), easy);
    });
    let (status, report) = replay(&e, &dir, &lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(
        report.contains("hash-mismatch arith.mlw Arith.Wrong []: the recorded Task_Hash is not that of the Goal as printed here"),
        "{report}"
    );
    // The certificate of another Goal in an entry that is otherwise its own:
    // every file is as stored, and it does not count for this Goal.
    edit(&dir, |file| {
        let easy = member(&file["proofs"]["Arith"]["Easy"]);
        let other = certificates(&file["proofs"]["Arith"]["Mixed"]).into_iter().find(|c| Some(c) != easy.certificate.as_ref());
        let mut entry = easy;
        entry.certificate = Some(other.expect("a part of Mixed has a certificate of its own"));
        file["proofs"]["Arith"]["Easy"]["dp"] = entry.to_member().into();
    });
    let (status, report) = replay(&e, &dir, &lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(
        report.contains("hash-mismatch arith.mlw Arith.Easy []: the certificate is not for the Goal as printed here"),
        "{report}"
    );
    // Without the store nothing certified is confirmed.
    fs::remove_dir_all(dir.join(".dp-certs")).unwrap();
    let (status, report) = replay(&e, &dir, &lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(!report.contains("\nconfirmed "), "{report}");
    assert!(report.contains("failed arith.mlw Arith.Easy []: the certificate entry is missing from the Certificate_Store"), "{report}");
    fs::remove_dir_all(dir).unwrap();
}

/// Puts `certificate` into the store as an entry of its own, whole and
/// with its own content hash, and names it in the entry of `Arith.Easy`.
fn restore_as(dir: &std::path::Path, certificate: &dp_cert::Certificate) {
    let content = certificate
        .store(&dir.join(".dp-certs"), &mut |entry, files| {
            fs::create_dir_all(entry)?;
            files.iter().try_for_each(|(name, bytes)| fs::write(entry.join(name), bytes))
        })
        .unwrap();
    edit(dir, |file| {
        let mut entry = member(&file["proofs"]["Arith"]["Easy"]);
        entry.certificate = Some(content);
        file["proofs"]["Arith"]["Easy"]["dp"] = entry.to_member().into();
    });
}

/// Property 31, certified part (R7.6 criterion 4, R5.4 criteria 8 and 9):
/// a certified Verdict is confirmed from the entry that its content hash
/// names, and from nothing else. Every file of the entry changed or gone
/// is a hash mismatch; a content hash that names no entry is a failure;
/// and an entry that is whole under its own content hash, and is not the
/// one that the Session stored, is checked for what it is: another
/// option list, a run that is no acceptance, another checker, and the
/// proof of another Goal confirm nothing.
// P-ID: P7.6.4, P5.4.8, P5.4.3
#[test]
fn every_change_to_a_certified_entry_or_its_certificate_is_found() {
    let Some(e) = env() else { return };
    let Some((dir, lock)) = certified_session(&e, "tampered-entry") else { return };
    let store = dir.join(".dp-certs");
    let untouched = fs::read(proof_path(&dir)).unwrap();
    let file: Value = serde_json::from_slice(&untouched).unwrap();
    let content = member(&file["proofs"]["Arith"]["Easy"]).certificate.expect("Easy is certified");
    let entry = store.join(content.to_hex());
    let stored = dp_cert::Certificate::load(&store, content).unwrap();
    let not_confirmed = |what: &str, word: &str, reason: &str| {
        let (status, report) = replay(&e, &dir, &lock);
        assert_eq!(status, Some(1), "{what}: {report}");
        let line = format!("{word} arith.mlw Arith.Easy []: {reason}");
        assert!(report.contains(&line), "{what}: {report}");
        assert!(!report.contains("confirmed arith.mlw Arith.Easy [] certificate"), "{what}: {report}");
    };
    let confirmed = |what: &str| {
        let (status, report) = replay(&e, &dir, &lock);
        assert_eq!(status, Some(0), "{what}: {report}");
        assert!(report.contains("confirmed arith.mlw Arith.Easy [] certificate"), "{what}: {report}");
    };
    confirmed("the Session's own files");

    // Each file of the entry: one more byte, one byte less, and gone.
    for name in ["goal", "proof", "check", "manifest"] {
        let saved = fs::read(entry.join(name)).unwrap();
        let mut longer = saved.clone();
        longer.push(b'\n');
        for (what, bytes) in [("longer", Some(longer)), ("shorter", Some(saved[..saved.len() - 1].to_vec())), ("gone", None)] {
            match bytes {
                Some(bytes) => fs::write(entry.join(name), bytes).unwrap(),
                None => fs::remove_file(entry.join(name)).unwrap(),
            }
            not_confirmed(&format!("{name} {what}"), "hash-mismatch", "the certificate entry is damaged");
            fs::write(entry.join(name), &saved).unwrap();
        }
    }
    confirmed("every file as it was");

    // The files of the entry of another Goal, whole, in the place of this
    // one: the manifest there does not have this content hash.
    let other = certificates(&file["proofs"]["Arith"]["Mixed"]).into_iter().find(|c| *c != content).expect("a part of Mixed has a certificate of its own");
    let other = dp_cert::Certificate::load(&store, other).unwrap();
    for (name, bytes) in other.files() {
        fs::write(entry.join(name), bytes).unwrap();
    }
    not_confirmed("the files of another entry", "hash-mismatch", "the certificate entry is damaged");
    for (name, bytes) in stored.files() {
        fs::write(entry.join(name), bytes).unwrap();
    }
    confirmed("the entry as it was");

    // A changed content hash in the proof file names no entry: every
    // single byte of it, changed.
    for byte in [0, 13, 31] {
        edit(&dir, |file| {
            let mut entry = member(&file["proofs"]["Arith"]["Easy"]);
            let mut changed = content;
            changed.0[byte] ^= 1;
            entry.certificate = Some(changed);
            file["proofs"]["Arith"]["Easy"]["dp"] = entry.to_member().into();
        });
        not_confirmed("a changed content hash", "failed", "the certificate entry is missing from the Certificate_Store");
    }
    // A certified entry that names none.
    edit(&dir, |file| {
        let mut entry = member(&file["proofs"]["Arith"]["Easy"]);
        entry.certificate = None;
        // The member may refuse to print such an entry; the text is changed.
        let text = file["proofs"]["Arith"]["Easy"]["dp"].as_str().unwrap().to_string();
        let without = entry.to_member();
        file["proofs"]["Arith"]["Easy"]["dp"] = if without == text { text.into() } else { without.into() };
    });
    let (status, report) = replay(&e, &dir, &lock);
    assert_eq!(status, Some(1), "no certificate named: {report}");
    assert!(!report.contains("confirmed arith.mlw Arith.Easy []"), "{report}");
    fs::write(proof_path(&dir), &untouched).unwrap();

    // The entry alone is gone, and the others are still there.
    let kept: Vec<(&str, Vec<u8>)> = stored.files().into_iter().collect();
    for (name, _) in &kept {
        fs::remove_file(entry.join(name)).unwrap();
    }
    fs::remove_dir(&entry).unwrap();
    not_confirmed("the entry is gone", "failed", "the certificate entry is missing from the Certificate_Store");
    restore_as(&dir, &stored);
    confirmed("the entry stored again");

    // Entries that are whole under their own content hashes.
    let mut options = stored.clone();
    options.check.options.pop();
    restore_as(&dir, &options);
    not_confirmed("an option less", "failed", "option mismatch");
    let mut options = stored.clone();
    options.check.options.push("--no-reference".into());
    restore_as(&dir, &options);
    not_confirmed("an option more", "failed", "option mismatch");
    let mut trusting = stored.clone();
    trusting.check.outcome = dp_cert::CheckerOutcome::AcceptWithTrustSteps;
    restore_as(&dir, &trusting);
    not_confirmed("trust steps", "failed", "the stored checker run is no acceptance");
    let mut rejected = stored.clone();
    rejected.check.outcome = dp_cert::CheckerOutcome::Reject;
    restore_as(&dir, &rejected);
    not_confirmed("a rejection", "failed", "the stored checker run is no acceptance");
    let mut binary = stored.clone();
    binary.check.binary_hash.0[0] ^= 1;
    restore_as(&dir, &binary);
    not_confirmed("another checker", "binary-mismatch", "the certificate was checked with another checker");
    let mut signature = stored.clone();
    signature.check.signature_hash.0[31] ^= 1;
    restore_as(&dir, &signature);
    not_confirmed("another signature", "binary-mismatch", "the certificate was checked with another checker");
    // The proof of another Goal with the record of an acceptance: the
    // checker runs again here and has the say.
    let mut proof = stored.clone();
    proof.proof = other.proof.clone();
    restore_as(&dir, &proof);
    let (status, report) = replay(&e, &dir, &lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("failed arith.mlw Arith.Easy []: "), "{report}");
    // The Goal of another entry: not the Goal as printed here.
    let mut goal = stored.clone();
    goal.goal = other.goal.clone();
    restore_as(&dir, &goal);
    not_confirmed("another goal", "hash-mismatch", "the certificate is not for the Goal as printed here");
    let mut task = stored.clone();
    task.task_hash.0[5] ^= 1;
    restore_as(&dir, &task);
    not_confirmed("another Task_Hash", "hash-mismatch", "the certificate is not for the Goal as printed here");

    // With the Session's own entry named again, the Verdict is confirmed.
    restore_as(&dir, &stored);
    confirmed("the stored entry named again");
    fs::remove_dir_all(dir).unwrap();
}

/// R7.6 criterion 5: a proved-standalone Verdict rests on no import. An
/// entry that records another import set is not confirmed, although the
/// solver would prove the Goal.
// P-ID: P7.6.6
#[test]
fn a_recorded_import_set_that_is_not_empty_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("imports");
    prove(&e, &dir);
    edit(&dir, |file| {
        let node = &mut file["proofs"]["Arith"]["Easy"];
        let mut entry = member(node);
        entry.imports_hash.0[0] ^= 1;
        node["dp"] = entry.to_member().into();
    });
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(
        report.contains("failed arith.mlw Arith.Easy []: a non-empty recorded import set for a proved-standalone Verdict"),
        "{report}"
    );
    fs::remove_dir_all(dir).unwrap();
}

/// R7.2 criterion 10: a label outside the label set is no proof label,
/// whatever it says; the Goal is reported as not proved with the reason
/// unknown label.
// P-ID: P7.2.3, P7.6.5
#[test]
fn a_label_outside_the_label_set_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("unknown-label");
    prove(&e, &dir);
    edit(&dir, |file| {
        let goals = &mut file["proofs"]["Arith"];
        // A proved Goal and an unproved one get a label that sounds good.
        for goal in ["Easy", "Wrong"] {
            let mut entry = member(&goals[goal]);
            entry.label = "proved".into();
            goals[goal]["dp"] = entry.to_member().into();
        }
    });
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("failed arith.mlw Arith.Easy []: unknown label"), "{report}");
    assert!(report.contains("not-replayed arith.mlw Arith.Wrong [] unknown label"), "{report}");
    assert!(!report.contains("confirmed arith.mlw Arith.Easy"), "{report}");
    fs::remove_dir_all(dir).unwrap();
}

/// R2.3 criterion 8: an entry that lacks a field of the recorded run is not
/// replayable, for each of the five fields that can have the marker absent,
/// and although the run would prove the Goal again. The others are replayed.
// P-ID: P2.3.6, P7.6.5
#[test]
fn an_entry_with_an_absent_field_is_not_replayable() {
    use dp_formats::proofjson::{Place, ReplayFields};
    let Some(e) = env() else { return };
    let dir = project("absent");
    prove(&e, &dir);
    let honest = fs::read(proof_path(&dir)).unwrap();
    let changes: [(&str, fn(&mut ReplayFields)); 5] = [
        ("Result identifier", |r| r.result_id = None),
        ("Worker identity", |r| r.place = Place::Absent),
        ("Calibration identifier", |r| r.calibration_id = None),
        ("Calibration value", |r| r.velocity = None),
        ("local time limit", |r| r.local_micros = None),
    ];
    for (field, change) in changes {
        fs::write(proof_path(&dir), &honest).unwrap();
        edit(&dir, |file| {
            let node = &mut file["proofs"]["Arith"]["Easy"];
            let mut entry = member(node);
            assert_eq!(entry.replay[0].absent(), None, "what the Session wrote lacks nothing");
            change(&mut entry.replay[0]);
            node["dp"] = entry.to_member().into();
        });
        let (status, report) = replay(&e, &dir, &e.lock);
        assert_eq!(status, Some(1), "{field}: {report}");
        assert!(report.contains(&format!("arith.mlw Arith.Easy []: not replayable: the entry has no {field}")), "{report}");
        assert!(report.contains("1 confirmed, 1 not confirmed, 0 contradicted"), "{field}: {report}");
    }
    fs::remove_dir_all(dir).unwrap();
}

/// The Solver_Configuration of an entry is what is replayed: with other
/// options or other steps than those of the recorded run, the run is not
/// confirmed by the proof that the recorded one gives.
// P-ID: P7.6.5
#[test]
fn another_configuration_than_the_recorded_one_is_not_confirmed() {
    let Some(e) = env() else { return };
    let dir = project("configuration");
    prove(&e, &dir);
    let honest = fs::read(proof_path(&dir)).unwrap();
    let changed = |expected: &str, change: &dyn Fn(&mut dp_formats::proofjson::ReplayFields)| {
        fs::write(proof_path(&dir), &honest).unwrap();
        edit(&dir, |file| {
            let node = &mut file["proofs"]["Arith"]["Easy"];
            let mut entry = member(node);
            change(&mut entry.replay[0]);
            node["dp"] = entry.to_member().into();
        });
        let (status, report) = replay(&e, &dir, &e.lock);
        assert_eq!(status, Some(1), "{report}");
        let line = report.lines().find(|l| l.contains("Arith.Easy")).unwrap_or_else(|| panic!("{report}"));
        assert!(!line.starts_with("confirmed ") && line.contains(expected), "{report}");
    };
    // An option that is not in the list of Alt-Ergo's options: no run is
    // made with it (OQ-N37; audit item 4 of 2026-12-22). `--prelude` reads
    // axioms from a file, and with a false one every Goal is confirmed;
    // `--add-parser` loads a library into the solver.
    changed("is not one that", &|r| r.config.options = vec!["--no-such-option".into()]);
    let prelude = dir.join("axioms.ae");
    fs::write(&prelude, "axiom a: false\n").unwrap();
    changed("is not one that", &|r| r.config.options = vec![format!("--prelude={}", prelude.display())]);
    changed("is not one that", &|r| r.config.options = vec!["--add-parser=./parser.cmxs".into()]);
    changed("is not one that", &|r| r.config.options = vec!["--no-nla".into(), "axioms.ae".into()]);
    // An option that no command line can have, and a Driver of its own.
    changed("option", &|r| r.config.options = vec!["it's".into()]);
    changed("driver", &|r| r.config.driver = Some("other".into()));
    fs::remove_dir_all(dir).unwrap();
}

// R7.6 criterion 9 (exit status 0 only when every proof-labelled Verdict
// is confirmed). Found 2026-12-22: a why3find that ended before it had
// named a Goal left a report without entries, and the exit status 0.
#[test]
fn a_why3find_that_ends_early_confirms_nothing() {
    use std::os::unix::fs::PermissionsExt;
    let Some(e) = env() else { return };
    let dir = project("early");
    prove(&e, &dir);
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(0), "{report}");
    // A stand-in that is why3find up to the first messages that it writes,
    // and gone after them. The Lock_File pins it, so that it is what the
    // replay runs.
    let real = fs::canonicalize(&e.why3find).unwrap();
    let pinned = dp_formats::hash::sha256(&fs::read(&real).unwrap()).to_hex();
    assert!(e.lock.contains(&pinned), "the Lock_File does not pin why3find");
    for (messages, what) in [(1, "after its greeting"), (3, "after two more messages")] {
        let script = format!("#!/bin/sh\n'{}' \"$@\" | head -n {messages}\n", real.display());
        let stand_in = dir.join("why3find-early");
        fs::write(&stand_in, &script).unwrap();
        fs::set_permissions(&stand_in, fs::Permissions::from_mode(0o755)).unwrap();
        let lock = e.lock.replace(&pinned, &dp_formats::hash::sha256(script.as_bytes()).to_hex());
        let early = Env { why3find: stand_in.clone(), lock: lock.clone(), frontend: e.frontend.clone(), replay: e.replay.clone() };
        let out = tool(&early, &early.replay, &dir, &lock, &["arith.mlw"]);
        let (stdout, stderr) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.code(), Some(2), "why3find gone {what}: {stdout}{stderr}");
        assert!(!stdout.contains("confirmed"), "why3find gone {what}: {stdout}");
        fs::remove_file(stand_in).unwrap();
    }
    // A project without a Goal: nothing to confirm is no confirmation.
    fs::write(dir.join("arith.mlw"), "module Arith\n  use int.Int\nend\n").unwrap();
    let _ = fs::remove_dir_all(dir.join("why3find.proofs"));
    let out = tool(&e, &e.replay, &dir, &e.lock, &["arith.mlw"]);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("nothing is confirmed"), "{out:?}");
    fs::remove_dir_all(dir).unwrap();
}
