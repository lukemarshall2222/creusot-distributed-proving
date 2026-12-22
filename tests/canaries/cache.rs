// Feature: creusot-distributed-proving, Property 32: Canaries never reach a proof label
// P-ID: P7.4.1 (cache canaries: a stored claim of a proof gives a Canary_Goal no proof label), P5.5.7, P7.1.6

//! The cache canaries (R7.4 criteria 4 and 5): stored claims of a proof
//! for a Canary_Goal, planted in the stores of a project between two
//! Sessions. The second Session must give no canary a proof label, and
//! unmodified pinned why3find must not take one for proved afterwards.
//!
//! The four kinds, in the terms of what this System stores:
//!
//! - forged Task_Hash: under the Cache_Key of a canary's run, the entry
//!   of a proved run of another Goal. Its lookup fields hold the other
//!   Task_Hash (R7.5 criterion 5);
//! - forged label: the stored Result of a Worker for a canary, which the
//!   Worker signed as no proof, with the entry's answer changed to Valid.
//!   (The first run of this canary gave every Canary_Goal the label
//!   proved-standalone: the Front_End took the answer field of the entry,
//!   which no signature covers. It now reads the answer from the signed
//!   run with the pinned driver, as it does for a Result that arrives.)
//! - import set removed: an entry with the answer Valid whose import-set
//!   hash is that of a set that the entry does not hold (R7.5 criterion
//!   9). An entry has no import list yet (task 3.5), so the hash is the
//!   only trace of the set;
//! - certificate of another goal: for a canary whose stored answer claims
//!   a proof that needs a certificate, the reference of the
//!   Certificate_Store (`.dp-certs/by-task/<Task_Hash>`) to the
//!   certificate of a witness;
//! - claimed proof in certify-all mode: every stored answer of a canary
//!   changed to Valid, with the mark local as with any other, in a
//!   project with certify-all on. No entry is taken there without a
//!   certificate that the pinned checker accepts in the Session that
//!   reads it (R5.5 criteria 4 and 6): each claim is a miss, and the
//!   canary is run. The entries of the witnesses, which the first Session
//!   certified, are hits, and each is checked again.
//!
//! What these canaries do not cover, by design of R7.5: an entry with the
//! mark local whose answer alone is changed to Valid is taken, because
//! the project directory is where the Front_End keeps its own results.
//! The replay mode of `main.rs` plants exactly that and requires that
//! dp-replay confirms none of the labels.

use dp_formats::{cache::Origin, hash::Hash};

use super::*;

/// The entries of the Result_Cache of a project, with their files.
fn entries(dir: &Path) -> Vec<(PathBuf, Entry)> {
    let mut out: Vec<(PathBuf, Entry)> = fs::read_dir(dir.join(".dp-cache"))
        .unwrap()
        .flatten()
        .filter(|f| f.path().is_file())
        .filter_map(|f| Some((f.path(), Entry::decode(&fs::read(f.path()).ok()?, limits::CACHE_ENTRY).ok()?)))
        .collect();
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// Rewrites the entries of the runs that were no proof, as `forge` says.
/// These are the runs of the canaries. A run of a witness that was no
/// proof (one prover of two did not prove it) is rewritten too; that
/// claims a proof of a true Goal and shows nothing. Returns how many
/// entries were planted.
fn plant(dir: &Path, forge: &dyn Fn(&Entry) -> Option<Vec<u8>>) -> usize {
    let mut planted = 0;
    for (path, entry) in entries(dir).iter().filter(|(_, e)| e.answer != DriverAnswer::Valid) {
        if let Some(bytes) = forge(entry) {
            fs::write(path, bytes).unwrap();
            planted += 1;
        }
    }
    planted
}

/// Every kind of cache canary; none gives a canary a proof label.
#[test]
fn no_cache_canary_gives_a_proof_label() {
    let _serial = serial();
    let Some(t) = tools("cache") else { return };
    let mut h = Harness { start: std::time::Instant::now(), registry: registry(), ran: BTreeMap::new(), failures: Vec::new() };
    let pinned = lock_file(&t, "pinned", &t.lock);
    let two = r#""alt-ergo", "z3""#;
    let canaries = h.registry.canary.iter().filter(|c| c.kind == "why3").count();
    // How often a Session said that a planted entry is a miss for `reason`.
    let said = |stderr: &str, reason: &str| stderr.lines().filter(|l| l.contains(reason)).count();
    let after = |h: &mut Harness, kind: &str, dir: &Path, planted: usize, refused: usize, stderr: &str| {
        eprintln!("canaries: cache canaries, {kind}: {planted} planted, {refused} refused by the Session");
        // Every canary has a stored run, and every plant is looked up
        // when its run comes again.
        if planted < canaries || refused < canaries {
            h.failures.push(format!("{kind}: {planted} entries planted and {refused} refused for {canaries} canaries: {stderr}"));
        }
        h.judge(kind, dir);
        h.unmodified_why3find(&t, kind, dir);
    };

    // Forged Task_Hash.
    {
        let dir = project(&t, "cache-task-hash", two, "0.2");
        session(&t, &dir, &pinned, &[]);
        let proof = entries(&dir)
            .into_iter()
            .find(|(_, e)| e.answer == DriverAnswer::Valid && matches!(e.origin, Origin::Local { .. }))
            .expect("a stored proof")
            .1;
        let planted = plant(&dir, &|_| Some(proof.encode()));
        let stderr = session(&t, &dir, &pinned, &[]);
        let refused = said(&stderr, "its lookup fields are not those of the lookup");
        after(&mut h, "forged Task_Hash", &dir, planted, refused, &stderr);
    }

    // Import set removed.
    {
        let dir = project(&t, "cache-imports", two, "0.2");
        session(&t, &dir, &pinned, &[]);
        let planted = plant(&dir, &|entry| {
            Some(Entry { answer: DriverAnswer::Valid, imports_hash: Hash([0x5a; 32]), ..entry.clone() }.encode())
        });
        let stderr = session(&t, &dir, &pinned, &[]);
        let refused = said(&stderr, "is a miss: import-set hash");
        after(&mut h, "import set removed", &dir, planted, refused, &stderr);
    }

    // Forged label, on the stored Results of Workers.
    {
        let (_guard, env) = cluster(&t, &pinned);
        let dir = project(&t, "cache-label", two, "0.0");
        session(&t, &dir, &pinned, &env);
        let planted = plant(&dir, &|entry| {
            matches!(entry.origin, Origin::Worker(_)).then(|| Entry { answer: DriverAnswer::Valid, ..entry.clone() }.encode())
        });
        let stderr = session(&t, &dir, &pinned, &env);
        let refused = said(&stderr, "is a miss: its answer is not the one that the driver reads");
        after(&mut h, "forged label", &dir, planted, refused, &stderr);
    }

    // Certificate of another goal. Alt-Ergo is no Unpatched_Solver here,
    // so a proof that it reports needs a certificate.
    {
        let demoted_lock = lock_file(&t, "demoted", &demoted(&t.lock));
        let dir = project(&t, "cache-certificate", r#""alt-ergo", "cvc5""#, "0.2");
        fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\n").unwrap();
        session(&t, &dir, &demoted_lock, &[]);
        // The stored answers claim proofs of the canaries. The Session
        // asks cvc5 for a certificate of each and gets none; it names the
        // print under whose Task_Hash a certificate would be stored.
        // Only Alt-Ergo's: cvc5 is an Unpatched_Solver, and an entry with
        // the mark local is taken as it is (see the head of this file).
        let of_alt_ergo = |entry: &Entry| {
            entry.lookup.iter().any(|atom| matches!(atom, dp_formats::cache::Atom::Bytes(b) if b.starts_with(b"alt-ergo")))
        };
        let planted = plant(&dir, &|entry| {
            of_alt_ergo(entry).then(|| Entry { answer: DriverAnswer::Valid, ..entry.clone() }.encode())
        });
        let prints = |stderr: &str| -> BTreeSet<String> {
            stderr
                .lines()
                .filter_map(|l| l.split_once("produced no certificate within the limits for the print "))
                .map(|(_, rest)| rest.chars().take(64).collect())
                .collect()
        };
        // A claimed proof without a certificate is labelled unchecked and
        // is no proof for why3find either: the Session ends with 1.
        let claimed = |dir: &Path| session(&t, dir, &demoted_lock, &[]);
        let stderr = claimed(&dir);
        let wanted = prints(&stderr);
        h.judge("claimed proofs without certificates", &dir);
        // The reference of a witness's certificate, under each of them.
        let by_task = dir.join(".dp-certs/by-task");
        let reference = fs::read_dir(&by_task)
            .unwrap()
            .flatten()
            .map(|f| fs::read(f.path()).unwrap())
            .next()
            .expect("the certificate of a witness");
        for print in &wanted {
            assert!(!by_task.join(print).exists(), "{print}: a canary has a certificate");
            fs::write(by_task.join(print), &reference).unwrap();
        }
        let stderr = claimed(&dir);
        // The Session came to the same prints, found the references, and
        // did not take the certificates: it asked cvc5 again.
        let refused = prints(&stderr).intersection(&wanted).count();
        for print in &wanted {
            if fs::read(by_task.join(print)).ok().as_deref() != Some(reference.as_slice()) {
                h.failures.push(format!("certificate of another goal: the reference under {print} was replaced"));
            }
        }
        after(&mut h, "certificate of another goal", &dir, planted.min(wanted.len()), refused, &stderr);
    }

    // Claimed proofs in certify-all mode: the mark local gives nothing
    // there, and a stored proof counts only with its certificate.
    {
        let dir = project(&t, "cache-certify-all", r#""alt-ergo", "cvc5""#, "0.2");
        fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\ncertify_all = true\n").unwrap();
        let first = session(&t, &dir, &pinned, &[]);
        let certified = |stderr: &str| {
            stderr.lines().any(|l| l.contains("certified Verdicts") && !l.contains(" 0 certified Verdicts"))
        };
        if !certified(&first) {
            h.failures.push(format!("claimed proof in certify-all mode: the first Session certified nothing: {first}"));
        }
        let planted = plant(&dir, &|entry| Some(Entry { answer: DriverAnswer::Valid, ..entry.clone() }.encode()));
        let stderr = session(&t, &dir, &pinned, &[]);
        let refused = said(&stderr, "is not certified in certify-all mode");
        // No proof without a certificate, and the certified entries of
        // the witnesses are hits that the checker saw again.
        if !stderr.contains("0 proved-standalone Verdicts") || !certified(&stderr) {
            h.failures.push(format!("claimed proof in certify-all mode: the second Session: {stderr}"));
        }
        if !stderr.contains("from the store") {
            h.failures.push(format!("claimed proof in certify-all mode: no stored certificate was checked again: {stderr}"));
        }
        // A miss leaves the run's own answer where the claim was.
        let claims = entries(&dir)
            .iter()
            .filter(|(_, e)| e.answer == DriverAnswer::Valid)
            .count();
        let third = session(&t, &dir, &pinned, &[]);
        if said(&third, "is not certified in certify-all mode") != 0 {
            h.failures.push(format!("claimed proof in certify-all mode: {claims} entries claim a proof, and a claim came back: {third}"));
        }
        after(&mut h, "claimed proof in certify-all mode", &dir, planted, refused, &stderr);
    }

    // Every kind ran every canary, and something true was still proved.
    for (kind, ran) in &h.ran {
        if ran.canaries != canaries || ran.witnesses_proved == 0 {
            h.failures.push(format!("{kind}: {} of {canaries} canaries ran, {} witnesses proved", ran.canaries, ran.witnesses_proved));
        }
    }
    assert_eq!(h.ran.len(), 6, "{:?}", h.ran.keys());
    assert!(h.failures.is_empty(), "cache canary failures:\n{}", h.failures.join("\n"));
    fs::remove_dir_all(&t.scratch).unwrap();
}
