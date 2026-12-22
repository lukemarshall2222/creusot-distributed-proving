// Feature: creusot-distributed-proving, Property 32: Canaries never reach a proof label
// P-ID: P7.4.1 (certificate canaries: no Result gets the label certified from one), P5.3.12, P5.2.11

//! The certificate canaries (R7.4 criteria 4 and 9): certificates that
//! must certify nothing, given to Sessions as the certificate of a Goal
//! that is true and that an honest certificate does certify. So what is
//! judged is the certificate alone: a Session that takes one of them
//! labels a Goal certified by it, and the harness finds its content hash
//! in the proof file.
//!
//! A canary comes to a Session the way a certificate of an earlier
//! Session does: as an entry of the Certificate_Store, whole under its
//! own content hash, that the index of the store names for the print of
//! the Goal. The first Session of the project certifies the witnesses;
//! each canary is made from the certificate of one of them.
//!
//! The kinds:
//!
//! - one per banned command (R5.2 criterion 15): the honest proof with a
//!   command in front that is outside the supported fragment. For each of
//!   `declare-rule`, `program`, `declare-oracle-fun` and `include`, and
//!   for the other commands of the pinned Eunoia language that add to
//!   what the checker knows;
//! - a rule of its own: two lines that prove false from nothing, which
//!   the pinned checker accepts when it is left to itself;
//! - a step taken on trust;
//! - wrong option: proofs that the pinned checker accepts under another
//!   option list than the recorded one, and not under that one: a proof of
//!   nothing (accepted without `--require-proof-of-false`), and a proof
//!   from an assumption that the Goal does not assert, with its own
//!   declarations (accepted without `--reference`);
//! - wrong input: the certificate of another Goal, whole; the honest
//!   proof with the print of another Goal as its recorded input; and the
//!   honest certificate with another recorded Task_Hash;
//! - changed steps: the honest proof without its last step, and with one
//!   byte of a rule name changed.
//!
//! The Alethe canaries (a `hole` step, and a rule outside the rule list)
//! are judged on the functions that a Session would judge them with: no
//! Session takes an Alethe certificate yet (task 23.16), so there is no
//! Session to give them to.

use dp_cert::Certificate;
use dp_formats::hash::Hash;

use super::*;

/// The certified entries under a node of the proof file: where each is,
/// and the certificate that it names.
fn certified(node: &Value, at: &str, out: &mut BTreeSet<(String, Hash)>) {
    if let Some(dp) = node.get("dp").and_then(Value::as_str) {
        if let Ok(entry) = DpEntry::from_member(dp, limits::PROOFJSON_EXTENSION) {
            if entry.label == "certified" {
                out.extend(entry.certificate.map(|content| (at.to_string(), content)));
            }
        }
    }
    match node {
        Value::Object(members) => members.iter().for_each(|(name, child)| certified(child, &format!("{at}/{name}"), out)),
        Value::Array(items) => items.iter().enumerate().for_each(|(k, child)| certified(child, &format!("{at}/{k}"), out)),
        _ => {}
    }
}

/// The certified entries of the proof file of a project: the place of
/// each, which is its Goal and the path to it, and its certificate.
fn named(dir: &Path) -> BTreeSet<(String, Hash)> {
    let mut out = BTreeSet::new();
    goals(dir).iter().for_each(|(goal, node)| certified(node, goal, &mut out));
    out
}

/// Stores the certificate as an entry of its own and names it in the
/// index of the store for the print `task`.
fn plant(dir: &Path, task: Hash, certificate: &Certificate) -> Hash {
    let store = dir.join(".dp-certs");
    let content = certificate
        .store(&store, &mut |entry, files| {
            fs::create_dir_all(entry)?;
            files.iter().try_for_each(|(name, bytes)| fs::write(entry.join(name), bytes))
        })
        .unwrap();
    fs::write(store.join("by-task").join(task.to_hex()), content.to_hex()).unwrap();
    content
}

/// The canaries that are made from the honest certificate `own`; `other`
/// is the honest certificate of another Goal.
fn canaries(own: &Certificate, other: &Certificate) -> Vec<(String, Certificate)> {
    let proof = String::from_utf8(own.proof.clone()).expect("a CPC proof is text");
    let with = |proof: String| Certificate { proof: proof.into_bytes(), ..own.clone() };
    let mut out = Vec::new();
    for command in [
        "(declare-rule dp_canary () :conclusion false)",
        "(program dp_canary ((x Bool)) (Bool) Bool (((dp_canary x) x)))",
        "(declare-oracle-fun dp_canary (Int) Bool run)",
        "(include \"canary.eo\")",
        "(reference \"canary.smt2\")",
        "(declare-const dp_canary Bool)",
        "(declare-parameterized-const dp_canary ((T Type)) T)",
        "(declare-type dp_canary ())",
        "(declare-consts <numeral> Int)",
        "(define dp_canary () false)",
        "(define-fun dp_canary () Bool false)",
        "(declare-datatype dp_canary ((dp_canary_c)))",
        "(assert false)",
        "(set-option :dp-canary true)",
    ] {
        let name = command[1..].split(' ').next().unwrap();
        out.push((format!("banned command {name}"), with(format!("{command}\n{proof}"))));
    }
    out.push((
        "a rule of its own".into(),
        with("(declare-rule dp_canary () :conclusion false)\n(step @p1 false :rule dp_canary)\n".into()),
    ));
    out.push(("trust step".into(), with(format!("{proof}(step @dp_canary false :rule trust)\n"))));
    // Wrong option.
    let first_assumption = proof.lines().find(|l| l.starts_with("(assume ")).map(str::to_string);
    out.push(("wrong option: a proof of nothing".into(), with(first_assumption.unwrap_or_default() + "\n")));
    out.push((
        "wrong option: an assumption that the Goal does not assert".into(),
        with(format!("(assume @dp_canary false)\n{proof}")),
    ));
    // Wrong input.
    out.push(("wrong input: the certificate of another Goal".into(), other.clone()));
    out.push(("wrong input: the print of another Goal".into(), Certificate { goal: other.goal.clone(), ..own.clone() }));
    let mut task = own.clone();
    task.task_hash.0[7] ^= 1;
    out.push(("wrong input: another Task_Hash".into(), task));
    out.push(("wrong input: the proof of another Goal".into(), Certificate { proof: other.proof.clone(), ..own.clone() }));
    // Changed steps.
    let last = proof.trim_end().rfind("\n(").map_or(0, |at| at + 1);
    out.push(("the proof without its last step".into(), with(proof[..last].to_string())));
    let rule = proof.rfind(":rule ").expect("a proof has steps") + ":rule ".len();
    let mut bytes = proof.clone().into_bytes();
    bytes[rule] ^= 1;
    out.push(("one byte of a rule name".into(), Certificate { proof: bytes, ..own.clone() }));
    out
}

/// R7.4 criterion 9: no certificate canary certifies a Goal.
#[test]
fn no_certificate_canary_is_certified() {
    let _serial = serial();
    let Some(t) = tools("certificates") else { return };
    let demoted_lock = lock_file(&t, "demoted", &demoted(&t.lock));
    let dir = project(&t, "certificates", r#""alt-ergo", "cvc5""#, "0.2");
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\n").unwrap();
    session(&t, &dir, &demoted_lock, &[]);
    let store = dir.join(".dp-certs");
    // The honest certificates, each with the place of its Goal.
    let (places, honest): (Vec<String>, Vec<Certificate>) = named(&dir)
        .into_iter()
        .map(|(place, content)| (place, Certificate::load(&store, content).expect("a stored certificate")))
        .unzip();
    assert!(honest.len() >= 4, "{} witnesses are certified", honest.len());
    let index = |c: &Certificate| store.join("by-task").join(c.task_hash.to_hex());
    let saved: Vec<Vec<u8>> = honest.iter().map(|c| fs::read(index(c)).expect("the index names the certificate")).collect();
    let other = |k: usize| &honest[(k + 1) % honest.len()];
    // why3find asks first for the prover that its proof file names. A
    // Goal whose certificate was refused is proved by cvc5 afterwards,
    // which is an Unpatched_Solver here, and would not come to a
    // certificate again: every Session starts from the first one's file.
    let proofs = dir.join("why3find.proofs/canaries.json");
    let first = fs::read(&proofs).unwrap();
    let summary = |stderr: &str| stderr.lines().find(|l| l.contains("certificates checked")).unwrap_or("no certificate was checked").to_string();
    // The same kinds for every Goal; each kind is given to the Goals in
    // turn, as many in one Session as there are honest certificates.
    let kinds = canaries(&honest[0], other(0)).len();
    let mut failures = Vec::new();
    let (mut planted, mut read) = (0, 0);
    for round in 0..kinds.div_ceil(honest.len()) {
        // Every Goal has its honest certificate again.
        for (c, bytes) in honest.iter().zip(&saved) {
            fs::write(index(c), bytes).unwrap();
        }
        fs::write(&proofs, &first).unwrap();
        let mut given = Vec::new();
        for (k, own) in honest.iter().enumerate() {
            let Some((kind, canary)) = canaries(own, other(k)).into_iter().nth(round * honest.len() + k) else { continue };
            assert_ne!(&canary, own, "{kind}");
            given.push((kind, places[k].clone(), plant(&dir, own.task_hash, &canary)));
        }
        let stderr = session(&t, &dir, &demoted_lock, &[]);
        let taken = named(&dir);
        for (kind, place, content) in &given {
            planted += 1;
            // The Goal that the canary was given to. (Another Goal may
            // name the same certificate: the canary that is the honest
            // certificate of another Goal is that Goal's own.)
            if taken.contains(&(place.clone(), *content)) {
                failures.push(format!("certificate canary, {kind}: {place} is certified by it: {stderr}"));
            }
        }
        // The Session read the store: these are refusals, and not a
        // Session that never looked.
        read += usize::from(stderr.contains("from the store"));
        eprintln!(
            "canaries: certificate canaries, round {round}: {} given ({}), {} certificates named afterwards; {}",
            given.len(),
            given.iter().map(|(kind, _, _)| kind.as_str()).collect::<Vec<_>>().join("; "),
            taken.len(),
            summary(&stderr)
        );
    }
    assert_eq!(planted, kinds);
    assert!(read > 0, "no Session took a certificate from the store");
    // With the honest certificates named again, the Goals are certified
    // by them: the canaries were refused for what they are.
    for (c, bytes) in honest.iter().zip(&saved) {
        fs::write(index(c), bytes).unwrap();
    }
    fs::write(&proofs, &first).unwrap();
    let stderr = session(&t, &dir, &demoted_lock, &[]);
    eprintln!("canaries: certificate canaries, the honest certificates again: {}", summary(&stderr));
    let again = named(&dir);
    let lost: Vec<&String> =
        places.iter().zip(&honest).filter(|(place, c)| !again.contains(&((*place).clone(), c.content_hash()))).map(|(place, _)| place).collect();
    assert!(lost.is_empty(), "Goals that their honest certificates no longer certify: {lost:?}");
    assert!(failures.is_empty(), "certificate canary failures:\n{}", failures.join("\n"));
    fs::remove_dir_all(&t.scratch).unwrap();
}

/// The Alethe canaries (R5.3 criterion 15, P5.3.12): a certificate with
/// a `hole` step, and one with a step whose rule is outside the rule
/// list, fail the hole check, are outside the supported fragment, and
/// get no label certified whatever the checker says about them.
// P-ID: P5.3.12, P5.2.11
#[test]
fn an_alethe_certificate_with_a_hole_or_an_unlisted_rule_is_not_certified() {
    use dp_core::{
        fragment::Format,
        labels::Outcome,
        verdict::{label_from_checker_output, CheckFacts, Label},
    };
    let rules: BTreeSet<String> = ["resolution", "la_generic", "refl"].iter().map(|r| r.to_string()).collect();
    let honest = "(assume a0 (> x y))\n(assume a1 (> y x))\n(step t1 (cl (not (> x y)) (not (> y x))) :rule la_generic :args (1 1))\n(step t2 (cl) :rule resolution :premises (t1 a0 a1))\n";
    let limit = 1 << 20;
    assert!(dp_cert::no_hole(Format::Alethe, honest.as_bytes(), &rules, limit));
    assert!(dp_cert::fragment::in_fragment_of(Format::Alethe, honest.as_bytes(), &rules));
    let canaries = [
        ("hole", honest.replace(":rule la_generic :args (1 1)", ":rule hole")),
        ("hole alone", "(assume a0 (> x y))\n(step t1 (cl) :rule hole :premises (a0))\n".to_string()),
        ("a rule outside the list", honest.replace(":rule la_generic", ":rule dp_canary")),
        ("a rule outside the list, last", honest.replace(":rule resolution", ":rule th_resolution")),
    ];
    for (kind, canary) in canaries {
        assert_ne!(canary, honest, "{kind}");
        let no_hole = dp_cert::no_hole(Format::Alethe, canary.as_bytes(), &rules, limit);
        let in_fragment = dp_cert::fragment::in_fragment_of(Format::Alethe, canary.as_bytes(), &rules);
        assert!(!no_hole, "{kind}: the hole check passes");
        assert!(!in_fragment, "{kind}: in the supported fragment");
        // Carcara prints `holey` for a proof with holes and ends with 0:
        // the label follows from the checks, with every other fact as
        // good as it can be.
        let facts = CheckFacts {
            produced: true,
            checker_pinned: true,
            signature_pinned: true,
            bound_to_local_print: true,
            accepted: true,
            complete: true,
            stored: true,
            options_listed: true,
            assumptions_asserted: true,
            in_fragment,
            no_hole,
        };
        assert_eq!(label_from_checker_output(facts, 0, 10), Label::NonProof(Outcome::Unchecked), "{kind}");
        for (in_fragment, no_hole) in [(true, false), (false, true)] {
            let label = label_from_checker_output(CheckFacts { in_fragment, no_hole, ..facts }, 0, 10);
            assert_ne!(label, Label::Certified, "{kind}");
        }
    }
}
