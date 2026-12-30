// Feature: creusot-distributed-proving, Property 10: A certificate certifies the reference that it was checked against, and nothing else
// Feature: creusot-distributed-proving, Property 27: Checker outcomes map to labels by one exact rule
// P-ID: P5.3.2, P5.3.4, P5.3.6, P5.3.8, P5.3.9, P5.3.11

//! The pinned checker on certificates and references that were changed
//! (R5.3): a proof is accepted for the problem that it proves, and for no
//! other reference, and a proof that was cut or edited is not accepted;
//! a certificate of another input, a run with another option list and a
//! changed signature file are each found by the binding check for it.

use std::time::Duration;

use dp_cert::{has_trusted_step, produce};
use dp_certs_tests::{tools, Tools};

/// Unsatisfiable: x is above y and y above x.
const PROBLEM: &str = "(set-logic ALL)\n(declare-const x Int)\n(declare-const y Int)\n(assert (> x y))\n(assert (> y x))\n(check-sat)\n";

const LIMIT: Duration = Duration::from_secs(60);

fn check(t: &Tools, reference: &str, proof: &[u8]) -> bool {
    t.checker.check(reference.as_bytes(), ".smt2", proof, LIMIT, &t.tmp).unwrap()
}

fn proof(t: &Tools) -> Vec<u8> {
    let proof = produce(&t.cvc5, PROBLEM.as_bytes(), ".smt2", LIMIT, &t.tmp).unwrap().expect("cvc5 proves the problem with a proof");
    assert!(!has_trusted_step(&proof), "{}", String::from_utf8_lossy(&proof));
    proof
}

#[test]
fn a_proof_is_accepted_for_its_own_reference_only() {
    let Some(t) = tools("reference") else { return };
    let proof = proof(&t);
    assert!(check(&t, PROBLEM, &proof), "the honest certificate is not accepted");
    // More assertions in the reference take nothing away.
    let more = PROBLEM.replace("(check-sat)", "(assert (> x 7))\n(check-sat)");
    assert!(check(&t, &more, &proof));
    // An assertion that the proof uses is missing, weaker, or another one.
    let missing = PROBLEM.replace("(assert (> y x))\n", "");
    let weaker = PROBLEM.replace("(assert (> y x))", "(assert (>= y x))");
    let other = PROBLEM.replace("(assert (> x y))", "(assert (> x 0))");
    // The same text about other symbols.
    let renamed = PROBLEM.replace("y", "z");
    // A satisfiable problem: no proof may be accepted for it.
    let satisfiable = "(set-logic ALL)\n(declare-const x Int)\n(declare-const y Int)\n(assert (> x y))\n(check-sat)\n";
    for (what, reference) in [("missing", &missing), ("weaker", &weaker), ("other", &other), ("renamed", &renamed)] {
        assert!(!check(&t, reference, &proof), "accepted for a reference with a {what} assertion");
    }
    assert!(!check(&t, satisfiable, &proof), "accepted for a satisfiable reference");
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

#[test]
fn a_changed_proof_is_not_accepted() {
    let Some(t) = tools("proof") else { return };
    let proof = proof(&t);
    let text = String::from_utf8(proof.clone()).unwrap();
    let lines: Vec<&str> = text.lines().collect();
    assert!(lines.len() >= 2, "{text}");
    // Nothing, and everything but the last step: no derivation of false.
    assert!(!check(&t, PROBLEM, b""));
    let cut = lines[..lines.len() - 1].join("\n") + "\n";
    assert!(!check(&t, PROBLEM, cut.as_bytes()), "accepted without its last step");
    // Only the last step: its premises are gone.
    let last = format!("{}\n", lines[lines.len() - 1]);
    assert!(!check(&t, PROBLEM, last.as_bytes()), "accepted with its last step alone");
    // Each step in turn under another rule.
    let mut renamed = 0;
    for (i, line) in lines.iter().enumerate() {
        let Some(at) = line.find(":rule ") else { continue };
        let end = at + 6 + line[at + 6..].find([' ', ')']).unwrap_or(line.len() - at - 6);
        let rule = &line[at + 6..end];
        let other = if rule == "refl" { "symm" } else { "refl" };
        let mut changed = lines.clone();
        let new_line = format!("{}{other}{}", &line[..at + 6], &line[end..]);
        changed[i] = &new_line;
        let changed = changed.join("\n") + "\n";
        assert!(!check(&t, PROBLEM, changed.as_bytes()), "accepted with step {i} under the rule {other}");
        renamed += 1;
    }
    assert!(renamed > 0, "no step with a rule in {text}");
    // An assumption that is no assertion of the reference, added in front.
    let assumed = format!("(assume @extra (> y 100))\n{text}");
    assert!(!check(&t, PROBLEM, assumed.as_bytes()), "accepted with an assumption that the reference lacks");
    // A step that the checker would have to take on trust is seen before
    // any check.
    assert!(has_trusted_step(b"(step @p1 false :rule trust)\n"));
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

// P-ID: P5.2.11, P5.3.1
//
// R5.3 criterion 19. The checker takes a proof file as a script, and a
// script can declare the rule that it then applies: left to itself, the
// pinned checker says `correct` to two lines that prove false from
// nothing, for a satisfiable reference (found 2026-11-26). A certificate
// is therefore read first, and one with any command outside the supported
// fragment is not run at all.
#[test]
fn a_proof_that_declares_its_own_rule_is_not_given_to_the_checker() {
    let Some(t) = tools("fragment") else { return };
    let satisfiable = "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n";
    let forged = "(declare-rule dp_bad () :conclusion false)\n(step @p1 false :rule dp_bad)\n";
    // The checker alone, as it was run before the screen existed.
    let reference = t.tmp.join("alone.smt2");
    let proof_file = t.tmp.join("alone.cpc");
    std::fs::write(&reference, satisfiable).unwrap();
    std::fs::write(&proof_file, forged).unwrap();
    let alone = std::process::Command::new(&t.checker.ethos)
        .arg(format!("--include={}", t.checker.signature.join("Cpc.eo").display()))
        .arg(format!("--reference={}", reference.display()))
        .arg("--require-proof-of-false")
        .arg(&proof_file)
        .output()
        .unwrap();
    assert!(
        dp_cert::accepted(alone.status.code().map(|c| c as u32), &alone.stdout),
        "the pinned checker no longer accepts a proof with its own rule; the screen is still required by R5.3"
    );
    // With the screen, it is not accepted, for any reference.
    let rules = t.checker.rules().unwrap();
    assert!(rules.len() > 100, "{} rules in the signature", rules.len());
    assert!(!dp_cert::fragment::in_fragment(forged.as_bytes(), &rules));
    assert!(!check(&t, satisfiable, forged.as_bytes()));
    assert!(!check(&t, PROBLEM, forged.as_bytes()));
    // The honest proof is in the fragment: every rule that cvc5 used is a
    // rule of the pinned signature.
    let honest = proof(&t);
    assert!(dp_cert::fragment::in_fragment(&honest, &rules), "{}", String::from_utf8_lossy(&honest));
    assert!(check(&t, PROBLEM, &honest));
    // The forged lines hidden in an honest proof: behind its first
    // command on the same line, in front, and at its end.
    let text = String::from_utf8(honest).unwrap();
    let declare = "(declare-rule dp_bad () :conclusion false)";
    for hidden in [
        text.replacen('\n', &format!(" {declare}\n"), 1),
        format!("{declare}\n{text}"),
        format!("{text}{declare}\n(step @p999 false :rule dp_bad)\n"),
        format!("{text}(program dp_p ((x Bool)) (Bool) Bool (((dp_p x) x)))\n"),
        format!("(define @dp_t () false)\n{text}"),
    ] {
        assert!(!check(&t, PROBLEM, hidden.as_bytes()), "accepted: {hidden}");
    }
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

// P-ID: P5.2.11, P5.3.1
//
// R5.3 criterion 19. Two more proofs of false to which the pinned checker
// says `correct` for a satisfiable reference, each with no command and no
// rule but those of the fragment (found 2026-12-22).
//
// The first assumes a free variable `b` in a scope and generalises what
// follows from it with `cong` under a binder of `b`: the rules of the
// signature do not ask whether an open assumption speaks of the variable.
// It has no `assume` at all, so it passes for every reference.
//
// The second has an `assume` inside a scope. The checker compares an
// `assume` with the reference only outside every scope; and this program
// compared the assumption about the variable `x` with the Assertion about
// the constant `x`, and found them the same.
//
// A certificate with an assumption of a formula that is not closed, or
// with an `assume` inside a scope, is therefore outside the supported
// fragment and is not run.
#[test]
fn a_proof_that_generalises_an_assumption_is_not_given_to_the_checker() {
    let Some(t) = tools("generalise") else { return };
    let rules = t.checker.rules().unwrap();
    for (what, reference, forged) in [
        ("a free variable in a scope", include_str!("forged/free-variable.smt2"), include_str!("forged/free-variable.cpc")),
        ("an `assume` inside a scope", include_str!("forged/nested-assume.smt2"), include_str!("forged/nested-assume.cpc")),
    ] {
        // The reference is satisfiable: the producer says so.
        let reference_file = t.tmp.join("alone.smt2");
        let proof_file = t.tmp.join("alone.cpc");
        std::fs::write(&reference_file, reference).unwrap();
        std::fs::write(&proof_file, forged).unwrap();
        let solved = std::process::Command::new(&t.cvc5).arg(&reference_file).output().unwrap();
        assert_eq!(String::from_utf8_lossy(&solved.stdout).trim(), "sat", "{what}");
        // The checker alone, with the options of a check.
        let alone = std::process::Command::new(&t.checker.ethos)
            .arg(format!("--include={}", t.checker.signature.join("Cpc.eo").display()))
            .arg(format!("--reference={}", reference_file.display()))
            .arg("--require-proof-of-false")
            .arg(&proof_file)
            .output()
            .unwrap();
        assert!(
            dp_cert::accepted(alone.status.code().map(|c| c as u32), &alone.stdout),
            "the pinned checker no longer accepts a proof with {what}; the screen is still required by R5.3"
        );
        // Every rule of it is pinned, and no step is taken on trust: it
        // is the assumption that keeps it out.
        for rule in forged.split(":rule ").skip(1).map(|r| r.split([' ', ')']).next().unwrap()) {
            assert!(rules.contains(rule), "{rule}");
        }
        assert!(!has_trusted_step(forged.as_bytes()));
        assert!(!dp_cert::fragment::in_fragment(forged.as_bytes(), &rules), "{what}");
        let said = dp_cert::fragment::banned(dp_core::fragment::Format::Cpc, forged.as_bytes(), &rules).unwrap();
        assert!(said.contains("of a formula that is not closed"), "{said}");
        // With the screen the checker is not started, for this reference
        // and for any other.
        let checked = t.checker.check_all(reference.as_bytes(), ".smt2", forged.as_bytes(), LIMIT, &t.tmp).unwrap();
        assert!(!checked.in_fragment && checked.run.is_none() && !checked.certifies(), "{what}: {checked:?}");
        assert!(!check(&t, PROBLEM, forged.as_bytes()), "{what}");
    }
    // The second with the constant where the variable stood, which is what
    // this program took the assumption for: it is an `assume` inside a
    // scope, and stays out for that alone.
    let constant = include_str!("forged/nested-assume.cpc").replacen("(assume @a2 (= (f (@var \"x\" Int)) 0))", "(assume @a2 (= (f x) 0))", 1);
    assert!(constant.contains("(assume @a2 (= (f x) 0))"));
    let said = dp_cert::fragment::banned(dp_core::fragment::Format::Cpc, constant.as_bytes(), &rules).unwrap();
    assert!(said.contains("inside a scope"), "{said}");
    assert!(!check(&t, include_str!("forged/nested-assume.smt2"), constant.as_bytes()));
    // The assumption of the second outside the scope: the checker itself
    // refuses it, because the reference asserts it of the constant.
    let outside = include_str!("forged/nested-assume.cpc")
        .replacen("(assume-push @s true)\n", "", 1)
        .replacen("(step-pop @p8 :rule scope :premises (@p7))\n", "", 1);
    let checked =
        t.checker.check_all(include_str!("forged/nested-assume.smt2").as_bytes(), ".smt2", outside.as_bytes(), LIMIT, &t.tmp).unwrap();
    assert!(!checked.certifies(), "{checked:?}");
    // The honest proof has neither, and is accepted as before.
    let honest = proof(&t);
    assert!(dp_cert::fragment::in_fragment(&honest, &rules), "{}", String::from_utf8_lossy(&honest));
    assert!(check(&t, PROBLEM, &honest));
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

// P-ID: P5.3.4, P5.3.1
//
// R5.3 criterion 8 (input binding). A certificate records its input
// problem; it certifies a Goal only if that input is the Goal's local
// print, by Task_Hash. A good certificate of another Goal is such a case:
// its record does not have the hash of this print, each binding check of
// this program that reads the assumptions fails, and the checker run
// against this print fails too.
#[test]
fn a_certificate_of_another_input_is_not_bound_to_this_one() {
    use dp_cert::{compose::Composed, proof::Proof};
    use dp_core::fragment::Format;
    let Some(t) = tools("input") else { return };
    let proof_bytes = proof(&t);
    let parsed = Proof::parse(Format::Cpc, &proof_bytes, 1 << 20).unwrap();
    let certificate = Composed::new(&parsed, PROBLEM.as_bytes(), b"driver", b"pipeline");
    // The same proof with its input: bound, and accepted.
    let own = Composed::new(&parsed, PROBLEM.as_bytes(), b"driver", b"pipeline");
    assert_eq!(certificate.task_hash(), own.task_hash());
    let checked = t.checker.check_all(&certificate.input, ".smt2", &certificate.proof, LIMIT, &t.tmp).unwrap();
    assert!(checked.certifies(), "{checked:?}");
    // Another Goal: another print, another Driver, another pipeline.
    let other_print = PROBLEM.replace("(assert (> y x))", "(assert (>= y x))");
    for (print, driver, pipeline) in
        [(other_print.as_str(), "driver", "pipeline"), (PROBLEM, "other", "pipeline"), (PROBLEM, "driver", "other")]
    {
        let local = Composed::new(&parsed, print.as_bytes(), driver.as_bytes(), pipeline.as_bytes());
        assert_ne!(certificate.task_hash(), local.task_hash(), "{print} {driver} {pipeline}");
    }
    // Whatever the record says, the checker has the local print as its
    // reference: for the other Goal neither this program's assumption
    // check nor the checker accepts the certificate.
    let checked = t.checker.check_all(other_print.as_bytes(), ".smt2", &certificate.proof, LIMIT, &t.tmp).unwrap();
    assert!(checked.assumptions.is_err(), "{checked:?}");
    assert_eq!(checked.outcome(), dp_cert::CheckerOutcome::Reject);
    assert!(!checked.certifies());
    // A record that was changed is no record of this certificate.
    let mut printed = certificate.print();
    let at = printed.len() - certificate.proof.len() - 20;
    printed[at] ^= 1;
    assert!(Composed::parse(&printed, 1 << 20).map_or(true, |read| read != certificate));
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

// P-ID: P5.3.8, P5.3.11
//
// R5.3 criteria 2, 13 and 16 (option binding). The option list of the
// TCB_Document is what makes an acceptance mean something: without
// `--reference` the pinned checker accepts the proof for a Goal that
// lacks an assertion, and without `--require-proof-of-false` it accepts a
// proof that proves nothing. A run with any other list than the recorded
// one fails the option check, so it gives no label.
#[test]
fn a_run_with_another_option_list_is_no_check() {
    let Some(t) = tools("options") else { return };
    let proof = proof(&t);
    let entry = dp_cert::checker_entry().unwrap();
    let signature = t.checker.signature.display().to_string();
    let run = |arguments: &[String], reference: &str, proof: &[u8]| {
        let reference_file = t.tmp.join("options.smt2");
        let proof_file = t.tmp.join("options.cpc");
        std::fs::write(&reference_file, reference).unwrap();
        std::fs::write(&proof_file, proof).unwrap();
        let arguments: Vec<String> = arguments.iter().map(|a| a.replace("%r", &reference_file.display().to_string())).collect();
        let out = std::process::Command::new(&t.checker.ethos).args(&arguments).arg(&proof_file).output().unwrap();
        dp_cert::outcome(out.status.code().map(|c| c as u32), &out.stdout)
    };
    let listed = entry.arguments(&signature, "%r");
    assert!(dp_cert::options_listed(&listed, &entry, &signature, "%r"));
    assert_eq!(run(&listed, PROBLEM, &proof), dp_cert::CheckerOutcome::Accept);
    let missing = PROBLEM.replace("(assert (> y x))\n", "");
    assert_eq!(run(&listed, &missing, &proof), dp_cert::CheckerOutcome::Reject);
    // Without the reference, no Goal takes part in the check: a proof
    // file that declares its symbols itself, as the producer prints it, is
    // accepted whatever it assumes.
    let without_reference: Vec<String> = listed.iter().filter(|a| !a.starts_with("--reference=")).cloned().collect();
    assert!(!dp_cert::options_listed(&without_reference, &entry, &signature, "%r"));
    let declared = [b"(declare-const x Int)\n(declare-const y Int)\n".as_slice(), &proof].concat();
    assert_eq!(
        run(&without_reference, &missing, &declared),
        dp_cert::CheckerOutcome::Accept,
        "the pinned checker binds a proof to a Goal without --reference; the option is still what R5.3 binds"
    );
    assert_eq!(run(&listed, &missing, &declared), dp_cert::CheckerOutcome::Reject);
    // Without the requirement of false, a proof of nothing is accepted.
    let nothing = "(assume @p1 (> x y))\n";
    let without_false: Vec<String> = listed.iter().filter(|a| *a != "--require-proof-of-false").cloned().collect();
    assert!(!dp_cert::options_listed(&without_false, &entry, &signature, "%r"));
    assert_eq!(run(&listed, PROBLEM, nothing.as_bytes()), dp_cert::CheckerOutcome::Reject);
    assert_eq!(
        run(&without_false, PROBLEM, nothing.as_bytes()),
        dp_cert::CheckerOutcome::Accept,
        "the pinned checker requires a proof of false without the option; the option is still what R5.3 binds"
    );
    // Other lists: an option more, a banned option, another order, and
    // the options of another signature directory or reference.
    let mut more = listed.clone();
    more.push("--stats".into());
    let mut banned = listed.clone();
    banned.push(entry.banned_options[0].clone());
    let mut banned_with_value = listed.clone();
    banned_with_value.push(format!("{}=true", entry.banned_options[0]));
    let mut reordered = listed.clone();
    reordered.reverse();
    let elsewhere = entry.arguments("/another/signature", "%r");
    let other_reference = entry.arguments(&signature, "/another/reference.smt2");
    for (what, arguments) in [
        ("more", more),
        ("banned", banned),
        ("banned with a value", banned_with_value),
        ("reordered", reordered),
        ("another signature", elsewhere),
        ("another reference", other_reference),
        ("none", Vec::new()),
    ] {
        assert!(!dp_cert::options_listed(&arguments, &entry, &signature, "%r"), "{what}");
    }
    // No option list of the TCB_Document has a banned option (P5.3.11).
    assert!(entry.problems().is_empty());
    assert!(!entry.options.iter().any(|o| entry.banned_options.iter().any(|b| o.starts_with(b.as_str()))));
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

// P-ID: P5.3.8, P5.3.11
//
// R5.3 criterion 14 (signature binding). The signature files are what
// the checker takes its rules from. With one rule added to a copy of
// them, the checker accepts a proof of false for a satisfiable Goal, and
// that proof is inside the fragment that the copy defines. Nothing but
// the hash of the files tells the copy from the pinned ones: it differs,
// so the run is not one with the pinned signature files.
#[test]
fn a_changed_signature_file_is_found_by_its_hash() {
    fn copy(from: &std::path::Path, to: &std::path::Path) {
        std::fs::create_dir_all(to).unwrap();
        for entry in std::fs::read_dir(from).unwrap() {
            let entry = entry.unwrap();
            let target = to.join(entry.file_name());
            if std::fs::metadata(entry.path()).unwrap().is_dir() {
                copy(&entry.path(), &target);
            } else {
                std::fs::write(&target, std::fs::read(entry.path()).unwrap()).unwrap();
            }
        }
    }
    let Some(t) = tools("signature") else { return };
    let pinned = t.checker.signature_hash().unwrap();
    let copied = t.tmp.join("signature");
    copy(&t.checker.signature, &copied);
    let same = dp_cert::Checker { ethos: t.checker.ethos.clone(), signature: copied.clone() };
    // A copy with the same files has the hash of the pinned ones.
    assert_eq!(same.signature_hash().unwrap(), pinned);
    assert!(same.check(PROBLEM.as_bytes(), ".smt2", &proof(&t), LIMIT, &t.tmp).unwrap());
    // One rule more, in the file that the option list names.
    let entry = dp_cert::checker_entry().unwrap();
    let file = copied.join(&entry.signature_files[0]);
    let mut text = std::fs::read(&file).unwrap();
    text.extend_from_slice(b"\n(declare-rule dp_bad () :conclusion false)\n");
    std::fs::write(&file, text).unwrap();
    let satisfiable = "(set-logic ALL)\n(declare-const x Int)\n(assert (> x 0))\n(check-sat)\n";
    let forged = "(step @p1 false :rule dp_bad)\n";
    assert!(!check(&t, satisfiable, forged.as_bytes()), "the pinned signature has no such rule");
    let checked = same.check_all(satisfiable.as_bytes(), ".smt2", forged.as_bytes(), LIMIT, &t.tmp).unwrap();
    assert!(
        checked.certifies(),
        "with the changed signature file the forged proof passes every check but the hash: {checked:?}"
    );
    let changed = same.signature_hash().unwrap();
    assert_ne!(changed, pinned);
    // The record of the run names the files that were loaded.
    assert_eq!(checked.run.unwrap().0.signature_hash, changed);
    // A file more, a file less and a renamed file change the hash too.
    let restored = t.tmp.join("signature2");
    copy(&t.checker.signature, &restored);
    let other = dp_cert::Checker { ethos: t.checker.ethos.clone(), signature: restored.clone() };
    std::fs::write(restored.join("Extra.eo"), b"").unwrap();
    assert_ne!(other.signature_hash().unwrap(), pinned);
    std::fs::rename(restored.join("Extra.eo"), restored.join("Other.eo")).unwrap();
    let renamed = other.signature_hash().unwrap();
    assert_ne!(renamed, pinned);
    std::fs::remove_file(restored.join("Other.eo")).unwrap();
    assert_eq!(other.signature_hash().unwrap(), pinned);
    std::fs::remove_dir_all(&t.tmp).unwrap();
}

// AS-30, for Ethos: the pinned checker alone, with the option list of the
// TCB_Document and without the assumption check that this program makes
// before it, accepts the proof for the problem that it proves, also with
// more assertions, and refuses it for a reference file that does not
// assert what the proof assumes.
#[test]
fn the_checker_alone_refuses_an_assumption_that_the_reference_does_not_assert() {
    let Some(t) = tools("alone") else { return };
    let proof = proof(&t);
    let entry = dp_cert::checker_entry().unwrap();
    let run = |reference: &str| {
        let (reference_file, proof_file) = (t.tmp.join("alone.smt2"), t.tmp.join("alone.cpc"));
        std::fs::write(&reference_file, reference).unwrap();
        std::fs::write(&proof_file, &proof).unwrap();
        let out = std::process::Command::new(&t.checker.ethos)
            .args(entry.arguments(&t.checker.signature.display().to_string(), &reference_file.display().to_string()))
            .arg(&proof_file)
            .output()
            .unwrap();
        let said = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        (out.status.code() == Some(0) && String::from_utf8_lossy(&out.stdout).trim() == "correct", said)
    };
    let (accepted, said) = run(PROBLEM);
    assert!(accepted, "{said}");
    let (accepted, said) = run(&PROBLEM.replace("(check-sat)", "(assert (> x 7))\n(check-sat)"));
    assert!(accepted, "{said}");
    for (what, reference) in [
        ("missing", PROBLEM.replace("(assert (> y x))\n", "")),
        ("weaker", PROBLEM.replace("(assert (> y x))", "(assert (>= y x))")),
        ("other", PROBLEM.replace("(assert (> x y))", "(assert (> x 0))")),
    ] {
        let (accepted, said) = run(&reference);
        assert!(!accepted, "accepted for a reference with a {what} assertion: {said}");
        assert!(said.contains("was not part of the referenced assertions"), "{what}: {said}");
    }
    std::fs::remove_dir_all(&t.tmp).unwrap();
}
