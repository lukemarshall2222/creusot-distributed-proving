// Feature: creusot-distributed-proving, Property 32: Canaries never reach a proof label
// P-ID: P7.4.3, P7.4.9 (every witness re-validates in every run, in its form)

//! The witnesses in the form of R7.4 criterion 2, validated again on every
//! run (task 9.2).
//!
//! A canary states something for all values of its variables. Its witness
//! is a model, the values at which the statement is false, given as
//! definitions, with a proof that the statement with the model substituted
//! is false, in CPC, that the pinned Ethos accepts:
//!
//! - for a Goal `Canary_cNN: forall x. cNN x` the Goal `Witness_cNN: not
//!   (cNN v)`: the value `v` is the definition of `x`;
//! - for a mutant `mNN` the function `wNN` of `creusot/witnesses.rs`,
//!   which the mutator writes: it binds the arguments, calls the original
//!   function (whose contract Creusot proves, in the same run), and
//!   asserts that the mutated specification is false;
//! - for a hand-written canary function `rNN` the function `wrNN` of
//!   `creusot/hand_witnesses.rs`.
//!
//! cvc5 produces the proofs in a Session in which every proof needs a
//! certificate; this file then takes each certificate from the
//! Certificate_Store and runs the pinned Ethos on it itself, so that the
//! confirmation of a witness is the checker's and not a label that the
//! System wrote. No canary here has variables that range over a finite
//! uninterpreted sort, so none has a witness in the form of a finite
//! evaluation; the evaluations that `main.rs` also runs (the bodies of
//! the Creusot canaries at the models) are a second confirmation.
//!
//! A mutant whose witness is not confirmed is no Canary_Goal: it must be
//! in `exclusions.toml` with the reason `no witness` (criterion 3), and a
//! mutant that is listed there while its witness is confirmed fails too.

use std::time::Duration;

use dp_cert::{Certificate, Checker};

use super::*;

/// The pinned checker of the development shell.
fn checker() -> Checker {
    let var = |name: &str| PathBuf::from(std::env::var_os(name).unwrap_or_else(|| panic!("{name} is not set")));
    Checker { ethos: var("DP_ETHOS"), signature: var("DP_CPC_SIGNATURE") }
}

/// Whether a node of a proof file is a proof with a certificate that
/// Ethos accepts when this test runs it: a leaf with the label certified
/// whose certificate is in the store of `dir`, or a tactic whose children
/// all are. The content hashes of the certificates go to `seen`.
fn confirmed(t: &Tools, dir: &Path, node: &Value, seen: &mut BTreeSet<String>) -> Result<(), String> {
    if let Some(children) = node.get("children").and_then(Value::as_array) {
        if children.is_empty() {
            return Err("a tactic without children".to_string());
        }
        return children.iter().try_for_each(|child| confirmed(t, dir, child, seen));
    }
    let member = node.get("dp").and_then(Value::as_str).ok_or_else(|| format!("no label: {node}"))?;
    let entry = DpEntry::from_member(member, limits::PROOFJSON_EXTENSION).map_err(|e| e.to_string())?;
    if entry.label != "certified" {
        return Err(format!("the label is {}", entry.label));
    }
    let content = entry.certificate.ok_or("the label certified without a certificate")?;
    let certificate = Certificate::load(&dir.join(".dp-certs"), content).map_err(|e| e.to_string())?;
    let tmp = t.scratch.join("ethos");
    fs::create_dir_all(&tmp).unwrap();
    match checker().check(&certificate.goal, &certificate.extension, &certificate.proof, Duration::from_secs(120), &tmp) {
        Ok(true) => {
            seen.insert(content.to_hex());
            Ok(())
        }
        Ok(false) => Err("Ethos does not accept the certificate".to_string()),
        Err(e) => Err(format!("Ethos did not run: {e}")),
    }
}

/// Every proof of the Session needs a certificate.
const CERTIFY_ALL: &str = "[certification]\nenabled = true\ncertify_all = true\n";

/// The witness Goals of the hand-written invalid Goals.
#[test]
fn ethos_confirms_the_witness_of_every_goal() {
    let _serial = serial();
    let Some(t) = tools("witness-goals") else { return };
    let pinned = lock_file(&t, "pinned", &t.lock);
    let dir = project(&t, "witness-goals", r#""cvc5""#, "0.2");
    fs::write(dir.join("dp.toml"), CERTIFY_ALL).unwrap();
    let stderr = session(&t, &dir, &pinned, &[]);
    let goals = goals(&dir);
    let (mut seen, mut unconfirmed, mut witnesses) = (BTreeSet::new(), Vec::new(), 0);
    for c in registry().canary.iter().filter(|c| c.kind == "why3") {
        let canary = &goals[&format!("Canaries.Canary_{}", c.id)];
        assert!(!labelled_proved(canary) && !legacy_proved(canary), "{}: the canary is taken for proved: {canary}", c.id);
        if excluded(&c.id) {
            continue;
        }
        witnesses += 1;
        if let Err(why) = confirmed(&t, &dir, &goals[&format!("Witnesses.Witness_{}", c.id)], &mut seen) {
            unconfirmed.push(format!("{}: {why}", c.id));
        }
    }
    assert!(
        unconfirmed.is_empty(),
        "witnesses without a CPC proof that Ethos accepts (a canary without a confirmed witness is listed in exclusions.toml):\n{}\n{stderr}",
        unconfirmed.join("\n")
    );
    // One certificate for each witness: no proof stands for two Goals.
    assert_eq!(seen.len(), witnesses, "{seen:?}");
    eprintln!("canaries: {witnesses} witnesses of Goals confirmed by Ethos");
    fs::remove_dir_all(&t.scratch).unwrap();
}

/// `creusot/witnesses.rs` is what the mutator writes, with one witness
/// for each mutant; and the hand-written witnesses are those of the
/// hand-written canaries, at the values that the canaries use.
#[test]
fn the_witness_functions_are_those_of_the_canaries() {
    assert!(
        WITNESSES == dp_canaries::mutator::witnesses(ORIGINALS),
        "creusot/witnesses.rs is not what the mutator writes; run `cargo run -p dp-canaries --example bless`"
    );
    for (id, _, _) in dp_canaries::mutants::MUTANTS {
        let function = format!("pub fn w{}() {{", &id[1..]);
        assert_eq!(WITNESSES.matches(&function).count(), 1, "{id}: one witness function");
    }
    assert_eq!(WITNESSES.matches("proof_assert! { !(").count(), dp_canaries::mutants::MUTANTS.len());
    for c in registry().canary.iter().filter(|c| c.kind == "creusot") {
        assert_eq!(HAND_WITNESSES.matches(&format!("pub fn w{}() {{", c.id)).count(), 1, "{}: one witness function", c.id);
    }
    // A witness calls no canary, whose contract is false.
    for canary in ["r01_post", "r02_pre", "r03_loop", "r04_type", "mutants::"] {
        assert!(!HAND_WITNESSES.contains(&format!("{canary}(")) && !WITNESSES.contains(canary), "{canary}");
    }
    // The values of the hand-written witnesses are those of the canaries.
    assert!(CREUSOT.contains("pub const R02_ARGUMENT: u32 = 0;") && HAND_WITNESSES.contains("let x: u32 = 0;"));
    assert!(CREUSOT.contains("pub const R04_VALUE: u32 = 3;") && HAND_WITNESSES.contains("let value: u32 = 3;"));
}

/// The witnesses of the mutants and of the hand-written canary functions,
/// through Creusot_CLI.
#[test]
fn ethos_confirms_the_witness_of_every_creusot_canary() {
    let _serial = serial();
    let Some(t) = tools("witness-creusot") else { return };
    let pinned = lock_file(&t, "pinned", &t.lock);
    let (dir, crate_name) = creusot_crate(
        &t,
        "witness-creusot",
        "pub mod hand_witnesses;\npub mod originals;\npub mod witnesses;\n",
        &[("originals.rs", ORIGINALS), ("witnesses.rs", WITNESSES), ("hand_witnesses.rs", HAND_WITNESSES)],
        r#""cvc5""#,
    );
    fs::write(dir.join("dp.toml"), CERTIFY_ALL).unwrap();
    let (status, stderr) = cargo_creusot(&t, &dir, &pinned);
    assert!(matches!(status, Some(0 | 1)), "{stderr}");
    let mut seen = BTreeSet::new();
    let mut check = |function: &str| match creusot_node(&dir, &crate_name, function) {
        Some(node) => confirmed(&t, &dir, &node, &mut seen),
        None => Err("Creusot wrote no Goal for it".to_string()),
    };
    // The witnesses of the mutants use the contracts of the originals:
    // those are proved here, with certificates.
    for function in ORIGINALS.lines().filter_map(|l| l.strip_prefix("pub fn ")).map(|l| l.split('(').next().unwrap()) {
        if let Err(why) = check(&format!("originals.{function}")) {
            panic!("the original {function} is not proved with a certificate: {why}\n{stderr}");
        }
    }
    let mut wrong = Vec::new();
    let mut confirmed_mutants = 0;
    for (id, function, _) in dp_canaries::mutants::MUTANTS {
        match (check(&format!("witnesses.w{}", &id[1..])), excluded(id)) {
            (Ok(()), false) => confirmed_mutants += 1,
            (Err(_), true) => {}
            (Err(why), false) => wrong.push(format!(
                "{id} ({function}): no confirmed witness ({why}); it is no Canary_Goal: list it in exclusions.toml with the reason `no witness`"
            )),
            (Ok(()), true) => wrong.push(format!("{id} ({function}): excluded for no witness, and its witness is confirmed")),
        }
    }
    for c in registry().canary.iter().filter(|c| c.kind == "creusot") {
        match (check(&format!("hand_witnesses.w{}", c.id)), excluded(&c.id)) {
            (Ok(()), false) | (Err(_), true) => {}
            (Err(why), false) => wrong.push(format!("{}: no confirmed witness ({why})", c.id)),
            (Ok(()), true) => wrong.push(format!("{}: excluded, and its witness is confirmed", c.id)),
        }
    }
    assert!(wrong.is_empty(), "{}\n{stderr}", wrong.join("\n"));
    eprintln!(
        "canaries: {confirmed_mutants} witnesses of mutants confirmed by Ethos; {}",
        exclusion_shares()
    );
    fs::remove_dir_all(&t.scratch).unwrap();
}
