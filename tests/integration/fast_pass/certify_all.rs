// Feature: creusot-distributed-proving, Property 6: Easy goals stay local
// P-ID: P1.2.7

//! The Local_Fast_Pass in certify-all mode (R1.2 criteria 8 and 9): a proof
//! that is certified here keeps its Goal here, and one that cannot be
//! certified does not.
//!
//! A module of the suite `cluster`.

use super::*;
use dp_formats::cluster::Offer;
use easy_goals::{goals_given, submitted};
use peer::TestPeer;

const EASY: &str = "module Arith\n  use int.Int\n  goal Easy: forall x y: int. x + y = y + x\nend\n";

/// A certify-all Session with this prover and Z3, on a Cluster whose only
/// Worker is the test's own and offers the first prover: the Session's output and
/// the Goals that the Worker was given.
fn session(name: &str, prover: &str, offer: fn(&Env, &Setup) -> Vec<Offer>) -> Option<(Setup, String, Vec<String>)> {
    session_with(name, prover, offer, "")
}

/// `session`, with these further options of certification in `dp.toml`.
fn session_with(
    name: &str,
    prover: &str,
    offer: fn(&Env, &Setup) -> Vec<Offer>,
    options: &str,
) -> Option<(Setup, String, Vec<String>)> {
    let e = env()?;
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        return None;
    }
    let s = setup(&e, name);
    s.unmodelled("the Worker is the test's own and has no trace");
    s.project_with_fast_pass(EASY, &[prover, "z3"], 2.0, 4.0);
    fs::write(s.dir.join("dp.toml"), format!("[certification]\nenabled = true\ncertify_all = true\n{options}")).unwrap();
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let port = free_port();
    let _guard = start_coordinator(&e, &s, port);
    let mut worker = TestPeer::worker(port, "w1", &s.dir.join("w1.key"), offer(&e, &s));
    let (out, goals, jobs) = goals_given(&mut worker, prove_command(&e, &s, port));
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(jobs.is_subset(&submitted(&s)), "{stderr}");
    Some((s, stderr, goals.into_iter().collect()))
}

/// cvc5 proves the Goal in the first pass, produces the proof again here,
/// and the pinned checker accepts it.
#[test]
fn a_first_pass_proof_that_is_certified_here_stays_here() {
    let offers = |e: &Env, s: &Setup| submission::offers_of(e, s, "CVC5", "cvc5");
    let Some((s, stderr, goals)) = session("certified-local", "cvc5", offers) else { return };
    assert!(goals.is_empty(), "{goals:?}: {stderr}");
    assert!(stderr.contains("1 certified Verdicts; certificates checked: 1 produced here"), "{stderr}");
    assert_eq!(labels(&s), ["certified"], "{stderr}");
    assert!(submitted(&s).is_empty(), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// Alt-Ergo and Z3 prove it as well, but have no Checkable_Proof_Format here,
/// and the project has no prover that has one: the Goal escalates.
#[test]
fn a_first_pass_proof_without_a_certificate_escalates() {
    let Some((s, stderr, goals)) = session("uncertified", "alt-ergo", submission::dp_worker_offers) else { return };
    assert_eq!(goals, ["Easy"], "{stderr}");
    assert!(stderr.contains("0 proved-standalone Verdicts"), "{stderr}");
    assert_eq!(labels(&s), ["unchecked"], "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// cvc5 proves the Goal in the first pass and could give its proof, but
/// the proof-producer list is empty (design decision D-6): no proof is
/// asked for, the Result is unchecked, and the Goal escalates.
#[test]
fn with_an_empty_proof_producer_list_a_first_pass_proof_escalates() {
    let offers = |e: &Env, s: &Setup| submission::offers_of(e, s, "CVC5", "cvc5");
    let Some((s, stderr, goals)) = session_with("no-producer", "cvc5", offers, "proof_producers = []\n") else { return };
    assert_eq!(goals, ["Easy"], "{stderr}");
    assert!(stderr.contains("no certificate, the proof-producer list is empty"), "{stderr}");
    // No certification got as far as a proof: the Session has no line
    // about certificates.
    assert!(!stderr.contains("certified Verdicts"), "{stderr}");
    assert!(stderr.contains("0 proved-standalone Verdicts"), "{stderr}");
    assert_eq!(labels(&s), ["unchecked"], "{stderr}");
    assert!(!s.dir.join(".dp-certs").exists(), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}
