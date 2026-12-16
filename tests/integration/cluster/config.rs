//! Cluster options that are not valid stop the Session before it starts (R1.1 criterion 6).

use super::*;

#[test]
fn a_registry_that_the_operator_did_not_sign_stops_the_session() {
    let Some(e) = env() else { return };
    let s = setup(&e, "registry");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    // Another key signs a registry that names the same Workers.
    let other = setup(&e, "registry-other");
    sign_registry(&e, &other, &[("w1", &s.worker_keys[0])]);
    fs::copy(other.dir.join("registry"), s.dir.join("registry")).unwrap();
    let out = prove(&e, &s, free_port());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(2), "{stderr}");
    assert!(stderr.contains("not signed by the operator key"), "{stderr}");
    assert!(proofs(&s).is_empty());
    fs::remove_dir_all(&s.dir).unwrap();
    fs::remove_dir_all(&other.dir).unwrap();
}

/// A configuration that is to be rejected: what the error has to say, and
/// how the command or the project gets it.
pub type Rejected = (String, Box<dyn Fn(&mut Command, &Setup)>);

/// Runs `prove` with each of them after a Session that left a proof file and
/// a cache: every run ends with status 2 and the error, no solver starts,
/// and the files stay as they are, byte for byte.
pub fn change_nothing(name: &str, cases: Vec<Rejected>) {
    let Some(e) = env() else { return };
    let s = setup(&e, name);
    let (e, stub) = stub::stub(&e, &s);
    s.unmodelled("there is no Coordinator");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let out = prove(&e, &s, free_port());
    assert!(String::from_utf8_lossy(&out.stderr).contains("2 proved-standalone Verdicts"), "{out:?}");
    let kept = || {
        let files = ["why3find.proofs", ".why3find", ".dp-cache"].map(|d| tree(&s.dir.join(d)));
        assert!(!files[0].is_empty() && !files[1].is_empty());
        files
    };
    let before = kept();
    let runs = stub.processes().len();
    assert!(runs > 0);
    for (expected, set) in cases {
        let mut command = prove_command(&e, &s, free_port());
        set(&mut command, &s);
        let out = command.output().unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(2), "{expected}: {stderr}");
        assert!(stderr.contains(&expected), "{expected}: {stderr}");
        assert_eq!(stub.processes().len(), runs, "{expected}: a solver ran");
        assert!(kept() == before, "{expected}: a file changed");
        let _ = fs::remove_file(s.dir.join("dp.toml"));
    }
    fs::remove_dir_all(&s.dir).unwrap();
}

/// The project configuration with this text.
pub fn dp_toml(text: String) -> Box<dyn Fn(&mut Command, &Setup)> {
    Box::new(move |_, s| fs::write(s.dir.join("dp.toml"), &text).unwrap())
}

/// R1.1 criterion 6, P1.1.6: a cluster option that is no Proof_Server address.
#[test]
fn a_malformed_proof_server_address_changes_nothing() {
    let cases = [
        "", "tcp://", "127.0.0.1:7000", "http://127.0.0.1:7000", "tcp://127.0.0.1", "tcp://127.0.0.1:0",
        "tcp://127.0.0.1:65536", "tcp://127.0.0.1:7000/x", "tcp://256.0.0.1:7000", "tcp://::1:7000", "tcp://ho st:7000",
    ];
    let mut runs: Vec<Rejected> = Vec::new();
    for value in cases {
        runs.push((format!("{value:?}"), Box::new(move |command, _| {
            command.env_remove("DP_CLUSTER").arg(format!("--cluster={value}"));
        })));
        let file = dp_toml(format!("[cluster]\naddress = {value:?}\n"));
        runs.push((format!("{value:?}"), Box::new(move |command, s| {
            command.env_remove("DP_CLUSTER");
            file(command, s);
        })));
    }
    change_nothing("bad-address", runs);
}

/// R1.6 criterion 7, P1.6.9: a fallback option that is none of the two.
#[test]
fn a_malformed_fallback_option_changes_nothing() {
    let mut runs: Vec<Rejected> = Vec::new();
    for value in ["", "Local", "local ", "remote", "unresolved,local"] {
        runs.push((format!("{value:?}"), Box::new(move |command, _| {
            command.env("DP_FALLBACK", value);
        })));
        runs.push((format!("{value:?}"), dp_toml(format!("[cluster]\nfallback = {value:?}\n"))));
    }
    change_nothing("bad-fallback", runs);
}
