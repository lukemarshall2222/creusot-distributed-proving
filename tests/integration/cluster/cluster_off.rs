// Feature: creusot-distributed-proving, Property 33: Turning a feature on or off never flips a proof against a counter-model
// P-ID: P1.1.4

//! Without the cluster option the Front_End connects to nothing and runs
//! every solver on its machine (R1.1 criteria 2 and 8, R7.12).

use super::*;
use dp_formats::{proofjson::Place, trace::Record};
use std::{
    io::Read,
    sync::{
        atomic::{AtomicUsize, Ordering},
        Arc,
    },
};

#[test]
fn without_the_cluster_option_nothing_is_connected_to() {
    let Some(e) = env() else { return };
    let s = setup(&e, "off");
    // A listener where a Coordinator of the other tests would be: it must
    // see no connection, also with a registry and a key in the directory.
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let out = Command::new(frontend())
        .args(["prove", "--no-autodetect", "--no-autoload", "-f", "arith.mlw"])
        .current_dir(&s.dir)
        .env("WHY3CONFIG", &e.why3_conf)
        .env("DP_WHY3FIND", &e.why3find)
        .env("DP_LOCK", &e.lock)
        .env_remove("DP_CLUSTER")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers"), "{stderr}");
    assert!(listener.accept().is_err(), "something connected");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// A Proof_Server that says nothing and counts the connections that it
/// gets. It ends with the test program.
fn recorder() -> (u16, Arc<AtomicUsize>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let count = Arc::new(AtomicUsize::new(0));
    let seen = Arc::clone(&count);
    thread::spawn(move || {
        for mut connection in listener.incoming().flatten() {
            seen.fetch_add(1, Ordering::SeqCst);
            // Kept open until the other end leaves.
            thread::spawn(move || while connection.read(&mut [0; 4096]).is_ok_and(|n| n > 0) {});
        }
    });
    (port, count)
}

/// The project knows a Proof_Server: a Session with the option was there,
/// and `dp.toml` still has every other option of the Cluster, with the
/// fallback `unresolved`. Without the option there is no connection, and an
/// Escalated_Goal runs here whatever the fallback option says.
#[test]
fn without_the_option_every_solver_runs_here() {
    let Some(e) = env() else { return };
    let s = setup(&e, "off-local");
    s.unmodelled("there is no Coordinator");
    s.project_with_fast_pass(&easy_goals::theory(), &["alt-ergo", "z3"], 0.5, 8.0);
    let (e, stub) = stub::stub(&e, &s);
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let (port, connections) = recorder();
    let (registry, operator) = (s.file("registry"), &s.operator_key);
    let options = format!("[cluster]\nregistry = {registry:?}\noperator_key = {operator:?}\nfallback = \"unresolved\"\n");
    fs::write(s.dir.join("dp.toml"), options).unwrap();
    let session = |with: bool| {
        let mut command = prove_command(&e, &s, port);
        command.env("DP_CONNECT_SECONDS", "1").env("DP_SILENCE_SECONDS", "2").env("DP_BEAT_SECONDS", "0.5");
        if !with {
            for variable in ["DP_CLUSTER", "DP_REGISTRY", "DP_OPERATOR_KEY"] {
                command.env_remove(variable);
            }
        }
        for old in ["why3find.proofs", ".why3find", ".dp-cache"] {
            let _ = fs::remove_dir_all(s.dir.join(old));
        }
        let out = command.output().unwrap();
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    // With the option the recorder sees the Session, and the two Goals that
    // the first pass does not prove run nowhere after it: their labels are
    // those of the first pass.
    let stderr = session(true);
    assert!(connections.load(Ordering::SeqCst) >= 1, "{stderr}");
    assert_eq!(labels(&s), ["proved-standalone", "timeout", "unknown"], "{stderr}");
    assert_eq!(stub.limits("slow"), [0.5], "{stderr}");

    connections.store(0, Ordering::SeqCst);
    let stderr = session(false);
    assert_eq!(connections.load(Ordering::SeqCst), 0, "{stderr}");
    let found = entries(&s);
    assert_eq!(found.iter().map(|f| f.label == "proved-standalone").collect::<Vec<_>>(), [true, true, false], "{found:?}");
    assert!(found.iter().all(|f| f.label != "unresolved"), "{found:?}");
    assert!(found.iter().flat_map(|f| &f.replay).all(|r| r.place == Place::Local), "{found:?}");
    assert!(found.iter().flat_map(|f| &f.invalid).all(|r| r.place == Place::Local), "{found:?}");
    // Slow ran in the first pass and, as an Escalated_Goal, once more.
    assert_eq!(stub.limits("slow"), [0.5, 0.5, 8.0], "{stderr}");
    // The Session sent no message to anybody and received none.
    let trace = fs::read(s.traces.join("front-end.2.trace")).unwrap();
    let records = Record::decode_all(&trace, 1 << 26).unwrap();
    assert!(!records.is_empty());
    assert!(records.iter().all(|r| r.sent.is_empty() && r.received.is_none()), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}
