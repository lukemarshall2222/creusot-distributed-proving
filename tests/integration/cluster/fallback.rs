//! A Cluster that is not there: the fallback option decides every Goal (R1.1
//! criterion 5, R1.6 criteria 4 to 6, P1.1.5, P1.6.6).

use super::*;
use dp_formats::proofjson::Place;

#[test]
fn without_a_coordinator_the_session_proves_locally() {
    let Some(e) = env() else { return };
    let s = setup(&e, "absent");
    sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
    let out = prove(&e, &s, free_port());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{stderr}");
    assert!(stderr.contains("no connection to the Coordinator at 127.0.0.1:"), "{stderr}");
    assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers, 0 Result_Cache hits)"), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// What stands at the Proof_Server address.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Server {
    /// Nothing: the machine refuses the connection.
    Stopped,
    /// A program that closes every connection at once.
    Refusing,
    /// A program that takes connections and never says a word.
    Silent,
}

/// Starts it, and returns its port. It ends with the test program.
fn serve(server: Server) -> u16 {
    if server == Server::Stopped {
        return free_port();
    }
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    thread::spawn(move || {
        let mut kept = Vec::new();
        for connection in listener.incoming().flatten() {
            if server == Server::Silent {
                kept.push(connection);
            }
        }
    });
    port
}

/// P1.1.5, P1.6.6: in each case the Session names the address and ends by
/// the fallback option: `local` proves here, `unresolved` starts no solver.
#[test]
fn a_server_that_does_not_answer_leaves_the_goals_to_the_fallback_option() {
    let Some(e) = env() else { return };
    for server in [Server::Stopped, Server::Refusing, Server::Silent] {
        for option in ["local", "unresolved"] {
            let case = format!("{server:?}-{option}").to_lowercase();
            let s = setup(&e, &case);
            let (e, stub) = stub::stub(&e, &s);
            s.unmodelled("there is no Coordinator");
            sign_registry(&e, &s, &[("w1", &s.worker_keys[0])]);
            let port = serve(server);
            let started = std::time::Instant::now();
            let out = prove_command(&e, &s, port)
                .env("DP_FALLBACK", option)
                .env("DP_CONNECT_SECONDS", "1")
                .env("DP_SILENCE_SECONDS", "2")
                .env("DP_BEAT_SECONDS", "0.5")
                .output()
                .unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(started.elapsed() < Duration::from_secs(60), "{case}: {stderr}");
            assert_eq!(out.status.code(), Some(1), "{case}: {stderr}");
            assert!(stderr.contains(&format!("127.0.0.1:{port}")), "{case}: {stderr}");
            let found = entries(&s);
            assert_eq!(found.len(), 3, "{case}: {found:?}");
            if option == "local" {
                assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers, "), "{case}: {stderr}");
                assert!(found.iter().flat_map(|f| &f.replay).all(|r| r.place == Place::Local), "{case}: {found:?}");
            } else {
                assert!(found.iter().all(|f| f.label == "unresolved"), "{case}: {found:?}");
                assert!(stub.processes().is_empty(), "{case}: {:?}", stub.processes());
            }
            // Without a connection there is no Cluster submission at any
            // step. The other two take a connection, so the Session may
            // send to them until it leaves them (R1.6 criterion 4).
            let trace = fs::read(s.traces.join("front-end.1.trace")).unwrap();
            let records = dp_formats::trace::Record::decode_all(&trace, 1 << 26).unwrap();
            assert!(!records.is_empty());
            let submitted = records.iter().flat_map(|r| &r.sent).any(|m| m.kind == "submit");
            assert!(!submitted || server != Server::Stopped, "{case}");
            fs::remove_dir_all(&s.dir).unwrap();
        }
    }
}
