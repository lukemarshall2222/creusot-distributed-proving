// Feature: creusot-distributed-proving, Property 31: Offline replay confirms exactly what the evidence supports
// P-ID: P7.6.1, P7.6.2, P7.6.3, P7.6.5, P7.6.7, P7.6.8

//! `dp-replay` on the files of honest Sessions: every proof-labelled
//! Verdict is confirmed, and nothing is changed.

use std::fs;

use dp_replay_tests::*;

#[test]
fn replay_confirms_what_a_session_proved_and_changes_nothing() {
    let Some(e) = env() else { return };
    let dir = project("honest");
    prove(&e, &dir);
    let before = fs::read(proof_path(&dir)).unwrap();
    let (status, report) = replay(&e, &dir, &e.lock);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("confirmed arith.mlw Arith.Easy [] alt-ergo"), "{report}");
    assert!(report.contains("confirmed arith.mlw Arith.Mixed [split_vc.0] alt-ergo"), "{report}");
    assert!(report.contains("not-replayed arith.mlw Arith.Mixed [split_vc.1] unknown"), "{report}");
    assert!(report.contains("not-replayed arith.mlw Arith.Wrong [] unknown"), "{report}");
    // one entry per Goal entry, and the local Calibration is in the report
    assert!(report.contains("2 confirmed, 0 not confirmed, 0 contradicted, 2 without a proof"), "{report}");
    assert!(report.contains("calibration alt-ergo@"), "{report}");
    assert_eq!(fs::read(proof_path(&dir)).unwrap(), before);
    // Replay uses neither the Result_Cache nor why3find's cache.
    fs::remove_dir_all(dir.join(".dp-cache")).unwrap();
    let _ = fs::remove_dir_all(dir.join(".why3find"));
    assert_eq!(replay(&e, &dir, &e.lock).0, Some(0));
    fs::remove_dir_all(dir).unwrap();
}


// P-ID: P7.6.4 (certified part)
#[test]
fn replay_confirms_certified_verdicts_from_the_store_alone() {
    let Some(e) = env() else { return };
    let Some((dir, lock)) = certified_session(&e, "certified") else { return };
    // Neither cache has a say.
    fs::remove_dir_all(dir.join(".dp-cache")).unwrap();
    let _ = fs::remove_dir_all(dir.join(".why3find"));
    let (status, report) = replay(&e, &dir, &lock);
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("confirmed arith.mlw Arith.Easy [] certificate"), "{report}");
    assert!(report.contains("0 not confirmed"), "{report}");
    fs::remove_dir_all(dir).unwrap();
}

/// The Sessions that `ci/integration-cluster` kept, whose proofs came from
/// the Workers of a Cluster, are confirmed where no Cluster can be reached.
#[test]
fn replay_confirms_the_kept_sessions_of_a_cluster() {
    let Some(e) = env() else { return };
    let Some(kept) = std::env::var_os("DP_SESSIONS") else {
        eprintln!("DP_SESSIONS is not set: no Session of a Cluster to replay");
        return;
    };
    let conf = std::path::PathBuf::from(std::env::var_os("DP_CREUSOT_HOME").unwrap()).join("creusot_why3.conf");
    let mut sessions = 0;
    let mut winners = 0;
    for dir in fs::read_dir(kept).unwrap().map(|d| d.unwrap().path()) {
        let before = fs::read(proof_path(&dir)).unwrap();
        let out = std::process::Command::new(&e.replay)
            .args(["--no-autodetect", "--no-autoload", "arith.mlw"])
            .current_dir(&dir)
            .env("WHY3CONFIG", &conf)
            .env("DP_WHY3FIND", &e.why3find)
            .env("DP_LOCK", dir.join("lock.toml"))
            .output()
            .unwrap();
        let report = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(0), "{}: {report} {}", dir.display(), String::from_utf8_lossy(&out.stderr));
        assert!(report.contains("2 confirmed, 0 not confirmed, 0 contradicted"), "{}: {report}", dir.display());
        assert_eq!(fs::read(proof_path(&dir)).unwrap(), before);
        sessions += 1;
        // The winners of a race whose Solver_Configuration has everything
        // that one can have but a Driver (plan task 19.9).
        winners += String::from_utf8(before)
            .unwrap()
            .lines()
            .filter(|l| l.contains("\"dp\""))
            .flat_map(|l| dp_formats::proofjson::DpEntry::from_member(l.split('"').nth(3).unwrap(), 1 << 20).unwrap().replay)
            .filter(|r| r.seed.is_some() && !r.config.options.is_empty() && !r.config.pipeline.is_empty())
            .count();
    }
    assert!(sessions >= 4, "{sessions} Sessions");
    assert!(winners >= 2, "{winners} winners with a seed, options and a pipeline");
}

/// The entry of a Goal in the report for programs.
fn entry<'a>(json: &'a serde_json::Value, goal: &str) -> &'a serde_json::Value {
    json["entries"].as_array().unwrap().iter().find(|e| e["goal"] == goal).unwrap_or_else(|| panic!("{json}"))
}

/// R7.6 criteria 5 and 7 to 9: the outcome of a proved-standalone Verdict
/// is what the re-run answers, and the exit status follows from the
/// outcomes. The solver is a stand-in that answers as the test says.
// P-ID: P7.6.5, P7.6.7, P7.6.8
#[test]
fn each_answer_of_the_re_run_has_its_outcome_and_its_exit_status() {
    let Some(e) = env() else { return };
    let Some(s) = stand_in_session(&e, "outcomes") else { return };
    let before = fs::read(proof_path(&s.dir)).unwrap();
    let recorded = {
        let file: serde_json::Value = serde_json::from_slice(&before).unwrap();
        member(&file["proofs"]["Arith"]["Easy"]).replay[0].clone()
    };

    // A proof: confirmed, and the status is zero.
    let (status, report, json) = s.replay(&e, "real");
    assert_eq!(status, Some(0), "{report}");
    assert!(report.contains("confirmed arith.mlw Arith.Easy [] alt-ergo"), "{report}");
    assert!(report.contains("2 confirmed, 0 not confirmed, 0 contradicted, 1 without a proof"), "{report}");
    // One entry per Goal entry of the proof file, each with one outcome.
    assert_eq!(json["entries"].as_array().unwrap().len(), 3, "{json}");
    assert_eq!(entry(&json, "Easy")["outcome"], "confirmed");
    assert_eq!(entry(&json, "Plain")["outcome"], "confirmed");
    assert_eq!(entry(&json, "Wrong")["outcome"], "not-replayed");
    assert_eq!(entry(&json, "Wrong")["detail"], "unknown");
    assert!(entry(&json, "Wrong").get("rerun").is_none());
    assert_eq!(json["exit_status"], 0);
    // The re-run: the recorded seed and reference limit, the local
    // Calibration, which the report records, and the limit that they give
    // with the replay factor.
    let rerun = &entry(&json, "Easy")["rerun"];
    let number = |v: &serde_json::Value| v.as_u64().unwrap_or_else(|| panic!("{json}"));
    assert_eq!(rerun["seed"], serde_json::Value::Null);
    assert_eq!(recorded.seed, None);
    assert_eq!(number(&rerun["reference_micros"]), recorded.reference_micros);
    let prover = rerun["prover"].as_str().unwrap();
    assert!(prover.starts_with("alt-ergo@"), "{rerun}");
    assert_eq!(rerun["velocity"], json["calibrations"][prover], "{json}");
    assert!(report.contains(&format!("calibration {prover} {}", rerun["velocity"])), "{report}");
    let factor = number(&json["limit_factor"]);
    assert!(factor >= 1);
    assert!(number(&rerun["scaled_micros"]) > 0);
    assert_eq!(number(&rerun["limit_micros"]), number(&rerun["scaled_micros"]) * factor);
    assert!(rerun["command"].as_str().unwrap().contains("--timelimit"), "{rerun}");

    // Invalid: contradicted, with the status that is reserved for it. The
    // other Goal is confirmed as before.
    let (status, report, json) = s.replay(&e, "invalid");
    assert_eq!(status, Some(3), "{report}");
    assert!(report.contains("contradicted arith.mlw Arith.Easy []: alt-ergo answers Invalid"), "{report}");
    assert!(report.contains("1 confirmed, 0 not confirmed, 1 contradicted, 1 without a proof"), "{report}");
    assert_eq!(entry(&json, "Easy")["outcome"], "contradicted");
    assert_eq!(entry(&json, "Plain")["outcome"], "confirmed");
    assert_eq!(json["exit_status"], 3);

    // Another answer that is no proof: unknown.
    let (status, report, json) = s.replay(&e, "unknown");
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("unknown arith.mlw Arith.Easy []: alt-ergo answers unknown"), "{report}");
    assert!(report.contains("1 confirmed, 1 not confirmed, 0 contradicted"), "{report}");
    assert_eq!(entry(&json, "Easy")["outcome"], "unknown");
    assert_eq!(json["exit_status"], 1);

    // A run past its time limit: timed-out. The solver is ended at the
    // limit of the re-run, long before it would end itself.
    let start = std::time::Instant::now();
    let (status, report, json) = s.replay(&e, "slow");
    assert_eq!(status, Some(1), "{report}");
    assert!(report.contains("timed-out arith.mlw Arith.Easy []: alt-ergo reached the replay time limit"), "{report}");
    assert_eq!(entry(&json, "Easy")["outcome"], "timed-out");
    assert!(start.elapsed() < std::time::Duration::from_secs(120), "{:?}", start.elapsed());

    // No replay changed the proof file.
    assert_eq!(fs::read(proof_path(&s.dir)).unwrap(), before);
    fs::remove_dir_all(&s.dir).unwrap();
}

/// P7.6.3: `ci/replay` runs this suite where no network can be reached,
/// and says so with `DP_EXPECT_NO_NETWORK`. This test shows that the
/// claim holds for the process that runs the tests, and so for the
/// Sessions and replays that it starts.
#[test]
fn where_ci_says_that_there_is_no_network_there_is_none() {
    use std::net::{TcpListener, TcpStream};
    if std::env::var_os("DP_EXPECT_NO_NETWORK").is_none() {
        return;
    }
    let reached = TcpListener::bind("127.0.0.1:0").and_then(|l| TcpStream::connect(l.local_addr()?));
    assert!(reached.is_err(), "a TCP connection on this machine was made");
    let outside = TcpStream::connect_timeout(&"1.1.1.1:443".parse().unwrap(), std::time::Duration::from_secs(2));
    assert!(outside.is_err(), "a TCP connection to another machine was made");
}
