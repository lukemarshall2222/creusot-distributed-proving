// Feature: creusot-distributed-proving, Property 37: Every requirement is mechanically verified and the tests catch bugs
// P-ID: P7.11.5, P7.11.6, P7.11.7

//! Job outcomes end to end, without a CI system: `fetch.py` downloads
//! from a server on this machine that answers as GitHub's API does, and
//! the checker judges a repository made for the test, with real commits,
//! a scheduled workflow and a tag.
//!
//! Needs `git` and `python3`. Without them the test passes with a notice;
//! with `DP_REQUIRE_TOOLS` it fails.

use std::{
    fs,
    io::{Read, Write},
    net::TcpListener,
    path::{Path, PathBuf},
    process::Command,
};

use traceability_check::outcomes::{self, Report};

fn have(program: &str) -> bool {
    let found = Command::new(program).arg("--version").output().map(|o| o.status.success()).unwrap_or(false);
    if !found {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "{program} is not installed");
        eprintln!("{program} is not installed: the test of the job outcomes is skipped");
    }
    found
}

fn git(dir: &Path, args: &[&str]) -> String {
    let out = Command::new("git")
        .args(["-c", "user.name=t", "-c", "user.email=t@example.invalid", "-c", "commit.gpgsign=false", "-c", "tag.gpgsign=false"])
        .args(args)
        .current_dir(dir)
        .output()
        .unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

fn write(dir: &Path, file: &str, text: &str) {
    let path = dir.join(file);
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn commit(dir: &Path, message: &str) -> String {
    git(dir, &["add", "-A"]);
    git(dir, &["commit", "-q", "--allow-empty", "-m", message]);
    git(dir, &["rev-parse", "HEAD"])
}

const REQUIREMENTS: &str = "requirements of the test\n";

const TABLE: &str = r#"[[row]]
req = "R1.6"
class = "Robustness"
scope = "in scope"
properties = []
functions = []
artifacts = []
jobs = ["ci/test", "ci/repro-build", "sched/sim-nightly", "ci/traceability"]

[[row]]
req = "R6.1"
class = "Functional"
scope = "deferred"
properties = []
functions = []
artifacts = []
jobs = ["sched/eval", "ci/sim"]
"#;

const CI: &str = "name: ci\njobs:\n  checks:\n    steps:\n      - name: ci/test\n      - name: ci/sim\n  repro-build:\n    steps:\n      - name: ci/repro-build\n  traceability:\n    needs: [checks, repro-build]\n    steps:\n      - name: ci/traceability\n";

const SCHED: &str = "name: sched\njobs:\n  nightly:\n    steps:\n      # inputs: tests/sim/, crates/\n      - name: sched/sim-nightly\n      # inputs: eval/\n      - name: sched/eval\n";

const NOT_GATING: &str = "[[job]]\nname = \"ci/repro-build\"\nreason = \"not reproducible yet\"\n";

/// A repository with three commits: the scheduled job's inputs change in
/// the second one, something else in the third.
fn repository(name: &str) -> (PathBuf, [String; 3]) {
    let dir = std::env::temp_dir().join(format!("dp-outcomes-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    git(&dir, &["init", "-q"]);
    write(&dir, ".kiro/specs/creusot-distributed-proving/requirements.md", REQUIREMENTS);
    write(&dir, "docs/traceability.toml", TABLE);
    write(&dir, "docs/formats/index.toml", "");
    write(&dir, ".github/workflows/ci.yml", CI);
    write(&dir, ".github/workflows/sched.yml", SCHED);
    write(&dir, "tools/traceability-check/not-gating.toml", NOT_GATING);
    write(&dir, "tests/sim/a.rs", "// one\n");
    let first = commit(&dir, "first");
    write(&dir, "tests/sim/a.rs", "// two\n");
    let second = commit(&dir, "the inputs of the scheduled job change");
    write(&dir, "README", "three\n");
    let third = commit(&dir, "something else changes");
    (dir, [first, second, third])
}

/// Answers every request with the file that its path names under `root`,
/// as GitHub's API answers: the query is not part of the name.
fn serve(root: PathBuf) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let address = format!("http://{}", listener.local_addr().unwrap());
    std::thread::spawn(move || {
        for mut stream in listener.incoming().flatten() {
            let mut request = Vec::new();
            let mut byte = [0u8; 1];
            while !request.ends_with(b"\r\n\r\n") && stream.read(&mut byte).unwrap_or(0) == 1 {
                request.push(byte[0]);
            }
            let text = String::from_utf8_lossy(&request).to_string();
            let target = text.split_whitespace().nth(1).unwrap_or("/");
            let path = target.split('?').next().unwrap().trim_start_matches('/');
            // The token is sent, and the page is asked for.
            let authorized = text.to_ascii_lowercase().contains("authorization: bearer secret-of-the-test");
            let paged = target.contains("per_page=100") && target.contains("page=1");
            let (status, body) = match fs::read(root.join(format!("{path}.json"))) {
                Ok(body) if authorized && paged => ("200 OK", body),
                Ok(_) => ("401 Unauthorized", b"{}".to_vec()),
                Err(_) => ("404 Not Found", b"{}".to_vec()),
            };
            let _ = write!(stream, "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", body.len());
            let _ = stream.write_all(&body);
        }
    });
    address
}

fn steps(steps: &[(&str, &str)]) -> String {
    let items: Vec<String> =
        steps.iter().map(|(name, conclusion)| format!(r#"{{"name":"{name}","status":"completed","conclusion":"{conclusion}"}}"#)).collect();
    format!(r#"[{{"name":"job","status":"completed","steps":[{}]}}]"#, items.join(","))
}

/// What the API holds: the jobs of run 7 of the workflow, and the runs of
/// the scheduled workflow, each `(id, commit, time, conclusion of
/// sched/sim-nightly)`.
fn api(name: &str, ci: &[(&str, &str)], sched: &[(u32, &str, &str, &str)]) -> PathBuf {
    let root = std::env::temp_dir().join(format!("dp-outcomes-api-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let actions = "repos/someone/project/actions";
    write(&root, &format!("{actions}/runs/7/jobs.json"), &format!(r#"{{"total_count":1,"jobs":{}}}"#, steps(ci)));
    let runs: Vec<String> = sched
        .iter()
        .map(|(id, commit, time, _)| format!(r#"{{"id":{id},"head_sha":"{commit}","created_at":"{time}","conclusion":"x"}}"#))
        .collect();
    write(&root, &format!("{actions}/workflows/sched.yml/runs.json"), &format!(r#"{{"workflow_runs":[{}]}}"#, runs.join(",")));
    for (id, _, _, conclusion) in sched {
        let jobs = steps(&[("sched/sim-nightly", conclusion), ("sched/eval", "skipped")]);
        write(&root, &format!("{actions}/runs/{id}/jobs.json"), &format!(r#"{{"total_count":1,"jobs":{jobs}}}"#));
    }
    root
}

/// Fetches from the API of the test and judges the repository.
fn judge(name: &str, dir: &Path, ci: &[(&str, &str)], sched: &[(u32, &str, &str, &str)]) -> Report {
    let api_root = api(name, ci, sched);
    let out = std::env::temp_dir().join(format!("dp-outcomes-out-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&out);
    let fetch = Path::new(env!("CARGO_MANIFEST_DIR")).join("fetch.py");
    let run = Command::new("python3")
        .arg(fetch)
        .arg(&out)
        .env("GITHUB_API_URL", serve(api_root.clone()))
        .env("GITHUB_REPOSITORY", "someone/project")
        .env("GITHUB_RUN_ID", "7")
        .env("GITHUB_TOKEN", "secret-of-the-test")
        .output()
        .unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    // Now: the middle of 2026-12-11.
    let now = outcomes::seconds("2026-12-11T12:00:00Z").unwrap();
    let report = outcomes::run(dir, &out, 8, now).unwrap();
    fs::remove_dir_all(api_root).unwrap();
    fs::remove_dir_all(out).unwrap();
    report
}

#[test]
fn job_outcomes_are_fetched_and_judged() {
    if !have("git") || !have("python3") {
        return;
    }
    let (dir, [first, second, third]) = repository("judge");
    let passed = [("ci/test", "success"), ("ci/sim", "failure"), ("ci/repro-build", "failure")];
    let excused = "R1.6: ci/repro-build ended with \"failure\"; it does not gate yet: not reproducible yet";

    // The scheduled job passed on the commit under test: nothing but the
    // job that does not gate yet is said. The deferred row's ci/sim
    // failed and its sched/eval never ran: neither is judged.
    let report = judge("pass", &dir, &passed, &[(1, &third, "2026-12-10T02:47:00Z", "success")]);
    assert_eq!(report, Report { problems: vec![], notices: vec![excused.to_string()] });

    // It passed on the parent, and only a file outside its declared
    // inputs changed since: that run is acceptable.
    let report = judge("parent", &dir, &passed, &[(1, &second, "2026-12-10T02:47:00Z", "success")]);
    assert!(report.problems.is_empty(), "{report:?}");

    // The latest run that is acceptable failed, though an older one passed.
    let runs = [(1, second.as_str(), "2026-12-09T02:47:00Z", "success"), (2, third.as_str(), "2026-12-10T02:47:00Z", "failure")];
    let report = judge("failed", &dir, &passed, &runs);
    assert_eq!(report.problems, [format!("R1.6: the acceptable run of sched/sim-nightly, on commit {third}, did not pass")]);

    // Its only run was before its inputs changed, or is too old, or is on
    // a commit that is no ancestor: pending, which is a notice here.
    let pending = "R1.6 is pending: sched/sim-nightly has no acceptable run within 8 days";
    for (case, commit, time) in [
        ("stale", first.as_str(), "2026-12-10T02:47:00Z"),
        ("old", third.as_str(), "2026-12-01T02:47:00Z"),
        ("elsewhere", "0123456789abcdef0123456789abcdef01234567", "2026-12-10T02:47:00Z"),
    ] {
        let report = judge(case, &dir, &passed, &[(1, commit, time, "success")]);
        assert!(report.problems.is_empty(), "{case}: {report:?}");
        assert!(report.notices.iter().any(|n| n == pending), "{case}: {report:?}");
    }

    // A ci/ job of the row in scope failed on the commit under test.
    let failed = [("ci/test", "failure"), ("ci/sim", "success"), ("ci/repro-build", "failure")];
    let report = judge("ci", &dir, &failed, &[(1, &third, "2026-12-10T02:47:00Z", "success")]);
    assert_eq!(report.problems, ["R1.6: ci/test did not pass on the commit under test: it ended with \"failure\""]);

    // With a release tag on the commit under test, pending fails
    // (P7.11.6: a file under the declared input paths changed after the
    // job's last run); a tag that is no release tag changes nothing.
    git(&dir, &["tag", "nightly-build"]);
    let stale = [(1, first.as_str(), "2026-12-10T02:47:00Z", "success")];
    assert!(judge("tag-other", &dir, &passed, &stale).problems.is_empty());
    git(&dir, &["tag", "v0.1.0"]);
    let report = judge("tag", &dir, &passed, &stale);
    assert_eq!(report.problems.len(), 1, "{report:?}");
    assert!(report.problems[0].starts_with(pending) && report.problems[0].contains("release tag"));
    // And an acceptable run that passed is enough for a release.
    let report = judge("tag-pass", &dir, &passed, &[(1, &third, "2026-12-10T02:47:00Z", "success")]);
    assert!(report.problems.is_empty(), "{report:?}");

    fs::remove_dir_all(dir).unwrap();
}

// The record of the jobs that do not gate yet names jobs of this
// repository's workflow that are allowed to fail there, each with a reason.
#[test]
fn the_jobs_that_do_not_gate_yet_are_those_that_the_workflow_lets_fail() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let file: outcomes::NotGatingFile =
        toml::from_str(&fs::read_to_string(root.join("tools/traceability-check/not-gating.toml")).unwrap()).unwrap();
    let workflow = fs::read_to_string(root.join(".github/workflows/ci.yml")).unwrap();
    // The jobs of the workflow with `continue-on-error: true`, by the CI
    // jobs that their steps are.
    let mut allowed = Vec::new();
    let mut tolerant = false;
    for line in workflow.lines() {
        if line.starts_with("  ") && !line.starts_with("   ") && line.trim_end().ends_with(':') {
            tolerant = false;
        }
        if line.trim() == "continue-on-error: true" {
            tolerant = true;
        }
        if let Some(name) = line.trim().strip_prefix("- name: ") {
            if tolerant && name.starts_with("ci/") {
                allowed.push(name.to_string());
            }
        }
    }
    let mut recorded: Vec<String> = file.job.iter().map(|j| j.name.clone()).collect();
    recorded.sort();
    allowed.sort();
    assert_eq!(recorded, allowed);
    assert!(file.job.iter().all(|j| j.reason.trim().len() > 20));
}
