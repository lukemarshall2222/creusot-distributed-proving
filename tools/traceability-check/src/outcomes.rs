//! Job outcomes (R7.11 criteria 3 and 8, P7.11.5, P7.11.7).
//!
//! `ci/traceability` runs after every other `ci/` job of the commit. It
//! reads from the CI system (TB-18) how each of them ended, and the runs
//! of the scheduled jobs, and fails when a job that is named for a
//! requirement in scope did not pass.
//!
//! A scheduled job does not run on the commit under test. Its
//! *acceptable run* is the most recent run within the allowed age whose
//! commit is the commit under test or an ancestor of it, with no file
//! under the job's declared input paths changed since. A requirement
//! whose scheduled job has no acceptable run is *pending*: that is
//! reported on every run, and fails only a commit with a release tag.
//!
//! `fetch.py` downloads what the CI system says into a directory; this
//! module reads the directory, asks git about ancestors and changes, and
//! decides. Without the directory (on a developer machine) nothing is
//! decided, and the tool says so.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    process::Command,
};

use serde::Deserialize;

use crate::{Group, Table};

/// One run of a scheduled job.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub job: String,
    /// The commit that the run ran on.
    pub commit: String,
    /// When the run was created, in seconds since 1970.
    pub created: i64,
    pub passed: bool,
}

/// What the CI system said.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Facts {
    /// How each `ci/` job ended on the commit under test: `success`, or
    /// another conclusion of the CI system.
    pub ci: BTreeMap<String, String>,
    pub scheduled: Vec<Run>,
}

/// What git knows of the commit under test.
pub trait History {
    /// The commit is the commit under test or an ancestor of it.
    fn is_ancestor(&self, commit: &str) -> bool;
    /// A file under one of the paths differs between the commit and the
    /// commit under test.
    fn changed(&self, commit: &str, paths: &[String]) -> bool;
}

/// The setting of a check.
#[derive(Clone, Debug)]
pub struct Setting {
    /// Now, in seconds since 1970.
    pub now: i64,
    /// `<TBD-25>`: the greatest age of an acceptable run, in days.
    pub max_age_days: u64,
    /// The commit under test carries a release tag.
    pub release: bool,
}

/// A `ci/` job that the workflow reports and does not gate on yet, with
/// the reason (`not-gating.toml`). It is a decision outside the
/// requirements, so every run prints it.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct NotGating {
    pub name: String,
    pub reason: String,
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct NotGatingFile {
    #[serde(default)]
    pub job: Vec<NotGating>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    /// What makes `ci/traceability` fail.
    pub problems: Vec<String>,
    /// What is printed and fails nothing: pending requirements on a
    /// commit without a release tag, and jobs that do not gate yet.
    pub notices: Vec<String>,
}

/// P7.11.7: the acceptable run of a scheduled job.
pub fn acceptable<'a>(
    job: &str,
    inputs: &[String],
    facts: &'a Facts,
    setting: &Setting,
    history: &dyn History,
) -> Option<&'a Run> {
    let oldest = setting.now - setting.max_age_days as i64 * 86_400;
    facts
        .scheduled
        .iter()
        .filter(|run| run.job == job && run.created >= oldest && run.created <= setting.now)
        .filter(|run| history.is_ancestor(&run.commit) && !history.changed(&run.commit, inputs))
        .max_by_key(|run| run.created)
}

/// Criteria 3 and 8 for the rows in scope.
pub fn check(
    table: &Table,
    groups: &[Group],
    facts: &Facts,
    setting: &Setting,
    history: &dyn History,
    not_gating: &[NotGating],
) -> Report {
    let mut report = Report::default();
    let inputs: BTreeMap<&str, &[String]> =
        groups.iter().flat_map(|g| &g.steps).map(|s| (s.job.as_str(), s.inputs.as_slice())).collect();
    let excused = |job: &str| not_gating.iter().find(|n| n.name == job);
    let mut named: BTreeSet<&str> = BTreeSet::new();
    for row in table.row.iter().filter(|r| r.scope == "in scope") {
        for job in &row.jobs {
            named.insert(job);
            if job == "ci/traceability" {
                // Its outcome is not an input of its own check (P7.11.8).
                continue;
            }
            if job.starts_with("ci/") {
                let conclusion = facts.ci.get(job).map(String::as_str);
                if conclusion == Some("success") {
                    continue;
                }
                let how = conclusion.map_or("has no outcome".to_string(), |c| format!("ended with {c:?}"));
                match excused(job) {
                    Some(n) => report.notices.push(format!("{}: {job} {how}; it does not gate yet: {}", row.req, n.reason)),
                    None => report.problems.push(format!("{}: {job} did not pass on the commit under test: it {how}", row.req)),
                }
            } else {
                let declared = inputs.get(job.as_str()).copied().unwrap_or(&[]);
                match acceptable(job, declared, facts, setting, history) {
                    Some(run) if run.passed => {}
                    Some(run) => report.problems.push(format!(
                        "{}: the acceptable run of {job}, on commit {}, did not pass",
                        row.req, run.commit
                    )),
                    None => {
                        let line = format!(
                            "{} is pending: {job} has no acceptable run within {} days",
                            row.req, setting.max_age_days
                        );
                        if setting.release {
                            report.problems.push(format!("{line}, and the commit carries a release tag"));
                        } else {
                            report.notices.push(line);
                        }
                    }
                }
            }
        }
    }
    for n in not_gating {
        if n.reason.trim().is_empty() {
            report.problems.push(format!("not-gating.toml: {} has no reason", n.name));
        }
        if !n.name.starts_with("ci/") || n.name == "ci/traceability" {
            report.problems.push(format!("not-gating.toml: {} is no ci/ job that can be excused", n.name));
        }
        if facts.ci.get(&n.name).map(String::as_str) == Some("success") {
            report.problems.push(format!("not-gating.toml: {} passed; it gates from now on, remove its record", n.name));
        }
        if !named.contains(n.name.as_str()) && !n.name.is_empty() {
            report.notices.push(format!("not-gating.toml: {} is named for no requirement in scope", n.name));
        }
    }
    report
}

// ---- What the CI system said, as GitHub's API gives it --------------------

#[derive(Deserialize)]
struct ApiStep {
    name: String,
    conclusion: Option<String>,
}

#[derive(Deserialize)]
struct ApiJob {
    #[serde(default)]
    steps: Vec<ApiStep>,
}

#[derive(Deserialize)]
struct ApiJobs {
    jobs: Vec<ApiJob>,
}

#[derive(Deserialize)]
struct ApiRun {
    head_sha: String,
    created_at: String,
    jobs: Vec<ApiJob>,
}

#[derive(Deserialize)]
struct ApiRuns {
    runs: Vec<ApiRun>,
}

fn is_listed(name: &str) -> bool {
    name.starts_with("ci/") || name.starts_with("sched/")
}

/// Seconds since 1970 of a time as GitHub prints it: `2026-12-11T03:17:00Z`.
pub fn seconds(time: &str) -> Option<i64> {
    let b = time.as_bytes();
    if b.len() != 20 || b[4] != b'-' || b[7] != b'-' || b[10] != b'T' || b[13] != b':' || b[16] != b':' || b[19] != b'Z' {
        return None;
    }
    let n = |from: usize, to: usize| time.get(from..to)?.parse::<i64>().ok();
    let (y, m, d, h, min, s) = (n(0, 4)?, n(5, 7)?, n(8, 10)?, n(11, 13)?, n(14, 16)?, n(17, 19)?);
    if !(1..=12).contains(&m) || !(1..=31).contains(&d) || h > 23 || min > 59 || s > 60 {
        return None;
    }
    // Days since 1970 of a date of the Gregorian calendar.
    let y = if m <= 2 { y - 1 } else { y };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400);
    let doy = (153 * (if m > 2 { m - 3 } else { m + 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    Some((era * 146_097 + doe - 719_468) * 86_400 + h * 3600 + min * 60 + s)
}

/// Reads the two documents that `fetch.py` wrote: the jobs of this run of
/// the workflow, and the completed runs of the scheduled workflow with
/// their jobs. A CI job is a step that carries its name.
pub fn facts(ci_jobs: &str, sched_runs: &str) -> Result<Facts, String> {
    let ci: ApiJobs = serde_json::from_str(ci_jobs).map_err(|e| format!("ci-jobs.json: {e}"))?;
    let sched: ApiRuns = serde_json::from_str(sched_runs).map_err(|e| format!("sched-runs.json: {e}"))?;
    let mut facts = Facts::default();
    for step in ci.jobs.iter().flat_map(|j| &j.steps).filter(|s| s.name.starts_with("ci/")) {
        // A step that has not ended has no conclusion.
        let conclusion = step.conclusion.clone().unwrap_or_else(|| "not ended".to_string());
        // A job that is there twice passed only if it passed each time.
        let entry = facts.ci.entry(step.name.clone()).or_insert_with(|| conclusion.clone());
        if conclusion != "success" {
            *entry = conclusion;
        }
    }
    for run in &sched.runs {
        let created = seconds(&run.created_at).ok_or_else(|| format!("sched-runs.json: the time {:?}", run.created_at))?;
        for step in run.jobs.iter().flat_map(|j| &j.steps).filter(|s| is_listed(&s.name)) {
            match step.conclusion.as_deref() {
                // A step that was skipped, for want of inputs, is no run.
                None | Some("skipped") => {}
                Some(conclusion) => facts.scheduled.push(Run {
                    job: step.name.clone(),
                    commit: run.head_sha.clone(),
                    created,
                    passed: conclusion == "success",
                }),
            }
        }
    }
    Ok(facts)
}

/// git in a checkout whose HEAD is the commit under test.
pub struct Git<'a> {
    pub root: &'a Path,
}

impl Git<'_> {
    fn git(&self, args: &[&str]) -> Option<std::process::Output> {
        Command::new("git").args(args).current_dir(self.root).output().ok()
    }

    /// A tag `v<digit>…` points at the commit under test.
    pub fn release(&self) -> bool {
        self.git(&["tag", "--points-at", "HEAD"]).is_some_and(|out| {
            String::from_utf8_lossy(&out.stdout)
                .lines()
                .any(|tag| tag.strip_prefix('v').is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit())))
        })
    }
}

fn is_commit_name(commit: &str) -> bool {
    commit.len() >= 7 && commit.bytes().all(|b| b.is_ascii_hexdigit())
}

impl History for Git<'_> {
    fn is_ancestor(&self, commit: &str) -> bool {
        // A commit that this checkout does not have is no known ancestor.
        is_commit_name(commit)
            && self.git(&["merge-base", "--is-ancestor", commit, "HEAD"]).is_some_and(|out| out.status.success())
    }

    fn changed(&self, commit: &str, paths: &[String]) -> bool {
        if !is_commit_name(commit) {
            return true;
        }
        let mut args = vec!["diff", "--quiet", commit, "HEAD", "--"];
        args.extend(paths.iter().map(String::as_str));
        // Anything but "no difference" counts as a change.
        !self.git(&args).is_some_and(|out| out.status.success())
    }
}

/// The check of the repository at `root` with the documents of `dir`.
pub fn run(root: &Path, dir: &Path, max_age_days: u64, now: i64) -> Result<Report, String> {
    let read = |path: std::path::PathBuf| std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()));
    let facts = facts(&read(dir.join("ci-jobs.json"))?, &read(dir.join("sched-runs.json"))?)?;
    let inputs = crate::Inputs::load(root)?;
    let table: Table = toml::from_str(&inputs.table).map_err(|e| format!("docs/traceability.toml: {e}"))?;
    let groups: Vec<Group> = inputs.workflows.iter().flat_map(|w| crate::structure(w)).collect();
    let not_gating: NotGatingFile = toml::from_str(&read(root.join("tools/traceability-check/not-gating.toml"))?)
        .map_err(|e| format!("not-gating.toml: {e}"))?;
    let git = Git { root };
    let setting = Setting { now, max_age_days, release: git.release() };
    Ok(check(&table, &groups, &facts, &setting, &git, &not_gating.job))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Row, Step};

    /// A history given by hand: the ancestors, and the commits since
    /// which a path changed.
    struct Fake {
        ancestors: Vec<&'static str>,
        changed: Vec<(&'static str, &'static str)>,
    }

    impl History for Fake {
        fn is_ancestor(&self, commit: &str) -> bool {
            self.ancestors.contains(&commit)
        }
        fn changed(&self, commit: &str, paths: &[String]) -> bool {
            self.changed.iter().any(|(c, p)| *c == commit && paths.iter().any(|q| q == p))
        }
    }

    const DAY: i64 = 86_400;
    const NOW: i64 = 1000 * DAY;

    fn row(req: &str, scope: &str, jobs: &[&str]) -> Row {
        Row {
            req: req.into(),
            class: "Functional".into(),
            scope: scope.into(),
            properties: vec![],
            functions: vec![],
            artifacts: vec![],
            jobs: jobs.iter().map(|j| j.to_string()).collect(),
            trust: vec![],
            verification: vec![],
        }
    }

    fn groups() -> Vec<Group> {
        vec![Group {
            name: "nightly".into(),
            needs: vec![],
            steps: vec![
                Step { job: "sched/sim-nightly".into(), inputs: vec!["tests/sim/".into(), "crates/".into()] },
                Step { job: "sched/fuzz-nightly".into(), inputs: vec!["fuzz/".into()] },
            ],
        }]
    }

    fn sched(job: &str, commit: &str, age_days: i64, passed: bool) -> Run {
        Run { job: job.into(), commit: commit.into(), created: NOW - age_days * DAY, passed }
    }

    fn setting(release: bool) -> Setting {
        Setting { now: NOW, max_age_days: 8, release }
    }

    fn history() -> Fake {
        Fake { ancestors: vec!["aaaaaaa", "bbbbbbb", "ccccccc"], changed: vec![] }
    }

    fn table(rows: Vec<Row>) -> Table {
        Table { row: rows }
    }

    fn ci(outcomes: &[(&str, &str)]) -> BTreeMap<String, String> {
        outcomes.iter().map(|(j, c)| (j.to_string(), c.to_string())).collect()
    }

    // Criterion 3, first part: a ci/ job of a row in scope passed on the
    // commit under test, or the check fails. A deferred row is not judged.
    #[test]
    fn a_ci_job_of_a_row_in_scope_must_have_passed() {
        let t = table(vec![row("R1.3", "in scope", &["ci/test", "ci/traceability"]), row("R1.1", "deferred", &["ci/sim"])]);
        let run = |outcomes: &[(&str, &str)]| {
            check(&t, &groups(), &Facts { ci: ci(outcomes), scheduled: vec![] }, &setting(false), &history(), &[])
        };
        assert_eq!(run(&[("ci/test", "success")]), Report::default());
        // The deferred row's job failed: nothing is said.
        assert_eq!(run(&[("ci/test", "success"), ("ci/sim", "failure")]), Report::default());
        for conclusion in ["failure", "cancelled", "skipped", "timed_out", "not ended"] {
            let report = run(&[("ci/test", conclusion)]);
            assert_eq!(report.problems.len(), 1, "{conclusion}");
            assert!(report.problems[0].contains("R1.3: ci/test did not pass"));
        }
        // No outcome at all is not a pass.
        assert!(run(&[]).problems[0].contains("has no outcome"));
        // The outcome of ci/traceability itself is never read.
        assert_eq!(run(&[("ci/test", "success"), ("ci/traceability", "failure")]), Report::default());
    }

    // P7.11.7: the acceptable run is the most recent one that is young
    // enough, on an ancestor, with unchanged inputs.
    #[test]
    fn the_acceptable_run_is_the_most_recent_one_that_qualifies() {
        let job = "sched/sim-nightly";
        let inputs = vec!["tests/sim/".to_string(), "crates/".to_string()];
        let facts = Facts {
            ci: BTreeMap::new(),
            scheduled: vec![
                sched(job, "aaaaaaa", 7, true),
                sched(job, "bbbbbbb", 3, false),
                sched(job, "ccccccc", 1, true),
                // Not an ancestor, of another job, too old, from the future.
                sched(job, "ddddddd", 0, true),
                sched("sched/fuzz-nightly", "ccccccc", 0, false),
                sched(job, "aaaaaaa", 9, true),
                sched(job, "aaaaaaa", -1, true),
            ],
        };
        let pick = |h: &Fake, max: u64| {
            acceptable(job, &inputs, &facts, &Setting { now: NOW, max_age_days: max, release: false }, h).map(|r| r.commit.as_str())
        };
        assert_eq!(pick(&history(), 8), Some("ccccccc"));
        // The inputs changed since the latest run: the one before it.
        let h = Fake { ancestors: history().ancestors, changed: vec![("ccccccc", "crates/")] };
        assert_eq!(pick(&h, 8), Some("bbbbbbb"));
        // A change under a path that the job does not declare is none.
        let h = Fake { ancestors: history().ancestors, changed: vec![("ccccccc", "fuzz/")] };
        assert_eq!(pick(&h, 8), Some("ccccccc"));
        // The age: exactly the limit counts, one day more does not.
        let h = Fake { ancestors: vec!["aaaaaaa"], changed: vec![] };
        assert_eq!(pick(&h, 7), Some("aaaaaaa"));
        assert_eq!(pick(&h, 6), None);
        assert_eq!(pick(&Fake { ancestors: vec![], changed: vec![] }, 8), None);
    }

    // Criteria 3 (second part) and 8: the acceptable run must have
    // passed; without one the requirement is pending, which fails only a
    // release-tagged commit.
    #[test]
    fn a_scheduled_job_fails_by_its_acceptable_run_and_is_pending_without_one() {
        let job = "sched/sim-nightly";
        let t = table(vec![row("R1.6", "in scope", &[job]), row("R3.6", "deferred", &["sched/fuzz-nightly"])]);
        let run = |scheduled: Vec<Run>, release: bool, h: &Fake| {
            check(&t, &groups(), &Facts { ci: BTreeMap::new(), scheduled }, &setting(release), h, &[])
        };
        for release in [false, true] {
            assert_eq!(run(vec![sched(job, "ccccccc", 1, true)], release, &history()), Report::default());
            let failed = run(vec![sched(job, "bbbbbbb", 2, true), sched(job, "ccccccc", 1, false)], release, &history());
            assert_eq!(failed.problems.len(), 1);
            assert!(failed.problems[0].contains("R1.6: the acceptable run of sched/sim-nightly, on commit ccccccc"));
        }
        // No acceptable run: a notice on a pull request, a failure on a
        // release-tagged commit.
        let pending = run(vec![], false, &history());
        assert!(pending.problems.is_empty());
        assert_eq!(pending.notices, ["R1.6 is pending: sched/sim-nightly has no acceptable run within 8 days"]);
        let tagged = run(vec![], true, &history());
        assert!(tagged.notices.is_empty());
        assert!(tagged.problems[0].contains("R1.6 is pending") && tagged.problems[0].contains("release tag"));
        // P7.11.6, last change: on a release-tagged commit, a file under
        // the declared input paths changed after the job's last run.
        let h = Fake { ancestors: history().ancestors, changed: vec![("ccccccc", "tests/sim/")] };
        assert!(run(vec![sched(job, "ccccccc", 1, true)], true, &h).problems[0].contains("R1.6 is pending"));
        assert!(run(vec![sched(job, "ccccccc", 1, true)], false, &h).problems.is_empty());
    }

    #[test]
    fn a_job_that_does_not_gate_yet_is_reported_and_must_be_removed_once_it_passes() {
        let t = table(vec![row("R7.7", "in scope", &["ci/repro-build", "ci/test"])]);
        let excused = [NotGating { name: "ci/repro-build".into(), reason: "not built on Linux yet".into() }];
        let run = |outcomes: &[(&str, &str)], excused: &[NotGating]| {
            check(&t, &groups(), &Facts { ci: ci(outcomes), scheduled: vec![] }, &setting(true), &history(), excused)
        };
        let report = run(&[("ci/repro-build", "failure"), ("ci/test", "success")], &excused);
        assert!(report.problems.is_empty());
        assert!(report.notices[0].contains("ci/repro-build ended with \"failure\"; it does not gate yet: not built on Linux yet"));
        // Without the record it fails; the record excuses no other job.
        assert_eq!(run(&[("ci/repro-build", "failure"), ("ci/test", "success")], &[]).problems.len(), 1);
        assert_eq!(run(&[("ci/repro-build", "failure"), ("ci/test", "failure")], &excused).problems.len(), 1);
        // Once the job passes, the record itself is the problem.
        assert!(run(&[("ci/repro-build", "success"), ("ci/test", "success")], &excused).problems[0].contains("remove its record"));
        // A record needs a reason and a ci/ job other than ci/traceability.
        let bad = [NotGating { name: "ci/repro-build".into(), reason: " ".into() }];
        assert!(run(&[("ci/test", "success")], &bad).problems[0].contains("no reason"));
        for name in ["sched/sim-nightly", "ci/traceability"] {
            let bad = [NotGating { name: name.into(), reason: "r".into() }];
            assert!(run(&[("ci/repro-build", "success"), ("ci/test", "success")], &bad).problems[0].contains("no ci/ job"));
        }
    }

    #[test]
    fn the_documents_of_the_ci_system_are_read_by_step_names() {
        let ci_jobs = r#"{"total_count":2,"jobs":[
            {"name":"checks","conclusion":"success","steps":[
                {"name":"Set up job","conclusion":"success","number":1},
                {"name":"ci/test","conclusion":"success","number":2},
                {"name":"ci/sim","conclusion":"failure","number":3},
                {"name":"ci/replay","conclusion":"skipped","number":4}]},
            {"name":"kani","conclusion":"failure","steps":[{"name":"ci/kani","conclusion":null}]},
            {"name":"again","steps":[{"name":"ci/sim","conclusion":"success"},{"name":"ci/test","conclusion":"cancelled"}]}]}"#;
        let sched_runs = r#"{"runs":[
            {"head_sha":"aaaaaaa","created_at":"2026-12-10T02:47:13Z","jobs":[
                {"name":"nightly","steps":[
                    {"name":"sched/sim-nightly","conclusion":"success"},
                    {"name":"sched/fuzz-nightly","conclusion":"failure"},
                    {"name":"Post checkout","conclusion":"success"}]},
                {"name":"apalache","steps":[{"name":"sched/apalache-nightly","conclusion":"skipped"}]}]},
            {"head_sha":"bbbbbbb","created_at":"1970-01-02T00:00:01Z","jobs":[{"steps":[{"name":"sched/eval","conclusion":null}]}]}]}"#;
        let facts = facts(ci_jobs, sched_runs).unwrap();
        assert_eq!(
            facts.ci,
            ci(&[("ci/test", "cancelled"), ("ci/sim", "failure"), ("ci/replay", "skipped"), ("ci/kani", "not ended")])
        );
        let created = seconds("2026-12-10T02:47:13Z").unwrap();
        assert_eq!(
            facts.scheduled,
            [
                Run { job: "sched/sim-nightly".into(), commit: "aaaaaaa".into(), created, passed: true },
                Run { job: "sched/fuzz-nightly".into(), commit: "aaaaaaa".into(), created, passed: false },
            ]
        );
        assert!(super::facts("{}", sched_runs).is_err());
        assert!(super::facts(ci_jobs, r#"{"runs":[{"head_sha":"a","created_at":"yesterday","jobs":[]}]}"#).is_err());
    }

    #[test]
    fn times_are_seconds_since_1970() {
        assert_eq!(seconds("1970-01-01T00:00:00Z"), Some(0));
        assert_eq!(seconds("1970-01-02T00:00:01Z"), Some(86_401));
        assert_eq!(seconds("2000-03-01T00:00:00Z"), Some(951_868_800));
        assert_eq!(seconds("2024-02-29T12:30:45Z"), Some(1_709_209_845));
        assert_eq!(seconds("2026-12-11T03:17:00Z"), Some(1_796_959_020));
        for bad in ["", "2026-12-11", "2026-12-11 03:17:00Z", "2026-13-11T03:17:00Z", "2026-12-11T03:17:00+01", "2026-12-11T24:00:00Z"] {
            assert_eq!(seconds(bad), None, "{bad}");
        }
    }
}
