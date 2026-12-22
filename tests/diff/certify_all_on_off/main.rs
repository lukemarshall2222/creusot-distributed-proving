// Feature: creusot-distributed-proving, Property 33: Turning a feature on or off never flips a proof against a counter-model
// P-ID: P5.5.4 (certify-all mode)

//! Certify-all mode on and off (R5.5): every file of the CI corpus is
//! proved twice with the settings of its project and with certification
//! configured, once with certify-all off and once with it on. In the run
//! with certify-all every proof label is certified, and no Goal_Version
//! has a proof in one run and the prover answer Invalid in the other.
//!
//! The run with certify-all proves fewer Goals: a proof of a prover
//! without a Checkable_Proof_Format, or one for which the proof producer
//! gives no proof within its limits, is unchecked there. How many is
//! printed.
//!
//! The files are proved one after the other: a Session with certify-all
//! runs proof producers and the checker beside its solvers, and two of
//! them at once overload a developer machine. `DP_DIFF_ONLY=<text>` takes
//! only the corpus files whose name contains the text, and then does not
//! look at the totals over the corpus.
//!
//! Needs the development shell with the checker (`DP_ETHOS`,
//! `DP_CPC_SIGNATURE`) and the workspace executables
//! (`cargo build --workspace`).

use std::{
    collections::BTreeSet,
    fs,
    path::Path,
    process::Command,
    sync::Mutex,
    thread,
};

use dp_diff::{
    ci_corpus,
    found::{flips, found, Found},
    tools, CiCorpus, Tools,
};
use dp_formats::corpus::Status;

const PROOF_LABELS: [&str; 2] = ["proved-standalone", "certified"];

struct Runs<'a> {
    t: &'a Tools,
    corpus: &'a CiCorpus,
    scratch: &'a Path,
    lock: &'a Path,
    path: &'a str,
}

impl Runs<'_> {
    /// Proves a file of the corpus from nothing with the settings of its
    /// project and this certify-all setting; returns what it found and
    /// what the Session said.
    fn prove(&self, certify_all: bool, number: usize, project: &str, file: &str) -> (Found, String) {
        let which = if certify_all { "on" } else { "off" };
        let dir = self.scratch.join(format!("{which}-{number}"));
        fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
        for name in [file, "why3find.json"] {
            fs::copy(self.corpus.sources(project).join(name), dir.join(name)).unwrap();
        }
        // The one difference between the two runs.
        fs::write(dir.join("dp.toml"), format!("[certification]\nenabled = true\ncertify_all = {certify_all}\n")).unwrap();
        let out = Command::new(&self.t.frontend)
            .args(["prove", "-f", "--no-autodetect", "--no-autoload", file])
            .current_dir(&dir)
            .env("PATH", self.path)
            .env("DUNE_DIR_LOCATIONS", format!("why3find:lib:{}", self.t.home.join("share/why3find").display()))
            .env("WHY3CONFIG", self.t.home.join("creusot_why3.conf"))
            .env("DP_WHY3FIND", &self.t.patched)
            .env("DP_LOCK", self.lock)
            .env_remove("DP_CLUSTER")
            .output()
            .unwrap();
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(matches!(out.status.code(), Some(0 | 1)), "{which} {file}: {:?}: {said}", out.status);
        // One file was proved, so there is one proof file, whatever its name.
        let mut proofs = fs::read_dir(dir.join("why3find.proofs")).unwrap_or_else(|e| panic!("{which} {file}: {e}: {said}")).flatten();
        let proof_file = proofs.next().expect("a proof file").path();
        assert!(proofs.next().is_none());
        (found(&dir, &proof_file), said)
    }

    /// Both runs of a file.
    fn compare(&self, number: usize, project: &str, file: &str) -> Result<[Found; 2], String> {
        let (off, _) = self.prove(false, number, project, file);
        let (on, said) = self.prove(true, number, project, file);
        let what = format!("{project}/{file}");
        problems(&what, &off, &on, &said)?;
        // What is known to be false is proved by neither.
        for e in self.corpus.metadata.entries.iter().filter(|e| e.project == project && e.file == file) {
            let proved = [&off, &on].iter().any(|run| run.proved.contains_key(&e.path) || run.complete.contains(&e.path));
            if e.status == Status::Invalid && proved {
                return Err(format!("{what}: {} is invalid and has a proof", e.path));
            }
        }
        let labels = |run: &Found, label: &str| run.labelled.values().filter(|l| *l == label).count();
        eprintln!(
            "certify_all_on_off: {what}: off: {} proved-standalone, {} certified; on: {} certified, {} unchecked; {} Goals of the file proved off, {} on; {} and {} Goals answered Invalid",
            labels(&off, "proved-standalone"),
            labels(&off, "certified"),
            labels(&on, "certified"),
            labels(&on, "unchecked"),
            off.complete.len(),
            on.complete.len(),
            off.refuted.len(),
            on.refuted.len(),
        );
        // What the Session with certify-all says of its certificates, and
        // how often a certification ended for each reason that it logs.
        let count = |text: &str| said.lines().filter(|l| l.contains(text)).count();
        eprintln!(
            "certify_all_on_off: {what}: on: {}; no certificate within the limits: {}; print failed: {}; not accepted by the checker: {}; banned command: {}; assumption mismatch: {}",
            said.lines().find(|l| l.contains("certified Verdicts;")).map_or("no line about certificates", |l| l.trim_start_matches("dp-frontend: ")),
            count("produced no certificate within the limits"),
            count("the certifying print failed"),
            count("the checker did not accept the certificate"),
            count("the certificate has a banned command"),
            count("assumption mismatch, the certificate is not checked"),
        );
        for line in said.lines().filter(|l| l.contains("the certificate has a banned command")) {
            eprintln!("certify_all_on_off: {what}: {line}");
        }
        Ok([off, on])
    }
}

/// What P5.5.4 and Property 33 say of the two runs of a file; `said` is
/// the output of the Session with certify-all.
fn problems(what: &str, off: &Found, on: &Found, said: &str) -> Result<(), String> {
    // P5.5.4: every proof label of the run with certify-all is certified.
    let standalone: Vec<&String> = on.labelled.iter().filter(|(_, l)| *l == "proved-standalone").map(|(g, _)| g).collect();
    if !standalone.is_empty() {
        return Err(format!("{what}: proved-standalone in certify-all mode: {standalone:?}"));
    }
    if !said.contains("0 proved-standalone Verdicts") {
        return Err(format!("{what}: the Session with certify-all counts proved-standalone Verdicts: {said}"));
    }
    // A label outside the label set is no proof label, and none is here.
    if let Some((goal, label)) = on.labelled.iter().chain(&off.labelled).find(|(_, l)| l.starts_with("proved") && !PROOF_LABELS.contains(&l.as_str())) {
        return Err(format!("{what}: {goal} has the label {label}"));
    }
    let differ = flips(off, on);
    if !differ.is_empty() {
        return Err(format!("{what}: a proof in one run and a counter-model in the other: {differ:?}"));
    }
    if off.labelled.keys().all(|g| !on.labelled.contains_key(g)) {
        return Err(format!("{what}: the two runs have no Goal in common"));
    }
    Ok(())
}

#[test]
fn every_proof_label_of_a_certify_all_run_is_certified_and_nothing_flips() {
    let Some(t) = tools() else { return };
    if std::env::var_os("DP_ETHOS").is_none() || std::env::var_os("DP_CPC_SIGNATURE").is_none() {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "DP_ETHOS or DP_CPC_SIGNATURE is not set");
        eprintln!("DP_ETHOS or DP_CPC_SIGNATURE is not set: test skipped");
        return;
    }
    let corpus = ci_corpus();
    let scratch = std::env::temp_dir().join(format!("dp-certify-all-on-off-{}", std::process::id()));
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch).unwrap();
    let lock = scratch.join("lock.toml");
    fs::write(&lock, &t.lock).unwrap();
    let path = format!("{}:{}", t.home.join("bin").display(), std::env::var("PATH").unwrap());
    let runs = Runs { t: &t, corpus: &corpus, scratch: &scratch, lock: &lock, path: &path };

    let files: BTreeSet<(&str, &str)> = corpus.metadata.entries.iter().map(|e| (e.project.as_str(), e.file.as_str())).collect();
    // The largest file first, so that it does not run alone in the end.
    let mut files: Vec<_> = files.into_iter().collect();
    // For a look at some files: those whose name contains the text.
    let only = std::env::var("DP_DIFF_ONLY").ok();
    if let Some(only) = &only {
        files.retain(|(_, file)| file.contains(only.as_str()));
        eprintln!("certify_all_on_off: DP_DIFF_ONLY: {} files", files.len());
    }
    files.sort_by_key(|(project, file)| std::cmp::Reverse(fs::metadata(corpus.sources(project).join(file)).map_or(0, |m| m.len())));
    let queue = Mutex::new(files.iter().enumerate());
    let (failed, all) = (Mutex::new(Vec::new()), Mutex::new([Found::default(), Found::default()]));
    // One file at a time: a Session with certify-all runs the provers,
    // the proof producers and the checker of its Goals side by side.
    thread::scope(|scope| {
        for _ in 0..1 {
            scope.spawn(|| loop {
                let Some((number, (project, file))) = ({ queue.lock().unwrap().next() }) else { break };
                match runs.compare(number, project, file) {
                    Ok(found) => {
                        for (sum, one) in all.lock().unwrap().iter_mut().zip(found) {
                            let prefix = |goal: String| format!("{project}/{file}:{goal}");
                            sum.add(Found {
                                proved: one.proved.into_iter().map(|(g, p)| (prefix(g), p)).collect(),
                                refuted: one.refuted.into_iter().map(prefix).collect(),
                                complete: one.complete.into_iter().map(prefix).collect(),
                                labelled: one.labelled.into_iter().map(|(g, l)| (prefix(g), l)).collect(),
                            });
                        }
                    }
                    Err(problem) => failed.lock().unwrap().push(problem),
                }
            });
        }
    });
    let failed = failed.into_inner().unwrap();
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    let [off, on] = all.into_inner().unwrap();
    let labels = |run: &Found, label: &str| run.labelled.values().filter(|l| *l == label).count();
    eprintln!(
        "certify_all_on_off: the corpus: off: {} proved-standalone; on: {} certified, {} unchecked",
        labels(&off, "proved-standalone"),
        labels(&on, "certified"),
        labels(&on, "unchecked")
    );
    // The comparison compared something: the run without certify-all has
    // its proofs by the first route, and the run with it has certificates.
    if only.is_none() {
        assert!(labels(&off, "proved-standalone") > 100, "{} proved-standalone without certify-all", labels(&off, "proved-standalone"));
        assert!(labels(&on, "certified") > 0, "nothing was certified with certify-all");
    }
    assert_eq!(labels(&on, "proved-standalone"), 0);
    fs::remove_dir_all(&scratch).unwrap();
}

/// The comparison can fail: for a proved-standalone label in the run with
/// certify-all, for a Session that counts one, and for a flip in either
/// direction.
#[test]
fn a_label_of_the_first_route_in_a_certify_all_run_is_found() {
    let run = |labels: &[(&str, &str)], refuted: &[&str]| Found {
        labelled: labels.iter().map(|(g, l)| (g.to_string(), l.to_string())).collect(),
        proved: labels
            .iter()
            .filter(|(_, l)| PROOF_LABELS.contains(l))
            .map(|(g, _)| (g.to_string(), vec![dp_formats::proofjson::Place::Local]))
            .collect(),
        refuted: refuted.iter().map(|g| g.to_string()).collect(),
        ..Found::default()
    };
    let none = "dp-frontend: 0 proved-standalone Verdicts (0 from Workers, 0 Result_Cache hits)";
    let off = run(&[("T.a", "proved-standalone"), ("T.b", "unknown")], &[]);
    let on = run(&[("T.a", "certified"), ("T.b", "unknown")], &[]);
    assert_eq!(problems("f", &off, &on, none), Ok(()));
    assert_eq!(problems("f", &off, &run(&[("T.a", "unchecked"), ("T.b", "unknown")], &[]), none), Ok(()));
    let fails = |on: &Found, said: &str, expected: &str| {
        let problem = problems("f", &off, on, said).expect_err(expected);
        assert!(problem.contains(expected), "{problem}");
    };
    fails(&off, none, "proved-standalone in certify-all mode: [\"T.a\"]");
    fails(&on, "dp-frontend: 1 proved-standalone Verdicts", "counts proved-standalone Verdicts");
    fails(&run(&[("T.a", "unchecked")], &["T.a"]), none, "a proof in one run and a counter-model in the other: [\"T.a\"]");
    let refuted_off = run(&[("T.a", "invalid")], &["T.a"]);
    assert!(problems("f", &refuted_off, &on, none).unwrap_err().contains("a counter-model in the other"));
    fails(&run(&[("T.c", "certified")], &[]), none, "no Goal in common");
    fails(&run(&[("T.a", "proved-somehow")], &[]), none, "has the label proved-somehow");
}
