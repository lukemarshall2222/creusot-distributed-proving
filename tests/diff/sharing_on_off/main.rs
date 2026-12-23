// Feature: creusot-distributed-proving, Property 33: Turning a feature on or off never flips a proof against a counter-model
// P-ID: P3.1.3 (the within-goal sharing option)

//! Within-goal sharing on and off (R3.1 criteria 2 and 5): every file of
//! the CI corpus is proved twice on one Cluster, with the settings of its
//! project, two Jobs for every prover call and certification configured;
//! once without the within-goal sharing option and once with it, the
//! Workers then running the Sharing_Solvers and exchanging Lemmas through
//! a Lemma_Pool. No Goal_Version has a proof in one run and the prover
//! answer Invalid in the other.
//!
//! The two runs need not prove the same Goals. With sharing a Result of a
//! Job that may import is a Lemma_Dependent_Result, which is a proof only
//! with a certificate, and a prover without a Checkable_Proof_Format gives
//! none; Jobs of Alt-Ergo take no part and keep their labels. How many
//! Goals each run proved is printed.
//!
//! The files are proved one after the other: a Session with certification
//! runs proof producers and the checker beside the solvers of the
//! Workers. `DP_DIFF_ONLY=<text>` takes only the corpus files whose name
//! contains the text, and then does not look at the totals over the
//! corpus.
//!
//! Needs the development shell with the checker (`DP_ETHOS`,
//! `DP_CPC_SIGNATURE`) and the Sharing_Solvers (`DP_SHARING_SOLVERS`), and
//! the workspace executables (`cargo build --workspace`).

use std::{
    collections::BTreeSet,
    fs,
    io::{BufRead, BufReader},
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread,
    time::Duration,
};

use dp_diff::{
    ci_corpus,
    found::{flips, found, Found},
    tools, CiCorpus, Tools,
};
use dp_formats::corpus::Status;

/// Processes that end with the test.
struct Guard(Vec<Child>);

impl Drop for Guard {
    fn drop(&mut self) {
        for child in &mut self.0 {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn free_port() -> u16 {
    TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port()
}

fn wait_for(address: &str, what: &str) {
    let listens = |_| {
        thread::sleep(Duration::from_millis(25));
        TcpStream::connect(address).is_ok()
    };
    assert!((0..400).any(listens), "{what} does not listen");
}

/// A Coordinator, a Lemma_Pool and two Workers that have the
/// Sharing_Solvers; returns the variables of a Session that uses the
/// Cluster, and the address of the Lemma_Pool.
fn cluster(t: &Tools, dir: &Path, lock: &Path, path: &str, solvers: &str) -> (Guard, Vec<(String, String)>, String) {
    let bin = t.frontend.parent().unwrap();
    let file = |name: &str| dir.join(name).display().to_string();
    let run = |program: &str, args: &[&str]| {
        let out = Command::new(bin.join(program)).args(args).output().unwrap_or_else(|e| panic!("{program}: {e}"));
        assert!(out.status.success(), "{program}: {}", String::from_utf8_lossy(&out.stderr));
        out.stdout
    };
    let keygen = |program: &str, name: &str| String::from_utf8(run(program, &["keygen", &file(name)])).unwrap().trim().to_string();
    let operator = keygen("dp-operator", "operator.key");
    let workers = ["w1", "w2"].map(|w| format!("{w}={}", keygen("dp-worker", &format!("{w}.key"))));
    let signed = run("dp-operator", &["sign-registry", &file("operator.key"), "1", &workers[0], &workers[1]]);
    fs::write(dir.join("registry"), signed).unwrap();
    let address = format!("127.0.0.1:{}", free_port());
    let pool_address = format!("127.0.0.1:{}", free_port());
    let coordinator = Command::new(bin.join("dp-coordinator"))
        .args(["--listen", &address, "--with-parent", "yes", "--registry", &file("registry"), "--operator-key", &operator])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let mut guard = Guard(vec![coordinator]);
    wait_for(&address, "the Coordinator");
    let pool = Command::new(bin.join("dp-pool"))
        .args(["--listen", &pool_address, "--with-parent", "yes", "--trace", &file("pool.trace")])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    guard.0.push(pool);
    wait_for(&pool_address, "the Lemma_Pool");
    for w in ["w1", "w2"] {
        let mut child = Command::new(bin.join("dp-worker"))
            .args(["run", "--coordinator", &address, "--id", w, "--with-parent", "yes", "--key", &file(&format!("{w}.key"))])
            .args(["--pool", &pool_address, "--operator-key", &operator, "--sharing-solvers", solvers])
            .arg("--why3-conf")
            .arg(t.home.join("creusot_why3.conf"))
            .arg("--lock")
            .arg(lock)
            .env("PATH", path)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let mut out = BufReader::new(child.stdout.take().unwrap());
        let mut line = String::new();
        out.read_line(&mut line).unwrap();
        assert!(line.contains("connected"), "{line:?}");
        // A Worker says a line for each connection; the pipe stays open.
        thread::spawn(move || std::io::copy(&mut out, &mut std::io::sink()));
        guard.0.push(child);
    }
    // The Coordinator reads the Workers' first messages a moment later.
    thread::sleep(Duration::from_millis(500));
    let variables = [
        ("DP_CLUSTER", format!("tcp://{address}")),
        ("DP_REGISTRY", file("registry")),
        ("DP_OPERATOR_KEY", operator),
        ("DP_PORTFOLIO_SEEDS", "2".to_string()),
        ("DP_JOB_MARGIN_SECONDS", "5".to_string()),
    ];
    (guard, variables.map(|(name, value)| (name.to_string(), value)).to_vec(), pool_address)
}

struct Runs<'a> {
    t: &'a Tools,
    corpus: &'a CiCorpus,
    scratch: &'a Path,
    lock: &'a Path,
    path: &'a str,
    variables: &'a [(String, String)],
    pool: &'a str,
}

impl Runs<'_> {
    /// Proves a file of the corpus from nothing on the Cluster with the
    /// settings of its project and this setting of the within-goal sharing
    /// option; returns what it found and what the Session said.
    fn prove(&self, sharing: bool, number: usize, project: &str, file: &str) -> (Found, String) {
        let which = if sharing { "on" } else { "off" };
        let dir = self.scratch.join(format!("{which}-{number}"));
        fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
        fs::copy(self.corpus.sources(project).join(file), dir.join(file)).unwrap();
        // The settings of the project, but for the first pass: without a
        // budget for it every Goal goes to the Cluster, in both runs. A
        // Goal that is proved on this machine has no Job, and the option
        // changes nothing for it.
        let settings = fs::read_to_string(self.corpus.sources(project).join("why3find.json")).unwrap();
        let mut settings: serde_json::Value = serde_json::from_str(&settings).unwrap();
        settings["fast"] = serde_json::json!(0.0);
        fs::write(dir.join("why3find.json"), serde_json::to_string_pretty(&settings).unwrap()).unwrap();
        // The one difference between the two runs: the option, and with it
        // the address of the Lemma_Pool, which the option needs.
        fs::write(dir.join("dp.toml"), format!("[certification]\nenabled = true\n[sharing]\nwithin_goal = {sharing}\n")).unwrap();
        let mut command = Command::new(&self.t.frontend);
        command
            .args(["prove", "-f", "--no-autodetect", "--no-autoload", file])
            .current_dir(&dir)
            .env("PATH", self.path)
            .env("DUNE_DIR_LOCATIONS", format!("why3find:lib:{}", self.t.home.join("share/why3find").display()))
            .env("WHY3CONFIG", self.t.home.join("creusot_why3.conf"))
            .env("DP_WHY3FIND", &self.t.patched)
            .env("DP_LOCK", self.lock)
            .env_remove("DP_LEMMA_POOL")
            .envs(self.variables.iter().map(|(name, value)| (name, value)));
        if sharing {
            command.env("DP_LEMMA_POOL", self.pool.to_string());
        }
        let out = command.output().unwrap();
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        assert!(matches!(out.status.code(), Some(0 | 1)), "{which} {file}: {:?}: {said}", out.status);
        assert!(!said.contains("is silent") && !said.contains("no connection"), "{which} {file}: the Cluster was lost: {said}");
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
        problems(&what, &off, &on)?;
        // What is known to be false is proved by neither.
        for e in self.corpus.metadata.entries.iter().filter(|e| e.project == project && e.file == file) {
            let proved = [&off, &on].iter().any(|run| run.proved.contains_key(&e.path) || run.complete.contains(&e.path));
            if e.status == Status::Invalid && proved {
                return Err(format!("{what}: {} is invalid and has a proof", e.path));
            }
        }
        let labels = |run: &Found, label: &str| run.labelled.values().filter(|l| *l == label).count();
        eprintln!(
            "sharing_on_off: {what}: off: {} proved-standalone, {} certified, {} Goals of the file proved; on: {} proved-standalone, {} certified, {} unchecked, {} Goals of the file proved; {} and {} Goals answered Invalid; {}",
            labels(&off, "proved-standalone"),
            labels(&off, "certified"),
            off.complete.len(),
            labels(&on, "proved-standalone"),
            labels(&on, "certified"),
            labels(&on, "unchecked"),
            on.complete.len(),
            off.refuted.len(),
            on.refuted.len(),
            said.lines().find(|l| l.contains("certified Verdicts")).map_or("no line about certificates", |l| l.trim_start_matches("dp-frontend: ")),
        );
        Ok([off, on])
    }
}

/// What P3.1.3 says of the two runs of a file.
fn problems(what: &str, off: &Found, on: &Found) -> Result<(), String> {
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
fn no_goal_is_proved_with_within_goal_sharing_and_refuted_without_it() {
    let Some(t) = tools() else { return };
    let var = |name: &str| std::env::var(name).ok();
    let bin = t.frontend.parent().unwrap().to_path_buf();
    let (Some(solvers), Some(_), Some(_), true) =
        (var("DP_SHARING_SOLVERS"), var("DP_ETHOS"), var("DP_CPC_SIGNATURE"), bin.join("dp-pool").exists())
    else {
        assert!(var("DP_REQUIRE_TOOLS").is_none(), "DP_SHARING_SOLVERS, DP_ETHOS, DP_CPC_SIGNATURE or dp-pool is missing");
        eprintln!("the Sharing_Solvers, the checker or dp-pool are missing: test skipped");
        return;
    };
    let corpus = ci_corpus();
    let scratch = std::env::temp_dir().join(format!("dp-sharing-on-off-{}", std::process::id()));
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch).unwrap();
    let lock: PathBuf = scratch.join("lock.toml");
    fs::write(&lock, &t.lock).unwrap();
    let path = format!("{}:{}", t.home.join("bin").display(), std::env::var("PATH").unwrap());
    let (_guard, variables, pool) = cluster(&t, &scratch, &lock, &path, &solvers);
    let runs = Runs { t: &t, corpus: &corpus, scratch: &scratch, lock: &lock, path: &path, variables: &variables, pool: &pool };

    let files: BTreeSet<(&str, &str)> = corpus.metadata.entries.iter().map(|e| (e.project.as_str(), e.file.as_str())).collect();
    let mut files: Vec<_> = files.into_iter().collect();
    // For a look at some files: those whose name contains the text.
    let only = var("DP_DIFF_ONLY");
    if let Some(only) = &only {
        files.retain(|(_, file)| file.contains(only.as_str()));
        eprintln!("sharing_on_off: DP_DIFF_ONLY: {} files", files.len());
    }
    files.sort_by_key(|(project, file)| std::cmp::Reverse(fs::metadata(corpus.sources(project).join(file)).map_or(0, |m| m.len())));
    let (mut failed, mut all) = (Vec::new(), [Found::default(), Found::default()]);
    for (number, (project, file)) in files.iter().enumerate() {
        match runs.compare(number, project, file) {
            Ok(found) => {
                for (sum, one) in all.iter_mut().zip(found) {
                    let prefix = |goal: String| format!("{project}/{file}:{goal}");
                    sum.add(Found {
                        proved: one.proved.into_iter().map(|(g, p)| (prefix(g), p)).collect(),
                        refuted: one.refuted.into_iter().map(prefix).collect(),
                        complete: one.complete.into_iter().map(prefix).collect(),
                        labelled: one.labelled.into_iter().map(|(g, l)| (prefix(g), l)).collect(),
                    });
                }
            }
            Err(problem) => failed.push(problem),
        }
    }
    assert!(failed.is_empty(), "{}", failed.join("\n"));
    let [off, on] = all;
    // The comparison compared something: both runs used the Cluster, and
    // in the run with the option the Workers registered their Jobs at the
    // Lemma_Pool.
    assert!(off.from_workers() > 0 && on.from_workers() > 0, "{} and {} proofs from Workers", off.from_workers(), on.from_workers());
    let pool_trace = String::from_utf8_lossy(&fs::read(scratch.join("pool.trace")).unwrap_or_default()).into_owned();
    assert!(pool_trace.contains("pool-register"), "no Job was registered at the Lemma_Pool");
    eprintln!(
        "sharing_on_off: {} files: {} and {} Goals with a proof, {} and {} answered Invalid; the Lemma_Pool read {} Lemmas",
        files.len(),
        off.proved.len(),
        on.proved.len(),
        off.refuted.len(),
        on.refuted.len(),
        pool_trace.matches("pool-lemma").count(),
    );
    if only.is_none() {
        assert!(off.proved.len() > 100, "{} Goals proved without the option", off.proved.len());
    }
    fs::remove_dir_all(&scratch).unwrap();
}

/// The comparison can fail: for a flip in either direction, and for two
/// runs that share no Goal.
#[test]
fn a_flip_between_the_two_runs_is_found() {
    let run = |labels: &[(&str, &str)], refuted: &[&str]| Found {
        labelled: labels.iter().map(|(g, l)| (g.to_string(), l.to_string())).collect(),
        proved: labels
            .iter()
            .filter(|(_, l)| ["proved-standalone", "certified"].contains(l))
            .map(|(g, _)| (g.to_string(), vec![dp_formats::proofjson::Place::Local]))
            .collect(),
        refuted: refuted.iter().map(|g| g.to_string()).collect(),
        ..Found::default()
    };
    let off = run(&[("T.a", "proved-standalone"), ("T.b", "unknown")], &[]);
    assert_eq!(problems("f", &off, &run(&[("T.a", "certified"), ("T.b", "unknown")], &[])), Ok(()));
    assert_eq!(problems("f", &off, &run(&[("T.a", "unchecked"), ("T.b", "unknown")], &[])), Ok(()));
    let refuted = run(&[("T.a", "invalid")], &["T.a"]);
    assert!(problems("f", &off, &refuted).unwrap_err().contains("a counter-model in the other: [\"T.a\"]"));
    assert!(problems("f", &refuted, &run(&[("T.a", "certified")], &[])).unwrap_err().contains("a counter-model in the other"));
    assert!(problems("f", &off, &run(&[("T.c", "certified")], &[])).unwrap_err().contains("no Goal in common"));
}
