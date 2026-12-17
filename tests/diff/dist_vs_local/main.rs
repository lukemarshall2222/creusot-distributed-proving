// Feature: creusot-distributed-proving, Property 33: Turning a feature on or off never flips a proof against a counter-model
// P-ID: P1.1.3 (the cluster option)

//! The cluster option on and off (R1.1): every file of the CI corpus is
//! proved twice with the project's own settings, once on this machine and
//! once with a Coordinator and two Workers. No Goal_Version has a proof in
//! one run and the prover answer Invalid in the other.
//!
//! What a run says of a Goal is read in two places: its proof file, which
//! has the labels and the Invalid answers beside them, and its
//! Result_Cache, which has the answer of every run that ended, also on a
//! Goal that why3find then split. A Goal_Version is named by its goal path;
//! the two runs start from the same file.
//!
//! The two runs need not prove the same Goals: a solver that needs about
//! its time limit proves a Goal in one run and not in the other. The number
//! of such Goals is printed.
//!
//! Needs the development shell and the workspace executables
//! (`cargo build --workspace`).

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, BufReader},
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::Mutex,
    thread,
    time::Duration,
};

use dp_diff::{ci_corpus, tools, CiCorpus, Tools};
use dp_formats::{
    cache::{Atom, Entry, Origin},
    corpus::Status,
    dispatch::DriverAnswer,
    proofjson::{DpEntry, Place},
    sexp,
};

/// What a run found out about its Goals, by goal path.
#[derive(Default, Debug)]
struct Found {
    /// Goals with a proof label, or with an accepted proof in the
    /// Result_Cache, and who ran the solver.
    proved: BTreeMap<String, Vec<Place>>,
    /// Goals on which a solver answered Invalid.
    refuted: BTreeSet<String>,
    /// Every Goal of the proof file.
    labelled: BTreeMap<String, String>,
    /// The Goals of the file itself that are proved: by a prover, or by a
    /// tactic whose children all are.
    complete: BTreeSet<String>,
}

impl Found {
    fn add(&mut self, other: Found) {
        for (goal, places) in other.proved {
            self.proved.entry(goal).or_default().extend(places);
        }
        self.refuted.extend(other.refuted);
        self.labelled.extend(other.labelled);
        self.complete.extend(other.complete);
    }

    /// Whether a Worker ran the solver of some proof.
    fn from_workers(&self) -> usize {
        self.proved.values().filter(|places| places.iter().any(|p| matches!(p, Place::Worker(_)))).count()
    }
}

/// P1.1.3: the Goals with a proof in one run and a counter-model in the
/// other.
fn flips(a: &Found, b: &Found) -> Vec<String> {
    let proved = |x: &Found, g: &String| x.proved.contains_key(g) || x.complete.contains(g);
    let one_way = |x: &Found, y: &Found| -> Vec<String> { y.refuted.iter().filter(|g| proved(x, g)).cloned().collect() };
    let mut out = one_way(a, b);
    out.extend(one_way(b, a));
    out
}

/// `Theory.goal`, with the steps of the tactics that lead to the Goal.
fn name(theory: &str, goal: &str, steps: &str) -> String {
    if steps.is_empty() { format!("{theory}.{goal}") } else { format!("{theory}.{goal}/{steps}") }
}

/// Reads what the run in `dir` left for its file.
fn found(dir: &Path, proof_file: &Path) -> Found {
    let mut out = Found::default();
    for file in fs::read_dir(dir.join(".dp-cache")).into_iter().flatten().flatten().filter(|f| f.path().is_file()) {
        let Ok(entry) = Entry::decode(&fs::read(file.path()).unwrap(), 1 << 24) else { continue };
        let Some(Atom::Bytes(path)) = entry.lookup.first() else { panic!("an entry without its goal path") };
        let path = sexp::parse(path, 1 << 20).expect("the goal path");
        let text = |k: usize| path.as_list().unwrap()[k].as_str().unwrap().to_string();
        let goal = name(&text(1), &text(2), &text(3));
        let place = match &entry.origin {
            Origin::Worker(signed) => Place::Worker(signed.fields.worker.clone()),
            _ => Place::Local,
        };
        match entry.answer {
            DriverAnswer::Valid => {
                out.proved.entry(goal).or_default().push(place);
            }
            DriverAnswer::Invalid => {
                out.refuted.insert(goal);
            }
            _ => {}
        }
    }
    let file: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(proof_file).unwrap_or_else(|e| panic!("{}: {e}", proof_file.display()))).unwrap();
    for (theory, goals) in file["proofs"].as_object().into_iter().flatten() {
        for (goal, node) in goals.as_object().into_iter().flatten() {
            let goal = format!("{theory}.{goal}");
            if complete(node) {
                out.complete.insert(goal.clone());
            }
            walk(&goal, node, &mut out);
        }
    }
    out
}

fn complete(node: &serde_json::Value) -> bool {
    let children = node.get("children").and_then(|c| c.as_array());
    node.get("prover").is_some() || children.is_some_and(|c| !c.is_empty() && c.iter().all(complete))
}

/// The labels below a node of the proof file. A child is named by its
/// tactic and its number, because two runs may split a Goal differently.
fn walk(goal: &str, node: &serde_json::Value, out: &mut Found) {
    if let Some(entry) = node.get("dp").and_then(|d| d.as_str()) {
        let entry = DpEntry::from_member(entry, dp_formats::limits::PROOFJSON_EXTENSION).expect("a dp member");
        if entry.label == "proved-standalone" || entry.label == "certified" {
            out.proved.entry(goal.to_string()).or_default().extend(entry.replay.iter().map(|r| r.place.clone()));
        }
        if entry.label == "invalid" || !entry.invalid.is_empty() {
            out.refuted.insert(goal.to_string());
        }
        out.labelled.insert(goal.to_string(), entry.label);
    }
    let tactic = node.get("tactic").and_then(|t| t.as_str()).unwrap_or_default();
    for (i, child) in node.get("children").and_then(|c| c.as_array()).into_iter().flatten().enumerate() {
        walk(&format!("{goal}#{tactic}.{i}"), child, out);
    }
}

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

/// A Coordinator and two Workers, and the variables of a Session that uses
/// them.
fn cluster(t: &Tools, dir: &Path, lock: &Path, path: &str) -> (Guard, Vec<(String, String)>) {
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
    let port = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
    let address = format!("127.0.0.1:{port}");
    let coordinator = Command::new(bin.join("dp-coordinator"))
        .args(["--listen", &address, "--with-parent", "yes", "--registry", &file("registry"), "--operator-key", &operator])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap();
    let mut guard = Guard(vec![coordinator]);
    let listens = |_| {
        thread::sleep(Duration::from_millis(25));
        TcpStream::connect(&address).is_ok()
    };
    assert!((0..400).any(listens), "the Coordinator does not listen");
    for w in ["w1", "w2"] {
        let mut child = Command::new(bin.join("dp-worker"))
            .args(["run", "--coordinator", &address, "--id", w, "--with-parent", "yes", "--key", &file(&format!("{w}.key"))])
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
    let variables = [("DP_CLUSTER", format!("tcp://{address}")), ("DP_REGISTRY", file("registry")), ("DP_OPERATOR_KEY", operator)];
    (guard, variables.map(|(name, value)| (name.to_string(), value)).to_vec())
}

struct Runs<'a> {
    t: &'a Tools,
    corpus: &'a CiCorpus,
    scratch: &'a Path,
    lock: &'a Path,
    path: &'a str,
    variables: &'a [(String, String)],
}

impl Runs<'_> {
    /// Proves a file of the corpus from nothing with the settings of its
    /// project, and returns what it found.
    fn prove(&self, which: &str, number: usize, project: &str, file: &str, variables: &[(String, String)]) -> Found {
        let dir = self.scratch.join(format!("{which}-{number}"));
        fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
        for name in [file, "why3find.json"] {
            fs::copy(self.corpus.sources(project).join(name), dir.join(name)).unwrap();
        }
        let mut command = Command::new(&self.t.frontend);
        command
            .args(["prove", "-f", "--no-autodetect", "--no-autoload", file])
            .current_dir(&dir)
            .env("PATH", self.path)
            .env("DUNE_DIR_LOCATIONS", format!("why3find:lib:{}", self.t.home.join("share/why3find").display()))
            .env("WHY3CONFIG", self.t.home.join("creusot_why3.conf"))
            .env("DP_WHY3FIND", &self.t.patched)
            .env("DP_LOCK", self.lock)
            .env_remove("DP_CLUSTER")
            .envs(variables.iter().map(|(name, value)| (name, value)));
        let out = command.output().unwrap();
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(matches!(out.status.code(), Some(0 | 1)), "{which} {file}: {:?}: {said}", out.status);
        assert!(!said.contains("is silent") && !said.contains("no connection"), "{which} {file}: the Cluster was lost: {said}");
        // One file was proved, so there is one proof file, whatever its name.
        let mut proofs = fs::read_dir(dir.join("why3find.proofs")).unwrap_or_else(|e| panic!("{which} {file}: {e}: {said}")).flatten();
        let proof_file = proofs.next().expect("a proof file").path();
        assert!(proofs.next().is_none());
        found(&dir, &proof_file)
    }

    /// Both runs of a file, with the project in front of the goal paths.
    fn compare(&self, number: usize, project: &str, file: &str) -> Result<[Found; 2], String> {
        let local = self.prove("local", number, project, file, &[]);
        let distributed = self.prove("cluster", number, project, file, self.variables);
        let what = format!("{project}/{file}");
        let differ = flips(&local, &distributed);
        if !differ.is_empty() {
            return Err(format!("{what}: a proof in one run and a counter-model in the other: {differ:?}"));
        }
        if local.from_workers() != 0 {
            return Err(format!("{what}: a Worker ran a solver of the Session without the cluster option"));
        }
        if local.labelled.keys().all(|g| !distributed.labelled.contains_key(g)) {
            return Err(format!("{what}: the two runs have no Goal in common"));
        }
        // What is known to be false is proved by neither.
        for e in self.corpus.metadata.entries.iter().filter(|e| e.project == project && e.file == file) {
            let proved = [&local, &distributed].iter().any(|run| run.proved.contains_key(&e.path) || run.complete.contains(&e.path));
            if e.status == Status::Invalid && proved {
                return Err(format!("{what}: {} is invalid and has a proof", e.path));
            }
        }
        eprintln!(
            "dist_vs_local: {what}: {} Goals proved locally, {} with the Cluster, {} and {} in one run only; {} and {} prover proofs, {} by Workers; {} and {} Goals answered Invalid",
            local.complete.len(),
            distributed.complete.len(),
            local.complete.difference(&distributed.complete).count(),
            distributed.complete.difference(&local.complete).count(),
            local.proved.len(),
            distributed.proved.len(),
            distributed.from_workers(),
            local.refuted.len(),
            distributed.refuted.len(),
        );
        Ok([local, distributed])
    }
}

#[test]
fn no_goal_is_proved_with_the_cluster_option_and_refuted_without_it() {
    let Some(t) = tools() else { return };
    let corpus = ci_corpus();
    let scratch = std::env::temp_dir().join(format!("dp-dist-vs-local-{}", std::process::id()));
    let _ = fs::remove_dir_all(&scratch);
    fs::create_dir_all(&scratch).unwrap();
    let lock: PathBuf = scratch.join("lock.toml");
    fs::write(&lock, &t.lock).unwrap();
    let path = format!("{}:{}", t.home.join("bin").display(), std::env::var("PATH").unwrap());
    let (_guard, variables) = cluster(&t, &scratch, &lock, &path);
    let runs = Runs { t: &t, corpus: &corpus, scratch: &scratch, lock: &lock, path: &path, variables: &variables };

    let files: BTreeSet<(&str, &str)> = corpus.metadata.entries.iter().map(|e| (e.project.as_str(), e.file.as_str())).collect();
    // The largest file first, so that it does not run alone in the end.
    let mut files: Vec<_> = files.into_iter().collect();
    files.sort_by_key(|(project, file)| std::cmp::Reverse(fs::metadata(corpus.sources(project).join(file)).map_or(0, |m| m.len())));
    let queue = Mutex::new(files.iter().enumerate());
    let (problems, all) = (Mutex::new(Vec::new()), Mutex::new([Found::default(), Found::default()]));
    // Two files at a time: the solvers have time limits of a second.
    thread::scope(|scope| {
        for _ in 0..2 {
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
                    Err(problem) => problems.lock().unwrap().push(problem),
                }
            });
        }
    });
    let problems = problems.into_inner().unwrap();
    assert!(problems.is_empty(), "{}", problems.join("\n"));
    let [local, distributed] = all.into_inner().unwrap();
    // The Cluster was used, and every Goal of the corpus was in both runs.
    assert!(distributed.from_workers() > 0, "no proof came from a Worker");
    assert!(local.proved.len() > 100 && distributed.proved.len() > 100, "{} and {}", local.proved.len(), distributed.proved.len());
    fs::remove_dir_all(&scratch).unwrap();
}

/// The comparison can fail, in either direction and from either source.
#[test]
fn a_flip_is_found_wherever_it_is_recorded() {
    let dir = std::env::temp_dir().join(format!("dp-dist-flip-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let entry = |label: &str, invalid: bool| {
        let run = dp_formats::proofjson::RunEntry {
            result_id: None,
            config: "alt-ergo@1".into(),
            prover: "alt-ergo".into(),
            version: "1".into(),
            binary_hash: dp_formats::hash::Hash([1; 32]),
            place: Place::Local,
            lemma_dependent: false,
        };
        let entry = DpEntry {
            label: label.into(),
            replay: Vec::new(),
            imports_hash: dp_formats::hash::imports_hash(&[]),
            certificate: None,
            conflict: Vec::new(),
            invalid: if invalid { vec![run] } else { Vec::new() },
        };
        serde_json::json!({ "dp": entry.to_member() })
    };
    let run = |node: serde_json::Value| {
        let file = dir.join("proofs.json");
        fs::write(&file, serde_json::json!({ "proofs": { "T": { "g": node } } }).to_string()).unwrap();
        found(&dir, &file)
    };
    let proved = run(entry("unknown", false));
    assert!(flips(&proved, &run(entry("invalid", false))).is_empty(), "no proof, no flip");
    let mut proved = proved;
    proved.proved.insert("T.g".into(), vec![Place::Local]);
    for refuted in [entry("invalid", false), entry("unknown", true)] {
        let refuted = run(refuted);
        assert_eq!(flips(&proved, &refuted), ["T.g"]);
        assert_eq!(flips(&refuted, &proved), ["T.g"]);
        assert!(flips(&proved, &proved).is_empty());
    }
    // A Goal that its children prove is proved.
    let mut leaf = entry("proved-standalone", false);
    leaf["prover"] = "z3".into();
    let split = run(serde_json::json!({ "tactic": "split_vc", "children": [leaf] }));
    assert_eq!(flips(&split, &run(entry("invalid", false))), ["T.g"]);
    // A child of a tactic is another Goal than its parent.
    let child = run(serde_json::json!({ "tactic": "split_vc", "children": [entry("invalid", false)] }));
    assert_eq!(child.refuted, ["T.g#split_vc.0".to_string()].into());
    fs::remove_dir_all(&dir).unwrap();
}
