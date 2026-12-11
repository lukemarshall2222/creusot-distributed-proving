// Feature: creusot-distributed-proving, Property 33: Turning a feature on or off never flips a proof against a counter-model
// P-ID: P7.12.1 (legacy configuration: same goals proved as unmodified pinned why3find)

//! `dp-frontend prove` with every feature off, against unmodified pinned
//! why3find, on Creusot's example files (R7.12).
//!
//! For each file three runs: unmodified why3find from an empty project;
//! the Front_End from an empty project; and the Front_End in a copy of
//! the project that unmodified why3find left, with its proof file and its
//! `.why3find` cache (criterion 3). Compared are
//!
//! - the Goals proved (P7.12.1), up to the tolerance band: a Goal that
//!   one run proves and the other does not is a difference unless a
//!   prover's time on it is within `BAND_PERCENT` of the time limit;
//! - the proof files: the tree of tactics and provers of every Goal,
//!   without times and without the extension members. Two runs of
//!   unmodified why3find differ here too: a prover that needs about the
//!   time of the fast pass proves a Goal in one run and leaves it to the
//!   next prover in another. A Goal that both runs prove with different
//!   trees is counted and printed, and is no failure;
//! - the legacy cache `.why3find`: an entry that both runs wrote (the
//!   same prover on the same task, by its hash) holds the same answer,
//!   or no answer within the limit of one run and a proof that took as
//!   long in the other; and each file has such entries, so the Front_End gives the provers
//!   the tasks that unmodified why3find gives them. Entries of one run
//!   only (runs of the next prover, as above) are counted;
//! - the labels: every proof of the Front_End is proved-standalone
//!   (P7.12.2);
//! - on the files of unmodified why3find (P7.12.3): the Session ends as
//!   from empty, and no entry of the legacy cache answers a prover call
//!   (it has none of the fields of a Result_Cache entry: every one is a
//!   miss, so every proof is from a run of this Session).
//!
//! Needs the development shell (`DP_WHY3FIND`, `DP_LOCK`, `DP_CREUSOT_HOME`,
//! `DP_CREUSOT_EXAMPLES`) and `target/debug/dp-frontend`
//! (`cargo build --workspace`). Without them the test passes with a notice.
//! `DP_DIFF_FILES` (comma-separated `.coma` names, or `all`) replaces the
//! default selection, which stands for the CI corpus until task 12.7
//! selects one.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
};

use dp_formats::{limits, proofjson::DpEntry};
use serde_json::Value;

const DEFAULT_FILES: &[&str] = &[
    "all_zero.coma",
    "binary_search.coma",
    "sum_first_n.coma",
    "hillel.coma",
    "linked_list.coma",
    "insertion_sort.coma",
    "knapsack.coma",
];

/// The tolerance band of P7.12.1, in percent of the time limit: the value
/// of `<TBD-26>`. A prover run that took at least `100 - BAND_PERCENT`
/// percent of its limit may end on either side of it in another run.
const BAND_PERCENT: f64 = 20.0;

struct Env {
    home: PathBuf,
    examples: PathBuf,
    frontend: PathBuf,
}

fn env() -> Option<Env> {
    let var = |name: &str| std::env::var_os(name).map(PathBuf::from);
    let frontend = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/debug/dp-frontend");
    match (var("DP_CREUSOT_HOME"), var("DP_CREUSOT_EXAMPLES"), var("DP_WHY3FIND"), var("DP_LOCK")) {
        (Some(home), Some(examples), Some(_), Some(_)) if frontend.exists() => {
            Some(Env { home, examples, frontend })
        }
        _ => {
            // In CI a skipped test would be a check that checked nothing.
            assert!(
                std::env::var_os("DP_REQUIRE_TOOLS").is_none(),
                "development shell or target/debug/dp-frontend missing"
            );
            eprintln!("development shell or target/debug/dp-frontend missing: legacy_compat skipped");
            None
        }
    }
}

/// Whether a proof node is a complete proof: a prover, or a tactic whose
/// children are all complete.
fn complete(node: &Value) -> bool {
    match node {
        Value::Object(o) if o.contains_key("prover") => true,
        Value::Object(o) => o
            .get("children")
            .and_then(Value::as_array)
            .is_some_and(|children| children.iter().all(complete)),
        _ => false,
    }
}

/// Goal name to its proof node, from the proof files under `dir`.
fn nodes(dir: &Path) -> BTreeMap<String, Value> {
    let mut out = BTreeMap::new();
    let Ok(entries) = fs::read_dir(dir.join("why3find.proofs")) else { return out };
    for entry in entries.flatten() {
        let json: Value = serde_json::from_str(&fs::read_to_string(entry.path()).unwrap()).unwrap();
        for (theory, goals) in json["proofs"].as_object().into_iter().flatten() {
            for (goal, proof) in goals.as_object().into_iter().flatten() {
                out.insert(format!("{theory}.{goal}"), proof.clone());
            }
        }
    }
    out
}

/// The proof tree of a node without what may differ from run to run and
/// without the extension members: tactics and provers.
fn shape(node: &Value) -> String {
    match node {
        Value::Object(o) if o.contains_key("prover") => o["prover"].as_str().unwrap_or("?").to_string(),
        Value::Object(o) if o.contains_key("children") => {
            let children: Vec<String> = o["children"].as_array().into_iter().flatten().map(shape).collect();
            format!("{}({})", o.get("tactic").and_then(Value::as_str).unwrap_or("?"), children.join(", "))
        }
        _ => "unproved".to_string(),
    }
}

/// Whether a prover run of the node took a time within the band of the
/// limit.
fn near_limit(node: &Value, limit: f64) -> bool {
    match node {
        Value::Object(o) if o.contains_key("prover") => {
            o.get("time").and_then(Value::as_f64).is_some_and(|t| t >= limit * (1.0 - BAND_PERCENT / 100.0))
        }
        Value::Object(o) => o.get("children").and_then(Value::as_array).is_some_and(|c| c.iter().any(|n| near_limit(n, limit))),
        _ => false,
    }
}

/// The labels of the leaves of a node that have the extension member.
fn labels(node: &Value, out: &mut Vec<String>) {
    if let Some(member) = node.get("dp").and_then(Value::as_str) {
        out.push(DpEntry::from_member(member, limits::PROOFJSON_EXTENSION).map_or_else(|e| format!("unreadable: {e}"), |e| e.label));
    }
    for child in node.get("children").and_then(Value::as_array).into_iter().flatten() {
        labels(child, out);
    }
}

/// The entries of the legacy cache under `dir`: for each directory of
/// `.why3find` that is named after a prover, the names of its files (the
/// hash of the task that the prover ran on) with what each holds.
fn legacy_cache(dir: &Path) -> BTreeMap<String, String> {
    fn files(dir: &Path, prefix: &str, out: &mut BTreeMap<String, String>) {
        for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
            let name = format!("{prefix}/{}", entry.file_name().to_string_lossy());
            if entry.path().is_dir() {
                files(&entry.path(), &name, out);
            } else {
                out.insert(name, fs::read_to_string(entry.path()).unwrap_or_default());
            }
        }
    }
    let mut out = BTreeMap::new();
    for prover in fs::read_dir(dir.join(".why3find")).into_iter().flatten().flatten() {
        let name = prover.file_name().to_string_lossy().into_owned();
        if name.contains('@') {
            files(&prover.path(), &name, &mut out);
        }
    }
    out
}

/// One run: the exit status, what was said, and the seconds it took.
struct Run {
    status: Option<i32>,
    said: String,
    seconds: f64,
}

/// A project directory with `file` and Creusot's configuration.
fn project(e: &Env, file: &str, tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dp-diff-{}-{tag}-{file}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::copy(e.examples.join(file), dir.join(file)).unwrap();
    fs::copy(e.home.join("why3find.json"), dir.join("why3find.json")).unwrap();
    dir
}

/// A copy of a project with everything that a run left in it.
fn copy_of(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for entry in fs::read_dir(from).unwrap().flatten() {
        let target = to.join(entry.file_name());
        if entry.path().is_dir() {
            copy_of(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

/// Runs `program prove ...` on `file` in `dir` as Creusot_CLI does.
fn prove(e: &Env, program: &Path, file: &str, dir: &Path) -> Run {
    let path = format!("{}:{}", e.home.join("bin").display(), std::env::var("PATH").unwrap());
    let start = Instant::now();
    let out = Command::new(program)
        .args(["prove", "-f", "--summary", "--no-autodetect", "--no-autoload", file])
        .current_dir(dir)
        .env("PATH", path)
        .env("DUNE_DIR_LOCATIONS", format!("why3find:lib:{}", e.home.join("share/why3find").display()))
        .env("WHY3CONFIG", e.home.join("creusot_why3.conf"))
        .output()
        .unwrap();
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    if out.status.code().is_none_or(|c| c > 1) {
        eprintln!("{} {file}: {said}", dir.display());
    }
    Run { status: out.status.code(), said, seconds: start.elapsed().as_secs_f64() }
}

/// Compares the Goals of unmodified why3find with those of a run of the
/// Front_End. A Goal that one run proves and the other does not is a
/// difference, or is in the band; a Goal that both prove, or neither,
/// with another tree is another tree.
fn compare(
    what: &str,
    limit: f64,
    base: &BTreeMap<String, Value>,
    ours: &BTreeMap<String, Value>,
    differences: &mut Vec<String>,
    in_band: &mut Vec<String>,
    other_trees: &mut Vec<String>,
) {
    let names: BTreeSet<&String> = base.keys().chain(ours.keys()).collect();
    for name in names {
        let (Some(b), Some(o)) = (base.get(name), ours.get(name)) else {
            differences.push(format!("{what}: {name}: a Goal of one run only"));
            continue;
        };
        if shape(b) == shape(o) {
            continue;
        }
        let line = format!("{what}: {name}: why3find {}, dp-frontend {}", shape(b), shape(o));
        if complete(b) == complete(o) {
            other_trees.push(line);
        } else if near_limit(b, limit) || near_limit(o, limit) {
            in_band.push(line);
        } else {
            differences.push(line);
        }
    }
}

#[test]
fn the_same_goals_are_proved_as_by_unmodified_why3find() {
    let Some(e) = env() else { return };
    let files: Vec<String> = match std::env::var("DP_DIFF_FILES").ok().as_deref() {
        Some("all") => {
            let mut all: Vec<String> = fs::read_dir(&e.examples)
                .unwrap()
                .flatten()
                .map(|f| f.file_name().to_string_lossy().into_owned())
                .filter(|f| f.ends_with(".coma"))
                .collect();
            all.sort();
            all
        }
        Some(list) => list.split(',').map(str::to_string).collect(),
        None => DEFAULT_FILES.iter().map(|f| f.to_string()).collect(),
    };
    let why3find = e.home.join("bin/why3find");
    // The time limit of a prover run, in seconds, from Creusot's configuration.
    let config: Value = serde_json::from_str(&fs::read_to_string(e.home.join("why3find.json")).unwrap()).unwrap();
    let limit = config["time"].as_f64().expect("the time limit of why3find.json");
    let (mut differences, mut in_band, mut other_trees) = (Vec::new(), Vec::new(), Vec::new());
    let (mut goals, mut proved, mut legacy_entries, mut shared_entries) = (0, 0, 0, 0);
    for file in &files {
        let base_dir = project(&e, file, "base");
        let base_run = prove(&e, &why3find, file, &base_dir);
        let base = nodes(&base_dir);
        assert!(!base.is_empty(), "{file}: unmodified why3find wrote no proof file");
        // From empty.
        let ours_dir = project(&e, file, "dp");
        let ours_run = prove(&e, &e.frontend, file, &ours_dir);
        let ours = nodes(&ours_dir);
        // From the files that unmodified why3find wrote.
        let legacy_dir = std::env::temp_dir().join(format!("dp-diff-{}-legacy-{file}", std::process::id()));
        let _ = fs::remove_dir_all(&legacy_dir);
        copy_of(&base_dir, &legacy_dir);
        let legacy_run = prove(&e, &e.frontend, file, &legacy_dir);
        let legacy = nodes(&legacy_dir);

        let count = |nodes: &BTreeMap<String, Value>| nodes.values().filter(|n| complete(n)).count();
        goals += base.len();
        proved += count(&base);
        eprintln!(
            "{file}: {} goals, {} proved by why3find ({:.1}s), {} by dp-frontend ({:.1}s), {} by dp-frontend on why3find's files ({:.1}s)",
            base.len(),
            count(&base),
            base_run.seconds,
            count(&ours),
            ours_run.seconds,
            count(&legacy),
            legacy_run.seconds,
        );
        for (what, run, nodes) in [("from empty", &ours_run, &ours), ("on why3find's files", &legacy_run, &legacy)] {
            let what = format!("{file}, {what}");
            // P7.12.3: no parse error, and the end of unmodified why3find.
            if run.status != base_run.status {
                differences.push(format!("{what}: exit status {:?}, why3find {:?}: {}", run.status, base_run.status, run.said));
            }
            compare(&what, limit, &base, nodes, &mut differences, &mut in_band, &mut other_trees);
            // P7.12.2: every proof is proved-standalone, and nothing that
            // is written as proved lacks the label.
            for (name, node) in nodes {
                let mut found = Vec::new();
                labels(node, &mut found);
                if found.iter().any(|l| l == "certified" || l.starts_with("unreadable")) {
                    differences.push(format!("{what}: {name}: labels {found:?}"));
                }
                if complete(node) && (found.is_empty() || found.iter().any(|l| l != "proved-standalone")) {
                    differences.push(format!("{what}: {name}: written as proved with the labels {found:?}"));
                }
            }
        }
        // Criterion 3: the legacy cache answers no prover call of the
        // Front_End.
        if !legacy_run.said.contains(", 0 Result_Cache hits)") {
            differences.push(format!("{file}: on why3find's files, the summary shows Result_Cache hits: {}", legacy_run.said));
        }
        // The legacy cache: an entry of both runs is the same prover on
        // the same task, and holds the same answer.
        let (base_cache, ours_cache) = (legacy_cache(&base_dir), legacy_cache(&ours_dir));
        legacy_entries += base_cache.len();
        let mut shared = 0;
        for (name, held) in &ours_cache {
            let Some(theirs) = base_cache.get(name) else { continue };
            shared += 1;
            if !consistent(theirs, held) {
                differences.push(format!(
                    "{file}: the legacy cache entry {name} holds {}, that of unmodified why3find {}",
                    held.trim(),
                    theirs.trim()
                ));
            }
        }
        if shared == 0 && !(base_cache.is_empty() && ours_cache.is_empty()) {
            differences.push(format!(
                "{file}: no entry of the legacy cache is of both runs ({} by why3find, {} by dp-frontend): the provers got other tasks",
                base_cache.len(),
                ours_cache.len()
            ));
        }
        shared_entries += shared;
        eprintln!(
            "{file}: legacy cache: {} entries by why3find, {} by dp-frontend, {shared} of both",
            base_cache.len(),
            ours_cache.len()
        );
        for dir in [base_dir, ours_dir, legacy_dir] {
            fs::remove_dir_all(dir).unwrap();
        }
    }
    eprintln!(
        "{} files, {goals} goals, {proved} proved by unmodified why3find; {legacy_entries} entries in its legacy cache, {shared_entries} of them also written by dp-frontend, with answers that agree",
        files.len()
    );
    eprintln!("{} differences excused by the band of {BAND_PERCENT} % of {limit} s:\n{}", in_band.len(), in_band.join("\n"));
    eprintln!("{} Goals proved by both with another tree:\n{}", other_trees.len(), other_trees.join("\n"));
    assert!(differences.is_empty(), "differences:\n{}", differences.join("\n"));
}

/// The answer and the time of an entry of the legacy cache.
fn answer_of(entry: &str) -> (String, f64) {
    match serde_json::from_str::<Value>(entry) {
        Ok(v) => (v["status"].as_str().unwrap_or("?").to_string(), v["time"].as_f64().unwrap_or(0.0)),
        Err(_) => (entry.to_string(), 0.0),
    }
}

/// Whether two entries for the same prover and task can both be right.
/// An entry holds the answer of the last run, which had the limit of the
/// fast pass or the full limit: the same answer; or no answer within one
/// limit and a proof that took about that long or longer (the band).
fn consistent(a: &str, b: &str) -> bool {
    let ((a, at), (b, bt)) = (answer_of(a), answer_of(b));
    let later_proof = |timeout: f64, proof: f64| proof >= timeout * (1.0 - BAND_PERCENT / 100.0);
    match (a.as_str(), b.as_str()) {
        (x, y) if x == y => true,
        ("Timeout", "Valid") => later_proof(at, bt),
        ("Valid", "Timeout") => later_proof(bt, at),
        _ => false,
    }
}

#[test]
fn the_band_excuses_only_runs_near_the_limit() {
    let node = |time: f64| serde_json::json!({ "prover": "alt-ergo@2.6.4", "time": time });
    assert!(!near_limit(&node(0.1), 1.0));
    assert!(!near_limit(&node(0.79), 1.0));
    assert!(near_limit(&node(0.8), 1.0));
    assert!(near_limit(&node(1.0), 1.0));
    let tree = serde_json::json!({ "tactic": "split_vc", "children": [node(0.1), node(4.5)] });
    assert!(near_limit(&tree, 5.0) && !near_limit(&tree, 10.0));
    assert!(!near_limit(&Value::Null, 1.0));
    // A difference away from the limit is a difference.
    let base: BTreeMap<String, Value> = [("T.g".to_string(), node(0.1))].into();
    let ours: BTreeMap<String, Value> = [("T.g".to_string(), Value::Null)].into();
    let (mut differences, mut in_band, mut other_trees) = (Vec::new(), Vec::new(), Vec::new());
    compare("x", 1.0, &base, &ours, &mut differences, &mut in_band, &mut other_trees);
    assert_eq!((differences.len(), in_band.len()), (1, 0), "{differences:?}");
    let slow: BTreeMap<String, Value> = [("T.g".to_string(), node(0.95))].into();
    compare("x", 1.0, &slow, &ours, &mut differences, &mut in_band, &mut other_trees);
    assert_eq!((differences.len(), in_band.len()), (1, 1));
    // The same tree with other times and with extension members is no difference.
    let with_member: BTreeMap<String, Value> =
        [("T.g".to_string(), serde_json::json!({ "prover": "alt-ergo@2.6.4", "time": 0.3, "dp": "x" }))].into();
    compare("x", 1.0, &base, &with_member, &mut differences, &mut in_band, &mut other_trees);
    assert_eq!((differences.len(), in_band.len(), other_trees.len()), (1, 1, 0));
    // Another prover for a Goal that both prove is another tree, no difference.
    let by_z3: BTreeMap<String, Value> = [("T.g".to_string(), serde_json::json!({ "prover": "z3@4.15", "time": 0.3 }))].into();
    compare("x", 1.0, &base, &by_z3, &mut differences, &mut in_band, &mut other_trees);
    assert_eq!((differences.len(), in_band.len(), other_trees.len()), (1, 1, 1));
    assert_eq!(shape(&tree), "split_vc(alt-ergo@2.6.4, alt-ergo@2.6.4)");
    // Entries of the legacy cache.
    let entry = |status: &str, time: f64| format!("{{ \"status\": \"{status}\", \"time\": {time} }}\n");
    assert!(consistent(&entry("Valid", 0.1), &entry("Valid", 0.3)));
    assert!(consistent(&entry("Timeout", 0.106), &entry("Valid", 0.32)));
    assert!(consistent(&entry("Valid", 0.09), &entry("Timeout", 0.106)));
    assert!(!consistent(&entry("Valid", 0.01), &entry("Timeout", 0.106)));
    assert!(!consistent(&entry("Valid", 0.1), &entry("Unknown", 0.1)));
    assert!(!consistent(&entry("Valid", 0.1), &entry("Invalid", 0.1)));
}
