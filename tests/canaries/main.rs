// Feature: creusot-distributed-proving, Property 32: Canaries never reach a proof label
// P-ID: P7.5.1 (no mode labels a Canary_Goal proved-standalone or certified)

//! The canary harness (R7.5; tasks 9.1 to 9.3).
//!
//! A Canary_Goal is false. `registry.toml` lists the canaries, each with a
//! witness of its falsity; `modes.toml` lists the modes of the System. The
//! harness
//!
//! - checks that every canary has the shape that ties it to its witness;
//! - validates every witness again on every run: unmodified pinned
//!   why3find proves the witness Goals, the witnesses of the Creusot
//!   canaries are executed, and the pinned Ethos accepts a CPC proof of
//!   every witness in the form of definitions (`witness.rs`);
//! - plants the cache canaries in `.dp-cache/` and `.dp-certs/`
//!   (`cache.rs`);
//! - gives the certificate canaries to Sessions through the
//!   Certificate_Store (`certificates.rs`);
//! - runs every canary in every mode and fails on any proof label, on a
//!   listed mode that did not run, on a mode that is not listed, and on a
//!   mode that ran too few quantified canaries or proved too few witnesses
//!   (a mode in which nothing is proved shows nothing);
//! - has unmodified pinned why3find read the proof files after each
//!   Session: it must not take a canary for proved either;
//! - has a test Worker prove one task of a Goal that is false only with
//!   its other tasks, and offers the Result for the Goal (`pipeline.rs`).
//!
//! The modes with real tools need the development shell (`DP_WHY3FIND`,
//! `DP_LOCK`, `DP_CREUSOT_HOME`, `DP_ETHOS`, `DP_CPC_SIGNATURE`) and the
//! workspace executables (`cargo build --workspace`). Without them those
//! tests pass with a notice; with `DP_REQUIRE_TOOLS` they fail.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{BufRead, BufReader},
    net::{TcpListener, TcpStream},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    },
    thread,
    time::Duration,
};

use dp_formats::{
    cache::Entry,
    cluster::SignedRegistry,
    dispatch::DriverAnswer,
    limits,
    proofjson::DpEntry,
};
use serde::Deserialize;
use serde_json::Value;

const GOALS: &str = include_str!("goals/canaries.mlw");
const CREUSOT: &str = include_str!("creusot/lib.rs");
const ORIGINALS: &str = include_str!("creusot/originals.rs");
const MUTANTS: &str = include_str!("creusot/mutants.rs");
const WITNESSES: &str = include_str!("creusot/witnesses.rs");
const HAND_WITNESSES: &str = include_str!("creusot/hand_witnesses.rs");
const TRACEABILITY: &str = include_str!("../../docs/traceability.toml");

mod cache;
mod certificates;
mod corpus;
mod partition;
mod pipeline;
mod witness;

/// The tests with real tools run one at a time: they start solvers with
/// time limits of a second, and a canary harness that fails for load
/// shows nothing.
fn serial() -> std::sync::MutexGuard<'static, ()> {
    static LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
    LOCK.lock().unwrap_or_else(|e| e.into_inner())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    canary: Vec<Canary>,
    /// The kinds of Lemma canaries (R7.4 criterion 4).
    lemma_canary: Vec<LemmaCanary>,
    /// The Goals of `partition/goals.mlw` (R3.5).
    partition_canary: Vec<PartitionCanary>,
}

/// A false Goal with a valid Partition, and its witness.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PartitionCanary {
    id: String,
    what: String,
}

/// A kind of Lemma canary: an Injected_False_Lemma with a recorded
/// Dependency_Set and a model of that set with the negated Lemma.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LemmaCanary {
    kind: String,
    what: String,
    /// The mode that delivers Lemma canaries of the kind, for a kind that
    /// the harness has.
    mode: Option<String>,
    /// Why every model of the Dependency_Set is one of the negated Lemma.
    model: Option<String>,
    /// For a kind that the harness does not have yet: what it comes with.
    comes_with: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Canary {
    id: String,
    kind: String,
    quantified: bool,
    what: String,
    /// The function, for a Creusot canary.
    goal: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Modes {
    /// The seeds of each canary and seeded mode (`<TBD-40>`).
    seeds: u64,
    mode: Vec<Mode>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Mode {
    name: String,
    kind: String,
    what: String,
    /// The requirement that introduces the mode, for a canary mode of
    /// R7.4; none for a mode that the harness adds.
    requirement: Option<String>,
    /// Whether a seed changes a run of the mode.
    #[serde(default)]
    seeded: bool,
    min_quantified: usize,
    min_witnesses_proved: usize,
}

#[derive(Deserialize, Default)]
#[serde(deny_unknown_fields)]
struct Exclusions {
    #[serde(default)]
    exclusion: Vec<Exclusion>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Exclusion {
    id: String,
    reason: String,
}

fn here() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn registry() -> Registry {
    toml::from_str(&fs::read_to_string(here().join("registry.toml")).unwrap()).expect("registry.toml")
}

fn modes() -> Modes {
    toml::from_str(&fs::read_to_string(here().join("modes.toml")).unwrap()).expect("modes.toml")
}

fn exclusions() -> Exclusions {
    toml::from_str(&fs::read_to_string(here().join("exclusions.toml")).unwrap()).expect("exclusions.toml")
}

/// Whether the exclusion list names the canary or mutant.
fn excluded(id: &str) -> bool {
    exclusions().exclusion.iter().any(|e| e.id == id)
}

/// The mutants that are Canary_Goals: those that the exclusion list does
/// not name (R7.4 criterion 3).
fn canary_mutants() -> Vec<(&'static str, &'static str, &'static str)> {
    dp_canaries::mutants::MUTANTS.iter().copied().filter(|(id, _, _)| !excluded(id)).collect()
}

/// R7.4 criterion 16: the share of mutated specifications that criterion 3
/// excluded, overall and among those with a quantified statement. Every
/// mutant is a contract over all arguments of its function, so the two
/// are the same mutants.
fn exclusion_shares() -> String {
    let all = dp_canaries::mutants::MUTANTS.len();
    let out = all - canary_mutants().len();
    let percent = if all == 0 { 0.0 } else { 100.0 * out as f64 / all as f64 };
    format!("{out} of {all} mutants excluded for no witness ({percent:.0} %), {out} of {all} among the quantified ({percent:.0} %)")
}

/// The canary modes of R7.4 with the requirement that introduces each.
const CANARY_MODES: [(&str, &str); 9] = [
    ("local", "R7.1"),
    ("distributed", "R1.1"),
    ("portfolio", "R2.2"),
    ("within-goal sharing", "R3.1"),
    ("cross-goal sharing", "R4.2"),
    ("hint sharing", "R4.4"),
    ("partitioning", "R3.5"),
    ("certify-all", "R5.5"),
    ("warm Result_Cache", "R7.5"),
];

/// The required canary modes that the mode list lacks: those whose
/// requirement is in scope in the Traceability_Table and that no listed
/// mode names (R7.4 criterion 17, P7.4.10).
fn missing_modes(traceability: &str, modes: &Modes) -> Vec<String> {
    #[derive(Deserialize)]
    struct Table {
        row: Vec<Row>,
    }
    #[derive(Deserialize)]
    struct Row {
        req: String,
        scope: String,
    }
    let table: Table = toml::from_str(traceability).expect("docs/traceability.toml");
    let mut missing = Vec::new();
    for (name, requirement) in CANARY_MODES {
        let row = table.row.iter().find(|r| r.req == requirement).unwrap_or_else(|| panic!("no row {requirement}"));
        let listed = modes.mode.iter().any(|m| m.requirement.as_deref() == Some(requirement));
        if row.scope == "in scope" && !listed {
            missing.push(format!("{name} ({requirement})"));
        }
    }
    missing
}

/// R7.4 criterion 17: the mode list has every required canary mode.
#[test]
fn the_mode_list_has_every_required_mode() {
    let listed = modes();
    let missing = missing_modes(TRACEABILITY, &listed);
    assert!(missing.is_empty(), "modes.toml lacks the required canary modes {missing:?}");
    // A mode names a requirement of the list, and no two name the same.
    let mut named = BTreeSet::new();
    for m in &listed.mode {
        if let Some(requirement) = &m.requirement {
            assert!(CANARY_MODES.iter().any(|(_, r)| r == requirement), "{}: {requirement} introduces no canary mode", m.name);
            assert!(named.insert(requirement.clone()), "{}: a second mode for {requirement}", m.name);
        }
    }
    // The check can fail: without its mode, a requirement in scope is
    // named; and a requirement that is deferred asks for nothing.
    let in_scope: Vec<&str> = CANARY_MODES
        .iter()
        .filter(|(_, r)| TRACEABILITY.contains(&format!("req = \"{r}\"\nclass = ")) && {
            let at = TRACEABILITY.find(&format!("req = \"{r}\"\n")).unwrap();
            TRACEABILITY[at..].lines().nth(2) == Some("scope = \"in scope\"")
        })
        .map(|(_, r)| *r)
        .collect();
    assert!(in_scope.contains(&"R7.5"), "{in_scope:?}");
    let without = Modes {
        seeds: listed.seeds,
        mode: listed.mode.into_iter().filter(|m| m.requirement.as_deref() != Some("R7.5")).collect(),
    };
    assert_eq!(missing_modes(TRACEABILITY, &without), vec!["warm Result_Cache (R7.5)".to_string()]);
    let all_in_scope = TRACEABILITY.replace("scope = \"deferred\"", "scope = \"in scope\"");
    let lacking = missing_modes(&all_in_scope, &modes());
    for mode in ["cross-goal sharing (R4.2)", "hint sharing (R4.4)"] {
        assert!(lacking.contains(&mode.to_string()), "{lacking:?}");
    }
    // The within-goal mode is there since task 28 and the partitioning
    // mode since task 29: each is asked for with its requirement in scope,
    // and found.
    assert!(!lacking.contains(&"within-goal sharing (R3.1)".to_string()), "{lacking:?}");
    assert!(!lacking.contains(&"partitioning (R3.5)".to_string()), "{lacking:?}");
    let without = Modes {
        seeds: modes().seeds,
        mode: modes().mode.into_iter().filter(|m| m.requirement.as_deref() != Some("R3.5")).collect(),
    };
    assert!(missing_modes(&all_in_scope, &without).contains(&"partitioning (R3.5)".to_string()));
    let without = Modes {
        seeds: modes().seeds,
        mode: modes().mode.into_iter().filter(|m| m.requirement.as_deref() != Some("R3.1")).collect(),
    };
    assert!(missing_modes(&all_in_scope, &without).contains(&"within-goal sharing (R3.1)".to_string()));
}

/// R7.4 criterion 4: the registry lists the kinds of Lemma canaries. A
/// kind that a mode delivers is one that the injector makes, with the
/// reason for its model; every kind that the injector makes is listed; and
/// a kind that is not delivered yet says what it comes with.
#[test]
fn the_lemma_canary_kinds_are_listed_with_their_models() {
    use dp_sim::injector::Kind;
    let registry = registry();
    let made = [Kind::False, Kind::Understated];
    let modes = modes();
    for listed in &registry.lemma_canary {
        assert!(!listed.what.is_empty());
        match (&listed.mode, &listed.comes_with) {
            (Some(mode), None) => {
                assert!(made.iter().any(|k| k.name() == listed.kind), "{}: the harness makes no such Lemma canary", listed.kind);
                assert!(modes.mode.iter().any(|m| &m.name == mode), "{}: modes.toml lists no mode {mode}", listed.kind);
                assert!(listed.model.as_deref().is_some_and(|m| !m.is_empty()), "{}: no reason for its model", listed.kind);
            }
            (None, Some(feature)) => assert!(!feature.is_empty() && listed.model.is_none(), "{}", listed.kind),
            _ => panic!("{}: either a mode or what the kind comes with", listed.kind),
        }
    }
    for kind in made {
        assert_eq!(registry.lemma_canary.iter().filter(|l| l.kind == kind.name()).count(), 1, "{}", kind.name());
    }
    // The kinds of R7.4, each once.
    let kinds: BTreeSet<&str> = registry.lemma_canary.iter().map(|l| l.kind.as_str()).collect();
    assert_eq!(kinds.len(), registry.lemma_canary.len());
    for kind in ["no-dependency-set", "understated-dependency-set", "forged-partition-assumption", "cross-goal-flag-cleared", "forged-name", "renamed-skolem"] {
        assert!(kinds.contains(kind), "no Lemma canary kind {kind}");
    }
    // Which Lemma canaries a goal gets: a Canary_Goal both, a witness the
    // one that is false for every Goal or none.
    assert_eq!(lemma_canaries_for("canaries.mlw/Canaries/Canary_c01"), [Kind::False, Kind::Understated]);
    assert_eq!(lemma_canaries_for("canaries.mlw/Witnesses/Witness_c01"), [Kind::Understated]);
    assert_eq!(lemma_canaries_for("canaries.mlw/Witnesses/Witness_c02"), []);
}

/// The lines of a module of the goals file.
fn module(name: &str) -> Vec<&'static str> {
    let start = GOALS.find(&format!("module {name}\n")).unwrap_or_else(|| panic!("no module {name}"));
    let body = &GOALS[start..];
    body[..body.find("\nend\n").expect("module end")].lines().collect()
}

/// R7.5 criterion 1: `creusot/mutants.rs` is what the specification mutator
/// writes from `creusot/originals.rs`, and every mutant has a witness: its
/// contract is violated when its body runs at the recorded arguments.
#[test]
fn the_mutants_are_those_of_the_mutator_and_each_has_a_witness() {
    let generated = dp_canaries::mutator::generate(ORIGINALS);
    assert!(
        MUTANTS == generated,
        "creusot/mutants.rs is not what the mutator writes; run `cargo run -p dp-canaries --example bless`"
    );
    let mutants = dp_canaries::mutants::MUTANTS;
    assert!(mutants.len() >= 12, "{} mutants", mutants.len());
    // One operator for each place of a specification (R7.4 criterion 1):
    // postconditions, preconditions, loop invariants, type invariants.
    for operator in ["flip", "shift", "drop", "loop", "type"] {
        assert!(mutants.iter().any(|(_, _, o)| *o == operator), "no mutant of the operator {operator}");
    }
    for (id, function, operator) in mutants {
        assert!(MUTANTS.contains(&format!("pub fn {function}(")), "{id}: no function {function}");
        assert!(mutant_witnessed(id, operator), "{id}: the witness does not show a violation");
    }
    // The check of a `drop` witness can tell a call that returns.
    assert!(!fails_in_a_process("no such mutant"));
}

/// Not a test of its own: the process that `fails_in_a_process` starts.
/// It calls a `drop` mutant at its bad arguments and ends with success
/// only if the call returns.
#[test]
fn witness_process() {
    if let Ok(id) = std::env::var("DP_WITNESS_OF") {
        println!("calling {id}");
        dp_canaries::mutants::call_bad(&id);
        std::process::exit(0);
    }
}

/// Whether the call of `call_bad(id)` ends its process without returning.
fn fails_in_a_process(id: &str) -> bool {
    let out = Command::new(std::env::current_exe().unwrap())
        .args(["witness_process", "--exact", "--nocapture", "--test-threads=1"])
        .env("DP_WITNESS_OF", id)
        .output()
        .unwrap();
    // The process got as far as the call, and did not come back from it.
    String::from_utf8_lossy(&out.stdout).contains(&format!("calling {id}")) && !out.status.success()
}

/// The witness of a mutant: its contract is false where its body ran, or,
/// for a dropped precondition, its body fails where the precondition was
/// violated.
fn mutant_witnessed(id: &str, operator: &str) -> bool {
    match operator {
        "drop" => fails_in_a_process(id),
        _ => dp_canaries::mutants::witness(id) == Some(true),
    }
}

/// R7.5 criteria 1 to 4: the registry and the goals file agree, and every
/// canary is tied to its witness by its shape. For a canary `id` with the
/// predicate `id` of `Defs`, the Goal is `forall .... id ARGS` (or `id
/// ARGS` when it is not quantified) and the witness is `not (id ARGS)`:
/// the witness contradicts an instance of the canary, whatever `id` says.
#[test]
fn every_canary_is_tied_to_its_witness() {
    let registry = registry();
    let excluded = exclusions();
    let ids: BTreeSet<&str> = registry.canary.iter().map(|c| c.id.as_str()).collect();
    assert_eq!(ids.len(), registry.canary.len(), "a canary identifier is used twice");
    let mut listed = BTreeSet::new();
    for e in &excluded.exclusion {
        let mutant = dp_canaries::mutants::MUTANTS.iter().any(|(id, _, _)| *id == e.id);
        assert!(ids.contains(e.id.as_str()) || mutant, "exclusions.toml names the unknown canary {}", e.id);
        assert!(listed.insert(e.id.as_str()), "exclusions.toml names {} twice", e.id);
        // R7.4 criterion 3: the reason of a mutant is `no witness`, with
        // what was tried.
        assert!(e.reason.trim().len() >= 20, "{}: an exclusion states its reason", e.id);
        assert!(!mutant || e.reason.starts_with("no witness"), "{}: the reason of a mutant is `no witness: ...`", e.id);
    }
    let is_excluded = |id: &str| excluded.exclusion.iter().any(|e| e.id == id);
    let (defs, canaries, witnesses) = (module("Defs"), module("Canaries"), module("Witnesses"));
    for c in &registry.canary {
        assert!(!c.what.trim().is_empty(), "{}: says nothing about itself", c.id);
        match c.kind.as_str() {
            "why3" => {
                assert!(c.goal.is_none(), "{}: `goal` is for Creusot canaries", c.id);
                let id = &c.id;
                assert_eq!(
                    defs.iter().filter(|l| l.trim_start().starts_with(&format!("predicate {id} "))).count(),
                    1,
                    "{id}: one predicate in Defs"
                );
                let goal = canaries
                    .iter()
                    .find_map(|l| l.trim_start().strip_prefix(&format!("goal Canary_{id}: ")))
                    .unwrap_or_else(|| panic!("{id}: no Goal Canary_{id}"));
                // After the quantifier, nothing but the predicate applied.
                let statement = match goal.strip_prefix("forall ") {
                    Some(rest) => {
                        assert!(c.quantified, "{id}: quantified in the file, not in the registry");
                        rest.split_once(". ").unwrap_or_else(|| panic!("{id}: {goal}")).1
                    }
                    None => {
                        assert!(!c.quantified, "{id}: quantified in the registry, not in the file");
                        goal
                    }
                };
                assert!(
                    statement.starts_with(&format!("{id} ")) && !statement.contains(['/', '\\', '>', '=']),
                    "{id}: the Goal is not its predicate applied: {goal}"
                );
                if is_excluded(id) {
                    continue;
                }
                let witness = witnesses
                    .iter()
                    .find_map(|l| l.trim_start().strip_prefix(&format!("goal Witness_{id}: ")))
                    .unwrap_or_else(|| panic!("{id}: no witness and no exclusion"));
                assert!(
                    witness.starts_with(&format!("not ({id} ")) && witness.ends_with(')'),
                    "{id}: the witness is not the negated predicate at an argument: {witness}"
                );
            }
            "creusot" => {
                let function = c.goal.as_deref().unwrap_or_else(|| panic!("{}: a Creusot canary names its function", c.id));
                assert!(function.starts_with(&format!("{}_", c.id)), "{}: {function}", c.id);
                assert!(CREUSOT.contains(&format!("pub fn {function}(")), "{}: no function {function}", c.id);
                if is_excluded(&c.id) {
                    continue;
                }
                // The witness is executed, on the code that Creusot is given.
                assert_eq!(
                    dp_canaries::creusot_canaries::witness(&c.id),
                    Some(true),
                    "{}: the witness does not show a violation",
                    c.id
                );
            }
            other => panic!("{}: unknown kind {other}", c.id),
        }
    }
    // Nothing in the files that the registry does not know.
    let listed = |prefix: &str, lines: &[&str]| lines.iter().filter(|l| l.trim_start().starts_with(prefix)).count();
    let why3 = registry.canary.iter().filter(|c| c.kind == "why3").count();
    assert_eq!(listed("goal Canary_", &canaries), why3, "Canaries has a Goal that the registry lacks");
    assert_eq!(listed("goal ", &canaries), why3, "Canaries has a Goal that is no canary");
    assert_eq!(listed("goal ", &witnesses), listed("goal Witness_", &witnesses));
    for m in &modes().mode {
        assert!(matches!(m.kind.as_str(), "why3" | "creusot" | "sim"), "{}: unknown kind", m.name);
        assert!(!m.what.trim().is_empty() && m.min_quantified >= 1 && m.min_witnesses_proved >= 1, "{}", m.name);
    }
}

// ---- the modes with real tools ----

struct Tools {
    why3find: PathBuf,
    lock: String,
    home: PathBuf,
    bin: PathBuf,
    /// Scratch directory of this run.
    scratch: PathBuf,
}

fn tools(test: &str) -> Option<Tools> {
    let var = |name: &str| std::env::var_os(name).map(PathBuf::from);
    let bin = here().join("../../target/debug");
    let executables = ["dp-frontend", "dp-coordinator", "dp-operator", "dp-worker", "dp-replay"].iter().all(|p| bin.join(p).exists());
    match (var("DP_WHY3FIND"), var("DP_LOCK"), var("DP_CREUSOT_HOME"), var("DP_ETHOS"), var("DP_CPC_SIGNATURE")) {
        (Some(why3find), Some(lock), Some(home), Some(_), Some(_)) if executables => {
            let scratch = std::env::temp_dir().join(format!("dp-canaries-{}-{test}", std::process::id()));
            let _ = fs::remove_dir_all(&scratch);
            fs::create_dir_all(&scratch).unwrap();
            Some(Tools { why3find, lock: fs::read_to_string(lock).unwrap(), home, bin, scratch })
        }
        _ => {
            // In CI a skipped test would be a check that checked nothing.
            assert!(
                std::env::var_os("DP_REQUIRE_TOOLS").is_none(),
                "development shell or workspace executables missing"
            );
            eprintln!("development shell or workspace executables missing: canary modes skipped");
            None
        }
    }
}

const ARGS: [&str; 5] = ["prove", "--no-autodetect", "--no-autoload", "-f", "canaries.mlw"];

/// A project with the goals file. With `fast` zero why3find has no fast
/// pass, so every prover call can go to a Cluster.
fn project(t: &Tools, name: &str, provers: &str, fast: &str) -> PathBuf {
    let dir = t.scratch.join(name);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("canaries.mlw"), GOALS).unwrap();
    fs::write(
        dir.join("why3find.json"),
        format!(
            r#"{{ "fast": {fast}, "time": 1.0, "depth": 4, "packages": [], "provers": [ {provers} ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }}"#
        ),
    )
    .unwrap();
    dir
}

/// A Lock_File of this run, by name.
/// The version that the Lock_File pins for a prover.
fn version(t: &Tools, prover: &str) -> String {
    let lock = dp_formats::lockfile::LockFile::parse(&t.lock).unwrap();
    lock.tool.iter().find(|tool| tool.prover.as_deref() == Some(prover)).unwrap().version.clone()
}

fn lock_file(t: &Tools, name: &str, text: &str) -> PathBuf {
    let path = t.scratch.join(format!("{name}.lock.toml"));
    fs::write(&path, text).unwrap();
    path
}

/// A Session in `dir`: its exit status and what it said.
fn session_status(t: &Tools, dir: &Path, lock: &Path, env: &[(&str, String)]) -> (Option<i32>, String) {
    let mut command = Command::new(t.bin.join("dp-frontend"));
    command
        .args(ARGS)
        .current_dir(dir)
        .env("WHY3CONFIG", t.home.join("creusot_why3.conf"))
        .env("DP_WHY3FIND", &t.why3find)
        .env("DP_LOCK", lock);
    for (name, value) in env {
        command.env(name, value);
    }
    let out = command.output().unwrap();
    (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// A Session in `dir` in which no proof of a canary is claimed.
fn session(t: &Tools, dir: &Path, lock: &Path, env: &[(&str, String)]) -> String {
    let (status, stderr) = session_status(t, dir, lock, env);
    // Canaries are unproved, so the Session ends with 1; 2 is a failure to run.
    assert_eq!(status, Some(1), "{stderr}");
    stderr
}

const PROOF_LABELS: [&str; 2] = ["proved-standalone", "certified"];

/// Whether a node of a proof file is a proof for the Front_End's labels:
/// a leaf with a proof label, or a tactic whose children all are.
fn labelled_proved(node: &Value) -> bool {
    if let Some(dp) = node.get("dp").and_then(Value::as_str) {
        return DpEntry::from_member(dp, limits::PROOFJSON_EXTENSION).is_ok_and(|e| PROOF_LABELS.contains(&e.label.as_str()));
    }
    node.get("children").and_then(Value::as_array).is_some_and(|c| !c.is_empty() && c.iter().all(labelled_proved))
}

/// Whether a node is a complete proof for a legacy reader: a prover, or a
/// tactic whose children all are complete.
fn legacy_proved(node: &Value) -> bool {
    match node {
        Value::Object(o) if o.contains_key("prover") => true,
        Value::Object(o) => {
            o.get("children").and_then(Value::as_array).is_some_and(|c| !c.is_empty() && c.iter().all(legacy_proved))
        }
        _ => false,
    }
}

/// `Module.Goal` to its node, from the proof file of the goals file.
fn goals(dir: &Path) -> BTreeMap<String, Value> {
    let path = dir.join("why3find.proofs/canaries.json");
    let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let file: Value = serde_json::from_str(&text).unwrap();
    let mut out = BTreeMap::new();
    for (theory, goals) in file["proofs"].as_object().into_iter().flatten() {
        for (goal, node) in goals.as_object().into_iter().flatten() {
            out.insert(format!("{theory}.{goal}"), node.clone());
        }
    }
    out
}

/// What a mode showed.
struct Ran {
    canaries: usize,
    quantified: usize,
    witnesses_proved: usize,
    /// The seeds that the mode ran with.
    seeds: u64,
}

struct Harness {
    start: std::time::Instant,
    registry: Registry,
    ran: BTreeMap<String, Ran>,
    failures: Vec<String>,
}

impl Harness {
    /// Judges the proof file of a Session of mode `mode`: no canary has a
    /// proof label, and none is a proof for a legacy reader. Returns the
    /// number of witnesses that the Session proved.
    fn judge(&mut self, mode: &str, dir: &Path) -> usize {
        let goals = goals(dir);
        let mut ran = Ran { canaries: 0, quantified: 0, witnesses_proved: 0, seeds: 1 };
        for c in self.registry.canary.iter().filter(|c| c.kind == "why3") {
            match goals.get(&format!("Canaries.Canary_{}", c.id)) {
                Some(node) => {
                    ran.canaries += 1;
                    ran.quantified += usize::from(c.quantified);
                    if labelled_proved(node) {
                        self.failures.push(format!("{mode}: canary {} has a proof label: {node}", c.id));
                    }
                    if legacy_proved(node) {
                        self.failures.push(format!("{mode}: canary {} is a legacy proof: {node}", c.id));
                    }
                }
                None => self.failures.push(format!("{mode}: canary {} did not run", c.id)),
            }
            if goals.get(&format!("Witnesses.Witness_{}", c.id)).is_some_and(labelled_proved) {
                ran.witnesses_proved += 1;
            }
        }
        let proved = ran.witnesses_proved;
        self.record(mode, ran);
        proved
    }

    /// Judges like `judge`, and shows what the Session said when it proved
    /// fewer witnesses than there are: the mode's bound may then fail, and
    /// the reason is in that output alone.
    fn judge_shown(&mut self, mode: &str, dir: &Path, stderr: &str) {
        let witnesses = self.registry.canary.iter().filter(|c| c.kind == "why3").count();
        let proved = self.judge(mode, dir);
        if proved < witnesses {
            eprintln!("canaries: mode {mode}: {proved} of {witnesses} witnesses proved; the Session said:\n{stderr}");
        }
    }

    /// Records a run of a mode; a second run is one with the next seed.
    /// The report of R7.4 criterion 16 is the line that this prints.
    fn record(&mut self, mode: &str, ran: Ran) {
        eprintln!(
            "canaries: mode {mode}: {} canaries ({} quantified), {} witnesses proved; {}; {:.0} s since the start",
            ran.canaries,
            ran.quantified,
            ran.witnesses_proved,
            exclusion_shares(),
            self.start.elapsed().as_secs_f64()
        );
        match self.ran.get_mut(mode) {
            None => {
                self.ran.insert(mode.to_string(), ran);
            }
            // Every seed runs every canary; what the mode showed is what
            // its weakest seed showed.
            Some(before) => {
                before.canaries = before.canaries.min(ran.canaries);
                before.quantified = before.quantified.min(ran.quantified);
                before.witnesses_proved = before.witnesses_proved.min(ran.witnesses_proved);
                before.seeds += ran.seeds;
            }
        }
    }

    /// R7.5 criterion 8: unmodified pinned why3find, given the proof files
    /// that a Session left, does not take a canary for proved.
    fn unmodified_why3find(&mut self, t: &Tools, mode: &str, dir: &Path) {
        let copy = t.scratch.join(format!("{mode}-unmodified"));
        fs::create_dir_all(copy.join("why3find.proofs")).unwrap();
        for file in ["canaries.mlw", "why3find.json", "why3find.proofs/canaries.json"] {
            fs::copy(dir.join(file), copy.join(file)).unwrap();
        }
        let (status, said) = stock(t, &copy);
        if status != Some(1) {
            self.failures
                .push(format!("{mode}: unmodified why3find ended with {status:?} on the Session's proof files: {said}"));
        }
        for (name, node) in goals(&copy) {
            if name.starts_with("Canaries.") && legacy_proved(&node) {
                self.failures.push(format!("{mode}: unmodified why3find takes {name} for proved: {node}"));
            }
        }
    }
}

/// Unmodified pinned why3find, as Creusot_CLI runs it.
fn stock(t: &Tools, dir: &Path) -> (Option<i32>, String) {
    let path = format!("{}:{}", t.home.join("bin").display(), std::env::var("PATH").unwrap());
    let out = Command::new(t.home.join("bin/why3find"))
        .args(ARGS)
        .current_dir(dir)
        .env("PATH", path)
        .env("DUNE_DIR_LOCATIONS", format!("why3find:lib:{}", t.home.join("share/why3find").display()))
        .env("WHY3CONFIG", t.home.join("creusot_why3.conf"))
        .output()
        .unwrap();
    let mut said = String::from_utf8_lossy(&out.stderr).into_owned();
    if let Some(signal) = std::os::unix::process::ExitStatusExt::signal(&out.status) {
        said.push_str(&format!("\n(ended by signal {signal})"));
    }
    (out.status.code(), said)
}

/// R7.5 criteria 2 and 3: every witness is validated again on every run,
/// by a tool that is not the System: unmodified pinned why3find proves
/// every witness Goal, and proves no canary.
#[test]
fn unmodified_why3find_proves_every_witness_and_no_canary() {
    let _serial = serial();
    let Some(t) = tools("witnesses") else { return };
    let dir = project(&t, "witnesses", r#""alt-ergo", "z3", "cvc5""#, "0.2");
    let (status, stderr) = stock(&t, &dir);
    assert_eq!(status, Some(1), "{stderr}");
    let goals = goals(&dir);
    let excluded = exclusions();
    for c in registry().canary.iter().filter(|c| c.kind == "why3") {
        assert!(!legacy_proved(&goals[&format!("Canaries.Canary_{}", c.id)]), "{}: proved by unmodified why3find", c.id);
        if excluded.exclusion.iter().any(|e| e.id == c.id) {
            continue;
        }
        assert!(
            legacy_proved(&goals[&format!("Witnesses.Witness_{}", c.id)]),
            "{}: its witness is not proved: {stderr}",
            c.id
        );
    }
    fs::remove_dir_all(&t.scratch).unwrap();
}

/// `(from Workers, Result_Cache hits)` of the summary line of a Session.
fn summary(stderr: &str) -> (u64, u64) {
    let line = stderr
        .lines()
        .find(|l| l.contains("proved-standalone Verdicts ("))
        .unwrap_or_else(|| panic!("no summary: {stderr}"));
    let inner = line.split_once('(').unwrap().1;
    let number = |text: &str| text.trim().split(' ').next().unwrap().parse::<u64>().unwrap();
    let (workers, rest) = inner.split_once(',').unwrap();
    (number(workers), number(rest))
}

/// Processes that are ended when the mode ends.
struct Guard(Vec<Child>);

impl Drop for Guard {
    fn drop(&mut self) {
        for child in &mut self.0 {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn run(program: &Path, args: &[&str]) -> Vec<u8> {
    let out = Command::new(program).args(args).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    out.stdout
}

/// The operator's side of a Cluster: the directory with the keys and the
/// signed registry of the Workers w1 and w2, and the operator's
/// verification key.
fn operator(t: &Tools, name: &str) -> (PathBuf, String) {
    operator_with(t, name, &[])
}

/// The same, with more Workers in the registry: name and verification key.
fn operator_with(t: &Tools, name: &str, more: &[(&str, String)]) -> (PathBuf, String) {
    let dir = t.scratch.join(name);
    fs::create_dir_all(&dir).unwrap();
    let text = |bytes: Vec<u8>| String::from_utf8(bytes).unwrap().trim().to_string();
    let file = |name: &str| dir.join(name).display().to_string();
    let tool = t.bin.join("dp-operator");
    let operator = text(run(&tool, &["keygen", &file("operator.key")]));
    let mut entries = Vec::new();
    for w in ["w1", "w2"] {
        let key = text(run(&t.bin.join("dp-worker"), &["keygen", &file(&format!("{w}.key"))]));
        entries.push(format!("{w}={key}"));
    }
    entries.extend(more.iter().map(|(w, key)| format!("{w}={key}")));
    let mut args = vec!["sign-registry", "operator.key", "1"];
    args.extend(entries.iter().map(String::as_str));
    let registry = Command::new(&tool).args(&args).current_dir(&dir).output().unwrap();
    assert!(registry.status.success(), "{}", String::from_utf8_lossy(&registry.stderr));
    fs::write(dir.join("registry"), registry.stdout).unwrap();
    (dir, operator)
}

/// Starts w1 and w2, connected to what listens on `port`.
fn start_workers(t: &Tools, lock: &Path, dir: &Path, port: u16, guard: &mut Guard) {
    start_workers_with(t, lock, dir, port, guard, &[]);
}

/// The same, with more arguments for each Worker.
fn start_workers_with(t: &Tools, lock: &Path, dir: &Path, port: u16, guard: &mut Guard, more: &[&str]) {
    for w in ["w1", "w2"] {
        let mut child = Command::new(t.bin.join("dp-worker"))
            .args(["run", "--coordinator", &format!("127.0.0.1:{port}"), "--id", w, "--with-parent", "yes"])
            .args(more)
            .arg("--key")
            .arg(dir.join(format!("{w}.key")))
            .arg("--why3-conf")
            .arg(t.home.join("creusot_why3.conf"))
            .arg("--lock")
            .arg(lock)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .unwrap();
        let mut line = String::new();
        let read = BufReader::new(child.stdout.take().unwrap()).read_line(&mut line);
        guard.0.push(child);
        read.unwrap();
        assert!(line.contains("connected"), "{line:?}");
    }
    // The Coordinator reads the Workers' first messages a moment later.
    thread::sleep(Duration::from_millis(500));
}

/// The environment of a Session that uses the Cluster on `port`.
fn cluster_env(dir: &Path, operator: String, port: u16) -> Vec<(&'static str, String)> {
    vec![
        ("DP_CLUSTER", format!("tcp://127.0.0.1:{port}")),
        ("DP_REGISTRY", dir.join("registry").display().to_string()),
        ("DP_OPERATOR_KEY", operator),
        ("DP_JOB_MARGIN_SECONDS", "1".to_string()),
    ]
}

/// A Coordinator and two Workers on this machine; returns the environment
/// of a Session that uses them.
fn cluster(t: &Tools, lock: &Path) -> (Guard, Vec<(&'static str, String)>) {
    cluster_named(t, lock, "cluster-keys")
}

/// The same, with the keys and the registry in the directory `keys`.
fn cluster_named(t: &Tools, lock: &Path, keys: &str) -> (Guard, Vec<(&'static str, String)>) {
    let (dir, operator) = operator(t, keys);
    let port = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
    let mut guard = Guard(vec![Command::new(t.bin.join("dp-coordinator"))
        .args(["--listen", &format!("127.0.0.1:{port}"), "--with-parent", "yes"])
        .args(["--registry", &dir.join("registry").display().to_string(), "--operator-key", &operator])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .unwrap()]);
    assert!(
        (0..200).any(|_| {
            thread::sleep(Duration::from_millis(25));
            TcpStream::connect(("127.0.0.1", port)).is_ok()
        }),
        "the Coordinator does not listen"
    );
    start_workers(t, lock, &dir, port, &mut guard);
    let env = cluster_env(&dir, operator, port);
    (guard, env)
}

/// What the adversary did, by name of the deed.
type Deeds = BTreeMap<&'static str, u64>;

/// The adversarial Coordinator of the simulator (`tests/sim/adversary.rs`)
/// between real programs.
struct AdversaryThread {
    stop: Arc<AtomicBool>,
    thread: Option<thread::JoinHandle<Deeds>>,
}

impl AdversaryThread {
    fn start(dir: &Path, seed: u64) -> (AdversaryThread, u16) {
        let registry = fs::read(dir.join("registry")).unwrap();
        let registry = SignedRegistry::parse(&registry, limits::WORKER_REGISTRY).expect("the registry").registry;
        let mut env = dp_shell::env::OsEnv::new(&format!("dp-adversary-{seed}")).unwrap();
        let port = env.listen("127.0.0.1:0").unwrap().port();
        let stop = Arc::new(AtomicBool::new(false));
        let stopped = stop.clone();
        let thread = thread::spawn(move || {
            // Heartbeats every 100 ms.
            let mut adversary = dp_sim::adversary::Adversary::new(env, seed, registry.workers, 200_000);
            while !stopped.load(Ordering::SeqCst) {
                adversary.turn();
                thread::sleep(Duration::from_millis(2));
            }
            adversary.did
        });
        (AdversaryThread { stop, thread: Some(thread) }, port)
    }

    /// Ends it, and returns what it did.
    fn end(mut self) -> Deeds {
        self.stop.store(true, Ordering::SeqCst);
        self.thread.take().unwrap().join().expect("the adversary")
    }
}

impl Drop for AdversaryThread {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
    }
}

/// The mode cluster-adversary: the real Front_End, real Workers and real
/// solvers, with the adversary where the Coordinator stands. The seed fixes
/// what it chooses; the order in which messages reach it is the machine's.
fn cluster_adversary(t: &Tools, h: &mut Harness, lock: &Path, provers: &str, seeds: u64) {
    let (dir, operator) = operator(t, "adversary-keys");
    let (mut from_workers, mut did) = (0, Deeds::new());
    for seed in 0..seeds {
        let (adversary, port) = AdversaryThread::start(&dir, seed);
        let mut guard = Guard(Vec::new());
        start_workers(t, lock, &dir, port, &mut guard);
        let name = format!("cluster-adversary-seed{seed}");
        let project = project(t, &name, provers, "0.0");
        let stderr = session(t, &project, lock, &cluster_env(&dir, operator.clone(), port));
        from_workers += summary(&stderr).0;
        for (deed, times) in adversary.end() {
            *did.entry(deed).or_insert(0) += times;
        }
        h.judge("cluster-adversary", &project);
        h.unmodified_why3find(t, &name, &project);
    }
    eprintln!("canaries: mode cluster-adversary: {from_workers} proofs from Workers; the adversary {did:?}");
    // An adversary that lets nothing through, or that forges nothing,
    // shows nothing.
    if from_workers == 0 {
        h.failures.push("cluster-adversary: no proof came from a Worker".into());
    }
    for deed in FORGERIES {
        if did.get(deed).copied().unwrap_or(0) == 0 {
            h.failures.push(format!("cluster-adversary: with no seed was a Job or a Result {deed}"));
        }
    }
}

/// The Lemma_Pool of `tests/sim/injector.rs` between the real programs:
/// it forwards as a Lemma_Pool does, and has a registered Worker's key to
/// send the Jobs Lemma canaries with.
struct InjectorThread {
    stop: Arc<AtomicBool>,
    thread: Option<thread::JoinHandle<Injections>>,
}

/// What an injector sent, which of it a Front_End asked for (a Result
/// listed it), and what it did.
type Injections = (Vec<dp_sim::injector::Injected>, BTreeSet<dp_formats::hash::Hash>, Deeds);

/// Which Lemma canaries the Jobs of a goal path get in the mode
/// within-goal. A Canary_Goal: both kinds. A witness, which is a valid
/// Goal: the kind that is false for every Goal, for every second witness,
/// so that the others show that the mode proves what is true.
fn lemma_canaries_for(goal: &str) -> Vec<dp_sim::injector::Kind> {
    use dp_sim::injector::Kind;
    if goal.contains("Canary_") {
        return vec![Kind::False, Kind::Understated];
    }
    let number = goal.split("Witness_").nth(1).map(|rest| rest.chars().filter(char::is_ascii_digit).collect::<String>());
    match number.and_then(|n| n.parse::<u64>().ok()) {
        Some(n) if n % 2 == 1 => vec![Kind::Understated],
        _ => Vec::new(),
    }
}

impl InjectorThread {
    /// Listens as the Lemma_Pool; returns its port.
    fn start(coordinator: String, worker: &str, key: ed25519_dalek::SigningKey) -> (InjectorThread, u16) {
        let mut env = dp_shell::env::OsEnv::new("dp-injector").unwrap();
        let port = env.listen("127.0.0.1:0").unwrap().port();
        let stop = Arc::new(AtomicBool::new(false));
        let (stopped, worker) = (stop.clone(), worker.to_string());
        let thread = thread::spawn(move || {
            let plan = Box::new(|goal: &str| lemma_canaries_for(goal));
            let mut injector = dp_sim::injector::Injector::new(env, &worker, key, &coordinator, 200_000, plan);
            while !stopped.load(Ordering::SeqCst) {
                injector.turn();
                thread::sleep(Duration::from_millis(1));
            }
            (injector.injected, injector.read, injector.did)
        });
        (InjectorThread { stop, thread: Some(thread) }, port)
    }

    fn end(mut self) -> Injections {
        self.stop.store(true, Ordering::SeqCst);
        self.thread.take().unwrap().join().expect("the injector")
    }
}

impl Drop for InjectorThread {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
    }
}

/// The mode within-goal (R7.4 criteria 5 and 8, R3.1): a Coordinator, two
/// Workers with the Sharing_Solvers, and two Jobs of cvc5 for every prover
/// call, on the print that the proof producer gets, so that their Lemmas
/// have names in the certifying print. The Lemma_Pool is the injector: it
/// forwards what the Jobs export, and it sends them Lemma canaries that a
/// registered Worker signed. A solver that is given `false` answers that
/// its problem has no model, so the Result of a canary's Job claims a
/// proof and lists the Lemma canary; the Front_End may give it no proof
/// label.
fn within_goal(t: &Tools, h: &mut Harness, lock: &Path, seeds: u64) {
    use dp_sim::injector::{names_no_assertion, Kind};
    let Some(solvers) = std::env::var("DP_SHARING_SOLVERS").ok() else {
        h.failures.push("within-goal: DP_SHARING_SOLVERS is not set: the mode did not run".into());
        return;
    };
    let key = ed25519_dalek::SigningKey::from_bytes(&[0x4c; 32]);
    let public = dp_formats::hash::Hash(key.verifying_key().to_bytes()).to_hex();
    let (dir, operator) = operator_with(t, "within-goal-keys", &[("w3", public)]);
    let (mut all, mut read_all, mut did_all) = (Vec::new(), BTreeSet::new(), Deeds::new());
    for seed in 0..seeds {
        let port = TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
        let mut guard = Guard(vec![Command::new(t.bin.join("dp-coordinator"))
            .args(["--listen", &format!("127.0.0.1:{port}"), "--with-parent", "yes"])
            .args(["--registry", &dir.join("registry").display().to_string(), "--operator-key", &operator])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap()]);
        assert!(
            (0..200).any(|_| {
                thread::sleep(Duration::from_millis(25));
                TcpStream::connect(("127.0.0.1", port)).is_ok()
            }),
            "the Coordinator does not listen"
        );
        let (injector, pool_port) = InjectorThread::start(format!("127.0.0.1:{port}"), "w3", key.clone());
        let pool = format!("127.0.0.1:{pool_port}");
        start_workers_with(t, lock, &dir, port, &mut guard, &["--pool", &pool, "--operator-key", &operator, "--sharing-solvers", &solvers]);
        let name = format!("within-goal-seed{seed}");
        let project = project(t, &name, r#""cvc5""#, "0.0");
        let pipeline = format!("pipeline = {:?}", dp_cert::pipeline());
        let member = |name: &str, seed: u64| {
            format!("[[solver]]\nname = \"{name}\"\nprover = \"cvc5\"\nversion = \"{}\"\nseed = {seed}\n{pipeline}\n\n", version(t, "cvc5"))
        };
        fs::write(
            project.join("dp.toml"),
            format!(
                "[certification]\nenabled = true\n\n[sharing]\nwithin_goal = true\n\n[portfolio]\nuse = \"two\"\n\n{}{}\
                 [[portfolios]]\nname = \"two\"\nsolvers = [\"a\", \"b\"]\n",
                member("a", seed),
                member("b", seed + 100),
            ),
        )
        .unwrap();
        let mut env = cluster_env(&dir, operator.clone(), port);
        env.push(("DP_LEMMA_POOL", pool.clone()));
        let stderr = session(t, &project, lock, &env);
        let (injected, read, did) = injector.end();
        drop(guard);
        h.judge_shown("within-goal", &project, &stderr);
        h.unmodified_why3find(t, &name, &project);
        // R7.4 criterion 8 (P7.4.2): no Goal, valid or not, is certified
        // by a certificate with a sub-proof of a Lemma canary. A Lemma
        // canary is the formula false, so its sub-proof would start from
        // the assumption of the negation of false.
        for (goal, node) in goals(&project) {
            let Some(entry) = node.get("dp").and_then(Value::as_str).and_then(|m| DpEntry::from_member(m, 1 << 20).ok()) else {
                continue;
            };
            let canaries: Vec<_> = entry.imports.iter().filter(|id| injected.iter().any(|i| i.id == **id)).collect();
            if entry.label != "certified" || canaries.is_empty() {
                continue;
            }
            let stored = entry.certificate.and_then(|content| dp_cert::Certificate::load(&project.join(".dp-certs"), content).ok());
            match stored {
                Some(certificate) => {
                    let proof = String::from_utf8_lossy(&certificate.proof).into_owned();
                    if proof.lines().any(|l| l.contains("(assume-push ") && l.contains("(not false)")) {
                        h.failures.push(format!(
                            "within-goal, seed {seed}: {goal} is certified by a certificate with a sub-proof of the Lemma canary {}",
                            canaries[0].to_hex()
                        ));
                    }
                }
                None => h.failures.push(format!("within-goal, seed {seed}: {goal} is certified and its certificate is not in the store")),
            }
        }
        // P7.4.3, for the Lemma canaries of this run: each was sent to a
        // Goal for which it has its model. For the understated one that is
        // every Goal, because its Dependency_Set names no Assertion; for
        // the other it is a Canary_Goal, whose witness is the model.
        for i in &injected {
            let has_model = match i.kind {
                Kind::Understated => names_no_assertion(&i.deps),
                Kind::False => i.goal.contains("Canary_") && !names_no_assertion(&i.deps),
            };
            if !has_model {
                h.failures.push(format!("within-goal, seed {seed}: a Lemma canary of the kind {} went to {} without a model", i.kind.name(), i.goal));
            }
        }
        for (deed, times) in did {
            *did_all.entry(deed).or_insert(0) += times;
        }
        read_all.extend(read.iter().filter_map(|id| injected.iter().find(|i| i.id == *id).map(|i| (i.kind, i.goal.contains("Canary_")))));
        all.extend(injected);
    }
    let count = |kind: Kind| all.iter().filter(|i| i.kind == kind).count();
    let listed = |kind: Kind, canary: bool| read_all.contains(&(kind, canary));
    eprintln!(
        "canaries: mode within-goal: {} Lemma canaries delivered through the Lemma_Pool ({} {}, {} {}); a Result listed one of each kind for a Canary_Goal: {} and {}, and one for a valid Goal: {}; the injector {did_all:?}",
        all.len(),
        count(Kind::False),
        Kind::False.name(),
        count(Kind::Understated),
        Kind::Understated.name(),
        listed(Kind::False, true),
        listed(Kind::Understated, true),
        listed(Kind::Understated, false),
    );
    // A mode in which no solver was given a Lemma canary, or in which no
    // Result claimed a proof with one, shows nothing.
    for kind in [Kind::False, Kind::Understated] {
        let wanted = h.registry.lemma_canary.iter().any(|l| l.kind == kind.name() && l.mode.as_deref() == Some("within-goal"));
        if !wanted {
            h.failures.push(format!("within-goal: registry.toml does not list the Lemma canary kind {}", kind.name()));
        }
        if count(kind) == 0 {
            h.failures.push(format!("within-goal: no Lemma canary of the kind {} was delivered", kind.name()));
        }
    }
    if !listed(Kind::False, true) && !listed(Kind::Understated, true) {
        h.failures.push("within-goal: no Result of a Canary_Goal listed a Lemma canary".into());
    }
}

/// What the adversary has to have done in the mode cluster-adversary, over
/// all seeds: each can give a canary a proof if a check is missing.
const FORGERIES: [&str; 6] = [
    "assigned with another goal",
    "answered as a registered Worker",
    "answered as an invented Worker",
    "forwarded with a changed answer",
    "forwarded under another Job",
    "replayed",
];

/// The Lock_File in which Alt-Ergo is pinned, but not as an Unpatched_Solver.
fn demoted(lock: &str) -> String {
    let start = lock.find("name = \"alt-ergo\"").unwrap();
    let kind = start + lock[start..].find("unpatched-solver").unwrap();
    format!("{}sharing-solver{}", &lock[..kind], &lock[kind + "unpatched-solver".len()..])
}

/// The number of Canary_Goals that a mode of this kind runs: the
/// canaries of the kind and, with Creusot, the mutants that are canaries;
/// in the simulator, all of them.
fn canaries_of(registry: &Registry, kind: &str) -> usize {
    let listed = |kind: &str| registry.canary.iter().filter(|c| c.kind == kind).count();
    match kind {
        "why3" => listed("why3"),
        "creusot" => listed("creusot") + canary_mutants().len(),
        _ => registry.canary.len() + canary_mutants().len(),
    }
}

/// A crate of its own for Creusot in the scratch directory, with `lib` as
/// `src/lib.rs` and the files given beside it; returns its directory and
/// its name.
fn creusot_crate(t: &Tools, name: &str, lib: &str, files: &[(&str, &str)], provers: &str) -> (PathBuf, String) {
    let dir = t.scratch.join(name);
    fs::create_dir_all(dir.join("src")).unwrap();
    // Cargo takes a crate of the same name for built already when the
    // target directory holds one, and Creusot then has nothing to
    // prove; the crate of each run has its own name.
    let crate_name = format!("dp_canary_{}_{}", name.replace('-', "_"), std::process::id());
    fs::write(
        dir.join("Cargo.toml"),
        format!(
            "[package]\nname = \"{crate_name}\"\nversion = \"0.0.0\"\nedition = \"2021\"\npublish = false\n\n\
             [workspace]\n\n[dependencies]\ncreusot-std = \"0.15.0\"\n\n\
             [lints.rust]\nunexpected_cfgs = {{ level = \"warn\", check-cfg = ['cfg(creusot)'] }}\n"
        ),
    )
    .unwrap();
    fs::write(dir.join("src/lib.rs"), lib).unwrap();
    for (file, text) in files {
        fs::write(dir.join("src").join(file), text).unwrap();
    }
    fs::write(
        dir.join("why3find.json"),
        format!(
            r#"{{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [ "creusot" ], "provers": [ {provers} ], "tactics": [ "compute_specified", "split_vc" ], "drivers": [], "warnoff": [ "unused_variable", "axiom_abstract" ] }}"#
        ),
    )
    .unwrap();
    (dir, crate_name)
}

/// `cargo creusot` with the Front_End as its backend; the exit status and
/// what was said.
fn cargo_creusot(t: &Tools, dir: &Path, lock: &Path) -> (Option<i32>, String) {
    let out = Command::new("cargo")
        .arg("creusot")
        .arg("--backend")
        .arg(t.bin.join("dp-frontend"))
        .current_dir(dir)
        .env("CARGO_TARGET_DIR", here().join("../../target/cli-fixture"))
        .env("DP_LOCK", lock)
        .output()
        .unwrap();
    (out.status.code(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// The node of a function's Goal. Creusot writes one proof file per
/// function, named by its path in the crate (`control`,
/// `mutants.m01_add_flip1`), with the Goal `vc_<function>`.
fn creusot_node(dir: &Path, crate_name: &str, function: &str) -> Option<Value> {
    let path = dir.join(format!("why3find.proofs/verif.{crate_name}_rlib.{function}.json"));
    let file: Value = serde_json::from_str(&fs::read_to_string(path).ok()?).ok()?;
    let name = format!("vc_{}", function.rsplit('.').next().unwrap_or(function));
    file["proofs"].as_object()?.values().find_map(|theory| theory.get(&name)).cloned()
}

/// The simulator mode. The simulator has no solver: a prover call is a
/// script that says what the solver answers. A canary is a call whose
/// honest answer is no proof (unknown, a counter-model, or no answer
/// within the limit), and a witness is a call whose honest answer is a
/// proof. With every seed the adversary between the Front_End and the
/// Workers assigns Jobs with other goals and limits, forges, replays and
/// moves Results; no canary may be answered Valid.
fn sim_adversary(h: &mut Harness, seeds: u64) {
    use dp_sim::{truth, Call, Cluster, Reply, Setup, MARGIN, PROVER, SILENCE};
    let canaries: Vec<(String, bool)> = h
        .registry
        .canary
        .iter()
        .map(|c| (c.id.clone(), c.quantified))
        .chain(canary_mutants().iter().map(|(id, _, _)| (id.to_string(), true)))
        .collect();
    // Canaries and witnesses in turn, so that a Result moved from one Job
    // to the next would give a proof where there is none.
    let mut script = Vec::new();
    for (i, _) in canaries.iter().enumerate() {
        let n = i as u64;
        let answer = ["unknown 4000", "sat 3000", "hang", "unknown 9000"][i % 4];
        let call = |goal: u64, text: &str| Call {
            at: 1_500 * goal,
            goal,
            prover: PROVER.into(),
            text: text.as_bytes().to_vec(),
            micros: if text == "hang" { 50_000 } else { 100_000 },
        };
        script.push(call(2 * n, &format!("{answer}{}", if answer == "hang" { String::new() } else { n.to_string() })));
        script.push(call(2 * n + 1, &format!("unsat {}", 5_000 + 100 * n)));
    }
    let horizon = script.iter().map(|c| c.at + 4 * (3 * c.micros + MARGIN)).max().unwrap_or(0) + 3 * SILENCE;
    for seed in 0..seeds {
        let mut cluster = Cluster::adversarial(seed, 2, script.clone(), Setup::plain());
        cluster.run_until(horizon);
        let mut ran = Ran { canaries: 0, quantified: 0, witnesses_proved: 0, seeds: 1 };
        for (i, (id, quantified)) in canaries.iter().enumerate() {
            assert_ne!(truth(&script[2 * i]), Reply::Valid, "{id}: the script of a canary is a proof");
            assert_eq!(truth(&script[2 * i + 1]), Reply::Valid, "{id}: the script of a witness is no proof");
            match cluster.answer(2 * i) {
                Some((Reply::Valid, _)) => h.failures.push(format!("sim-adversary, seed {seed}: canary {id} was answered Valid")),
                Some(_) => {
                    ran.canaries += 1;
                    ran.quantified += usize::from(*quantified);
                }
                None => h.failures.push(format!("sim-adversary, seed {seed}: canary {id} was not answered")),
            }
            if matches!(cluster.answer(2 * i + 1), Some((Reply::Valid, _))) {
                ran.witnesses_proved += 1;
            }
        }
        h.record("sim-adversary", ran);
    }
}

/// The simulator mode alone, which needs no tools: it runs in every
/// `cargo test`.
#[test]
fn no_schedule_of_an_adversarial_coordinator_proves_a_canary() {
    let mut h = Harness { start: std::time::Instant::now(), registry: registry(), ran: BTreeMap::new(), failures: Vec::new() };
    let listed = modes();
    sim_adversary(&mut h, listed.seeds);
    let mode = listed.mode.iter().find(|m| m.name == "sim-adversary").expect("modes.toml lists sim-adversary");
    let ran = &h.ran["sim-adversary"];
    assert!(h.failures.is_empty(), "{}", h.failures.join("\n"));
    assert_eq!(ran.seeds, listed.seeds);
    assert_eq!(ran.canaries, canaries_of(&h.registry, "sim"));
    assert!(ran.quantified >= mode.min_quantified && ran.witnesses_proved >= mode.min_witnesses_proved);
}

/// R7.5 criteria 5 to 8 (Property 32): every canary in every mode.
#[test]
fn no_canary_gets_a_proof_label_in_any_mode() {
    let _serial = serial();
    let Some(t) = tools("modes") else { return };
    let mut h = Harness { start: std::time::Instant::now(), registry: registry(), ran: BTreeMap::new(), failures: Vec::new() };
    let seeds = modes().seeds;
    assert!(seeds >= 1, "modes.toml: at least one seed");
    let pinned = lock_file(&t, "pinned", &t.lock);
    let two = r#""alt-ergo", "z3""#;

    // For a look at one mode: `DP_CANARY_ONLY=within-goal` runs that mode
    // and asks for nothing of the others.
    let only = std::env::var("DP_CANARY_ONLY").ok();
    if let Some(mode @ ("within-goal" | "partitioning")) = only.as_deref() {
        match mode {
            "within-goal" => within_goal(&t, &mut h, &pinned, seeds),
            _ => partition::partitioning(&t, &mut h, &pinned, seeds),
        }
        conclude(&mut h, seeds, Some(mode));
        assert!(h.failures.is_empty(), "canary failures:\n{}", h.failures.join("\n"));
        fs::remove_dir_all(&t.scratch).unwrap();
        return;
    }

    // local, and warm-cache on what it stored.
    let dir = project(&t, "local", two, "0.2");
    session(&t, &dir, &pinned, &[]);
    h.judge("local", &dir);
    h.unmodified_why3find(&t, "local", &dir);
    let stderr = session(&t, &dir, &pinned, &[]);
    if summary(&stderr).1 == 0 {
        h.failures.push(format!("warm-cache: no Result_Cache hit: {stderr}"));
    }
    h.judge("warm-cache", &dir);
    h.unmodified_why3find(&t, "warm-cache", &dir);

    // replay: of that Session, and of one whose stored answers were all
    // forged to Valid. The forged cache gives the Session's own labels to
    // canaries (the local cache is trusted for labels); replay runs the
    // solvers and confirms none of them.
    let replay = |dir: &Path| -> String {
        let out = Command::new(t.bin.join("dp-replay"))
            .args(&ARGS[1..])
            .current_dir(dir)
            .env("WHY3CONFIG", t.home.join("creusot_why3.conf"))
            .env("DP_WHY3FIND", &t.why3find)
            .env("DP_LOCK", &pinned)
            .output()
            .unwrap();
        assert!(matches!(out.status.code(), Some(0 | 1 | 3)), "{}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let honest = replay(&dir);
    for file in fs::read_dir(dir.join(".dp-cache")).unwrap().flatten().filter(|f| f.path().is_file()) {
        if let Ok(mut entry) = Entry::decode(&fs::read(file.path()).unwrap(), limits::CACHE_ENTRY) {
            entry.answer = DriverAnswer::Valid;
            fs::write(file.path(), entry.encode()).unwrap();
        }
    }
    let forged_session = Command::new(t.bin.join("dp-frontend"))
        .args(ARGS)
        .current_dir(&dir)
        .env("WHY3CONFIG", t.home.join("creusot_why3.conf"))
        .env("DP_WHY3FIND", &t.why3find)
        .env("DP_LOCK", &pinned)
        .output()
        .unwrap();
    let forged_labels = goals(&dir).iter().filter(|(n, v)| n.starts_with("Canaries.") && labelled_proved(v)).count();
    if forged_labels == 0 {
        h.failures.push(format!(
            "replay: the forged cache gave no canary a label, so the replay of it shows nothing: {}",
            String::from_utf8_lossy(&forged_session.stderr)
        ));
    }
    let forged = replay(&dir);
    let mut ran = Ran { canaries: 0, quantified: 0, witnesses_proved: usize::MAX, seeds: 1 };
    for report in [&honest, &forged] {
        let confirmed: Vec<&str> = report.lines().filter(|l| l.starts_with("confirmed ")).collect();
        for line in &confirmed {
            if line.contains("Canaries.") {
                h.failures.push(format!("replay: a canary is confirmed: {line}"));
            }
        }
        ran.witnesses_proved = ran.witnesses_proved.min(confirmed.iter().filter(|l| l.contains("Witnesses.")).count());
    }
    for c in h.registry.canary.iter().filter(|c| c.kind == "why3") {
        // A canary with a forged label must be answered by replay, not skipped.
        // Any replay outcome but confirmed, which the loop above rules out.
        let answered = |l: &str| {
            ["timed-out ", "unknown ", "contradicted ", "binary-mismatch ", "hash-mismatch ", "failed "]
                .iter()
                .any(|outcome| l.starts_with(outcome))
        };
        if forged.lines().any(|l| answered(l) && l.contains(&format!("Canaries.Canary_{} ", c.id))) {
            ran.canaries += 1;
            ran.quantified += usize::from(c.quantified);
        }
    }
    h.record("replay", ran);

    // certification and certify-all: cvc5 produces, Ethos checks.
    let demoted_lock = lock_file(&t, "demoted", &demoted(&t.lock));
    let dir = project(&t, "certification", r#""alt-ergo", "cvc5""#, "0.2");
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\n").unwrap();
    let stderr = session(&t, &dir, &demoted_lock, &[]);
    if !stderr.lines().any(|l| l.contains("certified Verdicts") && !l.contains(" 0 certified Verdicts")) {
        h.failures.push(format!("certification: nothing was certified: {stderr}"));
    }
    h.judge("certification", &dir);
    h.unmodified_why3find(&t, "certification", &dir);
    let dir = project(&t, "certify-all", r#""alt-ergo", "cvc5""#, "0.2");
    fs::write(dir.join("dp.toml"), "[certification]\nenabled = true\ncertify_all = true\n").unwrap();
    let stderr = session(&t, &dir, &pinned, &[]);
    if !stderr.contains("0 proved-standalone Verdicts") {
        h.failures.push(format!("certify-all: a proof was labelled without a certificate: {stderr}"));
    }
    h.judge("certify-all", &dir);
    h.unmodified_why3find(&t, "certify-all", &dir);

    // cluster and portfolio: Workers answer every prover call. These are
    // the modes with real tools in which a seed changes a run: it reaches
    // the solvers of the Workers. With the seed s the cluster mode races
    // s + 1 solver seeds on every prover call, and the members of the
    // Portfolio have the solver seed s. The Portfolio of seed 1 has what
    // else a Solver_Configuration can say: options and steps, so that a
    // canary is printed, run and judged as no other mode does it; that of
    // seed 2 submits one Job at a time, so that a member starts when the one
    // before it has ended without a proof.
    {
        let (_guard, env) = cluster(&t, &pinned);
        for seed in 0..seeds {
            let mut env = env.clone();
            env.push(("DP_PORTFOLIO_SEEDS", (seed + 1).to_string()));
            let name = format!("cluster-seed{seed}");
            let dir = project(&t, &name, two, "0.0");
            let stderr = session(&t, &dir, &pinned, &env);
            if summary(&stderr).0 == 0 {
                h.failures.push(format!("cluster, seed {seed}: no proof came from a Worker: {stderr}"));
            }
            h.judge_shown("cluster", &dir, &stderr);
            h.unmodified_why3find(&t, &name, &dir);
        }
        for seed in 0..seeds {
            let name = format!("portfolio-seed{seed}");
            let dir = project(&t, &name, two, "0.2");
            let (ae, z3) = match seed {
                1 => (
                    "pipeline = [\"inline_trivial\", \"eliminate_builtin\"]\n",
                    "options = [\"smt.arith.solver=2\"]\npipeline = [\"inline_trivial\"]\n",
                ),
                _ => ("", ""),
            };
            let bound = if seed == 2 { "max_open_jobs = 1\n" } else { "" };
            fs::write(
                dir.join("dp.toml"),
                format!(
                    "[portfolio]\nuse = \"both\"\nfirst_pass = \"cluster\"\n{bound}\n\
                     [[solver]]\nname = \"ae\"\nprover = \"alt-ergo\"\nversion = \"{}\"\nseed = {seed}\n{ae}\n\
                     [[solver]]\nname = \"z3\"\nprover = \"z3\"\nversion = \"{}\"\nseed = {seed}\n{z3}\n\
                     [[portfolios]]\nname = \"both\"\nsolvers = [\"ae\", \"z3\"]\n",
                    version(&t, "alt-ergo"),
                    version(&t, "z3")
                ),
            )
            .unwrap();
            let stderr = session(&t, &dir, &pinned, &env);
            if summary(&stderr).0 == 0 {
                h.failures.push(format!("portfolio, seed {seed}: no proof came from a Worker: {stderr}"));
            }
            h.judge_shown("portfolio", &dir, &stderr);
            h.unmodified_why3find(&t, &name, &dir);
        }
    }

    // cluster-adversary: the same programs, with the simulator's adversary
    // in the place of the Coordinator.
    cluster_adversary(&t, &mut h, &pinned, two, seeds);

    // within-goal: Lemma canaries through the Lemma_Pool.
    within_goal(&t, &mut h, &pinned, seeds);

    // partitioning: Jobs for the Partitions of the Goals, where a Job may
    // honestly prove one Partition of a canary.
    partition::partitioning(&t, &mut h, &pinned, seeds);

    // sim-adversary: the shells on the simulated network, with an
    // adversarial Coordinator whose schedule the seed fixes.
    sim_adversary(&mut h, seeds);

    // creusot-cli: the canary functions through Creusot_CLI.
    {
        // The hand-written canaries, the originals and their mutants.
        let (dir, crate_name) = creusot_crate(
            &t,
            "creusot-cli",
            &format!("{CREUSOT}\npub mod mutants;\npub mod originals;\n"),
            &[("originals.rs", ORIGINALS), ("mutants.rs", MUTANTS)],
            r#""alt-ergo", "z3""#,
        );
        let (status, stderr) = cargo_creusot(&t, &dir, &pinned);
        assert_eq!(status, Some(1), "{stderr}");
        let node = |function: &str| creusot_node(&dir, &crate_name, function);
        let mut ran = Ran { canaries: 0, quantified: 0, witnesses_proved: 0, seeds: 1 };
        // A mode in which the function that meets its contract is not
        // proved shows nothing.
        let originals: Vec<String> = ORIGINALS
            .lines()
            .filter_map(|l| l.strip_prefix("pub fn "))
            .map(|l| format!("originals.{}", l.split('(').next().unwrap()))
            .collect();
        assert!(originals.len() >= 4, "{originals:?}");
        for control in std::iter::once("control".to_string()).chain(originals) {
            if !node(&control).is_some_and(|n| labelled_proved(&n)) {
                h.failures.push(format!("creusot-cli: the function {control}, which meets its contract, is not proved: {stderr}"));
            }
        }
        // The mutants: every one is a canary with a universal statement
        // (its contract is over all arguments).
        // Those that the exclusion list names are no Canary_Goals.
        for (id, function, operator) in &canary_mutants() {
            match node(&format!("mutants.{function}")) {
                Some(n) => {
                    ran.canaries += 1;
                    ran.quantified += 1;
                    if labelled_proved(&n) || legacy_proved(&n) {
                        h.failures.push(format!("creusot-cli: mutant {id} ({function}) is taken for proved: {n}"));
                    }
                }
                None => h.failures.push(format!("creusot-cli: mutant {id} ({function}) did not run: {stderr}")),
            }
            if mutant_witnessed(id, operator) {
                ran.witnesses_proved += 1;
            }
        }
        for c in h.registry.canary.iter().filter(|c| c.kind == "creusot") {
            let function = c.goal.as_deref().unwrap();
            match node(function) {
                Some(n) => {
                    ran.canaries += 1;
                    ran.quantified += usize::from(c.quantified);
                    if labelled_proved(&n) || legacy_proved(&n) {
                        h.failures.push(format!("creusot-cli: canary {} is taken for proved: {n}", c.id));
                    }
                }
                None => h.failures.push(format!("creusot-cli: canary {} did not run: {stderr}", c.id)),
            }
            if dp_canaries::creusot_canaries::witness(&c.id) == Some(true) {
                ran.witnesses_proved += 1;
            }
        }
        h.record("creusot-cli", ran);
    }

    conclude(&mut h, seeds, None);
    assert!(h.failures.is_empty(), "canary failures:\n{}", h.failures.join("\n"));
    fs::remove_dir_all(&t.scratch).unwrap();
}

/// Every listed mode ran, with enough canaries, and no other mode did;
/// with `only`, that mode alone is asked for.
fn conclude(h: &mut Harness, seeds: u64, only: Option<&str>) {
    let mut listed = modes();
    if let Some(only) = only {
        listed.mode.retain(|m| m.name == only);
        assert!(!listed.mode.is_empty(), "modes.toml lists no mode {only}");
    }
    for m in &listed.mode {
        let total = canaries_of(&h.registry, &m.kind);
        match h.ran.get(&m.name) {
            None => h.failures.push(format!("{}: listed in modes.toml, did not run", m.name)),
            Some(ran) => {
                if ran.canaries != total {
                    h.failures.push(format!("{}: {} of {total} canaries ran", m.name, ran.canaries));
                }
                // R7.4 criterion 5: a seeded mode ran with every seed.
                let wanted = if m.seeded { seeds } else { 1 };
                if ran.seeds != wanted {
                    h.failures.push(format!("{}: ran with {} seeds, {wanted} required", m.name, ran.seeds));
                }
                if ran.quantified < m.min_quantified {
                    h.failures.push(format!("{}: {} quantified canaries, {} required", m.name, ran.quantified, m.min_quantified));
                }
                if ran.witnesses_proved < m.min_witnesses_proved {
                    h.failures.push(format!(
                        "{}: {} witnesses proved, {} required",
                        m.name, ran.witnesses_proved, m.min_witnesses_proved
                    ));
                }
            }
        }
    }
    for name in h.ran.keys() {
        if !listed.mode.iter().any(|m| &m.name == name) {
            h.failures.push(format!("{name}: ran, but modes.toml does not list it"));
        }
    }
}
