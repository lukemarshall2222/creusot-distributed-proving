//! Differential tests (design: Testing Strategy). The tests are the `[[test]]`
//! targets of this package; this library holds what they share.

pub mod found;

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

/// A small module: two Goals that provers prove, one that is false.
pub const ARITH: &str = r#"module Arith
  use int.Int

  goal Easy: forall x y: int. x + y = y + x

  goal Split: (forall x: int. x * 0 = 0) /\ (forall a b: int. a < b -> a + 1 <= b)

  goal Wrong: forall x: int. x * x > x
end
"#;

/// The tools of the development shell and the Front_End of this build.
pub struct Tools {
    /// why3find with the dispatch patch.
    pub patched: PathBuf,
    /// The text of the Lock_File.
    pub lock: String,
    /// Creusot's directory, with unmodified why3find in `bin`.
    pub home: PathBuf,
    pub frontend: PathBuf,
}

/// The tools, or `None` with a notice when the development shell or the
/// executables are missing; with `DP_REQUIRE_TOOLS` that is a failure.
pub fn tools() -> Option<Tools> {
    let var = |name: &str| std::env::var_os(name).map(PathBuf::from);
    let frontend = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../target/debug/dp-frontend");
    match (var("DP_WHY3FIND"), var("DP_LOCK"), var("DP_CREUSOT_HOME")) {
        (Some(patched), Some(lock), Some(home)) if frontend.exists() => {
            Some(Tools { patched, lock: fs::read_to_string(lock).unwrap(), home, frontend })
        }
        _ => {
            // In CI a skipped test would be a check that checked nothing.
            assert!(
                std::env::var_os("DP_REQUIRE_TOOLS").is_none(),
                "development shell or target/debug/dp-frontend missing"
            );
            eprintln!("development shell or target/debug/dp-frontend missing: test skipped");
            None
        }
    }
}

/// A project directory with `ARITH` as `arith.mlw` and the given provers.
pub fn project(name: &str, provers: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dp-diff-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("arith.mlw"), ARITH).unwrap();
    fs::write(
        dir.join("why3find.json"),
        format!(
            r#"{{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [], "provers": [ {provers} ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [], "profile": [ {{ "prover": "alt-ergo@2.6.4", "size": 17, "time": 0.58 }} ] }}"#
        ),
    )
    .unwrap();
    dir
}

/// A Session in `dir` with the Lock_File text `lock`.
pub fn session(t: &Tools, dir: &Path, lock: &str) -> Output {
    let lock_path = dir.join("lock.toml");
    fs::write(&lock_path, lock).unwrap();
    let out = Command::new(&t.frontend)
        .args(["prove", "-f", "arith.mlw"])
        .current_dir(dir)
        .env("DP_WHY3FIND", &t.patched)
        .env("DP_LOCK", &lock_path)
        .output()
        .unwrap();
    fs::remove_file(lock_path).unwrap();
    out
}

/// Unmodified pinned why3find in `dir`; returns what it printed.
pub fn unmodified(t: &Tools, dir: &Path, args: &[&str]) -> String {
    let path = format!("{}:{}", t.home.join("bin").display(), std::env::var("PATH").unwrap());
    let out = Command::new(t.home.join("bin/why3find")).args(args).current_dir(dir).env("PATH", path).output().unwrap();
    String::from_utf8_lossy(&out.stderr).into_owned() + &String::from_utf8_lossy(&out.stdout)
}

pub fn proof_file(dir: &Path) -> String {
    fs::read_to_string(dir.join("why3find.proofs/arith.json")).unwrap()
}

/// The label of every leaf of the proof file, by its path: `Goal`, or
/// `Goal/0`, `Goal/1` for the children of a tactic. With the label, whether
/// the leaf has the legacy member `prover`.
pub fn leaves(proofs: &str) -> BTreeMap<String, (String, bool)> {
    fn walk(path: String, node: &serde_json::Value, out: &mut BTreeMap<String, (String, bool)>) {
        if let Some(children) = node.get("children").and_then(|c| c.as_array()) {
            for (i, child) in children.iter().enumerate() {
                walk(format!("{path}/{i}"), child, out);
            }
            return;
        }
        let label = node
            .get("dp")
            .and_then(|d| d.as_str())
            .and_then(|d| dp_formats::proofjson::DpEntry::from_member(d, 1 << 20).ok())
            .map_or_else(|| "no label".to_string(), |e| e.label);
        out.insert(path, (label, node.get("prover").is_some()));
    }
    let file: serde_json::Value = serde_json::from_str(proofs).unwrap();
    let mut out = BTreeMap::new();
    for (goal, node) in file["proofs"]["Arith"].as_object().into_iter().flatten() {
        walk(goal.clone(), node, &mut out);
    }
    out
}

/// The Lock_File in which Alt-Ergo is pinned, but not as an Unpatched_Solver.
pub fn demoted_alt_ergo(lock: &str) -> String {
    let start = lock.find("name = \"alt-ergo\"").unwrap();
    let kind = start + lock[start..].find("unpatched-solver").unwrap();
    format!("{}sharing-solver{}", &lock[..kind], &lock[kind + "unpatched-solver".len()..])
}

/// The prover results of the legacy cache layout inside `.why3find`: the
/// names of the files under its directories that are named after a prover.
/// A name is the hash of the task that the prover ran on.
pub fn legacy_cache(dir: &Path) -> Vec<String> {
    fn files(dir: &Path, out: &mut Vec<String>) {
        for entry in fs::read_dir(dir).into_iter().flatten().flatten() {
            if entry.path().is_dir() {
                files(&entry.path(), out);
            } else {
                out.push(entry.file_name().to_string_lossy().into_owned());
            }
        }
    }
    let mut out = Vec::new();
    for prover in fs::read_dir(dir.join(".why3find")).into_iter().flatten().flatten() {
        if prover.file_name().to_string_lossy().contains('@') {
            files(&prover.path(), &mut out);
        }
    }
    out.sort();
    out
}

/// The CI corpus (R6.1 criterion 10): the directory that the entry
/// `ci_corpus` of `tests/diff/corpus.toml` names, and its metadata as the
/// Format_Codec reads them.
pub struct CiCorpus {
    pub dir: PathBuf,
    pub metadata: dp_formats::corpus::Metadata,
}

impl CiCorpus {
    /// The file of a print of an entry.
    pub fn print_file(&self, print: &dp_formats::corpus::Print) -> PathBuf {
        self.dir.join("goals").join(format!("{}{}", print.task_hash.to_hex(), print.extension))
    }

    /// The directory of the source files of a project.
    pub fn sources(&self, project: &str) -> PathBuf {
        self.dir.join("sources").join(project)
    }
}

/// The repository's directory.
pub fn repository() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// The CI corpus of the configuration entry. A corpus that is missing or
/// that the codec refuses is a failure: the tests on it would check
/// nothing.
pub fn ci_corpus() -> CiCorpus {
    let entry: toml::Value =
        toml::from_str(&fs::read_to_string(repository().join("tests/diff/corpus.toml")).unwrap()).unwrap();
    let dir = repository().join(entry["ci_corpus"].as_str().expect("tests/diff/corpus.toml: ci_corpus"));
    let bytes = fs::read(dir.join("metadata.csexp")).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    let metadata = dp_formats::corpus::Metadata::decode(&bytes, dp_formats::limits::CORPUS_METADATA)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    CiCorpus { dir, metadata }
}

/// The pinned Z3 and cvc5 of the development shell.
pub struct Solvers {
    pub z3: PathBuf,
    pub cvc5: PathBuf,
}

/// The pinned solvers, or `None` with a notice outside the development
/// shell; with `DP_REQUIRE_TOOLS` that is a failure.
pub fn solvers() -> Option<Solvers> {
    let home = std::env::var_os("DP_CREUSOT_HOME").map(PathBuf::from);
    match home.map(|home| (home.join("bin/z3"), home.join("bin/cvc5"))) {
        Some((z3, cvc5)) if z3.exists() && cvc5.exists() => Some(Solvers { z3, cvc5 }),
        _ => {
            assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "the pinned solvers are missing");
            eprintln!("the pinned solvers are missing: test skipped");
            None
        }
    }
}

/// What a solver prints for a script, on both streams. `name` is the
/// name of the file that the script is written to.
pub fn solve(program: &Path, arguments: &[&str], script: &[u8], name: &str) -> String {
    let dir = std::env::temp_dir().join(format!("dp-diff-{}-solve", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    // A file of its own for each run: the tests of a program run at once.
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let file = dir.join(format!("{}-{name}", RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    fs::write(&file, script).unwrap();
    let out = Command::new(program).args(arguments).arg(&file).output().expect("the solver starts");
    let _ = fs::remove_file(&file);
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// The Printed_Goals of the CI corpus, by file name.
pub fn corpus_prints() -> Vec<(String, Vec<u8>)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../eval/corpus/ci/goals");
    let mut out: Vec<(String, Vec<u8>)> = fs::read_dir(&dir)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|e| e == "smt2"))
        .map(|path| (path.file_name().unwrap().to_string_lossy().into_owned(), fs::read(&path).unwrap()))
        .collect();
    out.sort();
    out
}
