// Feature: creusot-distributed-proving, Property 38: The corpus is exact, deterministic and complete
// P-ID: P6.1.1

//! Differential test of the exported Printed_Goals (R6.1 criterion 1):
//! what the Corpus_Exporter exports is what why3find sends to the prover.
//!
//! The oracle is unmodified pinned why3find. Every prover of the project
//! is replaced by a program that keeps a copy of the file that it is given
//! and then runs the real prover on it, so the copies are the bytes of
//! why3find's prover calls. For every entry of the CI corpus and every
//! Driver of the reference Portfolio:
//!
//! - the Front_End of this build, in dispatch mode, prints the Goal with
//!   the Task_Hash that the entry records, and the bytes of that print are
//!   the file of the release;
//! - those bytes are among the bytes that unmodified why3find gave that
//!   prover on the same file;
//! - `H(bytes, driver, pipeline)` is the recorded Task_Hash.
//!
//! Each file is proved once per prover, with that prover alone and
//! without tactics, so that why3find calls the prover on every Goal of the
//! file whatever the other provers would have answered.
//!
//! The first test needs no tools: the CI corpus is a release of the
//! format, and each of its prints hashes to its name.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::Command,
};

use dp_diff::{ci_corpus, tools, Tools};
use dp_formats::{corpus::Entry, hash};

/// The entries of the corpus by their source file.
fn by_file(entries: &[Entry]) -> BTreeMap<(String, String), Vec<&Entry>> {
    let mut out: BTreeMap<_, Vec<&Entry>> = BTreeMap::new();
    for e in entries {
        out.entry((e.project.clone(), e.file.clone())).or_default().push(e);
    }
    out
}

#[test]
fn the_ci_corpus_is_a_release_and_each_print_hashes_to_its_name() {
    let corpus = ci_corpus();
    let entries = &corpus.metadata.entries;
    assert!(!entries.is_empty(), "the CI corpus has no entry");
    // Every Canary_Goal of the release is in the CI corpus; the corpus of
    // this repository has the hand-written ones.
    assert!(entries.iter().any(|e| e.canary.is_some()), "the CI corpus has no Canary_Goal");
    let release = fs::read_to_string(corpus.dir.join("RELEASE")).unwrap();
    assert!(release.trim().len() == 64 && release.trim().bytes().all(|b| b.is_ascii_hexdigit()), "{release:?}");
    let mut named = BTreeSet::new();
    for e in entries {
        for p in &e.prints {
            let file = corpus.print_file(p);
            let bytes = fs::read(&file).unwrap_or_else(|err| panic!("{}: {err}", file.display()));
            assert_eq!(
                hash::task_hash(&bytes, &p.driver, &p.pipeline),
                p.task_hash,
                "{:?}: the print for {} does not hash to its Task_Hash",
                e.key(),
                p.prover
            );
            named.insert(file.file_name().unwrap().to_owned());
        }
        // The sources, for the tests that run Sessions.
        assert!(corpus.sources(&e.project).join(&e.file).is_file(), "{:?}: no source file", e.key());
        assert!(corpus.sources(&e.project).join("why3find.json").is_file(), "{}: no why3find.json", e.project);
    }
    // The corpus holds the prints of its entries and no other file.
    let there: BTreeSet<_> = fs::read_dir(corpus.dir.join("goals")).unwrap().map(|f| f.unwrap().file_name()).collect();
    assert_eq!(there, named);
}

/// The program of `name` on the search path, outside `not_in`.
fn real_program(name: &str, not_in: &Path) -> PathBuf {
    std::env::split_paths(&std::env::var_os("PATH").unwrap())
        .filter(|dir| dir != not_in)
        .map(|dir| dir.join(name))
        .find(|p| p.is_file())
        .unwrap_or_else(|| panic!("{name} is not on the search path"))
}

/// A directory with one program per prover that copies its last argument,
/// the file of the task, to `captures/<prover>-<n>` and runs the prover.
fn capturing_provers(dir: &Path, provers: &[String]) -> PathBuf {
    let bin = dir.join("capture-bin");
    fs::create_dir_all(&bin).unwrap();
    fs::create_dir_all(dir.join("captures")).unwrap();
    for prover in provers {
        let script = format!(
            "#!/bin/sh\nfor a in \"$@\"; do f=$a; done\n[ -f \"$f\" ] && cp \"$f\" '{captures}'/{prover}-$$\nexec '{real}' \"$@\"\n",
            captures = dir.join("captures").display(),
            real = real_program(prover, &bin).display(),
        );
        let path = bin.join(prover);
        fs::write(&path, script).unwrap();
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).unwrap();
    }
    bin
}

/// A project directory with the file and the project's `why3find.json`,
/// in which `provers` are the provers and no tactic is applied.
fn project(corpus: &dp_diff::CiCorpus, name: &str, project: &str, file: &str, provers: &[String]) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("dp-export-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
    fs::copy(corpus.sources(project).join(file), dir.join(file)).unwrap();
    let mut settings: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(corpus.sources(project).join("why3find.json")).unwrap()).unwrap();
    settings["provers"] = serde_json::json!(provers);
    settings["tactics"] = serde_json::json!([]);
    settings["depth"] = serde_json::json!(0);
    settings["fast"] = serde_json::json!(0.1);
    settings["time"] = serde_json::json!(0.2);
    fs::write(dir.join("why3find.json"), settings.to_string()).unwrap();
    dir
}

fn prove(t: &Tools, program: &Path, dir: &Path, file: &str, path: &str, envs: &[(&str, &Path)]) -> String {
    let mut command = Command::new(program);
    command
        .args(["prove", "-f", "--no-autodetect", "--no-autoload", file])
        .current_dir(dir)
        .env("PATH", path)
        .env("DUNE_DIR_LOCATIONS", format!("why3find:lib:{}", t.home.join("share/why3find").display()))
        .env("WHY3CONFIG", t.home.join("creusot_why3.conf"));
    for (name, value) in envs {
        command.env(name, value);
    }
    let out = command.output().unwrap();
    String::from_utf8_lossy(&out.stderr).into_owned() + &String::from_utf8_lossy(&out.stdout)
}

#[test]
fn dispatch_prints_equal_the_bytes_that_unmodified_why3find_sends() {
    let Some(t) = tools() else { return };
    let corpus = ci_corpus();
    let search = std::env::var("PATH").unwrap();
    // The files are proved a few at a time: each run is short, and most of
    // its time is the provers' start.
    let work: Vec<_> = by_file(&corpus.metadata.entries).into_iter().enumerate().collect();
    let files = work.len();
    let queue = std::sync::Mutex::new(work.into_iter());
    let compared = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..4 {
            scope.spawn(|| loop {
                let next = queue.lock().unwrap().next();
                let Some((number, ((source, file), entries))) = next else { break };
                compare_file(&t, &corpus, &search, number, &source, &file, &entries);
                compared.fetch_add(entries.iter().map(|e| e.prints.len()).sum(), std::sync::atomic::Ordering::Relaxed);
            });
        }
    });
    let compared = compared.into_inner();
    eprintln!("export_vs_why3find: {compared} prints of {} entries in {files} files equal why3find's", corpus.metadata.entries.len());
    assert!(compared > 0);
}

/// The comparison for the entries of one file.
fn compare_file(t: &Tools, corpus: &dp_diff::CiCorpus, search: &str, files: usize, source: &str, file: &str, entries: &[&Entry]) {
    {
        let provers: Vec<String> = entries[0].prints.iter().map(|p| p.prover.clone()).collect();

        // This build in dispatch mode: the prints of the file's Goals for
        // every prover, with the index that names them.
        let dir = project(corpus, &format!("dp-{files}"), source, file, &provers);
        let (export, index) = (dir.join("export"), dir.join("index.jsonl"));
        fs::create_dir_all(&export).unwrap();
        let lock = dir.join("lock.toml");
        fs::write(&lock, &t.lock).unwrap();
        let said = prove(
            t,
            &t.frontend,
            &dir,
            file,
            &format!("{}:{search}", t.home.join("bin").display()),
            &[("DP_WHY3FIND", &t.patched), ("DP_LOCK", &lock), ("DP_EXPORT_DIR", &export), ("DP_EXPORT_INDEX", &index)],
        );
        let lines = fs::read_to_string(&index).unwrap_or_else(|e| panic!("{file}: no export index ({e}); {said}"));
        // (goal path, prover) -> (Task_Hash, Goal_Hash, extension)
        let mut printed = BTreeMap::new();
        for line in lines.lines() {
            let v: serde_json::Value = serde_json::from_str(line).unwrap();
            let text = |name: &str| v[name].as_str().unwrap().to_string();
            assert_eq!(v["tasks"], 1, "{file}: {line}");
            let prover = text("prover").split('@').next().unwrap().to_string();
            printed.insert(
                (format!("{}.{}", text("theory"), text("goal")), prover),
                (text("task_hash"), text("goal_hash"), text("extension")),
            );
        }

        // Unmodified why3find, once per prover, with the capturing programs.
        let mut captured: BTreeMap<String, BTreeSet<Vec<u8>>> = BTreeMap::new();
        for prover in &provers {
            let dir = project(corpus, &format!("w3-{files}-{prover}"), source, file, std::slice::from_ref(prover));
            let bin = capturing_provers(&dir, &provers);
            let path = format!("{}:{}:{search}", bin.display(), t.home.join("bin").display());
            let said = prove(t, &t.home.join("bin/why3find"), &dir, file, &path, &[]);
            for capture in fs::read_dir(dir.join("captures")).unwrap() {
                let capture = capture.unwrap();
                let name = capture.file_name().to_string_lossy().into_owned();
                let of = name.rsplit_once('-').unwrap().0.to_string();
                captured.entry(of).or_default().insert(fs::read(capture.path()).unwrap());
            }
            assert!(captured.contains_key(prover), "{file}: why3find called {prover} on nothing; it said: {said}");
            let _ = fs::remove_dir_all(dir);
        }

        for e in entries {
            for p in &e.prints {
                let Some((task_hash, goal_hash, extension)) = printed.get(&(e.path.clone(), p.prover.clone())) else {
                    panic!("{:?}: this build printed nothing for {}", e.key(), p.prover);
                };
                let exported = fs::read(corpus.print_file(p)).unwrap();
                // The print of this build is the one of the release.
                assert_eq!(*task_hash, p.task_hash.to_hex(), "{:?}, {}: another print than the release's", e.key(), p.prover);
                assert_eq!(*goal_hash, e.goal_hash.to_hex(), "{:?}: another Goal_Hash", e.key());
                assert_eq!(*extension, p.extension);
                assert_eq!(fs::read(export.join(format!("{task_hash}{extension}"))).unwrap(), exported);
                // And it is what unmodified why3find sends the prover.
                assert!(
                    captured[&p.prover].contains(&exported),
                    "{:?}: the print for {} is none of the {} files that unmodified why3find gave it",
                    e.key(),
                    p.prover,
                    captured[&p.prover].len()
                );
                assert_eq!(hash::task_hash(&exported, &p.driver, &p.pipeline), p.task_hash);
            }
        }
        let _ = fs::remove_dir_all(dir);
    }
}
