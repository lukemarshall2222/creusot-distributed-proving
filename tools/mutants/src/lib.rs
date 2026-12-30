//! The mutation gate (R7.13, design C20).
//!
//! `cargo mutants` changes the code of the target files one place at a
//! time and runs the tests on each change. A change that no test notices
//! is a surviving mutant. The gate reads cargo-mutants' `outcomes.json`
//! and fails when
//!
//! - a mutant of a target function survived and no exclusion covers it;
//! - a target has no mutant at all in the outcomes (a renamed function, or
//!   a run that did not cover its file);
//! - the share of the targets' mutants that were caught is below the
//!   threshold;
//! - an exclusion matches no surviving mutant or more than one, gives no
//!   reason or names no artifact.
//!
//! An exclusion names its mutant by file, function, mutation text and the
//! text of the mutated line, and by no line number (R7.13, P7.13.6): lines
//! that are added above a function do not change which mutant is meant,
//! and a change of the mutated line itself ends the exclusion, as it
//! should, since the artifact was made for the line as it was.
//!
//! `check_targets` is the static part, run in `ci/traceability`'s job:
//! the functions that the Soundness-critical rows of the Traceability_Table
//! name are targets.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use serde::Deserialize;

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Targets {
    pub packages: Vec<String>,
    pub threshold: f64,
    pub target: Vec<Target>,
    /// The crates that are judged as a whole, by their score.
    #[serde(default, rename = "crate")]
    pub crates: Vec<CrateRule>,
}

/// A crate whose mutants are judged by their number: the share that the
/// tests catch may not fall below the threshold (R7.13 criterion 2).
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CrateRule {
    /// The package; its mutants are those of `crates/<name>/src/`.
    pub name: String,
    /// The packages whose tests must catch them.
    pub tests: Vec<String>,
    /// The least share of its mutants that the tests catch.
    pub threshold: f64,
}

/// The mutants of a crate in a run, by what became of them.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Score {
    pub name: String,
    pub caught: usize,
    pub missed: usize,
    /// Mutants that did not compile; they show nothing.
    pub unviable: usize,
}

impl Score {
    /// The share of the mutants that compiled which the tests caught.
    pub fn share(&self) -> f64 {
        match self.caught + self.missed {
            0 => 0.0,
            judged => self.caught as f64 / judged as f64,
        }
    }
}

/// Judges the crates that have a score threshold: the score of each, and
/// a problem for a crate that the run has no mutant of, whose threshold is
/// no share, or whose score is below its threshold.
pub fn judge_crates(mutants: &[Mutant], targets: &Targets) -> (Vec<Score>, Vec<String>) {
    let mut scores = Vec::new();
    let mut problems = Vec::new();
    for rule in &targets.crates {
        let prefix = format!("crates/{}/src/", rule.name);
        let mut score = Score { name: rule.name.clone(), ..Score::default() };
        for m in mutants.iter().filter(|m| m.file.starts_with(&prefix)) {
            match m.summary.as_str() {
                "CaughtMutant" | "Timeout" => score.caught += 1,
                "MissedMutant" => score.missed += 1,
                _ => score.unviable += 1,
            }
        }
        if !(0.0..=1.0).contains(&rule.threshold) || rule.tests.is_empty() {
            problems.push(format!("crate {}: its threshold is no share, or it names no tests", rule.name));
        }
        if score.caught + score.missed == 0 {
            problems.push(format!("crate {}: the run has no mutant of it", rule.name));
        } else if score.share() < rule.threshold {
            problems.push(format!(
                "crate {}: {} of {} mutants were caught ({:.1} %); the threshold is {:.1} %",
                rule.name,
                score.caught,
                score.caught + score.missed,
                score.share() * 100.0,
                rule.threshold * 100.0
            ));
        }
        scores.push(score);
    }
    (scores, problems)
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Target {
    pub file: String,
    /// Without it: every function of the file that is no logic function.
    pub function: Option<String>,
}

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Exclusions {
    #[serde(default)]
    pub exclusion: Vec<Exclusion>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Exclusion {
    pub file: String,
    /// The function of the mutated place.
    pub function: String,
    /// The mutant's description, as after the position in its name: the
    /// mutation text, which ends with ` in <function>`.
    pub mutant: String,
    /// The mutated line of the source, without the white space around it.
    /// It tells two mutants of one function with the same mutation text
    /// apart, and it is the only line of the function with this text.
    pub code: String,
    pub reason: String,
    pub artifact: String,
    /// An artifact that the gate runs itself: a Kani harness that must
    /// hold for the mutant.
    #[serde(default)]
    pub kani: Option<KaniArtifact>,
}

/// A Kani harness as the equivalence artifact of an excluded mutant
/// (R7.13 criterion 7). The harness states what the function computes;
/// the gate applies the mutant to a copy of the sources and has Kani
/// verify the harness there.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KaniArtifact {
    /// The mutant as a diff, as cargo-mutants writes it: its first line
    /// is `--- <file>`.
    pub diff: String,
    /// The package of the harness.
    pub package: String,
    pub harness: String,
    /// The recorded bound: the unwinding bound of loops, when the harness
    /// needs one.
    #[serde(default)]
    pub unwind: Option<u32>,
}

fn copy_sources(from: &Path, to: &Path) -> std::io::Result<()> {
    fs::create_dir_all(to)?;
    for entry in fs::read_dir(from)? {
        let entry = entry?;
        let name = entry.file_name();
        // Not the build directories, the history or earlier runs.
        if matches!(name.to_str(), Some("target" | ".git" | "mutants.out" | "verif" | ".lake")) {
            continue;
        }
        let (source, target) = (entry.path(), to.join(&name));
        if entry.file_type()?.is_dir() {
            copy_sources(&source, &target)?;
        } else {
            fs::copy(&source, &target)?;
        }
    }
    Ok(())
}

/// Runs the Kani artifact of an exclusion against its mutant: nothing
/// when the harness is verified for the mutated sources, and otherwise
/// why not. The sources at `root` are not changed.
pub fn run_kani(root: &Path, exclusion: &Exclusion, artifact: &KaniArtifact) -> Result<(), String> {
    use std::process::Command;
    let diff = fs::read_to_string(root.join(&artifact.diff)).map_err(|e| format!("{}: {e}", artifact.diff))?;
    let file = diff.lines().next().and_then(|l| l.strip_prefix("--- ")).ok_or(format!("{}: no `--- <file>` line", artifact.diff))?;
    if file != exclusion.file {
        return Err(format!("{}: a diff of {file}, the exclusion is of {}", artifact.diff, exclusion.file));
    }
    static NEXT: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
    let copy = std::env::temp_dir().join(format!(
        "mutants-gate-kani-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, std::sync::atomic::Ordering::SeqCst)
    ));
    let _ = fs::remove_dir_all(&copy);
    let result = (|| {
        copy_sources(root, &copy).map_err(|e| format!("copying the sources: {e}"))?;
        let patched = Command::new("patch")
            .args(["--quiet", file, "-i"])
            .arg(root.join(&artifact.diff).canonicalize().map_err(|e| e.to_string())?)
            .current_dir(&copy)
            .output()
            .map_err(|e| format!("patch: {e}"))?;
        if !patched.status.success() {
            return Err(format!("{} does not apply to {file}", artifact.diff));
        }
        let mut kani = Command::new("cargo");
        kani.args(["kani", "-p", &artifact.package, "--harness", &artifact.harness]).current_dir(&copy);
        if let Some(unwind) = artifact.unwind {
            kani.args(["--default-unwind", &unwind.to_string()]);
        }
        let out = kani.output().map_err(|e| format!("cargo kani: {e}"))?;
        let text = String::from_utf8_lossy(&out.stdout);
        // Verified means: Kani ran this harness, and it alone, and it held.
        if out.status.success() && text.contains("Complete - 1 successfully verified harnesses, 0 failures, 1 total") {
            Ok(())
        } else {
            Err(format!("Kani does not verify the harness {} for the mutant", artifact.harness))
        }
    })();
    let _ = fs::remove_dir_all(&copy);
    result
}

/// Runs every Kani artifact of the exclusions against its mutant; one
/// problem for each that does not hold.
pub fn check_artifacts(root: &Path, exclusions: &Exclusions) -> Vec<String> {
    let mut problems = Vec::new();
    for e in &exclusions.exclusion {
        if let Some(artifact) = &e.kani {
            if let Err(why) = run_kani(root, e, artifact) {
                problems.push(format!("exclusion `{}` at `{}` of {}: {why}", e.mutant, e.code, e.file));
            }
        }
    }
    problems
}

/// The gate on the outcomes of a run: the problems of the targets, of the
/// crates with a score threshold, and of the equivalence artifacts that
/// the gate runs itself.
pub fn gate(root: &Path, mutants: &[Mutant]) -> Result<(Verdict, Vec<Score>, Vec<String>), String> {
    let (targets, exclusions) = read_targets(root)?;
    let mutants = &with_code(root, mutants);
    let mut verdict = judge(mutants, &targets, &exclusions, &logic_of(root, &targets));
    let (scores, crate_problems) = judge_crates(mutants, &targets);
    let mut problems = std::mem::take(&mut verdict.problems);
    problems.extend(crate_problems);
    problems.extend(check_exclusions(root, &exclusions));
    problems.extend(check_artifacts(root, &exclusions));
    Ok((verdict, scores, problems))
}

/// One mutant of a run, as far as the gate reads it.
#[derive(Clone, Debug, PartialEq)]
pub struct Mutant {
    pub file: String,
    pub function: String,
    pub line: u64,
    /// The mutated line of the source, without the white space around it;
    /// empty until the sources are read ([`with_code`]).
    pub code: String,
    /// The name without `file:line:column: `.
    pub description: String,
    /// `CaughtMutant`, `MissedMutant`, `Timeout` or `Unviable`.
    pub summary: String,
}

/// The mutants of an `outcomes.json` of cargo-mutants.
pub fn outcomes(json: &str) -> Result<Vec<Mutant>, String> {
    let value: serde_json::Value = serde_json::from_str(json).map_err(|e| format!("outcomes.json: {e}"))?;
    let list = value["outcomes"].as_array().ok_or("outcomes.json: no outcomes")?;
    let mut out = Vec::new();
    for outcome in list {
        // The baseline run of the unchanged code is no mutant.
        let Some(mutant) = outcome["scenario"].get("Mutant") else { continue };
        let text = |v: &serde_json::Value| v.as_str().map(str::to_string);
        let (Some(file), Some(name), Some(summary)) = (text(&mutant["file"]), text(&mutant["name"]), text(&outcome["summary"]))
        else {
            return Err("outcomes.json: a mutant without file, name or summary".to_string());
        };
        let description = name.splitn(4, ": ").last().unwrap_or(&name).to_string();
        let line = mutant["span"]["start"]["line"].as_u64().unwrap_or(0);
        // `Outcome::rank_u8` and `<impl T for U>::f` are named by their last part.
        let function = text(&mutant["function"]["function_name"]).unwrap_or_default();
        let function = function.rsplit("::").next().unwrap_or_default().to_string();
        out.push(Mutant { file, function, line, code: String::new(), description, summary });
    }
    Ok(out)
}

/// The mutants, each with the line of the source that it changes, read
/// from the sources under `root`: those that the run mutated.
pub fn with_code(root: &Path, mutants: &[Mutant]) -> Vec<Mutant> {
    let mut sources: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    let mut out = mutants.to_vec();
    for m in &mut out {
        let lines = sources.entry(m.file.as_str()).or_insert_with(|| {
            fs::read_to_string(root.join(&m.file)).map(|s| s.lines().map(|l| l.trim().to_string()).collect()).unwrap_or_default()
        });
        m.code = (m.line as usize).checked_sub(1).and_then(|at| lines.get(at)).cloned().unwrap_or_default();
    }
    out
}

/// The name of the function that a line declares.
fn declared(line: &str) -> Option<&str> {
    let mut rest = line.trim_start();
    loop {
        let before = rest;
        for prefix in ["pub(crate) ", "pub(super) ", "pub ", "const ", "unsafe ", "async "] {
            rest = rest.strip_prefix(prefix).unwrap_or(rest);
        }
        if rest == before {
            break;
        }
    }
    let name = rest.strip_prefix("fn ")?;
    Some(&name[..name.find(|c: char| !(c.is_alphanumeric() || c == '_')).unwrap_or(name.len())])
}

/// The lines of the functions of the name in a source, without the white
/// space around each: from each declaration to the next declaration of a
/// function.
fn lines_of<'a>(source: &'a str, function: &str) -> Vec<&'a str> {
    let mut out = Vec::new();
    let mut inside = false;
    for line in source.lines() {
        if let Some(name) = declared(line) {
            inside = name == function;
        }
        if inside {
            out.push(line.trim());
        }
    }
    out
}

/// The static check of the exclusions (P7.13.2, P7.13.6), without a run:
/// each names a function of its file and a mutation of that function, and
/// its line is exactly one line of the function; an artifact that is a
/// diff is there and changes that line.
pub fn check_exclusions(root: &Path, exclusions: &Exclusions) -> Vec<String> {
    let mut problems = Vec::new();
    for e in &exclusions.exclusion {
        let no = |why: String| format!("exclusion `{}` at `{}` of {}: {why}", e.mutant, e.code, e.file);
        if !e.mutant.ends_with(&format!(" in {}", e.function)) {
            problems.push(no(format!("the mutation text is not one of the function `{}`", e.function)));
        }
        let Ok(source) = fs::read_to_string(root.join(&e.file)) else {
            problems.push(no("no such file".to_string()));
            continue;
        };
        let lines = lines_of(&source, &e.function);
        if lines.is_empty() {
            problems.push(no(format!("the file has no function `{}`", e.function)));
            continue;
        }
        match lines.iter().filter(|l| **l == e.code.trim()).count() {
            1 => {}
            0 => problems.push(no(format!("the function `{}` has no such line", e.function))),
            n => problems.push(no(format!("the function `{}` has {n} such lines; the entry names one mutant", e.function))),
        }
        // `replace < with <= in f`: the line has what is replaced.
        if let Some(replaced) = e.mutant.strip_prefix("replace ").and_then(|m| m.split(" with ").next()) {
            if !e.code.contains(replaced) {
                problems.push(no(format!("the line has no `{replaced}` to replace")));
            }
        }
        let first = e.artifact.split([' ', ':']).next().unwrap_or_default();
        if first.ends_with(".diff") {
            match fs::read_to_string(root.join(first)) {
                Err(_) => problems.push(no(format!("its artifact {first} does not exist"))),
                Ok(diff) => {
                    let removed: Vec<&str> =
                        diff.lines().filter(|l| l.starts_with('-') && !l.starts_with("---")).map(|l| l[1..].trim()).collect();
                    if removed != [e.code.trim()] {
                        problems.push(no(format!("its artifact {first} is no change of that line alone")));
                    }
                    if diff.lines().next().and_then(|l| l.strip_prefix("--- ")) != Some(e.file.as_str()) {
                        problems.push(no(format!("its artifact {first} is no diff of the file")));
                    }
                }
            }
        }
    }
    problems
}

/// The names of the logic functions of a Rust source: functions with a
/// `#[logic...]` attribute.
pub fn logic_functions(source: &str) -> BTreeSet<String> {
    let lines: Vec<&str> = source.lines().collect();
    let mut out = BTreeSet::new();
    for (i, line) in lines.iter().enumerate() {
        let trimmed = line.trim_start();
        let Some(rest) = trimmed.strip_prefix("pub fn ").or_else(|| trimmed.strip_prefix("fn ")) else { continue };
        let logic = lines[..i]
            .iter()
            .rev()
            .take_while(|l| {
                let l = l.trim_start();
                l.starts_with('#') || l.starts_with("//") || (!l.is_empty() && !l.contains(['{', '}', ';']))
            })
            .any(|l| l.trim_start().starts_with("#[logic"));
        if logic {
            out.insert(rest.chars().take_while(|c| c.is_alphanumeric() || *c == '_').collect());
        }
    }
    out
}

/// Whether a mutant is one of a target. `logic` maps a file to its logic
/// functions.
fn targeted(m: &Mutant, targets: &Targets, logic: &BTreeMap<String, BTreeSet<String>>) -> bool {
    targets.target.iter().any(|t| {
        t.file == m.file
            && match &t.function {
                Some(f) => f == &m.function,
                None => !logic.get(&m.file).is_some_and(|l| l.contains(&m.function)),
            }
    })
}

/// What a run showed for the targets.
#[derive(Debug, Default, PartialEq)]
pub struct Verdict {
    pub caught: usize,
    pub missed: usize,
    pub excluded: usize,
    pub problems: Vec<String>,
}

/// Judges the mutants of a run.
pub fn judge(
    mutants: &[Mutant],
    targets: &Targets,
    exclusions: &Exclusions,
    logic: &BTreeMap<String, BTreeSet<String>>,
) -> Verdict {
    let mut v = Verdict::default();
    let mut used = vec![0usize; exclusions.exclusion.len()];
    for (i, e) in exclusions.exclusion.iter().enumerate() {
        if e.reason.trim().is_empty() || e.artifact.trim().is_empty() {
            v.problems.push(format!("exclusion {i} ({}): no reason or no artifact", e.mutant));
        }
    }
    for t in &targets.target {
        let any = mutants.iter().any(|m| m.file == t.file && t.function.as_ref().is_none_or(|f| f == &m.function));
        if !any {
            v.problems.push(format!(
                "target {}{}: the run has no mutant of it",
                t.file,
                t.function.as_ref().map_or(String::new(), |f| format!(" `{f}`"))
            ));
        }
    }
    for m in mutants.iter().filter(|m| targeted(m, targets, logic)) {
        match m.summary.as_str() {
            // A mutant that makes the tests hang was noticed.
            "CaughtMutant" | "Timeout" => v.caught += 1,
            "MissedMutant" => {
                // By file, function, mutation text and the text of the
                // line; by no line number (P7.13.6).
                let named = |e: &Exclusion| {
                    e.file == m.file && e.function == m.function && e.mutant == m.description && e.code.trim() == m.code.trim()
                };
                match exclusions.exclusion.iter().position(named) {
                    Some(i) => {
                        used[i] += 1;
                        v.excluded += 1;
                    }
                    None => {
                        v.missed += 1;
                        v.problems.push(format!("{}:{}: the tests do not catch: {}", m.file, m.line, m.description));
                    }
                }
            }
            // A mutant that does not compile shows nothing.
            _ => {}
        }
    }
    for (e, used) in exclusions.exclusion.iter().zip(&used) {
        match *used {
            1 => {}
            0 => v.problems.push(format!("exclusion `{}` at `{}` of {}: no surviving mutant matches it", e.mutant, e.code, e.file)),
            n => v.problems.push(format!("exclusion `{}` at `{}` of {}: {n} surviving mutants match it; an entry names one", e.mutant, e.code, e.file)),
        }
    }
    let judged = v.caught + v.missed;
    if judged > 0 && (v.caught as f64) < targets.threshold * judged as f64 {
        v.problems.push(format!(
            "{} of {judged} mutants of the targets were caught; the threshold is {:.0} %",
            v.caught,
            targets.threshold * 100.0
        ));
    }
    v
}

/// The static check: the files of the targets exist, a named function is
/// in its file, and every function that a Soundness-critical row of the
/// Traceability_Table names, and that the target crates define, is a
/// target.
pub fn check_targets(root: &Path, targets: &Targets) -> Result<Vec<String>, String> {
    let mut problems = Vec::new();
    let mut defined: BTreeMap<String, String> = BTreeMap::new();
    for t in &targets.target {
        let Ok(source) = fs::read_to_string(root.join(&t.file)) else {
            problems.push(format!("target {}: no such file", t.file));
            continue;
        };
        if let Some(f) = &t.function {
            if !source.contains(&format!("fn {f}(")) {
                problems.push(format!("target {} `{f}`: no such function", t.file));
            }
        }
        defined.insert(t.file.clone(), source);
    }
    if !(0.0..=1.0).contains(&targets.threshold) {
        problems.push(format!("threshold {}: not between 0 and 1", targets.threshold));
    }
    #[derive(Deserialize)]
    struct Table {
        row: Vec<Row>,
    }
    #[derive(Deserialize)]
    struct Row {
        req: String,
        class: String,
        functions: Vec<String>,
    }
    let table = fs::read_to_string(root.join("docs/traceability.toml")).map_err(|e| format!("docs/traceability.toml: {e}"))?;
    let table: Table = toml::from_str(&table).map_err(|e| format!("docs/traceability.toml: {e}"))?;
    // Every source file of the target packages: a function of a row that
    // one of them defines must be a target.
    let mut sources: Vec<(String, String)> = Vec::new();
    for package in &targets.packages {
        let dir = format!("crates/{package}/src");
        for entry in fs::read_dir(root.join(&dir)).map_err(|e| format!("{dir}: {e}"))?.flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if let Ok(source) = fs::read_to_string(entry.path()) {
                sources.push((format!("{dir}/{name}"), source));
            }
        }
    }
    for row in table.row.iter().filter(|r| r.class == "Soundness-critical") {
        for f in &row.functions {
            for (file, source) in sources.iter().filter(|(_, s)| s.contains(&format!("pub fn {f}("))) {
                let logic = logic_functions(source);
                let is_target = targets.target.iter().any(|t| {
                    &t.file == file && t.function.as_ref().map_or(!logic.contains(f), |named| named == f)
                });
                if !is_target {
                    problems.push(format!("{}: its function `{f}` ({file}) is no target", row.req));
                }
            }
            // A function that no target package defines and another crate
            // does, by its name or as the module of that name (the
            // canonical check of dp-formats is `canonical_check::check`):
            // its crate is judged as a whole.
            if sources.iter().any(|(_, s)| s.contains(&format!("pub fn {f}("))) {
                continue;
            }
            for (name, file) in elsewhere(root, &targets.packages, f) {
                if !targets.crates.iter().any(|c| c.name == name) {
                    problems.push(format!("{}: its function `{f}` ({file}) is of the crate {name}, which is not judged as a whole", row.req));
                }
            }
        }
    }
    Ok(problems)
}

/// The crates of `crates/`, the target packages aside, that define the
/// public function `f` in a file of their `src/`, or have the module `f`
/// there; each with the file.
fn elsewhere(root: &Path, packages: &[String], f: &str) -> Vec<(String, String)> {
    let mut found = Vec::new();
    let mut crates: Vec<String> = fs::read_dir(root.join("crates"))
        .into_iter()
        .flatten()
        .flatten()
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|name| !packages.contains(name))
        .collect();
    crates.sort();
    for name in crates {
        let dir = format!("crates/{name}/src");
        let mut files: Vec<String> = fs::read_dir(root.join(&dir))
            .into_iter()
            .flatten()
            .flatten()
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        files.sort();
        for file in files {
            let defines = fs::read_to_string(root.join(&dir).join(&file)).is_ok_and(|s| s.contains(&format!("pub fn {f}(")));
            if defines || file == format!("{f}.rs") {
                found.push((name.clone(), format!("{dir}/{file}")));
                break;
            }
        }
    }
    found
}

pub fn read_targets(root: &Path) -> Result<(Targets, Exclusions), String> {
    let read = |name: &str| {
        fs::read_to_string(root.join("tools/mutants").join(name)).map_err(|e| format!("tools/mutants/{name}: {e}"))
    };
    let targets: Targets = toml::from_str(&read("targets.toml")?).map_err(|e| format!("targets.toml: {e}"))?;
    let exclusions: Exclusions = toml::from_str(&read("exclusions.toml")?).map_err(|e| format!("exclusions.toml: {e}"))?;
    Ok((targets, exclusions))
}

/// The logic functions of each target file.
pub fn logic_of(root: &Path, targets: &Targets) -> BTreeMap<String, BTreeSet<String>> {
    targets
        .target
        .iter()
        .filter_map(|t| fs::read_to_string(root.join(&t.file)).ok().map(|s| (t.file.clone(), logic_functions(&s))))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    // Feature: creusot-distributed-proving, Property 37: Every requirement is mechanically verified and the tests catch bugs
    // P-ID: P7.13.1 to P7.13.4 (the gate fails on a surviving mutant of a target, on a stale exclusion and below the threshold)

    fn targets() -> Targets {
        toml::from_str(
            "packages = [\"core\"]\nthreshold = 1.0\n[[target]]\nfile = \"src/verdict.rs\"\n[[target]]\nfile = \"src/frontend.rs\"\nfunction = \"decide\"\n",
        )
        .unwrap()
    }

    fn logic() -> BTreeMap<String, BTreeSet<String>> {
        [("src/verdict.rs".to_string(), ["standalone".to_string()].into())].into()
    }

    fn run(list: &[(&str, &str, &str, &str)]) -> String {
        let outcomes: Vec<String> = std::iter::once(r#"{"scenario":"Baseline","summary":"Success"}"#.to_string())
            .chain(list.iter().map(|(file, function, description, summary)| {
                format!(
                    r#"{{"scenario":{{"Mutant":{{"name":"{file}:10:5: {description}","file":"{file}","function":{{"function_name":"{function}"}},"span":{{"start":{{"line":10,"column":5}}}}}}}},"summary":"{summary}"}}"#
                )
            }))
            .collect();
        format!(r#"{{"outcomes":[{}]}}"#, outcomes.join(","))
    }

    const GOOD: [(&str, &str, &str, &str); 5] = [
        ("src/verdict.rs", "label", "replace == with != in label", "CaughtMutant"),
        ("src/verdict.rs", "label", "replace label -> Label with Default::default()", "Unviable"),
        ("src/verdict.rs", "standalone", "replace standalone -> bool with true", "MissedMutant"),
        ("src/frontend.rs", "decide", "replace && with || in decide", "Timeout"),
        ("src/frontend.rs", "step", "delete match arm in step", "MissedMutant"),
    ];

    #[test]
    fn caught_mutants_logic_functions_and_other_functions_pass() {
        let mutants = outcomes(&run(&GOOD)).unwrap();
        assert_eq!(mutants.len(), 5);
        assert_eq!(mutants[0].description, "replace == with != in label");
        let v = judge(&mutants, &targets(), &Exclusions::default(), &logic());
        // The missed mutants are of a logic function and of a function
        // that is no target.
        assert_eq!(v, Verdict { caught: 2, missed: 0, excluded: 0, problems: vec![] });
    }

    #[test]
    fn a_surviving_mutant_of_a_target_fails_unless_it_is_excluded() {
        const CODE: &str = "if entries[k].goal < goal {";
        let mut list = GOOD.to_vec();
        list.push(("src/verdict.rs", "position", "replace < with <= in position", "MissedMutant"));
        let read = |list: &[(&str, &str, &str, &str)], code: &str| -> Vec<Mutant> {
            let mut mutants = outcomes(&run(list)).unwrap();
            mutants.iter_mut().for_each(|m| m.code = code.to_string());
            mutants
        };
        let mutants = read(&list, CODE);
        let v = judge(&mutants, &targets(), &Exclusions::default(), &logic());
        assert_eq!(v.missed, 1);
        assert!(v.problems.iter().any(|p| p.contains("src/verdict.rs:10: the tests do not catch: replace < with <= in position")), "{v:?}");
        assert!(v.problems.iter().any(|p| p.contains("2 of 3 mutants")), "{v:?}");
        // With an exclusion that names its artifact, it passes.
        let exclusion_of = |function: &str, mutant: &str, code: &str, artifact: &str| Exclusions {
            exclusion: vec![Exclusion {
                file: "src/verdict.rs".into(),
                function: function.into(),
                mutant: mutant.into(),
                code: code.into(),
                reason: "equivalent".into(),
                artifact: artifact.into(),
                kani: None,
            }],
        };
        let exclusion = |artifact: &str| exclusion_of("position", "replace < with <= in position", CODE, artifact);
        let v = judge(&mutants, &targets(), &exclusion("proof X"), &logic());
        assert_eq!((v.missed, v.excluded, v.problems.len()), (0, 1, 0), "{v:?}");
        // P7.13.6: the same mutant at any other line is the same mutant.
        let mut moved = mutants.clone();
        moved.iter_mut().for_each(|m| m.line += 57);
        let v = judge(&moved, &targets(), &exclusion("proof X"), &logic());
        assert_eq!((v.missed, v.excluded, v.problems.len()), (0, 1, 0), "{v:?}");
        // The same change of another line, of another function, or another
        // change of the line, is another mutant.
        for other in [
            exclusion_of("position", "replace < with <= in position", "if entries[k].goal < other {", "proof X"),
            exclusion_of("label", "replace < with <= in position", CODE, "proof X"),
            exclusion_of("position", "replace < with > in position", CODE, "proof X"),
        ] {
            let v = judge(&mutants, &targets(), &other, &logic());
            assert_eq!((v.missed, v.excluded), (1, 0), "{v:?}");
            assert!(v.problems.iter().any(|p| p.contains("no surviving mutant matches it")), "{v:?}");
        }
        // The line as the mutant has it now, when it was changed.
        let v = judge(&read(&list, "if entries[k].goal < goal && ready {"), &targets(), &exclusion("proof X"), &logic());
        assert_eq!((v.missed, v.excluded), (1, 0), "{v:?}");
        // Two surviving mutants that one entry names: the entry is not of
        // one mutant.
        let mut twice = list.clone();
        twice.push(("src/verdict.rs", "position", "replace < with <= in position", "MissedMutant"));
        let v = judge(&read(&twice, CODE), &targets(), &exclusion("proof X"), &logic());
        assert!(v.problems.iter().any(|p| p.contains("2 surviving mutants match it")), "{v:?}");
        // Without an artifact, or when the mutant is caught, the exclusion fails.
        assert!(!judge(&mutants, &targets(), &exclusion(" "), &logic()).problems.is_empty());
        let caught = read(&GOOD, CODE);
        let v = judge(&caught, &targets(), &exclusion("proof X"), &logic());
        assert!(v.problems.iter().any(|p| p.contains("no surviving mutant matches it")), "{v:?}");
    }

    // P-ID: P7.13.2, P7.13.6
    // The exclusions of the repository name lines that are there, and
    // still do when lines are added above their functions.
    #[test]
    fn the_exclusions_of_the_repository_name_their_mutants_by_no_line_number() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let (_, exclusions) = read_targets(&root).unwrap();
        assert!(!exclusions.exclusion.is_empty());
        assert_eq!(check_exclusions(&root, &exclusions), Vec::<String>::new());
        // A copy of the files of the exclusions and of their artifacts,
        // each file with lines in front and a line before each function.
        let copy = std::env::temp_dir().join(format!("mutants-gate-shift-{}", std::process::id()));
        let _ = fs::remove_dir_all(&copy);
        let place = |path: &str, text: &str| {
            fs::create_dir_all(copy.join(path).parent().unwrap()).unwrap();
            fs::write(copy.join(path), text).unwrap();
        };
        for e in &exclusions.exclusion {
            let source = fs::read_to_string(root.join(&e.file)).unwrap();
            let shifted: String = source.lines().map(|l| if declared(l).is_some() { format!("// moved\n{l}\n") } else { format!("{l}\n") }).collect();
            place(&e.file, &format!("// one more line\n// and another\n{shifted}"));
            let diff = e.artifact.split([' ', ':']).next().unwrap();
            place(diff, &fs::read_to_string(root.join(diff)).unwrap());
        }
        assert_eq!(check_exclusions(&copy, &exclusions), Vec::<String>::new());
        // A mutant of the shifted sources is the one that the entry names:
        // its line is another, its text the same.
        for e in &exclusions.exclusion {
            let source = fs::read_to_string(copy.join(&e.file)).unwrap();
            let original = fs::read_to_string(root.join(&e.file)).unwrap();
            let at = |text: &str| text.lines().position(|l| l.trim() == e.code).unwrap() as u64 + 1;
            assert!(at(&source) > at(&original) + 2, "{}", e.code);
            let mutant = Mutant {
                file: e.file.clone(),
                function: e.function.clone(),
                line: at(&source),
                code: String::new(),
                description: e.mutant.clone(),
                summary: "MissedMutant".into(),
            };
            assert_eq!(with_code(&copy, &[mutant])[0].code, e.code);
        }
        // What the check finds: a line that the function does not have, a
        // function that the file does not have, a mutation text of another
        // function, and an artifact that changes another line.
        let changed = |change: fn(&mut Exclusion)| {
            let mut changed = exclusions.clone();
            change(&mut changed.exclusion[0]);
            check_exclusions(&root, &changed).join("\n")
        };
        assert!(changed(|e| e.code.push_str(" // edited")).contains("has no such line"));
        assert!(changed(|e| e.function = "no_such_function".into()).contains("the file has no function"));
        assert!(changed(|e| e.mutant.push_str("_other")).contains("is not one of the function"));
        assert!(changed(|e| e.artifact = e.artifact.replace(".diff", "_missing.diff")).contains("does not exist"));
        let second = exclusions.exclusion[1].artifact.clone();
        let mut swapped = exclusions.clone();
        swapped.exclusion[0].artifact = second;
        assert!(check_exclusions(&root, &swapped).join("\n").contains("is no change of that line alone"));
        fs::remove_dir_all(copy).unwrap();
    }

    #[test]
    fn a_target_without_mutants_and_a_low_score_fail() {
        let only_verdict = outcomes(&run(&GOOD[..3])).unwrap();
        let v = judge(&only_verdict, &targets(), &Exclusions::default(), &logic());
        assert!(v.problems.iter().any(|p| p.contains("target src/frontend.rs `decide`: the run has no mutant")), "{v:?}");
        let mut lenient = targets();
        lenient.threshold = 0.5;
        let mut list = GOOD.to_vec();
        list.push(("src/verdict.rs", "label", "delete ! in label", "MissedMutant"));
        list.push(("src/verdict.rs", "label", "replace && with || in label", "MissedMutant"));
        let v = judge(&outcomes(&run(&list)).unwrap(), &lenient, &Exclusions::default(), &logic());
        // 2 caught of 4: at the threshold; the survivors still fail.
        assert_eq!((v.caught, v.missed), (2, 2));
        assert!(!v.problems.iter().any(|p| p.contains("threshold")), "{v:?}");
        lenient.threshold = 0.75;
        let v = judge(&outcomes(&run(&list)).unwrap(), &lenient, &Exclusions::default(), &logic());
        assert!(v.problems.iter().any(|p| p.contains("2 of 4 mutants")), "{v:?}");
    }

    #[test]
    fn logic_functions_are_found_by_their_attribute() {
        let source = "#[logic(open)]\npub fn spec(x: Int) -> bool {\n    true\n}\n\n/// Doc.\n#[ensures(result == spec(x@))]\npub fn run(x: u64) -> bool {\n    true\n}\n\nimpl T {\n    #[logic]\n    #[ensures(true)]\n    fn lemma() {}\n}\n";
        assert_eq!(logic_functions(source), ["lemma".to_string(), "spec".to_string()].into());
    }

    #[test]
    fn the_targets_of_the_repository_are_consistent() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let (targets, exclusions) = read_targets(&root).unwrap();
        let mut problems = check_targets(&root, &targets).unwrap();
        problems.extend(check_exclusions(&root, &exclusions));
        assert!(problems.is_empty(), "{}", problems.join("\n"));
    }

    // P-ID: P7.13.2 (a crate's score may not fall below its threshold)
    // R7.13 criterion 6 for the row of stage 3 that names a function (plan
    // task 17.10): `accept_result` of R1.3 is a target as a function of
    // `verdict.rs`. Without that file, or with another function of it, it
    // is none, and `ci/traceability`, which runs this check, fails.
    #[test]
    fn accept_result_cannot_leave_the_targets() {
        const FILE: &str = "crates/dp-core/src/verdict.rs";
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let expected = format!("R1.3: its function `accept_result` ({FILE}) is no target");
        let changed = |change: fn(&mut Targets)| {
            let (mut targets, _) = read_targets(&root).unwrap();
            change(&mut targets);
            check_targets(&root, &targets).unwrap()
        };
        assert_eq!(changed(|_| {}), Vec::<String>::new());
        let problems = changed(|t| t.target.retain(|t| t.file != FILE));
        assert!(problems.contains(&expected), "{problems:?}");
        let problems = changed(|t| t.target.iter_mut().find(|t| t.file == FILE).unwrap().function = Some("label".into()));
        assert!(problems.contains(&expected), "{problems:?}");
        // Named by itself it is a target.
        let problems = changed(|t| t.target.iter_mut().find(|t| t.file == FILE).unwrap().function = Some("accept_result".into()));
        assert!(!problems.contains(&expected), "{problems:?}");
    }

    #[test]
    fn a_crate_is_judged_by_the_share_of_its_mutants_that_are_caught() {
        let mutant = |file: &str, summary: &str| Mutant {
            file: file.to_string(),
            function: "f".to_string(),
            line: 1,
            code: String::new(),
            description: "replace f".to_string(),
            summary: summary.to_string(),
        };
        let rules = |threshold: f64| -> Targets {
            toml::from_str(&format!(
                "packages = []\nthreshold = 1.0\ntarget = []\n[[crate]]\nname = \"dp-formats\"\ntests = [\"dp-formats\"]\nthreshold = {threshold}\n"
            ))
            .unwrap()
        };
        // Three caught (a hang counts), one missed, one that does not
        // compile, and a mutant of another crate, which is not counted.
        let run = vec![
            mutant("crates/dp-formats/src/sexp.rs", "CaughtMutant"),
            mutant("crates/dp-formats/src/sexp.rs", "CaughtMutant"),
            mutant("crates/dp-formats/src/cache.rs", "Timeout"),
            mutant("crates/dp-formats/src/cache.rs", "MissedMutant"),
            mutant("crates/dp-formats/src/cache.rs", "Unviable"),
            mutant("crates/dp-formats-more/src/lib.rs", "MissedMutant"),
            mutant("crates/dp-core/src/verdict.rs", "MissedMutant"),
        ];
        let (scores, problems) = judge_crates(&run, &rules(0.75));
        assert_eq!(scores, [Score { name: "dp-formats".into(), caught: 3, missed: 1, unviable: 1 }]);
        assert_eq!(scores[0].share(), 0.75);
        assert_eq!(problems, Vec::<String>::new());
        // Just above the score: the gate fails and says the numbers.
        let (_, problems) = judge_crates(&run, &rules(0.76));
        assert_eq!(problems, ["crate dp-formats: 3 of 4 mutants were caught (75.0 %); the threshold is 76.0 %"]);
        // One more surviving mutant fails a threshold that held.
        let mut worse = run.clone();
        worse.push(mutant("crates/dp-formats/src/hash.rs", "MissedMutant"));
        assert_eq!(judge_crates(&worse, &rules(0.75)).1.len(), 1);
        // A run without a mutant of the crate, or with none that compiled,
        // shows nothing and fails; so does a threshold that is no share.
        assert_eq!(judge_crates(&run[5..], &rules(0.0)).1, ["crate dp-formats: the run has no mutant of it"]);
        assert_eq!(judge_crates(&run[4..5], &rules(0.0)).1, ["crate dp-formats: the run has no mutant of it"]);
        assert!(judge_crates(&run, &rules(1.5)).1.iter().any(|p| p.contains("its threshold is no share")));
        let nameless: Targets =
            toml::from_str("packages = []\nthreshold = 1.0\ntarget = []\n[[crate]]\nname = \"dp-formats\"\ntests = []\nthreshold = 0.5\n").unwrap();
        assert!(judge_crates(&run, &nameless).1.iter().any(|p| p.contains("it names no tests")));
        // No rule, no judgement.
        let none: Targets = toml::from_str("packages = []\nthreshold = 1.0\ntarget = []\n").unwrap();
        assert_eq!(judge_crates(&run, &none), (vec![], vec![]));
    }

    // The crates of the target list exist, and so do the packages whose
    // tests judge them.
    #[test]
    fn the_crates_of_the_target_list_and_their_test_packages_exist() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let (targets, _) = read_targets(&root).unwrap();
        assert!(targets.crates.len() >= 4);
        let manifests: String = ["crates", "tests", "fuzz", "tools"]
            .iter()
            .flat_map(|dir| {
                let mut found = vec![root.join(dir).join("Cargo.toml")];
                found.extend(fs::read_dir(root.join(dir)).into_iter().flatten().flatten().map(|e| e.path().join("Cargo.toml")));
                found
            })
            .filter_map(|path| fs::read_to_string(path).ok())
            .collect();
        for rule in &targets.crates {
            assert!(root.join("crates").join(&rule.name).join("src").is_dir(), "{}", rule.name);
            for package in &rule.tests {
                assert!(manifests.contains(&format!("name = \"{package}\"")), "{package}");
            }
            assert!((0.0..=1.0).contains(&rule.threshold), "{}", rule.name);
        }
    }
}
