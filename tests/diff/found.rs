//! What a run of a file left, as the differential tests of a switched
//! feature read it (`dist_vs_local`, `certify_all_on_off`): the labels and
//! the Invalid answers of its proof file, and the answers of its
//! Result_Cache.

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
};

use dp_formats::{
    cache::{Atom, Entry, Origin},
    dispatch::DriverAnswer,
    proofjson::{DpEntry, Place},
    sexp,
};

/// What a run found out about its Goals, by goal path.
#[derive(Default, Debug)]
pub struct Found {
    /// Goals with a proof label, or with an accepted proof in the
    /// Result_Cache, and who ran the solver.
    pub proved: BTreeMap<String, Vec<Place>>,
    /// Goals on which a solver answered Invalid.
    pub refuted: BTreeSet<String>,
    /// Every Goal of the proof file.
    pub labelled: BTreeMap<String, String>,
    /// The Goals of the file itself that are proved: by a prover, or by a
    /// tactic whose children all are.
    pub complete: BTreeSet<String>,
}

impl Found {
    pub fn add(&mut self, other: Found) {
        for (goal, places) in other.proved {
            self.proved.entry(goal).or_default().extend(places);
        }
        self.refuted.extend(other.refuted);
        self.labelled.extend(other.labelled);
        self.complete.extend(other.complete);
    }

    /// Whether a Worker ran the solver of some proof.
    pub fn from_workers(&self) -> usize {
        self.proved.values().filter(|places| places.iter().any(|p| matches!(p, Place::Worker(_)))).count()
    }
}

/// P1.1.3: the Goals with a proof in one run and a counter-model in the
/// other.
pub fn flips(a: &Found, b: &Found) -> Vec<String> {
    let proved = |x: &Found, g: &String| x.proved.contains_key(g) || x.complete.contains(g);
    let one_way = |x: &Found, y: &Found| -> Vec<String> { y.refuted.iter().filter(|g| proved(x, g)).cloned().collect() };
    let mut out = one_way(a, b);
    out.extend(one_way(b, a));
    out
}

/// `Theory.goal`, with the steps of the tactics that lead to the Goal.
pub fn name(theory: &str, goal: &str, steps: &str) -> String {
    if steps.is_empty() { format!("{theory}.{goal}") } else { format!("{theory}.{goal}/{steps}") }
}

/// Reads what the run in `dir` left for its file.
pub fn found(dir: &Path, proof_file: &Path) -> Found {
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
