//! The extended problem of a Lemma_Dependent_Result, its Lemma problems and
//! its certificate (R5.1 criteria 1 to 3, R5.2).
//!
//! Everything here is printed from the Front_End's own certifying print of
//! the Goal and from the texts of the Lemmas that it read by identifier:
//! no name, instance or formula of a Worker, the Coordinator or the
//! Lemma_Pool is used (R5.1 criterion 3). A Lemma is written in the
//! symbols that this print declares under the Lemma's Canonical_Names.
//!
//! A Canonical_Name is a hash over the Driver and the pipeline of a print
//! (R4.1), so a Lemma of a Job has names in the certifying print only when
//! the Job ran on the Driver and the pipeline of certification. A Lemma
//! without names here, or one that used such a Lemma, is left out of the
//! extended problem: the proof producer then proves the Goal without it,
//! and the target proof cannot assume it.
//!
//! Nothing here is trusted for a label: what is composed is a certificate
//! only when the pinned checker accepts it against the certifying print.

use std::collections::{BTreeMap, BTreeSet};

use dp_canon::{
    rename::to_source,
    script::{Item, Script, Term as ScriptTerm},
    CanonMap,
};
use dp_cert::{
    compose::{compose, Parts},
    proof::{skeleton, Keys, Proof, Term},
    reference,
};
use dp_core::{
    certification::{lemma_problem, oblig, Assertion, Element, Kind},
    compose_plan::{compose_plan, LemmaProof},
    fragment::Format,
};
use dp_formats::{hash::Hash, limits, provenance::LemmaMessage};

/// A Lemma of the import closure that is written in the symbols of the
/// certifying print.
#[derive(Clone, Debug)]
struct Written {
    id: Hash,
    /// The text as it is asserted.
    text: String,
    /// The text in the form in which a proof writes it; `None` if this
    /// program does not bring it to that form.
    form: Option<Term>,
    /// The Dependency_Set: indexes of Assertions of the print.
    deps: Vec<u64>,
    /// The used Lemmas, each written too.
    used: Vec<Hash>,
}

/// The extended problem of one Result.
#[derive(Clone, Debug)]
pub struct Extended {
    /// The certifying print: `print_local(B)`.
    print: Vec<u8>,
    /// The certifying print with the Lemmas of the import list asserted.
    pub problem: Vec<u8>,
    /// The Lemmas of the import list that are asserted, in its order, and
    /// then what they used.
    lemmas: Vec<Written>,
    /// How many of `lemmas` are of the import list.
    imported: usize,
    /// The Lemmas of the import list that are not in the problem, with the
    /// reason.
    pub left_out: Vec<(Hash, String)>,
    /// The Provenance_Record of every Lemma of the import closure, by
    /// identifier (R3.2 criterion 10).
    pub records: Vec<(Hash, Vec<u8>)>,
}

/// What `compose_plan` reads of an extended problem.
struct Model {
    keys: Keys,
    local: Vec<Assertion>,
    pool: Vec<Element>,
    imports: Vec<u64>,
    /// The names that the print declares, as far as an element names
    /// them: its Assertions.
    declared: Vec<u64>,
}

fn is_command(item: &Item, name: &str) -> bool {
    matches!(item, Item::Command(term) if term.as_list().and_then(|l| l.first()).and_then(ScriptTerm::as_atom) == Some(name))
}

/// The script with the Assertions that `keep` takes, and with `more`
/// asserted after them: before the first command that asks for an answer,
/// or at the end. Each of `more` is the print of a term.
fn with_assertions(script: &Script, keep: &dyn Fn(usize) -> bool, more: &[String]) -> Vec<u8> {
    let mut out = Vec::new();
    let assert = |out: &mut Vec<u8>| {
        for text in more {
            out.extend_from_slice(format!("(assert {text})\n").as_bytes());
        }
    };
    let mut k = 0;
    let mut placed = false;
    for item in &script.items {
        if is_command(item, "assert") {
            k += 1;
            if !keep(k - 1) {
                continue;
            }
        }
        if !placed && ["check-sat", "check-sat-assuming", "get-proof", "get-model", "exit"].iter().any(|c| is_command(item, c)) {
            placed = true;
            assert(&mut out);
        }
        out.extend_from_slice(&Script { items: vec![item.clone()] }.print());
    }
    if !placed {
        assert(&mut out);
    }
    out
}

impl Extended {
    /// The extended problem of a Result with the import list `imports`,
    /// whose import closure is `closure`, over the certifying print `print`
    /// with its Canonical_Names `canon`.
    pub fn new(print: &[u8], canon: &CanonMap, imports: &[Hash], closure: &BTreeMap<Hash, LemmaMessage>) -> Extended {
        let plain = |why: &str| Extended::plain(print, imports, closure, why);
        let Ok(script) = Script::parse(print, usize::MAX) else {
            return plain("the certifying print is not read");
        };
        let asserted = script.items.iter().filter(|item| is_command(item, "assert")).count();
        if asserted != canon.assertions.len() {
            return plain("the certifying print is not read");
        }
        let records = closure.iter().map(|(id, message)| (*id, message.record.clone())).collect();
        let index: BTreeMap<&str, u64> =
            canon.assertions.iter().enumerate().map(|(k, a)| (a.name.as_str(), k as u64)).collect();
        // Each Lemma of the closure in the symbols of the print, or why not.
        let mut texts: BTreeMap<Hash, Result<Written, String>> = BTreeMap::new();
        for (id, message) in closure {
            let written = (|| {
                let record = message.provenance(limits::PROVENANCE_RECORD).map_err(|_| "its record is not read".to_string())?;
                let term = ScriptTerm::parse(&message.text, limits::LEMMA_TERM).map_err(|_| "its text is not read".to_string())?;
                let term = to_source(canon, &term).map_err(|dropped| {
                    format!("unmapped symbol: the certifying print declares no symbol for {}", dropped.unmapped.join(", "))
                })?;
                // A name of the Dependency_Set that is no Assertion here
                // names nothing in a Lemma problem.
                let deps = record.deps.iter().filter_map(|name| index.get(name.as_str()).copied()).collect();
                Ok(Written { id: *id, text: term.print(), form: None, deps, used: record.used })
            })();
            texts.insert(*id, written);
        }
        // A Lemma whose used Lemma is not written has no Lemma problem.
        loop {
            let lost: Vec<(Hash, Hash)> = texts
                .iter()
                .filter_map(|(id, w)| {
                    let w = w.as_ref().ok()?;
                    let missing = w.used.iter().find(|u| !matches!(texts.get(*u), Some(Ok(_))))?;
                    Some((*id, *missing))
                })
                .collect();
            if lost.is_empty() {
                break;
            }
            for (id, missing) in lost {
                texts.insert(id, Err(format!("its used Lemma {} is not in the problem", missing.to_hex())));
            }
        }
        let mut lemmas: Vec<Written> = Vec::new();
        let mut left_out = Vec::new();
        let mut seen = BTreeSet::new();
        for id in imports {
            if !seen.insert(*id) {
                continue;
            }
            match texts.get(id) {
                Some(Ok(w)) => lemmas.push(w.clone()),
                Some(Err(why)) => left_out.push((*id, why.clone())),
                None => left_out.push((*id, "missing import".to_string())),
            }
        }
        let imported = lemmas.len();
        // What the imports used, which is no import itself: it is not
        // asserted, and it has a Lemma problem.
        let mut next = 0;
        while next < lemmas.len() {
            for id in lemmas[next].used.clone() {
                if seen.insert(id) {
                    if let Some(Ok(w)) = texts.get(&id) {
                        lemmas.push(w.clone());
                    }
                }
            }
            next += 1;
        }
        let asserted_texts: Vec<String> = lemmas.iter().map(|w| w.text.clone()).collect();
        // The forms of the Lemma texts are read as those of the print's
        // own Assertions are: from a problem that asserts them all.
        let all = with_assertions(&script, &|_| true, &asserted_texts);
        match reference::assertions(&all, usize::MAX) {
            Ok(forms) if forms.len() == asserted + lemmas.len() => {
                for (w, form) in lemmas.iter_mut().zip(forms.into_iter().skip(asserted)) {
                    w.form = form;
                }
            }
            _ => return plain("the Lemma texts are not read with the certifying print"),
        }
        let problem = if imported == 0 { print.to_vec() } else { with_assertions(&script, &|_| true, &asserted_texts[..imported]) };
        Extended { print: print.to_vec(), problem, lemmas, imported, left_out, records }
    }

    /// The extended problem without a Lemma, for the reason `why`: the
    /// print itself.
    pub fn plain(print: &[u8], imports: &[Hash], closure: &BTreeMap<Hash, LemmaMessage>, why: &str) -> Extended {
        Extended {
            print: print.to_vec(),
            problem: print.to_vec(),
            lemmas: Vec::new(),
            imported: 0,
            left_out: imports.iter().map(|id| (*id, why.to_string())).collect(),
            records: closure.iter().map(|(id, message)| (*id, message.record.clone())).collect(),
        }
    }

    /// Whether the problem asserts a Lemma: whether it is another problem
    /// than the print.
    pub fn has_lemmas(&self) -> bool {
        self.imported > 0
    }

    fn number(&self, id: &Hash) -> Option<u64> {
        self.lemmas.iter().position(|w| w.id == *id).map(|at| at as u64)
    }

    fn model(&self, limit: usize) -> Result<Model, String> {
        let mut keys = Keys::new();
        let forms = reference::assertions(&self.print, limit).map_err(|e| format!("the print is not read: {e}"))?;
        let local = forms
            .iter()
            .enumerate()
            .filter_map(|(k, form)| form.as_ref().map(|form| Assertion { name: k as u64, text: keys.of(form) }))
            .collect();
        let pool = self
            .lemmas
            .iter()
            .enumerate()
            .map(|(at, w)| Element {
                id: at as u64,
                kind: Kind::Lemma,
                text: match &w.form {
                    Some(form) => keys.of(form),
                    // No formula of a proof has this form.
                    None => keys.of(&Term::atom(format!("|dp unread {at}|"))),
                },
                deps: w.deps.clone(),
                used: w.used.iter().filter_map(|id| self.number(id)).collect(),
                names: Vec::new(),
            })
            .collect();
        let declared = (0..forms.len() as u64).collect();
        Ok(Model { keys, local, pool, imports: (0..self.imported as u64).collect(), declared })
    }

    /// `oblig(r)` for the target proof `target` (P5.1.7): the Lemmas whose
    /// Lemma proofs the certificate needs, in the order in which their
    /// proofs are given to [`Extended::compose`].
    pub fn obligation(&self, target: &[u8], rules: &BTreeSet<String>, limit: usize) -> Result<Vec<Hash>, String> {
        let mut model = self.model(limit)?;
        let (target, proof) = skeleton(Format::Cpc, target, rules, limit, &mut model.keys);
        if proof.is_none() {
            return Err("the target proof is not a proof of the supported fragment".to_string());
        }
        match oblig(&model.imports, &model.pool, &target.open) {
            Ok(ids) => Ok(ids.into_iter().map(|at| self.lemmas[at as usize].id).collect()),
            Err(_) => Err("missing import".to_string()),
        }
    }

    /// The Lemma problem of a Lemma of the obligation (P5.1.9): the
    /// declarations of the print, the Assertions that the Lemma's
    /// Dependency_Set names, its used Lemmas, and its negation.
    pub fn lemma_problem(&self, id: &Hash) -> Option<Vec<u8>> {
        let model = self.model(usize::MAX).ok()?;
        let at = self.number(id)?;
        // Which Assertions and which used Lemmas: by the decision function.
        let problem = lemma_problem(&model.local, &[], &model.pool, at).ok()?;
        let lemma = &self.lemmas[at as usize];
        let form: BTreeMap<u64, u64> = model.local.iter().map(|a| (a.name, a.text)).collect();
        // An Assertion that this program does not bring to the form of a
        // proof is taken by its name.
        let named = |k: usize| match form.get(&(k as u64)) {
            Some(text) => problem.assertions.contains(text),
            None => lemma.deps.contains(&(k as u64)),
        };
        let mut more: Vec<String> = lemma
            .used
            .iter()
            .filter_map(|id| self.number(id))
            .filter(|used| problem.assertions.contains(&model.pool[*used as usize].text))
            .map(|used| self.lemmas[used as usize].text.clone())
            .collect();
        more.push(format!("(not {})", lemma.text));
        let script = Script::parse(&self.print, usize::MAX).ok()?;
        Some(with_assertions(&script, &named, &more))
    }

    /// The certificate of the Result (R5.2): the target proof with the
    /// Lemma proofs of the obligation, each as `obligation` named it.
    /// `Err` is the reason with which the Result is unchecked.
    pub fn compose(
        &self,
        target: &[u8],
        proofs: &[(Hash, Vec<u8>)],
        rules: &BTreeSet<String>,
        limit: usize,
    ) -> Result<Vec<u8>, String> {
        let mut model = self.model(limit)?;
        let (target_skeleton, target) = skeleton(Format::Cpc, target, rules, limit, &mut model.keys);
        let mut given = Vec::new();
        let mut read = Vec::new();
        for (id, text) in proofs {
            let at = self.number(id).ok_or("a Lemma proof of no Lemma of the problem")?;
            let form = self.lemmas[at as usize].form.as_ref().ok_or("a Lemma text is not read")?;
            let negation = model.keys.of(&Term::list([Term::atom("not"), form.clone()]));
            let (skeleton, proof) = skeleton(Format::Cpc, text, rules, limit, &mut model.keys);
            given.push(LemmaProof { lemma: at, negation, proof: skeleton });
            read.push(proof);
        }
        let plan = compose_plan(&target_skeleton, &given, &model.imports, &model.pool, &model.local, &[], &model.declared, 0, 1)
            .map_err(|abort| format!("composition: {abort:?}"))?;
        let target = target.ok_or("composition: the target proof is not read")?;
        let read: Vec<Proof> = read.into_iter().collect::<Option<_>>().ok_or("composition: a Lemma proof is not read")?;
        let lemmas: BTreeMap<u64, Term> = self
            .lemmas
            .iter()
            .enumerate()
            .filter_map(|(at, w)| w.form.clone().map(|form| (at as u64, form)))
            .collect();
        let parts = Parts { plan: &plan, target: &target, proofs: &read, lemmas: &lemmas, hints: &BTreeMap::new() };
        compose(&parts).map(|proof| proof.print()).map_err(|e| e.to_string())
    }
}
