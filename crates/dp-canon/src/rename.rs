//! Terms between the source names of a Printed_Goal and its
//! Canonical_Names (R4.1 criteria 17 to 19): a Worker renames what a
//! solver exports to Canonical_Names, and what it delivers to a solver
//! back to source names, with the name map of the Job's Printed_Goal.
//!
//! The name map is a bijection, and both directions walk a term the same
//! way, so renaming there and back gives the term (P4.1.17). A symbol
//! that is neither in the name map nor a theory symbol makes the term
//! unusable: it is not renamed at all, and the answer names every such
//! symbol (P4.1.18). Bound variables are left as they are.
//!
//! A name that would be captured by a binder of the term is treated in
//! the same way: `(let ((x 1)) (> dp_f_… x))` must not become
//! `(let ((x 1)) (> x x))` because the source name is `x`.

use std::collections::BTreeSet;

use crate::{
    canon::{CanonFailure, CanonMap, Kind},
    script::Term,
    theory::is_theory,
};

/// Why a term is not renamed.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Dropped {
    /// The symbols without an entry in the name map that are no theory
    /// symbols, in order and each once.
    pub unmapped: Vec<String>,
    /// The names that a binder of the term would capture.
    pub captured: Vec<String>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Direction {
    ToCanon,
    ToSource,
}

struct Walk<'a> {
    map: &'a CanonMap,
    direction: Direction,
    /// The bound variables, innermost last.
    terms: Vec<String>,
    sorts: Vec<String>,
    unmapped: BTreeSet<String>,
    captured: BTreeSet<String>,
}

impl Walk<'_> {
    fn other(&self, name: &str, kind: Kind) -> Option<&str> {
        match self.direction {
            Direction::ToCanon => self.map.names.get(&(name.to_string(), kind)).map(String::as_str),
            Direction::ToSource => self.map.sources.get(name).filter(|(_, k)| *k == kind).map(|(source, _)| source.as_str()),
        }
    }

    fn atom(&mut self, name: &str, kind: Kind) -> Term {
        let bound = if kind == Kind::Sort { &self.sorts } else { &self.terms };
        if bound.iter().any(|b| b == name) {
            return Term::atom(name);
        }
        match self.other(name, kind).map(str::to_string) {
            Some(other) => {
                if bound.contains(&other) {
                    self.captured.insert(other.clone());
                }
                Term::Atom(other)
            }
            None => {
                if !is_theory(name) {
                    self.unmapped.insert(name.to_string());
                }
                Term::atom(name)
            }
        }
    }

    fn sort(&mut self, term: &Term) -> Term {
        match term {
            Term::Atom(a) => self.atom(a, Kind::Sort),
            Term::List(list) if list.first().and_then(Term::as_atom) == Some("_") => term.clone(),
            Term::List(list) => Term::List(list.iter().map(|t| self.sort(t)).collect()),
        }
    }

    fn under(&mut self, body: &Term, bound: Vec<String>) -> Term {
        let before = self.terms.len();
        self.terms.extend(bound);
        let out = self.term(body);
        self.terms.truncate(before);
        out
    }

    fn term(&mut self, term: &Term) -> Term {
        let list = match term {
            Term::Atom(a) => return self.atom(a, Kind::Function),
            Term::List(list) => list,
        };
        let pairs = |t: &Term| -> Option<Vec<(String, Term)>> {
            t.as_list()?.iter().map(|pair| match pair.as_list()? {
                [Term::Atom(name), value] => Some((name.clone(), value.clone())),
                _ => None,
            }).collect()
        };
        match (list.first().and_then(Term::as_atom), list.len()) {
            (Some("forall" | "exists" | "lambda"), 3) => {
                if let Some(binders) = pairs(&list[1]) {
                    let sorted = binders.iter().map(|(name, sort)| Term::list([Term::atom(name.as_str()), self.sort(sort)])).collect();
                    let body = self.under(&list[2], binders.into_iter().map(|(name, _)| name).collect());
                    return Term::List(vec![list[0].clone(), Term::List(sorted), body]);
                }
            }
            (Some("let"), 3) => {
                if let Some(bindings) = pairs(&list[1]) {
                    let values = bindings.iter().map(|(name, value)| Term::list([Term::atom(name.as_str()), self.term(value)])).collect();
                    let body = self.under(&list[2], bindings.into_iter().map(|(name, _)| name).collect());
                    return Term::List(vec![list[0].clone(), Term::List(values), body]);
                }
            }
            (Some("match"), 3) => {
                if let Some(cases) = list[2].as_list().filter(|cases| cases.iter().all(|c| matches!(c.as_list(), Some([_, _])))) {
                    let scrutinee = self.term(&list[1]);
                    let mut out = Vec::new();
                    for case in cases {
                        let [pattern, body] = case.as_list().unwrap_or_default() else { continue };
                        let mut bound = Vec::new();
                        let pattern = match pattern {
                            Term::Atom(a) if self.other(a, Kind::Function).is_some() && !self.terms.contains(a) => self.atom(a, Kind::Function),
                            Term::Atom(a) => {
                                bound.push(a.clone());
                                pattern.clone()
                            }
                            Term::List(parts) => {
                                let mut renamed = Vec::new();
                                for (k, part) in parts.iter().enumerate() {
                                    match part {
                                        Term::Atom(a) if k == 0 => renamed.push(self.atom(a, Kind::Function)),
                                        Term::Atom(a) => {
                                            bound.push(a.clone());
                                            renamed.push(part.clone());
                                        }
                                        Term::List(_) => renamed.push(part.clone()),
                                    }
                                }
                                Term::List(renamed)
                            }
                        };
                        out.push(Term::List(vec![pattern, self.under(body, bound)]));
                    }
                    return Term::List(vec![list[0].clone(), scrutinee, Term::List(out)]);
                }
            }
            (Some("!"), n) if n >= 2 => {
                let mut out = vec![list[0].clone(), self.term(&list[1])];
                let mut at = 2;
                while at < list.len() {
                    out.push(list[at].clone());
                    let key = list[at].as_atom().unwrap_or_default();
                    match (key, list.get(at + 1)) {
                        (":pattern", Some(Term::List(terms))) => {
                            out.push(Term::List(terms.iter().map(|t| self.term(t)).collect()));
                            at += 1;
                        }
                        (":no-pattern", Some(value)) => {
                            out.push(self.term(value));
                            at += 1;
                        }
                        _ => {}
                    }
                    at += 1;
                }
                return Term::List(out);
            }
            (Some("as"), 3) => return Term::List(vec![list[0].clone(), self.term(&list[1]), self.sort(&list[2])]),
            (Some("_"), 3) if list[1].as_atom() == Some("is") => {
                return Term::List(vec![list[0].clone(), list[1].clone(), self.term(&list[2])]);
            }
            (Some("_"), _) => return term.clone(),
            _ => {}
        }
        Term::List(list.iter().map(|t| self.term(t)).collect())
    }
}

fn rename(map: &CanonMap, term: &Term, direction: Direction) -> Result<Term, Dropped> {
    let mut walk = Walk { map, direction, terms: Vec::new(), sorts: Vec::new(), unmapped: BTreeSet::new(), captured: BTreeSet::new() };
    let out = walk.term(term);
    if walk.unmapped.is_empty() && walk.captured.is_empty() {
        Ok(out)
    } else {
        Err(Dropped { unmapped: walk.unmapped.into_iter().collect(), captured: walk.captured.into_iter().collect() })
    }
}

/// The term with every source name replaced by its Canonical_Name (R4.1
/// criterion 17).
pub fn to_canon(map: &CanonMap, term: &Term) -> Result<Term, Dropped> {
    rename(map, term, Direction::ToCanon)
}

/// The term with every Canonical_Name replaced by its source name (R4.1
/// criterion 18).
pub fn to_source(map: &CanonMap, term: &Term) -> Result<Term, Dropped> {
    rename(map, term, Direction::ToSource)
}

/// What becomes of a Lemma, or of the terms of an Instantiation_Hint, at
/// the border between a solver and the Lemma_Pool.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The terms, renamed.
    Renamed(Vec<Term>),
    /// R4.1 criterion 19: the item is dropped, with the symbols to log.
    Dropped(Dropped),
    /// R4.1 criterion 13: the Printed_Goal of the Job has a
    /// canonicalization failure, and nothing leaves or enters the Job.
    Failed,
}

fn all(job: &Result<CanonMap, CanonFailure>, terms: &[Term], direction: Direction) -> Outcome {
    let Ok(map) = job else { return Outcome::Failed };
    let mut out = Vec::new();
    let mut dropped = Dropped::default();
    for term in terms {
        match rename(map, term, direction) {
            Ok(term) => out.push(term),
            Err(more) => {
                dropped.unmapped.extend(more.unmapped);
                dropped.captured.extend(more.captured);
            }
        }
    }
    if dropped == Dropped::default() {
        return Outcome::Renamed(out);
    }
    for list in [&mut dropped.unmapped, &mut dropped.captured] {
        list.sort();
        list.dedup();
    }
    Outcome::Dropped(dropped)
}

/// A Lemma or the terms of an Instantiation_Hint that a solver of the Job
/// exports, for the Lemma_Pool.
pub fn export(job: &Result<CanonMap, CanonFailure>, terms: &[Term]) -> Outcome {
    all(job, terms, Direction::ToCanon)
}

/// A Lemma or the terms of an Instantiation_Hint from the Lemma_Pool, for
/// a solver of the Job.
pub fn deliver(job: &Result<CanonMap, CanonFailure>, terms: &[Term]) -> Outcome {
    all(job, terms, Direction::ToSource)
}
