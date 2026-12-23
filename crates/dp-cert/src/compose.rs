//! Printing a Composed_Certificate from its composition plan (R5.2; design
//! C12, "Printing"), and the container that records what it was composed
//! for.
//!
//! The certificate is one proof of the target's format:
//!
//! 1. every Assertion of the local print that a proof assumes, once, as an
//!    `assume`;
//! 2. the justifications in the order of the plan: for an Instantiation_Hint
//!    its universal-instantiation step, for a Lemma its scoped sub-proof;
//! 3. the target proof.
//!
//! A scoped sub-proof (criterion 20) opens with the assumption of the
//! negated Lemma, has the Lemma proof as its body, and closes with a scope
//! step and a double-negation step, whether or not the body uses the
//! assumption. In the bodies every `assume` is gone: what referred to it
//! refers to the Assertion's `assume`, to the conclusion of an earlier
//! justification, or to the assumption of the scope, as the plan says. The
//! other step names of a body get a prefix of their own, so that the names
//! of two proofs cannot meet.
//!
//! The certificate declares nothing. The checker takes the symbols from the
//! local print, which is its reference, and it is the checker that says
//! whether what is printed here is a proof.
//!
//! Grammar of the container: `docs/formats/composed-certificate.abnf`.

use std::collections::BTreeMap;

use dp_core::{
    certification::Kind,
    compose_plan::{Plan, Source},
    fragment::Format,
};
use dp_formats::{
    hash::{self, Hash},
    sexp::{self, Fault, Sexp},
};

use crate::proof::{in_cpc, key, CpcCommand, CpcProof, CpcStep, Proof, Term};

/// An Instantiation_Hint, as the Front_End recomputed it from the local
/// print (R4.4): the quantified Assertion, the terms, and the instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Instance {
    pub assertion: Term,
    pub terms: Vec<Term>,
    pub instance: Term,
}

/// What a certificate is printed from. Every term is in the symbols of the
/// local print and in the syntax of that print.
pub struct Parts<'a> {
    pub plan: &'a Plan,
    pub target: &'a Proof,
    /// The Lemma proofs, in the order in which `compose_plan` had them.
    pub proofs: &'a [Proof],
    /// The text of each Lemma of the plan, by its identifier.
    pub lemmas: &'a BTreeMap<u64, Term>,
    /// Each Instantiation_Hint of the plan, by its identifier.
    pub hints: &'a BTreeMap<u64, Instance>,
}

/// The plan and the proofs do not fit, or the plan asks for what is not
/// printed yet. No certificate: the Result is unchecked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComposeError(pub &'static str);

impl std::fmt::Display for ComposeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "no certificate was printed: {}", self.0)
    }
}

impl std::error::Error for ComposeError {}

const NO_LEAF: &str = "a Partition_Assumption needs the scope of its leaf";

pub(crate) fn not(term: Term) -> Term {
    Term::list([Term::atom("not"), term])
}

/// The names of a format: `@` starts the names of a CPC proof. `leaf`
/// stands before the names of the justifications and of the target of one
/// leaf Partition (`partition.rs`), so that the names of two leaves cannot
/// meet; it is empty for a Goal_Version that is not partitioned. The
/// Assertions of the local print have one name in every leaf.
pub(crate) struct Names {
    pub(crate) sigil: &'static str,
    pub(crate) leaf: String,
}

impl Names {
    fn assertion(&self, k: usize) -> String {
        format!("{}a{k}", self.sigil)
    }
    fn lemma(&self, id: u64) -> String {
        format!("{}{}l{id}", self.sigil, self.leaf)
    }
    fn hint(&self, id: u64) -> String {
        format!("{}{}h{id}", self.sigil, self.leaf)
    }
    /// The prefix of the step names of one body.
    fn inside(&self, of: &str) -> String {
        format!("{of}.")
    }
    fn target(&self) -> String {
        format!("{}{}t.", self.sigil, self.leaf)
    }
    /// A step name of a received proof under a prefix.
    fn prefixed(&self, prefix: &str, name: &str) -> String {
        format!("{prefix}{}", name.strip_prefix(self.sigil).unwrap_or(name))
    }
}

/// The Assertions that the certificate assumes, each with its name.
#[derive(Default)]
pub(crate) struct Assertions {
    names: BTreeMap<String, String>,
    pub(crate) order: Vec<(String, Term)>,
}

impl Assertions {
    fn add(&mut self, names: &Names, formula: &Term) -> String {
        let next = self.order.len() + 1;
        let name = self.names.entry(key(formula)).or_insert_with(|| names.assertion(next)).clone();
        if self.order.len() < self.names.len() {
            self.order.push((name.clone(), formula.clone()));
        }
        name
    }
}

/// What the plan knows when a body is printed: the conclusions of the
/// justifications that stand before it.
struct Earlier<'a> {
    plan: &'a Plan,
    upto: usize,
}

impl Earlier<'_> {
    fn name(&self, names: &Names, id: u64) -> Result<String, ComposeError> {
        match self.plan.steps[..self.upto].iter().find(|s| s.id == id) {
            Some(step) if step.kind == Kind::Lemma => Ok(names.lemma(id)),
            Some(_) => Ok(names.hint(id)),
            None => Err(ComposeError("an assumption refers to a justification that does not stand before it")),
        }
    }
}

/// The name that stands for an open assumption in a body. `assumed`: the
/// Partition_Assumptions of the leaf scope that the body stands in, by the
/// canonical form of each, with the name of the scope's assumption (R5.2
/// criterion 10); none outside a leaf scope.
fn stand_in(
    names: &Names,
    assertions: &mut Assertions,
    earlier: &Earlier<'_>,
    scope: Option<&str>,
    assumed: &BTreeMap<String, String>,
    source: Option<&Source>,
    formula: &Term,
) -> Result<String, ComposeError> {
    match source {
        None => Err(ComposeError("a proof has more assumptions than the plan has sources")),
        Some(Source::Local) => Ok(assertions.add(names, formula)),
        Some(Source::Assumed) => assumed.get(&key(formula)).cloned().ok_or(ComposeError(NO_LEAF)),
        Some(Source::Earlier(id)) => earlier.name(names, *id),
        Some(Source::Negation) => {
            scope.map(str::to_string).ok_or(ComposeError("the target proof has no scope that discharges a negation"))
        }
    }
}

fn rename_term(term: &Term, map: &BTreeMap<String, String>) -> Term {
    match term {
        Term::Atom(a) => Term::Atom(map.get(a).cloned().unwrap_or_else(|| a.clone())),
        Term::List(items) => Term::List(items.iter().map(|t| rename_term(t, map)).collect()),
    }
}

// ---- CPC --------------------------------------------------------------------------

/// The body of a CPC proof without its `assume` commands, and the name of
/// its last conclusion.
fn cpc_body(
    names: &Names,
    proof: &CpcProof,
    sources: &[Source],
    prefix: &str,
    scope: Option<&str>,
    assumed: &BTreeMap<String, String>,
    assertions: &mut Assertions,
    earlier: &Earlier<'_>,
    out: &mut Vec<CpcCommand>,
) -> Result<String, ComposeError> {
    // What each name of the proof is called in the certificate. A proof may
    // give a name again; a reference is to the last one before it.
    let mut map: BTreeMap<String, String> = BTreeMap::new();
    let mut used = 0;
    let mut last = None;
    for command in &proof.0 {
        let new = match command {
            CpcCommand::Assume { name, formula } => {
                let new = stand_in(names, assertions, earlier, scope, assumed, sources.get(used), formula)?;
                used += 1;
                map.insert(name.clone(), new.clone());
                new
            }
            CpcCommand::AssumePush { name, formula } => {
                let new = names.prefixed(prefix, name);
                map.insert(name.clone(), new.clone());
                out.push(CpcCommand::AssumePush { name: new.clone(), formula: formula.clone() });
                new
            }
            CpcCommand::Step(step) | CpcCommand::StepPop(step) => {
                let new = names.prefixed(prefix, &step.name);
                let renamed = CpcStep {
                    name: new.clone(),
                    conclusion: step.conclusion.clone(),
                    rule: step.rule.clone(),
                    premises: step.premises.as_ref().map(|p| p.iter().map(|t| rename_term(t, &map)).collect()),
                    args: step.args.clone(),
                };
                map.insert(step.name.clone(), new.clone());
                out.push(if matches!(command, CpcCommand::Step(_)) { CpcCommand::Step(renamed) } else { CpcCommand::StepPop(renamed) });
                new
            }
        };
        last = Some(new);
    }
    if used != sources.len() {
        return Err(ComposeError("the plan has more sources than a proof has assumptions"));
    }
    last.ok_or(ComposeError("a proof without a command"))
}

pub(crate) fn cpc_rule(name: String, conclusion: Option<Term>, rule: &str, premises: Vec<String>, args: Option<Vec<Term>>) -> CpcStep {
    CpcStep { name, conclusion, rule: rule.into(), premises: Some(premises.into_iter().map(Term::Atom).collect()), args }
}

/// The justifications of a plan and its target proof, as commands after
/// `body`: what stands between the `assume` commands of a certificate and
/// its end. The Assertions that they assume are added to `assertions`.
/// Gives the name of the last conclusion, which is that of the target
/// proof. `assumed`: as for `stand_in`.
pub(crate) fn cpc_justified(
    names: &Names,
    parts: &Parts<'_>,
    assumed: &BTreeMap<String, String>,
    assertions: &mut Assertions,
    body: &mut Vec<CpcCommand>,
) -> Result<String, ComposeError> {
    let Proof::Cpc(target) = parts.target;
    let proofs: Vec<&CpcProof> = parts.proofs.iter().map(|Proof::Cpc(p)| p).collect();
    for (at, step) in parts.plan.steps.iter().enumerate() {
        let earlier = Earlier { plan: parts.plan, upto: at };
        match step.kind {
            Kind::Hint => {
                let hint = parts.hints.get(&step.id).ok_or(ComposeError("the plan has a hint that was not given"))?;
                let from = assertions.add(names, &in_cpc(&hint.assertion));
                let mut list = vec![Term::atom("@list")];
                list.extend(hint.terms.iter().map(in_cpc));
                body.push(CpcCommand::Step(cpc_rule(
                    names.hint(step.id),
                    Some(in_cpc(&hint.instance)),
                    "instantiate",
                    vec![from],
                    Some(vec![Term::List(list)]),
                )));
            }
            Kind::Lemma => {
                let text = parts.lemmas.get(&step.id).ok_or(ComposeError("the plan has a Lemma whose text was not given"))?;
                let proof = proofs.get(step.proof).ok_or(ComposeError("the plan names a Lemma proof that was not given"))?;
                let lemma = names.lemma(step.id);
                let prefix = names.inside(&lemma);
                let scope = format!("{prefix}n");
                body.push(CpcCommand::AssumePush { name: scope.clone(), formula: not(in_cpc(text)) });
                let last = cpc_body(names, proof, &step.sources, &prefix, Some(&scope), assumed, assertions, &earlier, body)?;
                // (=> (not L) false), then (not (not L)), then L.
                let closed = format!("{prefix}s");
                let double = format!("{prefix}d");
                body.push(CpcCommand::StepPop(cpc_rule(closed.clone(), None, "scope", vec![last], None)));
                body.push(CpcCommand::Step(cpc_rule(double.clone(), None, "process_scope", vec![closed], Some(vec![Term::atom("false")]))));
                body.push(CpcCommand::Step(cpc_rule(lemma, None, "not_not_elim", vec![double], None)));
            }
        }
    }
    let earlier = Earlier { plan: parts.plan, upto: parts.plan.steps.len() };
    cpc_body(names, target, &parts.plan.target, &names.target(), None, assumed, assertions, &earlier, body)
}

fn compose_cpc(parts: &Parts<'_>) -> Result<CpcProof, ComposeError> {
    let names = Names { sigil: "@", leaf: String::new() };
    let mut assertions = Assertions::default();
    let mut body = Vec::new();
    cpc_justified(&names, parts, &BTreeMap::new(), &mut assertions, &mut body)?;
    let mut out: Vec<CpcCommand> =
        assertions.order.into_iter().map(|(name, formula)| CpcCommand::Assume { name, formula }).collect();
    out.append(&mut body);
    Ok(CpcProof(out))
}

/// The certificate of a plan: one proof in the supported fragment of the
/// plan's format (criterion 15). It is printed from the plan, the received
/// proofs, and the texts that the Front_End has locally; that it proves
/// anything is for the checker to say.
pub fn compose(parts: &Parts<'_>) -> Result<Proof, ComposeError> {
    match (parts.plan.format, parts.target) {
        (Format::Cpc, Proof::Cpc(_)) => compose_cpc(parts).map(Proof::Cpc),
    }
}

// ---- The container ------------------------------------------------------------------

/// A Composed_Certificate with its input problem (R5.2 criterion 9): the
/// local print of the Goal byte for byte, what its Task_Hash is of, and
/// the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Composed {
    pub format: Format,
    /// `print_local(B)`.
    pub input: Vec<u8>,
    /// The hashes of the Driver and of the Transformation_Pipeline that
    /// printed it, which the Task_Hash covers with the print.
    pub driver: Vec<u8>,
    pub pipeline: Vec<u8>,
    /// The certificate, in the canonical print of its format.
    pub proof: Vec<u8>,
}

const TAG: &str = "composed-certificate";

fn format_name(format: Format) -> &'static str {
    match format {
        Format::Cpc => "cpc",
    }
}

impl Composed {
    /// The container of a certificate for the local print `input`
    /// (P5.2.5): nothing of it comes from a received proof but the proof.
    pub fn new(proof: &Proof, input: &[u8], driver: &[u8], pipeline: &[u8]) -> Composed {
        let format = match proof {
            Proof::Cpc(_) => Format::Cpc,
        };
        Composed { format, input: input.to_vec(), driver: driver.to_vec(), pipeline: pipeline.to_vec(), proof: proof.print() }
    }

    /// The Task_Hash of the input problem.
    pub fn task_hash(&self) -> Hash {
        hash::task_hash(&self.input, &self.driver, &self.pipeline)
    }

    /// The canonical print: a canonical S-expression.
    pub fn print(&self) -> Vec<u8> {
        sexp::print(&Sexp::list([
            Sexp::atom(TAG),
            Sexp::atom(format_name(self.format)),
            Sexp::atom(self.task_hash().0),
            Sexp::atom(&self.driver),
            Sexp::atom(&self.pipeline),
            Sexp::atom(&self.input),
            Sexp::atom(&self.proof),
        ]))
    }

    /// Reads a container of at most `limit` bytes. Its Task_Hash is that of
    /// its input problem, and its proof is the canonical print of a proof
    /// of its format.
    pub fn parse(bytes: &[u8], limit: usize) -> Result<Composed, Fault> {
        let value = sexp::parse(bytes, limit)?;
        let wrong = |what: &str| Fault::at(&value, format!("composed-certificate: {what}")).located(&value);
        let Some([tag, format, task_hash, driver, pipeline, input, proof]) = value.as_list() else {
            return Err(wrong("not a list of seven items"));
        };
        if tag.as_str() != Some(TAG) {
            return Err(wrong("not a Composed_Certificate"));
        }
        let format = match format.as_str() {
            Some("cpc") => Format::Cpc,
            _ => return Err(Fault::at(format, "composed-certificate: the format is not cpc").located(&value)),
        };
        let atom = |item: &Sexp, what: &str| item.as_atom().map(<[u8]>::to_vec).ok_or_else(|| Fault::at(item, what.to_string()).located(&value));
        let composed = Composed {
            format,
            driver: atom(driver, "composed-certificate: the Driver hash is a list")?,
            pipeline: atom(pipeline, "composed-certificate: the pipeline hash is a list")?,
            input: atom(input, "composed-certificate: the input problem is a list")?,
            proof: atom(proof, "composed-certificate: the proof is a list")?,
        };
        if task_hash.as_atom() != Some(&composed.task_hash().0[..]) {
            return Err(Fault::at(task_hash, "composed-certificate: the Task_Hash is not that of the input problem").located(&value));
        }
        match Proof::parse(format, &composed.proof, limit) {
            Ok(parsed) if parsed.print() == composed.proof => Ok(composed),
            Ok(_) => Err(Fault::at(proof, "composed-certificate: the proof is not in its canonical print").located(&value)),
            Err(e) => Err(Fault::at(proof, format!("composed-certificate: {e}")).located(&value)),
        }
    }
}
