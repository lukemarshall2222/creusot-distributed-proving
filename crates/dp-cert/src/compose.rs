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

use crate::proof::{in_cpc, key, AletheCommand, AletheProof, CpcCommand, CpcProof, CpcStep, Proof, Term};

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

fn not(term: Term) -> Term {
    Term::list([Term::atom("not"), term])
}

/// The names of a format: `@` starts the names of a CPC proof.
struct Names {
    sigil: &'static str,
}

impl Names {
    fn assertion(&self, k: usize) -> String {
        format!("{}a{k}", self.sigil)
    }
    fn lemma(&self, id: u64) -> String {
        format!("{}l{id}", self.sigil)
    }
    fn hint(&self, id: u64) -> String {
        format!("{}h{id}", self.sigil)
    }
    /// The prefix of the step names of one body.
    fn inside(&self, of: &str) -> String {
        format!("{of}.")
    }
    fn target(&self) -> String {
        format!("{}t.", self.sigil)
    }
    /// A step name of a received proof under a prefix.
    fn prefixed(&self, prefix: &str, name: &str) -> String {
        format!("{prefix}{}", name.strip_prefix(self.sigil).unwrap_or(name))
    }
}

/// The Assertions that the certificate assumes, each with its name.
#[derive(Default)]
struct Assertions {
    names: BTreeMap<String, String>,
    order: Vec<(String, Term)>,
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

/// The name that stands for an open assumption in a body.
fn stand_in(
    names: &Names,
    assertions: &mut Assertions,
    earlier: &Earlier<'_>,
    scope: Option<&str>,
    source: Option<&Source>,
    formula: &Term,
) -> Result<String, ComposeError> {
    match source {
        None => Err(ComposeError("a proof has more assumptions than the plan has sources")),
        Some(Source::Local) => Ok(assertions.add(names, formula)),
        Some(Source::Assumed) => Err(ComposeError(NO_LEAF)),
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

fn rename_all(names: &Option<Vec<String>>, map: &BTreeMap<String, String>) -> Option<Vec<String>> {
    names.as_ref().map(|names| names.iter().map(|n| map.get(n).cloned().unwrap_or_else(|| n.clone())).collect())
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
                let new = stand_in(names, assertions, earlier, scope, sources.get(used), formula)?;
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

fn cpc_rule(name: String, conclusion: Option<Term>, rule: &str, premises: Vec<String>, args: Option<Vec<Term>>) -> CpcStep {
    CpcStep { name, conclusion, rule: rule.into(), premises: Some(premises.into_iter().map(Term::Atom).collect()), args }
}

fn compose_cpc(parts: &Parts<'_>, target: &CpcProof, proofs: &[&CpcProof]) -> Result<CpcProof, ComposeError> {
    let names = Names { sigil: "@" };
    let mut assertions = Assertions::default();
    let mut body = Vec::new();
    for (at, step) in parts.plan.steps.iter().enumerate() {
        let earlier = Earlier { plan: parts.plan, upto: at };
        match step.kind {
            Kind::Hint => {
                let hint = parts.hints.get(&step.id).ok_or(ComposeError("the plan has a hint that was not given"))?;
                let from = assertions.add(&names, &in_cpc(&hint.assertion));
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
                let last = cpc_body(&names, proof, &step.sources, &prefix, Some(&scope), &mut assertions, &earlier, &mut body)?;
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
    cpc_body(&names, target, &parts.plan.target, &names.target(), None, &mut assertions, &earlier, &mut body)?;
    let mut out: Vec<CpcCommand> =
        assertions.order.into_iter().map(|(name, formula)| CpcCommand::Assume { name, formula }).collect();
    out.append(&mut body);
    Ok(CpcProof(out))
}

// ---- Alethe -------------------------------------------------------------------------

fn alethe_step(name: String, clause: Vec<Term>, rule: &str, premises: Option<Vec<String>>) -> AletheCommand {
    AletheCommand::Step { name, clause, rule: rule.into(), premises, args: None, discharge: None }
}

/// The body of an Alethe proof without its open assumptions, and the name
/// and the clause of its last step.
fn alethe_body(
    names: &Names,
    proof: &AletheProof,
    sources: &[Source],
    prefix: &str,
    scope: Option<&str>,
    assertions: &mut Assertions,
    earlier: &Earlier<'_>,
    out: &mut Vec<AletheCommand>,
) -> Result<(String, Vec<Term>), ComposeError> {
    let mut map: BTreeMap<String, String> = BTreeMap::new();
    // The steps that end the subproofs that are open.
    let mut ends: Vec<String> = Vec::new();
    let mut used = 0;
    let mut last = None;
    for command in &proof.0 {
        match command {
            AletheCommand::Assume { name, formula } if ends.is_empty() => {
                let new = stand_in(names, assertions, earlier, scope, sources.get(used), formula)?;
                used += 1;
                map.insert(name.clone(), new.clone());
                last = Some((new, vec![formula.clone()]));
            }
            AletheCommand::Assume { name, formula } => {
                let new = names.prefixed(prefix, name);
                map.insert(name.clone(), new.clone());
                out.push(AletheCommand::Assume { name: new, formula: formula.clone() });
            }
            AletheCommand::Anchor { step, args } => {
                ends.push(step.clone());
                out.push(AletheCommand::Anchor { step: names.prefixed(prefix, step), args: args.clone() });
            }
            AletheCommand::Step { name, clause, rule, premises, args, discharge } => {
                if ends.last() == Some(name) {
                    ends.pop();
                }
                let new = names.prefixed(prefix, name);
                out.push(AletheCommand::Step {
                    name: new.clone(),
                    clause: clause.clone(),
                    rule: rule.clone(),
                    premises: rename_all(premises, &map),
                    args: args.clone(),
                    discharge: rename_all(discharge, &map),
                });
                map.insert(name.clone(), new.clone());
                last = Some((new, clause.clone()));
            }
        }
    }
    if used != sources.len() {
        return Err(ComposeError("the plan has more sources than a proof has assumptions"));
    }
    if !ends.is_empty() {
        return Err(ComposeError("a proof with a subproof that does not end"));
    }
    last.ok_or(ComposeError("a proof without a step"))
}

fn compose_alethe(parts: &Parts<'_>, target: &AletheProof, proofs: &[&AletheProof]) -> Result<AletheProof, ComposeError> {
    let names = Names { sigil: "" };
    let mut assertions = Assertions::default();
    let mut body = Vec::new();
    let falsum = || Term::atom("false");
    for (at, step) in parts.plan.steps.iter().enumerate() {
        let earlier = Earlier { plan: parts.plan, upto: at };
        match step.kind {
            Kind::Hint => {
                let hint = parts.hints.get(&step.id).ok_or(ComposeError("the plan has a hint that was not given"))?;
                let from = assertions.add(&names, &hint.assertion);
                let name = names.hint(step.id);
                let prefix = names.inside(&name);
                let (first, second) = (format!("{prefix}i"), format!("{prefix}o"));
                let literals = vec![not(hint.assertion.clone()), hint.instance.clone()];
                let mut or = vec![Term::atom("or")];
                or.extend(literals.clone());
                body.push(AletheCommand::Step {
                    name: first.clone(),
                    clause: vec![Term::List(or)],
                    rule: "forall_inst".into(),
                    premises: None,
                    args: Some(hint.terms.clone()),
                    discharge: None,
                });
                body.push(alethe_step(second.clone(), literals, "or", Some(vec![first])));
                body.push(alethe_step(name, vec![hint.instance.clone()], "resolution", Some(vec![second, from])));
            }
            Kind::Lemma => {
                let text = parts.lemmas.get(&step.id).ok_or(ComposeError("the plan has a Lemma whose text was not given"))?;
                let proof = proofs.get(step.proof).ok_or(ComposeError("the plan names a Lemma proof that was not given"))?;
                let lemma = names.lemma(step.id);
                let prefix = names.inside(&lemma);
                let scope = format!("{prefix}n");
                let closed = format!("{prefix}s");
                body.push(AletheCommand::Anchor { step: closed.clone(), args: None });
                body.push(AletheCommand::Assume { name: scope.clone(), formula: not(text.clone()) });
                let (last, clause) =
                    alethe_body(&names, proof, &step.sources, &prefix, Some(&scope), &mut assertions, &earlier, &mut body)?;
                // The subproof ends in one literal: false, from the empty
                // clause of a refutation.
                if clause != [falsum()] {
                    body.push(alethe_step(format!("{prefix}w"), vec![falsum()], "weakening", Some(vec![last])));
                }
                // (not (not L)) or false; then L, by double negation and
                // the falsity of false.
                body.push(AletheCommand::Step {
                    name: closed.clone(),
                    clause: vec![not(not(text.clone())), falsum()],
                    rule: "subproof".into(),
                    premises: None,
                    args: None,
                    discharge: Some(vec![scope]),
                });
                let (double, no_false) = (format!("{prefix}e"), format!("{prefix}f"));
                body.push(alethe_step(double.clone(), vec![not(not(not(text.clone()))), text.clone()], "not_not", None));
                body.push(alethe_step(no_false.clone(), vec![not(falsum())], "false", None));
                body.push(alethe_step(lemma, vec![text.clone()], "resolution", Some(vec![closed, double, no_false])));
            }
        }
    }
    let earlier = Earlier { plan: parts.plan, upto: parts.plan.steps.len() };
    alethe_body(&names, target, &parts.plan.target, &names.target(), None, &mut assertions, &earlier, &mut body)?;
    let mut out: Vec<AletheCommand> =
        assertions.order.into_iter().map(|(name, formula)| AletheCommand::Assume { name, formula }).collect();
    out.append(&mut body);
    Ok(AletheProof(out))
}

/// The certificate of a plan: one proof in the supported fragment of the
/// plan's format (criterion 15). It is printed from the plan, the received
/// proofs, and the texts that the Front_End has locally; that it proves
/// anything is for the checker to say.
pub fn compose(parts: &Parts<'_>) -> Result<Proof, ComposeError> {
    let mixed = ComposeError("a proof is not in the format of the plan");
    match (parts.plan.format, parts.target) {
        (Format::Cpc, Proof::Cpc(target)) => {
            let proofs: Option<Vec<&CpcProof>> =
                parts.proofs.iter().map(|p| if let Proof::Cpc(p) = p { Some(p) } else { None }).collect();
            compose_cpc(parts, target, &proofs.ok_or(mixed)?).map(Proof::Cpc)
        }
        (Format::Alethe, Proof::Alethe(target)) => {
            let proofs: Option<Vec<&AletheProof>> =
                parts.proofs.iter().map(|p| if let Proof::Alethe(p) = p { Some(p) } else { None }).collect();
            compose_alethe(parts, target, &proofs.ok_or(mixed)?).map(Proof::Alethe)
        }
        _ => Err(mixed),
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
        Format::Alethe => "alethe",
    }
}

impl Composed {
    /// The container of a certificate for the local print `input`
    /// (P5.2.5): nothing of it comes from a received proof but the proof.
    pub fn new(proof: &Proof, input: &[u8], driver: &[u8], pipeline: &[u8]) -> Composed {
        let format = match proof {
            Proof::Cpc(_) => Format::Cpc,
            Proof::Alethe(_) => Format::Alethe,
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
            Some("alethe") => Format::Alethe,
            _ => return Err(Fault::at(format, "composed-certificate: the format is neither cpc nor alethe").located(&value)),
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
