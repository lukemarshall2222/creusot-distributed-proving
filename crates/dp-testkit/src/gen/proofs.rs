//! `arb_proof_skeleton` and what composition is tested with: proof
//! commands, skeletons of received proofs, and whole composition problems
//! (a certification obligation with its target proof and Lemma proofs).
//!
//! A composition problem is mostly one that has a plan. Each of the faults
//! of R5.2 is put in with a small chance: a cycle among the used Lemmas, a
//! target proof with a foreign assumption, a Lemma proof that assumes what
//! its Dependency_Set does not name, one in the other format, one that was
//! not read or has a banned command, an undeclared name, an import without
//! a text, a missing Lemma proof, and a deadline that has passed.

use dp_core::{
    certification::{Assertion, Element, Kind},
    compose_plan::{LemmaProof, Skeleton},
    fragment::{Command, CommandKind, Format},
};
use proptest::prelude::*;

pub const KINDS: [CommandKind; 5] = [
    CommandKind::Assume,
    CommandKind::Step,
    CommandKind::AssumePush,
    CommandKind::StepPop,
    CommandKind::Other,
];

/// Any command.
pub fn arb_command() -> impl Strategy<Value = Command> {
    (prop::sample::select(KINDS.to_vec()), any::<bool>(), any::<bool>(), any::<bool>())
        .prop_map(|(kind, rule_pinned, closed, nested)| Command { kind, rule_pinned, closed, nested })
}

/// The commands of a proof: in the fragment, or with one banned command
/// when `banned`.
fn commands(banned: bool) -> impl Strategy<Value = Vec<Command>> {
    let good: Vec<Command> = vec![
        Command { kind: CommandKind::Assume, rule_pinned: false, closed: true, nested: false },
        Command { kind: CommandKind::AssumePush, rule_pinned: false, closed: true, nested: false },
        Command { kind: CommandKind::AssumePush, rule_pinned: false, closed: true, nested: true },
        Command { kind: CommandKind::Step, rule_pinned: true, closed: false, nested: true },
        Command { kind: CommandKind::StepPop, rule_pinned: true, closed: false, nested: true },
    ];
    let bad = prop_oneof![
        Just(Command { kind: CommandKind::Other, rule_pinned: true, closed: true, nested: false }),
        Just(Command { kind: CommandKind::Step, rule_pinned: false, closed: true, nested: false }),
        // An assumption of a formula that is not closed, and an `assume`
        // inside a scope.
        Just(Command { kind: CommandKind::Assume, rule_pinned: true, closed: false, nested: false }),
        Just(Command { kind: CommandKind::AssumePush, rule_pinned: true, closed: false, nested: false }),
        Just(Command { kind: CommandKind::Assume, rule_pinned: true, closed: true, nested: true }),
    ];
    (prop::collection::vec(prop::sample::select(good), 1..6), bad, any::<prop::sample::Index>()).prop_map(
        move |(mut commands, bad, at)| {
            if banned {
                commands.insert(at.index(commands.len() + 1), bad);
            }
            commands
        },
    )
}

/// The skeleton of a received proof with the given open assumptions:
/// mostly read and in the fragment.
pub fn arb_proof_skeleton(open: Vec<u64>) -> impl Strategy<Value = Skeleton> {
    (prop::bool::weighted(0.99), prop::bool::weighted(0.012)).prop_flat_map(move |(parsed, banned)| {
        let open = open.clone();
        commands(banned).prop_map(move |commands| Skeleton { parsed, format: Format::Cpc, commands, open: open.clone() })
    })
}

/// The arguments of `compose_plan`.
#[derive(Clone, Debug)]
pub struct Composition {
    pub target: Skeleton,
    pub proofs: Vec<LemmaProof>,
    pub imports: Vec<u64>,
    pub pool: Vec<Element>,
    pub local: Vec<Assertion>,
    pub assumed: Vec<Assertion>,
    pub declared: Vec<u64>,
    pub at: u64,
    pub deadline: u64,
}

/// How many identifiers there are.
pub const IDS: u64 = 7;
/// The text of the Lemma or hint `id`, if the generator gives it its own.
pub fn text_of(id: u64) -> u64 {
    100 + id
}
/// The negation of the text of the Lemma `id`.
pub fn negation_of(id: u64) -> u64 {
    200 + id
}
/// A formula that nothing of a Session has.
pub const FOREIGN: u64 = 999;

fn subset(of: Vec<u64>, most: usize) -> impl Strategy<Value = Vec<u64>> {
    let n = of.len();
    prop::collection::vec(any::<prop::sample::Index>(), 0..=most.min(n.max(1))).prop_map(move |picks| {
        let mut out: Vec<u64> = Vec::new();
        if n > 0 {
            for pick in picks {
                let x = of[pick.index(n)];
                if !out.contains(&x) {
                    out.push(x);
                }
            }
        }
        out
    })
}

/// One element of the pool: a Lemma that uses Lemmas and hints of smaller
/// identifiers (and with a small chance any, which can close a cycle), or
/// a hint.
fn element(id: u64) -> impl Strategy<Value = Element> {
    let lower: Vec<u64> = (0..id).collect();
    let all: Vec<u64> = (0..IDS).collect();
    (
        prop::bool::weighted(0.75),
        prop::bool::weighted(0.12),
        subset(lower, 2),
        subset(all, 2),
        subset((0..8).collect(), 3),
        subset((0..8).collect(), 2),
        prop::bool::weighted(0.03),
        prop::bool::weighted(0.05),
    )
        .prop_map(move |(lemma, any, lower, all, deps, mut names, undeclared, shared)| {
            if undeclared {
                names.push(9);
            }
            Element {
                id,
                kind: if lemma { Kind::Lemma } else { Kind::Hint },
                // With a small chance the text of another element.
                text: if shared { text_of(0) } else { text_of(id) },
                deps,
                used: if any { all } else { lower },
                names,
            }
        })
}

/// The Lemma proof of `e`: it assumes Assertions that its Dependency_Set
/// names, texts of what it uses and its own negation, and with a small
/// chance something that it may not assume.
fn lemma_proof(e: Element, local: Vec<Assertion>, assumed: Vec<Assertion>) -> impl Strategy<Value = LemmaProof> {
    let mut allowed: Vec<u64> = local.iter().chain(&assumed).filter(|a| e.deps.contains(&a.name)).map(|a| a.text).collect();
    allowed.extend(e.used.iter().map(|u| text_of(*u)));
    allowed.push(negation_of(e.id));
    let others: Vec<u64> =
        local.iter().chain(&assumed).map(|a| a.text).chain((0..IDS).map(text_of)).chain([FOREIGN]).collect();
    let id = e.id;
    (subset(allowed, 4), prop::bool::weighted(0.08), prop::sample::select(others), prop::bool::weighted(0.03))
        .prop_flat_map(move |(mut open, wrong, other, negation)| {
            if wrong {
                open.push(other);
            }
            // With a small chance the caller has another negation.
            let negation = if negation { negation_of(id) + 50 } else { negation_of(id) };
            arb_proof_skeleton(open).prop_map(move |proof| LemmaProof { lemma: id, negation, proof })
        })
}

/// A composition problem.
pub fn arb_composition() -> impl Strategy<Value = Composition> {
    let local = prop::collection::vec(prop::bool::weighted(0.8), 6)
        .prop_map(|keep| (0..6u64).filter(|n| keep[*n as usize]).map(|name| Assertion { name, text: 10 + name }).collect::<Vec<_>>());
    let assumed = prop::collection::vec(prop::bool::weighted(0.3), 2)
        .prop_map(|keep| (0..2u64).filter(|n| keep[*n as usize]).map(|n| Assertion { name: 6 + n, text: 20 + n }).collect::<Vec<_>>());
    let pool = (0..IDS).map(element).collect::<Vec<_>>();
    (local, assumed, pool, prop::collection::vec(prop::bool::weighted(0.98), IDS as usize), any::<bool>())
        .prop_flat_map(|(local, assumed, pool, present, reversed)| {
            // With a small chance the Front_End has no text for an element.
            let mut pool: Vec<Element> = pool.into_iter().filter(|e| present[e.id as usize]).collect();
            if reversed {
                pool.reverse();
            }
            let proofs: Vec<_> = pool
                .iter()
                .filter(|e| e.kind == Kind::Lemma)
                .map(|e| lemma_proof(e.clone(), local.clone(), assumed.clone()))
                .collect();
            let mut texts: Vec<u64> = local.iter().chain(&assumed).map(|a| a.text).collect();
            texts.extend((0..IDS).map(text_of));
            (
                Just((local, assumed, pool)),
                proofs,
                prop::collection::vec(prop::bool::weighted(0.95), IDS as usize),
                subset((0..IDS).collect(), 4),
                subset(texts, 6),
                prop::bool::weighted(0.04),
                prop::collection::vec(prop::bool::weighted(0.98), 9),
                (0u64..4, prop::bool::weighted(0.96)),
            )
        })
        .prop_flat_map(|((local, assumed, pool), proofs, given, imports, mut open, foreign, declared, (at, in_time))| {
            if foreign {
                open.push(FOREIGN);
            }
            // The target proof assumes only texts of its imports, mostly.
            let open: Vec<u64> =
                open.into_iter().filter(|f| *f < 100 || *f == FOREIGN || imports.contains(&(*f - 100)) || foreign).collect();
            let proofs: Vec<LemmaProof> = proofs.into_iter().filter(|p| given[p.lemma as usize]).collect();
            let declared: Vec<u64> = (0..9u64).filter(|n| declared[*n as usize]).collect();
            arb_proof_skeleton(open).prop_map(move |target| Composition {
                target,
                proofs: proofs.clone(),
                imports: imports.clone(),
                pool: pool.clone(),
                local: local.clone(),
                assumed: assumed.clone(),
                declared: declared.clone(),
                at,
                deadline: if in_time { at + 1 } else { at },
            })
        })
}

// ---- The texts that the Lean reference reads and writes -----------------------

use dp_core::compose_plan::{Abort, Plan, Source};
use dp_formats::sexp::Sexp;

fn number(n: u64) -> Sexp {
    Sexp::atom(n.to_string())
}

fn numbers(list: &[u64]) -> Sexp {
    Sexp::list(list.iter().map(|n| number(*n)))
}

fn skeleton_request(s: &Skeleton) -> Sexp {
    let kind = |k: CommandKind| match k {
        CommandKind::Assume => "assume",
        CommandKind::Step => "step",
        CommandKind::AssumePush => "assume-push",
        CommandKind::StepPop => "step-pop",
        CommandKind::Other => "other",
    };
    Sexp::list([
        number(u64::from(s.parsed)),
        Sexp::atom(format_name(s.format)),
        Sexp::list(s.commands.iter().map(|c| Sexp::list([
            Sexp::atom(kind(c.kind)),
            number(u64::from(c.rule_pinned)),
            number(u64::from(c.closed)),
            number(u64::from(c.nested)),
        ]))),
        numbers(&s.open),
    ])
}

pub fn format_name(format: Format) -> &'static str {
    match format {
        Format::Cpc => "cpc",
    }
}

/// The request `compose-plan` of `dp-lean-ref` for a composition problem.
pub fn compose_request(c: &Composition) -> Sexp {
    let assertions = |list: &[Assertion]| Sexp::list(list.iter().map(|a| Sexp::list([number(a.name), number(a.text)])));
    Sexp::list([
        Sexp::atom("compose-plan"),
        skeleton_request(&c.target),
        Sexp::list(c.proofs.iter().map(|p| Sexp::list([number(p.lemma), number(p.negation), skeleton_request(&p.proof)]))),
        numbers(&c.imports),
        Sexp::list(c.pool.iter().map(|e| {
            Sexp::list([
                number(e.id),
                Sexp::atom(if e.kind == Kind::Lemma { "lemma" } else { "hint" }),
                number(e.text),
                numbers(&e.deps),
                numbers(&e.used),
                numbers(&e.names),
            ])
        })),
        assertions(&c.local),
        assertions(&c.assumed),
        numbers(&c.declared),
        number(c.at),
        number(c.deadline),
    ])
}

/// The name of an abort reason, as the proof file and the log have it.
pub fn abort_name(a: Abort) -> String {
    match a {
        Abort::MalformedProof => "malformed-proof".into(),
        Abort::BannedCommand => "banned-command".into(),
        Abort::FormatMismatch => "format-mismatch".into(),
        Abort::MissingImport(id) => format!("missing-import {id}"),
        Abort::TargetMismatch => "target-mismatch".into(),
        Abort::UnmappedSymbol => "unmapped-symbol".into(),
        Abort::DependencyCycle => "dependency-cycle".into(),
        Abort::MissingProof(id) => format!("missing-proof {id}"),
        Abort::LemmaMismatch => "lemma-mismatch".into(),
        Abort::ProvenanceMismatch => "provenance-mismatch".into(),
        Abort::CompositionTimeout => "composition-timeout".into(),
        Abort::IncompleteCover => "incomplete-cover".into(),
    }
}

/// A plan, or the reason for which there is none, as the text in which
/// `dp-lean-ref` answers.
pub fn plan_text(result: &Result<Plan, Abort>) -> String {
    let sources = |list: &[Source]| {
        let names: Vec<String> = list
            .iter()
            .map(|s| match s {
                Source::Local => "l".to_string(),
                Source::Assumed => "a".to_string(),
                Source::Earlier(id) => format!("e{id}"),
                Source::Negation => "n".to_string(),
            })
            .collect();
        names.join(",")
    };
    match result {
        Err(a) => format!("abort {}", abort_name(*a)),
        Ok(plan) => {
            let steps: Vec<String> = plan
                .steps
                .iter()
                .map(|s| format!("{}:{}:{}:{}", s.id, if s.kind == Kind::Lemma { "L" } else { "H" }, s.proof, sources(&s.sources)))
                .collect();
            format!("plan {} [{}] [{}]", format_name(plan.format), steps.join(";"), sources(&plan.target))
        }
    }
}

impl Composition {
    /// What `compose_plan` says to it.
    pub fn plan(&self) -> Result<Plan, Abort> {
        dp_core::compose_plan::compose_plan(
            &self.target,
            &self.proofs,
            &self.imports,
            &self.pool,
            &self.local,
            &self.assumed,
            &self.declared,
            self.at,
            self.deadline,
        )
    }
}

/// `count` composition problems, the same on every run.
pub fn compositions(count: usize) -> Vec<Composition> {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let strategy = arb_composition();
    (0..count).map(|_| strategy.new_tree(&mut runner).expect("a composition problem").current()).collect()
}
