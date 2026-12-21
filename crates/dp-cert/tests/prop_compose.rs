// Feature: creusot-distributed-proving, Property 24: Composed certificates follow the plan and derive false from B's Assertions
// P-ID: P5.2.2, P5.2.3, P5.2.4, P5.2.5, P5.2.6, P5.2.11, P5.2.12, P5.2.13, P5.2.14

//! The composition plan and the certificate that is printed from it, over
//! generated certification obligations: used-Lemma graphs with and without
//! cycles, used Instantiation_Hints (whose own used Lemmas add no edge),
//! Lemma proofs that assume what their Dependency_Set does not name or
//! what nothing has, target proofs with foreign assumptions, proofs in the
//! other format, unread and with a banned command, Lemma refutations that
//! do not use the negated Lemma, undeclared names, and a deadline that has
//! come.
//!
//! `compose_plan` is compared with a restatement of R5.2 that is written
//! without it (`dp_testkit::compose_spec`): the same reason, or a plan in the same order whose
//! every source is one that the requirement allows. The certificate of a
//! plan is then printed from proofs that have the assumptions of the
//! skeletons, and read as a checker would read it: what it assumes, in
//! which order its justifications stand, how each sub-proof is closed, and
//! that no step refers to a name that was not given before it.
//!
//! That a printed certificate is a proof is not tested here. The pinned
//! checker says that, in `tests/certs/compose/`.

use std::collections::{BTreeMap, BTreeSet};

use dp_cert::{
    compose::{compose, ComposeError, Composed, Instance, Parts},
    fragment::commands,
    proof::{key, matches, parse_term, AletheCommand, AletheProof, CpcCommand, CpcProof, Proof, Term},
};
use dp_core::{
    certification::{Element, Kind},
    compose_plan::{Abort, Plan, Source},
    fragment::{fragment_ok, CommandKind, Format},
    labels::Outcome,
    verdict::{label_from_checker_output, CheckFacts, Label},
};
use dp_formats::hash;
use dp_testkit::{
    compose_spec::{check_plan, reason, required, resolve},
    gen::proofs::{arb_composition, compositions, Composition},
};
use proptest::prelude::*;

// ---- Proofs for the skeletons ---------------------------------------------------

fn term(text: &str) -> Term {
    parse_term(text.as_bytes(), 1 << 16).unwrap()
}

/// The formula that a number of the generator stands for, in the syntax of
/// the print of a Goal: the negation of a Lemma text is its negation, and
/// an Assertion with a quantifier is among them.
fn formula(n: u64) -> Term {
    match n {
        200..=299 => Term::list([Term::atom("not"), formula(n - 100)]),
        10 => term("(forall ((z Int)) (p z))"),
        _ => term(&format!("(p {n})")),
    }
}

const RULES: [&str; 6] = ["refl", "contra", "scope", "process_scope", "not_not_elim", "instantiate"];
const ALETHE_RULES: [&str; 8] = ["refl", "th_resolution", "subproof", "weakening", "not_not", "false", "resolution", "forall_inst"];

/// A CPC proof with the given assumptions. Its step names are those of
/// every other proof made here, one of them is given twice, and it has a
/// scope of its own.
fn cpc_proof(open: &[u64]) -> CpcProof {
    let mut text = String::new();
    for (j, f) in open.iter().enumerate() {
        text.push_str(&format!("(assume @p{j} {})\n", dp_cert::proof::in_cpc(&formula(*f))));
    }
    let premises: Vec<String> = (0..open.len()).map(|j| format!("@p{j}")).collect();
    text.push_str("(step @s1 :rule refl :args (x))\n(assume-push @s2 (q 0))\n(step @s1 false :rule contra :premises (@s2 @s1))\n");
    text.push_str("(step-pop @s3 :rule scope :premises (@s1))\n");
    text.push_str(&format!("(step @s4 false :rule contra :premises ({}))\n", [premises, vec!["@s3".into()]].concat().join(" ")));
    CpcProof::parse(text.as_bytes(), 1 << 16).unwrap()
}

fn alethe_proof(open: &[u64]) -> AletheProof {
    let mut text = String::new();
    for (j, f) in open.iter().enumerate() {
        text.push_str(&format!("(assume a{j} {})\n", formula(*f)));
    }
    let premises: Vec<String> = (0..open.len()).map(|j| format!("a{j}")).collect();
    text.push_str("(anchor :step t2)\n(assume t1 (q 0))\n(step t2 (cl (not (q 0)) (q 0)) :rule subproof :discharge (t1))\n");
    text.push_str(&format!("(step t3 (cl) :rule th_resolution :premises ({}))\n", [premises, vec!["t2".into()]].concat().join(" ")));
    AletheProof::parse(text.as_bytes(), 1 << 16).unwrap()
}

/// The proofs, texts and hints of a composition problem.
struct Material {
    target: Proof,
    proofs: Vec<Proof>,
    lemmas: BTreeMap<u64, Term>,
    hints: BTreeMap<u64, Instance>,
}

fn material(c: &Composition, format: Format) -> Material {
    let proof = |open: &[u64]| match format {
        Format::Cpc => Proof::Cpc(cpc_proof(open)),
        Format::Alethe => Proof::Alethe(alethe_proof(open)),
    };
    let of = |kind: Kind| c.pool.iter().filter(move |e| e.kind == kind);
    Material {
        target: proof(&c.target.open),
        proofs: c.proofs.iter().map(|p| proof(&p.proof.open)).collect(),
        lemmas: of(Kind::Lemma).map(|e| (e.id, formula(e.text))).collect(),
        hints: of(Kind::Hint)
            .map(|e| (e.id, Instance { assertion: formula(10), terms: vec![term(&e.text.to_string())], instance: formula(e.text) }))
            .collect(),
    }
}

fn printed(plan: &Plan, m: &Material) -> Result<Proof, ComposeError> {
    compose(&Parts { plan, target: &m.target, proofs: &m.proofs, lemmas: &m.lemmas, hints: &m.hints })
}

/// The names that the premises of a step refer to.
fn atoms(terms: &Option<Vec<Term>>) -> Vec<String> {
    terms.iter().flatten().filter_map(|t| t.as_atom().map(str::to_string)).collect()
}

/// A CPC certificate, read as its checker reads it (P5.2.2, P5.2.4,
/// P5.2.11, P5.2.12).
fn check_cpc(c: &Composition, plan: &Plan, certificate: &CpcProof) -> Result<(), TestCaseError> {
    let text = certificate.print();
    prop_assert!(certificate.well_formed());
    prop_assert_eq!(&CpcProof::parse(&text, 1 << 20).unwrap(), certificate);
    // In the fragment, and so without a declaration.
    let rules: BTreeSet<String> = RULES.iter().map(|r| r.to_string()).collect();
    let read = commands(&text, &rules).expect("a certificate is a sequence of commands");
    prop_assert!(fragment_ok(Format::Cpc, &read));
    // Its assumptions come first, each once, and each is an Assertion of
    // the local print.
    let assertions: BTreeSet<String> =
        c.local.iter().map(|a| key(&formula(a.text))).chain([key(&formula(10))]).collect();
    let assumed: Vec<&Term> = certificate.assumed();
    let head = certificate.0.iter().take_while(|k| matches!(k, CpcCommand::Assume { .. })).count();
    prop_assert_eq!(head, assumed.len());
    let keys: BTreeSet<String> = assumed.iter().map(|f| key(f)).collect();
    prop_assert_eq!(keys.len(), assumed.len());
    prop_assert!(keys.is_subset(&assertions), "{keys:?}");
    // No step refers to a name that was not given before it.
    let mut given: BTreeSet<&str> = BTreeSet::new();
    let mut at: BTreeMap<&str, usize> = BTreeMap::new();
    for (i, command) in certificate.0.iter().enumerate() {
        if let CpcCommand::Step(step) | CpcCommand::StepPop(step) = command {
            for premise in atoms(&step.premises) {
                prop_assert!(given.contains(premise.as_str()), "{premise} at command {i}");
            }
        }
        given.insert(command.name());
        at.insert(command.name(), i);
    }
    // The justifications stand in the order of the plan, and each Lemma
    // is closed by its scope and a double negation, whatever its proof
    // assumes.
    let mut before = head;
    for step in &plan.steps {
        match step.kind {
            Kind::Hint => {
                let i = at[format!("@h{}", step.id).as_str()];
                prop_assert!(i >= before);
                let CpcCommand::Step(s) = &certificate.0[i] else { panic!("a hint is a step") };
                prop_assert_eq!(s.rule.as_str(), "instantiate");
                let from = atoms(&s.premises);
                let CpcCommand::Assume { formula: quantified, .. } = &certificate.0[at[from[0].as_str()]] else {
                    panic!("an instantiation is of an Assertion")
                };
                prop_assert_eq!(key(quantified), key(&formula(10)));
                before = i + 1;
            }
            Kind::Lemma => {
                let name = format!("@l{}", step.id);
                let end = at[name.as_str()];
                let start = at[format!("{name}.n").as_str()];
                prop_assert!(start >= before && end > start + 2);
                let CpcCommand::AssumePush { formula: negated, .. } = &certificate.0[start] else { panic!("a scope opens") };
                let lemma = resolve(c, step.id).unwrap();
                prop_assert_eq!(key(negated), key(&formula(lemma.text + 100)));
                let rule = |i: usize| match &certificate.0[i] {
                    CpcCommand::Step(s) => ("step", s.rule.clone(), atoms(&s.premises)),
                    CpcCommand::StepPop(s) => ("step-pop", s.rule.clone(), atoms(&s.premises)),
                    _ => ("", String::new(), vec![]),
                };
                prop_assert_eq!(rule(end - 2), ("step-pop", "scope".to_string(), vec![certificate.0[end - 3].name().to_string()]));
                prop_assert_eq!(rule(end - 1), ("step", "process_scope".to_string(), vec![format!("{name}.s")]));
                prop_assert_eq!(rule(end), ("step", "not_not_elim".to_string(), vec![format!("{name}.d")]));
                // The body is the Lemma proof without its assumptions.
                let Proof::Cpc(received) = Proof::Cpc(cpc_proof(&c.proofs[step.proof].proof.open)) else { unreachable!() };
                prop_assert_eq!(end - 3 - start, received.0.len() - received.assumed().len());
                before = end + 1;
            }
        }
    }
    // The target proof is the rest, and ends the certificate.
    let Some(CpcCommand::Step(last)) = certificate.0.last() else { panic!("a certificate ends in a step") };
    prop_assert_eq!(last.name.as_str(), "@t.s4");
    prop_assert_eq!(certificate.0.len() - before, cpc_proof(&c.target.open).0.len() - c.target.open.len());
    Ok(())
}

fn check_alethe(c: &Composition, plan: &Plan, certificate: &AletheProof) -> Result<(), TestCaseError> {
    let text = certificate.print();
    prop_assert!(certificate.well_formed());
    prop_assert_eq!(&AletheProof::parse(&text, 1 << 20).unwrap(), certificate);
    let rules: BTreeSet<String> = ALETHE_RULES.iter().map(|r| r.to_string()).collect();
    prop_assert!(fragment_ok(Format::Alethe, &commands(&text, &rules).unwrap()));
    let assertions: BTreeSet<String> = c.local.iter().map(|a| key(&formula(a.text))).chain([key(&formula(10))]).collect();
    prop_assert!(certificate.assumed().iter().all(|f| assertions.contains(&key(f))));
    let mut given: BTreeSet<String> = BTreeSet::new();
    for command in &certificate.0 {
        match command {
            AletheCommand::Assume { name, .. } => {
                given.insert(name.clone());
            }
            AletheCommand::Step { name, premises, discharge, .. } => {
                for premise in premises.iter().flatten().chain(discharge.iter().flatten()) {
                    prop_assert!(given.contains(premise), "{premise}");
                }
                given.insert(name.clone());
            }
            AletheCommand::Anchor { .. } => {}
        }
    }
    for step in plan.steps.iter().filter(|s| s.kind == Kind::Lemma) {
        let lemma = formula(resolve(c, step.id).unwrap().text);
        let concluded = certificate.0.iter().any(|k| {
            matches!(k, AletheCommand::Step { name, clause, rule, .. }
                if *name == format!("l{}", step.id) && clause == &[lemma.clone()] && rule == "resolution")
        });
        prop_assert!(concluded, "Lemma {}", step.id);
    }
    Ok(())
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_compose", 3000))]

    // Feature: creusot-distributed-proving, Property 24: Composed certificates follow the plan and derive false from B's Assertions
    #[test]
    fn property_24_composed_certificates(c in arb_composition(), input in prop::collection::vec(any::<u8>(), 0..60)) {
        let result = c.plan();
        match (&result, required(&c)) {
            (Err(a), Err(wanted)) => prop_assert_eq!(reason(*a), wanted),
            (Ok(plan), Ok(order)) => {
                prop_assert_eq!(plan.steps.iter().map(|s| s.id).collect::<Vec<_>>(), order);
                check_plan(&c, plan)?;
            }
            (got, wanted) => prop_assert!(false, "{got:?}, and R5.2 asks for {wanted:?}"),
        }
        // P5.2.6: no plan, no certificate, and so no label but unchecked.
        if result.is_err() {
            let facts = CheckFacts {
                produced: false,
                checker_pinned: true,
                signature_pinned: true,
                bound_to_local_print: true,
                accepted: true,
                complete: true,
                stored: true,
                options_listed: true,
                assumptions_asserted: true,
                in_fragment: true,
                no_hole: true,
            };
            prop_assert_eq!(label_from_checker_output(facts, 0, 1), Label::NonProof(Outcome::Unchecked));
        }
        let Ok(plan) = result else { return Ok(()) };
        // The certificate, in the format of the plan.
        let m = material(&c, plan.format);
        match printed(&plan, &m) {
            // A Partition_Assumption has no place before task 29.2.
            Err(e) => {
                let assumed = |sources: &[Source]| sources.contains(&Source::Assumed);
                prop_assert!(assumed(&plan.target) || plan.steps.iter().any(|s| assumed(&s.sources)), "{e}");
            }
            Ok(certificate) => {
                match &certificate {
                    Proof::Cpc(certificate) => check_cpc(&c, &plan, certificate)?,
                    Proof::Alethe(certificate) => check_alethe(&c, &plan, certificate)?,
                }
                // P5.2.5: the container has the local print byte for byte
                // and its Task_Hash, whatever the proofs say.
                let composed = Composed::new(&certificate, &input, b"driver", b"pipeline");
                prop_assert_eq!(&composed.input, &input);
                prop_assert_eq!(composed.task_hash(), hash::task_hash(&input, b"driver", b"pipeline"));
                prop_assert_eq!(&composed.proof, &certificate.print());
                let bytes = composed.print();
                prop_assert_eq!(Composed::parse(&bytes, 1 << 20).unwrap(), composed);
            }
        }
    }
}

/// Every reason of R5.2 that has no Partition in it comes up, and so do
/// plans with Lemmas, with hints, and with a Lemma proof that does not use
/// the negated Lemma.
#[test]
fn the_generated_obligations_have_every_fault() {
    let mut seen: BTreeMap<&'static str, usize> = BTreeMap::new();
    let (mut lemmas, mut hints, mut unused) = (0, 0, 0);
    for c in compositions(6000) {
        match c.plan() {
            Err(a) => *seen.entry(reason(a)).or_default() += 1,
            Ok(plan) => {
                *seen.entry("plan").or_default() += 1;
                lemmas += usize::from(plan.steps.iter().any(|s| s.kind == Kind::Lemma));
                hints += usize::from(plan.steps.iter().any(|s| s.kind == Kind::Hint));
                unused += usize::from(plan.steps.iter().any(|s| s.kind == Kind::Lemma && !s.sources.contains(&Source::Negation)));
            }
        }
    }
    for wanted in [
        "plan",
        "malformed proof",
        "banned command",
        "format mismatch",
        "missing import",
        "target mismatch",
        "unmapped symbol",
        "dependency cycle",
        "missing proof",
        "lemma mismatch",
        "provenance mismatch",
        "composition timeout",
    ] {
        assert!(seen.get(wanted).copied().unwrap_or(0) >= 10, "{wanted}: {seen:?}");
    }
    assert!(lemmas >= 300 && hints >= 100 && unused >= 100, "{lemmas} {hints} {unused}");
}

/// P5.2.3 and criterion 20 by hand: a cycle of two Lemmas has no plan, and
/// a Lemma whose refutation does not use its negation is closed all the
/// same.
#[test]
fn a_cycle_has_no_plan_and_an_unused_negation_is_discharged() {
    use dp_core::{
        certification::Assertion,
        compose_plan::{LemmaProof, Skeleton},
        fragment::Command,
    };
    let skeleton = |open: &[u64]| Skeleton {
        parsed: true,
        format: Format::Cpc,
        commands: vec![Command { kind: CommandKind::Step, rule_pinned: true }],
        open: open.to_vec(),
    };
    let lemma = |id: u64, used: &[u64]| Element { id, kind: Kind::Lemma, text: 100 + id, deps: vec![1], used: used.to_vec(), names: vec![] };
    let mut c = Composition {
        target: skeleton(&[11, 101]),
        proofs: vec![
            LemmaProof { lemma: 1, negation: 201, proof: skeleton(&[102]) },
            LemmaProof { lemma: 2, negation: 202, proof: skeleton(&[11]) },
        ],
        imports: vec![1],
        pool: vec![lemma(1, &[2]), lemma(2, &[])],
        local: vec![Assertion { name: 1, text: 11 }],
        assumed: vec![],
        declared: vec![1],
        at: 0,
        deadline: 1,
    };
    let plan = c.plan().unwrap();
    // Lemma 2 first, though only Lemma 1 is imported; neither proof
    // assumes its own negation.
    assert_eq!(plan.steps.iter().map(|s| s.id).collect::<Vec<_>>(), [2, 1]);
    assert_eq!(plan.steps[1].sources, [Source::Earlier(2)]);
    let Proof::Cpc(certificate) = printed(&plan, &material(&c, Format::Cpc)).unwrap() else { panic!("a CPC certificate") };
    let text = String::from_utf8(certificate.print()).unwrap();
    for id in [1, 2] {
        assert!(text.contains(&format!("(assume-push @l{id}.n (not (p 10{id})))\n")), "{text}");
        assert!(text.contains(&format!("(step-pop @l{id}.s :rule scope :premises (@l{id}.s4))\n(step @l{id}.d :rule process_scope :premises (@l{id}.s) :args (false))\n(step @l{id} :rule not_not_elim :premises (@l{id}.d))\n")), "{text}");
    }
    // Lemma 1 refers to the conclusion of Lemma 2, and the target to that
    // of Lemma 1 and to the Assertion.
    assert!(text.contains("(step @l1.s4 false :rule contra :premises (@l2 @l1.s3))"), "{text}");
    assert!(text.ends_with("(step @t.s4 false :rule contra :premises (@a1 @l1 @t.s3))\n"), "{text}");
    assert!(text.starts_with("(assume @a1 (p 11))\n(assume-push @l2.n"), "{text}");
    assert_eq!(text.matches("(assume ").count(), 1);

    c.pool[1] = lemma(2, &[1]);
    assert_eq!(c.plan(), Err(Abort::DependencyCycle));
}

/// P5.2.13: formulas match exactly when they print to one canonical form
/// once the names of each are those of the local print.
#[test]
fn matching_is_equality_of_the_canonical_printed_forms() {
    let map: BTreeMap<String, String> = [("c!f".to_string(), "f".to_string()), ("c!x".to_string(), "|x|".to_string())].into();
    let same = [
        ("(> (f x) 0)", "(>  (c!f\n c!x) 0 )"),
        ("(forall (@list (@var \"z\" Int)) (> (f (@var \"z\" Int)) 0))", "(forall ((z Int)) (> (c!f z) 0))"),
        ("(= |a| \"s t\")", "(= a \"s t\")"),
    ];
    for (f, x) in same {
        assert!(matches(&term(f), &term(x), &map), "{f} and {x}");
        assert_eq!(key(&dp_cert::proof::renamed(&term(f), &map)), key(&dp_cert::proof::renamed(&term(x), &map)));
    }
    let other = [("(> (f x) 0)", "(> (g x) 0)"), ("(> (f x) 0)", "(> (f x) 0.0)"), ("(= a \"s t\")", "(= a \"s  t\")"), ("(f x)", "(f x x)")];
    for (f, x) in other {
        assert!(!matches(&term(f), &term(x), &map), "{f} and {x}");
    }
}
