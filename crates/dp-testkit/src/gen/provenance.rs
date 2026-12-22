//! `arb_provenance`: Provenance_Records and Lemma messages, with
//! single-field mutations and flags that disagree with their
//! Dependency_Set; and, for the admission rule, cases of `admit` over the
//! facts of dp-core with every check failing in turn, and sequences of
//! Lemmas of one Job whose used-Lemma edges form any graph, cycles and the
//! Job's own exports included (design, Testing Strategy; Properties 13 and
//! 15).

use std::collections::BTreeSet;

use dp_core::{
    admission::{Decision, Lemma, Reading, Reason, Symbol, Target, View},
    provenance::{Name, NameKind, Prov},
};
use dp_formats::{
    hash::Hash,
    provenance::{LemmaMessage, ProvenanceRecord},
    sexp::Sexp,
};
use proptest::prelude::*;

use super::{
    lemma::canonical,
    result::{blob, configuration, text},
};

// ---- Records ---------------------------------------------------------------------

/// A Canonical_Name of one of a few of each kind, so that two records
/// often share names.
pub fn arb_name() -> BoxedStrategy<String> {
    (proptest::sample::select(vec!['s', 'f', 'h', 'g', 'p']), 0usize..4).prop_map(|(kind, n)| canonical(kind, n)).boxed()
}

fn names_of(kind: char) -> BoxedStrategy<Vec<String>> {
    proptest::collection::btree_set(0usize..4, 0..3)
        .prop_map(move |set| set.into_iter().map(|n| canonical(kind, n)).collect())
        .boxed()
}

fn hash() -> BoxedStrategy<Hash> {
    any::<[u8; 32]>().prop_map(Hash).boxed()
}

/// A Provenance_Record that the codec prints and reads back. Its flag
/// says what its Dependency_Set says, unless `honest` is false.
pub fn arb_record_with(honest: bool) -> BoxedStrategy<ProvenanceRecord> {
    let source = (text(), hash(), text(), hash(), names_of('p'), "[A-Z_]{0,8}");
    let run = (text(), any::<Option<u64>>(), configuration(), blob(), hash(), text());
    let lemma = (
        proptest::collection::btree_set(arb_name(), 0..6),
        proptest::collection::vec(hash(), 0..4),
        (0usize..4).prop_map(|n| canonical('g', n)),
    );
    (source, run, lemma)
        .prop_map(move |((goal, goal_hash, job, base_task_hash, partitions, logic), (prover, seed, config, driver_hash, binary_hash, worker), (deps, used, neg_goal))| {
            let neg_goal_in_deps = deps.contains(&neg_goal) == honest;
            ProvenanceRecord {
                goal,
                goal_hash,
                job,
                base_task_hash,
                partitions,
                logic,
                prover,
                seed,
                config,
                driver_hash,
                binary_hash,
                worker,
                deps: deps.into_iter().collect(),
                used,
                neg_goal,
                neg_goal_in_deps,
            }
        })
        .boxed()
}

/// A well-formed Provenance_Record.
pub fn arb_record() -> BoxedStrategy<ProvenanceRecord> {
    arb_record_with(true)
}

/// The number of fields of a record that `mutate` changes.
pub const FIELDS: u8 = 16;

fn other_hash(h: &Hash) -> Hash {
    let mut bytes = h.0;
    bytes[0] ^= 1;
    Hash(bytes)
}

/// The record with one field changed, and nothing else.
pub fn mutate(record: &ProvenanceRecord, which: u8) -> ProvenanceRecord {
    let mut r = record.clone();
    match which % FIELDS {
        0 => r.goal.push('x'),
        1 => r.goal_hash = other_hash(&r.goal_hash),
        2 => r.job.push('x'),
        3 => r.base_task_hash = other_hash(&r.base_task_hash),
        4 => {
            // A Partition_Assumption that the record did not have.
            let new = (4..).map(|n| canonical('p', n)).find(|p| !r.partitions.contains(p)).expect("a name");
            r.partitions.push(new);
            r.partitions.sort();
        }
        5 => r.logic.push('X'),
        6 => r.prover.push('x'),
        7 => r.seed = Some(r.seed.map_or(0, |s| s ^ 1)),
        8 => r.config.options.push("x".to_string()),
        9 => r.driver_hash.push(1),
        10 => r.binary_hash = other_hash(&r.binary_hash),
        11 => r.worker.push('x'),
        12 => {
            let new = (4..).map(|n| canonical('h', n)).find(|d| !r.deps.contains(d)).expect("a name");
            r.deps.push(new);
            r.deps.sort();
        }
        13 => r.used.push(Hash([9; 32])),
        14 => {
            let n = (0..5).find(|n| canonical('g', *n) != r.neg_goal).expect("a name");
            r.neg_goal = canonical('g', n);
        }
        _ => r.neg_goal_in_deps = !r.neg_goal_in_deps,
    }
    r
}

/// What is changed in a Lemma message that keeps its tag (P3.2.8).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tamper {
    Text,
    Identifier,
    /// A field of the record, by its number.
    Record(u8),
}

pub fn arb_tamper() -> BoxedStrategy<Tamper> {
    prop_oneof![Just(Tamper::Text), Just(Tamper::Identifier), (0..FIELDS).prop_map(Tamper::Record)].boxed()
}

/// The message with the change, and the tag of the message as it was.
/// `text` is the changed Lemma text.
pub fn tamper(message: &LemmaMessage, record: &ProvenanceRecord, how: Tamper, text: &[u8]) -> LemmaMessage {
    let mut m = message.clone();
    match how {
        Tamper::Text => m.text = text.to_vec(),
        Tamper::Identifier => m.id = other_hash(&m.id),
        Tamper::Record(which) => m.record = mutate(record, which).print(),
    }
    m
}

// ---- Cases of the admission rule ---------------------------------------------------

fn name(kind: NameKind, id: u64) -> Name {
    Name { kind, id }
}

/// Names of the target problem: a few declarations and Hypotheses, the
/// Negated_Goal_Assertion `goal`, and the Partition_Assumptions of the
/// Job. The numbers are small, so that generated names often meet them.
fn arb_names() -> BoxedStrategy<Vec<Name>> {
    let kind = proptest::sample::select(vec![NameKind::Sort, NameKind::Function, NameKind::Hypothesis, NameKind::Goal, NameKind::Partition]);
    proptest::collection::vec((kind, 0u64..6).prop_map(|(kind, id)| name(kind, id)), 0..6).boxed()
}

fn arb_partitions() -> BoxedStrategy<Vec<Name>> {
    proptest::collection::vec((0u64..6).prop_map(|id| name(NameKind::Partition, id)), 0..4).boxed()
}

fn ids() -> BoxedStrategy<Vec<u64>> {
    proptest::collection::vec(0u64..8, 0..5).boxed()
}

/// A reading that passes hygiene for the vocabulary `0..8`.
fn clean_reading() -> BoxedStrategy<Reading> {
    proptest::collection::vec((0u64..8, any::<bool>()).prop_map(|(name, theory)| Symbol { name, theory }), 0..5)
        .prop_map(|symbols| Reading {
            symbols,
            quantifier: false,
            binder: false,
            annotation: false,
            free_variable: false,
            well_sorted: true,
            boolean: true,
        })
        .boxed()
}

/// One case of `admit`.
#[derive(Clone, Debug)]
pub struct Case {
    pub lemma: Lemma,
    pub target: Target,
    pub admitted: Vec<u64>,
    pub exports: Vec<u64>,
    pub view: View,
}

/// A case in which every check passes: a Lemma of the target's own
/// Goal_Version, or of another one without the negated-goal flag.
pub fn arb_admitted_case() -> BoxedStrategy<Case> {
    let target = (0u64..3, 0u64..3, 0u64..3, 0u64..3, 0u64..3, arb_names(), any::<bool>(), arb_partitions(), 20u64..60);
    let lemma = (clean_reading(), ids(), ids(), any::<bool>(), 0u64..3, proptest::collection::vec(any::<proptest::sample::Index>(), 0..5));
    (target, lemma, 0u64..4, any::<[u64; 5]>())
        .prop_map(|((goal_path, goal_hash, driver, pipeline, logic, mut items, partitioning, partitions, limit), (reading, admitted, exports, same_goal, worker, picks), id, other)| {
            let neg_goal = name(NameKind::Goal, 7);
            // The declarations and Assertions of a print: no
            // Partition_Assumption is one of them.
            items.retain(|n| n.kind != NameKind::Partition);
            // The Dependency_Set: names of the target problem.
            let mut problem = items.clone();
            if partitioning {
                problem.extend(partitions.iter().copied());
            }
            let mut deps: Vec<Name> = if problem.is_empty() { Vec::new() } else { picks.iter().map(|p| *p.get(&problem)).collect() };
            // The flag is set only for a Lemma of the target's Goal_Version
            // whose Negated_Goal_Assertion the target has.
            let flagged = same_goal && other[0] % 2 == 0;
            if flagged {
                items.push(neg_goal);
                deps.push(neg_goal);
            } else {
                deps.retain(|d| *d != neg_goal);
            }
            // The used Lemmas: admitted or exported ones.
            let available: Vec<u64> = admitted.iter().chain(&exports).copied().collect();
            let used: Vec<u64> = available.iter().copied().filter(|u| u % 2 == other[1] % 2).collect();
            let prov = Prov {
                goal_path: if same_goal { goal_path } else { goal_path + 10 },
                goal_hash,
                job: other[2] % 4,
                base_task_hash: other[3] % 4,
                partitions: if partitioning { partitions.clone() } else { Vec::new() },
                logic,
                config: other[4] % 4,
                driver,
                pipeline,
                binary: 1,
                worker,
                deps,
                used,
                neg_goal,
                neg_goal_in_deps: flagged,
            };
            Case {
                lemma: Lemma { id, size: limit / 2, reading: Some(reading), prov: Some(prov), hashed: id, signature_valid: true },
                target: Target {
                    goal_path,
                    goal_hash,
                    driver,
                    pipeline,
                    logic,
                    canon_failed: false,
                    vocabulary: (0..8).collect(),
                    items,
                    partitioning,
                    partitions,
                    limit,
                },
                admitted,
                exports,
                view: View { registered: vec![0, 1, 2], revoked: Vec::new() },
            }
        })
        .boxed()
}

/// The ways in which a case is changed so that a check may fail.
pub const CHANGES: u8 = 24;

/// A case with one change. Most changes make one check fail; which one is
/// the first to fail is for the test to say.
pub fn change(case: &Case, which: u8, salt: u64) -> Case {
    let mut c = case.clone();
    let prov = c.lemma.prov.as_mut().expect("a record");
    let reading = c.lemma.reading.as_mut().expect("a reading");
    let foreign = Name { kind: NameKind::Hypothesis, id: 100 + salt % 3 };
    match which % CHANGES {
        // Malformed.
        0 => c.lemma.size = c.target.limit + 1 + salt % 3,
        1 => c.lemma.reading = None,
        2 => c.lemma.prov = None,
        3 => prov.neg_goal_in_deps = !prov.neg_goal_in_deps,
        4 => c.lemma.hashed = c.lemma.id + 1,
        // Authentication.
        5 => c.lemma.signature_valid = false,
        6 => prov.worker = 50 + salt % 3,
        7 => c.view.revoked.push(prov.worker),
        // The target's canonicalization failure.
        8 => c.target.canon_failed = true,
        // Pipeline mismatch.
        9 => prov.driver += 1,
        10 => prov.pipeline += 1,
        11 => prov.logic += 1,
        // Hygiene.
        12 => reading.symbols.push(Symbol { name: 90 + salt % 3, theory: false }),
        13 => match salt % 6 {
            0 => reading.quantifier = true,
            1 => reading.binder = true,
            2 => reading.annotation = true,
            3 => reading.free_variable = true,
            4 => reading.well_sorted = false,
            _ => reading.boolean = false,
        },
        // Partition.
        14 => prov.deps.push(Name { kind: NameKind::Partition, id: 100 + salt % 3 }),
        // Cross-goal with the flag.
        15 => {
            prov.goal_hash += 1;
            if !prov.neg_goal_in_deps {
                prov.neg_goal_in_deps = true;
                prov.deps.push(prov.neg_goal);
            }
        }
        16 => prov.goal_path += 1,
        // Missing dependency.
        17 => prov.deps.push(foreign),
        18 => {
            // A name of the target with another kind.
            if let Some(first) = c.target.items.first() {
                let kind = if first.kind == NameKind::Sort { NameKind::Function } else { NameKind::Sort };
                prov.deps.push(Name { kind, id: first.id });
            }
        }
        19 => {
            c.target.items.retain(|n| *n != prov.neg_goal);
        }
        // Used-Lemma order.
        20 => prov.used.push(200 + salt % 3),
        21 => {
            c.admitted.clear();
            c.exports.clear();
        }
        // Changes that no check reads.
        22 => {
            prov.job += 1;
            prov.binary += 1;
            prov.config += 1;
            prov.base_task_hash += 1;
        }
        _ => c.target.partitioning = !c.target.partitioning,
    }
    c
}

/// Cases of `admit`: admitted ones, ones with one or two changes, and
/// ones with anything in every field.
pub fn arb_case() -> BoxedStrategy<Case> {
    let changed = |n: usize| {
        (arb_admitted_case(), proptest::collection::vec((0..CHANGES, any::<u64>()), n..=n))
            .prop_map(|(case, changes)| changes.iter().fold(case, |c, (which, salt)| {
                // A change needs the record and the reading that an
                // earlier change may have taken away.
                if c.lemma.prov.is_none() || c.lemma.reading.is_none() { c } else { change(&c, *which, *salt) }
            }))
            .boxed()
    };
    prop_oneof![2 => arb_admitted_case(), 4 => changed(1), 3 => changed(2), 1 => changed(4), 2 => arb_any_case()].boxed()
}

fn arb_prov() -> BoxedStrategy<Prov> {
    ((0u64..3, 0u64..3, 0u64..4, 0u64..3, arb_partitions(), 0u64..3), (0u64..3, 0u64..3, 0u64..3, 0u64..3, 0u64..4), (arb_names(), ids(), 0u64..6, proptest::option::of(any::<bool>())))
        .prop_map(|((goal_path, goal_hash, job, base_task_hash, partitions, logic), (config, driver, pipeline, binary, worker), (deps, used, goal, flag))| {
            let neg_goal = name(if goal == 5 { NameKind::Hypothesis } else { NameKind::Goal }, goal);
            // Mostly the flag that the Dependency_Set gives.
            let neg_goal_in_deps = flag.unwrap_or(deps.contains(&neg_goal));
            Prov { goal_path, goal_hash, job, base_task_hash, partitions, logic, config, driver, pipeline, binary, worker, deps, used, neg_goal, neg_goal_in_deps }
        })
        .boxed()
}

fn arb_any_reading() -> BoxedStrategy<Reading> {
    let rarely = || proptest::bool::weighted(0.08);
    let mostly = || proptest::bool::weighted(0.92);
    (proptest::collection::vec((0u64..10, proptest::bool::weighted(0.3)).prop_map(|(name, theory)| Symbol { name, theory }), 0..5), rarely(), rarely(), rarely(), rarely(), mostly(), mostly())
        .prop_map(|(symbols, quantifier, binder, annotation, free_variable, well_sorted, boolean)| Reading { symbols, quantifier, binder, annotation, free_variable, well_sorted, boolean })
        .boxed()
}

/// A case with anything in every field, from small ranges.
pub fn arb_any_case() -> BoxedStrategy<Case> {
    let lemma = (0u64..3, 0u64..30, proptest::option::weighted(0.9, arb_any_reading()), proptest::option::weighted(0.9, arb_prov()), 0u64..3, proptest::bool::weighted(0.9));
    let target = ((0u64..3, 0u64..3, 0u64..3, 0u64..3, 0u64..3), proptest::bool::weighted(0.1), proptest::collection::vec(0u64..10, 0..10), arb_names(), any::<bool>(), arb_partitions(), 10u64..30);
    let view = (proptest::collection::vec(0u64..4, 0..5), proptest::collection::vec(0u64..4, 0..2));
    (lemma, target, ids(), ids(), view)
        .prop_map(|((id, size, reading, prov, hashed, signature_valid), ((goal_path, goal_hash, driver, pipeline, logic), canon_failed, vocabulary, items, partitioning, partitions, limit), admitted, exports, (registered, revoked))| Case {
            lemma: Lemma { id, size, reading, prov, hashed, signature_valid },
            target: Target { goal_path, goal_hash, driver, pipeline, logic, canon_failed, vocabulary, items, partitioning, partitions, limit },
            admitted,
            exports,
            view: View { registered, revoked },
        })
        .boxed()
}

// ---- Sequences of Lemmas of one Job ---------------------------------------------------

/// A Lemma that arrives for a Job: its identifier, its used Lemmas, and
/// whether the Job itself exported it.
#[derive(Clone, Debug)]
pub struct Arriving {
    pub id: u64,
    pub used: Vec<u64>,
    pub own: bool,
}

/// Lemmas `0..n` whose used-Lemma edges form any graph, with cycles and
/// with edges to Lemmas that never arrive; some are the Job's own exports;
/// and the order in which they arrive, with repeats.
pub fn arb_arrivals() -> BoxedStrategy<(Vec<Arriving>, Vec<usize>)> {
    (1usize..8)
        .prop_flat_map(|n| {
            let one = (proptest::collection::btree_set(0u64..(n as u64 + 2), 0..3), proptest::bool::weighted(0.2));
            (proptest::collection::vec(one, n..=n), proptest::collection::vec(0..n, 0..3 * n))
        })
        .prop_map(|(lemmas, order)| {
            let lemmas = lemmas
                .into_iter()
                .enumerate()
                .map(|(id, (used, own)): (usize, (BTreeSet<u64>, bool))| Arriving { id: id as u64, used: used.into_iter().collect(), own })
                .collect();
            (lemmas, order)
        })
        .boxed()
}

// ---- The request of the Lean reference ------------------------------------------------

fn number(n: u64) -> Sexp {
    Sexp::atom(n.to_string())
}

fn numbers(list: &[u64]) -> Sexp {
    Sexp::list(list.iter().map(|n| number(*n)))
}

fn bit(b: bool) -> Sexp {
    Sexp::atom(if b { "1" } else { "0" })
}

fn name_request(n: &Name) -> Sexp {
    let kind = match n.kind {
        NameKind::Sort => "s",
        NameKind::Function => "f",
        NameKind::Hypothesis => "h",
        NameKind::Goal => "g",
        NameKind::Partition => "p",
    };
    Sexp::list([Sexp::atom(kind), number(n.id)])
}

fn names_request(list: &[Name]) -> Sexp {
    Sexp::list(list.iter().map(name_request))
}

/// The request `admit` of `dp-lean-ref` for a case: the Lemma, the target,
/// the admitted sequence, the exports and the registry view. A reading or
/// a record that is not there is the empty list.
pub fn admit_request(c: &Case) -> Sexp {
    let reading = match &c.lemma.reading {
        None => Sexp::list([]),
        Some(r) => Sexp::list([
            Sexp::list(r.symbols.iter().map(|s| Sexp::list([number(s.name), bit(s.theory)]))),
            bit(r.quantifier),
            bit(r.binder),
            bit(r.annotation),
            bit(r.free_variable),
            bit(r.well_sorted),
            bit(r.boolean),
        ]),
    };
    let prov = match &c.lemma.prov {
        None => Sexp::list([]),
        Some(p) => Sexp::list([
            number(p.goal_path),
            number(p.goal_hash),
            number(p.job),
            number(p.base_task_hash),
            names_request(&p.partitions),
            number(p.logic),
            number(p.config),
            number(p.driver),
            number(p.pipeline),
            number(p.binary),
            number(p.worker),
            names_request(&p.deps),
            numbers(&p.used),
            name_request(&p.neg_goal),
            bit(p.neg_goal_in_deps),
        ]),
    };
    let l = &c.lemma;
    let t = &c.target;
    Sexp::list([
        Sexp::atom("admit"),
        Sexp::list([number(l.id), number(l.size), reading, prov, number(l.hashed), bit(l.signature_valid)]),
        Sexp::list([
            number(t.goal_path),
            number(t.goal_hash),
            number(t.driver),
            number(t.pipeline),
            number(t.logic),
            bit(t.canon_failed),
            numbers(&t.vocabulary),
            names_request(&t.items),
            bit(t.partitioning),
            names_request(&t.partitions),
            number(t.limit),
        ]),
        numbers(&c.admitted),
        numbers(&c.exports),
        Sexp::list([numbers(&c.view.registered), numbers(&c.view.revoked)]),
    ])
}

/// The name of a reason category, as the log has it.
pub fn reason_name(r: Reason) -> &'static str {
    match r {
        Reason::Malformed => "malformed",
        Reason::Authentication => "authentication",
        Reason::Hygiene => "hygiene",
        Reason::PipelineMismatch => "pipeline-mismatch",
        Reason::Partition => "partition",
        Reason::MissingDependency => "missing-dependency",
        Reason::UsedLemmaOrder => "used-lemma-order",
    }
}

/// A decision as a text: what the Lean reference prints.
pub fn decision_text(d: Decision) -> String {
    match d {
        Decision::Admitted => "admitted".to_string(),
        Decision::Rejected(r) => format!("rejected {}", reason_name(r)),
    }
}
