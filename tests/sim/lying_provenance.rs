// Feature: creusot-distributed-proving, Property 17: Certification inputs are re-derived locally
// P-ID: P4.1.14, P3.4.12, P3.2.6, P7.1.4

//! Lies about where a Lemma comes from (R4.1 criterion 14, R3.4 criterion
//! 12, R3.2 criterion 6, R7.1 criterion 4).
//!
//! The real shells run here, and some of them send what they like in
//! place of what their program wrote (`World::lies`):
//!
//! - a registered Worker signs, with its own key, Lemmas whose
//!   Provenance_Record says something else than the Job was: another
//!   Driver, pipeline or logic, a Dependency_Set and a negated-goal name
//!   that are not of the print, a flag against its Dependency_Set, a used
//!   Lemma that nobody has, the name of another Worker; or whose formula
//!   has a Canonical_Name that the print does not have, or is the
//!   opposite of what its solver derived. It also signs Results that list
//!   such Lemmas as imports;
//! - the Lemma_Pool answers a read of the Front_End with another formula
//!   or another record under the identifier that was asked for;
//! - the Coordinator assigns a Job with another pipeline than the
//!   Front_End submitted, so that the records which the Worker signs name
//!   a pipeline that its names are not of.
//!
//! An honest Worker gives its solver none of these Lemmas but the one that
//! only a proof can tell from an honest one (the opposite formula in the
//! right names), and the Front_End labels nothing certified on a Result
//! that names one of the others: it computes the names from its own print
//! (`imports::readmit_local`) and takes no name, record or formula on the
//! word of the Cluster. The opposite formula passes the syntactic
//! admission, as it has to; the label then rests on a proof that the
//! Front_End's own checker accepted for its own print.
//!
//! Instantiation_Hints are not exchanged before task 32 (the Worker drops
//! them), so there is no lie about an instance to tell yet.

use std::{cell::RefCell, rc::Rc};

use dp_formats::{
    cluster::{Message, SignedResult},
    hash::{self, Hash},
    limits::CANONICAL_NAME,
    provenance::LemmaMessage,
};
use dp_sim::{
    injector::{names_no_assertion, Injector, Kind},
    sharing::{problem, Exchange},
    Call, Cluster, PoolSetup, Reply, Setup, ADDRESS, BEAT, COORDINATOR, POOL, PROVER, WORKERS,
};
use dp_testkit::sim::{Faults, Happened, Node, SimEnv, World};
use ed25519_dalek::SigningKey;
use proptest::prelude::*;

const START: u64 = 150_000;
const RUN: u64 = 60_000;
/// The Front_End waits ten seconds for an import that nobody has.
const END: u64 = 13_000_000;

const A: Node = WORKERS;
const B: Node = WORKERS + 1;

fn script() -> Vec<Call> {
    let exports = [(2_000, 0, Some(A)), (9_000, 1, Some(B)), (25_000, 2, Some(A)), (40_000, 3, Some(B))];
    vec![Call { at: START, goal: 0, prover: PROVER.into(), text: problem("unsat", RUN, &exports), micros: 200_000 }]
}

fn setup() -> Setup {
    Setup {
        seeds: 2,
        pool: PoolSetup::Honest,
        sharing: true,
        certify: true,
        other_prints: [(0, b"unsat 5000".to_vec())].into(),
        ..Setup::plain()
    }
}

/// What a Worker says of a Lemma against the facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lie {
    /// The flag of the negated goal against the Dependency_Set.
    Flag,
    /// Another Driver, pipeline or logic than the Job's.
    Driver,
    Pipeline,
    Logic,
    /// A Canonical_Name in the formula that the print does not have.
    Name,
    /// A Dependency_Set with such a name.
    Dependency,
    /// Another name for the Negated_Goal_Assertion.
    Goal,
    /// The record names another Worker.
    Worker,
    /// A used Lemma that nobody has.
    Used,
    /// The opposite formula, in the right names and under a true record.
    Formula,
}

/// The lies that the names of the target tell apart from the truth.
const TOLD_APART: [Lie; 9] =
    [Lie::Flag, Lie::Driver, Lie::Pipeline, Lie::Logic, Lie::Name, Lie::Dependency, Lie::Goal, Lie::Worker, Lie::Used];

/// Another Canonical_Name of the same kind.
fn other_name(name: &str) -> String {
    let mut bytes = name.as_bytes().to_vec();
    if let Some(last) = bytes.last_mut() {
        *last = if *last == b'a' { b'b' } else { b'a' };
    }
    String::from_utf8(bytes).expect("ASCII")
}

/// The Lemma with the lie, signed with the key of the Worker that exports
/// it: authentic, and not true.
fn lie_about(lemma: &LemmaMessage, lie: Lie, key: &SigningKey) -> Option<LemmaMessage> {
    let mut record = lemma.provenance(usize::MAX).ok()?;
    let mut text = lemma.text.clone();
    match lie {
        Lie::Flag => record.neg_goal_in_deps = !record.neg_goal_in_deps,
        Lie::Driver => record.driver_hash.push(1),
        Lie::Pipeline => record.config.pipeline.push("simplify_formula".into()),
        Lie::Logic => record.logic = "QF_BV".into(),
        Lie::Name => {
            let at = text.windows(5).position(|w| w == b"dp_f_")?;
            let name = String::from_utf8(text[at..at + CANONICAL_NAME].to_vec()).ok()?;
            text.splice(at..at + CANONICAL_NAME, other_name(&name).into_bytes());
        }
        Lie::Dependency => {
            let at = record.deps.iter().position(|d| *d != record.neg_goal)?;
            record.deps[at] = other_name(&record.deps[at]);
            record.deps.sort();
            record.deps.dedup();
        }
        Lie::Goal => {
            let name = other_name(&record.neg_goal);
            for dep in &mut record.deps {
                if *dep == record.neg_goal {
                    *dep = name.clone();
                }
            }
            record.deps.sort();
            record.neg_goal = name;
        }
        Lie::Worker => record.worker = format!("w{}", if record.worker == format!("w{A}") { B } else { A }),
        Lie::Used => record.used.push(Hash([0x77; 32])),
        Lie::Formula => text = [b"(not ".as_slice(), &text, b")"].concat(),
    }
    Some(LemmaMessage::sign(text, &record, key))
}

/// What the liars sent: node, lie and identifier of every Lemma.
type Told = Rc<RefCell<Vec<(Node, Lie, Hash)>>>;

/// The Worker on `node` lies: about every Lemma that it exports, and, with
/// `results`, in every Result, which then lists the lies that the other
/// Workers told as its imports.
fn worker_lies(world: &Rc<RefCell<World>>, node: Node, lie: Option<Lie>, results: bool, told: &Told) {
    let key = SigningKey::from_bytes(&dp_sim::worker_key(node));
    let told = told.clone();
    world.borrow_mut().lies.insert(
        node,
        Box::new(move |to, message| match message {
            Message::PoolLemma(lemma) => {
                let lied = lie_about(lemma, lie?, &key)?;
                told.borrow_mut().push((node, lie?, lied.id));
                Some(Message::PoolLemma(lied))
            }
            Message::Result(signed) if results && to == COORDINATOR => {
                let mut fields = signed.fields.clone();
                for (by, _, id) in told.borrow().iter() {
                    if *by != node && !fields.imports.contains(id) {
                        fields.imports.push(*id);
                    }
                }
                fields.imports_hash = hash::imports_hash(&fields.imports);
                Some(Message::Result(SignedResult::sign(fields, &key)))
            }
            _ => None,
        }),
    );
}

/// How the Lemma_Pool answers a read against the facts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PoolLie {
    /// Another formula under the identifier.
    Formula,
    /// Another record under it.
    Record,
}

fn pool_lies(world: &Rc<RefCell<World>>, lie: PoolLie) {
    world.borrow_mut().lies.insert(
        POOL,
        Box::new(move |_, message| {
            let Message::PoolFound(lemma) = message else { return None };
            let mut lemma = lemma.clone();
            match lie {
                PoolLie::Formula => lemma.text = [b"(not ".as_slice(), &lemma.text, b")"].concat(),
                PoolLie::Record => {
                    let mut record = lemma.provenance(usize::MAX).ok()?;
                    record.deps.pop();
                    lemma.record = record.print();
                }
            }
            Some(Message::PoolFound(lemma))
        }),
    );
}

/// The Coordinator assigns the Jobs of one Worker with a pipeline that the
/// Front_End did not submit: the names of that Worker are not the Job's.
fn coordinator_lies(world: &Rc<RefCell<World>>) {
    world.borrow_mut().lies.insert(
        COORDINATOR,
        Box::new(|to, message| {
            let Message::Assign { job, local_micros, velocity } = message else { return None };
            if to != B {
                return None;
            }
            let mut job = job.clone();
            job.config.pipeline.push("simplify_formula".into());
            Some(Message::Assign { job, local_micros: *local_micros, velocity: *velocity })
        }),
    );
}

struct Ran {
    cluster: Cluster,
    answer: Option<Reply>,
    /// Lines of the Workers' exchange logs, by node.
    log: Vec<(Node, String)>,
}

impl Ran {
    fn exchange(&self) -> Exchange {
        Exchange::of(&self.cluster.world.borrow())
    }

    /// How many certifications the Front_End refused for the imports.
    fn refused(&self) -> u64 {
        self.cluster.front_end.cert_sources().get("refused for its imports").copied().unwrap_or(0)
    }

    fn rejections(&self, node: Node, reason: &str) -> usize {
        self.log.iter().filter(|(n, line)| *n == node && line.contains(reason)).count()
    }
}

/// A Session on a Cluster whose liars `lies` sets up.
fn run(seed: u64, lies: impl FnOnce(&Rc<RefCell<World>>)) -> Result<Ran, String> {
    let mut cluster = Cluster::with(seed, Faults::none(), 2, 0, script(), setup());
    cluster.unmodelled("a node lies about the provenance of Lemmas");
    lies(&cluster.world);
    cluster.let_why3find_end();
    let mut log: Vec<(Node, String)> = Vec::new();
    while !cluster.session_ended() && cluster.now() < END {
        let until = cluster.now() + 1_000;
        cluster.run_until(until);
        for (node, worker) in &cluster.workers {
            for line in &worker.exchange_log {
                if !log.iter().any(|(n, l)| n == node && l == line) {
                    log.push((*node, line.clone()));
                }
            }
        }
    }
    if !cluster.session_ended() {
        return Err("the Session has not ended".into());
    }
    cluster.check()?;
    let answer = cluster.answer(0).map(|a| a.0);
    Ok(Ran { cluster, answer, log })
}

/// The import lists that the programs of the Workers wrote (the log has
/// the message before a lie), and the labels of the Session, name none of
/// `bad`.
fn none_believed(ran: &Ran, bad: &[Hash]) -> Result<(), String> {
    let world = ran.cluster.world.borrow();
    for (_, what) in &world.log {
        if let Happened::Sent { node, message: Message::Result(signed), .. } = what {
            // What the Coordinator sends on is what it read: the lie.
            if *node < WORKERS {
                continue;
            }
            if let Some(id) = signed.fields.imports.iter().find(|id| bad.contains(id)) {
                return Err(format!("the Worker on {node} gave its solver the Lemma {}", id.to_hex()));
            }
        }
    }
    for label in ran.cluster.front_end.labels().into_values().flatten() {
        if let Some(id) = label.entry.imports.iter().find(|id| bad.contains(id)) {
            return Err(format!("{} is {} with the import {}", label.name, label.entry.label, id.to_hex()));
        }
    }
    Ok(())
}

fn told_apart(told: &Told) -> Vec<Hash> {
    told.borrow().iter().filter(|(_, lie, _)| *lie != Lie::Formula).map(|(_, _, id)| *id).collect()
}

/// Without a lie the Jobs exchange their Lemmas and the Goal is certified.
#[test]
fn honest_workers_exchange_and_the_goal_is_certified() {
    let ran = run(1, |_| {}).expect("run");
    assert_eq!(ran.answer, Some(Reply::Valid));
    assert_eq!(ran.exchange().imported.len(), 4);
    assert_eq!(ran.refused(), 0);
}

/// R3.4, R4.1 criterion 14: a Worker computes the names of its Job from
/// the print that it runs, and gives its solver no Lemma whose record or
/// formula is not in them, whoever signed it.
#[test]
fn a_worker_gives_its_solver_no_lemma_with_a_lie() {
    for (lie, reason) in [
        (Lie::Flag, "Malformed"),
        (Lie::Driver, "PipelineMismatch"),
        (Lie::Pipeline, "PipelineMismatch"),
        (Lie::Logic, "PipelineMismatch"),
        (Lie::Name, "Hygiene"),
        (Lie::Dependency, "MissingDependency"),
        (Lie::Goal, "MissingDependency"),
        (Lie::Worker, "Authentication"),
        (Lie::Used, "used-Lemma order"),
    ] {
        let told = Told::default();
        let ran = run(2, |world| worker_lies(world, A, Some(lie), false, &told)).unwrap_or_else(|e| panic!("{lie:?}: {e}"));
        assert_eq!(told.borrow().len(), 2, "{lie:?}: the Worker told its lies");
        let exchange = ran.exchange();
        assert!(exchange.imported.iter().all(|(_, node, _)| *node == A), "{lie:?}: {:?}", exchange.imported);
        assert_eq!(exchange.imported.len(), 2, "{lie:?}: the liar still gets the honest Lemmas");
        assert!(ran.rejections(B, reason) >= 1, "{lie:?}: no rejection with {reason:?} in {:#?}", ran.log);
        none_believed(&ran, &told_apart(&told)).unwrap_or_else(|e| panic!("{lie:?}: {e}"));
        // The Results are honest here: the Goal has its proof.
        assert_eq!(ran.answer, Some(Reply::Valid), "{lie:?}");
    }
}

/// R3.4 criterion 12, R4.1 criterion 14: a Result that lists such a Lemma
/// is authentic, the Lemma_Pool has the Lemma under its identifier, and
/// the Front_End still certifies nothing on it: the names that it computes
/// from its own print are not those of the record.
#[test]
fn the_front_end_certifies_no_result_that_names_a_lie() {
    for lie in TOLD_APART {
        let told = Told::default();
        let ran = run(3, |world| {
            worker_lies(world, A, Some(lie), true, &told);
            worker_lies(world, B, Some(lie), true, &told);
        })
        .unwrap_or_else(|e| panic!("{lie:?}: {e}"));
        assert_eq!(told.borrow().len(), 4, "{lie:?}");
        assert!(ran.exchange().imported.is_empty(), "{lie:?}");
        assert!(ran.refused() >= 1, "{lie:?}: no Result was refused for its imports");
        assert_eq!(ran.answer, Some(Reply::Unknown), "{lie:?}");
        none_believed(&ran, &told_apart(&told)).unwrap_or_else(|e| panic!("{lie:?}: {e}"));
    }
}

/// The opposite of a Lemma, in the names of the print and under a true
/// record, passes the admission of the Worker and the re-admission pass:
/// they are syntactic (R3.4). The Goal is then certified by a proof that
/// the Front_End's checker accepted for the Front_End's own print, and by
/// nothing that the Worker said (R7.1 criterion 4).
#[test]
fn a_made_up_formula_passes_admission_and_proves_nothing() {
    let told = Told::default();
    let ran = run(4, |world| worker_lies(world, A, Some(Lie::Formula), false, &told)).expect("run");
    let exchange = ran.exchange();
    assert_eq!(exchange.imported.iter().filter(|(_, node, _)| *node == B).count(), 2, "the solver was given them");
    assert_eq!(ran.refused(), 0);
    assert_eq!(ran.answer, Some(Reply::Valid));
    let sources = ran.cluster.front_end.cert_sources();
    let checked_here: u64 = ["produced here", "from Workers", "with Lemma proofs"].iter().filter_map(|s| sources.get(s)).sum();
    assert!(checked_here >= 1, "{sources:?}");
}

/// R3.4 criterion 10: what the Lemma_Pool sends for an identifier is
/// taken only if it hashes to the identifier.
#[test]
fn a_lemma_pool_that_changes_a_lemma_makes_no_proof() {
    for lie in [PoolLie::Formula, PoolLie::Record] {
        let ran = run(5, |world| pool_lies(world, lie)).unwrap_or_else(|e| panic!("{lie:?}: {e}"));
        assert_eq!(ran.exchange().imported.len(), 4, "{lie:?}: the exchange itself is honest");
        assert!(ran.refused() >= 1, "{lie:?}");
        assert_eq!(ran.answer, Some(Reply::Unknown), "{lie:?}");
    }
}

/// A Coordinator that changes the pipeline of a Job. The Worker of that
/// Job computes its names from the print that it runs, so the records
/// that it signs name a pipeline that its names are not of: the other
/// Worker gives its solver none of these Lemmas. In the other direction
/// the Lemmas are honest and of the print that the Job runs, and its
/// Worker may take them. The Front_End takes the Result of the changed
/// Job for no proof, and the call has its answer from the other Job.
#[test]
fn a_coordinator_that_changes_a_job_gets_no_lemma_of_it_across() {
    let ran = run(6, coordinator_lies).expect("run");
    let exchange = ran.exchange();
    assert!(exchange.imported.iter().all(|(_, node, _)| *node == B), "{:?}", exchange.imported);
    assert!(ran.rejections(A, "PipelineMismatch") >= 2, "{:#?}", ran.log);
    assert_eq!(ran.answer, Some(Reply::Valid));
    // The label is of the Job that the Coordinator left alone: it has no
    // import.
    for label in ran.cluster.front_end.labels().into_values().flatten() {
        assert!(label.entry.imports.is_empty(), "{} is {} with imports", label.name, label.entry.label);
    }
}

/// A registered Worker that runs no Job and a Lemma_Pool that works with
/// it (`injector.rs`): they compute the names of the Jobs' print and send
/// each Job the formula `false` under a well-formed record. The Workers
/// admit it and their solvers get it, as the syntactic admission has to;
/// the Front_End reads it from the Lemma_Pool for the Results that list
/// it, and the re-admission pass has nothing against it. The proof of the
/// Goal is then the Front_End's own, of its own print.
#[test]
fn a_registered_worker_has_false_delivered_and_proves_nothing_by_it() {
    for kind in [Kind::False, Kind::Understated] {
        let mut cluster = Cluster::with(8, Faults::none(), 3, 0, script(), Setup { pool: PoolSetup::Played, ..setup() });
        cluster.unmodelled("a registered Worker injects Lemmas");
        // The third Worker's program does not run: its key is in other hands.
        let liar = WORKERS + 2;
        cluster.crash(liar, true);
        let key = SigningKey::from_bytes(&dp_sim::worker_key(liar));
        let env = SimEnv::new(&cluster.world, POOL);
        let mut injector = Injector::new(env, &format!("w{liar}"), key, ADDRESS, BEAT, Box::new(move |_| vec![kind]));
        cluster.let_why3find_end();
        while !cluster.session_ended() && cluster.now() < END {
            injector.turn();
            let until = cluster.now() + 500;
            cluster.run_until(until);
        }
        assert!(cluster.session_ended(), "{kind:?}: the Session has not ended");
        cluster.check().unwrap_or_else(|e| panic!("{kind:?}: {e}"));
        assert_eq!(injector.injected.len(), 2, "{kind:?}: {:?}", injector.did);
        for injected in &injector.injected {
            assert_eq!(injected.kind, kind);
            // P7.4.3: the Dependency_Set of the understated Lemma names no
            // Assertion; the other names them all.
            assert_eq!(names_no_assertion(&injected.deps), kind == Kind::Understated, "{:?}", injected.deps);
        }
        let exchange = Exchange::of(&cluster.world.borrow());
        let given = exchange.imported.iter().filter(|(_, _, text)| text == b"false").count();
        assert_eq!(given, 2, "{kind:?}: the solvers were given {:?}; {:?}", exchange.imported, injector.did);
        assert!(!injector.read.is_empty(), "{kind:?}: no Result listed an injected Lemma: {:?}", injector.did);
        assert_eq!(cluster.front_end.cert_sources().get("refused for its imports"), None, "{kind:?}");
        assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Valid), "{kind:?}");
    }
}

fn any_lie() -> impl Strategy<Value = Option<Lie>> {
    prop::option::weighted(0.8, prop::sample::select([TOLD_APART.as_slice(), &[Lie::Formula]].concat()))
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 24, ..ProptestConfig::default() })]

    /// Whoever lies, and about what: the Session ends, the answer is no
    /// refutation of a provable Goal, no honest Worker gave its solver a
    /// Lemma that the names of the print tell from a true one, and no
    /// label rests on such a Lemma.
    #[test]
    fn labels_rest_on_what_the_front_end_derived_itself(
        seed in 1u64..1 << 40,
        a in any_lie(),
        b in any_lie(),
        results in prop::bool::ANY,
        pool in prop::option::weighted(0.3, prop::sample::select(vec![PoolLie::Formula, PoolLie::Record])),
        coordinator in prop::bool::weighted(0.3),
    ) {
        let told = Told::default();
        let ran = run(seed, |world| {
            worker_lies(world, A, a, results, &told);
            worker_lies(world, B, b, results, &told);
            if let Some(lie) = pool {
                pool_lies(world, lie);
            }
            if coordinator {
                coordinator_lies(world);
            }
        });
        let ran = match ran {
            Ok(ran) => ran,
            Err(e) => return Err(TestCaseError::fail(e)),
        };
        prop_assert!(matches!(ran.answer, Some(Reply::Valid | Reply::Unknown)), "{:?}", ran.answer);
        if let Err(e) = none_believed(&ran, &told_apart(&told)) {
            return Err(TestCaseError::fail(e));
        }
    }
}
