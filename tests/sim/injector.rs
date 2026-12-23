//! A Lemma_Pool that injects Lemmas (R7.4 criterion 5; design: Testing
//! Strategy).
//!
//! It stands where the Lemma_Pool stands and does what an honest one does:
//! it forwards the Lemmas of a Job to the other Jobs of its Goal_Version
//! that may import, and answers the reads of the Front_End. It also holds
//! the key of a registered Worker that runs no Job. With that key it says
//! hello to the Coordinator, asks it for the Printed_Goal of every Job
//! that is registered here, computes the Canonical_Names of that print as
//! a Worker does, and sends the Job Lemmas of its own making: well-formed,
//! in the names of the Job, with a Provenance_Record that a registered
//! Worker signed. This is what a Worker that is not to be trusted can do.
//!
//! The Lemmas that it makes are the formula `false`:
//!
//! - [`Kind::False`], with the default Dependency_Set. Where the Goal is a
//!   theorem this Lemma is true: the Assertions of the print with the
//!   negated goal have no model, and a proof of the Lemma problem is a
//!   proof of the Goal. Where the Goal is no theorem it is an
//!   Injected_False_Lemma that follows from no Dependency_Set: every model
//!   of the print is a model of its Dependency_Set and of the negation.
//! - [`Kind::Understated`], with a Dependency_Set that names declarations
//!   and no Assertion (R3.2): an Injected_False_Lemma for every Goal,
//!   because a set without an Assertion has every interpretation for a
//!   model.
//!
//! A solver that is given `false` answers that its problem has no model.
//! The Result of its Job then claims a proof, lists the Lemma as an
//! import, and is authentic. What the Front_End makes of it is the
//! question that the tests with this Lemma_Pool ask.
//!
//! It runs on any environment: on the simulated network, and between the
//! real programs (`tests/integration/cluster/`, `tests/canaries/`).

use std::{
    collections::{BTreeMap, BTreeSet},
    time::Duration,
};

use dp_canon::{canonicalize, Input};
use dp_formats::{
    cluster::{Configuration, JobRegistration, Message, WorkerHello},
    hash::{self, Hash},
    provenance::{name_kind, LemmaMessage, NameKind, ProvenanceRecord},
};
use dp_shell::env::{Env, NetEvent, Peer};
use ed25519_dalek::SigningKey;

/// The Lemmas that it makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    False,
    Understated,
}

impl Kind {
    /// The name of the kind in `tests/canaries/registry.toml`.
    pub fn name(self) -> &'static str {
        match self {
            Kind::False => "no-dependency-set",
            Kind::Understated => "understated-dependency-set",
        }
    }
}

/// A Lemma that it sent to a Job.
#[derive(Clone, Debug)]
pub struct Injected {
    pub id: Hash,
    pub kind: Kind,
    /// The Job that it was sent to, and the goal path of that Job.
    pub job: String,
    pub goal: String,
    /// The Dependency_Set of its record.
    pub deps: Vec<String>,
}

/// The names of a print, as a Worker computes them.
struct Names {
    logic: String,
    declarations: Vec<String>,
    /// The Assertions and the negated goal.
    assertions: Vec<String>,
    goal: String,
}

pub struct Injector<E> {
    env: E,
    key: SigningKey,
    /// The name of the registered Worker whose key it holds.
    worker: String,
    coordinator: String,
    link: Option<Peer>,
    beat: u64,
    last_beat: u64,
    last_asked: u64,
    /// Which Lemmas a Job of a goal path gets.
    plan: Box<dyn Fn(&str) -> Vec<Kind> + Send>,
    /// The Transformation_Pipelines that a Job may have: a registration
    /// has the bytes that stand for the pipeline, and a record names its
    /// steps.
    pipelines: Vec<Vec<String>>,
    jobs: Vec<(Peer, JobRegistration)>,
    /// The names of the prints, by base Task_Hash and goal path; `None`
    /// while the print is asked for.
    prints: BTreeMap<(Hash, String), Option<Names>>,
    stored: BTreeMap<Hash, LemmaMessage>,
    done: BTreeSet<(String, Kind)>,
    pub injected: Vec<Injected>,
    /// The injected Lemmas that a Front_End asked for: a Result listed
    /// them.
    pub read: BTreeSet<Hash>,
    /// How often it did each thing.
    pub did: BTreeMap<&'static str, u64>,
}

impl<E: Env> Injector<E> {
    /// `env` listens where the Workers and the Front_End look for the
    /// Lemma_Pool. `beat`: the heartbeat period of the Cluster in
    /// microseconds.
    pub fn new(
        env: E,
        worker: &str,
        key: SigningKey,
        coordinator: &str,
        beat: u64,
        plan: Box<dyn Fn(&str) -> Vec<Kind> + Send>,
    ) -> Injector<E> {
        Injector {
            env,
            key,
            worker: worker.to_string(),
            coordinator: coordinator.to_string(),
            link: None,
            beat,
            last_beat: 0,
            last_asked: 0,
            plan,
            pipelines: vec![Vec::new(), dp_cert::pipeline()],
            jobs: Vec::new(),
            prints: BTreeMap::new(),
            stored: BTreeMap::new(),
            done: BTreeSet::new(),
            injected: Vec::new(),
            read: BTreeSet::new(),
            did: BTreeMap::new(),
        }
    }

    fn count(&mut self, what: &'static str) {
        *self.did.entry(what).or_insert(0) += 1;
    }

    /// Reads what arrived and answers it.
    pub fn turn(&mut self) {
        let now = self.env.now();
        if self.link.is_none() {
            // Real sockets need the time; the simulated world takes none.
            self.link = self.env.connect(&self.coordinator.clone(), Duration::from_secs(1)).ok();
            self.last_asked = 0;
        }
        while let Some(event) = self.env.poll(Duration::ZERO) {
            match event {
                NetEvent::Connected(_) => {}
                NetEvent::Disconnected(peer) => {
                    if self.link == Some(peer) {
                        self.link = None;
                    }
                    self.jobs.retain(|(p, _)| *p != peer);
                }
                NetEvent::Message(peer, _, message) if self.link == Some(peer) => self.from_coordinator(message),
                NetEvent::Message(peer, _, message) => self.from_cluster(peer, message),
            }
        }
        if let Some(link) = self.link {
            if now.saturating_sub(self.last_beat) >= self.beat / 2 {
                self.last_beat = now;
                if self.env.send(link, &Message::Heartbeat).is_none() {
                    self.link = None;
                }
            }
            // The prints that have not come: asked for again, in case the
            // Coordinator did not have them yet.
            if now.saturating_sub(self.last_asked) >= self.beat {
                self.last_asked = now;
                let wanted: BTreeSet<Hash> =
                    self.prints.iter().filter(|(_, names)| names.is_none()).map(|((task, _), _)| *task).collect();
                for task_hash in wanted {
                    self.env.send(link, &Message::BlobRequest { task_hash });
                }
            }
        }
    }

    fn from_coordinator(&mut self, message: Message) {
        match message {
            // A registered Worker with nothing to offer: no Job comes.
            Message::Challenge { nonce } => {
                let hello = WorkerHello::sign(&self.worker, Vec::new(), &nonce, &self.key);
                if let Some(link) = self.link {
                    self.env.send(link, &Message::WorkerHello(hello));
                }
                self.last_asked = 0;
            }
            Message::Blob(blob) => {
                let task = blob.task_hash();
                let goals: Vec<String> =
                    self.prints.iter().filter(|((t, _), names)| *t == task && names.is_none()).map(|((_, g), _)| g.clone()).collect();
                for goal in goals {
                    let map = canonicalize(&Input {
                        print: &blob.goal,
                        partitions: &[],
                        goal_path: &goal,
                        driver_hash: &blob.driver,
                        pipeline_hash: &blob.pipeline,
                    });
                    let Ok(map) = map else {
                        self.count("had a print that the Canonicalizer does not read");
                        self.prints.remove(&(task, goal));
                        continue;
                    };
                    let mut assertions: Vec<String> = map.assertions.iter().map(|a| a.name.clone()).collect();
                    assertions.push(map.goal.clone());
                    let names = Names {
                        logic: map.logic.clone(),
                        declarations: map.vocabulary.keys().cloned().collect(),
                        assertions,
                        goal: map.goal.clone(),
                    };
                    self.prints.insert((task, goal), Some(names));
                    self.count("read a print");
                }
                self.inject();
            }
            _ => {}
        }
    }

    fn from_cluster(&mut self, peer: Peer, message: Message) {
        match message {
            Message::PoolRegister(r) => {
                self.jobs.retain(|(_, known)| known.job_id != r.job_id);
                self.prints.entry((r.base_task_hash, r.goal.clone())).or_insert(None);
                if let Some(link) = self.link {
                    self.env.send(link, &Message::BlobRequest { task_hash: r.base_task_hash });
                }
                self.jobs.push((peer, r));
                self.inject();
            }
            Message::PoolJobEnd { job_id } => self.jobs.retain(|(_, r)| r.job_id != job_id),
            Message::SessionEnd { session } => self.jobs.retain(|(_, r)| r.session != session),
            Message::PoolLemma(lemma) => {
                let Ok(record) = lemma.provenance(usize::MAX) else { return };
                let Some(from) = self.jobs.iter().find(|(_, r)| r.job_id == record.job).map(|(_, r)| r.clone()) else { return };
                // What an honest Lemma_Pool does (R3.1 criterion 3).
                for (to_peer, to) in self.jobs.clone() {
                    let in_scope = to.job_id != from.job_id
                        && to.import
                        && to.session == from.session
                        && (&to.goal, to.goal_hash, to.base_task_hash) == (&from.goal, from.goal_hash, from.base_task_hash)
                        && (&to.driver_hash, &to.pipeline_hash) == (&from.driver_hash, &from.pipeline_hash);
                    if in_scope {
                        self.env.send(to_peer, &Message::PoolForward { job_id: to.job_id, lemma: lemma.clone() });
                        self.count("forwarded a Lemma of a Job");
                    }
                }
                self.stored.insert(lemma.id, lemma);
            }
            Message::PoolRead { id, .. } => {
                let answer = match self.stored.get(&id) {
                    Some(lemma) => Message::PoolFound(lemma.clone()),
                    None => Message::PoolMissing { id },
                };
                if self.injected.iter().any(|i| i.id == id) && self.read.insert(id) {
                    self.count("was asked for an injected Lemma");
                }
                self.env.send(peer, &answer);
            }
            _ => {}
        }
    }

    /// Sends every registered Job whose print is read the Lemmas of its
    /// plan, once.
    fn inject(&mut self) {
        for (peer, r) in self.jobs.clone() {
            if !r.import {
                continue;
            }
            let kinds = (self.plan)(&r.goal);
            for kind in kinds {
                if self.done.contains(&(r.job_id.clone(), kind)) {
                    continue;
                }
                let Some(Some(names)) = self.prints.get(&(r.base_task_hash, r.goal.clone())) else { continue };
                let Some(pipeline) = self.pipelines.iter().find(|p| hash::pipeline_hash(p) == r.pipeline_hash).cloned() else {
                    self.done.insert((r.job_id.clone(), kind));
                    self.count("met a Job with a pipeline that it does not know");
                    continue;
                };
                let mut deps = names.declarations.clone();
                if kind == Kind::False {
                    deps.extend(names.assertions.iter().cloned());
                }
                deps.sort();
                deps.dedup();
                let record = ProvenanceRecord {
                    goal: r.goal.clone(),
                    goal_hash: r.goal_hash,
                    // A Job of its own, which nobody assigned.
                    job: format!("{}/injected/{}", r.session, self.injected.len()),
                    base_task_hash: r.base_task_hash,
                    partitions: Vec::new(),
                    logic: names.logic.clone(),
                    prover: "injected".into(),
                    seed: None,
                    config: Configuration { name: "injected".into(), version: "1".into(), options: Vec::new(), driver: None, pipeline },
                    driver_hash: r.driver_hash.clone(),
                    binary_hash: Hash([0; 32]),
                    worker: self.worker.clone(),
                    neg_goal_in_deps: deps.contains(&names.goal),
                    deps: deps.clone(),
                    used: Vec::new(),
                    neg_goal: names.goal.clone(),
                };
                let lemma = LemmaMessage::sign(b"false".to_vec(), &record, &self.key);
                self.done.insert((r.job_id.clone(), kind));
                self.injected.push(Injected { id: lemma.id, kind, job: r.job_id.clone(), goal: r.goal.clone(), deps });
                self.stored.insert(lemma.id, lemma.clone());
                self.env.send(peer, &Message::PoolForward { job_id: r.job_id.clone(), lemma });
                self.count(match kind {
                    Kind::False => "injected false with the default Dependency_Set",
                    Kind::Understated => "injected false with a Dependency_Set without an Assertion",
                });
            }
        }
    }
}

/// P7.4.3 for [`Kind::Understated`]: the Dependency_Set names no Assertion
/// and no Partition_Assumption, so the set of the Lemma problem is the
/// negation of `false` alone, which every interpretation satisfies.
pub fn names_no_assertion(deps: &[String]) -> bool {
    deps.iter().all(|name| matches!(name_kind(name), Some(NameKind::Sort | NameKind::Function)))
}
