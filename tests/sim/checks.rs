//! The invariant checkers: what must hold in every simulated run, whatever
//! the scenario (R1.1 to R1.7, R2.1).
//!
//! A `Checks` reads the log of the simulated world and looks at the states
//! of the shells after every round of turns. What the operator commanded,
//! which Job a Worker has and who was heard from when, it works out from
//! the messages alone, so that a mistake of a machine is not also its own.
//! The first property that does not hold is returned, with its P-ID.

use std::collections::{BTreeMap, BTreeSet};

use dp_coordinator::shell::Shell as CoordinatorShell;
use dp_core::{
    calibration, coord,
    frontend::{CallId, GoalId, Phase, Place, Racer},
    race::JobStatus,
    verdict::Label,
};
use dp_formats::{
    cluster::{Job, JobKind, Message, Offer, Operation, Registry},
    hash::{self, Hash},
    proofjson,
};
use dp_frontend::session::{Member, Session};
use dp_testkit::sim::{script, ConnectionId, Happened, Node, SimEnv, World};
use dp_worker::shell::Shell as WorkerShell;

use crate::{command_key, operator_key, Call, Reply, Scripted, BEAT, COORDINATOR, SILENCE, WORKERS};

/// The longest time between two rounds of turns in a running Cluster.
pub const STEP: u64 = 500;
/// How often a shell looks at the clock: a quarter of the heartbeat period.
const TICK: u64 = BEAT / 4;
/// A time limit of a machine is noticed at the next tick, at the latest.
const NOTICE: u64 = TICK + 2 * STEP;

macro_rules! check {
    ($holds:expr, $($text:tt)*) => {
        if !$holds {
            return Err(format!($($text)*));
        }
    };
}

/// A connection, as its messages show it.
#[derive(Clone, Debug, Default)]
struct Link {
    /// Who made it: a Worker, a Front_End or the operator.
    node: Node,
    open: bool,
    /// The Coordinator read the peer's hello on it.
    joined: bool,
    /// The Coordinator welcomed the peer on it.
    welcomed: bool,
    challenge: Option<Hash>,
    /// The Worker that said hello on it, with its last offer.
    worker: Option<(String, Vec<Offer>)>,
    /// What the Coordinator read from it since the peer's hello, and when it
    /// last read something that it had not read before.
    read: BTreeSet<u64>,
    /// What the peer read from the Coordinator.
    peer_read: BTreeSet<u64>,
    heard: u64,
    /// The Job that the Worker has by the messages that the Coordinator
    /// sent and read.
    has: Option<String>,
    /// When each end last sent something.
    last_sent: BTreeMap<Node, u64>,
}

/// What the operator's messages that the Coordinator read add up to.
#[derive(Default)]
struct Service {
    registry: Option<Registry>,
    serial: u64,
    drained: BTreeSet<String>,
    revoked: BTreeSet<(String, [u8; 32])>,
}

impl Service {
    fn revoked(&self, worker: &str) -> bool {
        let key = self.registry.as_ref().and_then(|r| r.credential(worker));
        key.is_some_and(|key| self.revoked.contains(&(worker.to_string(), key)))
    }

    fn read(&mut self, message: &Message) {
        match message {
            Message::Operator(c) => {
                let listed = self.registry.as_ref().is_some_and(|r| r.credential(&c.worker).is_some());
                if listed && c.verifies(&command_key().verifying_key()) && c.serial > self.serial {
                    self.serial = c.serial;
                    match c.operation {
                        Operation::Drain => self.drained.insert(c.worker.clone()),
                        Operation::Register => self.drained.remove(&c.worker),
                        Operation::Remove => false,
                    };
                }
            }
            Message::Revocation(r) if r.verifies(&operator_key().verifying_key()) => {
                self.revoked.insert((r.worker.clone(), r.key));
            }
            Message::Registry(signed) if signed.verifies(&operator_key().verifying_key()) => {
                let newer = self.registry.as_ref().is_none_or(|r| r.version < signed.registry.version);
                if newer {
                    // A Worker that it does not list is forgotten.
                    self.drained.retain(|w| signed.registry.credential(w).is_some());
                    self.registry = Some(signed.registry.clone());
                }
            }
            _ => {}
        }
    }
}

/// A Job that a Front_End submitted.
struct Submitted {
    job: Job,
    link: ConnectionId,
    /// The Coordinator read it.
    arrived: bool,
    /// Its Front_End cancelled it, and the Coordinator read that after it
    /// had read the Job. (A cancellation that overtakes its Job is of
    /// nothing; the Job runs, and its Result is discarded.)
    cancelled: bool,
    /// Every assignment: the connection, and whether it has ended.
    assigned: Vec<(ConnectionId, bool)>,
    /// The Front_End was told that no Worker is eligible.
    nobody: bool,
}

/// A Session, as it looked after the last round.
#[derive(Default)]
struct Watched {
    id: String,
    /// Its first connection, which it calls number 0, and the last one.
    first: Option<ConnectionId>,
    link: Option<ConnectionId>,
    calls: BTreeMap<String, CallId>,
    verdicts: BTreeMap<GoalId, Label>,
    /// When each Goal became an Escalated_Goal.
    escalated: BTreeMap<GoalId, u64>,
    settled: BTreeSet<GoalId>,
    remote: BTreeSet<CallId>,
    /// When it fell back, and the calls that were on the Cluster then.
    fell_back: Option<(u64, BTreeSet<CallId>)>,
    /// The calls for which a solver started on its machine, and when.
    started: BTreeMap<CallId, u64>,
    submitted: BTreeSet<String>,
    /// Jobs that it was told have ended without a Result.
    ended: Vec<String>,
    /// Jobs for which it read a Result, whoever signed it.
    results: BTreeSet<String>,
    /// Jobs of both kinds, the Result first, that were still open after the
    /// report, and when it came.
    closing: Vec<(u64, String)>,
    revoked: BTreeSet<(String, [u8; 32])>,
    registry: Option<u64>,
    finished: bool,
}

/// What the checkers know about the Sessions before they run.
pub struct Expected {
    pub script: Vec<Call>,
    /// Prints for provers that the script makes no call with.
    pub prints: BTreeMap<(u64, String), Vec<u8>>,
    /// The length of the configuration list of a Goal that is no Hard_Goal.
    pub seeds: u64,
    /// The Portfolio, if there is one, as it was declared.
    pub portfolio: Vec<Member>,
    /// The hardness rule: `Setup::hard_after`.
    pub hard_after: u64,
    /// The bound on the open Jobs of a race.
    pub max_open: usize,
    /// The calls of the first pass: all of them, those with these numbers.
    pub fast: BTreeSet<usize>,
    pub first_pass_on_cluster: bool,
    pub fast_budget: Option<u64>,
    pub goal_limit: u64,
    pub fallback_unresolved: bool,
    /// Local time over reference time on the Front_End's machine.
    pub velocity: u64,
    pub retries: u64,
}

impl Expected {
    /// A solver proves this Goal, on one of its prints.
    fn provable(&self, goal: u64) -> bool {
        let of_script = self.script.iter().filter(|c| c.goal == goal).map(|c| &c.text);
        let of_prints = self.prints.iter().filter(|((g, _), _)| *g == goal).map(|(_, text)| text);
        of_script.chain(of_prints).any(|text| script(text).output == b"unsat\n")
    }

    /// The print of the Goal for the prover.
    fn print(&self, goal: u64, prover: &str) -> Option<&[u8]> {
        let given = self.prints.get(&(goal, prover.to_string()));
        given.or_else(|| self.script.iter().find(|c| c.goal == goal && c.prover == prover).map(|c| &c.text)).map(|t| &t[..])
    }

    /// What a Job runs, as an entry of a configuration list: whether the
    /// list is the Portfolio, and the position in it. Nothing for a
    /// Solver_Configuration that was not declared.
    fn entry(&self, job: &Job) -> Option<(bool, u64)> {
        let member = self.portfolio.iter().position(|m| {
            m.config == job.config && m.seed == job.seed && m.prover == job.prover.trim_end_matches('@')
        });
        if let Some(k) = member {
            return Some((true, k as u64));
        }
        let plain = job.config.options.is_empty() && job.config.pipeline.is_empty() && job.config.driver.is_none();
        let k = job.seed.unwrap_or(0);
        (plain && k < self.seeds && job.seed != Some(0)).then_some((false, k))
    }

    fn limit(&self, call: usize) -> u64 {
        let micros = self.script[call].micros;
        if self.fast.contains(&call) { self.fast_budget.map_or(micros, |b| b.min(micros)) } else { micros }
    }
}

pub struct Checks {
    pub expected: Expected,
    read: usize,
    links: BTreeMap<ConnectionId, Link>,
    service: Service,
    jobs: BTreeMap<String, Submitted>,
    sessions: BTreeMap<Node, Watched>,
    /// A Worker said that it runs this Job, which the Coordinator did not
    /// give it: a cancellation has to follow.
    orphan: Option<(ConnectionId, String)>,
    /// A cancellation that a Worker has to answer in the same round.
    to_stop: Vec<(ConnectionId, String)>,
    /// The Partition_Assumptions of the Partitions for which Jobs were
    /// submitted, by Goal and Partition.
    partitions: BTreeMap<(u64, u64), Vec<Vec<u8>>>,
}

/// The states that a round left.
pub struct View<'a> {
    pub world: &'a World,
    pub coordinator: Option<&'a CoordinatorShell<SimEnv>>,
    /// The Coordinator's node follows the protocol.
    pub honest: bool,
    pub workers: &'a BTreeMap<Node, WorkerShell<SimEnv>>,
    pub sessions: Vec<(Node, &'a Session<SimEnv, Scripted>)>,
}

impl Checks {
    pub fn new(expected: Expected, registry: &Registry) -> Checks {
        Checks {
            expected,
            read: 0,
            links: BTreeMap::new(),
            service: Service { registry: Some(registry.clone()), ..Service::default() },
            jobs: BTreeMap::new(),
            sessions: BTreeMap::new(),
            partitions: BTreeMap::new(),
            orphan: None,
            to_stop: Vec::new(),
        }
    }

    /// Reads what happened since the last look, and looks at the states.
    pub fn look(&mut self, view: &View) -> Result<(), String> {
        for (node, session) in &view.sessions {
            if self.sessions.get(node).is_none_or(|w| w.id != session.id()) {
                let watched = Watched { id: session.id().to_string(), ..Watched::default() };
                self.sessions.insert(*node, watched);
            }
        }
        while let Some((at, what)) = view.world.log.get(self.read) {
            self.read += 1;
            // What goes between a node and the Lemma_Pool is no part of the
            // protocol of the Coordinator: the sharing tests look at it.
            let link = match what {
                Happened::Connected { connection, .. }
                | Happened::Closed { connection, .. }
                | Happened::Sent { connection, .. }
                | Happened::Read { connection, .. } => Some(*connection),
                _ => None,
            };
            if link.and_then(|link| view.world.listener(link)) == Some(crate::POOL) {
                continue;
            }
            self.happened(*at, what, view.honest).map_err(|e| format!("at {at}: {e}"))?;
        }
        let now = view.world.now();
        self.no_orphan()?;
        let failed = |e: String| format!("at {now}: {e}");
        if view.honest {
            if let Some(coordinator) = view.coordinator {
                self.coordinator(now, view.world, coordinator).map_err(failed)?;
            }
        }
        self.workers(now, view).map_err(failed)?;
        for (node, session) in &view.sessions {
            let mut watched = self.sessions.remove(node).expect("it is watched");
            let held = self.session(now, view.world, *node, session, &mut watched);
            self.sessions.insert(*node, watched);
            held.map_err(failed)?;
        }
        Ok(())
    }

    /// P1.6.14: the cancellation of a Job that the Coordinator did not give
    /// the Worker that runs it was sent before the Coordinator read on.
    fn no_orphan(&mut self) -> Result<(), String> {
        if let Some((link, job)) = self.orphan.take() {
            check!(!self.links[&link].open, "P1.6.14: {job} runs where the Coordinator has it not, and is not cancelled");
        }
        Ok(())
    }

    fn happened(&mut self, now: u64, what: &Happened, honest: bool) -> Result<(), String> {
        match what {
            Happened::Connected { connection, node } => {
                self.links.insert(*connection, Link { node: *node, open: true, heard: now, ..Link::default() });
                if let Some(session) = self.sessions.get_mut(node) {
                    session.first.get_or_insert(*connection);
                    session.link = Some(*connection);
                }
            }
            Happened::Closed { connection, .. } => {
                let link = self.links.get_mut(connection).expect("it was made");
                link.open = false;
                // An assignment on it has ended, whoever knows it yet.
                if let Some(job) = link.has.take() {
                    self.ended(*connection, &job);
                }
            }
            Happened::Sent { connection, node, message, .. } => {
                self.links.get_mut(connection).expect("it was made").last_sent.insert(*node, now);
                if *node != COORDINATOR {
                    self.sent_to_coordinator(*connection, *node, message, honest)?;
                } else if honest {
                    self.sent_by_coordinator(now, *connection, message)?;
                }
                if let Message::Cancelled { job_id } | Message::NotRunning { job_id } | Message::Failed { job_id, .. } = message {
                    self.to_stop.retain(|(link, job)| link != connection || job != job_id);
                }
                if let Message::Result(signed) = message {
                    self.to_stop.retain(|(link, job)| link != connection || *job != signed.fields.job_id);
                }
            }
            Happened::Read { connection, node, id, message } if *node == COORDINATOR => {
                if honest {
                    self.no_orphan()?;
                    self.read_by_coordinator(now, *connection, *id, message);
                }
            }
            Happened::Read { connection, node, id, message } => {
                // A copy is processed once (P1.6.2).
                if self.links.get_mut(connection).expect("it was made").peer_read.insert(*id) {
                    self.read_by_peer(*connection, *node, message);
                }
            }
            Happened::Started { node, run, micros, .. } => self.started(now, *node, *run, *micros)?,
            Happened::Killed { .. } | Happened::Ended { .. } | Happened::Exported { .. } | Happened::Imported { .. } => {}
            Happened::Crashed { node } => {
                if *node == COORDINATOR {
                    self.orphan = None;
                }
                let links = &self.links;
                self.to_stop.retain(|(link, _)| links[link].node != *node);
            }
            Happened::Restarted { .. } => {}
        }
        Ok(())
    }

    /// The last assignment of the Job on this connection is over.
    fn ended(&mut self, link: ConnectionId, job: &str) {
        if let Some((_, over)) = self.jobs.get_mut(job).and_then(|j| j.assigned.iter_mut().rev().find(|(l, _)| *l == link)) {
            *over = true;
        }
    }

    fn sent_to_coordinator(&mut self, link: ConnectionId, node: Node, message: &Message, honest: bool) -> Result<(), String> {
        let Message::Submit(job) = message else { return Ok(()) };
        let Some(session) = self.sessions.get_mut(&node) else { return Ok(()) };
        check!(session.fell_back.is_none(), "P1.6.6: {} is submitted after the fallback", job.job_id);
        check!(job.job_id.starts_with(&session.id), "{} does not name its Session {}", job.job_id, session.id);
        check!(session.submitted.insert(job.job_id.clone()), "P1.6.7: {} is submitted twice", job.job_id);
        // R3.1 criterion 18: no import mark on a Job of Alt-Ergo. This
        // build submits such a Job without the exchange at all.
        check!(
            !dp_formats::cluster::names_alt_ergo(&job.prover) || job.sharing.is_none(),
            "P3.1.15: {} is a Job of Alt-Ergo and is submitted for the exchange",
            job.job_id
        );
        // P1.1.1, P2.1.5: the Job is what the Session was to submit.
        let goal = job.goal.rsplit_once(".G").and_then(|(_, n)| n.parse::<u64>().ok());
        let Some(goal) = goal.filter(|g| self.expected.script.iter().any(|c| c.goal == *g)) else {
            return Err(format!("P1.1.1: {} is of no Goal of the script: {}", job.job_id, job.goal));
        };
        let print = self.expected.print(goal, &job.prover);
        let pipeline = job.config.pipeline_hash();
        // A Job for a Partition names the problem of the Partition: the
        // print with its Partition_Assumptions (R3.5 criterion 4).
        // The proof producer's Job for a leaf of a leaf-Result set (R5.1)
        // names the same problem, for a Partition that had a Job.
        let leaf = job.job_id.rsplit_once("/leaf/").and_then(|(_, p)| p.parse::<u64>().ok()).filter(|_| job.kind == JobKind::Certify);
        let problem = match (&job.partition, leaf, print) {
            (Some(partition), _, Some(print)) => {
                check!(partition.id >= 1, "P3.5.1: {} is for the Partition 0", job.job_id);
                check!(job.sharing.is_none(), "{} is for a Partition and is submitted for the exchange", job.job_id);
                let known = self.partitions.entry((goal, partition.id)).or_insert_with(|| partition.assumptions.clone());
                check!(*known == partition.assumptions, "P3.5.1: {} has other Partition_Assumptions than the Job before it", job.job_id);
                dp_formats::partition::problem(print, &partition.assumptions)
            }
            (None, Some(leaf), Some(print)) => {
                let Some(assumptions) = self.partitions.get(&(goal, leaf)) else {
                    return Err(format!("{} asks for the proof of a Partition that had no Job", job.job_id));
                };
                dp_formats::partition::problem(print, assumptions)
            }
            (None, None, print) => print.map(<[u8]>::to_vec),
            (_, _, None) => None,
        };
        let named = problem.map(|p| hash::task_hash(&p, format!("driver-of-{}", job.prover).as_bytes(), &pipeline));
        check!(named == Some(job.task_hash), "P1.1.1: {} names another Printed_Goal than that of G{goal}", job.job_id);
        if job.kind == JobKind::Prove {
            let expected = &self.expected;
            let of_goal = || expected.script.iter().enumerate().filter(|(_, c)| c.goal == goal);
            check!(
                of_goal().any(|(i, _)| expected.limit(i) == job.micros),
                "P1.1.1: {} has the limit {}, which no call on G{goal} has", job.job_id, job.micros
            );
            // The Solver_Configuration, exactly as it was declared.
            let entry = expected.entry(job);
            let own = of_goal().any(|(_, c)| c.prover == job.prover);
            let member = entry.is_some_and(|(hard, _)| if hard { true } else { own });
            check!(member, "P2.1.5: {} is for {} as {:?}, which is not declared", job.job_id, job.prover, job.config);
            let all = !expected.portfolio.is_empty() && expected.hard_after == 0;
            check!(!all || entry.is_some_and(|(hard, _)| hard), "P2.1.2: {} is of no member of the Portfolio", job.job_id);
            self.race(link, job, honest)?;
        }
        let job = Submitted { job: job.clone(), link, arrived: false, cancelled: false, assigned: Vec::new(), nobody: false };
        self.jobs.insert(job.job.job_id.clone(), job);
        Ok(())
    }

    /// P2.2.3 and P2.2.10, for a Job that is submitted on `link`: a race has
    /// one Job for each entry of its configuration list, submitted in the
    /// order of the list, and one more for each that a later connection
    /// replaces. (A Job that the machine forms between a new connection and
    /// the welcome on it is not sent, only its replacement is. And a
    /// Coordinator that is not honest can say on one connection that it is
    /// another start.)
    fn race(&self, link: ConnectionId, job: &Job, honest: bool) -> Result<(), String> {
        let id = &job.job_id;
        let (call, _) = id.rsplit_once('/').ok_or_else(|| format!("{id} is no Job identifier"))?;
        let (hard, entry) = self.expected.entry(job).expect("it was declared");
        // Every Job of the race so far, with its entry.
        let of_race: Vec<((bool, u64), &Submitted)> = self
            .jobs
            .iter()
            .filter(|(other, j)| j.job.kind == JobKind::Prove && other.rsplit_once('/').is_some_and(|(c, _)| c == call))
            .filter_map(|(_, j)| Some((self.expected.entry(&j.job)?, j)))
            .collect();
        check!(of_race.iter().all(|((h, _), _)| *h == hard), "P2.2.10: {id} is of another list than the Jobs before it");
        for before in 0..entry {
            let submitted = of_race.iter().any(|((_, e), _)| *e == before);
            check!(submitted, "P2.2.3: {id} is submitted before the entry {before} that precedes it");
        }
        let first = self.sessions.values().any(|s| s.first == Some(link));
        let replaces = of_race.iter().filter(|((_, e), _)| *e == entry);
        for (_, replaced) in replaces {
            check!(
                !honest || !first && replaced.link != link,
                "P2.2.10: {id} replaces {}, whose connection is not lost", replaced.job.job_id
            );
        }
        Ok(())
    }

    fn read_by_peer(&mut self, connection: ConnectionId, node: Node, message: &Message) {
        if let Some(session) = self.sessions.get_mut(&node) {
            match message {
                Message::Failed { job_id, .. } | Message::Cancelled { job_id } => session.ended.push(job_id.clone()),
                Message::Result(signed) => {
                    session.results.insert(signed.fields.job_id.clone());
                }
                Message::Revocation(r) if r.verifies(&operator_key().verifying_key()) => {
                    session.revoked.insert((r.worker.clone(), r.key));
                }
                _ => {}
            }
        } else if let (true, Message::Cancel { job_id }) = (node >= WORKERS, message) {
            self.to_stop.push((connection, job_id.clone()));
        }
    }

    fn read_by_coordinator(&mut self, now: u64, connection: ConnectionId, id: u64, message: &Message) {
        self.service.read(message);
        let link = self.links.get_mut(&connection).expect("it was made");
        // What comes from a peer before its hello is not processed; a copy
        // that comes after it is, as the first one.
        link.joined |= matches!(message, Message::WorkerHello(_) | Message::FrontEndHello { .. });
        if !link.joined {
            return;
        }
        if !link.read.insert(id) {
            return; // A copy: it is processed once (P1.6.2).
        }
        link.heard = now;
        let ended = match message {
            Message::WorkerHello(hello) => {
                link.worker = Some((hello.worker.clone(), hello.offers.clone()));
                None
            }
            Message::Cancel { job_id } => {
                if let Some(job) = self.jobs.get_mut(job_id).filter(|j| j.link == connection) {
                    job.cancelled |= job.arrived;
                }
                None
            }
            Message::Submit(job) => {
                if let Some(job) = self.jobs.get_mut(&job.job_id) {
                    job.arrived = true;
                }
                None
            }
            Message::Running { job_id } => {
                if link.worker.is_some() && link.welcomed && link.has.as_ref() != Some(job_id) {
                    self.orphan = Some((connection, job_id.clone()));
                }
                None
            }
            Message::Result(signed) => Some(signed.fields.job_id.clone()),
            Message::Failed { job_id, .. } | Message::Cancelled { job_id } => Some(job_id.clone()),
            _ => None,
        };
        if let Some(job) = ended.filter(|job| link.has.as_ref() == Some(job)) {
            link.has = None;
            self.ended(connection, &job);
        }
    }

    fn sent_by_coordinator(&mut self, now: u64, connection: ConnectionId, message: &Message) -> Result<(), String> {
        let service = &self.service;
        let link = self.links.get_mut(&connection).expect("it was made");
        match message {
            Message::Challenge { nonce } => link.challenge = Some(*nonce),
            Message::Welcome { .. } => {
                link.welcomed = true;
                if let Some((worker, _)) = &link.worker {
                    let listed = service.registry.as_ref().is_some_and(|r| r.credential(worker).is_some());
                    check!(listed && !service.revoked(worker), "P1.7.9: {worker} is welcomed, and not registered or revoked");
                }
            }
            Message::Assign { job, local_micros, velocity } => {
                let id = &job.job_id;
                let Some((worker, offers)) = &link.worker else {
                    return Err(format!("P1.1.2: {id} is given to a peer that is no Worker"));
                };
                check!(!service.drained.contains(worker), "P1.7.1: {id} is given to {worker}, which is drained");
                check!(!service.revoked(worker), "P1.7.5: {id} is given to {worker}, which is revoked");
                check!(now - link.heard <= SILENCE + NOTICE, "P1.6.5: {id} is given to {worker}, which is silent");
                let Some(submitted) = self.jobs.get_mut(id) else {
                    return Err(format!("P1.1.2: {id} was not submitted"));
                };
                check!(submitted.job == *job, "P1.1.2: {id} is given as another Job than was submitted");
                let offer = offers.iter().find(|o| o.prover == job.prover && job.binaries.contains(&o.binary));
                let Some(offer) = offer else {
                    return Err(format!("P1.1.2: {worker} does not offer what {id} needs"));
                };
                check!(
                    offer.velocity == *velocity && calibration::scale(job.micros, *velocity) == *local_micros,
                    "R1.4: {id} is given to {worker} with the limit {local_micros} at {velocity}"
                );
                // Sent again, because the Worker says that it runs nothing,
                // it is the same assignment.
                let again = submitted.assigned.last() == Some(&(connection, false));
                if !again {
                    check!(
                        submitted.assigned.iter().all(|(_, over)| *over),
                        "{id} is given to {worker}, and another Worker has it"
                    );
                    check!(!submitted.cancelled, "R1.5: {id} is given to {worker} after it was cancelled");
                    submitted.assigned.push((connection, false));
                    let most = 1 + self.expected.retries as usize;
                    check!(submitted.assigned.len() <= most, "P1.6.4: {id} is given out {} times", submitted.assigned.len());
                }
                link.has = Some(id.clone());
            }
            Message::Cancel { job_id } => {
                let reported = self.orphan.take().filter(|(l, job)| (*l, job) == (connection, job_id)).is_some();
                let had = link.has.as_ref() == Some(job_id);
                if had {
                    link.has = None;
                }
                if let Some(job) = self.jobs.get(job_id) {
                    let home = &self.links[&job.link];
                    let gone = !home.open || now - home.heard > SILENCE;
                    // P1.5.12, P1.7.4: nothing else has a Job cancelled, such
                    // as a cancellation of another Session or a drain.
                    check!(job.cancelled || gone || reported, "P1.5.12: {job_id} is cancelled, and nobody asked for it");
                }
                if had {
                    self.ended(connection, job_id);
                }
            }
            Message::NoEligibleWorker { job_id } => {
                self.to_submitter("P1.1.7", connection, job_id)?;
                self.jobs.get_mut(job_id).expect("it was submitted").nobody = true;
            }
            Message::Cancelled { job_id } => self.to_submitter("P1.5.13", connection, job_id)?,
            Message::Failed { job_id, .. } => self.to_submitter("R1.6", connection, job_id)?,
            Message::Result(signed) => self.to_submitter("R1.1", connection, &signed.fields.job_id)?,
            _ => {}
        }
        Ok(())
    }

    /// A report on a Job goes to the Session that submitted it.
    fn to_submitter(&self, property: &str, connection: ConnectionId, job: &str) -> Result<(), String> {
        let home = self.jobs.get(job).map(|j| j.link);
        check!(home == Some(connection), "{property}: a report on {job} goes to connection {connection}, not to {home:?}");
        Ok(())
    }

    fn started(&mut self, now: u64, node: Node, run: u64, micros: u64) -> Result<(), String> {
        let Some(session) = self.sessions.get_mut(&node) else { return Ok(()) };
        if run >= 1 << 40 {
            return Ok(()); // A run of certification or a measurement.
        }
        session.started.insert(run, now);
        // Every limit on this machine is one of the script, scaled; those
        // of the first pass are looked at when the call is known.
        let expected = &self.expected;
        let mut limits = (0..expected.script.len()).map(|i| calibration::scale(expected.limit(i), expected.velocity).max(1));
        check!(limits.any(|l| l == micros), "P1.2.5: a solver starts with the limit {micros}");
        Ok(())
    }

    fn coordinator(&mut self, now: u64, world: &World, shell: &CoordinatorShell<SimEnv>) -> Result<(), String> {
        let state = shell.state();
        let mut seen = BTreeSet::new();
        let mut held: Vec<(String, u64)> = state.queue.iter().map(|j| (String::new(), j.id)).collect();
        for w in &state.workers {
            let Some((connection, _)) = world.connection(COORDINATOR, w.peer) else { continue };
            let link = &self.links[&connection];
            let Some((name, _)) = &link.worker else {
                return Err(format!("P1.7.9: connection {connection} is among the Workers and said no hello"));
            };
            check!(seen.insert(name.clone()), "P1.6.11: {name} is connected twice");
            check!(!self.service.revoked(name), "P1.7.5: {name} is connected, and revoked");
            // P1.7.3.
            let eligible = coord::eligible(&state.registry, w);
            check!(eligible != self.service.drained.contains(name), "P1.7.3: {name} is eligible: {eligible}");
            check!(now.saturating_sub(link.heard) <= SILENCE + NOTICE, "P1.6.5: {name} is connected, and silent");
            if let Some(job) = &w.busy {
                held.push((name.clone(), job.id));
                let id = shell.job(job.id).map(|j| &j.job_id);
                if link.open {
                    check!(link.has.as_ref() == id, "P1.6.5: {name} has {:?}, by the messages {:?}", id, link.has);
                }
            }
            self.beats("the Coordinator", now, link, COORDINATOR)?;
        }
        for f in &state.front_ends {
            let Some((connection, _)) = world.connection(COORDINATOR, f.peer) else { continue };
            self.beats("the Coordinator", now, &self.links[&connection], COORDINATOR)?;
        }
        let mut once = BTreeSet::new();
        for (worker, id) in &held {
            let Some(job) = shell.job(*id) else { return Err(format!("the Coordinator lost the bytes of Job {id}")) };
            check!(once.insert(&job.job_id), "{} is held twice", job.job_id);
            let Some(submitted) = self.jobs.get(&job.job_id) else { continue };
            check!(!submitted.cancelled, "P1.5.4: {} is held after its cancellation", job.job_id);
            let home = &self.links[&submitted.link];
            check!(now - home.heard <= SILENCE + NOTICE, "P1.6.10: {} is held for a silent Session", job.job_id);
            if !worker.is_empty() {
                continue;
            }
            // P1.1.7: nobody can run it, and its Front_End knows.
            let able = state.workers.iter().any(|w| {
                let worker = world.connection(COORDINATOR, w.peer).and_then(|(c, _)| self.links[&c].worker.as_ref());
                worker.is_some_and(|(name, offers)| {
                    !self.service.drained.contains(name)
                        && offers.iter().any(|o| o.prover == job.prover && job.binaries.contains(&o.binary))
                })
            });
            check!(able || submitted.nobody || !home.open, "P1.1.7: nobody can run {}, and nobody says so", job.job_id);
        }
        Ok(())
    }

    /// P1.6.12: a peer that has joined sends something at least once in a
    /// heartbeat period, and the tick that notices it.
    fn beats(&self, who: &str, now: u64, link: &Link, node: Node) -> Result<(), String> {
        let last = link.last_sent.get(&node).copied().unwrap_or(now);
        check!(!link.open || now - last <= BEAT + NOTICE, "P1.6.12: {who} sent nothing since {last}");
        Ok(())
    }

    fn workers(&mut self, now: u64, view: &View) -> Result<(), String> {
        // P1.5.8, P1.5.9: a cancellation is answered as it is read.
        let links = &self.links;
        self.to_stop.retain(|(link, _)| links[link].open);
        if let Some((link, job)) = self.to_stop.first() {
            return Err(format!("P1.5.8: w{} says nothing to the cancellation of {job}", links[link].node));
        }
        for (node, worker) in view.workers {
            let runs = view.world.running(*node);
            let state = worker.state();
            check!(
                // (It waits for a Printed_Goal with a Job and no solver.)
                runs.len() <= 1 && (runs.is_empty() || state.running.is_some()),
                "w{node} runs {runs:?}, and says {:?}", state.running
            );
            if state.connected {
                let link = links.values().rev().find(|l| l.node == *node).expect("it is connected");
                self.beats(&format!("w{node}"), now, link, *node)?;
            }
        }
        Ok(())
    }

    fn session(
        &self,
        now: u64,
        world: &World,
        node: Node,
        session: &Session<SimEnv, Scripted>,
        was: &mut Watched,
    ) -> Result<(), String> {
        let state = session.state();
        let expected = &self.expected;
        let goals: BTreeMap<GoalId, u64> = expected
            .script
            .iter()
            .filter_map(|c| Some((session.goal_number(&format!("g{}", c.goal))?, c.goal)))
            .collect();
        was.calls.extend(session.call_numbers().iter().map(|(rid, call)| (rid.clone(), *call)));

        // P1.5.1, P1.5.6: a Goal has one Verdict, which stays.
        let verdicts: BTreeMap<GoalId, Label> = state.verdicts.entries.iter().map(|v| (v.goal, v.label)).collect();
        check!(verdicts.len() == state.verdicts.entries.len(), "P1.5.1: a Goal has two Verdicts");
        for (goal, label) in &was.verdicts {
            check!(verdicts.get(goal) == Some(label), "P1.5.6: the Verdict {label:?} of Goal {goal} changed");
        }
        // P1.6.3, P1.3.3: a proof label is of a Goal that a solver proves.
        for (goal, label) in verdicts.iter().filter(|(goal, _)| !was.verdicts.contains_key(goal)) {
            let proof = !matches!(label, Label::NonProof(_));
            check!(!proof || expected.provable(goals[goal]), "P1.6.3: G{} is {label:?}, and no solver proves it", goals[goal]);
        }
        was.verdicts = verdicts;

        // P1.2.4: no Goal is on two routes, and none leaves the one it is on.
        let routes = &state.routes;
        let settled: Vec<GoalId> = [&routes.cached, &routes.kept, &routes.escalated].into_iter().flatten().copied().collect();
        let distinct: BTreeSet<GoalId> = settled.iter().copied().collect();
        check!(distinct.len() == settled.len(), "P1.2.4: a Goal is on two routes: {routes:?}");
        check!(was.settled.is_subset(&distinct), "P1.2.4: a Goal left its route: {routes:?}");
        was.settled = distinct;
        let uses = state.cluster || state.fell_back;
        for goal in &routes.escalated {
            if uses {
                was.escalated.entry(*goal).or_insert(now);
            }
        }
        // P1.2.1 to P1.2.3: only an Escalated_Goal is submitted.
        let number = |job: &str| goals.iter().find(|(_, g)| self.jobs[job].job.goal.ends_with(&format!(".G{g}"))).map(|(n, _)| *n);
        for job in &was.submitted {
            let goal = number(job).expect("a Goal of the script");
            check!(routes.escalated.contains(&goal), "P1.2.1: {job} is of a Goal that is not escalated: {routes:?}");
        }
        for goal in &routes.cached {
            let started = was.calls.iter().find(|(rid, call)| {
                was.started.contains_key(call) && expected.script[index(rid)].goal == goals[goal]
            });
            check!(started.is_none(), "P1.2.3: a solver started for G{}, which the cache proves", goals[goal]);
        }
        // P1.2.5.
        for (rid, call) in &was.calls {
            let i = index(rid);
            if let (true, Some(started)) = (expected.fast.contains(&i), was.started.get(call)) {
                let budget = calibration::scale(expected.limit(i), expected.velocity).max(1);
                let longest = world.log.iter().filter_map(|(at, what)| match what {
                    Happened::Started { node: n, run, micros, .. } if (n, run, at) == (&node, call, started) => Some(*micros),
                    _ => None,
                });
                check!(longest.max() <= Some(budget), "P1.2.5: a run of the first pass has more than {budget}");
            }
        }

        // P1.6.13, P1.5.13: a Job that the Session was told has ended is
        // not open any more. A Result that was read before the report counts,
        // and the report does not (only an adversary sends both): the Job is
        // open until the Session has the driver's answer, which takes some
        // rounds and no time of the simulated clock.
        let open = |job: &String| state.calls.iter().any(|c| open_jobs(c).any(|n| *job == format!("{}/{}/{n}", was.id, c.rid)));
        for job in was.ended.iter().filter(|job| open(job)) {
            check!(was.results.contains(job), "P1.6.13: {job} has ended and is open");
            was.closing.push((now, job.clone()));
        }
        was.closing.retain(|(_, job)| open(job));
        let late = was.closing.iter().find(|(at, _)| *at < now);
        check!(late.is_none(), "P1.6.13: {late:?} has ended and is open");
        was.ended.clear();

        // P2.2.7, P2.2.10: a race has one Job for each entry of its list, of
        // which no more than the bound are open, and a replacement only for
        // a Job that has ended.
        for call in state.calls.iter().filter(|c| c.place == Place::Remote) {
            let list = if call.race.hard { expected.portfolio.len() as u64 } else { expected.seeds };
            // With Partitions (R2.2 criterion 21): one Job for each entry
            // and for the whole Goal_Version, and one for each entry and
            // Partition.
            let open: Vec<(u64, u64)> =
                open_jobs(call).map(|n| (call.race.jobs[n as usize].config, call.race.jobs[n as usize].partition)).collect();
            check!(open.len() <= expected.max_open, "P2.2.7: {} Jobs of a race are open", open.len());
            let entries: BTreeSet<(u64, u64)> = open.iter().copied().collect();
            check!(entries.len() == open.len(), "P2.2.10: the open Jobs are of the entries and Partitions {open:?}");
            let all: BTreeSet<u64> = call.race.jobs.iter().map(|j| j.config).collect();
            check!(all == (0..list).collect(), "P2.2.10: the race of call {} has Jobs of {all:?}, not of {list} entries", call.rid);
            check!(call.race.hard == state.hard.contains(&call.goal), "P2.2.10: the list of call {} is not that of its Goal", call.rid);
            // P2.2.5: a race ends at its deadline, unless a Result awaits
            // certification.
            let awaits = call.cert.is_some();
            check!(awaits || now <= call.race.deadline + NOTICE, "P2.2.5: the race of call {} goes on after its deadline", call.rid);
        }
        // P2.2.11: an Escalated_Goal is a Hard_Goal by the rule, whatever
        // came after its escalation, and nothing else is one.
        for goal in &state.hard {
            check!(routes.escalated.contains(goal), "P2.2.11: Goal {goal} is a Hard_Goal and was not escalated");
        }
        if uses && !expected.portfolio.is_empty() {
            for goal in &routes.escalated {
                let timeouts = state.timeouts.iter().filter(|g| *g == goal).count() as u64;
                let hard = state.hard.contains(goal);
                check!(hard == (timeouts >= expected.hard_after), "P2.2.11: Goal {goal} with {timeouts} timeouts is hard: {hard}");
            }
        }

        let connected = was.link.map(|link| (link, &self.links[&link])).filter(|(_, link)| link.open);
        let remote: BTreeSet<CallId> = state.calls.iter().filter(|c| c.place == Place::Remote).map(|c| c.rid).collect();
        if state.phase == Phase::Running && state.cluster {
            if let Some((connection, link)) = connected {
                let joined = state.joined.is_some_and(|j| self.number(node, was, connection) == j.connection);
                // P1.1.1, P1.6.7: every open Job was submitted to the
                // Coordinator that the Session is connected to. (A race that
                // has ended submits none again: its call waits for its
                // local member.)
                for call in state.calls.iter().filter(|c| joined && c.place == Place::Remote && c.race.end.is_none()) {
                    for n in open_jobs(call) {
                        let id = format!("{}/{}/{n}", was.id, call.rid);
                        let here = self.jobs.get(&id).is_some_and(|j| j.link == connection);
                        check!(here, "P1.1.1: {id} is open and was not submitted on connection {connection}");
                    }
                }
                if joined {
                    self.beats("the Front_End", now, link, node)?;
                }
            }
        }

        // P1.6.6.
        if state.fell_back && was.fell_back.is_none() {
            was.fell_back = Some((now, was.remote.clone()));
        }
        if let Some((since, calls)) = &was.fell_back {
            check!(remote.is_empty(), "P1.6.6: calls wait for a Cluster that is gone: {remote:?}");
            for (rid, call) in &was.calls {
                let i = index(rid);
                let answer = session.bridge.answers.get(&i);
                let goal = session.goal_number(&format!("g{}", expected.script[i].goal)).expect("it has a call");
                let late = was.escalated.get(&goal).is_some_and(|at| now >= at + expected.goal_limit);
                if expected.fallback_unresolved {
                    let fast = expected.fast.contains(&i) && !expected.first_pass_on_cluster;
                    let ran = was.started.get(call).is_some_and(|at| at > since);
                    check!(fast || !ran, "P1.6.6: call {i} runs at home under the fallback unresolved");
                    let certifying = state.calls.iter().any(|c| c.rid == *call && c.place == Place::Certifying);
                    check!(!calls.contains(call) || answer.is_some() || certifying, "P1.6.6: call {i} is not answered");
                } else if calls.contains(call) && answer.is_some_and(|(_, at)| at > since) && !late {
                    check!(was.started.contains_key(call), "P1.6.6: call {i} is answered without a run at home");
                }
            }
        }
        was.remote = remote;

        // P1.5.14: no solver runs at home for a call that is answered.
        for run in world.running(node).into_iter().filter(|run| *run < 1 << 40) {
            let wanted = state.calls.iter().any(|c| c.rid == run && (c.place == Place::Local || c.racer == Racer::Running));
            check!(wanted, "P1.5.14: a solver runs at home for call {run}, which does not wait for it");
        }
        // P1.5.7: an Escalated_Goal has its answers at its limit.
        for (goal, at) in was.escalated.iter().filter(|(_, at)| now > *at + expected.goal_limit + NOTICE) {
            let open = state.calls.iter().find(|c| c.goal == *goal && c.place != Place::Printing);
            check!(open.is_none(), "P1.5.7: G{} was escalated at {at}, and waits: {open:?}", goals[goal]);
        }
        // P1.5.10: a call is answered Valid with a proof label only.
        for (i, (reply, _)) in &session.bridge.answers {
            if *reply == Reply::Valid {
                let goal = session.goal_number(&format!("g{}", expected.script[*i].goal)).expect("it has a call");
                let proved = matches!(was.verdicts.get(&goal), Some(Label::ProvedStandalone | Label::Certified));
                check!(proved, "P1.5.10: call {i} is answered Valid, and its Goal has no proof label");
            }
        }

        // P1.3.9, P1.7.2: what the operator signed is known, and nothing
        // else. A Session that starts may know more from an earlier one.
        let known = session.revoked();
        for (worker, _) in &was.revoked {
            check!(known.contains(worker), "P1.7.2: the revocation of {worker} arrived and is not known");
        }
        for worker in &known {
            let signed = world.log.iter().any(|(_, what)| {
                matches!(what, Happened::Read { message: Message::Revocation(r), .. }
                    if r.worker == *worker && r.verifies(&operator_key().verifying_key()))
            });
            check!(signed, "P1.3.9: {worker} counts as revoked, and the operator did not say so");
        }
        check!(session.registry() >= was.registry, "P1.3.9: the Session went back to an older registry");
        was.registry = session.registry();

        if session.bridge.ended && !was.finished {
            was.finished = true;
            self.finished(world, session, was)?;
        }
        Ok(())
    }

    /// The number that the Session gives its connection: how many it made
    /// before it.
    fn number(&self, node: Node, was: &Watched, connection: ConnectionId) -> u64 {
        let made = self.links.range(was.first.unwrap_or(connection)..connection);
        made.filter(|(_, link)| link.node == node).count() as u64
    }

    /// why3find ended: every Goal has what the final write records.
    fn finished(&self, world: &World, session: &Session<SimEnv, Scripted>, was: &Watched) -> Result<(), String> {
        let state = session.state();
        check!(state.phase == Phase::Finished, "P1.5.11: the Session has ended and is {:?}", state.phase);
        let written: Option<u64> = session.bridge.written.as_ref().map(|labels| labels.values().sum());
        check!(written.is_some(), "P1.5.11: the Session has ended without its final write");
        check!(state.calls.is_empty(), "P1.5.2: calls are open at the end: {:?}", state.calls);
        let goals: BTreeSet<u64> = self.expected.script.iter().map(|c| c.goal).collect();
        check!(written == Some(goals.len() as u64), "P1.5.2: {written:?} of {} Goals are written", goals.len());
        let labels: Vec<_> = session.labels().into_values().flatten().collect();
        check!(labels.len() == goals.len(), "P1.5.2: {} of {} Goals have a label", labels.len(), goals.len());
        for label in &labels {
            let goal: u64 = label.name[1..].parse().map_err(|_| format!("a Goal named {}", label.name))?;
            check!(!label.proof || self.expected.provable(goal), "P1.6.3: {} is {}", label.name, label.entry.label);
            let number = session.goal_number(&format!("g{goal}")).expect("it has a label");
            check!(was.settled.contains(&number), "P1.2.4: G{goal} is on no route");
            // P2.3.3, and R2.3 criterion 1: the fields of one Result exactly
            // with a proof label.
            // R2.3 criterion 3: the import list is written with its hash,
            // for the label certified only, and it is the import list of a
            // Result that a Worker sent.
            let imports = &label.entry.imports;
            check!(label.entry.imports_hash == hash::imports_hash(imports), "P2.3.3: {} has another import-set hash", label.name);
            check!(imports.is_empty() || label.entry.label == "certified", "P2.3.3: {} is {} with imports", label.name, label.entry.label);
            let sent = world.log.iter().any(|(_, what)| {
                matches!(what, Happened::Sent { message: Message::Result(signed), .. } if signed.fields.imports == *imports)
            });
            check!(imports.is_empty() || sent, "P2.3.3: {} has imports that no Result named", label.name);
            check!(label.entry.replay.len() == usize::from(label.proof), "P2.3.1: {} has the fields of {} Results", label.name, label.entry.replay.len());
            // P7.2.5, P7.2.8: a conflict names the Results with a proof label
            // and those that answered Invalid; the Invalid field names the
            // latter whether there is a conflict or not.
            let (conflict, invalid) = (&label.entry.conflict, &label.entry.invalid);
            let named: Vec<_> = conflict.iter().filter(|c| c.said == "invalid").map(|c| &c.run).collect();
            check!(conflict.is_empty() || named.iter().copied().eq(invalid.iter()), "P7.2.5: the conflict of {} names {named:?} of {invalid:?}", label.name);
            check!(conflict.is_empty() || named.len() < conflict.len(), "P7.2.5: the conflict of {} has no proof", label.name);
            check!(!label.proof || invalid.is_empty() || !conflict.is_empty(), "P7.2.5: {} is proved, answered Invalid, and has no conflict", label.name);
            // P2.1.2: the run that proved it is one of the Session's.
            for replay in &label.entry.replay {
                let called = self.expected.script.iter().any(|c| c.goal == goal && c.prover.trim_end_matches('@') == replay.prover);
                let called = called && replay.config.options.is_empty() && replay.config.pipeline.is_empty();
                let member = self.expected.portfolio.iter().any(|m| m.prover == replay.prover && m.config == replay.config);
                check!(called || member, "P2.1.2: {} was proved by {} as {:?}", label.name, replay.prover, replay.config);
                check!(replay.absent().is_none(), "P2.3.1: the entry of {} has no {:?}", label.name, replay.absent());
                match &replay.place {
                    proofjson::Place::Worker(worker) => {
                        check!(worker.starts_with('w'), "P1.3.3: {} was proved on {worker}", label.name);
                    }
                    // P2.3.5: a run of this machine has its Calibration.
                    _ => check!(replay.velocity == Some(self.expected.velocity), "P2.3.5: {} has another Calibration: {replay:?}", label.name),
                }
            }
        }
        Ok(())
    }
}

/// The numbers of the open Jobs of a call.
fn open_jobs(call: &dp_core::frontend::Call) -> impl Iterator<Item = u64> + '_ {
    (0u64..).zip(&call.race.jobs).filter(|(_, j)| j.status == JobStatus::Open).map(|(n, _)| n)
}

/// The position in the script of the call that why3find names so.
fn index(rid: &str) -> usize {
    rid[1..].parse().expect("a scripted call")
}
