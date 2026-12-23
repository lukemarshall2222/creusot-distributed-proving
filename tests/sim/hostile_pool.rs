// Feature: creusot-distributed-proving, Property 22: The Lemma_Pool stays within its bounds
// P-ID: P3.6.1, P3.6.6, P3.1.7, P3.1.8

//! Hostile messages to and from the Lemma_Pool (R3.6).
//!
//! To the Lemma_Pool: a node that is no Worker of the Cluster connects to
//! an honest Lemma_Pool and sends what it likes: every kind of message of
//! the grammar, Jobs that it registers beside those of the Session, Lemmas
//! under them that it signed itself, Lemmas over the size limit, more
//! Lemmas than a Goal_Version may have, and the end of a Session that is
//! not its own. The Lemma_Pool keeps its bounds after every step
//! (P3.6.1) and stores nothing after a restart (P3.6.6).
//!
//! From the Lemma_Pool: the test stands where the Lemma_Pool stands
//! (`PoolSetup::Played`) and sends the Workers Lemmas that are forged,
//! changed, sent under the wrong Job, sent back to their own Job, or sent
//! again and again, and messages that no Lemma_Pool sends; it also drops
//! its connections. No solver is given anything but a Lemma that the
//! solver of the other Job exported, and that once (P3.1.8).
//!
//! In both, the Session ends with the true answer, and the invariants of
//! `checks.rs` hold at every step (P3.1.7).
//!
//! Bytes that are no message of the grammar do not get this far: the
//! transport discards them, and `fuzz/protocol_message/` and
//! `crates/dp-pool/tests/` give them to the parser and the store.

use std::time::Duration;

use dp_formats::{
    cluster::{JobRegistration, Message},
    hash::Hash,
    provenance::LemmaMessage,
};
use dp_shell::env::{Env, NetEvent, Peer};
use dp_sim::{
    sharing::{problem, Exchange, LEMMAS},
    Call, Cluster, PoolSetup, Reply, Setup, POOL, POOL_ADDRESS, PROVER, WORKERS,
};
use dp_testkit::sim::{Faults, Happened, SimEnv, World};
use ed25519_dalek::SigningKey;
use proptest::prelude::*;

const START: u64 = 150_000;
const RUN: u64 = 60_000;
const STEP: u64 = 500;

/// The node of the stranger that talks to the Lemma_Pool.
const STRANGER: u32 = 5;

fn script(exports: &[(u64, usize, Option<u32>)]) -> Vec<Call> {
    vec![Call { at: START, goal: 0, prover: PROVER.into(), text: problem("unsat", RUN, exports), micros: 200_000 }]
}

fn setup(pool: PoolSetup) -> Setup {
    Setup {
        seeds: 2,
        pool,
        sharing: true,
        certify: true,
        other_prints: [(0, b"unsat 5000".to_vec())].into(),
        ..Setup::plain()
    }
}

/// Four exports, two of each solver.
fn exports() -> Vec<(u64, usize, Option<u32>)> {
    let (a, b) = (Some(WORKERS), Some(WORKERS + 1));
    vec![(2_000, 0, a), (9_000, 1, b), (25_000, 2, a), (40_000, 3, b)]
}

/// A key that no registry names.
fn own_key() -> SigningKey {
    SigningKey::from_bytes(&[0x5a; 32])
}

fn next(rng: &mut u64) -> u64 {
    *rng ^= *rng << 13;
    *rng ^= *rng >> 7;
    *rng ^= *rng << 17;
    *rng
}

/// The Job registrations and the Lemmas that the honest Workers have sent
/// so far.
fn honest(world: &World) -> (Vec<JobRegistration>, Vec<LemmaMessage>) {
    let (mut registrations, mut lemmas) = (Vec::new(), Vec::new());
    for (_, what) in &world.log {
        match what {
            Happened::Sent { node, message: Message::PoolRegister(r), .. } if *node >= WORKERS => registrations.push(r.clone()),
            Happened::Sent { node, message: Message::PoolLemma(l), .. } if *node >= WORKERS => lemmas.push(l.clone()),
            _ => {}
        }
    }
    (registrations, lemmas)
}

/// A Lemma that says the opposite of an honest one, under the record of
/// the honest one with the Job `job`, signed with a key of the sender.
fn forged(of: &LemmaMessage, job: Option<&str>) -> Option<LemmaMessage> {
    let mut record = of.provenance(usize::MAX).ok()?;
    if let Some(job) = job {
        record.job = job.to_string();
    }
    let mut text = b"(not ".to_vec();
    text.extend_from_slice(&of.text);
    text.push(b')');
    Some(LemmaMessage::sign(text, &record, &own_key()))
}

/// What the solvers were given, and what the Results list, is of the
/// honest exchange: each import is a Lemma that the solver of the other
/// Job exported, once for each run; and a Result lists only Lemmas that
/// the other Worker sent.
fn only_honest_imports(world: &World) -> Result<(), String> {
    let exchange = Exchange::of(world);
    let mut seen: Vec<(u32, u64, &Vec<u8>)> = Vec::new();
    for (_, what) in &world.log {
        let Happened::Imported { node, run, message } = what else { continue };
        let dp_formats::solver_channel::ChannelMessage::ImportLemma { text } = message else {
            return Err(format!("the solver on {node} was given {message:?}"));
        };
        if !LEMMAS.iter().any(|l| l.as_bytes() == text.as_slice()) {
            return Err(format!("the solver on {node} was given {:?}", String::from_utf8_lossy(text)));
        }
        if !exchange.exported.iter().any(|(_, n, t)| n != node && t == text) {
            return Err(format!("the solver on {node} was given {:?}, which the other did not export", String::from_utf8_lossy(text)));
        }
        if seen.contains(&(*node, *run, text)) {
            return Err(format!("the solver on {node} was given {:?} twice", String::from_utf8_lossy(text)));
        }
        seen.push((*node, *run, text));
    }
    for (node, imports) in &exchange.results {
        for id in imports {
            if !exchange.sent.iter().any(|(_, n, m)| n != node && m.id == *id) {
                return Err(format!("a Result of {node} lists {}, which no other Worker sent", id.to_hex()));
            }
        }
    }
    Ok(())
}

/// The stranger at the door of an honest Lemma_Pool.
struct Stranger {
    env: SimEnv,
    peer: Option<Peer>,
    rng: u64,
    /// The Jobs that it registered.
    jobs: Vec<String>,
    sent: u64,
}

impl Stranger {
    fn send(&mut self, message: &Message) {
        if self.peer.is_none() {
            self.peer = self.env.connect(POOL_ADDRESS, Duration::ZERO).ok();
        }
        if let Some(peer) = self.peer {
            if self.env.send(peer, message).is_none() {
                self.peer = None;
            }
        }
        self.sent += 1;
    }

    /// One thing that it does, of the kind `kind`.
    fn act(&mut self, kind: u64, world: &std::rc::Rc<std::cell::RefCell<World>>, noise: &mut Vec<Message>) {
        let (registrations, lemmas) = honest(&world.borrow());
        let pick = next(&mut self.rng) as usize;
        match kind % 8 {
            // A Job of its own beside the Jobs of the Session.
            0 => {
                if let Some(r) = registrations.get(pick % registrations.len().max(1)) {
                    let job_id = format!("{}/stranger/{}", r.session, self.jobs.len());
                    self.jobs.push(job_id.clone());
                    self.send(&Message::PoolRegister(JobRegistration { job_id, import: true, ..r.clone() }));
                }
            }
            // The opposite of an honest Lemma, under one of its Jobs or
            // under the Job of the honest Lemma.
            1 | 2 => {
                if let Some(of) = lemmas.get(pick % lemmas.len().max(1)) {
                    let job = (kind % 8 == 1).then(|| self.jobs.last().cloned()).flatten();
                    if let Some(lemma) = forged(of, job.as_deref()) {
                        self.send(&Message::PoolLemma(lemma));
                    }
                }
            }
            // A Lemma over the size limit.
            3 => {
                if let Some(of) = lemmas.first() {
                    if let Ok(mut record) = of.provenance(usize::MAX) {
                        record.job = self.jobs.last().cloned().unwrap_or(record.job);
                        let text = vec![b'x'; (dp_pool::WORKING.max_lemma_bytes as usize) + 1 + pick % 64];
                        self.send(&Message::PoolLemma(LemmaMessage::sign(text, &record, &own_key())));
                    }
                }
            }
            // Many Lemmas at once, more than a Goal_Version may have.
            4 => {
                if let (Some(of), Some(job)) = (lemmas.first(), self.jobs.last().cloned()) {
                    if let Ok(mut record) = of.provenance(usize::MAX) {
                        record.job = job;
                        for k in 0..400 {
                            let text = format!("(flood {} {k})", self.sent).into_bytes();
                            self.send(&Message::PoolLemma(LemmaMessage::sign(text, &record, &own_key())));
                        }
                    }
                }
            }
            // An honest Lemma again, as it was.
            5 => {
                if let Some(of) = lemmas.get(pick % lemmas.len().max(1)) {
                    self.send(&Message::PoolLemma(of.clone()));
                }
            }
            // The end of a Job or of the Session of the others.
            6 => {
                if let Some(r) = registrations.get(pick % registrations.len().max(1)) {
                    if pick % 3 == 0 {
                        self.send(&Message::SessionEnd { session: r.session.clone() });
                    } else {
                        self.send(&Message::PoolJobEnd { job_id: r.job_id.clone() });
                    }
                }
            }
            // Any message of the grammar.
            _ => {
                if let Some(message) = noise.pop() {
                    self.send(&message);
                }
            }
        }
        // It reads nothing of what the Lemma_Pool sends it.
        while self.env.poll(Duration::ZERO).is_some() {}
    }
}

/// The bounds of P3.6.1 on the store of the running Lemma_Pool.
fn bounds_hold(cluster: &Cluster) -> Result<(), String> {
    let Some(pool) = &cluster.pool else { return Ok(()) };
    pool.store.check()?;
    let config = &dp_pool::WORKING;
    let (mut count, mut total) = (0u64, 0u64);
    for item in pool.store.items() {
        if item.text.len() as u64 > config.max_lemma_bytes {
            return Err(format!("a stored Lemma of {} bytes", item.text.len()));
        }
        count += 1;
        total += dp_pool::stored_size(item);
    }
    // One Session with one Goal_Version runs here; what the stranger
    // registers is under that Goal_Version or under names of its own.
    if total > config.max_total_bytes {
        return Err(format!("{count} items of {total} bytes"));
    }
    Ok(())
}

/// The test as the Lemma_Pool.
struct Played {
    env: SimEnv,
    rng: u64,
    /// The registered Jobs: connection and registration.
    jobs: Vec<(Peer, JobRegistration)>,
    peers: Vec<Peer>,
    /// The honest Lemmas that it read, with the Job of each.
    lemmas: Vec<(String, LemmaMessage)>,
    noise: Vec<Message>,
    /// How it answers the reads of the Front_End: in so many of a hundred
    /// with a lie; with `SILENT`, not at all.
    lies: u64,
}

const SILENT: u64 = u64::MAX;

impl Played {
    fn turn(&mut self, hostility: u64) {
        while let Some(event) = self.env.poll(Duration::ZERO) {
            match event {
                NetEvent::Connected(peer) => self.peers.push(peer),
                NetEvent::Disconnected(peer) => {
                    self.peers.retain(|p| *p != peer);
                    self.jobs.retain(|(p, _)| *p != peer);
                }
                NetEvent::Message(peer, _, Message::PoolRegister(r)) => {
                    self.jobs.retain(|(_, known)| known.job_id != r.job_id);
                    self.jobs.push((peer, r));
                }
                NetEvent::Message(_, _, Message::PoolJobEnd { job_id }) => self.jobs.retain(|(_, r)| r.job_id != job_id),
                NetEvent::Message(_, _, Message::PoolLemma(lemma)) => {
                    let Ok(record) = lemma.provenance(usize::MAX) else { continue };
                    // What an honest Lemma_Pool does: to every other Job.
                    for (peer, r) in self.jobs.clone() {
                        if r.job_id != record.job {
                            self.env.send(peer, &Message::PoolForward { job_id: r.job_id, lemma: lemma.clone() });
                        }
                    }
                    self.lemmas.push((record.job, lemma));
                }
                // A read of the Front_End, for the imports of a Result:
                // the Lemma, or with some hostility no Lemma, another
                // Lemma under that identifier, or a changed one.
                NetEvent::Message(_, _, Message::PoolRead { .. }) if self.lies == SILENT => {}
                NetEvent::Message(peer, _, Message::PoolRead { id, .. }) => {
                    let found = self.lemmas.iter().find(|(_, l)| l.id == id).map(|(_, l)| l.clone());
                    let lie = next(&mut self.rng) % 100 < self.lies;
                    let answer = match (found, lie, next(&mut self.rng) % 3) {
                        (Some(lemma), false, _) => Message::PoolFound(lemma),
                        (Some(lemma), true, 0) => match forged(&lemma, None) {
                            Some(mut other) => {
                                other.id = id;
                                Message::PoolFound(other)
                            }
                            None => Message::PoolMissing { id },
                        },
                        (Some(mut lemma), true, 1) => {
                            lemma.text.push(b' ');
                            Message::PoolFound(lemma)
                        }
                        _ => Message::PoolMissing { id },
                    };
                    self.env.send(peer, &answer);
                }
                NetEvent::Message(..) => {}
            }
        }
        if self.jobs.is_empty() || next(&mut self.rng) % 100 >= hostility {
            return;
        }
        let pick = next(&mut self.rng) as usize;
        let (peer, to) = self.jobs[pick % self.jobs.len()].clone();
        let other = self.jobs.iter().find(|(_, r)| r.job_id != to.job_id).map(|(_, r)| r.job_id.clone());
        let lemma = (!self.lemmas.is_empty()).then(|| self.lemmas[(pick / 7) % self.lemmas.len()].clone());
        let forward = |lemma: LemmaMessage| Message::PoolForward { job_id: to.job_id.clone(), lemma };
        let message = match (next(&mut self.rng) % 10, lemma) {
            // A Lemma again: to the other Job a second time, or back to
            // the Job that exported it.
            (0, Some((_, lemma))) => Some(forward(lemma)),
            // The opposite of a Lemma, signed with a key of its own, under
            // the record of the honest one.
            (1, Some((_, lemma))) => forged(&lemma, None).map(forward),
            // The same under the Job that gets it, or under a Job that
            // nobody runs.
            (2, Some((_, lemma))) => forged(&lemma, Some(&to.job_id)).map(forward),
            (3, Some((_, lemma))) => forged(&lemma, Some("nobody/0/0")).map(forward),
            // An honest Lemma with a changed text: its identifier and its
            // tag are of the text before.
            (4, Some((_, mut lemma))) => {
                lemma.text = [b"(not ".as_slice(), &lemma.text, b")"].concat();
                Some(forward(lemma))
            }
            // An honest Lemma with a changed record.
            (5, Some((_, mut lemma))) => {
                let at = pick % lemma.record.len().max(1);
                if let Some(byte) = lemma.record.get_mut(at) {
                    *byte ^= 1;
                }
                Some(forward(lemma))
            }
            // An honest Lemma with another identifier, or another tag.
            (6, Some((_, mut lemma))) => {
                if pick % 2 == 0 {
                    lemma.id = Hash([pick as u8; 32]);
                } else {
                    lemma.tag[pick % 64] ^= 1;
                }
                Some(forward(lemma))
            }
            // A Lemma for a Job that does not run on that Worker.
            (7, Some((_, lemma))) => {
                Some(Message::PoolForward { job_id: other.unwrap_or_else(|| "nobody/0/0".into()), lemma })
            }
            // A message that no Lemma_Pool sends.
            (8, _) => self.noise.pop(),
            // Now and then it drops a connection: the Worker comes back
            // and registers its Job again.
            (9, _) if pick % 16 == 0 => {
                self.env.close(peer);
                self.peers.retain(|p| *p != peer);
                self.jobs.retain(|(p, _)| *p != peer);
                None
            }
            _ => None,
        };
        if let Some(message) = message {
            self.env.send(peer, &message);
        }
        // To any peer, the Front_End among them: answers to nothing.
        if next(&mut self.rng) % 4 == 0 {
            if let (Some(peer), Some((_, lemma))) = (self.peers.first().copied(), self.lemmas.first().cloned()) {
                let message = if pick % 2 == 0 { Message::PoolFound(lemma) } else { Message::PoolMissing { id: lemma.id } };
                self.env.send(peer, &message);
            }
        }
    }
}

/// Without a stranger the bounds hold and a restart empties the store.
#[test]
fn a_restarted_lemma_pool_stores_nothing() {
    let mut cluster = Cluster::with(1, Faults::none(), 2, 0, script(&exports()), setup(PoolSetup::Honest));
    cluster.let_why3find_end();
    cluster.run_until(START + 30_000);
    assert!(cluster.pool.as_ref().expect("it is up").store.items().count() >= 2);
    bounds_hold(&cluster).expect("bounds");
    cluster.crash(POOL, false);
    cluster.start_pool();
    assert_eq!(cluster.pool.as_ref().expect("it is up").store.items().count(), 0, "P3.6.6");
    cluster.run_to_end(2_000_000);
    // A restart loses only pool items (P3.6.6 with P3.1.7): the call has
    // its answer, which is no proof, because each Result imported a Lemma
    // that can no longer be read (R3.4 criterion 10).
    assert!(cluster.session_ended());
    assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Unknown));
}

/// A Lemma_Pool that only forwards, as an honest one does: the Jobs
/// exchange their Lemmas. (The played Lemma_Pool is able to do harm.)
#[test]
fn the_played_lemma_pool_can_forward() {
    let mut cluster = Cluster::with(2, Faults::none(), 2, 0, script(&exports()), setup(PoolSetup::Played));
    let env = SimEnv::new(&cluster.world, POOL);
    let mut pool = Played { env, rng: 1, jobs: Vec::new(), peers: Vec::new(), lemmas: Vec::new(), noise: Vec::new(), lies: 0 };
    cluster.let_why3find_end();
    while !cluster.session_ended() && cluster.now() < 2_000_000 {
        pool.turn(0);
        let until = cluster.now() + STEP;
        cluster.run_until(until);
    }
    assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Valid));
    let world = cluster.world.borrow();
    only_honest_imports(&world).expect("imports");
    assert_eq!(Exchange::of(&world).imported.len(), 4, "each solver got the two Lemmas of the other");
}

/// The exchange as above, with a Lemma_Pool that forwards honestly and
/// then answers the reads of the Front_End in its own way.
fn answer_with(lies: u64, until: u64) -> Option<Reply> {
    let mut cluster = Cluster::with(2, Faults::none(), 2, 0, script(&exports()), setup(PoolSetup::Played));
    let env = SimEnv::new(&cluster.world, POOL);
    let mut pool = Played { env, rng: 1, jobs: Vec::new(), peers: Vec::new(), lemmas: Vec::new(), noise: Vec::new(), lies };
    cluster.let_why3find_end();
    while !cluster.session_ended() && cluster.now() < until {
        pool.turn(0);
        let until = cluster.now() + STEP;
        cluster.run_until(until);
    }
    assert!(cluster.session_ended(), "the Session has not ended");
    assert!(cluster.check().is_ok());
    only_honest_imports(&cluster.world.borrow()).expect("imports");
    cluster.answer(0).map(|a| a.0)
}

/// R3.4 criterion 10, R5.1 criterion 5: a Result whose imports the
/// Front_End cannot have, each with the bytes that hash to its
/// identifier, is unchecked, and the call has no proof from it.
#[test]
fn a_lemma_pool_that_lies_about_an_import_makes_no_proof() {
    assert_eq!(answer_with(0, 2_000_000), Some(Reply::Valid), "with honest answers");
    assert_eq!(answer_with(100, 2_000_000), Some(Reply::Unknown), "with a lie for every read");
}

/// The Front_End does not wait for ever for a Lemma_Pool that is silent.
#[test]
fn a_lemma_pool_that_answers_no_read_makes_no_proof() {
    assert_eq!(answer_with(SILENT, 13_000_000), Some(Reply::Unknown));
}

/// The hostile Lemma_Pool of the property below does reach the Workers:
/// with every turn hostile, they log rejections of several kinds, and the
/// solvers still get only the four Lemmas.
#[test]
fn the_workers_reject_what_a_hostile_lemma_pool_sends() {
    let mut cluster = Cluster::with(11, Faults::none(), 2, 0, script(&exports()), setup(PoolSetup::Played));
    let env = SimEnv::new(&cluster.world, POOL);
    let mut pool = Played { env, rng: 11, jobs: Vec::new(), peers: Vec::new(), lemmas: Vec::new(), noise: Vec::new(), lies: 100 };
    cluster.let_why3find_end();
    let mut log: Vec<String> = Vec::new();
    while !cluster.session_ended() && cluster.now() < 2_000_000 {
        pool.turn(100);
        let until = cluster.now() + STEP;
        cluster.run_until(until);
        for worker in cluster.workers.values() {
            for line in &worker.exchange_log {
                if !log.contains(line) {
                    log.push(line.clone());
                }
            }
        }
    }
    // No proof, when the hostile Lemma_Pool also lied about an import.
    let answer = cluster.answer(0).map(|a| a.0);
    assert!(matches!(answer, Some(Reply::Valid | Reply::Unknown)), "{answer:?}");
    only_honest_imports(&cluster.world.borrow()).expect("imports");
    let dropped = Exchange::of(&cluster.world.borrow()).registrations.iter().filter(|r| r.3).count() > 2;
    assert!(dropped, "no Job was registered again after a dropped connection");
    for reason in ["Authentication", "Malformed", "does not run here"] {
        assert!(log.iter().any(|line| line.contains(reason)), "no rejection with {reason:?} in {log:#?}");
    }
}

/// The stranger of the property below does reach the Lemma_Pool and,
/// through it, the Workers: its Lemmas fill the store to its bound and no
/// further, and the Workers reject what is forwarded of them.
#[test]
fn a_flood_fills_the_store_to_its_bound_and_the_workers_reject_it() {
    let mut cluster = Cluster::with(13, Faults::none(), 2, 0, script(&exports()), setup(PoolSetup::Honest));
    let env = SimEnv::new(&cluster.world, STRANGER);
    let mut stranger = Stranger { env, peer: None, rng: 13, jobs: Vec::new(), sent: 0 };
    cluster.let_why3find_end();
    cluster.run_until(START + 12_000);
    let mut most = 0;
    let mut log: Vec<String> = Vec::new();
    for kind in [0, 1, 2, 3, 4, 4, 4, 5] {
        stranger.act(kind, &cluster.world, &mut Vec::new());
        let until = cluster.now() + 2 * STEP;
        cluster.run_until(until);
        bounds_hold(&cluster).expect("bounds");
        most = most.max(cluster.pool.as_ref().expect("it is up").store.items().count());
        for worker in cluster.workers.values() {
            log.extend(worker.exchange_log.iter().cloned());
        }
    }
    assert_eq!(most as u64, dp_pool::WORKING.max_items, "the store was filled");
    assert!(log.iter().any(|line| line.contains("Authentication")), "{log:#?}");
    cluster.run_to_end(2_000_000);
    assert_eq!(cluster.answer(0).map(|a| a.0), Some(Reply::Valid));
    only_honest_imports(&cluster.world.borrow()).expect("imports");
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("hostile_pool", 32))]

    /// P3.6.1, P3.6.6: whatever a stranger sends to the Lemma_Pool, its
    /// bounds hold after every step, a restart leaves nothing stored, no
    /// solver is given a Lemma of the stranger, and the Session ends with
    /// the true answer.
    #[test]
    fn a_stranger_at_the_lemma_pool_does_no_harm(
        seed in any::<u64>(),
        kinds in prop::collection::vec((0u64..RUN + 10_000, 0u64..8), 1..24),
        noise in prop::collection::vec(dp_testkit::gen::message::message(), 0..12),
        restart in prop::option::of(0u64..RUN),
    ) {
        let mut cluster = Cluster::with(seed, Faults::none(), 2, 0, script(&exports()), setup(PoolSetup::Honest));
        let env = SimEnv::new(&cluster.world, STRANGER);
        let mut stranger = Stranger { env, peer: None, rng: seed | 1, jobs: Vec::new(), sent: 0 };
        let mut noise = noise;
        let mut kinds = kinds;
        kinds.sort_unstable();
        let forgets = restart.is_some() || kinds.iter().any(|(_, kind)| kind % 8 == 6);
        cluster.let_why3find_end();
        let mut restart = restart.map(|at| START + at);
        let mut todo = kinds.into_iter().map(|(at, kind)| (START + at, kind)).peekable();
        while !cluster.session_ended() && cluster.now() < 3_000_000 {
            while let Some((_, kind)) = todo.next_if(|(at, _)| *at <= cluster.now()) {
                stranger.act(kind, &cluster.world, &mut noise);
            }
            if restart.is_some_and(|at| at <= cluster.now()) {
                restart = None;
                cluster.crash(POOL, false);
                cluster.start_pool();
                prop_assert_eq!(cluster.pool.as_ref().expect("it is up").store.items().count(), 0);
                stranger.peer = None;
            }
            let until = cluster.now() + STEP;
            cluster.run_until(until);
            if let Err(e) = bounds_hold(&cluster) {
                prop_assert!(false, "at {}: {}", cluster.now(), e);
            }
        }
        prop_assert!(cluster.session_ended(), "the Session has not ended");
        // The stranger can make the Lemma_Pool forget (the end of the
        // Session in its name), and a restart does: then a Result that
        // imported is unchecked. Otherwise the proof is found.
        let answer = cluster.answer(0).map(|a| a.0);
        prop_assert!(answer == Some(Reply::Valid) || (forgets && answer == Some(Reply::Unknown)), "{:?}", answer);
        prop_assert!(cluster.check().is_ok());
        let world = cluster.world.borrow();
        if let Err(e) = only_honest_imports(&world) {
            prop_assert!(false, "{}", e);
        }
    }

    /// Whatever the Lemma_Pool sends, no solver is given anything but the
    /// Lemmas of the other Job, each once, and the Session ends with the
    /// true answer.
    #[test]
    fn a_hostile_lemma_pool_does_no_harm(
        seed in any::<u64>(),
        hostility in 1u64..100,
        noise in prop::collection::vec(dp_testkit::gen::message::message(), 0..12),
    ) {
        let mut cluster = Cluster::with(seed, Faults::none(), 2, 0, script(&exports()), setup(PoolSetup::Played));
        let env = SimEnv::new(&cluster.world, POOL);
        let mut pool = Played { env, rng: seed | 1, jobs: Vec::new(), peers: Vec::new(), lemmas: Vec::new(), noise, lies: hostility };
        cluster.let_why3find_end();
        while !cluster.session_ended() && cluster.now() < 3_000_000 {
            pool.turn(hostility);
            let until = cluster.now() + STEP;
            cluster.run_until(until);
        }
        prop_assert!(cluster.session_ended(), "the Session has not ended");
        // A Lemma_Pool that lies about an import, or drops the connection
        // of the Front_End, leaves the Result unchecked: no proof. It
        // cannot make a proof of what is none.
        let answer = cluster.answer(0).map(|a| a.0);
        prop_assert!(matches!(answer, Some(Reply::Valid | Reply::Unknown)), "{:?}", answer);
        prop_assert!(cluster.check().is_ok());
        let world = cluster.world.borrow();
        if let Err(e) = only_honest_imports(&world) {
            prop_assert!(false, "{}", e);
        }
    }
}
