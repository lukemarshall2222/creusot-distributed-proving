//! What the Lemma_Pool takes in (R3.6, P3.6.1): the messages of Workers,
//! Front_Ends and a Coordinator that nobody checked.
//!
//! The input is read twice. As the text of a Lemma, with a
//! Provenance_Record of a registered Job, so that the fuzzer reaches the
//! Lemma parser behind the size check. And as protocol messages, one or a
//! list of them, that a Lemma_Pool with small bounds receives one after the
//! other.
//!
//! - No input makes the Lemma_Pool panic.
//! - After every message the bounds of P3.6.1 hold, and the Lemma_Pool
//!   keeps the bytes of exactly the items that it stores.
//! - A message that is discarded changes nothing (P3.6.3).
//! - A Lemma that is larger than the bound is discarded for its size,
//!   whatever its bytes are (criterion 3).

use dp_core::{pool::Why, trace::TlaAction};
use dp_formats::{
    cluster::{Configuration, JobRegistration, Message},
    hash::Hash,
    provenance::{LemmaMessage, ProvenanceRecord},
    sexp::{self, Sexp},
};
use dp_pool::{Config, Store};
use ed25519_dalek::SigningKey;

/// Small bounds, so that the fuzzer meets each of them.
const BOUNDS: Config = Config { max_items: 2, max_lemma_bytes: 64, max_hint_bytes: 64, max_total_bytes: 2048, max_jobs: 2 };

fn key() -> SigningKey {
    SigningKey::from_bytes(&[11; 32])
}

fn registration(job: &str, session: &str) -> JobRegistration {
    JobRegistration {
        job_id: job.into(),
        session: session.into(),
        goal: "m.T.goal".into(),
        goal_hash: Hash([1; 32]),
        base_task_hash: Hash([2; 32]),
        driver_hash: vec![4; 32],
        pipeline_hash: vec![6; 32],
        group: None,
        import: true,
    }
}

fn record(job: &str) -> ProvenanceRecord {
    ProvenanceRecord {
        goal: "m.T.goal".into(),
        goal_hash: Hash([1; 32]),
        job: job.into(),
        base_task_hash: Hash([2; 32]),
        partitions: Vec::new(),
        logic: "ALL".into(),
        prover: "z3".into(),
        seed: None,
        config: Configuration {
            name: "z3".into(),
            version: "5.3.2".into(),
            options: Vec::new(),
            driver: None,
            pipeline: vec!["split_vc".into()],
        },
        driver_hash: vec![4; 32],
        binary_hash: Hash([5; 32]),
        worker: "w1".into(),
        deps: Vec::new(),
        used: Vec::new(),
        neg_goal: "dp_g_abcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst".into(),
        neg_goal_in_deps: false,
    }
}

fn lemma(text: &[u8], job: &str) -> LemmaMessage {
    LemmaMessage::sign(text.to_vec(), &record(job), &key())
}

/// One message for the Lemma_Pool, with what must hold after it.
fn give(store: &mut Store, peer: u64, message: &Message) {
    let before = (store.state().clone(), store.items().cloned().collect::<Vec<_>>());
    let Some(handled) = store.handle(peer, message) else {
        assert_eq!((store.state(), store.items().count()), (&before.0, before.1.len()), "a message that is none changed the pool");
        return;
    };
    if let Err(e) = store.check() {
        panic!("{e}");
    }
    if handled.action == TlaAction::Discard {
        assert!(handled.sends.is_empty(), "a discard sends something");
        assert_eq!(store.state(), &before.0, "a discard changed the pool");
        assert!(store.items().eq(before.1.iter()), "a discard changed the stored bytes");
    }
    if let Message::PoolLemma(m) = message {
        if m.text.len() as u64 > BOUNDS.max_lemma_bytes {
            assert_eq!(handled.discarded, Some(Why::TooLarge));
        }
    }
}

pub fn run(data: &[u8]) {
    // As the text of a Lemma of a registered Job.
    let mut store = Store::new(&BOUNDS);
    give(&mut store, 1, &Message::PoolRegister(registration("j1", "s1")));
    give(&mut store, 2, &Message::PoolRegister(registration("j2", "s1")));
    let message = lemma(data, "j1");
    give(&mut store, 1, &Message::PoolLemma(message.clone()));
    if let Some(stored) = store.item("s1", &message.id) {
        assert_eq!(stored, &message, "the stored bytes are not the received ones");
    }
    give(&mut store, 1, &Message::PoolLemma(message));

    // As messages.
    let Ok(value) = sexp::parse(data, crate::LIMIT) else { return };
    let messages: Vec<Message> = match Message::decode(&value) {
        Ok(message) => vec![message],
        Err(_) => match &value {
            Sexp::List(items) => items.iter().filter_map(|item| Message::decode(item).ok()).collect(),
            _ => return,
        },
    };
    let mut store = Store::new(&BOUNDS);
    for (k, message) in messages.iter().enumerate() {
        give(&mut store, k as u64 % 3, message);
    }
    give(&mut store, 0, &Message::SessionEnd { session: "s1".into() });
    assert!(store.item("s1", &Hash([0; 32])).is_none());
    store.restart();
    assert!(store.items().next().is_none() && store.state().items.is_empty() && store.state().jobs.is_empty());
}

pub fn seeds() -> Vec<Vec<u8>> {
    let texts: [&[u8]; 6] = [b"true", b"(and true false)", b"(=  x y)", b"(or p q", b"", &[b'a'; 65]];
    let mut messages = vec![
        Message::PoolRegister(registration("j1", "s1")),
        Message::PoolRegister(registration("j2", "s1")),
        Message::PoolRegister(registration("j3", "s2")),
        Message::PoolRegister(JobRegistration { group: Some("g".into()), import: false, ..registration("j1", "s1") }),
    ];
    for (k, text) in texts.iter().enumerate() {
        messages.push(Message::PoolLemma(lemma(text, if k % 2 == 0 { "j1" } else { "j2" })));
    }
    let mut wrong = lemma(b"true", "j1");
    wrong.id = Hash([3; 32]);
    messages.push(Message::PoolLemma(wrong));
    messages.push(Message::PoolLemma(lemma(b"false", "nobody")));
    messages.push(Message::PoolRead { session: "s1".into(), id: lemma(b"true", "j1").id });
    messages.push(Message::PoolJobEnd { job_id: "j2".into() });
    messages.push(Message::SessionEnd { session: "s1".into() });
    messages.push(Message::SessionDrop { session: "s2".into() });
    let mut seeds: Vec<Vec<u8>> = texts.iter().map(|t| t.to_vec()).collect();
    seeds.extend(messages.iter().map(|m| sexp::print(&m.encode())));
    // A whole conversation.
    seeds.push(sexp::print(&Sexp::list(messages.iter().map(|m| m.encode()))));
    seeds
}
