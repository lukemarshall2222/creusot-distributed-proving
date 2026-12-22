// Feature: creusot-distributed-proving, Property 22: The Lemma_Pool stays within its bounds
// P-ID: P3.6.1, P3.6.2, P3.6.3, P3.6.4, P3.6.5, P3.6.6, P3.2.9

//! The Lemma_Pool over generated messages (R3.6): whatever arrives, it
//! stays within its bounds; a message that is discarded changes nothing but
//! the log; of two items with the same canonical printed form,
//! Dependency_Set and used Lemmas the first stays; an item that arrives
//! twice is stored once; the end of a Session removes the items of that
//! Session and no others; a restart leaves nothing; and what the
//! Lemma_Pool gives out are the bytes that it received (P3.2.9).
//!
//! Instantiation_Hints have no message yet (R4.4). The cases that mix them
//! with Lemmas are cases of the machine of `dp-core`, at the end of this
//! file; those of the messages are cases of the shell.

use dp_core::{pool::Why, trace::TlaAction};
use dp_formats::{
    cluster::{JobRegistration, Message},
    hash::Hash,
    provenance::{LemmaMessage, ProvenanceRecord},
    sexp,
};
use dp_pool::{stored_size, Config, Store};
use dp_testkit::gen::{
    message::{lemma_message, pool_message},
    provenance::arb_record_with,
};
use ed25519_dalek::SigningKey;
use proptest::prelude::*;

/// Small bounds, so that generated messages meet each of them.
const BOUNDS: Config = Config { max_items: 3, max_lemma_bytes: 40, max_hint_bytes: 40, max_total_bytes: 6000, max_jobs: 5 };

fn key() -> SigningKey {
    SigningKey::from_bytes(&[13; 32])
}

/// Job `k` of the tests: two Sessions with two Goal_Versions each.
fn registration(k: usize) -> JobRegistration {
    JobRegistration {
        job_id: format!("job{k}"),
        session: format!("s{}", k % 2),
        goal: format!("m.T.g{}", (k / 2) % 2),
        goal_hash: Hash([1; 32]),
        base_task_hash: Hash([2; 32]),
        driver_hash: vec![3],
        pipeline_hash: vec![4],
        group: None,
        import: true,
    }
}

fn session_of(k: usize) -> String {
    registration(k).session
}

/// Lemma texts, with two spellings of each: one canonical printed form.
const TEXTS: [(&str, &str); 5] = [
    ("(not p)", "(not  p)"),
    ("(and p q)", "(and  p   q)"),
    ("(= x y)", "(=  x y)"),
    ("(or p (not q))", "(or p\n(not q))"),
    ("(< a b)", "(<\ta b)"),
];

fn lemma(text: &str, record: &ProvenanceRecord, job: usize) -> LemmaMessage {
    let record = ProvenanceRecord { job: format!("job{job}"), ..record.clone() };
    LemmaMessage::sign(text.as_bytes().to_vec(), &record, &key())
}

/// A record that fits the total bound of the tests many times.
fn arb_record() -> impl Strategy<Value = ProvenanceRecord> {
    arb_record_with(true).prop_filter("a small record", |r| r.print().len() < 1500)
}

#[derive(Clone, Debug)]
enum Op {
    Register(usize),
    JobEnd(usize),
    SessionEnd(usize),
    SessionDrop(usize),
    /// A Lemma of a Job: the text, its second spelling, and the record.
    Lemma { job: usize, text: usize, respelled: bool, record: Box<ProvenanceRecord> },
    /// A Lemma that is too large by this many bytes, with any bytes.
    TooLarge { job: usize, over: usize },
    /// A Lemma message with another identifier than its hash.
    WrongId { job: usize, text: usize },
    /// A Lemma that is no term.
    NoTerm { job: usize },
    /// A Lemma message of any bytes.
    Any(Box<LemmaMessage>),
    /// Any message of the Lemma_Pool's protocol, with any fields.
    Message(Box<Message>),
    /// Bytes: a printed message with some bytes changed.
    Bytes { message: Box<Message>, changes: Vec<(usize, u8)> },
    Read { session: usize, of: usize },
    Restart,
}

fn arb_op() -> impl Strategy<Value = Op> {
    let job = || 0usize..6;
    let arrivals = prop_oneof![
        6 => (job(), 0..TEXTS.len(), any::<bool>(), arb_record())
            .prop_map(|(job, text, respelled, record)| Op::Lemma { job, text, respelled, record: Box::new(record) }),
        1 => (job(), 1usize..20).prop_map(|(job, over)| Op::TooLarge { job, over }),
        1 => (job(), 0..TEXTS.len()).prop_map(|(job, text)| Op::WrongId { job, text }),
        1 => job().prop_map(|job| Op::NoTerm { job }),
        1 => lemma_message().prop_map(|m| Op::Any(Box::new(m))),
    ];
    let other = prop_oneof![
        4 => job().prop_map(Op::Register),
        1 => job().prop_map(Op::JobEnd),
        1 => (0usize..2).prop_map(Op::SessionEnd),
        1 => (0usize..2).prop_map(Op::SessionDrop),
        1 => pool_message().prop_map(|m| Op::Message(Box::new(m))),
        1 => (pool_message(), prop::collection::vec((any::<usize>(), any::<u8>()), 0..3))
            .prop_map(|(m, changes)| Op::Bytes { message: Box::new(m), changes }),
        2 => (0usize..2, any::<usize>()).prop_map(|(session, of)| Op::Read { session, of }),
        1 => Just(Op::Restart),
    ];
    prop_oneof![3 => arrivals, 2 => other]
}

/// What the test knows of the Lemma_Pool besides the pool itself.
struct World {
    store: Store,
    /// Every Lemma message that was stored, with its Session.
    kept: Vec<(String, LemmaMessage)>,
}

fn snapshot(store: &Store) -> (dp_core::pool::State, Vec<LemmaMessage>) {
    (store.state().clone(), store.items().cloned().collect())
}

/// The message of an operation; none for a restart and for bytes that are
/// no message.
fn message(op: &Op, world: &World) -> Option<Message> {
    Some(match op {
        Op::Register(k) => Message::PoolRegister(registration(*k)),
        Op::JobEnd(k) => Message::PoolJobEnd { job_id: format!("job{k}") },
        Op::SessionEnd(s) => Message::SessionEnd { session: format!("s{s}") },
        Op::SessionDrop(s) => Message::SessionDrop { session: format!("s{s}") },
        Op::Lemma { job, text, respelled, record } => {
            let (plain, other) = TEXTS[*text];
            Message::PoolLemma(lemma(if *respelled { other } else { plain }, record, *job))
        }
        Op::TooLarge { job, over } => {
            let text = "(".repeat(BOUNDS.max_lemma_bytes as usize + over);
            Message::PoolLemma(lemma(&text, &base_record(), *job))
        }
        Op::WrongId { job, text } => {
            let mut m = lemma(TEXTS[*text].0, &base_record(), *job);
            m.id = Hash([9; 32]);
            Message::PoolLemma(m)
        }
        Op::NoTerm { job } => Message::PoolLemma(lemma("(and p", &base_record(), *job)),
        Op::Any(m) => Message::PoolLemma((**m).clone()),
        Op::Message(m) => (**m).clone(),
        Op::Bytes { message, changes } => {
            let mut bytes = sexp::print(&message.encode());
            for (at, byte) in changes {
                let at = at % bytes.len();
                bytes[at] = *byte;
            }
            return sexp::parse(&bytes, 1 << 20).ok().and_then(|value| Message::decode(&value).ok());
        }
        Op::Read { session, of } => {
            let id = match world.kept.len() {
                0 => Hash([0; 32]),
                n => world.kept[of % n].1.id,
            };
            Message::PoolRead { session: format!("s{session}"), id }
        }
        Op::Restart => return None,
    })
}

fn base_record() -> ProvenanceRecord {
    ProvenanceRecord {
        goal: "m.T.g0".into(),
        goal_hash: Hash([1; 32]),
        job: String::new(),
        base_task_hash: Hash([2; 32]),
        partitions: Vec::new(),
        logic: "ALL".into(),
        prover: "z3".into(),
        seed: None,
        config: dp_formats::cluster::Configuration {
            name: "z3".into(),
            version: "5.3.2".into(),
            options: Vec::new(),
            driver: None,
            pipeline: Vec::new(),
        },
        driver_hash: vec![3],
        binary_hash: Hash([5; 32]),
        worker: "w1".into(),
        deps: Vec::new(),
        used: Vec::new(),
        neg_goal: "dp_g_abcdefghijklmnopqrstuvwxyz234567abcdefghijklmnopqrst".into(),
        neg_goal_in_deps: false,
    }
}

/// One operation, with everything that holds of every step.
fn apply(world: &mut World, op: &Op) -> Result<(), TestCaseError> {
    let before = snapshot(&world.store);
    let Some(message) = message(op, world) else {
        if matches!(op, Op::Restart) {
            // P3.6.6.
            world.store.restart();
            prop_assert!(world.store.items().next().is_none());
            prop_assert!(world.store.state().items.is_empty() && world.store.state().jobs.is_empty());
            prop_assert_eq!(world.store.state().total, 0);
        }
        return Ok(());
    };
    let discards = world.store.discards;
    let handled = world.store.handle(7, &message);
    // P3.6.1.
    if let Err(e) = world.store.check() {
        return Err(TestCaseError::fail(format!("after {message:?}: {e}")));
    }
    let after = snapshot(&world.store);
    let Some(handled) = handled else {
        prop_assert_eq!(&after, &before, "a message that is none for a Lemma_Pool changed it");
        return Ok(());
    };
    // P3.6.3.
    if handled.action == TlaAction::Discard {
        prop_assert_eq!(&after, &before, "a discard changed the pool");
        prop_assert!(handled.sends.is_empty());
        prop_assert_eq!(world.store.discards, discards + 1);
    } else {
        prop_assert_eq!(handled.discarded, None);
        prop_assert_eq!(world.store.discards, discards);
    }
    match &message {
        Message::PoolLemma(m) => {
            if m.text.len() as u64 > BOUNDS.max_lemma_bytes {
                // Criterion 3: before parsing, whatever the bytes are.
                prop_assert_eq!(handled.discarded, Some(Why::TooLarge));
            }
            if handled.action == TlaAction::PoolStore {
                prop_assert_eq!(after.1.len(), before.1.len() + 1);
                prop_assert_eq!(after.0.total, before.0.total + stored_size(m));
                let record = m.provenance(1 << 20).expect("a stored item has a record");
                let source = (0..6).find(|k| format!("job{k}") == record.job);
                if let Some(k) = source {
                    // P3.2.9: the bytes as they were received.
                    prop_assert_eq!(world.store.item(&session_of(k), &m.id), Some(m));
                    world.kept.push((session_of(k), m.clone()));
                }
                // R3.1 criterion 11, P3.2.9: what is forwarded is the message.
                for (_, sent) in &handled.sends {
                    let Message::PoolForward { lemma, .. } = sent else {
                        return Err(TestCaseError::fail(format!("a Lemma was answered with {sent:?}")));
                    };
                    prop_assert_eq!(lemma, m);
                }
            } else {
                prop_assert_eq!(handled.action, TlaAction::Discard);
            }
        }
        Message::SessionEnd { session } | Message::SessionDrop { session } => {
            // P3.6.5: nothing of the Session, and the others as before.
            let gone: Vec<&LemmaMessage> = world.kept.iter().filter(|(s, _)| s == session).map(|(_, m)| m).collect();
            for m in &gone {
                prop_assert_eq!(world.store.item(session, &m.id), None);
            }
            for (s, m) in world.kept.iter().filter(|(s, _)| s != session) {
                let was = before.1.iter().any(|b| b == m);
                prop_assert_eq!(world.store.item(s, &m.id).is_some(), was && world.store.item(s, &m.id) == Some(m));
            }
            let named = |m: &LemmaMessage| world.kept.iter().any(|(s, k)| s == session && k == m);
            let others_before: Vec<&LemmaMessage> = before.1.iter().filter(|m| !named(m)).collect();
            let others_after: Vec<&LemmaMessage> = after.1.iter().filter(|m| !named(m)).collect();
            prop_assert!(after.1.len() <= before.1.len());
            if session == "s0" || session == "s1" {
                prop_assert_eq!(others_after, others_before);
            }
            prop_assert!(handled.sends.is_empty());
        }
        Message::PoolRead { session, id } => {
            prop_assert_eq!(&after, &before, "a read changed the pool");
            prop_assert_eq!(handled.sends.len(), 1);
            let expected = match world.store.item(session, id) {
                Some(m) => Message::PoolFound(m.clone()),
                None => Message::PoolMissing { id: *id },
            };
            prop_assert_eq!(&handled.sends[0], &(7, expected));
        }
        _ => prop_assert!(handled.sends.is_empty()),
    }
    Ok(())
}

fn world() -> World {
    World { store: Store::new(&BOUNDS), kept: Vec::new() }
}

/// A Lemma_Pool with the Jobs 0 to 3 registered.
fn registered() -> Store {
    let mut store = Store::new(&BOUNDS);
    for k in 0..4 {
        let handled = store.handle(k as u64, &Message::PoolRegister(registration(k))).expect("a registration");
        assert_eq!(handled.action, TlaAction::PoolRegister);
    }
    store
}

fn give(store: &mut Store, m: &LemmaMessage) -> dp_pool::Handled {
    store.handle(9, &Message::PoolLemma(m.clone())).expect("a Lemma is a message for the pool")
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_pool", 300))]

    /// Property 22: for any sequence of messages, of well-formed Lemmas, of
    /// Lemmas that criteria 2 to 6 discard, of messages with any fields and
    /// of changed bytes, the Lemma_Pool handles each one, and after each
    /// one it is within the bounds of P3.6.1; the end or the drop of a
    /// Session removes the items of that Session and no others (P3.6.5),
    /// and nothing is stored after a restart (P3.6.6).
    #[test]
    fn property_22_pool_bounds(ops in prop::collection::vec(arb_op(), 0..60)) {
        let mut world = world();
        for op in &ops {
            apply(&mut world, op)?;
        }
    }

    /// Any bytes at all, as a message and as the fields of a Lemma message.
    #[test]
    fn any_bytes_are_handled(
        inputs in prop::collection::vec(prop::collection::vec(any::<u8>(), 0..200), 0..10),
        job in 0usize..4,
    ) {
        let mut store = registered();
        for bytes in &inputs {
            if let Some(message) = sexp::parse(bytes, 1 << 20).ok().and_then(|v| Message::decode(&v).ok()) {
                store.handle(1, &message);
            }
            let as_text = lemma(&String::from_utf8_lossy(bytes), &base_record(), job);
            let raw = LemmaMessage { text: bytes.clone(), ..as_text.clone() };
            let as_record = LemmaMessage { record: bytes.clone(), ..as_text.clone() };
            for m in [as_text, raw, as_record] {
                give(&mut store, &m);
                if let Err(e) = store.check() {
                    return Err(TestCaseError::fail(e));
                }
            }
        }
    }

    /// P3.6.2 and P3.6.4: an item that arrives again, and an item with the
    /// same canonical printed form, Dependency_Set and used Lemmas as a
    /// stored one of its Goal_Version, are discarded, and the pool is as it
    /// was after the first.
    #[test]
    fn the_first_of_two_equal_items_wins(
        record in arb_record(),
        text in 0..TEXTS.len(),
        job in 0usize..4,
        second in 0usize..4,
        seed in any::<Option<u64>>(),
    ) {
        let mut store = registered();
        let x1 = lemma(TEXTS[text].0, &record, job);
        prop_assert_eq!(give(&mut store, &x1).action, TlaAction::PoolStore);
        let once = snapshot(&store);

        // P3.6.2: the same item again.
        let again = give(&mut store, &x1);
        prop_assert_eq!(again.discarded, Some(Why::Duplicate));
        prop_assert_eq!(&snapshot(&store), &once);

        // P3.6.4: another spelling, from another run of the same Job or of
        // another Job: another identifier, the same content.
        let other = ProvenanceRecord { seed, worker: format!("{}x", record.worker), ..record.clone() };
        let x2 = lemma(TEXTS[text].1, &other, second);
        prop_assert_ne!(x1.id, x2.id);
        let handled = give(&mut store, &x2);
        let same_version = registration(job).session == registration(second).session && registration(job).goal == registration(second).goal;
        if same_version {
            prop_assert_eq!(handled.discarded, Some(Why::Duplicate));
            prop_assert_eq!(&snapshot(&store), &once);
            prop_assert_eq!(store.item(&session_of(job), &x1.id), Some(&x1));
            prop_assert_eq!(store.item(&session_of(second), &x2.id), None);
        } else {
            // Criterion 6 is about one Goal_Version of one Session.
            prop_assert_eq!(handled.action, TlaAction::PoolStore);
        }

        // Another Dependency_Set or other used Lemmas: another item.
        let mut used = record.used.clone();
        used.push(Hash([8; 32]));
        let x3 = lemma(TEXTS[text].0, &ProvenanceRecord { used, ..record.clone() }, job);
        prop_assert_eq!(give(&mut store, &x3).action, TlaAction::PoolStore);
    }

    /// Criteria 1 and 2 at the bound: the Goal_Version of a Session takes
    /// `max_items` items and not one more, and the other Goal_Versions and
    /// Sessions still take theirs.
    #[test]
    fn the_quota_is_exact(job in 0usize..4, other in 0usize..4, kept in 0usize..5) {
        let mut store = registered();
        let numbered = |n: usize| ProvenanceRecord { seed: Some(n as u64), used: vec![Hash([n as u8; 32])], ..base_record() };
        for n in 0..BOUNDS.max_items as usize {
            prop_assert_eq!(give(&mut store, &lemma(TEXTS[n].0, &numbered(n), job)).action, TlaAction::PoolStore);
        }
        let full = snapshot(&store);
        let one_more = give(&mut store, &lemma(TEXTS[4].0, &numbered(kept + 10), job));
        prop_assert_eq!(one_more.discarded, Some(Why::Full));
        prop_assert_eq!(&snapshot(&store), &full);
        let elsewhere = give(&mut store, &lemma(TEXTS[4].0, &numbered(kept + 10), other));
        let same_version = registration(job).session == registration(other).session && registration(job).goal == registration(other).goal;
        prop_assert_eq!(elsewhere.discarded, same_version.then_some(Why::Full));
    }

    /// Criterion 3 at the bound: a Lemma of exactly `max_lemma_bytes` bytes
    /// is stored, and one byte more is discarded for its size before it is
    /// parsed: also when it is no term.
    #[test]
    fn the_size_bound_is_exact(job in 0usize..4, over in 1usize..50, term in any::<bool>()) {
        let limit = BOUNDS.max_lemma_bytes as usize;
        let mut store = registered();
        let longest = "a".repeat(limit);
        prop_assert_eq!(give(&mut store, &lemma(&longest, &base_record(), job)).action, TlaAction::PoolStore);
        let stored = snapshot(&store);
        let text = if term { "b".repeat(limit + over) } else { "(".repeat(limit + over) };
        let handled = give(&mut store, &lemma(&text, &base_record(), job));
        prop_assert_eq!(handled.discarded, Some(Why::TooLarge));
        prop_assert_eq!(&snapshot(&store), &stored);
        // Within the bound the same bytes are discarded for what they are.
        let handled = give(&mut store, &lemma("(", &base_record(), job));
        prop_assert_eq!(handled.discarded, Some(Why::Malformed));
    }

    /// Criterion 4 at the bound: the total takes an item that fills it to
    /// the last byte, and not one that is one byte larger.
    #[test]
    fn the_total_bound_is_exact(job in 0usize..4, text in 0..TEXTS.len()) {
        let first = lemma("p", &base_record(), job);
        let second = lemma(TEXTS[text].0, &ProvenanceRecord { seed: Some(1), ..base_record() }, job);
        let exact = stored_size(&first) + stored_size(&second);
        for (max_total_bytes, fits) in [(exact, true), (exact - 1, false)] {
            let mut store = Store::new(&Config { max_total_bytes, ..BOUNDS });
            store.handle(0, &Message::PoolRegister(registration(job)));
            prop_assert_eq!(give(&mut store, &first).action, TlaAction::PoolStore);
            let handled = give(&mut store, &second);
            prop_assert_eq!(handled.discarded, (!fits).then_some(Why::TotalFull));
            prop_assert_eq!(store.state().total, if fits { exact } else { stored_size(&first) });
            prop_assert!(store.check().is_ok());
        }
    }

    /// Criterion 5: an item of a Job that is not registered, one with
    /// another identifier than its hash, and one whose record is none, are
    /// discarded, each with its reason.
    #[test]
    fn what_is_not_an_item_is_discarded(job in 0usize..4, text in 0..TEXTS.len(), record in arb_record()) {
        let mut store = registered();
        let good = lemma(TEXTS[text].0, &record, job);
        let wrong_id = LemmaMessage { id: Hash([9; 32]), ..good.clone() };
        prop_assert_eq!(give(&mut store, &wrong_id).discarded, Some(Why::Malformed));
        let no_record = LemmaMessage { record: b"(provenance-record)".to_vec(), ..good.clone() };
        prop_assert_eq!(give(&mut store, &no_record).discarded, Some(Why::Malformed));
        let stranger = lemma(TEXTS[text].0, &record, 5);
        prop_assert_eq!(give(&mut store, &stranger).discarded, Some(Why::Unregistered));
        prop_assert!(store.items().next().is_none());
        prop_assert_eq!(store.discards, 3);
        prop_assert_eq!(give(&mut store, &good).action, TlaAction::PoolStore);
    }

    /// R3.1 criteria 11 to 13 at the shell: a Lemma goes to the other Jobs
    /// of its Goal_Version, each on the connection that registered it and
    /// under the name that its Worker gave it; a Job that registers again
    /// on another connection gets it there; an ended Job gets nothing.
    #[test]
    fn forwards_go_where_the_job_registered(record in arb_record(), moved in any::<bool>(), ended in any::<bool>()) {
        let mut store = Store::new(&BOUNDS);
        // Jobs 0 and 4 have one Goal_Version of one Session; Job 2 another.
        for k in [0usize, 4, 2] {
            store.handle(10 + k as u64, &Message::PoolRegister(registration(k)));
        }
        if moved {
            let again = store.handle(99, &Message::PoolRegister(registration(4))).expect("a registration");
            prop_assert_eq!(again.action, TlaAction::PoolRegister);
        }
        if ended {
            store.handle(14, &Message::PoolJobEnd { job_id: "job4".into() });
        }
        let m = lemma(TEXTS[0].0, &record, 0);
        let handled = give(&mut store, &m);
        let expected = match ended {
            true => Vec::new(),
            false => vec![(if moved { 99 } else { 14 }, Message::PoolForward { job_id: "job4".into(), lemma: m })],
        };
        prop_assert_eq!(handled.sends, expected);
        prop_assert!(store.check().is_ok());
    }
}

// ---- The machine, over Lemmas and Instantiation_Hints

use dp_core::{
    forward::Registration,
    pool::{self, Input, Item, Kind, Received, State},
};

const MACHINE: pool::Config = pool::Config { max_items: 3, max_lemma_bytes: 30, max_hint_bytes: 20, max_total_bytes: 200, max_jobs: 4 };

fn arb_machine_registration() -> impl Strategy<Value = Registration> {
    (0u64..5, 0u64..2, 0u64..2, any::<bool>()).prop_map(|(job, session, goal_version, import_mark)| Registration {
        job,
        session,
        goal_version,
        base_task_hash: 1,
        driver: 1,
        pipeline: 1,
        group: None,
        import_mark,
    })
}

/// A pool item as the shell describes it: mostly one that is stored, with
/// sizes around the bounds.
fn arb_received() -> impl Strategy<Value = Received> {
    ((0u64..12, any::<bool>(), 0u64..5), (0u64..35, 0u64..90, 0u64..6), (prop::bool::weighted(0.9), prop::bool::weighted(0.9))).prop_map(
        |((id, lemma, job), (text_size, size, content), (parsed, id_matches))| Received {
            id,
            kind: if lemma { Kind::Lemma } else { Kind::Hint },
            job,
            text_size,
            size,
            parsed,
            id_matches,
            content,
        },
    )
}

fn arb_machine_input() -> impl Strategy<Value = Input> {
    prop_oneof![
        3 => arb_machine_registration().prop_map(Input::Register),
        8 => arb_received().prop_map(Input::Item),
        1 => (0u64..5).prop_map(|job| Input::JobEnd { job }),
        1 => (0u64..2).prop_map(|session| Input::SessionEnd { session }),
        1 => (0u64..2).prop_map(|session| Input::SessionDrop { session }),
        1 => (0u64..2, 0u64..12).prop_map(|(session, id)| Input::Read { session, id }),
        1 => Just(Input::Restart),
    ]
}

/// A pool that some inputs led to.
fn arb_state() -> impl Strategy<Value = State> {
    prop::collection::vec(arb_machine_input(), 0..30).prop_map(|inputs| {
        let mut state = pool::restart(&MACHINE);
        for input in inputs {
            state = pool::step(state, input).state;
        }
        state
    })
}

/// The bounds of P3.6.1 that a state of the machine shows. The printed size
/// of an item is not part of it: `sizes` has it for the items that the test
/// saw stored.
fn within_bounds(s: &State, sizes: &[(Item, u64)]) -> Result<(), TestCaseError> {
    for item in &s.items {
        let same = s.items.iter().filter(|i| i.session == item.session && i.goal_version == item.goal_version).count();
        prop_assert!(same as u64 <= s.config.max_items, "{same} items of one Goal_Version");
        if let Some((_, text_size)) = sizes.iter().find(|(i, _)| i == item) {
            let limit = match item.kind {
                Kind::Lemma => s.config.max_lemma_bytes,
                Kind::Hint => s.config.max_hint_bytes,
            };
            prop_assert!(*text_size <= limit, "a stored {:?} of {text_size} bytes", item.kind);
        }
    }
    prop_assert_eq!(s.total, s.items.iter().map(|i| i.size).sum::<u64>());
    prop_assert!(s.total <= s.config.max_total_bytes);
    Ok(())
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_pool", 1000))]

    /// P3.6.1, P3.6.3, P3.6.5 and P3.6.6 for the machine, over Lemmas and
    /// Instantiation_Hints: after every step the bounds hold; a discard
    /// returns the state that it got, no effect and one log entry; the end
    /// of a Session leaves the items of the other Sessions as they were,
    /// in their order; a restart leaves nothing.
    #[test]
    fn the_machine_stays_within_its_bounds(inputs in prop::collection::vec(arb_machine_input(), 0..80)) {
        let mut state = pool::restart(&MACHINE);
        let mut sizes: Vec<(Item, u64)> = Vec::new();
        for input in inputs {
            let before = state.clone();
            let out = pool::step(state, input);
            state = out.state;
            within_bounds(&state, &sizes)?;
            if out.action == TlaAction::Discard {
                prop_assert_eq!(&state, &before);
                prop_assert!(out.effects.is_empty());
                prop_assert_eq!(out.log.len(), 1);
            } else {
                prop_assert!(out.log.is_empty());
            }
            match input {
                Input::Item(r) if out.action == TlaAction::PoolStore => {
                    prop_assert_eq!(&state.items[..before.items.len()], &before.items[..]);
                    let item = *state.items.last().expect("a stored item");
                    prop_assert!(r.parsed && r.id_matches && item.id == r.id && item.kind == r.kind && item.size == r.size);
                    let source = before.jobs.iter().find(|j| j.job == r.job).expect("the source is registered");
                    prop_assert_eq!((item.session, item.goal_version, item.from), (source.session, source.goal_version, r.job));
                    sizes.push((item, r.text_size));
                    within_bounds(&state, &sizes)?;
                }
                Input::Item(_) => prop_assert_eq!(out.action, TlaAction::Discard),
                Input::SessionEnd { session } | Input::SessionDrop { session } => {
                    let others: Vec<Item> = before.items.iter().copied().filter(|i| i.session != session).collect();
                    prop_assert_eq!(&state.items, &others);
                    prop_assert!(state.jobs.iter().all(|j| j.session != session));
                }
                Input::Restart => prop_assert!(state.items.is_empty() && state.jobs.is_empty() && state.total == 0),
                Input::Read { .. } => prop_assert_eq!(&state, &before),
                Input::Register(_) | Input::JobEnd { .. } => {
                    prop_assert_eq!((&state.items, state.total), (&before.items, before.total));
                }
            }
        }
    }

    /// P3.6.2: `insert(insert(P, x), x) = insert(P, x)`, for a Lemma and for
    /// an Instantiation_Hint, stored or not.
    #[test]
    fn inserting_twice_is_inserting_once(state in arb_state(), x in arb_received()) {
        let mut once = state;
        let stored = pool::insert(&mut once, &x);
        let mut twice = once.clone();
        prop_assert_eq!(pool::insert(&mut twice, &x), None, "the second copy was stored");
        prop_assert_eq!(&twice, &once);
        if stored.is_some() {
            prop_assert_eq!(pool::judge(&once, &x), pool::Judgement::Discard(Why::Duplicate));
        }
    }

    /// P3.6.4: of two items of one Session and Goal_Version with equal
    /// content, whatever their identifiers, kinds and sizes are, the first
    /// stays: `insert(insert(P, x1), x2) = insert(P, x1)`.
    #[test]
    fn the_first_of_two_equal_contents_stays(state in arb_state(), x1 in arb_received(), x2 in arb_received(), other_job in 0u64..5) {
        let mut first = state;
        let Some(a) = pool::insert(&mut first, &x1) else { return Ok(()) };
        // From the same Job, or from another Job of the same Goal_Version.
        let job = match first.jobs.iter().find(|j| j.job == other_job) {
            Some(b) if b.session == a.session && b.goal_version == a.goal_version => other_job,
            _ => x1.job,
        };
        let x2 = Received { job, content: x1.content, ..x2 };
        let mut second = first.clone();
        prop_assert_eq!(pool::insert(&mut second, &x2), None);
        prop_assert_eq!(&second, &first);
    }

    /// Criteria 2 to 6 in their order: the size, then what the item is, then
    /// its source, then a stored copy, then the quota, then the total.
    #[test]
    fn the_first_failing_check_gives_the_reason(state in arb_state(), x in arb_received()) {
        let limit = match x.kind {
            Kind::Lemma => state.config.max_lemma_bytes,
            Kind::Hint => state.config.max_hint_bytes,
        };
        let source = state.jobs.iter().find(|j| j.job == x.job);
        let of_version = |a: &Registration| -> Vec<&Item> {
            state.items.iter().filter(|i| i.session == a.session && i.goal_version == a.goal_version).collect()
        };
        let expected = if x.text_size > limit {
            pool::Judgement::Discard(Why::TooLarge)
        } else if !x.parsed || !x.id_matches {
            pool::Judgement::Discard(Why::Malformed)
        } else if let Some(a) = source {
            if of_version(a).iter().any(|i| i.content == x.content) {
                pool::Judgement::Discard(Why::Duplicate)
            } else if of_version(a).len() as u64 >= state.config.max_items {
                pool::Judgement::Discard(Why::Full)
            } else if state.total + x.size > state.config.max_total_bytes {
                pool::Judgement::Discard(Why::TotalFull)
            } else {
                pool::Judgement::Store(*a)
            }
        } else {
            pool::Judgement::Discard(Why::Unregistered)
        };
        prop_assert_eq!(pool::judge(&state, &x), expected);
    }
}
