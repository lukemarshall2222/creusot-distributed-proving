// Feature: creusot-distributed-proving, Property 15: Provenance is well-formed, authentic and preserved
// P-ID: P3.2.1, P3.2.3, P3.2.8

//! Provenance over generated Lemma messages (R3.2), from the bytes of a
//! message to the decision of `admit`: an admitted Lemma has a record that
//! parses with every field and whose flag agrees with its Dependency_Set,
//! a text of the vocabulary-independent grammar, the identifier that is
//! the hash of its received bytes, and a tag that verifies under the
//! registered, unrevoked key of its Worker; a message that keeps its tag
//! and differs in the text, the identifier or a field of the record is
//! rejected; and the default Dependency_Set is the names of every
//! declaration, Assertion and Partition_Assumption.

use dp_core::{
    admission::{admit, Decision, Reason},
    provenance::{default_deps, prov_wf, Name, NameKind, Prov},
};
use dp_formats::{
    cluster::Configuration,
    hash::Hash,
    lemma::{self, Vocabulary},
    limits,
    provenance::{lemma_id, LemmaMessage, ProvenanceRecord},
    registry::Registry,
};
use dp_shell::admission::{self as facts, Numbers, TargetFacts};
use dp_testkit::gen::{
    lemma::{arb_lemma_with, arb_no_term, canonical, Fault, Pool, LOGIC},
    provenance::{arb_record_with, arb_tamper, mutate, tamper, Tamper, FIELDS},
    result::{stranger, worker_key},
};
use ed25519_dalek::SigningKey;
use proptest::prelude::*;

const LIMIT: usize = 1 << 12;
const GOAL: &str = "m/goal";
const DRIVER: &[u8] = b"driver";

/// The target Job: the pool of `arb_lemma` with four Hypotheses, a
/// Negated_Goal_Assertion and two Partition_Assumptions.
struct World {
    vocabulary: Vocabulary,
    items: Vec<String>,
    partitions: Vec<String>,
    config: Configuration,
    registry: Registry,
}

fn world() -> World {
    let pool = Pool::new();
    let mut items = pool.names();
    items.extend((0..4).map(|n| canonical('h', n)));
    items.push(canonical('g', 0));
    World {
        vocabulary: pool.vocabulary(),
        items,
        partitions: vec![canonical('p', 0), canonical('p', 1)],
        config: Configuration { name: "c".into(), version: "1".into(), pipeline: vec!["split".into()], ..Configuration::default() },
        registry: Registry {
            version: 1,
            workers: (0..3).map(|n| (format!("w{n}"), worker_key(n).verifying_key().to_bytes())).collect(),
        },
    }
}

impl World {
    fn target(&self) -> TargetFacts<'_> {
        TargetFacts {
            goal: GOAL,
            goal_hash: Hash([3; 32]),
            driver_hash: DRIVER,
            pipeline_hash: Box::leak(self.config.pipeline_hash().into_boxed_slice()),
            logic: LOGIC,
            canon_failed: false,
            vocabulary: &self.vocabulary,
            items: &self.items,
            partitioning: true,
            partitions: &self.partitions,
            limit: LIMIT,
        }
    }

    /// The record of a Lemma that Worker `w0` exports from a Job of the
    /// target's Goal_Version, with these names as its Dependency_Set.
    fn record(&self, deps: &[usize], partition: bool, flagged: bool) -> ProvenanceRecord {
        let mut names: Vec<String> = deps.iter().map(|k| self.items[k % (self.items.len() - 1)].clone()).collect();
        if partition {
            names.push(self.partitions[0].clone());
        }
        if flagged {
            names.push(canonical('g', 0));
        }
        names.sort();
        names.dedup();
        ProvenanceRecord {
            goal: GOAL.into(),
            goal_hash: Hash([3; 32]),
            job: "s/1/0".into(),
            base_task_hash: Hash([4; 32]),
            partitions: self.partitions.clone(),
            logic: LOGIC.into(),
            prover: "cvc5".into(),
            seed: Some(1),
            config: self.config.clone(),
            driver_hash: DRIVER.to_vec(),
            binary_hash: Hash([5; 32]),
            worker: "w0".into(),
            deps: names,
            used: Vec::new(),
            neg_goal: canonical('g', 0),
            neg_goal_in_deps: flagged,
        }
    }

    fn decide(&self, message: &LemmaMessage, revoked: &[(String, [u8; 32])]) -> Decision {
        let mut numbers = Numbers::new();
        let target = self.target();
        let lemma = facts::lemma(&mut numbers, message, &target, &self.registry);
        let view = facts::view(&mut numbers, &self.registry, revoked);
        admit(&lemma, &target.target(&mut numbers), &[], &[], &view)
    }
}

/// What P3.2.1 says of an admitted Lemma, checked on the bytes of the
/// message without the shell and without dp-core.
fn admitted_means(world: &World, message: &LemmaMessage, revoked: &[(String, [u8; 32])]) -> Result<(), String> {
    let record = ProvenanceRecord::parse(&message.record, limits::PROVENANCE_RECORD).map_err(|e| format!("the record: {e}"))?;
    if record.neg_goal_in_deps != record.deps.contains(&record.neg_goal) {
        return Err("the flag disagrees with the Dependency_Set".into());
    }
    lemma::parse(&message.text, LIMIT).map_err(|e| format!("the text: {e}"))?;
    if message.id != lemma_id(&message.text, &message.record) {
        return Err("the identifier is not the hash of the bytes".into());
    }
    let Some(key) = world.registry.key(&record.worker) else { return Err("the Worker is not registered".into()) };
    if !message.verifies(&key) {
        return Err("the tag does not verify".into());
    }
    if revoked.iter().any(|(w, k)| *w == record.worker && Some(*k) == world.registry.credential(&record.worker)) {
        return Err("the credential is revoked".into());
    }
    Ok(())
}

fn arb_text() -> BoxedStrategy<Vec<u8>> {
    arb_lemma_with(&Pool::new(), Fault::None).prop_map(|l| l.text().into_bytes()).boxed()
}

fn arb_deps() -> BoxedStrategy<(Vec<usize>, bool, bool)> {
    (proptest::collection::vec(0usize..40, 0..5), any::<bool>(), any::<bool>()).boxed()
}

/// A message with one of the faults of R3.2 criteria 6 and 7, and the
/// reason category that it is rejected with.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Wrong {
    Nothing,
    /// The flag says otherwise than the Dependency_Set; the Worker signed
    /// it so.
    Flag,
    /// The record is no record.
    Record,
    /// The text is no term.
    Text,
    /// Signed with a key that is not the Worker's.
    Stranger,
    /// The record names a Worker that the registry does not have.
    Unregistered,
    /// The Worker's credential is revoked.
    Revoked,
}

const WRONGS: [Wrong; 7] =
    [Wrong::Nothing, Wrong::Flag, Wrong::Record, Wrong::Text, Wrong::Stranger, Wrong::Unregistered, Wrong::Revoked];

fn make(world: &World, text: Vec<u8>, deps: &(Vec<usize>, bool, bool), wrong: Wrong, no_term: &[u8]) -> (LemmaMessage, Vec<(String, [u8; 32])>) {
    let mut record = world.record(&deps.0, deps.1, deps.2);
    let mut key: SigningKey = worker_key(0);
    let mut revoked = Vec::new();
    let mut text = text;
    match wrong {
        Wrong::Nothing | Wrong::Record => {}
        Wrong::Flag => record.neg_goal_in_deps = !record.neg_goal_in_deps,
        Wrong::Text => text = no_term.to_vec(),
        Wrong::Stranger => key = stranger(),
        Wrong::Unregistered => {
            record.worker = "w9".into();
            key = worker_key(9);
        }
        Wrong::Revoked => revoked.push(("w0".to_string(), worker_key(0).verifying_key().to_bytes())),
    }
    let mut message = LemmaMessage::sign(text, &record, &key);
    if wrong == Wrong::Record {
        // A record without its last field, signed and hashed as it is.
        let mut cut = record.encode();
        if let dp_formats::sexp::Sexp::List(items) = &mut cut {
            items.pop();
        }
        message.record = dp_formats::sexp::print(&cut);
        message.id = message.computed_id();
    }
    (message, revoked)
}

fn reason_of(wrong: Wrong) -> Option<Reason> {
    match wrong {
        Wrong::Nothing => None,
        Wrong::Flag | Wrong::Record | Wrong::Text => Some(Reason::Malformed),
        Wrong::Stranger | Wrong::Unregistered | Wrong::Revoked => Some(Reason::Authentication),
    }
}

fn arb_prov() -> impl Strategy<Value = Prov> {
    let kind = || proptest::sample::select(vec![NameKind::Sort, NameKind::Function, NameKind::Hypothesis, NameKind::Goal, NameKind::Partition]);
    let name = move || (kind(), 0u64..4).prop_map(|(kind, id)| Name { kind, id });
    (proptest::collection::vec(name(), 0..5), proptest::collection::vec(name(), 0..3), name(), any::<bool>(), proptest::collection::vec(0u64..5, 0..3)).prop_map(
        |(deps, partitions, neg_goal, neg_goal_in_deps, used)| Prov {
            goal_path: 0,
            goal_hash: 0,
            job: 0,
            base_task_hash: 0,
            partitions,
            logic: 0,
            config: 0,
            driver: 0,
            pipeline: 0,
            binary: 0,
            worker: 0,
            deps,
            used,
            neg_goal,
            neg_goal_in_deps,
        },
    )
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_provenance", 200))]

    #[test]
    fn an_authentic_lemma_is_admitted(text in arb_text(), deps in arb_deps()) {
        let world = world();
        let (message, revoked) = make(&world, text, &deps, Wrong::Nothing, b"");
        prop_assert_eq!(admitted_means(&world, &message, &revoked), Ok(()));
        prop_assert_eq!(world.decide(&message, &revoked), Decision::Admitted);
        // The message is read back from its bytes as it was.
        let read = LemmaMessage::parse(&message.print(), limits::LEMMA_MESSAGE);
        prop_assert_eq!(read, Ok(message));
    }

    #[test]
    fn a_fault_of_the_message_is_rejected_with_its_reason(
        text in arb_text(),
        deps in arb_deps(),
        wrong in proptest::sample::select(WRONGS.to_vec()),
        no_term in arb_no_term(&Pool::new()),
    ) {
        // R3.2 criteria 6 and 7.
        let world = world();
        let (message, revoked) = make(&world, text, &deps, wrong, &no_term);
        let decision = world.decide(&message, &revoked);
        match reason_of(wrong) {
            None => prop_assert_eq!(decision, Decision::Admitted),
            Some(reason) => {
                prop_assert_eq!(decision, Decision::Rejected(reason), "{:?}", wrong);
                prop_assert!(admitted_means(&world, &message, &revoked).is_err());
            }
        }
    }

    #[test]
    fn a_changed_message_with_the_old_tag_is_rejected(
        text in arb_text(),
        other in arb_text(),
        deps in arb_deps(),
        how in arb_tamper(),
    ) {
        // P3.2.8.
        let world = world();
        let record = world.record(&deps.0, deps.1, deps.2);
        let message = LemmaMessage::sign(text.clone(), &record, &worker_key(0));
        prop_assert_eq!(world.decide(&message, &[]), Decision::Admitted);
        let mut changed_text = other;
        if changed_text == text {
            changed_text = format!("(and {} true)", String::from_utf8_lossy(&text)).into_bytes();
        }
        let changed = tamper(&message, &record, how, &changed_text);
        prop_assert_eq!(changed.tag, message.tag);
        prop_assert!(changed != message);
        // The identifier is no longer the hash of the bytes.
        prop_assert_eq!(world.decide(&changed, &[]), Decision::Rejected(Reason::Malformed), "{:?}", how);
        // With the identifier of the changed bytes, the tag does not
        // verify. A flag that disagrees is malformed before that.
        let mut rehashed = changed.clone();
        rehashed.id = rehashed.computed_id();
        let flag = how == Tamper::Record(FIELDS - 1) || how == Tamper::Record(14);
        let wanted = if how == Tamper::Identifier {
            Decision::Admitted
        } else if flag && ProvenanceRecord::parse(&rehashed.record, limits::PROVENANCE_RECORD)
            .is_ok_and(|r| r.neg_goal_in_deps != r.deps.contains(&r.neg_goal))
        {
            Decision::Rejected(Reason::Malformed)
        } else {
            Decision::Rejected(Reason::Authentication)
        };
        prop_assert_eq!(world.decide(&rehashed, &[]), wanted, "{:?}", how);
    }

    #[test]
    fn a_record_with_one_field_changed_is_another_record(record in arb_record_with(true), which in 0..FIELDS) {
        let changed = mutate(&record, which);
        prop_assert!(changed != record);
        prop_assert!(changed.print() != record.print());
        // Both are read back as they are.
        prop_assert_eq!(ProvenanceRecord::parse(&changed.print(), limits::PROVENANCE_RECORD), Ok(changed));
        prop_assert_eq!(ProvenanceRecord::parse(&record.print(), limits::PROVENANCE_RECORD), Ok(record));
    }

    #[test]
    fn a_record_is_well_formed_exactly_when_it_says_so(p in arb_prov()) {
        // R3.2 criterion 6: the flag says what the Dependency_Set says;
        // and the names are of their kinds.
        let stated = p.neg_goal_in_deps == p.deps.contains(&p.neg_goal)
            && p.neg_goal.kind == NameKind::Goal
            && p.partitions.iter().all(|n| n.kind == NameKind::Partition);
        prop_assert_eq!(prov_wf(&p), stated);
    }

    #[test]
    fn the_default_dependency_set_names_everything(
        declarations in proptest::collection::vec((0u64..2, 0u64..6), 0..6),
        hypotheses in proptest::collection::vec(0u64..6, 0..6),
        partitions in proptest::collection::vec(0u64..6, 0..4),
    ) {
        // P3.2.3.
        let declarations: Vec<Name> = declarations
            .into_iter()
            .map(|(kind, id)| Name { kind: [NameKind::Sort, NameKind::Function][kind as usize], id })
            .collect();
        let goal = Name { kind: NameKind::Goal, id: 0 };
        let mut assertions: Vec<Name> = hypotheses.into_iter().map(|id| Name { kind: NameKind::Hypothesis, id }).collect();
        assertions.push(goal);
        let partitions: Vec<Name> = partitions.into_iter().map(|id| Name { kind: NameKind::Partition, id }).collect();
        let deps = default_deps(&declarations, &assertions, &partitions);
        let all: Vec<Name> = declarations.iter().chain(&assertions).chain(&partitions).copied().collect();
        prop_assert_eq!(&deps, &all);
        // The record with it has its flag set, and is well-formed.
        let p = Prov {
            goal_path: 0, goal_hash: 0, job: 0, base_task_hash: 0, partitions, logic: 0, config: 0, driver: 0,
            pipeline: 0, binary: 0, worker: 0, deps, used: vec![], neg_goal: goal, neg_goal_in_deps: true,
        };
        prop_assert!(prov_wf(&p));
    }

    #[test]
    fn property_15_provenance(
        text in arb_text(),
        other in arb_text(),
        deps in arb_deps(),
        wrong in proptest::sample::select(WRONGS.to_vec()),
        how in proptest::option::of(arb_tamper()),
        no_term in arb_no_term(&Pool::new()),
    ) {
        let world = world();
        let (mut message, revoked) = make(&world, text, &deps, wrong, &no_term);
        if let Some(how) = how {
            if let Ok(record) = ProvenanceRecord::parse(&message.record, limits::PROVENANCE_RECORD) {
                let mut changed_text = other;
                if changed_text == message.text {
                    changed_text.extend_from_slice(b" ");
                }
                message = tamper(&message, &record, how, &changed_text);
            }
        }
        // Whatever the message: admitted only if its record parses with
        // every field, its flag agrees with its Dependency_Set, its text
        // is a term of the grammar, its identifier is the hash of the
        // received bytes, and its tag verifies under the registered,
        // unrevoked key of its Worker.
        let decision = world.decide(&message, &revoked);
        let means = admitted_means(&world, &message, &revoked);
        if decision == Decision::Admitted {
            prop_assert_eq!(means.clone(), Ok(()));
            prop_assert!(wrong == Wrong::Nothing && how.is_none());
        }
        // And any change to text, identifier or a field of the record is
        // rejected, as is each fault of the message.
        if wrong != Wrong::Nothing || how.is_some() {
            prop_assert_ne!(decision, Decision::Admitted);
        }
        if means.is_err() {
            prop_assert!(matches!(decision, Decision::Rejected(Reason::Malformed | Reason::Authentication)), "{:?}", decision);
        }
    }
}
