//! The exchange of Lemmas of the Job that a Worker runs (design C6; R3.1,
//! R3.2, R4.1 criteria 13 and 19).
//!
//! The solver of a Job with a Lemma socket writes what it learns in its own
//! names. The Worker renames an export to Canonical_Names, applies the
//! export filters, writes the Provenance_Record and sends the signed Lemma
//! to the Lemma_Pool. What the Lemma_Pool forwards for the Job goes through
//! the Admission_Checker; an admitted Lemma is recorded as delivered,
//! renamed to the names of the Job's print and written to the solver.
//!
//! What is decided is decided in dp-core: `export_filter`, `on_export`,
//! `on_pool_item`, `pending_release`. Here the facts are computed and the
//! outcomes carried out. Nothing here touches the network or the socket:
//! an [`Actions`] says what the shell sends, writes and logs.

use dp_canon::{rename, script::Term, CanonFailure, CanonMap, Input};
use dp_core::{
    admission::{export_filter, Lemma, Target, View},
    worker::{on_export, on_pool_item, pending_release, Exchange, Outcome},
};
use dp_formats::{
    cluster::{Job, JobRegistration, JobSharing, Message, Revocation, SignedRegistry, TaskBlob},
    hash::Hash,
    lemma::Vocabulary,
    provenance::{LemmaMessage, ProvenanceRecord},
    registry::Registry,
    solver_channel::ChannelMessage,
};
use dp_shell::admission::{self, Numbers, TargetFacts};
use ed25519_dalek::{SigningKey, VerifyingKey};

/// The bounds of the exchange of one Job.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bounds {
    /// `<TBD-42>`: the most Lemmas in the pending queue of a Job.
    pub max_pending: u64,
    /// `<TBD-41>`, in microseconds: how long a Lemma is held.
    pub max_age: u64,
    /// `<TBD-12>`: the most bytes of a Lemma text.
    pub lemma_bytes: usize,
}

/// Working values (TBD-12, TBD-41, TBD-42), not proposals. The time is
/// above the working forwarding bound of the Lemma_Pool plus a message
/// delay, so a held Lemma does not time out before its used Lemmas can
/// arrive.
pub const WORKING: Bounds = Bounds { max_pending: 64, max_age: 10_000_000, lemma_bytes: 1 << 16 };

/// The Worker registry as this Worker has it: what the operator signed,
/// whatever channel brought it (R1.3 criteria 9 to 11).
#[derive(Clone, Debug, Default)]
pub struct Authority {
    /// `None`: no operator key is configured, and no signature is valid.
    operator: Option<VerifyingKey>,
    registry: Option<Registry>,
    revoked: Vec<(String, [u8; 32])>,
}

impl Authority {
    pub fn new(operator: Option<VerifyingKey>) -> Authority {
        Authority { operator, registry: None, revoked: Vec::new() }
    }

    /// A registry counts with the operator's signature, when it is newer
    /// than the one in use.
    pub fn registry_arrived(&mut self, signed: &SignedRegistry) -> bool {
        let valid = self.operator.as_ref().is_some_and(|operator| signed.verifies(operator));
        let newer = self.registry.as_ref().is_none_or(|held| signed.registry.version > held.version);
        if valid && newer {
            self.registry = Some(signed.registry.clone());
        }
        valid && newer
    }

    pub fn revocation_arrived(&mut self, revocation: &Revocation) -> bool {
        let valid = self.operator.as_ref().is_some_and(|operator| revocation.verifies(operator));
        let entry = (revocation.worker.clone(), revocation.key);
        if valid && !self.revoked.contains(&entry) {
            self.revoked.push(entry);
        }
        valid
    }

    /// The registry in use; without one nobody is registered.
    fn registry(&self) -> Registry {
        self.registry.clone().unwrap_or(Registry { version: 0, workers: Vec::new() })
    }
}

/// What the shell does for the exchange after an event.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Actions {
    /// For the Lemma_Pool, in order.
    pub to_pool: Vec<Message>,
    /// For the solver's Lemma socket, in order. Each is in the delivered
    /// set already (R3.1 criterion 10).
    pub to_solver: Vec<ChannelMessage>,
    /// Discards, rejections and drops, each with its reason.
    pub log: Vec<String>,
}

/// The exchange of the Job that runs.
pub struct JobExchange {
    job_id: String,
    registration: JobRegistration,
    canon: Result<CanonMap, CanonFailure>,
    vocabulary: Vocabulary,
    /// The Canonical_Names of the declarations and Assertions of the
    /// print: the default Dependency_Set (R3.2 criterion 2).
    items: Vec<String>,
    logic: String,
    /// The record of an export, but for its used Lemmas.
    record: ProvenanceRecord,
    numbers: Numbers,
    exchange: Exchange,
    /// The Lemma messages of the pending queue, each with its number.
    held: Vec<(u64, LemmaMessage)>,
    /// The delivered set, in the order of delivery.
    imports: Vec<Hash>,
    bounds: Bounds,
}

impl JobExchange {
    /// The exchange of a Job that was submitted for it. The Printed_Goal is
    /// canonicalized once; with a canonicalization failure nothing leaves
    /// or enters the Job (R4.1 criterion 13), and it is registered all the
    /// same.
    pub fn new(job: &Job, sharing: &JobSharing, blob: &TaskBlob, worker: &str, binary_hash: Hash, bounds: Bounds) -> JobExchange {
        let canon = dp_canon::canonicalize(&Input {
            print: &blob.goal,
            partitions: &[],
            goal_path: &job.goal,
            driver_hash: &blob.driver,
            pipeline_hash: &blob.pipeline,
        });
        let (vocabulary, mut items, logic, neg_goal) = match &canon {
            Ok(map) => {
                let vocabulary = Vocabulary::of_script(map.canonical.as_bytes(), usize::MAX).unwrap_or_else(|_| Vocabulary::new());
                let mut items: Vec<String> = map.vocabulary.keys().cloned().collect();
                items.extend(map.assertions.iter().map(|a| a.name.clone()));
                items.push(map.goal.clone());
                (vocabulary, items, map.logic.clone(), map.goal.clone())
            }
            Err(_) => (Vocabulary::new(), Vec::new(), String::new(), String::new()),
        };
        items.sort();
        items.dedup();
        let mut numbers = Numbers::new();
        let record = ProvenanceRecord {
            goal: job.goal.clone(),
            goal_hash: job.goal_hash,
            job: job.job_id.clone(),
            base_task_hash: sharing.base_task_hash,
            partitions: Vec::new(),
            logic: logic.clone(),
            prover: job.prover.clone(),
            seed: job.seed,
            config: job.config.clone(),
            driver_hash: blob.driver.clone(),
            binary_hash,
            worker: worker.to_string(),
            // The solver reports no Dependency_Set, so it is the default
            // one, which has the Negated_Goal_Assertion (R3.2 criterion 2).
            deps: items.clone(),
            used: Vec::new(),
            neg_goal_in_deps: items.contains(&neg_goal),
            neg_goal,
        };
        JobExchange {
            job_id: job.job_id.clone(),
            registration: JobRegistration {
                job_id: job.job_id.clone(),
                session: sharing.session.clone(),
                goal: job.goal.clone(),
                goal_hash: job.goal_hash,
                base_task_hash: sharing.base_task_hash,
                driver_hash: blob.driver.clone(),
                pipeline_hash: blob.pipeline.clone(),
                group: sharing.group.clone(),
                import: sharing.import,
            },
            exchange: Exchange {
                job: numbers.job(&job.job_id),
                import_mark: sharing.import,
                max_pending: bounds.max_pending,
                max_age: bounds.max_age,
                delivered: Vec::new(),
                exported: Vec::new(),
                pending: Vec::new(),
            },
            canon,
            vocabulary,
            items,
            logic,
            record,
            numbers,
            held: Vec::new(),
            imports: Vec::new(),
            bounds,
        }
    }

    pub fn job_id(&self) -> &str {
        &self.job_id
    }

    /// The Job registration message (R3.1 criterion 12). It is sent again
    /// on every new connection to the Lemma_Pool.
    pub fn register(&self) -> Message {
        Message::PoolRegister(self.registration.clone())
    }

    /// The Job-end message (R3.1 criterion 13).
    pub fn end(&self) -> Message {
        Message::PoolJobEnd { job_id: self.job_id.clone() }
    }

    /// The import list of a Result of the Job: what was delivered, in the
    /// order of delivery (R3.1 criterion 4).
    pub fn imports(&self) -> &[Hash] {
        &self.imports
    }

    /// Whether Lemmas wait in the pending queue.
    pub fn holds(&self) -> bool {
        !self.exchange.pending.is_empty()
    }

    fn facts(&self) -> TargetFacts<'_> {
        TargetFacts {
            goal: &self.registration.goal,
            goal_hash: self.registration.goal_hash,
            driver_hash: &self.registration.driver_hash,
            pipeline_hash: &self.registration.pipeline_hash,
            logic: &self.logic,
            canon_failed: self.canon.is_err(),
            vocabulary: &self.vocabulary,
            items: &self.items,
            partitioning: false,
            partitions: &[],
            limit: self.bounds.lemma_bytes,
        }
    }

    /// What the Admission_Checker reads for a decision now: the target,
    /// the held Lemmas and the registry view.
    fn read(&mut self, authority: &Authority) -> (Target, Vec<Lemma>, View) {
        let registry = authority.registry();
        let mut numbers = std::mem::take(&mut self.numbers);
        let facts = self.facts();
        let target = facts.target(&mut numbers);
        let held = self.held.iter().map(|(_, message)| admission::lemma(&mut numbers, message, &facts, &registry)).collect();
        let view = admission::view(&mut numbers, &registry, &authority.revoked);
        self.numbers = numbers;
        (target, held, view)
    }

    fn name_of(&self, number: u64) -> String {
        self.numbers.value("id", number).map(hex).unwrap_or_else(|| "?".to_string())
    }

    /// Carries out what dp-core decided. `arrived`: the Lemma of this event
    /// with its number, which may be sent, delivered or held.
    fn carry_out(&mut self, outcomes: Vec<Outcome>, arrived: Option<(u64, LemmaMessage)>, out: &mut Actions) {
        let job = self.job_id.clone();
        let of_event = |id: u64| arrived.as_ref().filter(|(number, _)| *number == id).map(|(_, message)| message.clone());
        for outcome in outcomes {
            match outcome {
                Outcome::Exported { id } => {
                    if let Some(message) = of_event(id) {
                        out.to_pool.push(Message::PoolLemma(message));
                    }
                }
                Outcome::ExportDropped { id } => {
                    out.log.push(format!(
                        "{job}: the export {} is not sent: it did not pass the export filters, or it was exported before",
                        self.name_of(id)
                    ));
                }
                Outcome::Delivered { id } => {
                    let from_queue = self.held.iter().position(|(number, _)| *number == id).map(|at| self.held.remove(at).1);
                    let Some(message) = from_queue.or_else(|| of_event(id)) else { continue };
                    // In the delivered set before it is written (R3.1
                    // criterion 10).
                    self.imports.push(message.id);
                    let renamed =
                        Term::parse(&message.text, self.bounds.lemma_bytes).ok().map(|term| rename::deliver(&self.canon, &[term]));
                    match renamed {
                        Some(rename::Outcome::Renamed(terms)) if terms.len() == 1 => {
                            out.to_solver.push(ChannelMessage::ImportLemma { text: terms[0].print().into_bytes() });
                        }
                        // R4.1 criterion 19: a name without a source name.
                        // The Lemma stays in the import list: a Result that
                        // lists more than its solver got is not wrong.
                        _ => out.log.push(format!(
                            "{job}: the Lemma {} is not written to the solver: it does not rename",
                            hex(&message.id.0)
                        )),
                    }
                }
                Outcome::Held { id } => {
                    if let Some(message) = of_event(id) {
                        self.held.push((id, message));
                    }
                    out.log.push(format!("{job}: the Lemma {} is rejected (used-Lemma order) and held", self.name_of(id)));
                }
                Outcome::Rejected { id, reason } => {
                    out.log.push(format!("{job}: the Lemma {} is rejected ({reason:?})", self.name_of(id)));
                }
                Outcome::Discarded { id } => {
                    out.log.push(format!(
                        "{job}: the Lemma {} is discarded: it is for a Job that does not run here or has no import mark",
                        self.name_of(id)
                    ));
                }
                // Without a change and without a word (R3.1 criterion 8).
                Outcome::Duplicate { .. } => {}
            }
        }
        // The messages that are kept are those of dp-core's queue.
        let pending = &self.exchange.pending;
        self.held.retain(|(number, _)| pending.iter().any(|h| h.id == *number));
    }

    /// What the solver wrote to its Lemma socket.
    pub fn exported(&mut self, message: ChannelMessage, key: &SigningKey, authority: &Authority, now: u64) -> Actions {
        let mut out = Actions::default();
        let job = self.job_id.clone();
        let text = match message {
            ChannelMessage::ExportLemma { text } => text,
            // Instantiation_Hints are exchanged with cross-Goal sharing of
            // them (R4.4); until then a hint goes nowhere.
            ChannelMessage::ExportHint { .. } => {
                out.log.push(format!("{job}: an Instantiation_Hint is dropped: hints are not exchanged"));
                return out;
            }
            ChannelMessage::ImportLemma { .. } | ChannelMessage::ImportInstance { .. } => return out,
        };
        if text.len() > self.bounds.lemma_bytes {
            out.log.push(format!("{job}: an export of {} bytes is dropped: over the limit", text.len()));
            return out;
        }
        let Ok(term) = Term::parse(&text, self.bounds.lemma_bytes) else {
            out.log.push(format!("{job}: an export is dropped: it is no term"));
            return out;
        };
        let canonical = match rename::export(&self.canon, &[term]) {
            rename::Outcome::Renamed(terms) if terms.len() == 1 => terms[0].print().into_bytes(),
            rename::Outcome::Renamed(_) => return out,
            rename::Outcome::Dropped(dropped) => {
                out.log.push(format!(
                    "{job}: an export is dropped: symbols without a Canonical_Name {:?}, bound names {:?}",
                    dropped.unmapped, dropped.captured
                ));
                return out;
            }
            rename::Outcome::Failed => {
                out.log.push(format!("{job}: an export is dropped: the Printed_Goal has a canonicalization failure"));
                return out;
            }
        };
        let (target, held, view) = self.read(authority);
        let Some(reading) =
            admission::reading(&mut self.numbers, &canonical, &self.vocabulary, &self.logic, self.bounds.lemma_bytes)
        else {
            out.log.push(format!("{job}: an export is dropped: it is no Lemma term"));
            return out;
        };
        let passed = export_filter(self.canon.is_err(), &reading, &target.vocabulary);
        // The used Lemmas of a Lemma with the default Dependency_Set: all
        // that were delivered before the export (R3.2 criterion 2).
        let record = ProvenanceRecord { used: self.imports.clone(), ..self.record.clone() };
        let message = LemmaMessage::sign(canonical, &record, key);
        let id = self.numbers.id(&message.id);
        let outcomes = on_export(&mut self.exchange, id, passed, &held, &target, &view, now);
        self.carry_out(outcomes, Some((id, message)), &mut out);
        out
    }

    /// A Lemma that the Lemma_Pool forwarded for the Job `job_id`.
    pub fn forwarded(&mut self, job_id: &str, message: LemmaMessage, authority: &Authority, now: u64) -> Actions {
        let mut out = Actions::default();
        let (target, held, view) = self.read(authority);
        let registry = authority.registry();
        let mut numbers = std::mem::take(&mut self.numbers);
        let lemma = admission::lemma(&mut numbers, &message, &self.facts(), &registry);
        let job = numbers.job(job_id);
        self.numbers = numbers;
        let outcomes = on_pool_item(&mut self.exchange, job, &lemma, &held, &target, &view, now);
        self.carry_out(outcomes, Some((lemma.id, message)), &mut out);
        out
    }

    /// The pending queue, run at this time (R3.1 criterion 17).
    pub fn tick(&mut self, authority: &Authority, now: u64) -> Actions {
        let mut out = Actions::default();
        if self.exchange.pending.is_empty() {
            return out;
        }
        let (target, held, view) = self.read(authority);
        let outcomes = pending_release(&mut self.exchange, &held, &target, &view, now);
        self.carry_out(outcomes, None, &mut out);
        out
    }
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().take(8).map(|b| format!("{b:02x}")).collect()
}
