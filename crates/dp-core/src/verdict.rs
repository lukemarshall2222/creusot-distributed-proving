//! The Verdict_Recorder for the proved-standalone route: Result acceptance,
//! label assignment and Verdict recording (R1.3, R1.5, R7.1).
//!
//! Fail-safe rule (design, Error Handling): `label` returns
//! proved-standalone from exactly one branch, whose condition is every
//! condition of R7.1 criterion 2. Every other branch returns a non-proof
//! label. Only `label_from_checker_output` returns certified, from exactly
//! one branch too: `label` gives a Result that needs certification
//! unchecked, until a checker run on a certificate gives it another label.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

use crate::{
    certification::needs_cert,
    frontend::{GoalId, Time},
    labels::{classify, most_informative, Outcome, ProverAnswer},
};

/// A SHA-256 digest as four words. The shell computes hashes; this module
/// only compares them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Hash {
    pub w0: u64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

/// An Assurance_Label.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Label {
    ProvedStandalone,
    Certified,
    NonProof(Outcome),
}

/// A Lock_File entry of kind Unpatched_Solver for one platform.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct UnpatchedSolver {
    /// Identifier of the prover name, interned by the shell.
    pub prover: u64,
    /// Identifier of the pinned prover version, interned by the shell.
    pub version: u64,
    pub binary_hash: Hash,
}

/// The fields of a Result that labelling reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct ResultFields {
    pub answer: ProverAnswer,
    /// The Task_Hash that the Result carries.
    pub task_hash: Hash,
    /// The Result is for a Partition, not for the whole Goal_Version.
    pub partition: bool,
    /// Number of imported Lemmas and Instantiation_Hints that it lists.
    pub imports: u64,
    pub imports_hash: Hash,
    /// Prover and version of its Solver_Configuration.
    pub prover: u64,
    pub version: u64,
    /// The solver binary hash that the run reports.
    pub binary_hash: Hash,
}

/// What the Front_End knows locally about the Job of a Result.
pub struct Context {
    pub certify_all: bool,
    /// The Job carried the import mark (R3.1 criterion 5).
    pub import_mark: bool,
    /// Task_Hash of `print_local(G)` for the Result's Driver and
    /// Transformation_Pipeline, recomputed in this Session.
    pub local_task_hash: Hash,
    /// Number of tasks that the Transformation_Pipeline yields for the Goal.
    pub task_count: u64,
    /// `H(canon([]))`, the import-set hash of no imports.
    pub empty_imports_hash: Hash,
    /// The local solver binary differed from the Lock_File when it was
    /// started (R7.7 criterion 7).
    pub local_binary_mismatch: bool,
    /// The Unpatched_Solver entries of the Lock_File.
    pub unpatched: Vec<UnpatchedSolver>,
}

/// The Result is bound to the local print: its Task_Hash is that of
/// `print_local(G)`, which is defined only for one task (R1.3 criteria 3
/// and 10).
#[logic(open)]
pub fn bound(r: ResultFields, ctx: Context) -> bool {
    pearlite! { r.task_hash == ctx.local_task_hash && ctx.task_count@ == 1 }
}

/// The Lock_File lists the Result's solver binary as an Unpatched_Solver for
/// its prover and version (R1.3 criterion 5).
#[logic(open)]
pub fn unpatched(r: ResultFields, ctx: Context) -> bool {
    pearlite! {
        exists<i> 0 <= i && i < ctx.unpatched@.len()
            && ctx.unpatched[i].prover == r.prover
            && ctx.unpatched[i].version == r.version
            && ctx.unpatched[i].binary_hash == r.binary_hash
    }
}

/// The Result is a Lemma_Dependent_Result (Glossary, R1.3 criterion 5).
#[logic(open)]
pub fn lemma_dependent(r: ResultFields, ctx: Context) -> bool {
    pearlite! {
        ctx.import_mark
            || r.imports@ != 0
            || r.imports_hash != ctx.empty_imports_hash
            || !unpatched(r, ctx)
            || ctx.local_binary_mismatch
    }
}

/// Every condition of R7.1 criterion 2 (P7.1.1, case a).
#[logic(open)]
pub fn standalone(r: ResultFields, ctx: Context) -> bool {
    pearlite! {
        !ctx.certify_all
            && r.answer == ProverAnswer::Valid
            && bound(r, ctx)
            && !r.partition
            && !lemma_dependent(r, ctx)
    }
}

/// Outcome of `accept_result`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Acceptance {
    Accepted,
    /// The Task_Hash is not that of the local print (R1.3 criterion 3).
    WrongTaskHash,
    /// The Transformation_Pipeline does not yield exactly one task (R1.3
    /// criterion 10).
    NotOneTask,
    /// The tag does not verify under the named Worker's key (R1.3 criterion 4).
    BadSignature,
    /// The named Worker is not in the operator-signed registry, or it is
    /// revoked (R1.3 criterion 9, R1.7 criterion 6).
    UnknownWorker,
    /// The Front_End did not submit this Job with this prover (R1.3
    /// criterion 6).
    NotSubmitted,
    /// The local time limit of the run is not the one that its reference
    /// time limit and the Worker's Calibration give (R1.4 criteria 6 and 7).
    LimitMismatch,
    /// The import-set hash is not the hash of the imports that the Result
    /// lists (R1.3 criterion 7).
    WrongImportsHash,
}

/// What the shell established about a Result that arrived from the Cluster.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct RemoteFacts {
    /// The tag verifies under the verification key that the registry holds
    /// for the Worker that the Result names.
    pub signature_valid: bool,
    /// The registry that the Front_End holds lists that Worker.
    pub registered: bool,
    /// The Front_End holds a revocation of that Worker.
    pub revoked: bool,
    /// The Result names an open Job of this Session and the
    /// Solver_Configuration that the Front_End submitted it with.
    pub submitted: bool,
    /// The local time limit that the Result records is the Calibration
    /// scaling of the reference time limit that the Front_End submitted,
    /// with the Calibration that the Result records.
    pub limits_consistent: bool,
    /// The import-set hash that the Result records is the hash that the
    /// Front_End computes over the imports that the Result lists.
    pub imports_consistent: bool,
}

/// The Result comes from an authentic, registered Worker, answers a Job
/// that the Front_End submitted, ran with the time limit of that Job, and
/// states its imports truthfully (P1.3.2, P1.3.4, P1.3.6, P1.3.7, P1.4.4).
#[logic(open)]
pub fn authentic(f: RemoteFacts) -> bool {
    pearlite! {
        f.signature_valid && f.registered && !f.revoked && f.submitted
            && f.limits_consistent && f.imports_consistent
    }
}

#[ensures(result == (a == b))]
pub fn same_hash(a: Hash, b: Hash) -> bool {
    a.w0 == b.w0 && a.w1 == b.w1 && a.w2 == b.w2 && a.w3 == b.w3
}

/// Accepts or discards a Result of a local Job (R1.3 criteria 3 and 10).
/// A discarded Result is never labelled.
#[ensures((result == Acceptance::Accepted) == bound(r, *ctx))]
pub fn accept_result(r: ResultFields, ctx: &Context) -> Acceptance {
    if ctx.task_count != 1 {
        Acceptance::NotOneTask
    } else if !same_hash(r.task_hash, ctx.local_task_hash) {
        Acceptance::WrongTaskHash
    } else {
        Acceptance::Accepted
    }
}

/// Accepts or discards a Result that arrived from the Cluster (R1.3
/// criteria 3, 4, 6, 7, 9 and 10, R1.4 criterion 6). Everything that
/// arrives is untrusted until this function accepts it; a discarded Result
/// is never labelled.
///
/// A Result whose time limits do not agree is discarded, which is stricter
/// than R1.4 criterion 7 asks (only its non-proof answer must stay out of
/// the Result_Cache): no answer of such a run is used at all.
#[ensures((result == Acceptance::Accepted) == (authentic(facts) && bound(r, *ctx)))]
pub fn accept_remote(r: ResultFields, ctx: &Context, facts: RemoteFacts) -> Acceptance {
    if !facts.registered || facts.revoked {
        Acceptance::UnknownWorker
    } else if !facts.signature_valid {
        Acceptance::BadSignature
    } else if !facts.submitted {
        Acceptance::NotSubmitted
    } else if !facts.limits_consistent {
        Acceptance::LimitMismatch
    } else if !facts.imports_consistent {
        Acceptance::WrongImportsHash
    } else {
        accept_result(r, ctx)
    }
}

/// Whether a Result ends the Job that it names, accepted or not (R2.2
/// criteria 5 and 24): the Worker that it names signed it, and it is for an
/// open Job as the Front_End submitted it. The Coordinator is done with such a
/// Job, so it would never end otherwise. This includes a Result of a Worker
/// that the operator revoked, which is never accepted. Anything else can be
/// made by anyone on the way, and changes nothing (P1.3.4).
#[ensures(result == (facts.signature_valid && facts.registered && facts.submitted))]
#[ensures(authentic(facts) ==> result)]
pub fn ends_job(facts: RemoteFacts) -> bool {
    facts.signature_valid && facts.registered && facts.submitted
}

/// A Worker registry that the Front_End holds or that has just arrived, from
/// whatever channel (R1.3 criteria 9 and 11).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct HeldRegistry {
    pub version: u64,
    /// It carries a valid signature by the operator signing key.
    pub signed: bool,
}

/// Which of the registries says who is registered: of those that the operator
/// signed, the one with the highest version (P1.3.9, P1.3.11). Where two have
/// the same version, which an operator does not sign, the first one held stays.
#[ensures(match result {
    Some(k) => k@ < held@.len() && held[k@].signed
        && (forall<i> 0 <= i && i < held@.len() && held[i].signed ==> held[i].version@ <= held[k@].version@)
        && (forall<i> 0 <= i && i < k@ && held[i].signed ==> held[i].version@ < held[k@].version@),
    None => forall<i> 0 <= i && i < held@.len() ==> !held[i].signed,
})]
pub fn registry_in_use(held: &[HeldRegistry]) -> Option<usize> {
    let mut best: Option<usize> = None;
    let mut k = 0;
    #[invariant(k@ <= held@.len())]
    #[invariant(match best {
        Some(b) => b@ < k@ && held[b@].signed
            && (forall<i> 0 <= i && i < k@ && held[i].signed ==> held[i].version@ <= held[b@].version@)
            && (forall<i> 0 <= i && i < b@ && held[i].signed ==> held[i].version@ < held[b@].version@),
        None => forall<i> 0 <= i && i < k@ ==> !held[i].signed,
    })]
    while k < held.len() {
        if held[k].signed {
            match best {
                Some(b) => {
                    if held[k].version > held[b].version {
                        best = Some(k);
                    }
                }
                None => best = Some(k),
            }
        }
        k += 1;
    }
    best
}

#[ensures(result == unpatched(r, *ctx))]
fn is_unpatched(r: ResultFields, ctx: &Context) -> bool {
    let mut i = 0;
    #[invariant(i@ <= ctx.unpatched@.len())]
    #[invariant(forall<j> 0 <= j && j < i@ ==> !(ctx.unpatched[j].prover == r.prover
        && ctx.unpatched[j].version == r.version
        && ctx.unpatched[j].binary_hash == r.binary_hash))]
    while i < ctx.unpatched.len() {
        let e = ctx.unpatched[i];
        if e.prover == r.prover && e.version == r.version && same_hash(e.binary_hash, r.binary_hash)
        {
            return true;
        }
        i += 1;
    }
    false
}

#[ensures(result == lemma_dependent(r, *ctx))]
pub(crate) fn is_lemma_dependent(r: ResultFields, ctx: &Context) -> bool {
    ctx.import_mark
        || r.imports != 0
        || !same_hash(r.imports_hash, ctx.empty_imports_hash)
        || !is_unpatched(r, ctx)
        || ctx.local_binary_mismatch
}

/// The Assurance_Label of a Result (R7.1 criteria 2 and 4, R7.2 criterion 6).
///
/// - P7.1.1 (a) and P7.1.5: proved-standalone exactly under the conditions
///   of R7.1 criterion 2.
/// - P7.1.3: the exclusions follow, because each excluded case falsifies
///   `standalone`.
/// - This build never labels certified.
/// - A Result that does not report a proof gets its classified answer.
#[ensures((result == Label::ProvedStandalone) == standalone(r, *ctx))]
#[ensures(result != Label::Certified)]
#[ensures(r.answer != ProverAnswer::Valid ==> exists<o> result == Label::NonProof(o))]
#[ensures(r.answer == ProverAnswer::Valid && !standalone(r, *ctx)
    ==> result == Label::NonProof(Outcome::Unchecked))]
pub fn label(r: ResultFields, ctx: &Context) -> Label {
    let dependent = is_lemma_dependent(r, ctx);
    match classify(r.answer, dependent) {
        // The answer is not a proof: its classification is the label.
        Some(outcome) => Label::NonProof(outcome),
        // The answer reports a proof.
        None => {
            let accepted = match accept_result(r, ctx) {
                Acceptance::Accepted => true,
                _ => false,
            };
            if accepted && !needs_cert(r, ctx) {
                Label::ProvedStandalone
            } else {
                // It needs certification (R5.1), or it is not bound to the
                // local print.
                Label::NonProof(Outcome::Unchecked)
            }
        }
    }
}

/// The label of a Result_Cache entry that reports a proof: the label of the
/// same fields as a Result received in the current Session, with the current
/// context (R7.1 criterion 6, P7.1.6).
#[ensures((result == Label::ProvedStandalone) == standalone(entry, *ctx))]
#[ensures(result != Label::Certified)]
pub fn cache_label(entry: ResultFields, ctx: &Context) -> Label {
    label(entry, ctx)
}

/// The Verdict of one Goal_Version.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Verdict {
    pub goal: GoalId,
    pub label: Label,
}

/// The Verdicts of a Session, strictly increasing by Goal, so a Goal has at
/// most one Verdict (R1.5 criterion 1).
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Verdicts {
    pub entries: Vec<Verdict>,
}

#[logic(open)]
pub fn increasing(s: Seq<Verdict>) -> bool {
    pearlite! { forall<i, j> 0 <= i && i < j && j < s.len() ==> s[i].goal@ < s[j].goal@ }
}

impl Invariant for Verdicts {
    #[logic(open)]
    fn invariant(self) -> bool {
        pearlite! { increasing(self.entries@) }
    }
}

/// `v` is one of the Verdicts `s`.
#[logic(open)]
pub fn recorded(s: Seq<Verdict>, v: Verdict) -> bool {
    pearlite! { exists<i> 0 <= i && i < s.len() && s[i] == v }
}

/// `s` has a Verdict for `goal`.
#[logic(open)]
pub fn has_verdict(s: Seq<Verdict>, goal: GoalId) -> bool {
    pearlite! { exists<i> 0 <= i && i < s.len() && s[i].goal == goal }
}

/// Position of the Verdict of `goal`, or where it would be inserted.
#[requires(increasing(entries@))]
#[ensures(match result {
    Ok(k) => k@ < entries@.len() && entries[k@].goal == goal,
    Err(k) => k@ <= entries@.len() && !has_verdict(entries@, goal)
        && (forall<i> 0 <= i && i < k@ ==> entries[i].goal@ < goal@)
        && (forall<i> k@ <= i && i < entries@.len() ==> goal@ < entries[i].goal@),
})]
fn position(entries: &Vec<Verdict>, goal: GoalId) -> Result<usize, usize> {
    let mut k = 0;
    #[invariant(k@ <= entries@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> entries[i].goal@ < goal@)]
    while k < entries.len() {
        if entries[k].goal == goal {
            return Ok(k);
        }
        if entries[k].goal > goal {
            return Err(k);
        }
        k += 1;
    }
    Err(k)
}

#[requires(increasing(entries@))]
#[requires(k@ <= entries@.len())]
#[requires(forall<i> 0 <= i && i < k@ ==> entries[i].goal@ < v.goal@)]
#[requires(forall<i> k@ <= i && i < entries@.len() ==> v.goal@ < entries[i].goal@)]
#[ensures(increasing(result@))]
#[ensures(recorded(result@, v))]
#[ensures(forall<w> recorded(entries@, w) ==> recorded(result@, w))]
#[ensures(forall<w> recorded(result@, w) ==> w == v || recorded(entries@, w))]
fn insert(entries: Vec<Verdict>, k: usize, v: Verdict) -> Vec<Verdict> {
    let _old = snapshot! { entries };
    let mut entries = entries;
    entries.insert(k, v);
    proof_assert! { entries[k@] == v };
    proof_assert! { forall<i> 0 <= i && i < k@ ==> entries[i] == _old[i] };
    proof_assert! { forall<i> k@ <= i && i < _old@.len() ==> entries[i + 1] == _old[i] };
    proof_assert! { forall<i> k@ < i && i < entries@.len() ==> entries[i] == _old[i - 1] };
    entries
}

/// Records the Verdict of `goal` (R1.5 criteria 1 and 8).
///
/// - Every Verdict recorded before is still recorded, unchanged.
/// - If `goal` already had a Verdict, nothing changes: a Verdict is final.
/// - Otherwise the only new Verdict is `(goal, label)`.
#[ensures(forall<w> recorded(verdicts.entries@, w) ==> recorded(result.entries@, w))]
#[ensures(has_verdict(verdicts.entries@, goal) ==> result == verdicts)]
#[ensures(!has_verdict(verdicts.entries@, goal)
    ==> recorded(result.entries@, Verdict { goal, label }))]
#[ensures(forall<w> recorded(result.entries@, w)
    ==> w == Verdict { goal, label } || recorded(verdicts.entries@, w))]
pub fn record_verdict(verdicts: Verdicts, goal: GoalId, label: Label) -> Verdicts {
    match position(&verdicts.entries, goal) {
        Ok(_) => verdicts,
        Err(k) => Verdicts { entries: insert(verdicts.entries, k, Verdict { goal, label }) },
    }
}

/// The Verdict of a Goal at the end of a Session: its recorded Verdict, and
/// otherwise the most informative non-proof outcome of its Jobs and accepted
/// Results, which is unresolved when there is none (R7.2 criterion 5). A
/// proof label comes only from a recorded Verdict.
#[ensures(match recorded {
    Some(l) => result == l,
    None => exists<o> result == Label::NonProof(o),
})]
pub fn final_label(recorded: Option<Label>, outcomes: &[Outcome]) -> Label {
    match recorded {
        Some(label) => label,
        None => Label::NonProof(most_informative(outcomes)),
    }
}

#[ensures(result == (a@ == b@))]
fn same_text(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[invariant(i@ <= a@.len())]
    #[invariant(forall<j> 0 <= j && j < i@ ==> a[j] == b[j])]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof_assert! { a@.ext_eq(b@) };
    true
}

/// Reads a label name from `proof.json`. `proved` and `certified` are the
/// names of the two proof labels. Any other name, a name of a later
/// version or a damaged one included, is a non-proof outcome (R7.2
/// criterion 10): a reader never takes an unknown label for a proof.
#[ensures(result == Label::ProvedStandalone ==> name@ == proved@)]
#[ensures(result == Label::Certified ==> name@ == certified@)]
pub fn decode_label(name: &[u8], proved: &[u8], certified: &[u8]) -> Label {
    if same_text(name, proved) {
        Label::ProvedStandalone
    } else if same_text(name, certified) {
        Label::Certified
    } else {
        Label::NonProof(Outcome::Unresolved)
    }
}

/// A Goal is in conflict when it has a proof label and some run on it
/// answered Invalid (R7.2 criterion 7). A conflict never removes the
/// Invalid answers from the record, and it is reported.
#[ensures(result == (match label { Label::NonProof(_) => false, _ => true } && invalid_answers@ > 0))]
pub fn conflict(label: Label, invalid_answers: u64) -> bool {
    match label {
        Label::NonProof(_) => false,
        _ => invalid_answers > 0,
    }
}

/// What the shell established about a certificate of a Goal (R5.3). The
/// certificate itself is untrusted: these are facts about what the pinned
/// checker said on the local print of the Goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct CheckFacts {
    /// A certificate was produced.
    pub produced: bool,
    /// The checker binary that ran has the hash of the Lock_File's checker
    /// entry, and its signature files have the hash of their entry.
    pub checker_pinned: bool,
    pub signature_pinned: bool,
    /// The checker ran on the certificate with the Front_End's own print of
    /// the Goal as the reference, and that print is one task.
    pub bound_to_local_print: bool,
    /// The checker accepted the certificate as a proof of false from
    /// exactly the assertions of the reference.
    pub accepted: bool,
    /// The certificate has no step that the checker takes on trust.
    pub complete: bool,
    /// The certificate is stored completely (R5.4), so it can be audited and
    /// replayed.
    pub stored: bool,
    /// The option list of the checker run is the one that the TCB_Document
    /// records for the format of the certificate (R5.3 criterion 13).
    pub options_listed: bool,
    /// Every formula that the certificate assumes is an Assertion of the
    /// local print, as the Front_End itself reads both (criterion 9).
    pub assumptions_asserted: bool,
    /// The certificate passes `fragment_ok` (criterion 19).
    pub in_fragment: bool,
}

/// The binding checks that a checker run does not itself make (R5.3
/// criteria 9, 13 and 19; the others are `checker_pinned`,
/// `signature_pinned` and `bound_to_local_print`).
#[logic(open)]
pub fn bindings(f: CheckFacts) -> bool {
    pearlite! { f.options_listed && f.assumptions_asserted && f.in_fragment }
}

/// The checker accepted a certificate that passes every binding check, and
/// the certificate is stored.
#[logic(open)]
pub fn checked(f: CheckFacts) -> bool {
    pearlite! {
        f.produced && f.checker_pinned && f.signature_pinned && f.bound_to_local_print && f.accepted && f.stored
            && bindings(f)
    }
}

/// Every condition under which a certificate gives the label certified
/// (R5.3 criterion 17, R7.1 criterion 3).
#[logic(open)]
pub fn certifies(f: CheckFacts) -> bool {
    pearlite! { checked(f) && f.complete }
}

/// The label that a checker run gives (design: `label_from_checker_output`).
/// `at` is when the checker's outcome and the end of the storage were both
/// known, and `deadline` the certification deadline (P5.3.1).
///
/// It is certified exactly when every fact holds by the deadline. A
/// certificate that the pinned checker accepted with steps taken on trust is
/// checked-incomplete. Anything else is unchecked: a certificate whose
/// storage failed (R5.4 criterion 6) and one that is late included.
#[ensures((result == Label::Certified) == (certifies(f) && at@ <= deadline@))]
#[ensures((result == Label::NonProof(Outcome::CheckedIncomplete))
    == (checked(f) && !f.complete && at@ <= deadline@))]
#[ensures(result != Label::ProvedStandalone)]
pub fn label_from_checker_output(f: CheckFacts, at: Time, deadline: Time) -> Label {
    let bindings = f.options_listed && f.assumptions_asserted && f.in_fragment;
    let checked = f.produced
        && f.checker_pinned
        && f.signature_pinned
        && f.bound_to_local_print
        && f.accepted
        && f.stored
        && bindings;
    if !checked || at > deadline {
        Label::NonProof(Outcome::Unchecked)
    } else if f.complete {
        Label::Certified
    } else {
        Label::NonProof(Outcome::CheckedIncomplete)
    }
}

// ---- Partitions (R3.5) ---------------------------------------------------------

/// What the shell established about a Result for a Partition, from the
/// Partition tree that the Scheduler recorded for its Goal_Version (R3.5
/// criteria 4 and 5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct PartitionFacts {
    /// The Partition that the Result names is a leaf of the recorded tree,
    /// and the one of the Job that the Result is for.
    pub in_tree: bool,
    /// The Driver hash and the Transformation_Pipeline hash of the Result's
    /// Solver_Configuration.
    pub driver: Hash,
    pub pipeline: Hash,
    /// Those that the recorded tree records.
    pub tree_driver: Hash,
    pub tree_pipeline: Hash,
    /// The Task_Hash that the Result carries.
    pub task_hash: Hash,
    /// The Task_Hash of the local print with the Partition_Assumptions that
    /// the recorded tree gives that Partition, recomputed in this Session.
    pub local_task_hash: Hash,
}

/// The Result is bound to its Partition (P3.5.3, P3.5.8).
#[logic(open)]
pub fn partition_bound(f: PartitionFacts) -> bool {
    pearlite! {
        f.in_tree && f.driver == f.tree_driver && f.pipeline == f.tree_pipeline
            && f.task_hash == f.local_task_hash
    }
}

/// What the check of a Result for a Partition says.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum PartitionCheck {
    Bound,
    /// It names a Partition that the recorded tree does not have.
    UnknownPartition,
    /// Its Solver_Configuration has another Driver hash or another
    /// Transformation_Pipeline hash than the recorded tree records.
    WrongDriver,
    /// Its Task_Hash is not the one recomputed from the local print and
    /// the Partition_Assumptions of the recorded tree.
    WrongTaskHash,
}

/// Accepts or discards a Result for a Partition (R3.5 criterion 5): the
/// first check that fails names the reason, and a Result that fails one is
/// discarded.
#[ensures((result == PartitionCheck::Bound) == partition_bound(f))]
#[ensures(result == PartitionCheck::UnknownPartition ==> !f.in_tree)]
#[ensures(result == PartitionCheck::WrongDriver ==> !(f.driver == f.tree_driver && f.pipeline == f.tree_pipeline))]
#[ensures(result == PartitionCheck::WrongTaskHash ==> f.task_hash != f.local_task_hash)]
pub fn accept_partition(f: PartitionFacts) -> PartitionCheck {
    if !f.in_tree {
        PartitionCheck::UnknownPartition
    } else if !(same_hash(f.driver, f.tree_driver) && same_hash(f.pipeline, f.tree_pipeline)) {
        PartitionCheck::WrongDriver
    } else if !same_hash(f.task_hash, f.local_task_hash) {
        PartitionCheck::WrongTaskHash
    } else {
        PartitionCheck::Bound
    }
}

/// The label of the leaf-Result set of a partitioned Goal_Version, from the
/// label that the checker run on its one Composed_Certificate gave (R3.5
/// criteria 2 and 6, R5.2 criterion 12). `covered`: the set has a Result
/// for every leaf of the recorded Partition tree.
#[logic(open)]
pub fn leaf_set_label(covered: bool, label: Label) -> Label {
    pearlite! {
        if !covered {
            Label::NonProof(Outcome::Unchecked)
        } else {
            match label {
                Label::Certified => Label::Certified,
                Label::ProvedStandalone => Label::NonProof(Outcome::Unchecked),
                Label::NonProof(o) => Label::NonProof(o),
            }
        }
    }
}

/// `leaf_set_label`, computed. A set that lacks a leaf is unchecked whatever
/// the checker said (P3.5.2), and the only proof label of a leaf-Result set
/// is certified (P3.5.4).
#[ensures(result == leaf_set_label(covered, label))]
#[ensures((result == Label::Certified) == (covered && label == Label::Certified))]
#[ensures(result != Label::ProvedStandalone)]
pub fn label_of_leaf_set(covered: bool, label: Label) -> Label {
    if !covered {
        return Label::NonProof(Outcome::Unchecked);
    }
    match label {
        Label::Certified => Label::Certified,
        Label::ProvedStandalone => Label::NonProof(Outcome::Unchecked),
        Label::NonProof(o) => Label::NonProof(o),
    }
}
