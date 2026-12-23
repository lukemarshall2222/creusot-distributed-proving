//! The Race of an Escalated_Goal (R2.2): which Goals are Hard_Goals, which
//! Jobs a Race has, when each is submitted, and how the Race ends.
//!
//! Every function takes the Race and gives back the Race after one event.
//! Nothing here sends a message or records a Verdict: the caller submits
//! the Jobs that `next_submissions` names, sends the cancellation that
//! `on_deadline` asks for, and records the Verdict of `verdict`.
//!
//! A Race that has ended goes on as a record: `on_job_end` labels a late
//! Result of it and changes nothing else.
//!
//! With the `partitioning` option a Race of a Hard_Goal also has Jobs for
//! the Partitions of the Goal_Version (R3.5): `partition_jobs` adds one per
//! leaf of the recorded Partition tree and per Portfolio entry that the
//! tree is for, and marks each with the leaf (`RaceJob::partition`, 0 for a
//! Job for the whole Goal_Version). A proof-reporting Result for a leaf
//! proves nothing of the Goal alone: the Race ends by the leaves only when
//! the certificate of a complete leaf-Result set is certified
//! (`leaves_covered`, `leaf_request`, `on_leaf_set`; criteria 4 and 5).
//!
//! The parameters of the requirement, the hardness rule (`<TBD-10>`), the
//! bound on open Jobs (`<TBD-8>`) and the Race deadline (`<TBD-9>`), are
//! arguments; this module has no value for any of them.

#[allow(unused_imports)] // `Int` is used by logic functions only
use creusot_std::logic::Int;
use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

#[cfg(creusot)]
use crate::escalation::proof_label;
#[cfg(creusot)]
use crate::verdict::leaf_set_label;
use crate::{
    certification::Tree,
    frontend::Time,
    labels::{most_informative, Outcome},
    verdict::{label_of_leaf_set, same_hash, Hash, Label},
};

/// The configured hardness rule (criterion 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum HardnessRule {
    /// Every Escalated_Goal is a Hard_Goal.
    EveryEscalated,
    /// A Goal is hard when at least this many runs of its Local_Fast_Pass
    /// ended at their time limit.
    FastTimeouts { at_least: u64 },
}

/// What a hardness rule may look at: the Goal's own runs, all of them known
/// when it is escalated.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct GoalFacts {
    /// Runs of its Local_Fast_Pass that ended as timeouts.
    pub fast_timeouts: u64,
}

/// The configured hardness rule on a Goal.
#[logic(open)]
pub fn hard(rule: HardnessRule, goal: GoalFacts) -> bool {
    pearlite! { match rule {
        HardnessRule::EveryEscalated => true,
        HardnessRule::FastTimeouts { at_least } => goal.fast_timeouts@ >= at_least@,
    } }
}

/// The classification of a Goal at the step that escalates it (criteria 1
/// and 2, P2.2.11): whether it is a Hard_Goal, or `None` when portfolio
/// racing is off or there is no cluster option, where nothing is
/// classified.
#[ensures(result == if racing && cluster { Some(hard(rule, goal)) } else { None })]
pub fn classify_hard(racing: bool, cluster: bool, rule: HardnessRule, goal: GoalFacts) -> Option<bool> {
    if !racing || !cluster {
        return None;
    }
    Some(match rule {
        HardnessRule::EveryEscalated => true,
        HardnessRule::FastTimeouts { at_least } => goal.fast_timeouts >= at_least,
    })
}

/// Where a Job of a Race is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum JobStatus {
    /// Formed, and not submitted.
    Waiting,
    /// Submitted, and not counted as ended.
    Open,
    /// Ended by a Result that reports a proof and awaits certification.
    Awaiting,
    /// Ended, with its Job outcome.
    Ended(Label),
}

/// A Job of a Race. Its number is its position in `Race::jobs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct RaceJob {
    /// The position of its Solver_Configuration in the configuration list.
    pub config: u64,
    /// The Partition that the Job is for (criterion 21): its identifier in
    /// the recorded Partition tree, from 1. Zero: the Job is for the whole
    /// Goal_Version.
    pub partition: u64,
    pub status: JobStatus,
}

/// How a Race ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum End {
    /// A Result of this Job got a proof label first (criterion 8). For a
    /// Job for a Partition: the leaf-Result set of the Race was labelled
    /// certified (R3.5 criterion 7), and `job` is the first Job of the set
    /// in the order of the Race.
    Won { job: usize, label: Label },
    /// Without a winner, under criterion 11, 13 or 16, with the most
    /// informative outcome (criterion 14).
    Lost(Outcome),
    /// The Session fell back; R1.6 decides the Verdict (criterion 20).
    Fallback,
    /// The per-goal deadline gave the Goal its Verdict (criterion 22).
    GoalDeadline,
    /// The call that the Race was for has its answer from elsewhere: why3find
    /// withdrew it, or a run on the Front_End's own machine settled it.
    Settled,
}

#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Race {
    /// The Goal was classified as a Hard_Goal: its configuration list is the
    /// Portfolio. Otherwise it is the list that the proof strategy gives.
    pub hard: bool,
    /// In the order in which they were added.
    pub jobs: Vec<RaceJob>,
    pub deadline: Time,
    /// The Coordinator was told at the deadline to cancel what is open.
    pub cancelled: bool,
    pub end: Option<End>,
}

/// The invalid-answer policy (criterion 15).
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Policy {
    Continue,
    Stop,
}

/// What ends an open Job.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum JobEnd {
    /// A failure report, a no-eligible-Worker report, a cancelled report
    /// (criterion 4), or an authentic Result that was discarded (criterion
    /// 24).
    Failed,
    /// An accepted Result whose label is known at once (criterion 5).
    Labelled(Label),
    /// An accepted Result that reports a proof and needs certification.
    NeedsCertificate,
}

// ---- What the contracts say ------------------------------------------------

/// Every Job has ended, and none awaits certification.
#[logic(open)]
pub fn all_ended(jobs: Seq<RaceJob>) -> bool {
    pearlite! { forall<i> 0 <= i && i < jobs.len() ==> match jobs[i].status {
        JobStatus::Ended(_) => true,
        _ => false,
    } }
}

/// A Result of the Race awaits certification.
#[logic(open)]
pub fn awaits(jobs: Seq<RaceJob>) -> bool {
    pearlite! { exists<i> 0 <= i && i < jobs.len() && jobs[i].status == JobStatus::Awaiting }
}

/// The Race has an open Job.
#[logic(open)]
pub fn has_open(jobs: Seq<RaceJob>) -> bool {
    pearlite! { exists<i> 0 <= i && i < jobs.len() && jobs[i].status == JobStatus::Open }
}

/// The number of open Jobs among the first `n`.
#[logic(open)]
#[variant(n)]
pub fn open_among(jobs: Seq<RaceJob>, n: Int) -> Int {
    pearlite! {
        if n <= 0 {
            0
        } else {
            open_among(jobs, n - 1) + if jobs[n - 1].status == JobStatus::Open { 1 } else { 0 }
        }
    }
}

/// One more Job is open: the count is one larger.
#[logic]
#[variant(n)]
#[requires(0 <= n && n <= a.len() && a.len() == b.len())]
#[requires(0 <= k && k < a.len() && a[k].status != JobStatus::Open && b[k].status == JobStatus::Open)]
#[requires(forall<i> 0 <= i && i < a.len() && i != k ==> a[i] == b[i])]
#[ensures(open_among(b, n) == open_among(a, n) + if k < n { 1 } else { 0 })]
fn one_more_open(a: Seq<RaceJob>, b: Seq<RaceJob>, n: Int, k: Int) {
    pearlite! { if n > 0 { one_more_open(a, b, n - 1, k) } else { () } }
}

/// A Race that has not ended may end without a winner now: criterion 11 or
/// 13, which criterion 10 holds back.
#[logic(open)]
pub fn may_end(jobs: Seq<RaceJob>, deadline: Time, now: Time) -> bool {
    pearlite! { !awaits(jobs) && (all_ended(jobs) || now@ >= deadline@) }
}

/// `best` is the most informative non-proof outcome of the ended Jobs, and
/// unresolved when there is none (P2.2.17). By `labels::rank_injective` only
/// one outcome is.
#[logic(open)]
pub fn best_of(jobs: Seq<RaceJob>, best: Outcome) -> bool {
    pearlite! {
        (forall<i, o: Outcome> 0 <= i && i < jobs.len()
            && jobs[i].status == JobStatus::Ended(Label::NonProof(o)) ==> best.rank() <= o.rank())
        && (best == Outcome::Unresolved
            || exists<i> 0 <= i && i < jobs.len()
                && jobs[i].status == JobStatus::Ended(Label::NonProof(best)))
    }
}

/// The Job `a` comes before the Job `b` in Race order.
#[logic(open)]
pub fn before(jobs: Seq<RaceJob>, a: Int, b: Int) -> bool {
    pearlite! { jobs[a].config@ < jobs[b].config@ || jobs[a].config == jobs[b].config && a < b }
}

/// The first Job in Race order that was not submitted.
#[logic(open)]
pub fn first_waiting(jobs: Seq<RaceJob>, k: Int) -> bool {
    pearlite! {
        0 <= k && k < jobs.len() && jobs[k].status == JobStatus::Waiting
        && forall<i> 0 <= i && i < jobs.len() && i != k && jobs[i].status == JobStatus::Waiting
            ==> before(jobs, k, i)
    }
}

/// Every field but the Jobs' states and the end is as it was, and so are
/// the Jobs except number `job`.
#[logic(open)]
pub fn same_but(a: Race, b: Race, job: Int) -> bool {
    pearlite! {
        a.hard == b.hard && a.deadline == b.deadline && a.cancelled == b.cancelled
        && a.jobs@.len() == b.jobs@.len()
        && (forall<i> 0 <= i && i < a.jobs@.len() ==> a.jobs[i].config == b.jobs[i].config
            && a.jobs[i].partition == b.jobs[i].partition)
        && (forall<i> 0 <= i && i < a.jobs@.len() && i != job ==> a.jobs[i] == b.jobs[i])
    }
}

/// The end of a Race, given the Race before and after a step at which the
/// Job `job` got the label `label`, or got none. `stop`: the label is an
/// Invalid that the policy `stop` ends the Race for.
#[logic(open)]
pub fn decided(old: Race, new: Race, job: usize, label: Option<Label>, stop: bool, now: Time) -> bool {
    pearlite! {
        // P2.2.8: nothing changes the end of a Race that has ended.
        (old.end != None ==> new.end == old.end)
        && (old.end == None ==> match label {
            // P2.2.2 and P2.2.15: the first proof label wins, whatever else
            // holds at that step.
            Some(l) => proof_label(l) ==> new.end == Some(End::Won { job, label: l }),
            None => true,
        })
        && (old.end == None && !(exists<l: Label> label == Some(l) && proof_label(l)) ==>
            match new.end {
                // P2.2.1, P2.2.5 and P2.2.17.
                Some(End::Lost(best)) => best_of(new.jobs@, best)
                    && (stop || may_end(new.jobs@, new.deadline, now)),
                None => !stop && !may_end(new.jobs@, new.deadline, now),
                Some(_) => false,
            })
    }
}

// ---- Partitions (R2.2 criterion 21, R3.5) ------------------------------------

/// The most leaves of a Partition tree that a Race takes Jobs for.
pub const MAX_LEAVES: u64 = 4096;

/// A Result for the Partition `p` awaits certification.
#[logic(open)]
pub fn leaf_awaits(jobs: Seq<RaceJob>, p: u64) -> bool {
    pearlite! { exists<i> 0 <= i && i < jobs.len() && jobs[i].partition == p && jobs[i].status == JobStatus::Awaiting }
}

/// The leaf-Result set of the Race is complete: the Race has Jobs for
/// Partitions, and a Result that reports a proof awaits certification for
/// every Partition that it has a Job for.
#[logic(open)]
pub fn covered(jobs: Seq<RaceJob>) -> bool {
    pearlite! {
        (exists<i> 0 <= i && i < jobs.len() && jobs[i].partition@ != 0)
        && forall<i> 0 <= i && i < jobs.len() && jobs[i].partition@ != 0 ==> leaf_awaits(jobs, jobs[i].partition)
    }
}

/// A Job for a Partition can still bring a Result.
#[logic(open)]
pub fn leaf_pending(jobs: Seq<RaceJob>) -> bool {
    pearlite! {
        exists<i> 0 <= i && i < jobs.len() && jobs[i].partition@ != 0
            && (jobs[i].status == JobStatus::Waiting || jobs[i].status == JobStatus::Open)
    }
}

/// The Race has a Job for a Partition with the Solver_Configuration
/// `config`.
#[logic(open)]
pub fn split_for(jobs: Seq<RaceJob>, config: u64) -> bool {
    pearlite! { exists<i> 0 <= i && i < jobs.len() && jobs[i].partition@ != 0 && jobs[i].config == config }
}

/// How a Result ends the Job `j` (P3.5.5): a Result for a Partition proves
/// no Goal by itself, whatever label it comes with, and awaits the
/// certification of its leaf-Result set.
#[logic(open)]
pub fn end_of(j: RaceJob, what: JobEnd) -> JobEnd {
    pearlite! { match what {
        JobEnd::Labelled(l) => if j.partition@ != 0 && proof_label(l) { JobEnd::NeedsCertificate } else { what },
        _ => what,
    } }
}

/// The label that a certificate for the Result of the Job `j` alone gives
/// it: none certifies the Result of a Partition (P3.5.5).
#[logic(open)]
pub fn single_label(j: RaceJob, label: Label) -> Label {
    pearlite! { if j.partition@ != 0 && proof_label(label) { Label::NonProof(Outcome::Unchecked) } else { label } }
}

// ---- The functions -----------------------------------------------------------

#[ensures(result == proof_label(label))]
fn is_proof(label: Label) -> bool {
    match label {
        Label::ProvedStandalone | Label::Certified => true,
        Label::NonProof(_) => false,
    }
}

#[ensures(result == all_ended(jobs@))]
fn are_ended(jobs: &Vec<RaceJob>) -> bool {
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> match jobs[i].status { JobStatus::Ended(_) => true, _ => false })]
    while k < jobs.len() {
        match jobs[k].status {
            JobStatus::Ended(_) => {}
            _ => return false,
        }
        k += 1;
    }
    true
}

#[ensures(result == awaits(jobs@))]
fn one_awaits(jobs: &Vec<RaceJob>) -> bool {
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> jobs[i].status != JobStatus::Awaiting)]
    while k < jobs.len() {
        match jobs[k].status {
            JobStatus::Awaiting => return true,
            _ => {}
        }
        k += 1;
    }
    false
}

#[ensures(result == has_open(jobs@))]
fn one_is_open(jobs: &Vec<RaceJob>) -> bool {
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> jobs[i].status != JobStatus::Open)]
    while k < jobs.len() {
        match jobs[k].status {
            JobStatus::Open => return true,
            _ => {}
        }
        k += 1;
    }
    false
}

/// The number of open Jobs (criterion 7).
#[ensures(result@ == open_among(jobs@, jobs@.len()))]
pub fn open_jobs(jobs: &Vec<RaceJob>) -> usize {
    let mut open = 0;
    let mut k = 0;
    #[invariant(k@ <= jobs@.len() && open@ <= k@ && open@ == open_among(jobs@, k@))]
    while k < jobs.len() {
        match jobs[k].status {
            JobStatus::Open => open += 1,
            _ => {}
        }
        k += 1;
    }
    open
}

/// The most informative outcome of the ended Jobs (criterion 14), and
/// unresolved if there is none.
#[ensures(best_of(jobs@, result))]
pub fn best(jobs: &Vec<RaceJob>) -> Outcome {
    let mut outcomes: Vec<Outcome> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(forall<i, o: Outcome> 0 <= i && i < k@ && jobs[i].status == JobStatus::Ended(Label::NonProof(o))
        ==> exists<j> 0 <= j && j < outcomes@.len() && outcomes[j] == o)]
    #[invariant(forall<j> 0 <= j && j < outcomes@.len() ==> exists<i> 0 <= i && i < k@
        && jobs[i].status == JobStatus::Ended(Label::NonProof(outcomes[j])))]
    while k < jobs.len() {
        let _old = snapshot! { outcomes };
        match jobs[k].status {
            JobStatus::Ended(Label::NonProof(o)) => {
                outcomes.push(o);
                proof_assert! { outcomes[_old@.len()] == o };
                proof_assert! { forall<j> 0 <= j && j < _old@.len() ==> outcomes[j] == _old[j] };
            }
            _ => {}
        }
        k += 1;
    }
    most_informative(&outcomes)
}

/// Ends a Race without a winner if criterion 11 or 13 does now.
#[requires(race.end == None)]
#[ensures(result.jobs == race.jobs && result.hard == race.hard && result.deadline == race.deadline
    && result.cancelled == race.cancelled)]
#[ensures(match result.end {
    Some(End::Lost(best)) => best_of(result.jobs@, best) && may_end(race.jobs@, race.deadline, now),
    None => !may_end(race.jobs@, race.deadline, now),
    Some(_) => false,
})]
fn settle(race: Race, now: Time) -> Race {
    let mut race = race;
    if !one_awaits(&race.jobs) && (are_ended(&race.jobs) || now >= race.deadline) {
        let best = best(&race.jobs);
        race.end = Some(End::Lost(best));
    }
    race
}

/// The Race of a Goal that is escalated at `now` (criterion 3, P2.2.10): one
/// Job per Solver_Configuration of its configuration list, in the order of
/// the list, which is the Portfolio with `portfolio` entries for a Hard_Goal
/// and otherwise the list of the proof strategy with `derived` entries.
/// `fallen_back`: the Session has switched to the fallback, and the Race
/// ends at this step (criterion 20, P2.2.16). `limit` is the time of the
/// Race deadline.
#[ensures(result.hard == hard && !result.cancelled)]
#[ensures(result.deadline@ == if now@ + limit@ <= u64::MAX@ { now@ + limit@ } else { u64::MAX@ })]
#[ensures(result.jobs@.len() == if hard { portfolio@ } else { derived@ })]
#[ensures(forall<i> 0 <= i && i < result.jobs@.len()
    ==> result.jobs[i].config@ == i && result.jobs[i].partition@ == 0 && result.jobs[i].status == JobStatus::Waiting)]
#[ensures(fallen_back ==> result.end == Some(End::Fallback))]
#[ensures(!fallen_back && limit@ > 0 && now@ < u64::MAX@ && result.jobs@.len() > 0 ==> result.end == None)]
pub fn form_race(hard: bool, portfolio: u64, derived: u64, now: Time, limit: Time, fallen_back: bool) -> Race {
    let count = if hard { portfolio } else { derived };
    let mut jobs: Vec<RaceJob> = Vec::new();
    let mut config = 0;
    #[invariant(config@ <= count@ && jobs@.len() == config@)]
    #[invariant(forall<i> 0 <= i && i < jobs@.len()
        ==> jobs[i].config@ == i && jobs[i].partition@ == 0 && jobs[i].status == JobStatus::Waiting)]
    while config < count {
        jobs.push(RaceJob { config, partition: 0, status: JobStatus::Waiting });
        config += 1;
    }
    let deadline = if now > u64::MAX - limit { u64::MAX } else { now + limit };
    let race = Race { hard, jobs, deadline, cancelled: false, end: None };
    if fallen_back {
        Race { end: Some(End::Fallback), ..race }
    } else {
        settle(race, now)
    }
}

/// The position of the first Job in Race order that was not submitted.
#[ensures(match result {
    Some(k) => first_waiting(jobs@, k@),
    None => forall<i> 0 <= i && i < jobs@.len() ==> jobs[i].status != JobStatus::Waiting,
})]
fn next_waiting(jobs: &Vec<RaceJob>) -> Option<usize> {
    let mut first: Option<usize> = None;
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(match first {
        Some(f) => f@ < k@ && jobs[f@].status == JobStatus::Waiting
            && forall<i> 0 <= i && i < k@ && i != f@ && jobs[i].status == JobStatus::Waiting
                ==> before(jobs@, f@, i),
        None => forall<i> 0 <= i && i < k@ ==> jobs[i].status != JobStatus::Waiting,
    })]
    while k < jobs.len() {
        let waiting = match jobs[k].status {
            JobStatus::Waiting => true,
            _ => false,
        };
        if waiting {
            first = match first {
                Some(f) if jobs[f].config <= jobs[k].config => Some(f),
                _ => Some(k),
            };
        }
        k += 1;
    }
    first
}

/// A Job may be submitted now (criterion 6): the Race goes on, its deadline
/// has not passed, and the Session is connected and has not fallen back.
#[logic(open)]
pub fn submits(race: Race, now: Time, connected: bool) -> bool {
    pearlite! { race.end == None && connected && now@ < race.deadline@ }
}

/// The Jobs to submit now, in Race order, and the Race with them open
/// (criteria 6 and 7): as many as keep at most `max_open` open.
///
/// - P2.2.14: when a Job may be submitted and there is room, the first one
///   in Race order that was not submitted is among them, and is the first.
/// - P2.2.3: the Race has at most `max_open` open Jobs afterwards, or as
///   many as before.
/// - P2.2.7: nothing is submitted once the deadline has passed.
#[ensures(result.0.hard == race.hard && result.0.deadline == race.deadline
    && result.0.cancelled == race.cancelled && result.0.end == race.end)]
#[ensures(result.0.jobs@.len() == race.jobs@.len())]
#[ensures(!submits(race, now, connected) ==> result.1@.len() == 0)]
#[ensures(forall<k> 0 <= k && k < result.1@.len() ==> result.1[k]@ < race.jobs@.len()
    && race.jobs[result.1[k]@].status == JobStatus::Waiting
    && result.0.jobs[result.1[k]@].status == JobStatus::Open)]
#[ensures(forall<i> 0 <= i && i < race.jobs@.len() ==> result.0.jobs[i].config == race.jobs[i].config
    && result.0.jobs[i].partition == race.jobs[i].partition
    && (result.0.jobs[i] == race.jobs[i]
        || race.jobs[i].status == JobStatus::Waiting && result.0.jobs[i].status == JobStatus::Open))]
#[ensures(open_among(result.0.jobs@, result.0.jobs@.len()) <= max_open@
    || open_among(result.0.jobs@, result.0.jobs@.len()) == open_among(race.jobs@, race.jobs@.len()))]
#[ensures(submits(race, now, connected) && open_among(race.jobs@, race.jobs@.len()) < max_open@
    && (exists<i> 0 <= i && i < race.jobs@.len() && race.jobs[i].status == JobStatus::Waiting)
    ==> result.1@.len() > 0)]
#[ensures(result.1@.len() > 0 ==> first_waiting(race.jobs@, result.1[0]@))]
pub fn next_submissions(race: Race, now: Time, max_open: usize, connected: bool) -> (Race, Vec<usize>) {
    let mut race = race;
    let mut chosen: Vec<usize> = Vec::new();
    let going = match race.end {
        None => connected && now < race.deadline,
        Some(_) => false,
    };
    if !going {
        return (race, chosen);
    }
    let _old = snapshot! { race };
    let mut open = open_jobs(&race.jobs);
    #[invariant(race.hard == _old.hard && race.deadline == _old.deadline
        && race.cancelled == _old.cancelled && race.end == _old.end)]
    #[invariant(race.jobs@.len() == _old.jobs@.len())]
    #[invariant(forall<k> 0 <= k && k < chosen@.len() ==> chosen[k]@ < _old.jobs@.len()
        && _old.jobs[chosen[k]@].status == JobStatus::Waiting
        && race.jobs[chosen[k]@].status == JobStatus::Open)]
    #[invariant(forall<i> 0 <= i && i < _old.jobs@.len() ==> race.jobs[i].config == _old.jobs[i].config
        && race.jobs[i].partition == _old.jobs[i].partition
        && (race.jobs[i] == _old.jobs[i]
            || _old.jobs[i].status == JobStatus::Waiting && race.jobs[i].status == JobStatus::Open))]
    #[invariant(open@ == open_among(race.jobs@, race.jobs@.len()))]
    #[invariant(open@ <= max_open@ || race.jobs == _old.jobs)]
    #[invariant(chosen@.len() == 0 ==> race.jobs == _old.jobs)]
    #[invariant(chosen@.len() > 0 ==> first_waiting(_old.jobs@, chosen[0]@))]
    while open < max_open {
        match next_waiting(&race.jobs) {
            Some(k) => {
                let _jobs = snapshot! { race.jobs };
                race.jobs[k].status = JobStatus::Open;
                proof_assert! { one_more_open(_jobs@, race.jobs@, race.jobs@.len(), k@); true };
                chosen.push(k);
                open += 1;
            }
            None => return (race, chosen),
        }
    }
    (race, chosen)
}

/// An open Job of the Race ends (criteria 4, 5, 8, 10, 11, 13, 16, 18, 24
/// and 26). Anything about a Job that is not open changes nothing.
///
/// `decided` has P2.2.1, P2.2.2, P2.2.5, P2.2.8, P2.2.15 and P2.2.17;
/// P2.2.12 is its `stop`, which a lemma-dependent Invalid never is.
#[requires(job@ < race.jobs@.len())]
#[ensures(race.jobs[job@].status != JobStatus::Open ==> result == race)]
#[ensures(same_but(race, result, job@))]
#[ensures(race.jobs[job@].status == JobStatus::Open ==> result.jobs[job@].status == match end_of(race.jobs[job@], what) {
    JobEnd::Failed => JobStatus::Ended(Label::NonProof(Outcome::Failed)),
    JobEnd::Labelled(l) => JobStatus::Ended(l),
    // P2.2.19: a Result that comes after the end is unchecked, and nothing
    // certifies it.
    JobEnd::NeedsCertificate => if race.end == None { JobStatus::Awaiting }
        else { JobStatus::Ended(Label::NonProof(Outcome::Unchecked)) },
})]
#[ensures(race.jobs[job@].status == JobStatus::Open ==> decided(race, result, job,
    match end_of(race.jobs[job@], what) { JobEnd::Labelled(l) => Some(l), _ => None },
    policy == Policy::Stop && what == JobEnd::Labelled(Label::NonProof(Outcome::StandaloneInvalid)), now))]
// P3.5.5: no single Result for a Partition is the winner.
#[ensures(race.end == None && race.jobs[job@].partition@ != 0 ==> match result.end {
    Some(End::Won { .. }) => false,
    _ => true,
})]
pub fn on_job_end(race: Race, job: usize, what: JobEnd, policy: Policy, now: Time) -> Race {
    match race.jobs[job].status {
        JobStatus::Open => {}
        _ => return race,
    }
    let what = match what {
        JobEnd::Labelled(label) if race.jobs[job].partition != 0 && is_proof(label) => JobEnd::NeedsCertificate,
        other => other,
    };
    let mut race = race;
    let going = match race.end {
        None => true,
        Some(_) => false,
    };
    race.jobs[job].status = match what {
        JobEnd::Failed => JobStatus::Ended(Label::NonProof(Outcome::Failed)),
        JobEnd::Labelled(label) => JobStatus::Ended(label),
        JobEnd::NeedsCertificate if going => JobStatus::Awaiting,
        JobEnd::NeedsCertificate => JobStatus::Ended(Label::NonProof(Outcome::Unchecked)),
    };
    if !going {
        return race;
    }
    match what {
        JobEnd::Labelled(label) if is_proof(label) => {
            race.end = Some(End::Won { job, label });
            race
        }
        JobEnd::Labelled(Label::NonProof(Outcome::StandaloneInvalid)) => match policy {
            Policy::Stop => {
                let best = best(&race.jobs);
                race.end = Some(End::Lost(best));
                race
            }
            Policy::Continue => settle(race, now),
        },
        _ => settle(race, now),
    }
}

/// Certification gave a Result of the Race its label (criteria 8, 10, 11,
/// 13 and 23). A label that comes after the end changes the Job and not the
/// Race, so no Verdict comes from it.
#[requires(job@ < race.jobs@.len())]
#[ensures(race.jobs[job@].status != JobStatus::Awaiting ==> result == race)]
#[ensures(same_but(race, result, job@))]
#[ensures(race.jobs[job@].status == JobStatus::Awaiting
    ==> result.jobs[job@].status == JobStatus::Ended(single_label(race.jobs[job@], label))
    && decided(race, result, job, Some(single_label(race.jobs[job@], label)), false, now))]
// P3.5.5: no single Result for a Partition is the winner.
#[ensures(race.end == None && race.jobs[job@].partition@ != 0 ==> match result.end {
    Some(End::Won { .. }) => false,
    _ => true,
})]
pub fn on_certificate(race: Race, job: usize, label: Label, now: Time) -> Race {
    match race.jobs[job].status {
        JobStatus::Awaiting => {}
        _ => return race,
    }
    let label = if race.jobs[job].partition != 0 && is_proof(label) { Label::NonProof(Outcome::Unchecked) } else { label };
    let mut race = race;
    race.jobs[job].status = JobStatus::Ended(label);
    match race.end {
        Some(_) => race,
        None => {
            if is_proof(label) {
                race.end = Some(End::Won { job, label });
                race
            } else {
                settle(race, now)
            }
        }
    }
}

/// The time is `now` (criteria 12 and 13). The second value: the Race
/// deadline passed with a Job open, and the Coordinator has to be told, once
/// (P2.2.7).
#[ensures(result.0.jobs == race.jobs && result.0.hard == race.hard && result.0.deadline == race.deadline)]
#[ensures(race.end != None ==> result.0.end == race.end)]
#[ensures(race.end == None ==> match result.0.end {
    Some(End::Lost(best)) => best_of(race.jobs@, best) && may_end(race.jobs@, race.deadline, now),
    None => !may_end(race.jobs@, race.deadline, now),
    Some(_) => false,
})]
#[ensures(result.1 == (now@ >= race.deadline@ && !race.cancelled && has_open(race.jobs@)))]
#[ensures(result.0.cancelled == (race.cancelled || result.1))]
pub fn on_deadline(race: Race, now: Time) -> (Race, bool) {
    let mut race = race;
    let cancel = now >= race.deadline && !race.cancelled && one_is_open(&race.jobs);
    if cancel {
        race.cancelled = true;
    }
    let race = match race.end {
        Some(_) => race,
        None => settle(race, now),
    };
    (race, cancel)
}

/// The Coordinator is another start of it than before (criterion 25, R1.6
/// criterion 9): every open Job counts as failed, and the Race gets one new
/// Job of the same Solver_Configuration for each. They wait for
/// `next_submissions`, so the bound on open Jobs holds for them too.
#[ensures(race.end != None ==> result == race)]
#[ensures(result.end == race.end && result.hard == race.hard
    && result.deadline == race.deadline && result.cancelled == race.cancelled)]
#[ensures(result.jobs@.len() >= race.jobs@.len())]
#[ensures(race.end == None ==> !has_open(result.jobs@))]
#[ensures(race.end == None ==> forall<i> 0 <= i && i < race.jobs@.len()
    ==> result.jobs[i].config == race.jobs[i].config
        && result.jobs[i].partition == race.jobs[i].partition
        && result.jobs[i].status == if race.jobs[i].status == JobStatus::Open {
            JobStatus::Ended(Label::NonProof(Outcome::Failed))
        } else {
            race.jobs[i].status
        })]
#[ensures(forall<i> race.jobs@.len() <= i && i < result.jobs@.len()
    ==> result.jobs[i].status == JobStatus::Waiting
        && exists<j> 0 <= j && j < race.jobs@.len() && race.jobs[j].status == JobStatus::Open
            && race.jobs[j].config == result.jobs[i].config
            && race.jobs[j].partition == result.jobs[i].partition)]
pub fn on_restart(race: Race) -> Race {
    match race.end {
        Some(_) => return race,
        None => {}
    }
    let mut race = race;
    let _old = snapshot! { race };
    let before = race.jobs.len();
    let mut k = 0;
    #[invariant(k@ <= before@ && before@ <= race.jobs@.len())]
    #[invariant(race.end == _old.end && race.hard == _old.hard && race.deadline == _old.deadline
        && race.cancelled == _old.cancelled)]
    #[invariant(forall<i> k@ <= i && i < before@ ==> race.jobs[i] == _old.jobs[i])]
    #[invariant(forall<i> 0 <= i && i < k@ ==> race.jobs[i].config == _old.jobs[i].config
        && race.jobs[i].partition == _old.jobs[i].partition
        && race.jobs[i].status == if _old.jobs[i].status == JobStatus::Open {
            JobStatus::Ended(Label::NonProof(Outcome::Failed))
        } else {
            _old.jobs[i].status
        })]
    #[invariant(forall<i> before@ <= i && i < race.jobs@.len()
        ==> race.jobs[i].status == JobStatus::Waiting
            && exists<j> 0 <= j && j < k@ && _old.jobs[j].status == JobStatus::Open
                && _old.jobs[j].config == race.jobs[i].config
                && _old.jobs[j].partition == race.jobs[i].partition)]
    while k < before {
        match race.jobs[k].status {
            JobStatus::Open => {
                let (config, partition) = (race.jobs[k].config, race.jobs[k].partition);
                race.jobs[k].status = JobStatus::Ended(Label::NonProof(Outcome::Failed));
                race.jobs.push(RaceJob { config, partition, status: JobStatus::Waiting });
            }
            _ => {}
        }
        k += 1;
    }
    race
}

// ---- The Jobs and the Results of Partitions (criterion 21, R3.5) ---------------

#[ensures(result == split_for(jobs@, config))]
fn is_split_for(jobs: &Vec<RaceJob>, config: u64) -> bool {
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !(jobs[i].partition@ != 0 && jobs[i].config == config))]
    while k < jobs.len() {
        if jobs[k].partition != 0 && jobs[k].config == config {
            return true;
        }
        k += 1;
    }
    false
}

/// The Jobs of the Partitions of the Race's Goal_Version join the Race
/// (criterion 21): one for each of the `leaves` leaves of the recorded
/// Partition tree, numbered from 1 in the order of the tree, with the
/// Solver_Configuration at `config` of the configuration list, whose Driver
/// hash is `driver` and whose Transformation_Pipeline hash is `pipeline`.
/// They wait for `next_submissions`, so the bound on open Jobs holds for
/// them too.
///
/// - P3.5.10: with partitioning not enabled, no Job for a Partition is
///   created.
/// - P3.5.8 (R3.5 criterion 9): none is created with a Solver_Configuration
///   whose Driver hash or Transformation_Pipeline hash is not the one that
///   the tree records; the caller logs the configuration as skipped.
/// - Nothing is added to a Race that has ended, for a tree without a split
///   or with more than `MAX_LEAVES` leaves, or for a Solver_Configuration
///   that the Race has Jobs for Partitions of already; and no Job of the
///   Race changes.
#[ensures(!enabled ==> result == race)]
#[ensures(!(tree.driver == driver && tree.pipeline == pipeline) ==> result == race)]
#[ensures(race.end != None || split_for(race.jobs@, config) ==> result == race)]
#[ensures(result.hard == race.hard && result.deadline == race.deadline
    && result.cancelled == race.cancelled && result.end == race.end)]
#[ensures(result.jobs@.len() == race.jobs@.len() || result.jobs@.len() == race.jobs@.len() + leaves@)]
#[ensures(forall<i> 0 <= i && i < race.jobs@.len() ==> result.jobs[i] == race.jobs[i])]
#[ensures(forall<i> race.jobs@.len() <= i && i < result.jobs@.len()
    ==> result.jobs[i].config == config && result.jobs[i].status == JobStatus::Waiting
        && result.jobs[i].partition@ == i - race.jobs@.len() + 1)]
#[ensures(enabled && tree.driver == driver && tree.pipeline == pipeline && race.end == None
    && !split_for(race.jobs@, config) && 2 <= leaves@ && leaves@ <= MAX_LEAVES@
    ==> result.jobs@.len() == race.jobs@.len() + leaves@)]
pub fn partition_jobs(race: Race, enabled: bool, tree: Tree, leaves: u64, config: u64, driver: Hash, pipeline: Hash) -> Race {
    if !enabled || !(same_hash(tree.driver, driver) && same_hash(tree.pipeline, pipeline)) {
        return race;
    }
    match race.end {
        Some(_) => return race,
        None => {}
    }
    if leaves < 2 || leaves > MAX_LEAVES || is_split_for(&race.jobs, config) {
        return race;
    }
    let mut race = race;
    let _old = snapshot! { race };
    let mut p: u64 = 0;
    #[invariant(p@ <= leaves@ && race.jobs@.len() == _old.jobs@.len() + p@)]
    #[invariant(race.hard == _old.hard && race.deadline == _old.deadline
        && race.cancelled == _old.cancelled && race.end == _old.end)]
    #[invariant(forall<i> 0 <= i && i < _old.jobs@.len() ==> race.jobs[i] == _old.jobs[i])]
    #[invariant(forall<i> _old.jobs@.len() <= i && i < race.jobs@.len()
        ==> race.jobs[i].config == config && race.jobs[i].status == JobStatus::Waiting
            && race.jobs[i].partition@ == i - _old.jobs@.len() + 1)]
    while p < leaves {
        p += 1;
        race.jobs.push(RaceJob { config, partition: p, status: JobStatus::Waiting });
    }
    race
}

#[ensures(result == leaf_awaits(jobs@, p))]
fn leaf_has_result(jobs: &Vec<RaceJob>, p: u64) -> bool {
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !(jobs[i].partition == p && jobs[i].status == JobStatus::Awaiting))]
    while k < jobs.len() {
        if jobs[k].partition == p {
            match jobs[k].status {
                JobStatus::Awaiting => return true,
                _ => {}
            }
        }
        k += 1;
    }
    false
}

/// The leaf-Result set of the Race is complete (R5.1 criterion 10): a
/// Result that reports a proof awaits certification for every Partition.
#[ensures(result == covered(jobs@))]
pub fn leaves_covered(jobs: &Vec<RaceJob>) -> bool {
    let mut any = false;
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(any == exists<i> 0 <= i && i < k@ && jobs[i].partition@ != 0)]
    #[invariant(forall<i> 0 <= i && i < k@ && jobs[i].partition@ != 0 ==> leaf_awaits(jobs@, jobs[i].partition))]
    while k < jobs.len() {
        if jobs[k].partition != 0 {
            if !leaf_has_result(jobs, jobs[k].partition) {
                return false;
            }
            any = true;
        }
        k += 1;
    }
    any
}

/// The first Job for the whole Goal_Version whose Result awaits
/// certification.
#[ensures(match result {
    Some(k) => k@ < jobs@.len() && jobs[k@].partition@ == 0 && jobs[k@].status == JobStatus::Awaiting,
    None => forall<i> 0 <= i && i < jobs@.len() ==> !(jobs[i].partition@ == 0 && jobs[i].status == JobStatus::Awaiting),
})]
pub fn whole_request(jobs: &Vec<RaceJob>) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !(jobs[i].partition@ == 0 && jobs[i].status == JobStatus::Awaiting))]
    while k < jobs.len() {
        if jobs[k].partition == 0 {
            match jobs[k].status {
                JobStatus::Awaiting => return Some(k),
                _ => {}
            }
        }
        k += 1;
    }
    None
}

/// Whether the one certification of the leaf-Result set starts now, and for
/// which Job it is asked: the first Job for a Partition whose Result awaits
/// it (R5.1, certification start). It starts when the set is complete; and
/// when it cannot become complete any more, so that its Results get their
/// label: at the Race deadline (`late`), or when no Job for a Partition
/// waits or is open.
#[ensures(match result {
    Some(k) => k@ < jobs@.len() && jobs[k@].partition@ != 0 && jobs[k@].status == JobStatus::Awaiting
        && (covered(jobs@) || late || !leaf_pending(jobs@)),
    None => !covered(jobs@),
})]
pub fn leaf_request(jobs: &Vec<RaceJob>, late: bool) -> Option<usize> {
    let mut first: Option<usize> = None;
    let mut pending = false;
    let mut k = 0;
    #[invariant(k@ <= jobs@.len())]
    #[invariant(match first {
        Some(f) => f@ < k@ && jobs[f@].partition@ != 0 && jobs[f@].status == JobStatus::Awaiting,
        None => forall<i> 0 <= i && i < k@ ==> !(jobs[i].partition@ != 0 && jobs[i].status == JobStatus::Awaiting),
    })]
    #[invariant(pending == exists<i> 0 <= i && i < k@ && jobs[i].partition@ != 0
        && (jobs[i].status == JobStatus::Waiting || jobs[i].status == JobStatus::Open))]
    while k < jobs.len() {
        if jobs[k].partition != 0 {
            match jobs[k].status {
                JobStatus::Awaiting => {
                    first = match first {
                        Some(f) => Some(f),
                        None => Some(k),
                    };
                }
                JobStatus::Waiting | JobStatus::Open => pending = true,
                JobStatus::Ended(_) => {}
            }
        }
        k += 1;
    }
    match first {
        Some(f) => {
            if late || !pending || leaves_covered(jobs) {
                Some(f)
            } else {
                None
            }
        }
        None => None,
    }
}

/// The one certification of the leaf-Result set of the Race gave the label
/// `label` (R3.5 criteria 2, 6 and 7): every Result for a Partition that
/// awaits certification gets the label of the set, which is certified only
/// for a complete set (`leaf_set_label`), and a Race that has not ended is
/// won by the set then, with its first Job as the winner's name. The Jobs
/// for the whole Goal_Version are as they were.
///
/// P3.5.5: a Race is won here only by a complete leaf-Result set with the
/// label certified, and such a set wins a Race that has not ended.
#[ensures(result.hard == race.hard && result.deadline == race.deadline && result.cancelled == race.cancelled)]
#[ensures(result.jobs@.len() == race.jobs@.len())]
#[ensures(forall<i> 0 <= i && i < race.jobs@.len() ==> result.jobs[i].config == race.jobs[i].config
    && result.jobs[i].partition == race.jobs[i].partition
    && result.jobs[i].status == if race.jobs[i].partition@ != 0 && race.jobs[i].status == JobStatus::Awaiting {
        JobStatus::Ended(leaf_set_label(covered(race.jobs@), label))
    } else {
        race.jobs[i].status
    })]
#[ensures(race.end != None ==> result.end == race.end)]
#[ensures(race.end == None ==> match result.end {
    Some(End::Won { job, label: l }) => covered(race.jobs@) && label == Label::Certified && l == Label::Certified
        && job@ < race.jobs@.len() && race.jobs[job@].partition@ != 0
        && race.jobs[job@].status == JobStatus::Awaiting,
    Some(End::Lost(best)) => best_of(result.jobs@, best) && may_end(result.jobs@, result.deadline, now),
    None => !may_end(result.jobs@, result.deadline, now),
    Some(_) => false,
})]
#[ensures(race.end == None && covered(race.jobs@) && label == Label::Certified
    ==> match result.end {
        Some(End::Won { label: l, .. }) => l == Label::Certified,
        _ => false,
    })]
pub fn on_leaf_set(race: Race, label: Label, now: Time) -> Race {
    let label = label_of_leaf_set(leaves_covered(&race.jobs), label);
    let mut race = race;
    let _old = snapshot! { race };
    let mut first: Option<usize> = None;
    let mut k = 0;
    #[invariant(k@ <= race.jobs@.len() && race.jobs@.len() == _old.jobs@.len())]
    #[invariant(race.hard == _old.hard && race.deadline == _old.deadline
        && race.cancelled == _old.cancelled && race.end == _old.end)]
    #[invariant(forall<i> k@ <= i && i < race.jobs@.len() ==> race.jobs[i] == _old.jobs[i])]
    #[invariant(forall<i> 0 <= i && i < k@ ==> race.jobs[i].config == _old.jobs[i].config
        && race.jobs[i].partition == _old.jobs[i].partition
        && race.jobs[i].status == if _old.jobs[i].partition@ != 0 && _old.jobs[i].status == JobStatus::Awaiting {
            JobStatus::Ended(label)
        } else {
            _old.jobs[i].status
        })]
    #[invariant(match first {
        Some(f) => f@ < k@ && _old.jobs[f@].partition@ != 0 && _old.jobs[f@].status == JobStatus::Awaiting,
        None => forall<i> 0 <= i && i < k@
            ==> !(_old.jobs[i].partition@ != 0 && _old.jobs[i].status == JobStatus::Awaiting),
    })]
    while k < race.jobs.len() {
        if race.jobs[k].partition != 0 {
            match race.jobs[k].status {
                JobStatus::Awaiting => {
                    race.jobs[k].status = JobStatus::Ended(label);
                    first = match first {
                        Some(f) => Some(f),
                        None => Some(k),
                    };
                }
                _ => {}
            }
        }
        k += 1;
    }
    match race.end {
        Some(_) => race,
        None => match first {
            Some(job) if is_proof(label) => {
                race.end = Some(End::Won { job, label });
                race
            }
            _ => settle(race, now),
        },
    }
}

/// The Session fell back (criterion 20), the per-goal deadline gave the Goal
/// its Verdict (criterion 22), or the call was settled outside the Race: a
/// Race that has not ended ends without a winner. What awaits certification goes on awaiting it (criterion 23).
#[requires(why == End::Fallback || why == End::GoalDeadline || why == End::Settled)]
#[ensures(result.end == if race.end == None { Some(why) } else { race.end })]
#[ensures(result.jobs == race.jobs && result.hard == race.hard && result.deadline == race.deadline
    && result.cancelled == race.cancelled)]
pub fn end_race(race: Race, why: End) -> Race {
    match race.end {
        Some(_) => race,
        None => Race { end: Some(why), ..race },
    }
}

/// The label of the Verdict that the end of a Race gives its Goal (criteria
/// 9 and 14); `None` for a Race that goes on, after the fallback, where R1.6
/// decides, and where something else settled the call.
///
/// P2.2.1: when the winner's label is a proof label, the Verdict has one
/// exactly when the Race was won.
#[ensures(result == match race.end {
    Some(End::Won { label, .. }) => Some(label),
    Some(End::Lost(best)) => Some(Label::NonProof(best)),
    Some(End::GoalDeadline) => result,
    _ => None,
})]
#[ensures(race.end == Some(End::GoalDeadline)
    ==> exists<best: Outcome> result == Some(Label::NonProof(best)) && best_of(race.jobs@, best))]
pub fn verdict(race: &Race) -> Option<Label> {
    match race.end {
        Some(End::Won { label, .. }) => Some(label),
        Some(End::Lost(best)) => Some(Label::NonProof(best)),
        // The per-goal deadline gives what is known then (R1.5 criterion 9).
        Some(End::GoalDeadline) => Some(Label::NonProof(best(&race.jobs))),
        Some(End::Fallback) | Some(End::Settled) | None => None,
    }
}
