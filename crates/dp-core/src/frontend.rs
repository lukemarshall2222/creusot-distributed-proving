//! The Front_End machine: the Scheduler and the Verdict_Recorder (design C4).
//!
//! The shell turns what happens (a message from why3find, a finished solver
//! run, a Result from the Cluster, a tick of the clock) into an `Input` whose
//! fields are facts it computed locally, and carries out the `Effect`s that a
//! step returns. Every decision is taken here: where a prover call runs,
//! whether a Result is accepted, which label it gets, when a race ends and
//! what why3find is told.
//!
//! Identifiers are numbers that the shell assigns: this module compares
//! them and nothing else. Times are microseconds on the shell's clock.

use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

use crate::{
    calibration::limits_match,
    certification::{cert_start, deadlines, may_certify, missed, Deadlines, Limits, Overdue, Tree},
    escalation::{cache_excludes, escalate, FastRun, Route},
    labels::{most_informative, Outcome},
    machine::{LogEntry, Machine, Step},
    race::{
        best, classify_hard, end_race, form_race, leaf_request, leaves_covered, next_submissions, on_certificate,
        on_deadline, on_job_end, on_leaf_set, on_restart, partition_jobs, whole_request, End, GoalFacts, HardnessRule,
        JobEnd, JobStatus, Policy, Race,
    },
    trace::TlaAction,
    verdict::{
        accept_remote, accept_result, ends_job, label, label_from_checker_output, label_of_leaf_set, record_verdict,
        Acceptance, CheckFacts,
        Context, Hash, Label, RemoteFacts, ResultFields, UnpatchedSolver, Verdict, Verdicts,
    },
};

/// A clock reading of the shell, in microseconds.
pub type Time = u64;

/// Identifies a Goal that why3find announced.
pub type GoalId = u64;

/// Identifies one prover call of why3find.
pub type CallId = u64;

/// Identifies a prover of the project configuration.
pub type ProverId = u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Phase {
    Idle,
    Running,
    Finished,
}

/// The step of why3find's strategy that a prover call belongs to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Pass {
    /// The first sequential pass: the Local_Fast_Pass, which stays local
    /// (R1.2).
    Fast,
    /// Any later step: it goes to the Cluster when there is one.
    Later,
}

/// The steps of why3find's strategy that run provers, in its order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum StrategyStep {
    /// The first sequential pass, with a short time budget.
    Fast,
    /// All provers at once, with the reference time.
    Parallel,
    /// The same with a longer time.
    ParallelLong,
    /// One prover on a Goal whose stored proof names it.
    Replay,
}

/// The pass that a step of the strategy belongs to, and the reference time
/// limit of its calls: the first sequential pass is the Local_Fast_Pass, and
/// no call of it has a limit above the configured budget (R1.2 criterion 6,
/// P1.2.5). Every other limit stays as why3find gave it.
#[ensures((result.0 == Pass::Fast) == (step == StrategyStep::Fast))]
#[ensures(result.1@ <= micros@)]
#[ensures(match budget {
    Some(b) => result.0 == Pass::Fast ==> result.1@ <= b@,
    None => true,
})]
#[ensures(result.1 == micros || result.0 == Pass::Fast && budget == Some(result.1))]
pub fn of_strategy(step: StrategyStep, budget: Option<u64>, micros: u64) -> (Pass, u64) {
    match step {
        StrategyStep::Fast => match budget {
            Some(b) if b < micros => (Pass::Fast, b),
            _ => (Pass::Fast, micros),
        },
        _ => (Pass::Later, micros),
    }
}

/// Where a prover call is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Place {
    /// The shell is printing the Goal for the call's prover.
    Printing,
    /// Waiting for a free local solver slot.
    Queued,
    /// A local solver is running.
    Local,
    /// Jobs on the Cluster race for it.
    Remote,
    /// Its own run reported a proof that needs a certificate; the shell is
    /// getting one and having the pinned checker check it.
    Certifying,
}

/// The run whose reported proof a certification is for.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Run {
    /// The call's run on this machine, or the one that the Result_Cache has.
    Own,
    /// The Job with this number of its Race.
    Job(u64),
}

/// A certification that goes on for a call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Certification {
    /// The run that asked for it.
    pub run: Run,
    /// The deadlines of the Result of that run. A Result that joins the
    /// certification has them too: its own are never earlier.
    pub by: Deadlines,
    /// Every proof that it needs was obtained by the proof deadline.
    pub proved: bool,
    /// It is for an entry of the Result_Cache that reports a proof, and
    /// not for a run of this Session (R7.1 criterion 6).
    pub entry: bool,
}

/// The local member of a Race: the call's own prover on this machine. It is
/// no Job of the Race, which ends without it; the call waits for both.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Racer {
    Off,
    Running,
    /// It reported a proof that awaits certification.
    Awaiting,
    Ended(Outcome),
}

/// One prover call of why3find that has not been answered.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Call {
    pub rid: CallId,
    pub goal: GoalId,
    pub prover: ProverId,
    pub pass: Pass,
    /// The reference time limit.
    pub micros: u64,
    pub place: Place,
    /// Its Race on the Cluster (R2.2); one without Jobs when it has none. The
    /// number of a Job is its position in `race.jobs`.
    pub race: Race,
    /// A Result ended a Job of the Race. Without one, nobody ran any of it.
    pub answered: bool,
    pub racer: Racer,
    /// The certification that goes on for the call. One certificate is for
    /// the Goal, so it answers every run of the call that awaits one.
    pub cert: Option<Certification>,
}

/// What does not change during a Session.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Config {
    /// Number of solver processes that run at once on the local machine.
    pub local_jobs: u64,
    /// The length of the configuration list that the proof strategy gives a
    /// Goal that is not a Hard_Goal (R2.2): the call's own prover, with as
    /// many seeds. The shell knows what each entry stands for. At least one.
    pub seeds: u64,
    /// The length of the Portfolio, which is the configuration list of a
    /// Hard_Goal. Zero: portfolio racing is off.
    pub portfolio: u64,
    /// The hardness rule (R2.2 criterion 1, `<TBD-10>`).
    pub hardness: HardnessRule,
    /// How many Jobs of one Race are open at most (`<TBD-8>`).
    pub max_open: usize,
    /// The Race deadline after the submission of the Race (`<TBD-9>`).
    /// Zero: twice the time limit of the call and `job_margin`.
    pub race_limit: Time,
    /// The first sequential pass also goes to the Cluster, as a race, when
    /// there is one: the project has no Local_Fast_Pass. Without this it
    /// stays local (R1.2).
    pub fast_remote: bool,
    /// How long, beyond twice its time limit, the Front_End waits for a race
    /// without a `race_limit`.
    pub job_margin: Time,
    /// How long after a Goal became an Escalated_Goal it has its answer at
    /// the latest (R1.5 criterion 9). Zero: no such bound. It holds in a
    /// Session that uses the Cluster or has used it: without one nothing is
    /// escalated to anywhere.
    pub goal_limit: Time,
    /// A race on the Cluster has a local member: the call's own prover
    /// also runs on this machine when a solver slot is free, and whichever
    /// proves the Goal first wins.
    pub local_racer: bool,
    /// Certification is on (R5.1): a reported proof that is not
    /// proved-standalone gets a certificate and a run of the pinned checker.
    pub certify: bool,
    /// By when a certification has its proofs and gives its label (R5.1,
    /// `<TBD-14>` and `<TBD-15>`).
    pub cert_limits: Limits,
    /// Without a message from the Coordinator for longer than this, the
    /// Front_End falls back to local proving (R1.6). Zero: no such check.
    pub silence_limit: Time,
    /// How often the Front_End sends a heartbeat to the Coordinator.
    pub beat_period: Time,
    pub certify_all: bool,
    /// The fallback option is `unresolved` (R1.6 criterion 6): once the
    /// Cluster is lost, a call that the Cluster was to answer is answered
    /// with what is known of it, and is not run on this machine. Without
    /// it the fallback is `local` (criterion 5).
    pub fallback_unresolved: bool,
    /// The invalid-answer policy is `stop` (R2.2 criterion 16): an accepted
    /// Invalid answer of an Unpatched_Solver ends its race without a
    /// winner. Without it the policy is `continue`.
    pub stop_on_invalid: bool,
    /// The Unpatched_Solver entries of the Lock_File.
    pub unpatched: Vec<UnpatchedSolver>,
    /// `H(canon([]))`, the import-set hash of no imports.
    pub empty_imports_hash: Hash,
    /// The within-goal sharing option is on: every Job of the Session is
    /// submitted with the import mark (R3.1 criterion 2).
    pub sharing: bool,
    /// The `partitioning` option is on (R3.5 criterion 10): the Race of a
    /// Hard_Goal is split into Partitions. Without it no Partition tree is
    /// asked for and no Job for a Partition is created (P3.5.10).
    pub partitioning: bool,
}

/// The Goals whose route is settled (R1.2): each list is strictly
/// increasing, and no Goal enters a second one.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct Routes {
    /// `Route::Cached`.
    pub cached: Vec<GoalId>,
    /// `Route::Kept`.
    pub kept: Vec<GoalId>,
    /// `Route::Escalated`.
    pub escalated: Vec<GoalId>,
}

impl Invariant for Routes {
    #[logic(open)]
    fn invariant(self) -> bool {
        pearlite! { increasing(self.cached@) && increasing(self.kept@) && increasing(self.escalated@) }
    }
}

/// When an Escalated_Goal has its answer at the latest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct GoalDeadline {
    pub goal: GoalId,
    pub at: Time,
}

/// The Coordinator as the Session knows it: on which of its connections, and
/// which start of it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Joined {
    pub connection: u64,
    pub incarnation: u64,
}

/// State of the Front_End machine. `goals` is strictly increasing, so it has
/// one order whatever the order of the announcements.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct State {
    pub config: Config,
    pub phase: Phase,
    /// The Session uses the Cluster (R1.1) and has not fallen back (R1.6).
    pub cluster: bool,
    /// The Session used the Cluster and lost it (R1.6 criterion 4).
    pub fell_back: bool,
    pub goals: Vec<GoalId>,
    pub routes: Routes,
    /// Of the Escalated_Goals, in the order of their escalation.
    pub deadlines: Vec<GoalDeadline>,
    /// The Hard_Goals among the Escalated_Goals; strictly increasing.
    pub hard: Vec<GoalId>,
    /// With portfolio racing, the Goal of every run of a Local_Fast_Pass that
    /// ended at its time limit, for the hardness rule.
    pub timeouts: Vec<GoalId>,
    pub calls: Vec<Call>,
    /// Answered calls whose Race has Jobs that were open at its end, or a
    /// Result that a certification goes on for: a Result that still comes is
    /// labelled and logged, and decides nothing (R2.2 criteria 18, 23, 26).
    pub past: Vec<Call>,
    /// Number of calls whose place is `Local`.
    pub local_running: u64,
    pub verdicts: Verdicts,
    /// The Coordinator that holds the open Jobs, once it has said so.
    pub joined: Option<Joined>,
    /// When the Coordinator was last heard from.
    pub heard: Time,
    /// When the last heartbeat was sent.
    pub beat: Time,
}

/// What a finished run established, with the facts that the shell computed
/// for it in this Session.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Evidence {
    pub fields: ResultFields,
    /// Task_Hash of `print_local` for the call's Goal and prover.
    pub local_task_hash: Hash,
    /// Number of tasks of that print.
    pub task_count: u64,
    /// The local solver binary differed from the Lock_File when it was
    /// started (R7.7 criterion 7); false for a Result from a Worker.
    pub binary_mismatch: bool,
    /// The run is that of a Job that the Front_End submits without the
    /// import mark also where within-goal sharing is on: a Job of Alt-Ergo
    /// (R3.1 criterion 18).
    pub unmarked: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Input {
    /// `cluster` is whether the Session is connected to a Coordinator.
    SessionStart { now: Time, cluster: bool },
    GoalAnnounced { now: Time, goal: GoalId },
    ProverCall { now: Time, rid: CallId, goal: GoalId, prover: ProverId, pass: Pass, micros: u64 },
    /// The shell printed the Goal of the call: the number of tasks.
    PrintFacts { now: Time, rid: CallId, task_count: u64 },
    /// The Result_Cache holds an entry for the run description of the call,
    /// whose stored lookup fields equal those of the lookup and whose
    /// validation fields passed `validate_entry`. `evidence` is the stored
    /// Result with the facts of the current Session; `remote` is set for an
    /// entry that carries a Worker identity, with the facts about its tag
    /// and the registry in the current Session (R7.5 criterion 4).
    CacheHit { now: Time, rid: CallId, evidence: Evidence, remote: Option<RemoteFacts> },
    /// The local solver run of a call ended.
    LocalRun { now: Time, rid: CallId, evidence: Evidence },
    /// A Result arrived from the Cluster for the Job `seed` of a call.
    /// `prover` is the prover that the Result names; the other facts are
    /// about its tag and the registry.
    RemoteResult {
        now: Time,
        rid: CallId,
        seed: u64,
        prover: ProverId,
        evidence: Evidence,
        signature_valid: bool,
        registered: bool,
        revoked: bool,
        /// The Calibration, the reference time limit and the local one that
        /// the Worker signed.
        velocity: u64,
        reference_micros: u64,
        local_micros: u64,
        /// The import-set hash that the Worker signed is the hash of the
        /// imports that the Result lists (R1.3 criterion 7).
        imports_consistent: bool,
    },
    /// The shell recorded a Partition tree for the Goal of the call, with
    /// `leaves` leaves, numbered from 1 in the order of the tree (R3.5
    /// criterion 1). `config`: an entry of the configuration list of the
    /// call's Race, with its Driver hash and its Transformation_Pipeline
    /// hash; there is one such input for each entry.
    Partitions { now: Time, rid: CallId, leaves: u64, config: u64, tree: Tree, driver: Hash, pipeline: Hash },
    /// The Cluster reported that it did not run a Job.
    JobNotRun { now: Time, rid: CallId, seed: u64 },
    /// The Cluster reported that no Worker is eligible for a Job. The
    /// Coordinator keeps it in its queue.
    NoEligibleWorker { now: Time, rid: CallId, seed: u64 },
    /// why3find withdrew a prover call.
    CancelCall { now: Time, rid: CallId },
    /// The Coordinator welcomed the Session on one of its connections, and
    /// said which start of it this is. The first connection of the Session
    /// is number 0. Every message that says so counts.
    ClusterJoined { now: Time, connection: u64, incarnation: u64 },
    /// The Coordinator is gone for good.
    ClusterLost { now: Time },
    /// A message arrived from the Coordinator.
    ClusterHeard { now: Time },
    /// The shell obtained every proof that the certification of a call, for
    /// this run of it, needs.
    Proof { now: Time, rid: CallId, run: Run },
    /// The shell tried to certify the Goal of a call, for this run of it.
    Certificate { now: Time, rid: CallId, run: Run, facts: CheckFacts },
    Tick { now: Time },
    /// why3find finished.
    Why3findDone { now: Time },
}

/// What why3find is told about a prover call. The shell adds the times.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Reply {
    /// Only for a Result labelled with a proof label.
    Valid,
    Unknown,
    Timeout,
    Failed,
    /// The call was withdrawn.
    NoResult,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Effect {
    /// Print the Goal of the call for its prover, then send `PrintFacts`.
    Print { rid: CallId },
    /// Start the call's solver on the local machine.
    StartLocal { rid: CallId },
    /// Submit a Job of the call to the Cluster. `seed` is its number in the
    /// Race, and `config` the position of its Solver_Configuration in the
    /// configuration list: the Portfolio if `hard`, and otherwise the list
    /// of the proof strategy. The Job with that number says whether it is
    /// for a Partition.
    Submit { rid: CallId, seed: u64, config: u64, hard: bool },
    /// Split the Goal of the call into Partitions and record the Partition
    /// tree (R3.5 criterion 1), then send one `Partitions` for each entry
    /// of the configuration list of its Race; or nothing, for a Goal that
    /// is not split. Only where the `partitioning` option is on.
    Split { rid: CallId },
    /// End the call's local solver process tree.
    CancelLocal { rid: CallId },
    /// Cancel a Job on the Cluster.
    CancelJob { rid: CallId, seed: u64 },
    /// Get the proofs of a certificate for the Goal of the call, then send
    /// `Proof`; or `Certificate`, if there will be none. `local`: the Goal is not
    /// escalated, so the proof producer runs on this machine too (R1.2
    /// criterion 8). `run`: the run that asked for it first.
    Certify { rid: CallId, run: Run, local: bool },
    /// The proofs came in time: have the pinned checker check them and
    /// store what it accepts, then send `Certificate`.
    Check { rid: CallId, run: Run },
    /// Stop that certification, its runs and its proof Jobs: nothing waits
    /// for what it gives.
    CancelCertificate { rid: CallId, run: Run },
    /// Send a heartbeat to the Coordinator.
    Beat,
    /// Close the connection to the Coordinator.
    LeaveCluster,
    /// Answer why3find. Each call is answered once.
    Answer { rid: CallId, reply: Reply },
}

/// `s` is strictly increasing.
#[logic(open)]
pub fn increasing(s: Seq<GoalId>) -> bool {
    pearlite! { forall<i, j> 0 <= i && i < j && j < s.len() ==> s[i]@ < s[j]@ }
}

/// `g` occurs in `s`.
#[logic(open)]
pub fn member(s: Seq<GoalId>, g: GoalId) -> bool {
    pearlite! { exists<i> 0 <= i && i < s.len() && s[i] == g }
}

impl Invariant for State {
    #[logic(open)]
    fn invariant(self) -> bool {
        pearlite! { increasing(self.goals@) && increasing(self.hard@) }
    }
}

/// Position of `goal` in `goals`: `Ok` when it is there, and otherwise `Err`
/// with the position that keeps `goals` increasing.
#[requires(increasing(goals@))]
#[ensures(match result {
    Ok(k) => k@ < goals@.len() && goals[k@] == goal,
    Err(k) => k@ <= goals@.len() && !member(goals@, goal)
        && (forall<i> 0 <= i && i < k@ ==> goals[i]@ < goal@)
        && (forall<i> k@ <= i && i < goals@.len() ==> goal@ < goals[i]@),
})]
pub fn position(goals: &Vec<GoalId>, goal: GoalId) -> Result<usize, usize> {
    let mut k = 0;
    #[invariant(k@ <= goals@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> goals[i]@ < goal@)]
    while k < goals.len() {
        if goals[k] == goal {
            return Ok(k);
        }
        if goals[k] > goal {
            return Err(k);
        }
        k += 1;
    }
    Err(k)
}

/// Inserts `goal` at position `k`, which `position` found.
#[requires(increasing(goals@))]
#[requires(k@ <= goals@.len())]
#[requires(forall<i> 0 <= i && i < k@ ==> goals[i]@ < goal@)]
#[requires(forall<i> k@ <= i && i < goals@.len() ==> goal@ < goals[i]@)]
#[ensures(increasing(result@))]
#[ensures(member(result@, goal))]
#[ensures(forall<g> member(goals@, g) ==> member(result@, g))]
fn insert_goal(goals: Vec<GoalId>, k: usize, goal: GoalId) -> Vec<GoalId> {
    let _old = snapshot! { goals };
    let mut goals = goals;
    goals.insert(k, goal);
    proof_assert! { goals[k@] == goal };
    proof_assert! { forall<i> 0 <= i && i < k@ ==> goals[i] == _old[i] };
    proof_assert! { forall<i> k@ <= i && i < _old@.len() ==> goals[i + 1] == _old[i] };
    goals
}

/// `goals` with `goal` in it.
#[requires(increasing(goals@))]
#[ensures(increasing(result@))]
#[ensures(member(result@, goal))]
#[ensures(forall<g> member(goals@, g) ==> member(result@, g))]
fn with_goal(goals: Vec<GoalId>, goal: GoalId) -> Vec<GoalId> {
    match position(&goals, goal) {
        Ok(_) => goals,
        Err(k) => insert_goal(goals, k, goal),
    }
}

#[requires(increasing(goals@))]
#[ensures(result == member(goals@, goal))]
fn holds(goals: &Vec<GoalId>, goal: GoalId) -> bool {
    match position(goals, goal) {
        Ok(_) => true,
        Err(_) => false,
    }
}

/// The runs of the Local_Fast_Pass of a Goal that have not ended. What the
/// ended ones gave is in `Routes`: one with a proof label made the Goal
/// `Kept`, and the others left nothing that escalation asks for.
#[ensures(true)]
fn open_fast_runs(calls: &Vec<Call>, goal: GoalId) -> Vec<FastRun> {
    let mut runs = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= calls@.len())]
    while k < calls.len() {
        if calls[k].goal == goal && calls[k].pass == Pass::Fast {
            if calls[k].place == Place::Certifying {
                runs.push(FastRun::Certifying);
            } else {
                runs.push(FastRun::Running);
            }
        }
        k += 1;
    }
    runs
}

/// The route of a Goal that a call after the Local_Fast_Pass asks to prove,
/// settled now if the pass has ended (R1.2 criteria 3 and 9). A settled
/// route never changes.
#[ensures(result.1 == Route::Escalated ==> member(result.0.escalated@, goal))]
#[ensures(result.1 == Route::Escalated ==> member(routes.escalated@, goal)
    || !member(routes.cached@, goal) && !member(routes.kept@, goal))]
#[ensures(result.0.cached == routes.cached && result.0.kept == routes.kept)]
fn route(routes: Routes, calls: &Vec<Call>, goal: GoalId) -> (Routes, Route) {
    if holds(&routes.escalated, goal) {
        return (routes, Route::Escalated);
    }
    if holds(&routes.kept, goal) {
        return (routes, Route::Kept);
    }
    let cached = holds(&routes.cached, goal);
    let runs = open_fast_runs(calls, goal);
    match escalate(cached, &runs) {
        Route::Escalated => {
            let Routes { cached, kept, escalated } = routes;
            (Routes { cached, kept, escalated: with_goal(escalated, goal) }, Route::Escalated)
        }
        other => (routes, other),
    }
}

/// A run of the Goal got a proof label. The run of a Local_Fast_Pass keeps
/// the Goal on this machine (R1.2 criterion 2).
#[ensures(result.cached == routes.cached && result.escalated == routes.escalated)]
fn proved(routes: Routes, goal: GoalId, pass: Pass) -> Routes {
    if pass == Pass::Later || holds(&routes.cached, goal) || holds(&routes.escalated, goal) {
        return routes;
    }
    let Routes { cached, kept, escalated } = routes;
    Routes { cached, kept: with_goal(kept, goal), escalated }
}

/// The Result_Cache holds an entry for the Goal with this label: one with a
/// proof label settles its route (R1.2 criterion 4).
#[ensures(result.kept == routes.kept && result.escalated == routes.escalated)]
fn cached(routes: Routes, goal: GoalId, entry: Label) -> Routes {
    if !cache_excludes(&[entry]) || holds(&routes.kept, goal) || holds(&routes.escalated, goal) {
        return routes;
    }
    let Routes { cached, kept, escalated } = routes;
    Routes { cached: with_goal(cached, goal), kept, escalated }
}

/// Index of the open call `rid`.
#[ensures(match result {
    Some(k) => k@ < calls@.len() && calls[k@].rid == rid,
    None => true,
})]
fn find_call(calls: &Vec<Call>, rid: CallId) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= calls@.len())]
    while k < calls.len() {
        if calls[k].rid == rid {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// The position of the Job number `seed` of a Race, if it is open.
#[ensures(match result {
    Some(k) => k@ < race.jobs@.len() && race.jobs[k@].status == JobStatus::Open,
    None => true,
})]
fn open_job(race: &Race, seed: u64) -> Option<usize> {
    if seed >= race.jobs.len() as u64 {
        return None;
    }
    let k = seed as usize;
    match race.jobs[k].status {
        JobStatus::Open => Some(k),
        _ => None,
    }
}

/// No Race.
fn no_race() -> Race {
    Race { hard: false, jobs: Vec::new(), deadline: 0, cancelled: false, end: None }
}

/// How many runs of the Local_Fast_Pass of the Goal ended at their limit.
// A contract, even a trivial one, is what lets the loop invariant below be
// erased in a build without Creusot.
#[ensures(true)]
fn timeouts_of(timeouts: &Vec<GoalId>, goal: GoalId) -> u64 {
    let mut n: u64 = 0;
    let mut k = 0;
    #[invariant(k@ <= timeouts@.len())]
    while k < timeouts.len() {
        if timeouts[k] == goal {
            n = add(n, 1);
        }
        k += 1;
    }
    n
}

/// The route of a Goal that a call after the Local_Fast_Pass asks to prove,
/// and its classification if this step escalates it (R2.2 criteria 1 and 2,
/// P2.2.11): once, because a Goal is escalated once.
#[ensures(result.0.goals == s.goals && result.0.verdicts == s.verdicts && result.0.phase == s.phase
    && result.0.calls == s.calls && result.0.config == s.config)]
#[ensures(match result.2 {
    Some(LogEntry::Classified { goal: g, hard }) => g == goal && result.1 == Route::Escalated
        && !member(s.routes.escalated@, goal) && s.config.portfolio@ > 0 && hard == member(result.0.hard@, goal),
    Some(_) => false,
    None => result.0.hard == s.hard,
})]
fn settle_route(mut s: State, goal: GoalId) -> (State, Route, Option<LogEntry>) {
    let before = holds(&s.routes.escalated, goal);
    let (routes, route) = route(s.routes, &s.calls, goal);
    s.routes = routes;
    if before || route != Route::Escalated {
        return (s, route, None);
    }
    let facts = GoalFacts { fast_timeouts: timeouts_of(&s.timeouts, goal) };
    // A Session that lost the Cluster had the cluster option.
    match classify_hard(s.config.portfolio > 0, s.cluster || s.fell_back, s.config.hardness, facts) {
        Some(hard) => {
            if hard {
                s.hard = with_goal(s.hard, goal);
            }
            let hard = holds(&s.hard, goal);
            (s, route, Some(LogEntry::Classified { goal, hard }))
        }
        None => (s, route, None),
    }
}

/// `a + b`, or the largest time if that does not fit.
#[ensures(result@ == if a@ + b@ <= u64::MAX@ { a@ + b@ } else { u64::MAX@ })]
fn add(a: u64, b: u64) -> u64 {
    if a > u64::MAX - b {
        u64::MAX
    } else {
        a + b
    }
}

/// What why3find is told for a non-proof outcome (R7.2 criterion 6).
pub fn reply_of(outcome: Outcome) -> Reply {
    match outcome {
        Outcome::Timeout => Reply::Timeout,
        Outcome::Failed => Reply::Failed,
        _ => Reply::Unknown,
    }
}

/// What the Verdict_Recorder makes of a finished run.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Decision {
    /// Accepted and labelled proved-standalone.
    Proved,
    /// Accepted and labelled with a non-proof outcome.
    Lost(Outcome),
    /// Not accepted: it is never labelled (R1.3).
    Discarded(Acceptance),
}

/// The context of a run, as `label` reads it. `job`: the run is that of a
/// Job, which carries the import mark where within-goal sharing is on,
/// whatever its Result lists (R3.1 criterion 5), unless it is a Job that
/// is submitted without the mark (R3.1 criterion 18).
fn context(config: Config, evidence: Evidence, job: bool) -> Context {
    Context {
        certify_all: config.certify_all,
        import_mark: crate::forward::import_mark(config.sharing, job, evidence.unmarked),
        local_task_hash: evidence.local_task_hash,
        task_count: evidence.task_count,
        empty_imports_hash: config.empty_imports_hash,
        local_binary_mismatch: evidence.binary_mismatch,
        unpatched: config.unpatched,
    }
}

/// Accepts or discards a finished run and labels it (R1.3, R7.1).
///
/// The run is `Proved` only if it was accepted and every condition of R7.1
/// criterion 2 holds; this is the only source of a `Valid` reply.
#[ensures(result == Decision::Proved ==> crate::verdict::standalone(evidence.fields, *ctx))]
#[ensures(result == Decision::Proved ==> match remote {
    Some(facts) => crate::verdict::authentic(facts),
    None => true,
})]
pub fn decide(evidence: Evidence, ctx: &Context, remote: Option<RemoteFacts>) -> Decision {
    let acceptance = match remote {
        Some(facts) => accept_remote(evidence.fields, ctx, facts),
        None => accept_result(evidence.fields, ctx),
    };
    match acceptance {
        Acceptance::Accepted => match label(evidence.fields, ctx) {
            Label::ProvedStandalone => Decision::Proved,
            Label::NonProof(outcome) => Decision::Lost(outcome),
            // Not reachable in this build; never a proof here.
            Label::Certified => Decision::Lost(Outcome::Unchecked),
        },
        other => Decision::Discarded(other),
    }
}

/// What a call that ends without a proof is answered with: the most
/// informative outcome of its Race and of its local member (R2.2 criterion
/// 14, R7.2 criterion 5), and unresolved if there is none.
fn outcome_of(call: &Call) -> Outcome {
    let mut all = Vec::new();
    all.push(best(&call.race.jobs));
    match call.racer {
        Racer::Ended(outcome) => all.push(outcome),
        _ => {}
    }
    most_informative(&all)
}

/// The certification that goes on for the call is for a Job of its Race.
fn certifies_job(call: &Call) -> bool {
    match call.cert {
        Some(Certification { run: Run::Job(_), .. }) => true,
        _ => false,
    }
}

/// The certification that goes on for the call is the one for `run`.
fn certifies_run(call: &Call, run: Run) -> bool {
    match (call.cert, run) {
        (Some(Certification { run: Run::Own, .. }), Run::Own) => true,
        (Some(Certification { run: Run::Job(a), .. }), Run::Job(b)) => a == b,
        _ => false,
    }
}

/// The Race of the call has a Job that is open, or a Result that its own
/// certification goes on for.
#[ensures(true)]
fn leaves_something(call: &Call) -> bool {
    let certified = certifies_job(call);
    let mut k = 0;
    #[invariant(k@ <= call.race.jobs@.len())]
    while k < call.race.jobs.len() {
        match call.race.jobs[k].status {
            JobStatus::Open => return true,
            JobStatus::Awaiting if certified => return true,
            _ => {}
        }
        k += 1;
    }
    false
}

/// Keeps what is left of an answered call for the Results that still come.
/// `why` is how its Race ended, if it had not.
#[requires(why == End::Fallback || why == End::GoalDeadline || why == End::Settled)]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase
    && (^s).calls == s.calls && (^s).deadlines == s.deadlines && (^s).config == s.config
    && (^s).local_running == s.local_running)]
fn remember(s: &mut State, call: Call, why: End) {
    let mut call = call;
    call.race = end_race(call.race, why);
    call.place = Place::Remote;
    if leaves_something(&call) {
        s.past.push(call);
    }
}

/// The connection that the open Jobs of the Races that have ended went out on
/// is gone: no Result of them comes any more.
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase
    && (^s).calls == s.calls && (^s).deadlines == s.deadlines && (^s).config == s.config
    && (^s).local_running == s.local_running && (^s).joined == s.joined && (^s).cluster == s.cluster)]
fn forget_open(s: &mut State) {
    let _old = snapshot! { *s };
    let mut kept = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= s.past@.len())]
    while k < s.past.len() {
        if certifies_job(&s.past[k]) {
            kept.push(s.past[k].clone());
        }
        k += 1;
    }
    s.past = kept;
}

/// Stops the certification for the call's own run: the call is settled, and
/// no Result of a Race waits for it under R2.2 criterion 23.
/// Nothing is kept of it: what stays of the call for the Results of its Race
/// has no certification that the shell has stopped.
#[ensures(result.goal == call.goal && result.rid == call.rid && result.race == call.race
    && result.racer == call.racer && result.place == call.place && result.pass == call.pass)]
fn stop_own_certificate(call: Call, effects: &mut Vec<Effect>) -> Call {
    let mut call = call;
    if certifies_run(&call, Run::Own) {
        effects.push(Effect::CancelCertificate { rid: call.rid, run: Run::Own });
        call.cert = None;
    }
    call
}

/// The call without its Race, to be run on the local machine. A local member
/// that runs already is the call's local run.
#[ensures(result.goal == call.goal && result.rid == call.rid)]
fn at_home(call: Call) -> Call {
    let (place, cert) = match (call.racer, call.cert) {
        (Racer::Running, _) => (Place::Local, None),
        (Racer::Awaiting, Some(cert)) if cert.run == Run::Own => (Place::Certifying, Some(cert)),
        _ => (Place::Queued, None),
    };
    Call { place, cert, race: no_race(), answered: false, racer: Racer::Off, ..call }
}

/// Fallback to local proving (R1.6 criteria 4 and 5): every Race ends (R2.2
/// criterion 20), and the calls that the Cluster was answering run here.
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
pub fn fall_back(s: &mut State, effects: &mut Vec<Effect>) {
    s.cluster = false;
    s.fell_back = true;
    forget_open(s);
    let _old = snapshot! { *s };
    let mut k = 0;
    if s.config.fallback_unresolved {
        // The fallback `unresolved` (R1.6 criterion 6): every call that
        // the Cluster was answering gets the most informative outcome of
        // what its race gave so far, and unresolved if it gave nothing.
        #[invariant(k@ <= s.calls@.len())]
        #[invariant(s.goals == _old.goals && s.verdicts == _old.verdicts && s.phase == _old.phase)]
        while k < s.calls.len() {
            if s.calls[k].place == Place::Remote {
                let call = s.calls.remove(k);
                stop_racer(s, call.racer, call.rid, effects);
                let call = stop_own_certificate(call, effects);
                effects.push(Effect::Answer { rid: call.rid, reply: reply_of(outcome_of(&call)) });
                remember(s, call, End::Fallback);
            } else {
                k += 1;
            }
        }
        forget_open(s);
        return;
    }
    #[invariant(k@ <= s.calls@.len())]
    #[invariant(s.goals == _old.goals && s.verdicts == _old.verdicts && s.phase == _old.phase)]
    while k < s.calls.len() {
        if s.calls[k].place == Place::Remote {
            // What awaits certification goes on awaiting it, for the log.
            let call = s.calls[k].clone();
            s.calls[k] = at_home(call.clone());
            remember(s, call, End::Fallback);
        }
        k += 1;
    }
    forget_open(s);
    start_queued(s, effects);
}

/// The deadline of `goal` is there and has passed.
#[ensures(result == exists<i> 0 <= i && i < deadlines@.len() && deadlines[i].goal == goal && deadlines[i].at@ <= now@)]
fn overdue(deadlines: &Vec<GoalDeadline>, goal: GoalId, now: Time) -> bool {
    let mut k = 0;
    #[invariant(k@ <= deadlines@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !(deadlines[i].goal == goal && deadlines[i].at@ <= now@))]
    while k < deadlines.len() {
        if deadlines[k].goal == goal && deadlines[k].at <= now {
            return true;
        }
        k += 1;
    }
    false
}

/// The Goal is an Escalated_Goal at `now`: it has a deadline from the first
/// time on that this is so, which nothing moves (R1.5 criterion 9).
#[ensures(limit@ == 0 ==> result == deadlines)]
#[ensures(limit@ > 0 ==> exists<i> 0 <= i && i < result@.len() && result[i].goal == goal)]
#[ensures(result@.len() >= deadlines@.len())]
#[ensures(forall<i> 0 <= i && i < deadlines@.len() ==> result[i] == deadlines[i])]
fn with_deadline(deadlines: Vec<GoalDeadline>, goal: GoalId, now: Time, limit: Time) -> Vec<GoalDeadline> {
    if limit == 0 {
        return deadlines;
    }
    let mut k = 0;
    #[invariant(k@ <= deadlines@.len())]
    while k < deadlines.len() {
        if deadlines[k].goal == goal {
            return deadlines;
        }
        k += 1;
    }
    let _old = snapshot! { deadlines };
    let mut deadlines = deadlines;
    deadlines.push(GoalDeadline { goal, at: add(now, limit) });
    proof_assert! { deadlines[_old@.len()].goal == goal };
    deadlines
}

/// Every open call on a Goal whose deadline has passed is answered with the
/// most informative outcome of what its race gave, and unresolved if it gave
/// nothing (R1.5 criterion 9). Its Jobs are cancelled, and its solvers on
/// this machine are stopped (criterion 17).
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
#[ensures((^s).deadlines == s.deadlines)]
#[ensures(forall<i> 0 <= i && i < (^s).calls@.len() ==> !(exists<d> 0 <= d && d < s.deadlines@.len()
    && s.deadlines[d].goal == (^s).calls[i].goal && s.deadlines[d].at@ <= now@))]
fn end_overdue(s: &mut State, now: Time, effects: &mut Vec<Effect>) {
    let _old = snapshot! { *s };
    let mut ended: u64 = 0;
    let mut k = 0;
    #[invariant(k@ <= s.calls@.len() && ended@ <= u64::MAX@)]
    #[invariant(s.goals == _old.goals && s.verdicts == _old.verdicts && s.phase == _old.phase)]
    #[invariant(s.deadlines == _old.deadlines)]
    #[invariant(forall<i> 0 <= i && i < k@ ==> !(exists<d> 0 <= d && d < _old.deadlines@.len()
        && _old.deadlines[d].goal == s.calls[i].goal && _old.deadlines[d].at@ <= now@))]
    while k < s.calls.len() {
        if overdue(&s.deadlines, s.calls[k].goal, now) {
            let call = s.calls.remove(k);
            match call.place {
                Place::Local => {
                    effects.push(Effect::CancelLocal { rid: call.rid });
                    if s.local_running > 0 {
                        s.local_running -= 1;
                    }
                }
                Place::Remote => {
                    cancel_jobs(&call, effects);
                    if call.racer == Racer::Running {
                        effects.push(Effect::CancelLocal { rid: call.rid });
                        if s.local_running > 0 {
                            s.local_running -= 1;
                        }
                    }
                }
                _ => {}
            }
            let call = stop_own_certificate(call, effects);
            effects.push(Effect::Answer { rid: call.rid, reply: reply_of(outcome_of(&call)) });
            remember(s, call, End::GoalDeadline);
            ended = add(ended, 1);
        } else {
            k += 1;
        }
    }
    if ended > 0 {
        // Only now, so that no solver starts for a call that ends here.
        start_queued(s, effects);
    }
}

/// Submits what the Race of a call may submit now (R2.2 criteria 6 and 7).
#[requires(k@ < s.calls@.len())]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase
    && (^s).joined == s.joined && (^s).config == s.config && (^s).local_running == s.local_running)]
#[ensures((^s).calls@.len() == s.calls@.len())]
fn submit_next(s: &mut State, k: usize, now: Time, effects: &mut Vec<Effect>) {
    let rid = s.calls[k].rid;
    let (race, chosen) = next_submissions(s.calls[k].race.clone(), now, s.config.max_open, s.cluster);
    let mut j = 0;
    #[invariant(j@ <= chosen@.len())]
    while j < chosen.len() {
        let n = chosen[j];
        effects.push(Effect::Submit { rid, seed: n as u64, config: race.jobs[n].config, hard: race.hard });
        j += 1;
    }
    s.calls[k].race = race;
}

/// The Coordinator welcomes the Session. If it is another start of it than
/// the last one, or the Session is on another connection, nobody holds the
/// open Jobs any more: each gets one replacement with a number of its own
/// and the same Solver_Configuration (R1.6 criterion 9, R2.2 criterion 25).
/// The deadline of the race stays.
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
#[ensures((^s).joined == Some(joined) && (^s).calls@.len() == s.calls@.len())]
#[ensures(s.joined == Some(joined) || s.joined == None && joined.connection@ == 0
    ==> (^s).calls == s.calls && ^effects == *effects)]
fn rejoin(s: &mut State, joined: Joined, now: Time, effects: &mut Vec<Effect>) {
    let changed = match s.joined {
        Some(before) => before.connection != joined.connection || before.incarnation != joined.incarnation,
        // What was submitted before any welcome went out on connection 0.
        None => joined.connection != 0,
    };
    s.joined = Some(joined);
    if !changed {
        return;
    }
    forget_open(s);
    let _old = snapshot! { *s };
    let mut k = 0;
    #[invariant(k@ <= s.calls@.len() && s.calls@.len() == _old.calls@.len())]
    #[invariant(s.goals == _old.goals && s.verdicts == _old.verdicts && s.phase == _old.phase)]
    #[invariant(s.joined == _old.joined)]
    while k < s.calls.len() {
        if s.calls[k].place == Place::Remote {
            s.calls[k].race = on_restart(s.calls[k].race.clone());
            submit_next(s, k, now, effects);
        }
        k += 1;
    }
}

/// Moves queued calls to free local solver slots, oldest first.
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
#[ensures((^s).calls@.len() == s.calls@.len())]
#[ensures((^s).deadlines == s.deadlines)]
#[ensures(forall<i> 0 <= i && i < s.calls@.len() ==> (^s).calls[i].goal == s.calls[i].goal)]
fn start_queued(s: &mut State, effects: &mut Vec<Effect>) {
    let _old = snapshot! { *s };
    let mut k = 0;
    #[invariant(k@ <= s.calls@.len())]
    #[invariant(s.calls@.len() == _old.calls@.len())]
    #[invariant(s.goals == _old.goals && s.verdicts == _old.verdicts && s.phase == _old.phase)]
    #[invariant(s.deadlines == _old.deadlines)]
    #[invariant(forall<i> 0 <= i && i < _old.calls@.len() ==> s.calls[i].goal == _old.calls[i].goal)]
    while k < s.calls.len() && s.local_running < s.config.local_jobs {
        if s.calls[k].place == Place::Queued {
            s.calls[k].place = Place::Local;
            s.local_running += 1;
            effects.push(Effect::StartLocal { rid: s.calls[k].rid });
        }
        k += 1;
    }
}

/// A local solver slot became free.
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
#[ensures((^s).calls@.len() == s.calls@.len())]
fn release_local(s: &mut State, effects: &mut Vec<Effect>) {
    if s.local_running > 0 {
        s.local_running -= 1;
    }
    start_queued(s, effects);
}

/// Stops the local member of a race, if it runs, and frees its slot.
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
#[ensures((^s).calls@.len() == s.calls@.len())]
fn stop_racer(s: &mut State, racer: Racer, rid: CallId, effects: &mut Vec<Effect>) {
    if racer == Racer::Running {
        effects.push(Effect::CancelLocal { rid });
        release_local(s, effects);
    }
}

/// Cancels the open Jobs of a race, which the Coordinator was not told of at
/// the Race deadline (R2.2 criterion 12).
// A contract, even a trivial one, is what lets the loop invariant below be
// erased in a build without Creusot.
#[ensures(true)]
fn cancel_jobs(call: &Call, effects: &mut Vec<Effect>) {
    if !call.race.cancelled {
        cancel_open(call, effects);
    }
}

#[ensures(true)]
fn cancel_open(call: &Call, effects: &mut Vec<Effect>) {
    let mut k = 0;
    #[invariant(k@ <= call.race.jobs@.len())]
    while k < call.race.jobs.len() {
        match call.race.jobs[k].status {
            JobStatus::Open => effects.push(Effect::CancelJob { rid: call.rid, seed: k as u64 }),
            _ => {}
        }
        k += 1;
    }
}

/// Answers a call without a proof, and stops what still runs for it. What a
/// Result of its Race awaits certification for goes on (R2.2 criterion 23).
#[requires(k@ < s.calls@.len())]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
#[ensures((^s).calls@.len() == s.calls@.len() - 1)]
fn give_up(s: &mut State, k: usize, effects: &mut Vec<Effect>) {
    let call = s.calls.remove(k);
    cancel_jobs(&call, effects);
    stop_racer(s, call.racer, call.rid, effects);
    let call = stop_own_certificate(call, effects);
    effects.push(Effect::Answer { rid: call.rid, reply: reply_of(outcome_of(&call)) });
    remember(s, call, End::Settled);
}

/// The certification that goes on for the call is the one of the
/// leaf-Result set of its Race (R5.1): it was asked for a Job for a
/// Partition.
#[ensures(result ==> call.cert != None)]
fn certifies_leaves(call: &Call) -> bool {
    match call.cert {
        Some(Certification { run: Run::Job(j), .. }) => {
            if j >= call.race.jobs.len() as u64 {
                return false;
            }
            call.race.jobs[j as usize].partition != 0
        }
        _ => false,
    }
}

/// No certification goes on for the call, and a run of it awaits one: the
/// next one starts. One certificate is for the Goal as a whole Result has
/// it, and the leaf-Result set of a partitioned Goal_Version has one of
/// its own (R5.1), so a run can be left waiting by a certification that
/// was not for it and gave no proof label. First the local member, then a
/// Job for the whole Goal_Version, then the leaf-Result set: when it is
/// complete, and when it can no more become complete (`leaf_request`),
/// where the composer aborts for the incomplete cover and the set is
/// unchecked (R5.2 criterion 12).
#[requires(k@ < s.calls@.len())]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase
    && (^s).joined == s.joined && (^s).config == s.config && (^s).local_running == s.local_running)]
#[ensures((^s).calls@.len() == s.calls@.len())]
fn request_certificate(s: &mut State, k: usize, now: Time, effects: &mut Vec<Effect>) {
    match s.calls[k].cert {
        Some(_) => return,
        None => {}
    }
    if !s.config.certify {
        return;
    }
    match s.calls[k].racer {
        Racer::Awaiting => {
            let by = deadlines(cert_start(now, None), s.config.cert_limits);
            start_certificate(s, k, Run::Own, by, effects);
            return;
        }
        _ => {}
    }
    match s.calls[k].race.end {
        Some(_) => return,
        None => {}
    }
    let deadline = s.calls[k].race.deadline;
    let by = deadlines(cert_start(now, Some(deadline)), s.config.cert_limits);
    let job = match whole_request(&s.calls[k].race.jobs) {
        Some(j) => Some(j),
        None => leaf_request(&s.calls[k].race.jobs, now >= deadline),
    };
    match job {
        Some(j) => start_certificate(s, k, Run::Job(j as u64), by, effects),
        None => {}
    }
}

/// Something of a call on the Cluster ended, and not with a proof: the Race
/// goes on with the next Job, or it has ended without a winner (R2.2 criteria
/// 11 and 13) and the call waits for its local member, or it is answered. If
/// the Cluster ran none of its Jobs, the fallback option decides (R1.6
/// criteria 5 and 6): the call runs on the local machine.
#[requires(k@ < s.calls@.len())]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
pub fn go_on(s: &mut State, k: usize, now: Time, effects: &mut Vec<Effect>) {
    request_certificate(s, k, now, effects);
    match s.calls[k].race.end {
        None => {
            submit_next(s, k, now, effects);
            return;
        }
        Some(_) => {}
    }
    match s.calls[k].racer {
        Racer::Running | Racer::Awaiting => return,
        _ => {}
    }
    let nobody = !s.calls[k].answered && s.calls[k].racer == Racer::Off && now < s.calls[k].race.deadline;
    if nobody && !s.config.fallback_unresolved {
        s.calls[k].race = no_race();
        s.calls[k].place = Place::Queued;
        start_queued(s, effects);
    } else {
        give_up(s, k, effects);
    }
}

/// A run of the call, or a certificate, has a proof label: the call is
/// answered, its race is won (R2.2 criterion 8), and the Goal has its Verdict
/// (R1.5 criterion 1).
#[requires(k@ < s.calls@.len())]
#[ensures(result.goals == s.goals && result.phase == s.phase)]
#[ensures(forall<w> crate::verdict::recorded(s.verdicts.entries@, w)
    ==> crate::verdict::recorded(result.verdicts.entries@, w))]
fn win(mut s: State, k: usize, label: Label, effects: &mut Vec<Effect>) -> State {
    let call = s.calls.remove(k);
    s.verdicts = record_verdict(s.verdicts, call.goal, label);
    s.routes = proved(s.routes, call.goal, call.pass);
    cancel_jobs(&call, effects);
    stop_racer(&mut s, call.racer, call.rid, effects);
    // Nothing that a certification still gives matters: it is not one that
    // R2.2 criterion 23 keeps.
    match (label, call.cert) {
        (Label::ProvedStandalone, Some(cert)) => {
            effects.push(Effect::CancelCertificate { rid: call.rid, run: cert.run })
        }
        _ => {}
    }
    effects.push(Effect::Answer { rid: call.rid, reply: Reply::Valid });
    let mut call = call;
    call.cert = None;
    remember(&mut s, call, End::Settled);
    s
}

/// A call ends with a non-proof outcome. If that outcome is a reported
/// proof that lacks a certificate, and certification is on, the call waits
/// for one instead (R5.1 criterion 1); otherwise why3find gets its answer.
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase
    && (^s).local_running == s.local_running)]
#[ensures((^s).calls@.len() >= s.calls@.len())]
fn answer_or_certify(s: &mut State, call: Call, outcome: Outcome, now: Time, entry: bool, effects: &mut Vec<Effect>) {
    let unchecked = match outcome {
        Outcome::Unchecked => true,
        _ => false,
    };
    if s.config.certify && unchecked {
        let rid = call.rid;
        let mut call = call;
        call.place = Place::Certifying;
        // It starts at this step: the acceptance of the Result, or the read
        // of the Result_Cache entry.
        let by = deadlines(cert_start(now, None), s.config.cert_limits);
        call.cert = Some(Certification { run: Run::Own, by, proved: false, entry });
        let local = !holds(&s.routes.escalated, call.goal);
        s.calls.push(call);
        effects.push(Effect::Certify { rid, run: Run::Own, local });
    } else {
        effects.push(Effect::Answer { rid: call.rid, reply: reply_of(outcome) });
    }
}

#[ensures(result.state == state && result.effects@.len() == 0 && result.action == TlaAction::Discard)]
fn discard(state: State) -> Step<State, Effect> {
    let mut log = Vec::new();
    log.push(LogEntry::Discarded);
    Step { state, effects: Vec::new(), action: TlaAction::Discard, log }
}

#[ensures(result.state == state)]
fn done(state: State, effects: Vec<Effect>, action: TlaAction) -> Step<State, Effect> {
    Step { state, effects, action, log: Vec::new() }
}

/// The certificate that one run of the call asked for has this label; every
/// Result of the Race for the whole Goal_Version that awaits one gets it,
/// in Race order. `leaves`: the certification was the one of the
/// leaf-Result set (R3.5 criterion 2), and its Results get the label of the
/// set; a certificate for the one is none for the other.
#[ensures(true)]
fn label_awaiting(race: Race, label: Label, now: Time, leaves: bool) -> Race {
    if leaves {
        return on_leaf_set(race, label, now);
    }
    let mut race = race;
    let mut k = 0;
    #[invariant(k@ <= race.jobs@.len())]
    while k < race.jobs.len() {
        if race.jobs[k].partition == 0 {
            race = on_certificate(race, k, label, now);
        }
        k += 1;
    }
    race
}

/// What the log says about a run that was decided.
fn logged(call: CallId, decision: Decision) -> Vec<LogEntry> {
    let mut log = Vec::new();
    match decision {
        Decision::Proved => log.push(LogEntry::Proved { call }),
        Decision::Lost(outcome) => log.push(LogEntry::Lost { call, outcome }),
        Decision::Discarded(reason) => log.push(LogEntry::Rejected { call, reason }),
    }
    log
}

/// The outcome of a run that has no proof label. A discarded Result ends its
/// Job as failed (R2.2 criterion 24).
#[requires(decision != Decision::Proved)]
fn outcome_without_proof(decision: Decision) -> Outcome {
    match decision {
        Decision::Lost(outcome) => outcome,
        _ => Outcome::Failed,
    }
}

/// An accepted Result with this outcome reports a proof that a certificate
/// can still give a proof label (R5.1 criterion 1).
fn needs_certificate(certify: bool, outcome: Outcome) -> bool {
    match outcome {
        Outcome::Unchecked => certify,
        _ => false,
    }
}

/// The call's run on this machine ended, with no Race beside it.
#[requires(k@ < s.calls@.len())]
#[ensures(result.state.goals == s.goals)]
#[ensures(forall<w> crate::verdict::recorded(s.verdicts.entries@, w)
    ==> crate::verdict::recorded(result.state.verdicts.entries@, w))]
fn conclude_local(mut s: State, k: usize, evidence: Evidence, now: Time) -> Step<State, Effect> {
    let mut effects = Vec::new();
    let rid = s.calls[k].rid;
    let ctx = context(s.config.clone(), evidence, false);
    let decision = decide(evidence, &ctx, None);
    release_local(&mut s, &mut effects);
    match decision {
        Decision::Proved => s = win(s, k, Label::ProvedStandalone, &mut effects),
        other => {
            let outcome = outcome_without_proof(other);
            let call = s.calls.remove(k);
            // For the hardness rule (R2.2 criterion 1).
            match outcome {
                Outcome::Timeout if call.pass == Pass::Fast && s.config.portfolio > 0 => s.timeouts.push(call.goal),
                _ => {}
            }
            answer_or_certify(&mut s, call, outcome, now, false, &mut effects);
        }
    }
    Step { state: s, effects, action: TlaAction::LocalExit, log: logged(rid, decision) }
}

/// The local member of a Race ended.
#[requires(k@ < s.calls@.len())]
#[ensures(result.state.goals == s.goals)]
#[ensures(forall<w> crate::verdict::recorded(s.verdicts.entries@, w)
    ==> crate::verdict::recorded(result.state.verdicts.entries@, w))]
fn conclude_racer(mut s: State, k: usize, evidence: Evidence, now: Time) -> Step<State, Effect> {
    let mut effects = Vec::new();
    let rid = s.calls[k].rid;
    let ctx = context(s.config.clone(), evidence, false);
    let decision = decide(evidence, &ctx, None);
    // Its run is over and its slot is free.
    s.calls[k].racer = Racer::Off;
    release_local(&mut s, &mut effects);
    match decision {
        Decision::Proved => s = win(s, k, Label::ProvedStandalone, &mut effects),
        other => {
            let outcome = outcome_without_proof(other);
            if needs_certificate(s.config.certify, outcome) {
                s.calls[k].racer = Racer::Awaiting;
                let by = deadlines(cert_start(now, None), s.config.cert_limits);
                start_certificate(&mut s, k, Run::Own, by, &mut effects);
            } else {
                s.calls[k].racer = Racer::Ended(outcome);
                if s.config.stop_on_invalid && is_standalone_invalid(outcome) {
                    give_up(&mut s, k, &mut effects);
                } else {
                    go_on(&mut s, k, now, &mut effects);
                }
            }
        }
    }
    Step { state: s, effects, action: TlaAction::LocalExit, log: logged(rid, decision) }
}

fn is_standalone_invalid(outcome: Outcome) -> bool {
    match outcome {
        Outcome::StandaloneInvalid => true,
        _ => false,
    }
}

/// A run of a call on the Cluster reported a proof that needs a certificate:
/// it joins the certification of the Goal that goes on, or starts one.
#[requires(k@ < s.calls@.len())]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase
    && (^s).joined == s.joined && (^s).config == s.config && (^s).local_running == s.local_running)]
#[ensures((^s).calls@.len() == s.calls@.len())]
fn start_certificate(s: &mut State, k: usize, run: Run, by: Deadlines, effects: &mut Vec<Effect>) {
    match s.calls[k].cert {
        Some(_) => {}
        None => {
            s.calls[k].cert = Some(Certification { run, by, proved: false, entry: false });
            let local = !holds(&s.routes.escalated, s.calls[k].goal);
            effects.push(Effect::Certify { rid: s.calls[k].rid, run, local });
        }
    }
}

/// How an accepted or discarded Result ends its Job (R2.2 criteria 5 and 24).
#[ensures(decision == Decision::Proved ==> result == JobEnd::Labelled(Label::ProvedStandalone))]
#[ensures(decision != Decision::Proved ==> !(exists<l: Label> result == JobEnd::Labelled(l)
    && crate::escalation::proof_label(l)))]
fn job_end(decision: Decision, certify: bool) -> JobEnd {
    match decision {
        Decision::Proved => JobEnd::Labelled(Label::ProvedStandalone),
        Decision::Lost(outcome) => {
            if needs_certificate(certify, outcome) {
                JobEnd::NeedsCertificate
            } else {
                JobEnd::Labelled(Label::NonProof(outcome))
            }
        }
        Decision::Discarded(_) => JobEnd::Failed,
    }
}

/// The open Job number `j` of a Race ended with an authentic Result.
#[requires(k@ < s.calls@.len() && j@ < s.calls[k@].race.jobs@.len())]
#[ensures(result.state.goals == s.goals)]
#[ensures(forall<w> crate::verdict::recorded(s.verdicts.entries@, w)
    ==> crate::verdict::recorded(result.state.verdicts.entries@, w))]
fn conclude_job(mut s: State, k: usize, j: usize, evidence: Evidence, facts: RemoteFacts, now: Time) -> Step<State, Effect> {
    let mut effects = Vec::new();
    let rid = s.calls[k].rid;
    // A Result of a Job for a Partition is one for a Partition, also when
    // the shell does not say so: it is never proved-standalone (R7.1
    // criterion 2), and proves the Goal only in a certified leaf-Result
    // set. What the shell says of a Result is never taken back.
    let leaf = s.calls[k].race.jobs[j].partition != 0;
    let for_partition = leaf || evidence.fields.partition;
    let evidence = Evidence { fields: ResultFields { partition: for_partition, ..evidence.fields }, ..evidence };
    let ctx = context(s.config.clone(), evidence, true);
    let decision = decide(evidence, &ctx, Some(facts));
    let policy = if s.config.stop_on_invalid { Policy::Stop } else { Policy::Continue };
    // The certification start of a Result of a Race is at the latest the
    // Race deadline (P5.1.5).
    let by = deadlines(cert_start(now, Some(s.calls[k].race.deadline)), s.config.cert_limits);
    let joins = match s.calls[k].cert {
        Some(_) => true,
        None => false,
    };
    let going = match s.calls[k].race.end {
        None => true,
        Some(_) => false,
    };
    let what = job_end(decision, s.config.certify && may_certify(!going, joins, by, now));
    s.calls[k].race = on_job_end(s.calls[k].race.clone(), j, what, policy, now);
    s.calls[k].answered = true;
    match s.calls[k].race.end {
        // A Race that had ended, while its call waits for the local member,
        // is won no more.
        Some(End::Won { .. }) => s = win(s, k, Label::ProvedStandalone, &mut effects),
        Some(_) => {
            let stopped = match decision {
                Decision::Lost(outcome) => going && s.config.stop_on_invalid && is_standalone_invalid(outcome),
                _ => false,
            };
            if stopped {
                give_up(&mut s, k, &mut effects);
            } else {
                go_on(&mut s, k, now, &mut effects);
            }
        }
        None => {
            match what {
                // The leaf-Result set is certified as one unit, when
                // `go_on` finds it complete (R5.1).
                JobEnd::NeedsCertificate if !leaf => start_certificate(&mut s, k, Run::Job(j as u64), by, &mut effects),
                _ => {}
            }
            go_on(&mut s, k, now, &mut effects);
        }
    }
    let log = if going { logged(rid, decision) } else { logged_late(rid, decision) };
    Step { state: s, effects, action: TlaAction::RemoteResult, log }
}

/// What the log says about a Result of a Race that has ended.
fn logged_late(call: CallId, decision: Decision) -> Vec<LogEntry> {
    let mut log = Vec::new();
    match decision {
        Decision::Proved => log.push(LogEntry::Late { call, label: Label::ProvedStandalone }),
        Decision::Lost(outcome) => log.push(LogEntry::Late { call, label: Label::NonProof(outcome) }),
        Decision::Discarded(reason) => log.push(LogEntry::Rejected { call, reason }),
    }
    log
}

/// A Result of a Race that has ended (R2.2 criteria 18 and 26, P2.2.8 and
/// P2.2.19): it gets its label, which is unchecked if only a certificate
/// could give another, and nothing else changes.
#[requires(k@ < s.past@.len() && j@ < s.past[k@].race.jobs@.len())]
#[ensures(result.state.goals == s.goals && result.state.verdicts == s.verdicts && result.state.calls == s.calls)]
#[ensures(result.effects@.len() == 0)]
fn conclude_late(mut s: State, k: usize, j: usize, evidence: Evidence, facts: RemoteFacts, now: Time) -> Step<State, Effect> {
    let mut call = s.past.remove(k);
    let rid = call.rid;
    let for_partition = call.race.jobs[j].partition != 0 || evidence.fields.partition;
    let evidence = Evidence { fields: ResultFields { partition: for_partition, ..evidence.fields }, ..evidence };
    let ctx = context(s.config.clone(), evidence, true);
    let decision = decide(evidence, &ctx, Some(facts));
    call.race = on_job_end(call.race, j, job_end(decision, s.config.certify), Policy::Continue, now);
    if leaves_something(&call) {
        s.past.push(call);
    }
    Step { state: s, effects: Vec::new(), action: TlaAction::RemoteResult, log: logged_late(rid, decision) }
}

/// The outcome of a checker run that gave no certificate. A checker run
/// never gives proved-standalone.
fn without_proof(label: Label) -> Outcome {
    match label {
        Label::NonProof(outcome) => outcome,
        _ => Outcome::Unchecked,
    }
}

/// The certification that goes on for the call is for an entry of the
/// Result_Cache, in certify-all mode: if it does not give the label
/// certified, the lookup is a miss (R5.5 criterion 6, P5.5.7).
#[ensures(result ==> call.cert != None && certify_all)]
fn misses(call: &Call, certify_all: bool) -> bool {
    match call.cert {
        Some(cert) => certify_all && cert.entry,
        None => false,
    }
}

/// The certification of a call ended with a non-proof outcome. With a Race,
/// it is the outcome of every Result of the Race, and of the local member,
/// that awaited one, and the Race goes on; otherwise why3find gets its
/// answer. A Result_Cache entry that misses gives no outcome: the call is
/// as it was before the entry was read, and the shell prints it again.
#[requires(k@ < s.calls@.len())]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
fn not_certified(s: &mut State, k: usize, outcome: Outcome, now: Time, effects: &mut Vec<Effect>) {
    if misses(&s.calls[k], s.config.certify_all) {
        let rid = s.calls[k].rid;
        s.calls[k].cert = None;
        s.calls[k].place = Place::Printing;
        effects.push(Effect::Print { rid });
        return;
    }
    if s.calls[k].place != Place::Remote {
        let call = s.calls.remove(k);
        effects.push(Effect::Answer { rid: call.rid, reply: reply_of(outcome) });
        return;
    }
    let leaves = certifies_leaves(&s.calls[k]);
    s.calls[k].cert = None;
    s.calls[k].race = label_awaiting(s.calls[k].race.clone(), Label::NonProof(outcome), now, leaves);
    match s.calls[k].racer {
        // The certificate of the leaf-Result set was none for the local
        // member: `go_on` asks for its own.
        Racer::Awaiting if !leaves => s.calls[k].racer = Racer::Ended(outcome),
        _ => {}
    }
    go_on(s, k, now, effects);
}

/// The certification for a call gave this label.
#[requires(k@ < s.calls@.len())]
#[ensures(result.state.goals == s.goals)]
#[ensures(forall<w> crate::verdict::recorded(s.verdicts.entries@, w)
    ==> crate::verdict::recorded(result.state.verdicts.entries@, w))]
fn certified(mut s: State, k: usize, label: Label, now: Time) -> Step<State, Effect> {
    let mut effects = Vec::new();
    let rid = s.calls[k].rid;
    let mut log = Vec::new();
    // The certificate of a leaf-Result set certifies only a complete set
    // (R3.5 criterion 2, P3.5.2).
    let leaves = certifies_leaves(&s.calls[k]);
    let label = if leaves { label_of_leaf_set(leaves_covered(&s.calls[k].race.jobs), label) } else { label };
    match label {
        // The second route to a proof label (R7.1 criterion 3).
        Label::Certified => {
            log.push(LogEntry::Certified { call: rid });
            s.calls[k].race = label_awaiting(s.calls[k].race.clone(), label, now, leaves);
            s = win(s, k, Label::Certified, &mut effects);
        }
        other => {
            let outcome = without_proof(other);
            if misses(&s.calls[k], s.config.certify_all) {
                log.push(LogEntry::Missed { call: rid });
            } else {
                log.push(LogEntry::Lost { call: rid, outcome });
            }
            not_certified(&mut s, k, outcome, now, &mut effects);
        }
    }
    Step { state: s, effects, action: TlaAction::Certificate, log }
}

/// The label that the certification `cert` gives, from what the shell
/// established. It is certified only if the proofs came by the proof
/// deadline and the checker's outcome and the storage by the certification
/// deadline (R5.3 criterion 17).
#[ensures(result == Label::Certified ==> cert.proved && now@ <= cert.by.label@ && crate::verdict::certifies(facts))]
#[ensures(result != Label::ProvedStandalone)]
fn certificate_label(cert: Certification, facts: CheckFacts, now: Time) -> Label {
    if cert.proved {
        label_from_checker_output(facts, now, cert.by.label)
    } else {
        Label::NonProof(Outcome::Unchecked)
    }
}

/// The certification that goes on for the call can still take the proofs for
/// `run`: those that come after its proof deadline are discarded (R5.1
/// criterion 6).
fn takes_proofs(call: &Call, run: Run, now: Time) -> bool {
    match call.cert {
        Some(cert) => certifies_run(call, run) && !cert.proved && now <= cert.by.proof,
        None => false,
    }
}

/// The call with the proofs of its certification.
#[ensures(result.goal == call.goal && result.rid == call.rid)]
fn with_proofs(call: Call) -> Call {
    let cert = match call.cert {
        Some(cert) => Some(Certification { proved: true, ..cert }),
        None => None,
    };
    Call { cert, ..call }
}

/// The shell obtained the proofs that a certification needs. In time they go
/// to the pinned checker.
#[ensures(result.state.goals == s.goals && result.state.verdicts == s.verdicts)]
fn proofs_came(mut s: State, rid: CallId, run: Run, now: Time) -> Step<State, Effect> {
    let mut effects = Vec::new();
    match find_call(&s.calls, rid) {
        Some(k) if takes_proofs(&s.calls[k], run, now) => {
            let call = with_proofs(s.calls[k].clone());
            s.calls[k] = call;
        }
        _ => match find_call(&s.past, rid) {
            Some(k) if takes_proofs(&s.past[k], run, now) => {
                let call = with_proofs(s.past[k].clone());
                s.past[k] = call;
            }
            _ => return discard(s),
        },
    }
    effects.push(Effect::Check { rid, run });
    done(s, effects, TlaAction::Proof)
}

/// The run that the certification of the call is for, and the deadline of it
/// that has passed, if one has.
fn overdue_of(call: &Call, now: Time) -> Option<(Run, Overdue)> {
    match call.cert {
        Some(cert) => match missed(cert.by, cert.proved, now) {
            Some(why) => Some((cert.run, why)),
            None => None,
        },
        None => None,
    }
}

/// The certifications whose proof deadline has passed without the proofs, or
/// whose certification deadline has passed, end: their runs are stopped,
/// their proof Jobs are cancelled, and the Results that waited are unchecked
/// (R5.1 criteria 4, 6 and 7).
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
fn end_certifications(s: &mut State, now: Time, effects: &mut Vec<Effect>, log: &mut Vec<LogEntry>) {
    let _old = snapshot! { *s };
    let mut k = 0;
    #[invariant(s.goals == _old.goals && s.verdicts == _old.verdicts && s.phase == _old.phase)]
    while k < s.calls.len() {
        match overdue_of(&s.calls[k], now) {
            Some((run, why)) => {
                let call = s.calls[k].rid;
                effects.push(Effect::CancelCertificate { rid: call, run });
                if misses(&s.calls[k], s.config.certify_all) {
                    log.push(LogEntry::Missed { call });
                } else {
                    log.push(LogEntry::Uncertified { call, run, why, late: false });
                }
                let before = s.calls.len();
                not_certified(s, k, Outcome::Unchecked, now, effects);
                // It stays for what its Race still has.
                if s.calls.len() == before {
                    k += 1;
                }
            }
            None => k += 1,
        }
    }
    let past = end_past(&s.past, now, effects, log);
    s.past = past;
}

/// `past` without the certifications whose deadline has passed.
#[ensures(true)]
fn end_past(past: &Vec<Call>, now: Time, effects: &mut Vec<Effect>, log: &mut Vec<LogEntry>) -> Vec<Call> {
    let mut kept = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= past@.len())]
    while k < past.len() {
        let mut call = past[k].clone();
        match overdue_of(&call, now) {
            Some((run, why)) => {
                effects.push(Effect::CancelCertificate { rid: call.rid, run });
                log.push(LogEntry::Uncertified { call: call.rid, run, why, late: true });
                let leaves = certifies_leaves(&call);
                call.cert = None;
                call.race = label_awaiting(call.race, Label::NonProof(Outcome::Unchecked), now, leaves);
                if leaves_something(&call) {
                    kept.push(call);
                }
            }
            None => kept.push(call),
        }
        k += 1;
    }
    kept
}

/// The Race deadline of a call has passed (R2.2 criteria 12 and 13): what is
/// open is cancelled, once, the local member stops, and the Race ends unless
/// a Result of it awaits certification.
#[requires(k@ < s.calls@.len())]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
fn at_deadline(s: &mut State, k: usize, now: Time, effects: &mut Vec<Effect>) {
    let (race, cancel) = on_deadline(s.calls[k].race.clone(), now);
    s.calls[k].race = race;
    if cancel {
        cancel_open(&s.calls[k], effects);
    }
    match s.calls[k].racer {
        Racer::Running => {
            s.calls[k].racer = Racer::Off;
            let rid = s.calls[k].rid;
            stop_racer(s, Racer::Running, rid, effects);
        }
        _ => {}
    }
    go_on(s, k, now, effects);
}

/// A Job of a race ended without a Result (R2.2 criterion 4). `queued`: the
/// Coordinator still holds it, and is told to drop it.
#[ensures(result.state.goals == s.goals && result.state.verdicts == s.verdicts)]
fn job_not_run(mut s: State, rid: CallId, seed: u64, queued: bool, now: Time) -> Step<State, Effect> {
    let mut effects = Vec::new();
    let k = match find_call(&s.calls, rid) {
        Some(k) => k,
        None => return discard(s),
    };
    if s.calls[k].place != Place::Remote {
        return discard(s);
    }
    let j = match open_job(&s.calls[k].race, seed) {
        Some(j) => j,
        None => return discard(s),
    };
    s.calls[k].race = on_job_end(s.calls[k].race.clone(), j, JobEnd::Failed, Policy::Continue, now);
    if queued {
        effects.push(Effect::CancelJob { rid, seed });
    }
    go_on(&mut s, k, now, &mut effects);
    done(s, effects, TlaAction::JobNotRun)
}

/// The Race of a call whose Goal was just printed is formed, and its first
/// Jobs are submitted.
#[requires(k@ < s.calls@.len())]
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
fn open_race(s: &mut State, k: usize, now: Time, effects: &mut Vec<Effect>) {
    let mut call = s.calls[k].clone();
    let rid = call.rid;
    let limit = if s.config.race_limit > 0 {
        s.config.race_limit
    } else {
        add(add(call.micros, call.micros), s.config.job_margin)
    };
    // One Job for each Solver_Configuration of the list, which is the
    // Portfolio for a Hard_Goal (R2.2 criterion 3).
    let hard = holds(&s.hard, call.goal);
    let race = form_race(hard, s.config.portfolio, s.config.seeds, now, limit, false);
    if race.jobs.is_empty() {
        // A list without entries: run locally.
        call.place = Place::Queued;
        s.calls[k] = call;
        start_queued(s, effects);
        return;
    }
    let member = s.config.local_racer && s.local_running < s.config.local_jobs;
    call.race = race;
    call.place = Place::Remote;
    if member {
        call.racer = Racer::Running;
        s.local_running += 1;
    }
    s.calls[k] = call;
    submit_next(s, k, now, effects);
    if member {
        effects.push(Effect::StartLocal { rid });
    }
    // R3.5 criterion 10: only where the option is on is a Goal split, and
    // then the Race of a Hard_Goal.
    if s.config.partitioning && hard {
        effects.push(Effect::Split { rid });
    }
}

/// The Races whose deadline has passed end, and their open Jobs are cancelled
/// (R2.2 criteria 12 and 13).
#[ensures((^s).goals == s.goals && (^s).verdicts == s.verdicts && (^s).phase == s.phase)]
fn close_races(s: &mut State, now: Time, effects: &mut Vec<Effect>) {
    let _old = snapshot! { *s };
    let mut k = 0;
    #[invariant(s.goals == _old.goals && s.verdicts == _old.verdicts && s.phase == _old.phase)]
    while k < s.calls.len() {
        if s.calls[k].place == Place::Remote && now >= s.calls[k].race.deadline {
            let before = s.calls.len();
            at_deadline(s, k, now, effects);
            // It stays for a certification that goes on.
            if s.calls.len() == before {
                k += 1;
            }
        } else {
            k += 1;
        }
    }
}

/// The certificate for a Result of a Race that has ended: for the log, and
/// for a conflict (R2.2 criterion 23).
#[requires(k@ < s.past@.len())]
#[ensures(result.state.goals == s.goals && result.state.verdicts == s.verdicts && result.state.calls == s.calls)]
#[ensures(result.effects@.len() == 0)]
fn certified_late(mut s: State, k: usize, label: Label, now: Time) -> Step<State, Effect> {
    let mut call = s.past.remove(k);
    let rid = call.rid;
    let leaves = certifies_leaves(&call);
    call.cert = None;
    call.race = label_awaiting(call.race, label, now, leaves);
    if leaves_something(&call) {
        s.past.push(call);
    }
    let mut log = Vec::new();
    log.push(LogEntry::Late { call: rid, label });
    Step { state: s, effects: Vec::new(), action: TlaAction::Certificate, log }
}

/// One step of the Front_End machine.
///
/// - A finished Session accepts nothing more.
/// - No step removes a Goal or changes a recorded Verdict (R1.5 criterion 8).
#[ensures(s.phase == Phase::Finished
    ==> result.state == s && result.effects@.len() == 0
        && result.action == TlaAction::Discard)]
#[ensures(forall<g> member(s.goals@, g) ==> member(result.state.goals@, g))]
#[ensures(forall<w> crate::verdict::recorded(s.verdicts.entries@, w)
    ==> crate::verdict::recorded(result.state.verdicts.entries@, w))]
pub fn step(mut s: State, i: Input) -> Step<State, Effect> {
    match s.phase {
        Phase::Finished => return discard(s),
        Phase::Idle => {
            return match i {
                Input::SessionStart { cluster, now } => {
                    s.phase = Phase::Running;
                    s.cluster = cluster;
                    s.heard = now;
                    s.beat = now;
                    done(s, Vec::new(), TlaAction::SessionStart)
                }
                _ => discard(s),
            };
        }
        Phase::Running => {}
    }
    let mut effects = Vec::new();
    match i {
        Input::SessionStart { .. } => discard(s),
        Input::GoalAnnounced { goal, .. } => match position(&s.goals, goal) {
            Ok(_) => discard(s),
            Err(k) => {
                s.goals = insert_goal(s.goals, k, goal);
                done(s, effects, TlaAction::GoalAnnounced)
            }
        },
        Input::ProverCall { rid, goal, prover, pass, micros, .. } => {
            // A call needs an announced Goal and a fresh identifier: not that of an
            // open call, nor of one that late Results can still name.
            let known = match position(&s.goals, goal) {
                Ok(_) => true,
                Err(_) => false,
            };
            let fresh = match (find_call(&s.calls, rid), find_call(&s.past, rid)) {
                (None, None) => true,
                _ => false,
            };
            if !known || !fresh {
                return discard(s);
            }
            // With `fast_remote` the project has no Local_Fast_Pass; and
            // that of an Escalated_Goal has ended, so nothing of the Goal
            // belongs to it any more.
            let pass = if s.config.fast_remote || holds(&s.routes.escalated, goal) { Pass::Later } else { pass };
            s.calls.push(Call {
                rid,
                goal,
                prover,
                pass,
                micros,
                place: Place::Printing,
                race: no_race(),
                answered: false,
                racer: Racer::Off,
                cert: None,
            });
            effects.push(Effect::Print { rid });
            done(s, effects, TlaAction::ProverCall)
        }
        Input::PrintFacts { now, rid, task_count } => {
            let k = match find_call(&s.calls, rid) {
                Some(k) => k,
                None => return discard(s),
            };
            if s.calls[k].place != Place::Printing {
                return discard(s);
            }
            if task_count != 1 {
                // print_local is undefined (R1.3 criterion 10): no Job.
                s.calls.remove(k);
                effects.push(Effect::Answer { rid, reply: Reply::Failed });
                return done(s, effects, TlaAction::PrintFacts);
            }
            let goal = s.calls[k].goal;
            if s.calls[k].pass == Pass::Fast && holds(&s.routes.cached, goal) {
                // The Result_Cache proved the Goal: no Local_Fast_Pass
                // (R1.2 criterion 4).
                s.calls.remove(k);
                effects.push(Effect::Answer { rid, reply: Reply::NoResult });
                return done(s, effects, TlaAction::PrintFacts);
            }
            let mut log = Vec::new();
            // Only an Escalated_Goal leaves this machine (R1.2).
            let escalated = match s.calls[k].pass {
                Pass::Fast => false,
                Pass::Later => {
                    let (settled, route, classified) = settle_route(s, goal);
                    s = settled;
                    match classified {
                        Some(entry) => log.push(entry),
                        None => {}
                    }
                    route == Route::Escalated
                }
            };
            let remote = s.cluster && escalated;
            if escalated && (s.cluster || s.fell_back) {
                s.deadlines = with_deadline(s.deadlines, goal, now, s.config.goal_limit);
                if overdue(&s.deadlines, goal, now) {
                    // The Goal has its answer: no run changes it.
                    s.calls.remove(k);
                    effects.push(Effect::Answer { rid, reply: reply_of(Outcome::Unresolved) });
                    return Step { state: s, effects, action: TlaAction::PrintFacts, log };
                }
            }
            // A call that the lost Cluster would have answered, under the
            // fallback `unresolved` (R1.6 criterion 6): it is not run.
            if s.config.fallback_unresolved && s.fell_back && escalated {
                s.calls.remove(k);
                effects.push(Effect::Answer { rid, reply: reply_of(Outcome::Unresolved) });
                return Step { state: s, effects, action: TlaAction::PrintFacts, log };
            }
            if remote {
                open_race(&mut s, k, now, &mut effects);
            } else {
                s.calls[k].place = Place::Queued;
                start_queued(&mut s, &mut effects);
            }
            Step { state: s, effects, action: TlaAction::PrintFacts, log }
        }
        Input::CacheHit { now, rid, evidence, remote } => {
            let k = match find_call(&s.calls, rid) {
                Some(k) => k,
                None => return discard(s),
            };
            if s.calls[k].place != Place::Printing {
                return discard(s);
            }
            // The entry is labelled as a Result received in this Session,
            // with the facts and the Lock_File of this Session (R7.1
            // criterion 6); a discarded entry is a miss (R7.5 criterion 6).
            // An entry with a Worker identity is the Result of a Job.
            let of_job = match remote {
                Some(_) => true,
                None => false,
            };
            let ctx = context(s.config.clone(), evidence, of_job);
            match decide(evidence, &ctx, remote) {
                Decision::Proved => {
                    let call = s.calls.remove(k);
                    s.verdicts = record_verdict(s.verdicts, call.goal, Label::ProvedStandalone);
                    s.routes = cached(s.routes, call.goal, Label::ProvedStandalone);
                    effects.push(Effect::Answer { rid, reply: Reply::Valid });
                    let mut log = Vec::new();
                    log.push(LogEntry::Proved { call: rid });
                    Step { state: s, effects, action: TlaAction::CacheHit, log }
                }
                Decision::Lost(outcome) => {
                    // A stored proof that lacks a proof label needs its
                    // certificate, like a fresh one (R7.5 criterion 6).
                    let call = s.calls.remove(k);
                    s.routes = cached(s.routes, call.goal, Label::NonProof(outcome));
                    let mut log = Vec::new();
                    if call.pass == Pass::Later {
                        let (settled, _, classified) = settle_route(s, call.goal);
                        s = settled;
                        match classified {
                            Some(entry) => log.push(entry),
                            None => {}
                        }
                    }
                    answer_or_certify(&mut s, call, outcome, now, true, &mut effects);
                    log.push(LogEntry::Lost { call: rid, outcome });
                    Step { state: s, effects, action: TlaAction::CacheHit, log }
                }
                Decision::Discarded(_) => discard(s),
            }
        }
        Input::LocalRun { now, rid, evidence } => {
            let k = match find_call(&s.calls, rid) {
                Some(k) => k,
                None => return discard(s),
            };
            let member = s.calls[k].place == Place::Remote && s.calls[k].racer == Racer::Running;
            if s.calls[k].place != Place::Local && !member {
                return discard(s);
            }
            if member {
                conclude_racer(s, k, evidence, now)
            } else {
                conclude_local(s, k, evidence, now)
            }
        }
        Input::RemoteResult {
            now, rid, seed, prover, evidence, signature_valid, registered, revoked, velocity, reference_micros,
            local_micros, imports_consistent,
        } => {
            let facts = |call: &Call| RemoteFacts {
                signature_valid,
                registered,
                revoked,
                // The Job as submitted: an open Job of the call, for the
                // call's prover (R1.3 criterion 6).
                submitted: prover == call.prover,
                // The local time limit that the call's reference limit and
                // the Worker's Calibration give (R1.4 criterion 6).
                limits_consistent: limits_match(call.micros, reference_micros, velocity, local_micros),
                imports_consistent,
            };
            match find_call(&s.calls, rid) {
                Some(k) => {
                    if s.calls[k].place == Place::Remote {
                        let facts = facts(&s.calls[k]);
                        if let Some(j) = open_job(&s.calls[k].race, seed) {
                            // Anyone on the path can send a Result that does
                            // not end its Job. The Job stays open for
                            // another one.
                            if !ends_job(facts) {
                                return discard(s);
                            }
                            return conclude_job(s, k, j, evidence, facts, now);
                        }
                    }
                }
                None => {}
            }
            // A Race that has ended (R2.2 criterion 18).
            match find_call(&s.past, rid) {
                Some(k) => {
                    let facts = facts(&s.past[k]);
                    match open_job(&s.past[k].race, seed) {
                        Some(j) if ends_job(facts) => conclude_late(s, k, j, evidence, facts, now),
                        _ => discard(s),
                    }
                }
                // Not a Job of this Session that can still have a Result:
                // replayed or invented.
                None => discard(s),
            }
        }
        Input::JobNotRun { now, rid, seed } => job_not_run(s, rid, seed, false, now),
        // The race goes on without the Job, so the Coordinator need not
        // keep it.
        Input::NoEligibleWorker { now, rid, seed } => job_not_run(s, rid, seed, true, now),
        Input::CancelCall { rid, .. } => {
            let k = match find_call(&s.calls, rid) {
                Some(k) => k,
                // Already answered.
                None => return discard(s),
            };
            let call = s.calls.remove(k);
            match call.place {
                Place::Local => {
                    effects.push(Effect::CancelLocal { rid });
                    release_local(&mut s, &mut effects);
                }
                Place::Remote => {
                    cancel_jobs(&call, &mut effects);
                    stop_racer(&mut s, call.racer, rid, &mut effects);
                }
                _ => {}
            }
            let mut call = call;
            match call.cert {
                Some(cert) => effects.push(Effect::CancelCertificate { rid, run: cert.run }),
                None => {}
            }
            call.cert = None;
            effects.push(Effect::Answer { rid, reply: Reply::NoResult });
            remember(&mut s, call, End::Settled);
            done(s, effects, TlaAction::CancelCall)
        }
        Input::ClusterJoined { now, connection, incarnation } => {
            if !s.cluster {
                return discard(s);
            }
            s.heard = now;
            rejoin(&mut s, Joined { connection, incarnation }, now, &mut effects);
            done(s, effects, TlaAction::ClusterJoined)
        }
        Input::ClusterLost { .. } => {
            if !s.cluster {
                return discard(s);
            }
            fall_back(&mut s, &mut effects);
            done(s, effects, TlaAction::ClusterLost)
        }
        Input::Proof { now, rid, run } => proofs_came(s, rid, run, now),
        Input::Partitions { now, rid, leaves, config, tree, driver, pipeline } => {
            let k = match find_call(&s.calls, rid) {
                Some(k) => k,
                None => return discard(s),
            };
            if s.calls[k].place != Place::Remote || !s.calls[k].race.hard || config >= s.config.portfolio {
                return discard(s);
            }
            // R2.2 criterion 21, R3.5 criteria 9 and 10: `partition_jobs`
            // adds nothing where partitioning is off and nothing for a
            // Solver_Configuration with another Driver or pipeline.
            let before = s.calls[k].race.jobs.len();
            let race =
                partition_jobs(s.calls[k].race.clone(), s.config.partitioning, tree, leaves, config, driver, pipeline);
            if race.jobs.len() == before {
                return discard(s);
            }
            s.calls[k].race = race;
            submit_next(&mut s, k, now, &mut effects);
            done(s, effects, TlaAction::PrintFacts)
        }
        Input::Certificate { now, rid, run, facts } => {
            match find_call(&s.calls, rid) {
                Some(k) => {
                    if certifies_run(&s.calls[k], run) {
                        if let Some(cert) = s.calls[k].cert {
                            let label = certificate_label(cert, facts, now);
                            return certified(s, k, label, now);
                        }
                    }
                }
                None => {}
            }
            match find_call(&s.past, rid) {
                Some(k) => {
                    if certifies_run(&s.past[k], run) {
                        if let Some(cert) = s.past[k].cert {
                            let label = certificate_label(cert, facts, now);
                            return certified_late(s, k, label, now);
                        }
                    }
                    discard(s)
                }
                None => discard(s),
            }
        }
        Input::ClusterHeard { now } => {
            if !s.cluster {
                return discard(s);
            }
            s.heard = now;
            done(s, effects, TlaAction::Heartbeat)
        }
        Input::Tick { now } => {
            let mut log = Vec::new();
            end_overdue(&mut s, now, &mut effects);
            end_certifications(&mut s, now, &mut effects, &mut log);
            if s.cluster {
                // A silent Coordinator is a lost Cluster (R1.6 criterion 4).
                let limit = s.config.silence_limit;
                if limit > 0 && now > s.heard && now - s.heard > limit {
                    effects.push(Effect::LeaveCluster);
                    fall_back(&mut s, &mut effects);
                    return Step { state: s, effects, action: TlaAction::ClusterLost, log };
                }
                if now >= s.beat && now - s.beat >= s.config.beat_period {
                    s.beat = now;
                    effects.push(Effect::Beat);
                }
            }
            close_races(&mut s, now, &mut effects);
            Step { state: s, effects, action: TlaAction::Tick, log }
        }
        Input::Why3findDone { .. } => {
            s.phase = Phase::Finished;
            done(s, effects, TlaAction::FinalWrite)
        }
    }
}

/// The Front_End machine.
pub struct FrontEnd;

impl Machine for FrontEnd {
    type Config = Config;
    type State = State;
    type Input = Input;
    type Effect = Effect;

    fn init(cfg: &Config) -> State {
        State {
            config: cfg.clone(),
            phase: Phase::Idle,
            joined: None,
            deadlines: Vec::new(),
            hard: Vec::new(),
            timeouts: Vec::new(),
            cluster: false,
            fell_back: false,
            goals: Vec::new(),
            routes: Routes { cached: Vec::new(), kept: Vec::new(), escalated: Vec::new() },
            calls: Vec::new(),
            past: Vec::new(),
            local_running: 0,
            verdicts: Verdicts { entries: Vec::new() },
            heard: 0,
            beat: 0,
        }
    }

    fn step(s: State, i: Input) -> Step<State, Effect> {
        step(s, i)
    }
}

/// The Verdict of `goal`, if it has one.
// A contract, even a trivial one, is what lets the loop invariant below be
// erased in a build without Creusot.
#[ensures(true)]
pub fn verdict_of(verdicts: &Verdicts, goal: GoalId) -> Option<Verdict> {
    let mut k = 0;
    #[invariant(k@ <= verdicts.entries@.len())]
    while k < verdicts.entries.len() {
        if verdicts.entries[k].goal == goal {
            return Some(verdicts.entries[k]);
        }
        k += 1;
    }
    None
}
