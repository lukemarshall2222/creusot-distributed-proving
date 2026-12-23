// Feature: creusot-distributed-proving, Property 7: Races decide by their first proof label
// P-ID: P2.2.1, P2.2.2, P2.2.3, P2.2.4, P2.2.5, P2.2.8, P2.2.9, P2.2.10, P2.2.11, P2.2.12, P2.2.14, P2.2.15, P2.2.17, P2.2.19

//! The Race (R2.2) over generated sequences of events and over every order
//! of arrival: `race.rs` is driven as the Scheduler drives it, a record of
//! what happened is kept beside it, and the properties of the requirement
//! are checked on that record.
//!
//! The record holds what a reader of the log would know: which Jobs were
//! submitted when, what ended each, and which labels were assigned in which
//! order. The expected end is computed from it, in the words of the
//! criteria, and not with the functions under test.

use dp_core::{
    labels::Outcome,
    race::{
        classify_hard, end_race, form_race, next_submissions, on_certificate, on_deadline, on_job_end, on_restart, open_jobs,
        verdict, End, GoalFacts, HardnessRule, JobEnd, JobStatus, Policy, Race,
    },
    verdict::{conflict, Label},
};
use proptest::{prelude::*, test_runner::TestCaseError};

const OUTCOMES: [Outcome; 8] = [
    Outcome::StandaloneInvalid,
    Outcome::CheckedIncomplete,
    Outcome::Unchecked,
    Outcome::DependentInvalid,
    Outcome::Timeout,
    Outcome::Unknown,
    Outcome::Failed,
    Outcome::Unresolved,
];

fn is_proof(label: Label) -> bool {
    matches!(label, Label::ProvedStandalone | Label::Certified)
}

/// The most informative of some outcomes by the order of R7.2, unresolved
/// when there is none.
fn most_informative(outcomes: &[Outcome]) -> Outcome {
    OUTCOMES.into_iter().find(|o| outcomes.contains(o)).unwrap_or(Outcome::Unresolved)
}

/// What a solver's answer makes of a Job: the report, and the label that
/// certification gives later if it needs that.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Report {
    Failed,
    Labelled(Label),
    Certify(Label),
}

impl Report {
    fn end(self) -> JobEnd {
        match self {
            Report::Failed => JobEnd::Failed,
            Report::Labelled(label) => JobEnd::Labelled(label),
            Report::Certify(_) => JobEnd::NeedsCertificate,
        }
    }
}

fn report() -> impl Strategy<Value = Report> {
    prop_oneof![
        2 => Just(Report::Failed),
        2 => Just(Report::Labelled(Label::ProvedStandalone)),
        1 => Just(Report::Labelled(Label::NonProof(Outcome::StandaloneInvalid))),
        1 => Just(Report::Labelled(Label::NonProof(Outcome::DependentInvalid))),
        4 => prop::sample::select(vec![Outcome::Timeout, Outcome::Unknown, Outcome::Failed])
            .prop_map(|o| Report::Labelled(Label::NonProof(o))),
        4 => prop::sample::select(vec![
            Label::Certified, Label::NonProof(Outcome::CheckedIncomplete), Label::NonProof(Outcome::Unchecked),
        ]).prop_map(Report::Certify),
    ]
}

#[derive(Clone, Debug)]
enum Op {
    /// A report on one of the Jobs: an open one if there is one and the
    /// flag says so, otherwise any.
    Report(prop::sample::Index, bool, Report),
    /// The certification of one of the waiting Results ends.
    Certificate(prop::sample::Index),
    Advance(u64),
    /// The connection to the Proof_Server is lost, or is there again.
    Connected(bool),
    Restart,
    Fallback,
    GoalDeadline,
}

fn op() -> impl Strategy<Value = Op> {
    prop_oneof![
        16 => (any::<prop::sample::Index>(), prop::bool::weighted(0.9), report()).prop_map(|(i, open, r)| Op::Report(i, open, r)),
        8 => any::<prop::sample::Index>().prop_map(Op::Certificate),
        4 => (0u64..30).prop_map(Op::Advance),
        2 => any::<bool>().prop_map(Op::Connected),
        1 => Just(Op::Restart),
        1 => prop_oneof![1 => Just(Op::Fallback), 1 => Just(Op::GoalDeadline)],
    ]
}

#[derive(Clone, Copy, Debug)]
struct Options {
    hard: bool,
    portfolio: u64,
    derived: u64,
    limit: u64,
    max_open: usize,
    policy: Policy,
    fallen_back: bool,
}

fn options() -> impl Strategy<Value = Options> {
    (any::<bool>(), 1u64..6, 0u64..4, 1u64..120, 1usize..5, any::<bool>(), prop::bool::weighted(0.03)).prop_map(
        |(hard, portfolio, derived, limit, max_open, stop, fallen_back)| Options {
            hard,
            portfolio,
            derived,
            limit,
            max_open,
            policy: if stop { Policy::Stop } else { Policy::Continue },
            fallen_back,
        },
    )
}

/// What happened to a Job, as the log tells it.
#[derive(Clone, Debug, Default)]
struct JobLog {
    config: u64,
    /// The number of the step of its submission.
    submitted: Option<usize>,
    /// Counted as ended.
    ended: bool,
    /// Its Result waits for this label.
    awaiting: Option<Label>,
    outcome: Option<Label>,
}

/// Which way the Race ended, by the criterion.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Ended {
    Winner(usize, Label),
    AllEnded,
    Deadline,
    Stopped,
    Fallback,
    GoalDeadline,
}

struct Run {
    o: Options,
    race: Race,
    now: u64,
    connected: bool,
    step: usize,
    log: Vec<JobLog>,
    /// How it ended by the criteria, from the log alone.
    ended: Option<Ended>,
    /// The Verdict at the end.
    verdict: Option<Label>,
    /// Accepted Invalid answers, and proof labels, over the whole run.
    invalid: u64,
    proofs: u64,
    cancellations: u64,
    late: u64,
}

impl Run {
    fn new(o: Options) -> Result<Run, TestCaseError> {
        let start = 1_000;
        let race = form_race(o.hard, o.portfolio, o.derived, start, o.limit, o.fallen_back);
        let count = if o.hard { o.portfolio } else { o.derived };
        // P2.2.10: one Job per entry of the configuration list, in order.
        prop_assert_eq!(race.jobs.iter().map(|j| j.config).collect::<Vec<_>>(), (0..count).collect::<Vec<_>>());
        prop_assert!(race.jobs.iter().all(|j| j.status == JobStatus::Waiting));
        let log = (0..count).map(|config| JobLog { config, ..JobLog::default() }).collect();
        let mut run = Run {
            o, race, now: start, connected: true, step: 0, log, ended: None, verdict: None, invalid: 0, proofs: 0,
            cancellations: 0, late: 0,
        };
        if o.fallen_back {
            run.ended = Some(Ended::Fallback);
        }
        run.after(None)?;
        Ok(run)
    }

    fn deadline(&self) -> u64 {
        1_000 + self.o.limit
    }

    /// The outcomes of the ended Jobs that are no proof labels.
    fn outcomes(&self) -> Vec<Outcome> {
        self.log
            .iter()
            .filter_map(|j| match j.outcome {
                Some(Label::NonProof(o)) => Some(o),
                _ => None,
            })
            .collect()
    }

    /// After an event: the end that the criteria give, then the end that the
    /// Race has, then the submissions.
    fn after(&mut self, labelled: Option<(usize, Label)>) -> Result<(), TestCaseError> {
        if self.ended.is_none() {
            let waits = self.log.iter().any(|j| j.awaiting.is_some());
            self.ended = match labelled {
                // Criterion 8, before every other one (P2.2.15).
                Some((job, label)) if is_proof(label) => Some(Ended::Winner(job, label)),
                Some((_, Label::NonProof(Outcome::StandaloneInvalid))) if self.o.policy == Policy::Stop => Some(Ended::Stopped),
                // Criterion 10.
                _ if waits => None,
                _ if self.log.iter().all(|j| j.ended) => Some(Ended::AllEnded),
                _ if self.now >= self.deadline() => Some(Ended::Deadline),
                _ => None,
            };
            self.check_end()?;
        }
        // P2.2.8: a Race that has ended keeps its end and its Verdict.
        if self.verdict.is_some() && !matches!(self.ended, Some(Ended::GoalDeadline)) {
            prop_assert_eq!(verdict(&self.race), self.verdict);
        }
        self.submit()?;
        self.check_jobs()
    }

    fn check_end(&mut self) -> Result<(), TestCaseError> {
        let expected = match self.ended {
            None => {
                prop_assert_eq!(self.race.end, None, "ended too early");
                return Ok(());
            }
            // P2.2.2: the winner and its label.
            Some(Ended::Winner(job, label)) => End::Won { job, label },
            // P2.2.17: the most informative outcome of what ended by now.
            Some(Ended::AllEnded | Ended::Deadline | Ended::Stopped) => End::Lost(most_informative(&self.outcomes())),
            Some(Ended::Fallback) => End::Fallback,
            Some(Ended::GoalDeadline) => End::GoalDeadline,
        };
        prop_assert_eq!(self.race.end, Some(expected));
        self.verdict = verdict(&self.race);
        // P2.2.1: proof-labelled exactly when a winner ended the Race.
        prop_assert_eq!(self.verdict.is_some_and(is_proof), matches!(self.ended, Some(Ended::Winner(..))));
        prop_assert_eq!(self.verdict.is_none(), self.ended == Some(Ended::Fallback));
        // P2.2.5: nothing waits when criterion 11 or 13 ends a Race.
        if matches!(self.ended, Some(Ended::AllEnded | Ended::Deadline)) {
            prop_assert!(self.log.iter().all(|j| j.awaiting.is_none()));
        }
        Ok(())
    }

    fn submit(&mut self) -> Result<(), TestCaseError> {
        let open = self.open().len();
        // The Jobs that were not submitted, in Race order.
        let mut waiting: Vec<usize> = (0..self.log.len()).filter(|&k| self.log[k].submitted.is_none()).collect();
        waiting.sort_by_key(|&k| (self.log[k].config, k));
        let (race, jobs) = next_submissions(self.race.clone(), self.now, self.o.max_open, self.connected);
        self.race = race;
        let may = self.ended.is_none() && self.connected && self.now < self.deadline();
        // P2.2.14, and P2.2.7's first half: exactly the first ones for which
        // there is room, and none when no Job may be submitted.
        let room = if may { self.o.max_open.saturating_sub(open) } else { 0 };
        waiting.truncate(room);
        prop_assert_eq!(&jobs, &waiting);
        for k in jobs {
            // P2.2.10: a later entry of the list is not submitted before an
            // earlier one was.
            let config = self.log[k].config;
            prop_assert!(config == 0 || self.log.iter().any(|j| j.config == config - 1 && j.submitted.is_some()));
            self.log[k].submitted = Some(self.step);
        }
        Ok(())
    }

    fn open(&self) -> Vec<usize> {
        (0..self.log.len()).filter(|&k| self.log[k].submitted.is_some() && !self.log[k].ended).collect()
    }

    fn check_jobs(&mut self) -> Result<(), TestCaseError> {
        prop_assert_eq!(self.race.jobs.len(), self.log.len());
        for (k, (job, log)) in self.race.jobs.iter().zip(&self.log).enumerate() {
            let expected = match log {
                JobLog { outcome: Some(label), .. } => JobStatus::Ended(*label),
                JobLog { awaiting: Some(_), .. } => JobStatus::Awaiting,
                JobLog { submitted: Some(_), .. } => JobStatus::Open,
                _ => JobStatus::Waiting,
            };
            prop_assert_eq!((job.config, job.status), (log.config, expected), "Job {}", k);
        }
        // P2.2.3: the bound, also with replacement Jobs.
        let open = self.open();
        prop_assert!(open.len() <= self.o.max_open);
        prop_assert_eq!(open_jobs(&self.race.jobs), open.len());
        // P2.2.10: at most one open Job of one Solver_Configuration.
        let mut configs: Vec<u64> = open.iter().map(|&k| self.log[k].config).collect();
        configs.dedup();
        prop_assert!((1..configs.len()).all(|i| !configs[..i].contains(&configs[i])) && configs.len() == open.len());
        self.step += 1;
        Ok(())
    }

    fn apply(&mut self, op: &Op) -> Result<(), TestCaseError> {
        match op {
            Op::Report(which, of_open, report) => {
                let open = self.open();
                let job = if *of_open && !open.is_empty() {
                    *which.get(&open)
                } else if !self.log.is_empty() {
                    which.index(self.log.len())
                } else {
                    return Ok(());
                };
                self.report(job, *report)
            }
            Op::Certificate(which) => {
                let waiting: Vec<usize> = (0..self.log.len()).filter(|&k| self.log[k].awaiting.is_some()).collect();
                if waiting.is_empty() {
                    return Ok(());
                }
                self.certificate(*which.get(&waiting))
            }
            Op::Advance(by) => {
                self.now += by;
                let open = !self.open().is_empty();
                let due = self.now >= self.deadline() && self.cancellations == 0;
                let (race, cancel) = on_deadline(self.race.clone(), self.now);
                self.race = race;
                // P2.2.7's second half: one cancellation, if a Job is open
                // when the deadline passes.
                prop_assert_eq!(cancel, due && open);
                self.cancellations += u64::from(cancel);
                self.after(None)
            }
            Op::Connected(connected) => {
                self.connected = *connected;
                self.after(None)
            }
            Op::Restart => {
                self.race = on_restart(self.race.clone());
                if self.ended.is_none() {
                    // Criterion 25 and R1.6 criterion 9: one replacement for
                    // each open Job, which waits for its turn.
                    for k in self.open() {
                        self.log[k].ended = true;
                        self.log[k].outcome = Some(Label::NonProof(Outcome::Failed));
                        let config = self.log[k].config;
                        self.log.push(JobLog { config, ..JobLog::default() });
                    }
                }
                self.after(None)
            }
            Op::Fallback | Op::GoalDeadline => {
                let (why, ended) = match op {
                    Op::Fallback => (End::Fallback, Ended::Fallback),
                    _ => (End::GoalDeadline, Ended::GoalDeadline),
                };
                self.race = end_race(self.race.clone(), why);
                if self.ended.is_none() {
                    self.ended = Some(ended);
                    self.check_end()?;
                    if ended == Ended::GoalDeadline {
                        // R1.5 criterion 9: what is known at that step.
                        prop_assert_eq!(self.verdict, Some(Label::NonProof(most_informative(&self.outcomes()))));
                    }
                }
                self.after(None)
            }
        }
    }

    fn report(&mut self, job: usize, report: Report) -> Result<(), TestCaseError> {
        let was_open = self.open().contains(&job);
        let over = self.ended.is_some();
        let before = self.race.clone();
        self.race = on_job_end(self.race.clone(), job, report.end(), self.o.policy, self.now);
        if !was_open {
            // Of no open Job: late, sent twice or invented.
            prop_assert_eq!(&self.race, &before);
            return Ok(());
        }
        self.log[job].ended = true;
        let mut labelled = None;
        match report {
            Report::Failed => self.log[job].outcome = Some(Label::NonProof(Outcome::Failed)),
            Report::Labelled(label) => {
                self.log[job].outcome = Some(label);
                labelled = Some((job, label));
            }
            // P2.2.19: accepted after the end, it is unchecked at once, and
            // no certification is asked for.
            Report::Certify(_) if over => {
                self.log[job].outcome = Some(Label::NonProof(Outcome::Unchecked));
            }
            Report::Certify(label) => self.log[job].awaiting = Some(label),
        }
        if over && report != Report::Failed {
            self.late += 1;
            prop_assert!(matches!(self.race.jobs[job].status, JobStatus::Ended(_)), "a late Result gets its label at once");
        }
        self.count(labelled);
        self.after(labelled)
    }

    fn certificate(&mut self, job: usize) -> Result<(), TestCaseError> {
        let label = self.log[job].awaiting.take().unwrap();
        self.race = on_certificate(self.race.clone(), job, label, self.now);
        self.log[job].outcome = Some(label);
        let labelled = Some((job, label));
        self.count(labelled);
        // Criterion 23: after the end, the label is for the log only.
        self.after(labelled)
    }

    fn count(&mut self, labelled: Option<(usize, Label)>) {
        match labelled {
            Some((_, Label::NonProof(Outcome::StandaloneInvalid | Outcome::DependentInvalid))) => self.invalid += 1,
            Some((_, label)) if is_proof(label) => self.proofs += 1,
            _ => {}
        }
    }

    /// P2.2.9: the Goal's Verdict and the count of accepted Invalid answers,
    /// the late ones among them, decide the conflict.
    fn check_conflict(&self) -> Result<(), TestCaseError> {
        if let Some(label) = self.verdict {
            prop_assert_eq!(conflict(label, self.invalid), is_proof(label) && self.invalid > 0);
        }
        Ok(())
    }
}

fn play(o: Options, ops: &[Op]) -> Result<Run, TestCaseError> {
    let mut run = Run::new(o)?;
    for op in ops {
        run.apply(op)?;
    }
    run.check_conflict()?;
    Ok(run)
}

/// A Race with one report per Job, taken in the order of `order` as far as
/// the bound on open Jobs allows, and with each certification `delay`
/// reports after its Result.
fn arrive(o: Options, reports: &[Report], order: &[usize], delays: &[usize]) -> Result<Run, TestCaseError> {
    let mut run = Run::new(o)?;
    let mut left: Vec<usize> = order.to_vec();
    let mut certifying: Vec<(usize, usize)> = Vec::new();
    while !left.is_empty() || !certifying.is_empty() {
        for c in &mut certifying {
            c.1 = c.1.saturating_sub(1);
        }
        let due: Vec<usize> = certifying.iter().filter(|(_, d)| *d == 0 || left.is_empty()).map(|(j, _)| *j).collect();
        certifying.retain(|(j, _)| !due.contains(j));
        for job in due {
            run.certificate(job)?;
        }
        if run.ended.is_some() && run.open().is_empty() {
            // The rest was never submitted.
            break;
        }
        let Some(at) = left.iter().position(|j| run.open().contains(j)) else { continue };
        let job = left.remove(at);
        run.report(job, reports[job])?;
        if run.log[job].awaiting.is_some() {
            certifying.push((job, delays[job] + 1));
        }
    }
    Ok(run)
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_race", 1500))]

    /// The whole property: for any Race and any sequence of events, every
    /// step is as the criteria say (the checks of `Run`).
    #[test]
    fn property_7_first_proof_label_wins(o in options(), ops in proptest::collection::vec(op(), 0..60)) {
        play(o, &ops)?;
    }

    /// P2.2.4: under the policy `continue`, whether the Verdict is a proof
    /// label does not depend on the order of arrival, nor does a Verdict
    /// that is none.
    #[test]
    fn p2_2_4_the_order_of_arrival_does_not_decide(
        (reports, first, second) in proptest::collection::vec(report().prop_filter("no Job fails", |r| *r != Report::Failed), 1..7)
            .prop_flat_map(|reports| {
                let order: Vec<usize> = (0..reports.len()).collect();
                (Just(reports), Just(order.clone()).prop_shuffle(), Just(order).prop_shuffle())
            }),
        delays in proptest::collection::vec(0usize..5, 14),
        max_open in 1usize..8,
    ) {
        let o = Options {
            hard: true, portfolio: reports.len() as u64, derived: 0, limit: 100, max_open, policy: Policy::Continue, fallen_back: false,
        };
        let (a, b) = (arrive(o, &reports, &first, &delays[..7])?, arrive(o, &reports, &second, &delays[7..])?);
        let (a, b) = (a.verdict.unwrap(), b.verdict.unwrap());
        let proof = reports.iter().any(|r| matches!(r, Report::Labelled(l) | Report::Certify(l) if is_proof(*l)));
        prop_assert_eq!(is_proof(a), proof);
        prop_assert_eq!(is_proof(b), proof);
        if !proof {
            prop_assert_eq!(a, b);
        }
    }

    /// P2.2.12: under `stop` an accepted Invalid that is not lemma-dependent
    /// ends the Race, whatever still waits; a lemma-dependent one does not.
    #[test]
    fn p2_2_12_only_an_independent_invalid_stops(n in 2u64..6, waiting in any::<bool>(), dependent in any::<bool>()) {
        let race = form_race(true, n, 0, 0, 100, false);
        let (mut race, jobs) = next_submissions(race, 0, n as usize, true);
        prop_assert_eq!(jobs.len() as u64, n);
        if waiting {
            race = on_job_end(race, 0, JobEnd::NeedsCertificate, Policy::Stop, 1);
        }
        let outcome = if dependent { Outcome::DependentInvalid } else { Outcome::StandaloneInvalid };
        let invalid = JobEnd::Labelled(Label::NonProof(outcome));
        let stopped = on_job_end(race.clone(), 1, invalid, Policy::Stop, 1);
        // Number 0 is open or waits, so nothing else ends the Race.
        prop_assert_eq!(stopped.end.is_some(), !dependent);
        // Under `continue` neither does.
        prop_assert_eq!(on_job_end(race, 1, invalid, Policy::Continue, 1).end, None);
        // Criterion 23: the certification goes on, and gives no Verdict.
        if waiting && !dependent {
            let after = on_certificate(stopped.clone(), 0, Label::Certified, 2);
            prop_assert_eq!(verdict(&after), verdict(&stopped));
            prop_assert_eq!(after.jobs[0].status, JobStatus::Ended(Label::Certified));
        }
    }

    /// P2.2.15: a proof label wins at the step at which the deadline has
    /// passed, at which it is the last Job, or both.
    #[test]
    fn p2_2_15_a_proof_wins_ties(n in 1u64..5, late in 0u64..50, certified in any::<bool>()) {
        let race = form_race(false, 0, n, 0, 10, false);
        let (mut race, _) = next_submissions(race, 0, n as usize, true);
        for k in 1..n as usize {
            race = on_job_end(race, k, JobEnd::Failed, Policy::Stop, 5);
        }
        let now = 5 + late;
        let (race, label) = if certified {
            let race = on_job_end(race, 0, JobEnd::NeedsCertificate, Policy::Stop, 5);
            // It waits past the deadline (criterion 10).
            let (race, _) = on_deadline(race, now);
            prop_assert_eq!(race.end, None);
            (on_certificate(race, 0, Label::Certified, now), Label::Certified)
        } else {
            (on_job_end(race, 0, JobEnd::Labelled(Label::ProvedStandalone), Policy::Stop, now), Label::ProvedStandalone)
        };
        prop_assert_eq!(race.end, Some(End::Won { job: 0, label }));
    }

    /// P2.2.11: a Goal is classified exactly when portfolio racing is on and
    /// there is a cluster option, by the configured rule, and the same Goal
    /// is always the same.
    #[test]
    fn p2_2_11_classification(racing in any::<bool>(), cluster in any::<bool>(), at_least in 0u64..5, timeouts in 0u64..5) {
        let goal = GoalFacts { fast_timeouts: timeouts };
        for (rule, hard) in [(HardnessRule::EveryEscalated, true), (HardnessRule::FastTimeouts { at_least }, timeouts >= at_least)] {
            let class = classify_hard(racing, cluster, rule, goal);
            prop_assert_eq!(class, (racing && cluster).then_some(hard));
            prop_assert_eq!(class, classify_hard(racing, cluster, rule, goal));
        }
    }
}

/// The generated runs reach every way of ending, late Results, a Result
/// that waits past the end, conflicts and cancellations: without this the
/// property above could hold of Races in which nothing happens.
#[test]
fn the_generated_races_end_in_every_way() {
    use proptest::{strategy::ValueTree, test_runner::TestRunner};
    let mut runner = TestRunner::deterministic();
    let strategy = (options(), proptest::collection::vec(op(), 0..60));
    let mut seen = std::collections::BTreeMap::new();
    for _ in 0..3_000 {
        let (o, ops) = strategy.new_tree(&mut runner).unwrap().current();
        let run = play(o, &ops).unwrap();
        let mut note = |what: &str, holds: bool| *seen.entry(what.to_string()).or_insert(0) += usize::from(holds);
        for (what, kind) in [
            ("all ended", Ended::AllEnded), ("deadline", Ended::Deadline), ("stopped", Ended::Stopped),
            ("fallback", Ended::Fallback), ("goal deadline", Ended::GoalDeadline),
        ] {
            note(what, run.ended == Some(kind));
        }
        note("standalone winner", matches!(run.ended, Some(Ended::Winner(_, Label::ProvedStandalone))));
        note("certified winner", matches!(run.ended, Some(Ended::Winner(_, Label::Certified))));
        note("going on", run.ended.is_none());
        note("late", run.late > 0);
        note("replaced", run.log.len() as u64 > if o.hard { o.portfolio } else { o.derived });
        note("cancelled at the deadline", run.cancellations > 0);
        note("conflict", run.proofs > 0 && run.invalid > 0);
    }
    for (what, count) in &seen {
        assert!(*count >= 20, "{what}: {count} in {seen:?}");
    }
}

/// The largest clock readings do not overflow.
#[test]
fn a_deadline_past_the_end_of_the_clock_is_the_end_of_the_clock() {
    let race = form_race(true, 1, 0, u64::MAX - 1, 5, false);
    assert_eq!(race.deadline, u64::MAX);
    // One that is not past it is where the limit says.
    assert_eq!(form_race(true, 1, 0, u64::MAX / 2, 5, false).deadline, u64::MAX / 2 + 5);
    assert_eq!(next_submissions(race, u64::MAX - 1, 1, true).1, [0]);
}

// P-ID: P2.2.7
//
// A Race that waits for a certification at its deadline goes on, and submits
// nothing more.
#[test]
fn nothing_is_submitted_from_the_deadline_on() {
    let (race, first) = next_submissions(form_race(true, 2, 0, 0, 100, false), 0, 1, true);
    assert_eq!(first, [0]);
    let race = on_job_end(race, 0, JobEnd::NeedsCertificate, Policy::Continue, 50);
    for (now, submitted) in [(99, vec![1]), (100, vec![]), (101, vec![])] {
        let race = Race { jobs: race.jobs.clone(), end: race.end, ..race };
        let (race, cancel) = on_deadline(race, now);
        assert_eq!((race.end, cancel), (None, false), "at {now}");
        assert_eq!(next_submissions(race, now, 1, true).1, submitted, "at {now}");
    }
}

// ---- Partitions (R2.2 criterion 21; R3.5 criteria 7 to 10) -------------------
//
// P-ID: P3.5.5, P3.5.8, P3.5.10

use dp_core::{
    certification::Tree,
    race::{leaf_request, leaves_covered, on_leaf_set, partition_jobs, whole_request, RaceJob, MAX_LEAVES},
    verdict::Hash,
};

fn hash(n: u64) -> Hash {
    Hash { w0: n, w1: 0, w2: 0, w3: 0 }
}

/// The recorded tree of these tests: Driver hash 1, pipeline hash 2.
const TREE: Tree = Tree { driver: Hash { w0: 1, w1: 0, w2: 0, w3: 0 }, pipeline: Hash { w0: 2, w1: 0, w2: 0, w3: 0 } };

/// The `partitioning` option of a project configuration: not set, off, on.
/// The Front_End takes it as enabled only when it is on (R3.5 criterion 10).
fn option() -> impl Strategy<Value = Option<bool>> {
    prop_oneof![Just(None), Just(Some(false)), Just(Some(true))]
}

fn enabled(option: Option<bool>) -> bool {
    option == Some(true)
}

/// A Race of a Hard_Goal with `portfolio` Jobs for the whole Goal_Version,
/// formed at time 0 with the deadline 100, and the Jobs for the `leaves`
/// Partitions of the entries of `split`, each open.
fn partitioned(portfolio: u64, leaves: u64, split: &[u64]) -> Race {
    let mut race = form_race(true, portfolio, 0, 0, 100, false);
    for config in split {
        race = partition_jobs(race, true, TREE, leaves, *config, TREE.driver, TREE.pipeline);
    }
    next_submissions(race, 1, usize::MAX, true).0
}

/// What happens to a partitioned Race.
#[derive(Clone, Copy, Debug)]
enum Event {
    /// The Job with this number, counted among the open ones, ends.
    Ends(usize, Report),
    /// The certification of the first whole-Goal Job that awaits one ends.
    Whole(Label),
    /// A label for one Job for a Partition that awaits certification, as
    /// if its Result were certified alone.
    Single(usize, Label),
    /// The one certification of the leaf-Result set ends.
    LeafSet(Label),
}

fn label() -> impl Strategy<Value = Label> {
    prop_oneof![
        3 => Just(Label::Certified),
        1 => Just(Label::ProvedStandalone),
        1 => Just(Label::NonProof(Outcome::Unchecked)),
        1 => Just(Label::NonProof(Outcome::CheckedIncomplete)),
    ]
}

fn event() -> impl Strategy<Value = Event> {
    let report = prop_oneof![
        1 => Just(Report::Failed),
        2 => Just(Report::Labelled(Label::ProvedStandalone)),
        1 => Just(Report::Labelled(Label::Certified)),
        2 => Just(Report::Labelled(Label::NonProof(Outcome::Unknown))),
        4 => Just(Report::Certify(Label::Certified)),
    ];
    prop_oneof![
        8 => (0usize..16, report).prop_map(|(k, r)| Event::Ends(k, r)),
        1 => label().prop_map(Event::Whole),
        1 => (0usize..16, label()).prop_map(|(k, l)| Event::Single(k, l)),
        2 => label().prop_map(Event::LeafSet),
    ]
}

/// R5.1 criterion 10, in its own words: every Partition that the Race has
/// a Job for has a Job whose Result awaits certification.
fn complete(jobs: &[RaceJob]) -> bool {
    let partitions: Vec<u64> = jobs.iter().map(|j| j.partition).filter(|p| *p != 0).collect();
    !partitions.is_empty()
        && partitions.iter().all(|p| jobs.iter().any(|j| j.partition == *p && j.status == JobStatus::Awaiting))
}

/// The Jobs that the two do not have in the same state.
fn changed(before: &Race, after: &Race) -> Vec<usize> {
    (0..before.jobs.len()).filter(|k| before.jobs[*k] != after.jobs[*k]).collect()
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_race", 1500))]

    /// P3.5.10 and P3.5.8: Jobs for Partitions are made only where the
    /// option is on, only for a Solver_Configuration with the Driver hash
    /// and the Transformation_Pipeline hash of the recorded tree, once for
    /// each entry, and they are the leaves of the tree in its order.
    #[test]
    fn p3_5_10_jobs_for_partitions_only_where_the_option_is_on(
        option in option(),
        portfolio in 1u64..4,
        leaves in prop_oneof![6 => 2u64..9, 1 => 0u64..2, 1 => Just(MAX_LEAVES), 1 => Just(MAX_LEAVES + 1)],
        config in 0u64..4,
        (driver, pipeline) in (prop_oneof![4 => Just(1u64), 1 => Just(7u64)], prop_oneof![4 => Just(2u64), 1 => Just(7u64)]),
        ended in prop::bool::weighted(0.2),
    ) {
        let formed = form_race(true, portfolio, 0, 0, 100, false);
        let race = if ended { end_race(formed, End::Settled) } else { formed };
        let split = partition_jobs(race.clone(), enabled(option), TREE, leaves, config, hash(driver), hash(pipeline));
        let of_the_tree = driver == 1 && pipeline == 2;
        let splits = enabled(option) && of_the_tree && !ended && (2..=MAX_LEAVES).contains(&leaves);
        if !splits {
            // Not set, off, another Driver or pipeline, a Race that has
            // ended, or a tree without a split: nothing.
            prop_assert_eq!(&split, &race);
            return Ok(());
        }
        let n = race.jobs.len();
        prop_assert_eq!(split.jobs.len(), n + leaves as usize);
        prop_assert_eq!(&split.jobs[..n], &race.jobs[..]);
        for (k, job) in split.jobs[n..].iter().enumerate() {
            prop_assert_eq!(*job, RaceJob { config, partition: k as u64 + 1, status: JobStatus::Waiting });
        }
        prop_assert_eq!((split.hard, split.deadline, split.cancelled, split.end), (race.hard, race.deadline, race.cancelled, race.end));
        // Once for an entry of the configuration list.
        let again = partition_jobs(split.clone(), true, TREE, leaves, config, TREE.driver, TREE.pipeline);
        prop_assert_eq!(&again, &split);
        // The bound on open Jobs holds for them too (criterion 7).
        let (submitted, numbers) = next_submissions(split, 1, 2, true);
        prop_assert!(numbers.len() <= 2 && open_jobs(&submitted.jobs) <= 2);
    }

    /// P3.5.5, the Partition part of Property 7: in a Race that mixes Jobs
    /// for the whole Goal_Version and Jobs for Partitions, with labels in
    /// every order, no single Result for a Partition wins; a leaf-Result
    /// set wins exactly when it is complete and its one certificate gives
    /// the label certified, and then the Race ends with that label; and a
    /// whole-Goal_Version Result that gets a proof label first wins with
    /// its label.
    #[test]
    fn p3_5_5_partition_winners(
        portfolio in 1u64..3,
        leaves in 2u64..5,
        both in any::<bool>(),
        events in proptest::collection::vec(event(), 0..40),
    ) {
        let split: Vec<u64> = if both && portfolio > 1 { vec![0, 1] } else { vec![0] };
        let mut race = partitioned(portfolio, leaves, &split);
        prop_assert_eq!(race.jobs.len() as u64, portfolio + leaves * split.len() as u64);
        prop_assert!(race.jobs.iter().all(|j| j.status == JobStatus::Open));
        let now = 2;
        for event in events {
            let before = race.clone();
            let awaiting = |leaf: bool| -> Vec<usize> {
                let waits = |k: &usize| before.jobs[*k].status == JobStatus::Awaiting && (before.jobs[*k].partition != 0) == leaf;
                (0..before.jobs.len()).filter(waits).collect()
            };
            // The label that the event gives a whole-Goal_Version Job.
            let mut whole_proof: Option<(usize, Label)> = None;
            // The leaf-Result set was labelled, with this label, complete or not.
            let mut set: Option<(Label, bool)> = None;
            match event {
                Event::Ends(k, report) => {
                    let open: Vec<usize> = (0..before.jobs.len()).filter(|k| before.jobs[*k].status == JobStatus::Open).collect();
                    if open.is_empty() {
                        continue;
                    }
                    let job = open[k % open.len()];
                    race = on_job_end(race, job, report.end(), Policy::Continue, now);
                    prop_assert!(changed(&before, &race).iter().all(|k| *k == job));
                    let leaf = before.jobs[job].partition != 0;
                    // A Result that needs a certificate awaits it while the
                    // Race goes on, and is unchecked after its end (R2.2
                    // criterion 26).
                    let needs = if before.end.is_none() { JobStatus::Awaiting } else { JobStatus::Ended(Label::NonProof(Outcome::Unchecked)) };
                    let expected = match (report, leaf) {
                        (Report::Failed, _) => JobStatus::Ended(Label::NonProof(Outcome::Failed)),
                        // A Result for a Partition that reports a proof
                        // needs the certificate of its set, whatever label
                        // a whole Result would have got at once.
                        (Report::Labelled(label), true) if is_proof(label) => needs,
                        (Report::Labelled(label), _) => JobStatus::Ended(label),
                        (Report::Certify(_), _) => needs,
                    };
                    prop_assert_eq!(race.jobs[job].status, expected);
                    if let (Report::Labelled(label), false) = (report, leaf) {
                        whole_proof = is_proof(label).then_some((job, label));
                    }
                }
                Event::Whole(label) => {
                    prop_assert_eq!(whole_request(&before.jobs), awaiting(false).first().copied());
                    let Some(job) = whole_request(&before.jobs) else { continue };
                    race = on_certificate(race, job, label, now);
                    prop_assert!(changed(&before, &race).iter().all(|k| *k == job));
                    prop_assert_eq!(race.jobs[job].status, JobStatus::Ended(label));
                    whole_proof = is_proof(label).then_some((job, label));
                }
                Event::Single(k, label) => {
                    let leaf_jobs = awaiting(true);
                    if leaf_jobs.is_empty() {
                        continue;
                    }
                    let job = leaf_jobs[k % leaf_jobs.len()];
                    race = on_certificate(race, job, label, now);
                    // Alone it has no proof label.
                    let alone = if is_proof(label) { Label::NonProof(Outcome::Unchecked) } else { label };
                    prop_assert_eq!(race.jobs[job].status, JobStatus::Ended(alone));
                    prop_assert!(changed(&before, &race).iter().all(|k| *k == job));
                }
                Event::LeafSet(label) => {
                    let covered = complete(&before.jobs);
                    prop_assert_eq!(leaves_covered(&before.jobs), covered);
                    // The request for it names its first Job, and comes at
                    // the latest when the set is complete.
                    let first = awaiting(true).first().copied();
                    prop_assert_eq!(leaf_request(&before.jobs, true), first);
                    if covered {
                        prop_assert_eq!(leaf_request(&before.jobs, false), first);
                    }
                    race = on_leaf_set(race, label, now);
                    let of_the_set = match (covered, label) {
                        (true, Label::Certified) => Label::Certified,
                        (true, Label::NonProof(outcome)) => Label::NonProof(outcome),
                        _ => Label::NonProof(Outcome::Unchecked),
                    };
                    for k in 0..before.jobs.len() {
                        let was = before.jobs[k];
                        let expected = if was.partition != 0 && was.status == JobStatus::Awaiting {
                            JobStatus::Ended(of_the_set)
                        } else {
                            was.status
                        };
                        prop_assert_eq!(race.jobs[k].status, expected);
                    }
                    set = Some((label, covered));
                }
            }
            prop_assert_eq!(race.jobs.len(), before.jobs.len());
            // How the Race is after the event.
            match (before.end, race.end) {
                // An end stays.
                (Some(end), after) => prop_assert_eq!(after, Some(end)),
                (None, Some(End::Won { job, label })) => {
                    let winner = before.jobs[job];
                    if winner.partition == 0 {
                        // Criterion 8 of R2.2: the Result that got a proof
                        // label in this step.
                        prop_assert_eq!(whole_proof, Some((job, label)));
                    } else {
                        // R3.5 criterion 7: the certified, complete set,
                        // named by its first Job.
                        prop_assert_eq!(set, Some((Label::Certified, true)));
                        prop_assert_eq!(label, Label::Certified);
                        let first = (0..before.jobs.len()).find(|k| before.jobs[*k].partition != 0 && before.jobs[*k].status == JobStatus::Awaiting);
                        prop_assert_eq!(Some(job), first);
                        // One Result for every leaf of the tree is in it.
                        for leaf in 1..=leaves {
                            prop_assert!(race.jobs.iter().any(|j| j.partition == leaf && j.status == JobStatus::Ended(Label::Certified)));
                        }
                    }
                    prop_assert_eq!(verdict(&race), Some(label));
                }
                (None, after) => {
                    // No winner: neither a whole Result with a proof
                    // label, nor a certified complete set.
                    prop_assert_eq!(whole_proof, None);
                    prop_assert!(set != Some((Label::Certified, true)), "a certified leaf-Result set did not win");
                    let won = matches!(after, Some(End::Won { .. }));
                    prop_assert!(!won);
                }
            }
        }
    }
}

/// The cases of P3.5.5 by hand: one Result for a Partition alone, the
/// complete set, the set with a leaf missing, and a whole-Goal_Version
/// Result beside them.
#[test]
fn a_leaf_result_set_wins_only_complete_and_certified() {
    let ends = |race: Race, job: usize| on_job_end(race, job, JobEnd::Labelled(Label::ProvedStandalone), Policy::Continue, 2);
    // Job 0 is for the whole Goal_Version; Jobs 1 and 2 for the Partitions.
    let race = partitioned(1, 2, &[0]);
    assert_eq!(race.jobs.iter().map(|j| j.partition).collect::<Vec<_>>(), [0, 1, 2]);
    // One leaf Result, even one that would be proved-standalone as a whole
    // Result, wins nothing; nor does a certificate for it alone.
    let one = ends(race.clone(), 1);
    assert_eq!((one.end, one.jobs[1].status), (None, JobStatus::Awaiting));
    assert!(!leaves_covered(&one.jobs));
    assert_eq!((leaf_request(&one.jobs, false), leaf_request(&one.jobs, true)), (None, Some(1)));
    let alone = on_certificate(one.clone(), 1, Label::Certified, 2);
    assert_eq!((alone.end, alone.jobs[1].status), (None, JobStatus::Ended(Label::NonProof(Outcome::Unchecked))));
    // A certificate for the set that lacks a leaf certifies nothing.
    let lacking = on_leaf_set(one.clone(), Label::Certified, 2);
    assert_eq!((lacking.end, lacking.jobs[1].status), (None, JobStatus::Ended(Label::NonProof(Outcome::Unchecked))));
    // Both leaves: the set is complete, its certification is asked for,
    // and its certificate ends the Race with the label certified.
    let both = ends(one.clone(), 2);
    assert_eq!(both.end, None);
    assert!(leaves_covered(&both.jobs));
    assert_eq!(leaf_request(&both.jobs, false), Some(1));
    let won = on_leaf_set(both.clone(), Label::Certified, 2);
    assert_eq!(won.end, Some(End::Won { job: 1, label: Label::Certified }));
    assert_eq!(verdict(&won), Some(Label::Certified));
    // Any other label of the checker run is the label of every leaf Result.
    let incomplete = on_leaf_set(both.clone(), Label::NonProof(Outcome::CheckedIncomplete), 2);
    assert_eq!(incomplete.end, None);
    assert_eq!(incomplete.jobs[2].status, JobStatus::Ended(Label::NonProof(Outcome::CheckedIncomplete)));
    // The whole-Goal_Version Result can still win, with its own label,
    // before the set is certified.
    let whole = ends(both, 0);
    assert_eq!(whole.end, Some(End::Won { job: 0, label: Label::ProvedStandalone }));
    // A set that is certified after that changes nothing.
    assert_eq!(on_leaf_set(whole.clone(), Label::Certified, 3).end, whole.end);
}
