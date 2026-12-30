// Feature: creusot-distributed-proving, Property 35: The decision core is pure, deterministic and exercised
// P-ID: P7.3.1

//! Determinism of the decision core (R7.3 criteria 1 and 2): every
//! function of the decision-function registry, called on the same inputs,
//! gives the same outputs: twice in one thread, in several threads at
//! once, and in processes that are started one after the other, each with
//! its own hash seeds and its own layout of memory.
//!
//! For each function the test has a way to call it on inputs that are
//! made from a counter, and it compares a digest of the printed outputs
//! of a few hundred calls. The list of functions here must be the list of
//! `tools/purity-check/registry.toml`: a function that is registered and
//! not called here fails the test, so a new decision function comes with
//! its determinism check.

use std::{collections::BTreeMap, process::Command};

use dp_core::{
    admission, certification, compose_plan, provenance,
    cache_key::{self, Atom, LookupFields, ValidationFacts},
    calibration, config, coord, dedup,
    escalation::{self, FastRun},
    forward,
    fragment::{self, Command as ProofCommand, CommandKind},
    frontend,
    labels::{self, Outcome, ProverAnswer},
    machine::Machine,
    pool, race,
    trace::TlaAction,
    verdict::{self, CheckFacts, Context, Hash, Label, RemoteFacts, ResultFields, UnpatchedSolver, Verdict, Verdicts},
    worker,
};
use dp_testkit::gen;
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::TestRunner,
};

/// Numbers from a counter: the same in every process.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn flag(&mut self) -> bool {
        self.next() % 2 == 0
    }
    /// Mostly small numbers, so that fields agree often, and sometimes any.
    fn number(&mut self) -> u64 {
        match self.below(8) {
            0 => self.next(),
            1 => u64::MAX - self.below(3),
            _ => self.below(4),
        }
    }
    fn bytes(&mut self) -> Vec<u8> {
        (0..self.below(6)).map(|_| self.below(4) as u8 + b'a').collect()
    }
}

fn hash(r: &mut Rng) -> Hash {
    Hash { w0: r.below(3), w1: 0, w2: r.below(2), w3: 0 }
}

const ANSWERS: [ProverAnswer; 8] = [
    ProverAnswer::Valid,
    ProverAnswer::Invalid,
    ProverAnswer::Timeout,
    ProverAnswer::OutOfMemory,
    ProverAnswer::StepLimitExceeded,
    ProverAnswer::Unknown,
    ProverAnswer::Failure,
    ProverAnswer::HighFailure,
];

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

const ACTIONS: [TlaAction; 32] = [
    TlaAction::SessionStart,
    TlaAction::GoalAnnounced,
    TlaAction::ProverCall,
    TlaAction::PrintFacts,
    TlaAction::CacheHit,
    TlaAction::LocalExit,
    TlaAction::RemoteResult,
    TlaAction::JobNotRun,
    TlaAction::CancelCall,
    TlaAction::ClusterJoined,
    TlaAction::ClusterLost,
    TlaAction::Tick,
    TlaAction::FinalWrite,
    TlaAction::Proof,
    TlaAction::Certificate,
    TlaAction::FrontEndJoined,
    TlaAction::WorkerJoined,
    TlaAction::Submit,
    TlaAction::Assign,
    TlaAction::Forward,
    TlaAction::ForwardCancelled,
    TlaAction::Heartbeat,
    TlaAction::PeerLost,
    TlaAction::Operator,
    TlaAction::Registry,
    TlaAction::PoolStore,
    TlaAction::PoolRegister,
    TlaAction::PoolJobEnd,
    TlaAction::PoolSessionEnd,
    TlaAction::PoolRead,
    TlaAction::PoolRestart,
    TlaAction::Discard,
];

fn answer(r: &mut Rng) -> ProverAnswer {
    ANSWERS[r.below(8) as usize]
}

fn outcome(r: &mut Rng) -> Outcome {
    OUTCOMES[r.below(8) as usize]
}

fn label(r: &mut Rng) -> Label {
    match r.below(4) {
        0 => Label::ProvedStandalone,
        1 => Label::Certified,
        _ => Label::NonProof(outcome(r)),
    }
}

fn result(r: &mut Rng) -> ResultFields {
    ResultFields {
        answer: answer(r),
        task_hash: hash(r),
        partition: r.below(5) == 0,
        imports: r.below(5) / 4,
        imports_hash: hash(r),
        prover: r.below(3),
        version: r.below(2),
        binary_hash: hash(r),
    }
}

fn pins(r: &mut Rng) -> Vec<UnpatchedSolver> {
    (0..r.below(4)).map(|_| UnpatchedSolver { prover: r.below(3), version: r.below(2), binary_hash: hash(r) }).collect()
}

fn context(r: &mut Rng) -> Context {
    Context {
        certify_all: r.below(5) == 0,
        import_mark: r.below(5) == 0,
        local_task_hash: hash(r),
        task_count: r.below(3),
        empty_imports_hash: hash(r),
        local_binary_mismatch: r.below(5) == 0,
        unpatched: pins(r),
    }
}

fn remote(r: &mut Rng) -> RemoteFacts {
    let mostly = |r: &mut Rng| r.below(6) != 0;
    RemoteFacts {
        signature_valid: mostly(r),
        registered: mostly(r),
        revoked: !mostly(r),
        submitted: mostly(r),
        limits_consistent: mostly(r),
        imports_consistent: mostly(r),
    }
}

fn check_facts(r: &mut Rng) -> CheckFacts {
    let mostly = |r: &mut Rng| r.below(5) != 0;
    CheckFacts {
        produced: mostly(r),
        checker_pinned: mostly(r),
        signature_pinned: mostly(r),
        bound_to_local_print: mostly(r),
        accepted: mostly(r),
        complete: mostly(r),
        stored: mostly(r),
        options_listed: mostly(r),
        assumptions_asserted: mostly(r),
        in_fragment: mostly(r),
    }
}

fn cert_limits(r: &mut Rng) -> certification::Limits {
    certification::Limits { proof: r.below(4), check: r.below(4) }
}

/// Numbers below `n`, `len` at most.
fn numbers(r: &mut Rng, len: u64, n: u64) -> Vec<u64> {
    (0..r.below(len + 1)).map(|_| r.below(n)).collect()
}

/// Lemmas and hints with identifiers 0 to 7, some of them missing.
fn pool(r: &mut Rng) -> Vec<certification::Element> {
    (0..r.below(8))
        .map(|_| certification::Element {
            id: r.below(8),
            kind: if r.below(3) == 0 { certification::Kind::Hint } else { certification::Kind::Lemma },
            text: r.below(12),
            deps: numbers(r, 3, 5),
            used: numbers(r, 2, 8),
            names: numbers(r, 2, 6),
        })
        .collect()
}

fn assertions(r: &mut Rng) -> Vec<certification::Assertion> {
    (0..r.below(5)).map(|name| certification::Assertion { name, text: r.below(12) }).collect()
}

fn leaf_result(r: &mut Rng) -> certification::LeafResult {
    certification::LeafResult {
        result: r.below(9),
        accepted: r.number(),
        proof: r.below(4) != 0,
        driver: hash(r),
        pipeline: hash(r),
    }
}

fn leaves(r: &mut Rng) -> Vec<Option<certification::LeafResult>> {
    (0..1 + r.below(4)).map(|_| if r.below(4) == 0 { None } else { Some(leaf_result(r)) }).collect()
}

fn verdicts(r: &mut Rng) -> Verdicts {
    let mut goal = 0;
    Verdicts {
        entries: (0..r.below(5))
            .map(|_| {
                goal += 1 + r.below(3);
                Verdict { goal, label: label(r) }
            })
            .collect(),
    }
}

fn lookup(r: &mut Rng) -> LookupFields {
    LookupFields {
        goal_path: r.bytes(),
        task_hash: hash(r),
        driver: r.bytes(),
        pipeline: r.bytes(),
        prover: r.bytes(),
        version: r.bytes(),
        seed: if r.flag() { Some(r.number()) } else { None },
        micros: r.number(),
        import_mark: r.flag(),
        options: (0..r.below(3)).map(|_| r.bytes()).collect(),
        checkers: (0..r.below(3)).map(|_| r.bytes()).collect(),
    }
}

fn atoms(r: &mut Rng) -> Vec<Atom> {
    (0..r.below(4)).map(|_| if r.flag() { Atom::Bytes(r.bytes()) } else { Atom::Num(r.below(3)) }).collect()
}

fn workers(r: &mut Rng) -> Vec<coord::Worker> {
    (0..r.below(5))
        .map(|peer| coord::Worker {
            peer,
            id: peer,
            offers: (0..r.below(3))
                .map(|_| coord::Offer {
                    prover: r.below(3),
                    binary: gen::session_events::h(r.below(3)),
                    velocity: if r.below(5) == 0 { None } else { Some(r.number()) },
                })
                .collect(),
            busy: if r.below(3) == 0 { Some(job(r)) } else { None },
            stopping: Vec::new(),
            heard: r.number(),
            seen: seen(r),
        })
        .collect()
}

fn entries(r: &mut Rng) -> Vec<coord::Entry> {
    (0..r.below(6)).map(|worker| coord::Entry { worker, drained: r.below(4) == 0, revoked: r.below(5) == 0 }).collect()
}

fn job(r: &mut Rng) -> coord::Job {
    coord::Job {
        id: r.number(),
        front_end: r.below(3),
        prover: r.below(3),
        listed: (0..r.below(3)).map(gen::session_events::h).collect(),
        micros: r.number(),
        failed: (0..r.below(3)).map(|worker| coord::Attempt { worker, reason: coord::Failure::NotRun }).collect(),
        reported: r.flag(),
    }
}

fn coordinator(r: &mut Rng) -> coord::State {
    coord::State {
        registry: entries(r),
        workers: workers(r),
        queue: (0..r.below(4)).map(|_| job(r)).collect(),
        serial: r.below(5),
        ..coord::Coordinator::init(&coordinator_config())
    }
}

fn coordinator_config() -> coord::Config {
    coord::Config { silence_limit: 100, front_end_silence: 100, beat_period: 20, retries: 2, serial: 0, incarnation: 1, registry: Vec::new() }
}

fn seen(r: &mut Rng) -> dedup::Seen {
    let floor = r.below(4);
    let mut next = floor;
    let above = (0..r.below(5)).map(|_| { next += 1 + r.below(2); next }).collect();
    dedup::Seen { floor, above }
}

fn fast_run(r: &mut Rng) -> FastRun {
    match r.below(6) {
        0 => FastRun::Running,
        1 => FastRun::Certifying,
        _ => FastRun::Ended(label(r)),
    }
}

/// Values of a generator of the test kit, from a fixed seed: the same in
/// every process.
fn generated<S: Strategy>(strategy: S, count: usize) -> Vec<S::Value> {
    let mut runner = TestRunner::deterministic();
    (0..count).map(|_| strategy.new_tree(&mut runner).expect("a value").current()).collect()
}

fn declarations(r: &mut Rng) -> (Vec<config::SolverFacts>, Vec<config::PortfolioFacts>) {
    let solvers = (0..r.below(4))
        .map(|k| config::SolverFacts {
            name: if r.below(6) == 0 { r.below(3) } else { k },
            prover: r.below(2),
            version: r.below(2),
            seed: if r.flag() { Some(r.below(2)) } else { None },
            options: r.below(2),
            driver: r.below(2),
            pipeline: r.below(2),
            listed: r.below(12) > 0,
            driver_provided: r.below(12) > 0,
            steps: match r.below(16) {
                0 => config::Steps::Unknown,
                1 => config::Steps::Splitting,
                _ => config::Steps::Provided,
            },
        })
        .collect();
    let portfolios = (0..r.below(3))
        .map(|k| config::PortfolioFacts {
            name: if r.below(6) == 0 { 0 } else { k },
            members: (0..r.below(4)).map(|_| r.below(4)).collect(),
        })
        .collect();
    (solvers, portfolios)
}

fn hardness_rule(r: &mut Rng) -> race::HardnessRule {
    if r.flag() { race::HardnessRule::EveryEscalated } else { race::HardnessRule::FastTimeouts { at_least: r.number() } }
}

fn some_label(r: &mut Rng) -> Label {
    match r.below(6) {
        0 => Label::ProvedStandalone,
        1 => Label::Certified,
        _ => Label::NonProof(outcome(r)),
    }
}

/// A Race of one to four Jobs in any states.
fn a_race(r: &mut Rng) -> race::Race {
    let jobs = (0..1 + r.below(4))
        .map(|_| race::RaceJob {
            // Every third Job is for one of three Partitions.
            partition: if r.below(3) == 0 { 1 + r.below(3) } else { 0 },
            config: r.below(3),
            status: match r.below(5) {
                0 => race::JobStatus::Waiting,
                1 | 2 => race::JobStatus::Open,
                3 => race::JobStatus::Awaiting,
                _ => race::JobStatus::Ended(some_label(r)),
            },
        })
        .collect();
    let end = match r.below(6) {
        0 => Some(race::End::Lost(outcome(r))),
        1 => Some(race::End::GoalDeadline),
        2 => Some(race::End::Won { job: 0, label: Label::Certified }),
        _ => None,
    };
    race::Race { hard: r.flag(), jobs, deadline: r.number(), cancelled: r.flag(), end }
}

fn frontend_config() -> frontend::Config {
    frontend::Config { partitioning: false,
        local_jobs: 2,
        seeds: 2, portfolio: 0, hardness: dp_core::race::HardnessRule::EveryEscalated, max_open: usize::MAX, race_limit: 0,
        fast_remote: false,
        certify: false,
        local_racer: false,
        job_margin: 10,
        goal_limit: 0,
        cert_limits: dp_core::certification::Limits { proof: 0, check: 0 },
        silence_limit: 0,
        beat_period: u64::MAX,
        certify_all: false,
        fallback_unresolved: false,
        stop_on_invalid: false,
        unpatched: vec![UnpatchedSolver { prover: 1, version: 1, binary_hash: gen::session_events::h(1) }],
        empty_imports_hash: gen::session_events::h(0),
        sharing: false,
    }
}

/// A Session on the Cluster with some calls in it, under either fallback
/// option.
fn session(r: &mut Rng) -> frontend::State {
    let config = frontend::Config { fallback_unresolved: r.flag(), ..frontend_config() };
    let places = [frontend::Place::Remote, frontend::Place::Remote, frontend::Place::Local, frontend::Place::Queued];
    let calls: Vec<frontend::Call> = (0..r.below(5))
        .map(|rid| {
            let place = places[r.below(4) as usize];
            let remote = place == frontend::Place::Remote;
            frontend::Call {
                rid,
                goal: r.below(4),
                prover: r.below(3),
                pass: frontend::Pass::Later,
                micros: r.number(),
                place,
                race: if remote {
                    a_race(r)
                } else {
                    race::Race { hard: false, jobs: Vec::new(), deadline: 0, cancelled: false, end: None }
                },
                answered: r.flag(),
                racer: match r.below(8) {
                    0 | 1 if remote => frontend::Racer::Running,
                    2 if remote => frontend::Racer::Awaiting,
                    3 if remote => frontend::Racer::Ended(outcome(r)),
                    _ => frontend::Racer::Off,
                },
                cert: match r.below(4) {
                    n @ (0 | 1) if remote => {
                        let start = r.below(30);
                        Some(frontend::Certification {
                            run: if n == 0 { frontend::Run::Job(0) } else { frontend::Run::Own },
                            by: certification::deadlines(start, cert_limits(r)),
                            proved: r.flag(),
                            entry: false,
                        })
                    }
                    _ => None,
                },
            }
        })
        .collect();
    let local_running = calls.iter().filter(|c| c.place == frontend::Place::Local || c.racer == frontend::Racer::Running).count() as u64;
    frontend::State {
        phase: frontend::Phase::Running,
        cluster: true,
        calls,
        local_running,
        ..frontend::FrontEnd::init(&config)
    }
}

/// The outputs of one function on its inputs, printed.
type Call = fn(&mut Rng) -> String;

/// How many calls of a function go into its digest.
const CALLS: u64 = 300;

/// Every function of the registry, by its path there.
const FUNCTIONS: [(&str, Call); 117] = [
    ("verdict::ends_job", |r| format!("{:?}", verdict::ends_job(remote(r)))),
    ("verdict::registry_in_use", |r| {
        let held: Vec<verdict::HeldRegistry> =
            (0..r.below(5)).map(|_| verdict::HeldRegistry { version: r.below(6), signed: r.flag() }).collect();
        format!("{:?}", verdict::registry_in_use(&held))
    }),
    ("verdict::accept_result", |r| format!("{:?}", verdict::accept_result(result(r), &context(r)))),
    ("verdict::accept_remote", |r| format!("{:?}", verdict::accept_remote(result(r), &context(r), remote(r)))),
    ("verdict::label", |r| format!("{:?}", verdict::label(result(r), &context(r)))),
    ("verdict::cache_label", |r| format!("{:?}", verdict::cache_label(result(r), &context(r)))),
    ("verdict::record_verdict", |r| format!("{:?}", verdict::record_verdict(verdicts(r), r.below(12), label(r)))),
    ("verdict::final_label", |r| {
        let recorded = if r.below(3) == 0 { Some(label(r)) } else { None };
        let outcomes: Vec<Outcome> = (0..r.below(5)).map(|_| outcome(r)).collect();
        format!("{:?}", verdict::final_label(recorded, &outcomes))
    }),
    ("verdict::decode_label", |r| {
        let names: [&[u8]; 6] = [b"proved-standalone", b"certified", b"unknown", b"", b"proved-standalonE", b"certified "];
        let name = names[r.below(6) as usize];
        format!("{:?}", verdict::decode_label(name, b"proved-standalone", b"certified"))
    }),
    ("verdict::conflict", |r| format!("{:?}", verdict::conflict(label(r), r.below(3)))),
    ("verdict::label_from_checker_output", |r| format!("{:?}", verdict::label_from_checker_output(check_facts(r), r.below(5), r.below(9)))),
    ("verdict::accept_partition", |r| {
        let facts = verdict::PartitionFacts {
            in_tree: r.below(4) != 0,
            driver: hash(r),
            pipeline: hash(r),
            tree_driver: hash(r),
            tree_pipeline: hash(r),
            task_hash: hash(r),
            local_task_hash: hash(r),
        };
        format!("{:?}", verdict::accept_partition(facts))
    }),
    ("verdict::label_of_leaf_set", |r| format!("{:?}", verdict::label_of_leaf_set(r.flag(), some_label(r)))),
    ("verdict::same_hash", |r| format!("{:?}", verdict::same_hash(hash(r), hash(r)))),
    ("certification::needs_cert", |r| format!("{:?}", certification::needs_cert(result(r), &context(r)))),
    ("certification::import_closure", |r| {
        format!("{:?}", certification::import_closure(&numbers(r, 3, 8), &pool(r)))
    }),
    ("certification::oblig", |r| {
        format!("{:?}", certification::oblig(&numbers(r, 3, 8), &pool(r), &numbers(r, 6, 12)))
    }),
    ("certification::extended_problem", |r| {
        let (local, assumed) = (assertions(r), assertions(r));
        format!("{:?}", certification::extended_problem(&local, &assumed, &numbers(r, 3, 8), &pool(r)))
    }),
    ("certification::lemma_problem", |r| {
        let (local, assumed) = (assertions(r), assertions(r));
        format!("{:?}", certification::lemma_problem(&local, &assumed, &pool(r), r.below(8)))
    }),
    ("certification::leaf_select", |r| {
        let tree = certification::Tree { driver: hash(r), pipeline: hash(r) };
        format!("{:?}", certification::leaf_select(tree, leaves(r), r.below(5) as usize, leaf_result(r)))
    }),
    ("certification::cert_start", |r| {
        let race = if r.flag() { Some(r.number()) } else { None };
        format!("{:?}", certification::cert_start(r.number(), race))
    }),
    ("certification::leaves_start", |r| format!("{:?}", certification::leaves_start(&leaves(r), r.number()))),
    ("certification::deadlines", |r| {
        let limits = certification::Limits { proof: r.number(), check: r.number() };
        format!("{:?}", certification::deadlines(r.number(), limits))
    }),
    ("certification::may_certify", |r| {
        let by = certification::deadlines(r.below(5), cert_limits(r));
        format!("{:?}", certification::may_certify(r.flag(), r.flag(), by, r.below(12)))
    }),
    ("certification::missed", |r| {
        let by = certification::deadlines(r.below(5), cert_limits(r));
        format!("{:?}", certification::missed(by, r.flag(), r.below(12)))
    }),
    ("labels::classify", |r| format!("{:?}", labels::classify(answer(r), r.flag()))),
    ("labels::most_informative", |r| {
        let outcomes: Vec<Outcome> = (0..r.below(6)).map(|_| outcome(r)).collect();
        format!("{:?}", labels::most_informative(&outcomes))
    }),
    ("labels::rank_u8", |r| format!("{:?}", outcome(r).rank_u8())),
    ("cache_key::encode_key", |r| format!("{:?}", cache_key::encode_key(&lookup(r)))),
    ("cache_key::may_need_certification", |r| {
        let (mark, listed) = (r.flag(), r.flag());
        format!("{:?}", cache_key::may_need_certification(mark, listed))
    }),
    ("cache_key::lookup_ok", |r| {
        let stored = atoms(r);
        let wanted = if r.flag() { stored.clone() } else { atoms(r) };
        format!("{:?}", cache_key::lookup_ok(&stored, &wanted))
    }),
    ("cache_key::validate_entry", |r| {
        let micros = r.number();
        let velocity = 1 + r.below(3) * 500_000;
        let facts = ValidationFacts {
            prover: r.below(3),
            version: r.below(2),
            binary_hash: hash(r),
            velocity,
            local_micros: if r.below(4) == 0 { r.number() } else { calibration::scale(micros, velocity) },
            micros,
            imports: r.below(5) / 4,
            imports_hash: hash(r),
            recomputed_imports_hash: hash(r),
            local: r.flag(),
        };
        format!("{:?}", cache_key::validate_entry(&facts, &pins(r)))
    }),
    ("config::validate_config", |r| {
        // The settings of the test kit's generator, chosen by the counter.
        thread_local! {
            static SETTINGS: Vec<config::Settings> = generated(gen::config_text::settings(), 64);
        }
        let which = r.below(64) as usize;
        SETTINGS.with(|settings| format!("{:?}", config::validate_config(&settings[which])))
    }),
    ("config::validate_solvers", |r| {
        let (solvers, portfolios) = declarations(r);
        format!("{:?}", config::validate_solvers(&solvers, &portfolios))
    }),
    ("config::select_portfolio", |r| {
        let (_, portfolios) = declarations(r);
        format!("{:?}", config::select_portfolio(&portfolios, r.below(4)))
    }),
    ("race::best", |r| format!("{:?}", race::best(&a_race(r).jobs))),
    ("race::classify_hard", |r| {
        let rule = hardness_rule(r);
        format!("{:?}", race::classify_hard(r.flag(), r.flag(), rule, race::GoalFacts { fast_timeouts: r.number() }))
    }),
    ("race::form_race", |r| {
        format!("{:?}", race::form_race(r.flag(), r.below(5), r.below(5), r.number(), r.number(), r.below(5) == 0))
    }),
    ("race::next_submissions", |r| {
        let race = a_race(r);
        format!("{:?}", race::next_submissions(race, r.number(), r.below(5) as usize, r.below(5) > 0))
    }),
    ("race::on_job_end", |r| {
        let race = a_race(r);
        let what = match r.below(4) {
            0 => race::JobEnd::Failed,
            1 => race::JobEnd::NeedsCertificate,
            _ => race::JobEnd::Labelled(some_label(r)),
        };
        let policy = if r.flag() { race::Policy::Stop } else { race::Policy::Continue };
        let job = r.below(race.jobs.len() as u64) as usize;
        format!("{:?}", race::on_job_end(race, job, what, policy, r.number()))
    }),
    ("race::on_certificate", |r| {
        let race = a_race(r);
        let (job, label) = (r.below(race.jobs.len() as u64) as usize, some_label(r));
        format!("{:?}", race::on_certificate(race, job, label, r.number()))
    }),
    ("race::on_deadline", |r| {
        let race = a_race(r);
        format!("{:?}", race::on_deadline(race, r.number()))
    }),
    ("race::on_restart", |r| format!("{:?}", race::on_restart(a_race(r)))),
    ("race::end_race", |r| {
        let race = a_race(r);
        format!("{:?}", race::end_race(race, if r.flag() { race::End::Fallback } else { race::End::GoalDeadline }))
    }),
    ("race::partition_jobs", |r| {
        let race = a_race(r);
        let tree = certification::Tree { driver: hash(r), pipeline: hash(r) };
        // Mostly the Driver and the pipeline of the tree.
        let (driver, pipeline) = if r.below(4) == 0 { (hash(r), hash(r)) } else { (tree.driver, tree.pipeline) };
        format!("{:?}", race::partition_jobs(race, r.below(4) != 0, tree, r.below(6), r.below(3), driver, pipeline))
    }),
    ("race::leaves_covered", |r| format!("{:?}", race::leaves_covered(&a_race(r).jobs))),
    ("race::whole_request", |r| format!("{:?}", race::whole_request(&a_race(r).jobs))),
    ("race::leaf_request", |r| format!("{:?}", race::leaf_request(&a_race(r).jobs, r.flag()))),
    ("race::on_leaf_set", |r| {
        let race = a_race(r);
        format!("{:?}", race::on_leaf_set(race, some_label(r), r.number()))
    }),
    ("race::verdict", |r| format!("{:?}", race::verdict(&a_race(r)))),
    ("race::open_jobs", |r| format!("{:?}", race::open_jobs(&a_race(r).jobs))),
    ("calibration::scale", |r| {
        let (micros, velocity) = (r.number().wrapping_mul(r.next() | 1), r.number().wrapping_mul(r.next() | 1));
        format!("{:?}", calibration::scale(micros, velocity))
    }),
    ("calibration::calibration_ok", |r| {
        let velocity = if r.flag() { Some(r.below(3)) } else { None };
        format!("{:?}", calibration::calibration_ok(velocity))
    }),
    ("calibration::limits_match", |r| {
        let (micros, velocity) = (r.number(), r.below(3) * 500_000);
        let reference = if r.below(4) == 0 { r.number() } else { micros };
        let local = if r.below(4) == 0 { r.number() } else { calibration::scale(micros, velocity) };
        format!("{:?}", calibration::limits_match(micros, reference, velocity, local))
    }),
    ("coord::pick", |r| format!("{:?}", coord::pick(&workers(r), &entries(r), &job(r)))),
    ("coord::eligible", |r| {
        let registry = entries(r);
        let workers = workers(r);
        format!("{:?}", workers.iter().map(|w| coord::eligible(&registry, w)).collect::<Vec<_>>())
    }),
    ("coord::apply_operator", |r| {
        let mut state = coordinator(r);
        let operations =
            [coord::Operation::Register, coord::Operation::Drain, coord::Operation::Remove, coord::Operation::Revoke];
        let mut effects = Vec::new();
        let (authentic, serial, which) = (r.flag(), r.below(8), r.below(4) as usize);
        let taken = coord::apply_operator(
            &mut state, authentic, serial, operations[which], r.below(6), r.flag(), &mut effects,
        );
        format!("{taken}{state:?}{effects:?}")
    }),
    ("coord::status", |r| format!("{:?}", coord::status(&coordinator(r)))),
    ("dedup::was_seen", |r| format!("{:?}", dedup::was_seen(&seen(r), r.below(12)))),
    ("dedup::see", |r| format!("{:?}", dedup::see(seen(r), r.below(12)))),
    ("escalation::cache_excludes", |r| {
        let labels: Vec<Label> = (0..r.below(4)).map(|_| label(r)).collect();
        format!("{:?}", escalation::cache_excludes(&labels))
    }),
    ("escalation::escalate", |r| {
        let runs: Vec<FastRun> = (0..r.below(4)).map(|_| fast_run(r)).collect();
        format!("{:?}", escalation::escalate(r.below(5) == 0, &runs))
    }),
    ("coord::assign", |r| {
        let mut state = coordinator(r);
        let mut effects = Vec::new();
        coord::assign(&mut state, &mut effects);
        format!("{state:?}{effects:?}")
    }),
    ("coord::cancel", |r| {
        let mut state = coordinator(r);
        let mut effects = Vec::new();
        // Of a Job that is there, more often than not.
        let there: Vec<(u64, u64)> = state.queue.iter().chain(state.workers.iter().filter_map(|w| w.busy.as_ref())).map(|j| (j.front_end, j.id)).collect();
        let (peer, job) = there.first().copied().unwrap_or((r.below(3), r.number()));
        coord::cancel(&mut state, peer, job, &mut effects);
        format!("{state:?}{effects:?}")
    }),
    ("coord::on_heartbeat_timeout", |r| {
        let mut state = coordinator(r);
        let mut effects = Vec::new();
        if !state.workers.is_empty() {
            let k = r.below(state.workers.len() as u64) as usize;
            coord::on_heartbeat_timeout(&mut state, k, &mut effects);
        }
        format!("{state:?}{effects:?}")
    }),
    ("coord::on_failed", |r| {
        let mut state = coordinator(r);
        let mut effects = Vec::new();
        let reasons = [
            coord::Failure::NotRun, coord::Failure::HeartbeatTimeout, coord::Failure::Reconnected, coord::Failure::Revoked,
        ];
        coord::on_failed(&mut state, job(r), r.below(5), reasons[r.below(4) as usize], &mut effects);
        format!("{state:?}{effects:?}")
    }),
    ("coord::orphan_cancel", |r| {
        let workers = workers(r);
        let mut effects = Vec::new();
        if !workers.is_empty() {
            let k = r.below(workers.len() as u64) as usize;
            let running = match (r.below(3), &workers[k].busy) {
                (0, _) => None,
                (1, Some(busy)) => Some(busy.id),
                _ => Some(r.number()),
            };
            coord::orphan_cancel(&workers, k, running, &mut effects);
        }
        format!("{effects:?}")
    }),
    ("coord::drop_session", |r| {
        let mut state = coordinator(r);
        state.front_ends = (0..1 + r.below(3))
            .map(|peer| coord::FrontEnd { peer, heard: r.number(), seen: seen(r) })
            .collect();
        let mut effects = Vec::new();
        let k = r.below(state.front_ends.len() as u64) as usize;
        coord::drop_session(&mut state, k, &mut effects);
        format!("{state:?}{effects:?}")
    }),
    ("coord::local_limit", |r| format!("{:?}", coord::local_limit(&job(r), r.number()))),
    ("coord::step", |r| {
        // A run of the machine over inputs of the test kit's generator;
        // the state after each step and what the step returned.
        thread_local! {
            static INPUTS: Vec<coord::Input> = generated(gen::coordinator_ops::input(), 512);
        }
        let mut state = coord::Coordinator::init(&coordinator_config());
        let mut out = String::new();
        let start = r.below(480) as usize;
        INPUTS.with(|inputs| {
            for input in &inputs[start..start + 24] {
                let step = coord::step(state.clone(), input.clone());
                out.push_str(&format!("{:?}{:?}{:?}", step.state, step.effects, step.action));
                state = step.state;
            }
        });
        out
    }),
    ("frontend::decide", |r| {
        let evidence = frontend::Evidence {
            fields: result(r),
            local_task_hash: hash(r),
            task_count: r.below(3),
            binary_mismatch: r.below(5) == 0,
            unmarked: false,
        };
        let facts = if r.flag() { Some(remote(r)) } else { None };
        format!("{:?}", frontend::decide(evidence, &context(r), facts))
    }),
    ("frontend::step", |r| {
        thread_local! {
            static SESSIONS: Vec<Vec<frontend::Input>> = generated(gen::session_events::session(), 48);
        }
        let which = r.below(48) as usize;
        let mut state = frontend::FrontEnd::init(&frontend_config());
        let mut out = String::new();
        SESSIONS.with(|sessions| {
            for input in &sessions[which] {
                let step = frontend::step(state.clone(), input.clone());
                out.push_str(&format!("{:?}{:?}{:?}", step.state, step.effects, step.action));
                state = step.state;
            }
        });
        out
    }),
    ("frontend::fall_back", |r| {
        let mut state = session(r);
        let mut effects = Vec::new();
        frontend::fall_back(&mut state, &mut effects);
        format!("{state:?}{effects:?}")
    }),
    ("frontend::go_on", |r| {
        let mut state = session(r);
        let mut effects = Vec::new();
        if !state.calls.is_empty() {
            let k = r.below(state.calls.len() as u64) as usize;
            frontend::go_on(&mut state, k, r.number(), &mut effects);
        }
        format!("{state:?}{effects:?}")
    }),
    ("frontend::of_strategy", |r| {
        use frontend::StrategyStep::*;
        let step = [Fast, Parallel, ParallelLong, Replay][r.below(4) as usize];
        let budget = if r.flag() { Some(r.number()) } else { None };
        format!("{:?}", frontend::of_strategy(step, budget, r.number()))
    }),
    ("frontend::position", |r| {
        let mut goal = 0;
        let goals: Vec<u64> = (0..r.below(6))
            .map(|_| {
                goal += 1 + r.below(3);
                goal
            })
            .collect();
        format!("{:?}", frontend::position(&goals, r.below(14)))
    }),
    ("frontend::reply_of", |r| format!("{:?}", frontend::reply_of(outcome(r)))),
    ("frontend::verdict_of", |r| format!("{:?}", frontend::verdict_of(&verdicts(r), r.below(12)))),
    ("worker::on_assign", |r| {
        let mut state = worker_state(r);
        format!("{:?}{:?}", worker::on_assign(&mut state, r.below(3)), state)
    }),
    ("worker::on_cancel", |r| {
        let mut state = worker_state(r);
        format!("{:?}{:?}", worker::on_cancel(&mut state, r.below(3)), state)
    }),
    ("worker::on_exit", |r| {
        let mut state = worker_state(r);
        format!("{:?}{:?}", worker::on_exit(&mut state, r.below(3)), state)
    }),
    ("worker::on_export", |r| {
        let (mut exchange, case, held) = exchange_case(r);
        let out = worker::on_export(&mut exchange, r.below(6), r.below(4) != 0, &held, &case.target, &case.view, r.below(40));
        format!("{out:?}{exchange:?}")
    }),
    ("worker::on_pool_item", |r| {
        let (mut exchange, case, held) = exchange_case(r);
        let job = r.below(3);
        let out = worker::on_pool_item(&mut exchange, job, &case.lemma, &held, &case.target, &case.view, r.below(40));
        format!("{out:?}{exchange:?}")
    }),
    ("worker::pending_release", |r| {
        let (mut exchange, case, held) = exchange_case(r);
        let out = worker::pending_release(&mut exchange, &held, &case.target, &case.view, r.below(40));
        format!("{out:?}{exchange:?}")
    }),
    ("worker::step", |r| {
        let config = worker::Config { silence_limit: 100, beat_period: 20 };
        let mut state = worker::Worker::init(&config);
        let mut now = 0;
        let mut out = String::new();
        for _ in 0..24 {
            now += r.below(60);
            let job = r.below(3);
            let input = match r.below(8) {
                0 => worker::Input::Connected { now },
                1 => worker::Input::Assign { now, msg: now / 3, job },
                2 => worker::Input::Cancel { now, msg: now / 3, job },
                3 => worker::Input::Heartbeat { now, msg: now / 3 },
                4 => worker::Input::SolverExit { now, job },
                5 => worker::Input::StartFailed { now, job },
                6 => worker::Input::Disconnected { now },
                _ => worker::Input::Tick { now },
            };
            let step = worker::step(state, input);
            out.push_str(&format!("{:?}{:?}{:?}", step.state, step.effects, step.action));
            state = step.state;
        }
        out
    }),
    ("forward::forward_ok", |r| format!("{:?}", forward::forward_ok(&pool_registration(r), &pool_registration(r)))),
    ("forward::import_mark", |r| format!("{:?}", forward::import_mark(r.flag(), r.flag(), r.flag()))),
    ("forward::exchanges", |r| format!("{:?}", forward::exchanges(r.flag(), r.flag()))),
    ("pool::registered", |r| format!("{:?}", pool::registered(&pool_state(r).jobs, r.below(5)))),
    ("pool::quota", |r| format!("{:?}", pool::quota(&pool_state(r).items, r.below(2), r.below(2), r.below(4)))),
    ("pool::judge", |r| format!("{:?}", pool::judge(&pool_state(r), &pool_received(r)))),
    ("pool::insert", |r| {
        let mut state = pool_state(r);
        format!("{:?}{:?}", pool::insert(&mut state, &pool_received(r)), state)
    }),
    ("pool::delete_session", |r| {
        let mut state = pool_state(r);
        format!("{:?}{:?}", pool::delete_session(&mut state, r.below(3)), state)
    }),
    ("pool::restart", |r| {
        let config = pool::Config {
            max_items: r.below(4),
            max_lemma_bytes: r.number(),
            max_hint_bytes: r.number(),
            max_total_bytes: r.number(),
            max_jobs: r.below(4),
        };
        format!("{:?}", pool::restart(&config))
    }),
    ("pool::forwards", |r| format!("{:?}", pool::forwards(&pool_state(r), &pool_registration(r), r.below(8)))),
    ("pool::stored", |r| format!("{:?}", pool::stored(&pool_state(r), r.below(2), r.below(8)))),
    ("pool::register", |r| {
        let mut state = pool_state(r);
        format!("{:?}{:?}", pool::register(&mut state, pool_registration(r)), state)
    }),
    ("pool::job_end", |r| {
        let mut state = pool_state(r);
        format!("{:?}{:?}", pool::job_end(&mut state, r.below(5)), state)
    }),
    ("pool::step", |r| {
        let mut state = pool_state(r);
        let mut out = String::new();
        for _ in 0..12 {
            let step = pool::step(state, pool_input(r));
            out.push_str(&format!("{:?}{:?}{:?}{:?}", step.state, step.effects, step.action, step.log));
            state = step.state;
        }
        out
    }),
    ("trace::name", |r| ACTIONS[r.below(ACTIONS.len() as u64) as usize].name().to_string()),
    ("trace::spec", |r| ACTIONS[r.below(ACTIONS.len() as u64) as usize].spec().to_string()),
    ("fragment::fragment_ok", |r| {
        let commands: Vec<ProofCommand> = (0..r.below(8)).map(|_| proof_command(r)).collect();
        format!("{:?}", fragment::fragment_ok(proof_format(r), &commands))
    }),
    ("fragment::command_ok", |r| format!("{:?}", fragment::command_ok(proof_format(r), proof_command(r)))),
    ("compose_plan::compose_plan", |r| {
        let skeleton = |r: &mut Rng| compose_plan::Skeleton {
            parsed: r.below(8) != 0,
            format: fragment::Format::Cpc,
            commands: (0..r.below(3)).map(|_| ProofCommand { kind: CommandKind::Assume, rule_pinned: false, closed: true, nested: false }).collect(),
            open: numbers(r, 4, 12),
        };
        let target = skeleton(r);
        let proofs: Vec<compose_plan::LemmaProof> = (0..r.below(6))
            .map(|_| compose_plan::LemmaProof { lemma: r.below(8), negation: 12 + r.below(4), proof: skeleton(r) })
            .collect();
        let (local, assumed) = (assertions(r), assertions(r));
        let declared = numbers(r, 8, 6);
        format!(
            "{:?}",
            compose_plan::compose_plan(&target, &proofs, &numbers(r, 3, 8), &pool(r), &local, &assumed, &declared, r.below(4), r.below(6))
        )
    }),
    ("compose_plan::cover_plan", |r| {
        format!("{:?}", compose_plan::cover_plan(&numbers(r, 5, 6), &numbers(r, 5, 6)))
    }),
    ("provenance::same_name", |r| {
        let (a, b) = (name(r), name(r));
        format!("{:?}", provenance::same_name(a, b))
    }),
    ("provenance::holds", |r| {
        let names: Vec<provenance::Name> = (0..r.below(6)).map(|_| name(r)).collect();
        format!("{:?}", provenance::holds(&names, name(r)))
    }),
    ("provenance::prov_wf", |r| {
        let case = admission_case(r);
        format!("{:?}", case.lemma.prov.as_ref().map(provenance::prov_wf))
    }),
    ("provenance::default_deps", |r| {
        let list = |r: &mut Rng| -> Vec<provenance::Name> { (0..r.below(5)).map(|_| name(r)).collect() };
        let (declarations, assertions, partitions) = (list(r), list(r), list(r));
        format!("{:?}", provenance::default_deps(&declarations, &assertions, &partitions))
    }),
    ("admission::foreign", |r| {
        let case = admission_case(r);
        format!("{:?}", case.lemma.reading.as_ref().map(|reading| admission::foreign(reading, &case.target.vocabulary)))
    }),
    ("admission::is_ground_lemma", |r| {
        let case = admission_case(r);
        format!("{:?}", case.lemma.reading.as_ref().map(|reading| admission::is_ground_lemma(reading, &case.target.vocabulary)))
    }),
    ("admission::hygiene_ok", |r| {
        let case = admission_case(r);
        format!("{:?}", admission::hygiene_ok(case.lemma.size, case.target.limit, &case.lemma.reading, &case.target.vocabulary))
    }),
    ("admission::export_filter", |r| {
        let case = admission_case(r);
        format!("{:?}", case.lemma.reading.as_ref().map(|reading| admission::export_filter(r.below(4) == 0, reading, &case.target.vocabulary)))
    }),
    ("admission::admit", |r| {
        let case = admission_case(r);
        format!("{:?}", admission::admit(&case.lemma, &case.target, &case.admitted, &case.exports, &case.view))
    }),
    ("admission::own_exports", |r| {
        let resolved: Vec<admission::Lemma> = (0..r.below(5)).map(|_| admission_case(r).lemma).collect();
        format!("{:?}", admission::own_exports(&resolved, &numbers(r, 3, 4)))
    }),
    ("admission::readmit_with", |r| {
        let case = admission_case(r);
        let (resolved, imports) = resolved_imports(r, &case);
        format!("{:?}", admission::readmit_with(&imports, &resolved, &case.target, &case.exports, &case.view))
    }),
    ("admission::readmit", |r| {
        let case = admission_case(r);
        let (resolved, imports) = resolved_imports(r, &case);
        format!("{:?}", admission::readmit(&imports, &resolved, &case.target, &numbers(r, 3, 4), &case.view))
    }),
];

/// The Lemmas that a Front_End holds, the Lemma of the case among them,
/// and an import list: most of them, and sometimes an identifier of none.
fn resolved_imports(r: &mut Rng, case: &gen::provenance::Case) -> (Vec<admission::Lemma>, Vec<u64>) {
    let mut resolved: Vec<admission::Lemma> = (0..r.below(5)).map(|_| admission_case(r).lemma).collect();
    resolved.push(case.lemma.clone());
    let mut imports = Vec::new();
    for lemma in &resolved {
        if r.below(4) != 0 {
            imports.push(lemma.id);
        }
    }
    for _ in 0..r.below(2) {
        imports.push(r.below(5));
    }
    (resolved, imports)
}

/// A Canonical_Name as the shell numbers it.
fn name(r: &mut Rng) -> provenance::Name {
    let kind = match r.below(5) {
        0 => provenance::NameKind::Sort,
        1 => provenance::NameKind::Function,
        2 => provenance::NameKind::Hypothesis,
        3 => provenance::NameKind::Goal,
        _ => provenance::NameKind::Partition,
    };
    provenance::Name { kind, id: r.below(4) }
}

/// A case of `admit` of the test kit's generator, chosen by the counter:
/// admitted ones, ones with a few changes, and ones with anything.
fn admission_case(r: &mut Rng) -> gen::provenance::Case {
    thread_local! {
        static CASES: Vec<gen::provenance::Case> = generated(gen::provenance::arb_case(), 256);
    }
    let which = r.below(256) as usize;
    CASES.with(|cases| cases[which].clone())
}

/// An exchange state with a pending queue, a case of the Admission_Checker,
/// and what the shell read of the held Lemmas.
fn exchange_case(r: &mut Rng) -> (worker::Exchange, gen::provenance::Case, Vec<admission::Lemma>) {
    let case = admission_case(r);
    let held: Vec<admission::Lemma> = (0..r.below(4))
        .map(|k| {
            let mut lemma = admission_case(r).lemma;
            lemma.id = 100 + k;
            lemma.hashed = lemma.id;
            lemma
        })
        .collect();
    let exchange = worker::Exchange {
        job: r.below(2),
        import_mark: r.below(4) != 0,
        max_pending: r.below(5),
        max_age: 10 + r.below(20),
        delivered: case.admitted.clone(),
        exported: case.exports.clone(),
        pending: held.iter().map(|l| worker::Held { id: l.id, since: r.below(20) }).collect(),
    };
    (exchange, case, held)
}

fn pool_registration(r: &mut Rng) -> forward::Registration {
    forward::Registration {
        job: r.below(5),
        session: r.below(2),
        goal_version: r.below(2),
        base_task_hash: r.below(2),
        driver: r.below(2),
        pipeline: r.below(2),
        group: if r.flag() { Some(r.below(2)) } else { None },
        import_mark: r.below(4) != 0,
    }
}

fn pool_received(r: &mut Rng) -> pool::Received {
    pool::Received {
        id: r.below(8),
        kind: if r.flag() { pool::Kind::Lemma } else { pool::Kind::Hint },
        job: r.below(5),
        text_size: r.below(24),
        size: r.below(60),
        parsed: r.below(8) != 0,
        id_matches: r.below(8) != 0,
        content: r.below(4),
    }
}

fn pool_input(r: &mut Rng) -> pool::Input {
    match r.below(12) {
        0..=2 => pool::Input::Register(pool_registration(r)),
        3 => pool::Input::JobEnd { job: r.below(5) },
        4 => pool::Input::SessionEnd { session: r.below(2) },
        5 => pool::Input::SessionDrop { session: r.below(2) },
        6 => pool::Input::Read { session: r.below(2), id: r.below(8) },
        7 if r.below(4) == 0 => pool::Input::Restart,
        _ => pool::Input::Item(pool_received(r)),
    }
}

/// A Lemma_Pool that some inputs led to.
fn pool_state(r: &mut Rng) -> pool::State {
    let config = pool::Config { max_items: 3, max_lemma_bytes: 20, max_hint_bytes: 16, max_total_bytes: 150, max_jobs: 4 };
    let mut state = pool::restart(&config);
    for _ in 0..r.below(16) {
        state = pool::step(state, pool_input(r)).state;
    }
    state
}

fn worker_state(r: &mut Rng) -> worker::State {
    let mut state = worker::Worker::init(&worker::Config { silence_limit: 100, beat_period: 20 });
    state.connected = r.flag();
    state.running = if r.flag() { Some(r.below(3)) } else { None };
    state
}

fn proof_command(r: &mut Rng) -> ProofCommand {
    let kinds = [
        CommandKind::Assume,
        CommandKind::Step,
        CommandKind::AssumePush,
        CommandKind::StepPop,
        CommandKind::Other,
    ];
    ProofCommand { kind: kinds[r.below(5) as usize], rule_pinned: r.below(4) != 0, closed: r.below(4) != 0, nested: r.below(4) == 0 }
}

fn proof_format(_: &mut Rng) -> fragment::Format {
    fragment::Format::Cpc
}

/// FNV-1a: a digest that does not depend on the process.
fn fnv(text: &str, mut digest: u64) -> u64 {
    for byte in text.bytes() {
        digest = (digest ^ u64::from(byte)).wrapping_mul(0x0000_0100_0000_01b3);
    }
    digest
}

/// The digest of the outputs of every function, and for each the number
/// of different outputs that its calls gave.
fn digests() -> BTreeMap<&'static str, (u64, usize)> {
    FUNCTIONS
        .iter()
        .map(|(name, call)| {
            // The inputs of a function depend on its name and on nothing else.
            let mut rng = Rng(fnv(name, 0xcbf2_9ce4_8422_2325));
            let mut digest = 0xcbf2_9ce4_8422_2325;
            let mut different = std::collections::BTreeSet::new();
            for _ in 0..CALLS {
                let output = call(&mut rng);
                digest = fnv(&output, digest);
                digest = fnv("\n", digest);
                different.insert(fnv(&output, 0));
            }
            (*name, (digest, different.len()))
        })
        .collect()
}

const CHILD: &str = "DP_DETERMINISM_CHILD";

#[test]
fn every_function_gives_equal_outputs_in_every_thread_and_process() {
    let here = digests();
    if std::env::var_os(CHILD).is_some() {
        // A process that the test started: it says what it computed.
        for (name, (digest, _)) in &here {
            println!("digest {name} {digest:016x}");
        }
        return;
    }
    // The calls do something: no function gives one output for all inputs.
    for (name, (_, different)) in &here {
        assert!(*different >= 2, "{name}: every call gave the same output");
    }
    // Again in this thread, and in four threads at once.
    assert_eq!(digests(), here, "a second run in the same thread differs");
    let threads: Vec<_> = (0..4).map(|_| std::thread::spawn(digests)).collect();
    for thread in threads {
        assert_eq!(thread.join().unwrap(), here, "a thread computed other outputs");
    }
    // In other processes: each has its own seeds for the hash maps of the
    // standard library and its own addresses.
    let exe = std::env::current_exe().unwrap();
    for process in 0..4 {
        let out = Command::new(&exe)
            .args(["every_function_gives_equal_outputs_in_every_thread_and_process", "--exact", "--nocapture", "--test-threads=1"])
            .env(CHILD, "1")
            // Whatever the outputs may wrongly depend on, it differs.
            .env("TZ", ["UTC", "Asia/Tokyo", "America/Lima", "Europe/Paris"][process])
            .env("LANG", ["C", "de_DE.UTF-8", "ja_JP.UTF-8", "C.UTF-8"][process])
            .current_dir(std::env::temp_dir())
            .output()
            .unwrap();
        assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
        let text = String::from_utf8(out.stdout).unwrap();
        let there: BTreeMap<&str, u64> = text
            .lines()
            // The test harness writes its own words in front of the first line.
            .filter_map(|line| line.find("digest ").map(|at| &line[at + 7..]))
            .map(|line| {
                let (name, digest) = line.split_once(' ').unwrap();
                (name, u64::from_str_radix(digest, 16).unwrap())
            })
            .collect();
        assert_eq!(there.len(), FUNCTIONS.len(), "process {process}: {text}");
        for (name, (digest, _)) in &here {
            assert_eq!(there.get(name), Some(digest), "process {process}: {name} gave other outputs");
        }
    }
}

// R7.3 criterion 4, for this test: the functions called here are those of
// the decision-function registry, no more and no fewer.
#[test]
fn the_functions_checked_are_those_of_the_registry() {
    let registry = std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../../tools/purity-check/registry.toml")).unwrap();
    let registered: std::collections::BTreeSet<&str> = registry
        .lines()
        .filter_map(|line| line.strip_prefix("path = \""))
        .map(|rest| rest.trim_end_matches('"'))
        .collect();
    let checked: std::collections::BTreeSet<&str> = FUNCTIONS.iter().map(|(name, _)| *name).collect();
    assert_eq!(checked.len(), FUNCTIONS.len(), "a function is listed twice");
    let missing: Vec<_> = registered.difference(&checked).collect();
    let unknown: Vec<_> = checked.difference(&registered).collect();
    assert!(missing.is_empty(), "registered, and without a determinism check: {missing:?}");
    assert!(unknown.is_empty(), "checked here, and not in the registry: {unknown:?}");
}

// The check notices what it is for: a function whose output depends on
// the process (here: the address of a value, or a hash map's order) has
// another digest in another process.
#[test]
fn a_function_that_depends_on_the_process_would_be_noticed() {
    use std::collections::HashMap;
    let order = || -> String {
        let map: HashMap<u64, u64> = (0..64).map(|i| (i, i)).collect();
        format!("{:?}", map.keys().collect::<Vec<_>>())
    };
    if std::env::var_os(CHILD).is_some() {
        println!("order {:016x}", fnv(&order(), 0));
        return;
    }
    let exe = std::env::current_exe().unwrap();
    let mut seen = std::collections::BTreeSet::new();
    seen.insert(format!("{:016x}", fnv(&order(), 0)));
    for _ in 0..6 {
        let out = Command::new(&exe)
            .args(["a_function_that_depends_on_the_process_would_be_noticed", "--exact", "--nocapture"])
            .env(CHILD, "1")
            .output()
            .unwrap();
        let text = String::from_utf8(out.stdout).unwrap();
        seen.extend(text.lines().filter_map(|l| l.find("order ").map(|at| l[at + 6..].to_string())));
    }
    assert!(seen.len() >= 2, "seven processes iterate a hash map in one order: the processes do not differ in their hash seeds");
}
