//! `arb_config_text`: project configurations, valid and invalid (Property
//! 5): the values that `validate_config` of dp-core decides on, texts of
//! `dp.toml`, and declared Solver_Configurations and Portfolios against a
//! Lock_File.

use dp_core::config::{Settings, MAX_PROOF_MEGABYTES, MAX_SEEDS};
use dp_formats::dptoml::{
    CertificationOptions, ClusterOptions, Fallback, FirstPass, InvalidAnswer, LocalOptions, PortfolioDeclaration,
    PortfolioOptions, ProjectConfig, RetentionOption, SharingOptions, SolverOption, TracingOptions,
};
use dp_formats::lockfile::LockFile;
use proptest::prelude::*;

/// A configuration that is valid, whatever else it sets: a Cluster with a
/// race of several seeds or a Portfolio, or none; certification on or off.
pub fn valid_settings() -> impl Strategy<Value = Settings> {
    (
        any::<bool>(),
        1u64..9,
        prop_oneof![3 => Just(1u64), 1 => 2u64..=MAX_SEEDS],
        prop_oneof![3 => Just(0u64), 1 => 1u64..=MAX_SEEDS],
        any::<bool>(),
        prop_oneof![1 => Just((0u64, 0u64)), 4 => (1u64..1_000_000).prop_flat_map(|beat| (2 * beat..4_000_000, Just(beat)))],
        (any::<bool>(), any::<bool>(), 1u64..=MAX_PROOF_MEGABYTES, any::<bool>(), 1u64..1_000_000),
        (any::<bool>(), 1u64..100_000),
        (any::<bool>(), 1u64..60_000_000),
    )
        .prop_map(
            |(cluster, local_jobs, seeds, portfolio, fast_remote, (silence_limit, beat_period), certification, trace, fast)| {
                let (certify, certify_all, proof_megabytes, check_limit_given, check_limit) = certification;
                // A Portfolio is not combined with the seeds option. It may
                // be there without a Cluster, where nothing uses it.
                let portfolio = if !cluster || seeds == 1 { portfolio } else { 0 };
                Settings {
                    cluster,
                    address_ok: true,
                    registry_given: true,
                    pool_given: true,
                    local_jobs,
                    seeds: if cluster { seeds } else { 1 },
                    portfolio,
                    fast_remote: fast_remote && cluster,
                    silence_limit,
                    beat_period,
                    certify,
                    checker_given: true,
                    certify_all: certify_all && certify,
                    proof_megabytes,
                    check_limit_given,
                    check_limit,
                    trace_bounded: trace.0,
                    trace_keep: trace.1,
                    fast_budget_given: fast.0,
                    fast_budget: fast.1,
                    // Within-goal sharing goes with a Cluster that has a
                    // Lemma_Pool; cross-goal sharing is not built.
                    within_goal_sharing: cluster && fast.1 % 2 == 0,
                    cross_goal_sharing: false,
                    // Partitioning goes with a Cluster and certification.
                    partitioning: cluster && certify && fast.1 % 3 == 0,
                }
            },
        )
}

/// The ways in which one option of a valid configuration is made wrong.
pub const BREAKS: usize = 19;

/// A valid configuration with one of its options changed; the change may
/// leave it valid (a broken address is no fault without the cluster
/// option). `validate_config` is to agree with the requirements on both.
pub fn broken_settings() -> impl Strategy<Value = Settings> {
    (valid_settings(), 0..BREAKS, any::<u64>()).prop_map(|(mut s, kind, n)| {
        match kind {
            0 => s.address_ok = false,
            1 => s.registry_given = false,
            2 => s.local_jobs = 0,
            3 => s.seeds = 0,
            4 => s.seeds = MAX_SEEDS + 1 + n % 100,
            5 => (s.cluster, s.seeds) = (false, 2 + n % 8),
            6 => s.portfolio = MAX_SEEDS + 1 + n % 100,
            7 => (s.portfolio, s.seeds) = (2, 2),
            8 => (s.cluster, s.fast_remote) = (false, true),
            // One heartbeat does not fit twice into the silence limit.
            9 => (s.silence_limit, s.beat_period) = (1 + n % 1_000, (1 + n % 1_000) / 2 + 1),
            10 => (s.silence_limit, s.beat_period) = (1 + n % 1_000, 0),
            11 => s.checker_given = false,
            12 => (s.certify, s.certify_all) = (false, true),
            13 => s.proof_megabytes = if n % 2 == 0 { 0 } else { MAX_PROOF_MEGABYTES + 1 + n % 100 },
            14 => (s.fast_budget_given, s.fast_budget) = (true, 0),
            15 => (s.cross_goal_sharing, s.within_goal_sharing) = (true, n % 2 == 0),
            16 => (s.within_goal_sharing, s.pool_given) = (true, false),
            17 => {
                s.partitioning = true;
                if n % 2 == 0 {
                    (s.certify, s.certify_all) = (false, false)
                } else {
                    (s.cluster, s.seeds, s.fast_remote, s.within_goal_sharing) = (false, 1, false, false)
                }
            }
            _ => {
                if n % 2 == 0 {
                    (s.check_limit_given, s.check_limit) = (true, 0)
                } else {
                    (s.trace_bounded, s.trace_keep) = (true, 0)
                }
            }
        }
        s
    })
}

/// Valid configurations and configurations with one option changed.
pub fn settings() -> impl Strategy<Value = Settings> {
    prop_oneof![1 => valid_settings(), 3 => broken_settings()]
}

fn name() -> impl Strategy<Value = String> {
    "[a-z][a-z0-9-]{0,8}"
}

/// Text of any kind: a plain name, or one with the characters that a TOML
/// string has to escape.
fn any_text() -> impl Strategy<Value = String> {
    prop_oneof![
        3 => "[a-z][a-z0-9-]{0,8}",
        1 => proptest::collection::vec(prop_oneof![
            Just('"'), Just('\\'), Just('\n'), Just('\r'), Just('\t'), Just('\0'), Just('\u{7f}'), Just('\u{85}'), Just('#'),
            Just('='), Just('['), Just('é'), any::<char>(),
        ], 0..6).prop_map(|chars| chars.into_iter().collect::<String>()),
    ]
}

/// A time that `dp.toml` takes: between zero and a day, in thousandths of
/// a second or any such number.
fn seconds() -> impl Strategy<Value = f64> {
    prop_oneof![(0u64..86_400_000).prop_map(|millis| millis as f64 / 1000.0), 0.0f64..=86_400.0, Just(1e-7)]
}

/// The contents of a `dp.toml` file that the format accepts. Every option
/// is there or absent.
pub fn project_config() -> impl Strategy<Value = ProjectConfig> {
    let opt_bool = || prop::option::of(any::<bool>());
    let cluster = (
        (
            prop::option::of((name(), 1u16..=u16::MAX).prop_map(|(host, port)| format!("tcp://{host}:{port}"))),
            prop::option::of((name(), 1u16..=u16::MAX).prop_map(|(host, port)| format!("{host}:{port}"))),
        ),
        prop::option::of(name()),
        prop::option::of("[0-9a-f]{64}"),
        prop::option::of(0u64..100),
        prop::option::of(seconds()),
        (prop::option::of(seconds()), prop::option::of(seconds())),
        (prop::option::of(seconds()), prop::option::of(seconds())),
        prop::option::of(prop_oneof![Just(Fallback::Local), Just(Fallback::Unresolved)]),
    )
        .prop_map(|((address, pool), registry, operator_key, portfolio_seeds, job_margin_seconds, (silence_seconds, beat_seconds), (connect_seconds, goal_seconds), fallback)| {
            ClusterOptions {
                address,
                registry,
                operator_key,
                pool,
                portfolio_seeds,
                job_margin_seconds,
                silence_seconds,
                beat_seconds,
                connect_seconds,
                goal_seconds,
                fallback,
            }
        });
    let tracing = (
        prop::option::of(name()),
        prop::option::of(prop_oneof![Just(RetentionOption::Bounded), Just(RetentionOption::Complete)]),
        prop::option::of(0u64..100_000),
    )
        .prop_map(|(file, retention, keep)| TracingOptions { file, retention, keep });
    let limits = (prop::option::of(seconds()), prop::option::of(seconds()), prop::option::of(seconds()));
    let producers = prop::option::of(proptest::collection::vec(any_text(), 0..3));
    let certification = (opt_bool(), opt_bool(), limits, prop::option::of(0u64..10_000), producers).prop_map(
        |(enabled, certify_all, (check_seconds, proof_deadline, label_deadline), proof_megabytes, proof_producers)| CertificationOptions {
            enabled,
            certify_all,
            check_seconds,
            proof_deadline_seconds: proof_deadline,
            label_deadline_seconds: label_deadline,
            proof_megabytes,
            proof_producers,
        },
    );
    let solver = proptest::collection::vec(
        (
            (any_text(), any_text(), any_text()),
            prop::option::of(prop_oneof![0u64..1000, Just(i64::MAX as u64)]),
            proptest::collection::vec(any_text(), 0..4),
            prop::option::of(any_text()),
            proptest::collection::vec(any_text(), 0..4),
        )
            .prop_map(|((name, prover, version), seed, options, driver, pipeline)| SolverOption {
                name,
                prover,
                version,
                seed,
                options,
                driver,
                pipeline,
            })
            // On the heap: the trees of these strategies are large.
            .boxed(),
        0..4,
    );
    let portfolios = proptest::collection::vec(
        (any_text(), proptest::collection::vec(any_text(), 0..4))
            .prop_map(|(name, solvers)| PortfolioDeclaration { name, solvers }),
        0..3,
    );
    let portfolio = (
        prop::option::of(any_text()),
        prop::option::of(prop_oneof![Just(FirstPass::Local), Just(FirstPass::Cluster)]),
        opt_bool(),
        prop::option::of(prop_oneof![Just(InvalidAnswer::Continue), Just(InvalidAnswer::Stop)]),
        (prop::option::of(0u64..5), prop::option::of(0u64..9), prop::option::of(seconds())),
    )
        .prop_map(|(selected, first_pass, local_member, invalid_answer, (hard, open, race))| PortfolioOptions {
            selected,
            first_pass,
            local_member,
            invalid_answer,
            hard_after_timeouts: hard,
            max_open_jobs: open,
            race_seconds: race,
        });
    let local = (prop::option::of(0u64..64), prop::option::of(seconds()))
        .prop_map(|(jobs, fast_pass_seconds)| LocalOptions { jobs, fast_pass_seconds });
    let sharing = (prop::option::weighted(0.3, prop::bool::weighted(0.2)), prop::option::weighted(0.3, prop::bool::weighted(0.2)))
        .prop_map(|(within_goal, cross_goal)| SharingOptions { within_goal, cross_goal });
    let partitioning = (prop::option::weighted(0.3, prop::bool::weighted(0.3)), prop::option::weighted(0.2, 0u64..16))
        .prop_map(|(enabled, depth)| dp_formats::dptoml::PartitioningOptions { enabled, depth });
    (cluster, local, tracing, certification, (solver, portfolios), portfolio, (sharing, partitioning)).prop_map(
        |(cluster, local, tracing, certification, (solver, portfolios), portfolio, (sharing, partitioning))| ProjectConfig {
            partitioning,
            cluster,
            local,
            tracing,
            certification,
            solver,
            portfolio,
            sharing,
            portfolios,
        },
    )
}

/// A text of `dp.toml` that the format must refuse, with a word that the
/// error message has to contain.
#[derive(Clone, Debug)]
pub struct Refused {
    pub text: String,
    pub names: String,
}

/// A valid text with one fault added: an option that the format does not
/// have, in a table of the format or as a table of its own; a value of the
/// wrong type; a time that is negative or longer than a day.
pub fn refused_text() -> impl Strategy<Value = Refused> {
    let tables = ["cluster", "local", "tracing", "certification", "portfolio", "sharing", "partitioning"];
    let fault = prop_oneof![
        (prop::sample::select(tables.to_vec()), name()).prop_map(|(table, key)| {
            let key = format!("x-{key}");
            (format!("[{table}]\n{key} = 1\n"), Some(table), key)
        }),
        name().prop_map(|key| {
            let key = format!("x-{key}");
            (format!("[{key}]\nvalue = 1\n"), None, key)
        }),
        Just(("[local]\njobs = \"four\"\n".to_string(), Some("local"), "jobs".to_string())),
        Just(("[cluster]\nportfolio_seeds = -1\n".to_string(), Some("cluster"), "portfolio_seeds".to_string())),
        Just(("[tracing]\nretention = \"some\"\n".to_string(), Some("tracing"), "retention".to_string())),
        // Values that an option does not have (R1.6 criterion 7, R2.2
        // criterion 17): the error names the rejected value.
        Just(("[cluster]\nfallback = \"remote\"\n".to_string(), Some("cluster"), "remote".to_string())),
        Just(("[portfolio]\ninvalid_answer = \"halt\"\n".to_string(), Some("portfolio"), "halt".to_string())),
        Just(("[local]\nfast_pass_seconds = -2.5\n".to_string(), Some("local"), "fast_pass_seconds".to_string())),
        Just(("[certification]\ncertify_all = \"maybe\"\n".to_string(), Some("certification"), "certify_all".to_string())),
        // Declarations without what they need, or with a wrong value.
        Just(("[[solver]]\nname = \"a\"\nprover = \"z3\"\n".to_string(), None, "version".to_string())),
        Just(("[[solver]]\nname = \"a\"\nversion = \"1\"\n".to_string(), None, "prover".to_string())),
        Just(("[[solver]]\nprover = \"z3\"\nversion = \"1\"\n".to_string(), None, "name".to_string())),
        Just(("[[solver]]\nname = \"a\"\nprover = \"z3\"\nversion = \"1\"\noptions = \"-v\"\n".to_string(), None, "options".to_string())),
        Just(("[[solver]]\nname = \"a\"\nprover = \"z3\"\nversion = \"1\"\nseed = -1\n".to_string(), None, "seed".to_string())),
        Just(("[[solver]]\nname = \"a\"\nprover = \"z3\"\nversion = \"1\"\npipelines = []\n".to_string(), None, "pipelines".to_string())),
        Just(("[[portfolios]]\nname = \"p\"\n".to_string(), None, "solvers".to_string())),
        Just(("[[portfolios]]\nsolvers = [\"a\"]\n".to_string(), None, "name".to_string())),
        Just(("[portfolio]\nuse = [\"p\"]\n".to_string(), Some("portfolio"), "use".to_string())),
        prop_oneof![Just("-0.5"), Just("86400.5"), Just("inf"), Just("nan")].prop_map(|time| {
            (format!("[cluster]\nbeat_seconds = {time}\n"), Some("cluster"), "beat_seconds".to_string())
        }),
    ];
    (project_config(), fault).prop_map(|(mut config, (text, table, names))| {
        // The fault brings its table; the valid part gives it up.
        match table {
            Some("cluster") => config.cluster = ClusterOptions::default(),
            Some("local") => config.local = LocalOptions::default(),
            Some("tracing") => config.tracing = TracingOptions::default(),
            Some("certification") => config.certification = CertificationOptions::default(),
            Some("portfolio") => config.portfolio = PortfolioOptions::default(),
            Some("sharing") => config.sharing = SharingOptions::default(),
            Some("partitioning") => config.partitioning = dp_formats::dptoml::PartitioningOptions::default(),
            _ => {}
        }
        // Tables of arrays come last in a TOML text, so the fault goes first.
        Refused { text: format!("{text}\n{}", config.print()), names }
    })
}

// ---- Declared Solver_Configurations and Portfolios (R2.1) -------------------

/// A Lock_File that lists some provers, two of them with two versions.
pub fn test_lock() -> LockFile {
    let mut text = String::new();
    for (prover, version) in [("z3", "5.3.2"), ("z3", "4.12.2"), ("cvc5", "1.4.1"), ("cvc5", "1.3.0"), ("alt-ergo", "2.6.4")] {
        text.push_str(&format!(
            "[[tool]]\nname = \"{prover}\"\nversion = \"{version}\"\nkind = \"unpatched-solver\"\nprover = \"{prover}\"\n\
             [[tool.platform]]\nplatform = \"x86_64-linux\"\nhash = \"sha256:{}\"\n",
            "ab".repeat(32)
        ));
    }
    // A pinned tool that is no prover.
    text.push_str("[[tool]]\nname = \"tlc\"\nversion = \"1.7.4\"\nkind = \"tla\"\n");
    LockFile::parse_lenient(&text).unwrap()
}

/// Everything of a Solver_Configuration but its name, from the provers of
/// `test_lock` and the names of the pinned Why3.
fn solver_run() -> impl Strategy<Value = SolverOption> {
    (
        prop::sample::select(vec![("z3", "5.3.2"), ("z3", "4.12.2"), ("cvc5", "1.4.1"), ("cvc5", "1.3.0"), ("alt-ergo", "2.6.4")]),
        prop::option::of(0u64..3),
        prop::sample::subsequence(vec!["-a", "b=1", "b=2"], 0..=3),
        prop::option::of(prop::sample::select(vec!["z3", "cvc5", "alt_ergo_26"])),
        prop::sample::subsequence(vec!["inline_trivial", "eliminate_epsilon", "simplify_formula"], 0..=3).prop_shuffle(),
    )
        .prop_map(|((prover, version), seed, options, driver, pipeline)| SolverOption {
            name: String::new(),
            prover: prover.into(),
            version: version.into(),
            seed,
            options: options.into_iter().map(String::from).collect(),
            driver: driver.map(String::from),
            pipeline: pipeline.into_iter().map(String::from).collect(),
        })
}

/// Declarations that R2.1 accepts: distinct names, distinct runs, and
/// Portfolios of one or more of them, in any order. The portfolio option
/// names one of the Portfolios, or is not set.
pub fn sound_declarations() -> impl Strategy<Value = ProjectConfig> {
    (proptest::collection::vec(solver_run(), 1..6), 0usize..4).prop_flat_map(|(runs, portfolios)| {
        let mut solver: Vec<SolverOption> = Vec::new();
        for run in runs {
            if !solver.iter().any(|s| SolverOption { name: String::new(), ..s.clone() } == run) {
                solver.push(SolverOption { name: format!("s{}", solver.len()), ..run });
            }
        }
        let names: Vec<String> = solver.iter().map(|s| s.name.clone()).collect();
        let count = names.len();
        let members = prop::sample::subsequence(names, 1..=count).prop_shuffle();
        (proptest::collection::vec(members, portfolios), prop::option::of(any::<prop::sample::Index>())).prop_map(
            move |(lists, chosen)| {
                let portfolios: Vec<PortfolioDeclaration> = lists
                    .into_iter()
                    .enumerate()
                    .map(|(k, solvers)| PortfolioDeclaration { name: format!("p{k}"), solvers })
                    .collect();
                let selected = chosen.filter(|_| !portfolios.is_empty()).map(|i| i.get(&portfolios).name.clone());
                ProjectConfig {
                    solver: solver.clone(),
                    portfolio: PortfolioOptions { selected, ..PortfolioOptions::default() },
                    portfolios,
                    ..ProjectConfig::default()
                }
            },
        )
    })
}

/// Declarations that R2.1 refuses, with what the error has to name.
#[derive(Clone, Debug)]
pub struct Unsound {
    pub config: ProjectConfig,
    pub what: &'static str,
    /// The entries that the error names.
    pub names: Vec<String>,
}

/// Sound declarations with one condition of R2.1 criteria 3 to 5 broken, in
/// each way that the criteria list.
pub fn unsound_declarations() -> impl Strategy<Value = Unsound> {
    (sound_declarations(), 0usize..UNSOUND, any::<prop::sample::Index>(), any::<prop::sample::Index>()).prop_map(
        |(mut config, kind, which, place)| {
            if config.portfolios.is_empty() {
                let solvers = vec![config.solver[0].name.clone()];
                config.portfolios.push(PortfolioDeclaration { name: "p0".into(), solvers });
            }
            let k = which.index(config.solver.len());
            let p = which.index(config.portfolios.len());
            let solver = config.solver[k].name.clone();
            let portfolio = config.portfolios[p].name.clone();
            let at = place.index(config.portfolios[p].solvers.len() + 1);
            let in_pipeline = place.index(config.solver[k].pipeline.len() + 1);
            let (what, names): (&'static str, Vec<String>) = match kind {
                0 => {
                    config.solver[k].version = "0.0".into();
                    ("a version that is not pinned", vec![solver, "0.0".into()])
                }
                1 => {
                    config.solver[k].prover = "cvc9".into();
                    ("a prover that is not pinned", vec![solver, "cvc9".into()])
                }
                2 => {
                    // A pinned tool, but no prover.
                    (config.solver[k].prover, config.solver[k].version) = ("tlc".into(), "1.7.4".into());
                    ("a tool that is no prover", vec![solver, "tlc".into()])
                }
                3 => {
                    config.solver[k].driver = Some("z4".into());
                    ("an unknown Driver", vec![solver, "z4".into()])
                }
                4 => {
                    config.solver[k].pipeline.insert(in_pipeline, "eliminate_everything".into());
                    ("an unknown step", vec![solver, "eliminate_everything".into()])
                }
                5 => {
                    let step = ["split_vc", "split_goal_full", "compute_in_goal"][k % 3];
                    config.solver[k].pipeline.insert(in_pipeline, step.into());
                    ("a splitting step", vec![solver, step.into()])
                }
                6 => {
                    // A transformation with arguments.
                    config.solver[k].pipeline.insert(in_pipeline, "apply".into());
                    ("a step with arguments", vec![solver, "apply".into()])
                }
                7 => {
                    let seed = Some(77);
                    let again = SolverOption { seed, ..config.solver[k].clone() };
                    config.solver.push(again);
                    ("two solvers of one name", vec![solver])
                }
                8 => {
                    let again = config.portfolios[p].clone();
                    config.portfolios.push(again);
                    ("two Portfolios of one name", vec![portfolio])
                }
                9 => {
                    config.portfolios[p].solvers.clear();
                    ("an empty Portfolio", vec![portfolio])
                }
                10 => {
                    config.portfolios[p].solvers.insert(at, "nobody".into());
                    ("an undeclared member", vec![portfolio, "nobody".into()])
                }
                11 => {
                    let member = config.portfolios[p].solvers[0].clone();
                    config.portfolios[p].solvers.insert(at, member.clone());
                    ("one member twice", vec![portfolio, member])
                }
                12 => {
                    // Another name for the run of a member.
                    let member = config.portfolios[p].solvers[0].clone();
                    let run = config.solver.iter().find(|s| s.name == member).unwrap().clone();
                    config.solver.push(SolverOption { name: "twin".into(), ..run });
                    config.portfolios[p].solvers.insert(at, "twin".into());
                    ("two equal members", vec![portfolio, member, "twin".into()])
                }
                _ => {
                    config.portfolio.selected = Some("no-such".into());
                    ("an option that names no Portfolio", vec!["no-such".into()])
                }
            };
            Unsound { config, what, names }
        },
    )
}

/// The ways of `unsound_declarations`.
pub const UNSOUND: usize = 14;
