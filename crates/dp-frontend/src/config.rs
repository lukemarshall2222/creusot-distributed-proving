//! The configuration of a Session (design decision D-13): for every option,
//! the environment variable if it is set, then `dp.toml` in the project
//! directory, then the default. The values are checked by dp-core's
//! `validate_config` before anything starts; an error names the option, its
//! source and its value.
//!
//! The defaults of the times and counts are working values, not proposals
//! for the open parameters (`<TBD-3>`, `<TBD-5>`, `<TBD-30>`, `<TBD-46>`).

use std::{path::Path, time::Duration};

use dp_core::fragment::Format;
use dp_core::race::HardnessRule;
use dp_core::config::{validate_config, ConfigError, Settings, MAX_SEEDS};
use dp_formats::{
    cluster::{from_hex, Configuration, Registry},
    dptoml::{cluster_address, cluster_option, ClusterSource, Fallback, FirstPass, InvalidAnswer, ProjectConfig, RetentionOption},
    lockfile::LockFile,
    why3names,
};
use dp_shell::{solver_config, trace::Retention};

use crate::session::{Cluster, Member, Producer};

/// The options of a Session that the configuration decides.
pub struct Options {
    pub jobs: usize,
    pub cluster: Option<Cluster>,
    pub job_margin: Duration,
    pub silence_limit: Duration,
    pub beat_period: Duration,
    /// How long a connection to the Coordinator may take (R1.1 criterion 5).
    pub connect_limit: Duration,
    /// The per-goal deadline (R1.5 criterion 9); zero: none.
    pub goal_limit: Duration,
    pub portfolio_seeds: u64,
    /// The members of the Portfolio that the portfolio option names, in
    /// Race order. Empty without the cluster option: nothing races then.
    pub portfolio: Vec<Member>,
    pub fast_remote: bool,
    pub local_racer: bool,
    /// The fallback option is `unresolved` (R1.6 criterion 6).
    pub fallback_unresolved: bool,
    /// The invalid-answer policy is `stop` (R2.2 criterion 16).
    pub stop_on_invalid: bool,
    /// The hardness rule (`<TBD-10>`), the largest number of open Jobs of a
    /// race (`<TBD-8>`) and its deadline (`<TBD-9>`; zero: it follows from
    /// the time limit of the call).
    pub hardness: HardnessRule,
    pub max_open: usize,
    pub race_limit: Duration,
    /// The Local_Fast_Pass time budget, when one is configured.
    pub fast_budget: Option<Duration>,
    /// The checker of certification, when certification is on.
    pub checker: Option<dp_cert::Checker>,
    pub certify_all: bool,
    /// The within-goal sharing option (R3.1).
    pub sharing: bool,
    /// The `partitioning` option (R3.5 criterion 10): when it is on, the
    /// most splits on a path of a Partition tree; `None`: off, the default.
    pub partitioning: Option<usize>,
    /// The time limit of one checker run, when the configuration sets one,
    /// and the largest certificate taken, in bytes.
    pub check_limit: Option<Duration>,
    pub proof_limit: usize,
    /// The proof-producer list (R5.1 criterion 11), the entries for CPC
    /// first; empty: no target proof is asked for.
    pub proof_producers: Vec<Producer>,
    /// The time from the start of a certification to its proof deadline, and
    /// from there to its certification deadline; zero: no such deadline.
    pub cert_limits: (Duration, Duration),
    pub trace: Option<(std::path::PathBuf, Retention)>,
    /// Records that the default trace keeps in memory.
    pub trace_keep: usize,
    /// What the Session says at its start although it goes on.
    pub warnings: Vec<String>,
}

/// An option's value with where it came from, for error messages.
struct Value<T> {
    value: T,
    /// `NAME (source) = text`, or the name alone for a default.
    shown: String,
}

/// Where the environment variables are read from: the process, or what a
/// test says. The answer is the value, nothing when the variable is not
/// set, or an error when its value is no text.
pub type Source<'a> = &'a dyn Fn(&str) -> Result<Option<String>, String>;

fn env_text(name: &str) -> Result<Option<String>, String> {
    match std::env::var(name) {
        Ok(text) => Ok(Some(text)),
        Err(std::env::VarError::NotPresent) => Ok(None),
        Err(std::env::VarError::NotUnicode(_)) => Err(format!("{name} is not text")),
    }
}

/// The value of an option: the environment, then the file, then the default.
fn pick<T: Copy + std::fmt::Display>(
    source: Source,
    option: &str,
    env: &str,
    parse: impl Fn(&str) -> Option<T>,
    file: Option<T>,
    default: T,
) -> Result<Value<T>, String> {
    if let Some(text) = source(env)? {
        let value = parse(&text).ok_or_else(|| format!("{option} ({env}) = {text:?}: not a valid value"))?;
        return Ok(Value { value, shown: format!("{option} ({env}) = {text}") });
    }
    Ok(match file {
        Some(value) => Value { value, shown: format!("{option} (dp.toml) = {value}") },
        None => Value { value: default, shown: format!("{option} (default) = {default}") },
    })
}

fn seconds(text: &str) -> Option<f64> {
    text.parse::<f64>().ok().filter(|s| s.is_finite() && (0.0..=86_400.0).contains(s))
}

/// The proof-producer list of its entries `prover:format`: each a cvc5
/// (R5.1 criterion 11) with the format `cpc`, none twice. The answer has
/// the order of the list.
pub fn producers(entries: &[String]) -> Result<Vec<Producer>, String> {
    let mut list: Vec<Producer> = Vec::new();
    for entry in entries {
        let parsed = entry.rsplit_once(':').and_then(|(prover, format)| {
            let format = match format {
                "cpc" => Format::Cpc,
                _ => return None,
            };
            let name = prover.split_once('@').map_or(prover, |(name, _)| name);
            (name == "cvc5" && !prover.ends_with('@')).then(|| Producer { prover: prover.to_string(), format })
        });
        match parsed {
            Some(producer) if !list.contains(&producer) => list.push(producer),
            Some(_) => return Err(format!("{entry:?} is there twice")),
            None => return Err(format!("{entry:?} is not a cvc5 with a proof format, as cvc5:cpc")),
        }
    }
    Ok(list)
}

/// Loads and validates the configuration of the Session in `dir`.
pub fn load(dir: &Path, cluster_flag: Option<&str>, lock: &LockFile) -> Result<Options, String> {
    load_with(&mut dp_shell::store::OsFiles, dir, &env_text, cluster_flag, lock)
}

/// `load`, with `dp.toml` and the registry from the file store `files`
/// and the environment variables from `source`. `cluster_flag` is the
/// value of the command-line flag `--cluster`, when it was given. `lock`
/// says which provers and versions a Solver_Configuration may name.
pub fn load_with(
    files: &mut dyn dp_shell::store::Files,
    dir: &Path,
    source: Source,
    cluster_flag: Option<&str>,
    lock: &LockFile,
) -> Result<Options, String> {
    let file = match dp_shell::store::read_text(files, &dir.join("dp.toml")) {
        Ok(text) => ProjectConfig::parse(&text).map_err(|e| e.to_string())?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => ProjectConfig::default(),
        Err(e) => return Err(format!("dp.toml: {e}")),
    };
    let text = |option: &str, env: &str, file: &Option<String>| -> Result<Option<Value<String>>, String> {
        Ok(match (source(env)?, file) {
            (Some(value), _) => Some(Value { shown: format!("{option} ({env}) = {value:?}"), value }),
            (None, Some(value)) => Some(Value { shown: format!("{option} (dp.toml) = {value:?}"), value: value.clone() }),
            (None, None) => None,
        })
    };
    // The cluster option: the flag, then the variable, then the file
    // (R1.1 criterion 9).
    let from_env = source("DP_CLUSTER")?;
    let address = cluster_option(cluster_flag, from_env.as_deref(), file.cluster.address.as_deref()).map(|(from, value)| {
        let shown = match from {
            ClusterSource::Flag => format!("cluster.address (--cluster) = {value:?}"),
            ClusterSource::Environment => format!("cluster.address (DP_CLUSTER) = {value:?}"),
            ClusterSource::File => format!("cluster.address (dp.toml) = {value:?}"),
        };
        Value { value: value.to_string(), shown }
    });
    let registry = text("cluster.registry", "DP_REGISTRY", &file.cluster.registry)?;
    let operator_key = text("cluster.operator_key", "DP_OPERATOR_KEY", &file.cluster.operator_key)?;
    let pool = text("cluster.pool", "DP_LEMMA_POOL", &file.cluster.pool)?;
    // The Lemma_Pool is named as the Workers name it: HOST:PORT. Another
    // form would only show when a Result with imports is to be certified.
    if let Some(pool) = &pool {
        let host_port = pool.value.rsplit_once(':').is_some_and(|(host, port)| {
            !host.is_empty() && !host.contains('/') && port.parse::<u16>().is_ok_and(|p| p > 0)
        });
        if !host_port {
            return Err(format!("{}: not a Lemma_Pool address HOST:PORT", pool.shown));
        }
    }
    let default_jobs = std::thread::available_parallelism().map_or(1, |n| n.get() as u64 / 2).max(1);
    let jobs = pick(source, "local.jobs", "DP_JOBS", |t| t.parse().ok(), file.local.jobs, default_jobs)?;
    let seeds =
        pick(source, "cluster.portfolio_seeds", "DP_PORTFOLIO_SEEDS", |t| t.parse().ok(), file.cluster.portfolio_seeds, 1)?;
    let margin =
        pick(source, "cluster.job_margin_seconds", "DP_JOB_MARGIN_SECONDS", seconds, file.cluster.job_margin_seconds, 30.0)?;
    let silence = pick(source, "cluster.silence_seconds", "DP_SILENCE_SECONDS", seconds, file.cluster.silence_seconds, 10.0)?;
    let beat = pick(source, "cluster.beat_seconds", "DP_BEAT_SECONDS", seconds, file.cluster.beat_seconds, 2.0)?;
    let connect =
        pick(source, "cluster.connect_seconds", "DP_CONNECT_SECONDS", seconds, file.cluster.connect_seconds, 10.0)?;
    if connect.value < 0.001 {
        return Err(format!("{}: the time for a connection must be positive", connect.shown));
    }
    let goal_limit = pick(source, "cluster.goal_seconds", "DP_GOAL_SECONDS", seconds, file.cluster.goal_seconds, 3600.0)?;
    let certify_all = pick(
        source,
        "certification.certify_all",
        "DP_CERTIFY_ALL",
        // `on` and `off`, as R5.5 criterion 5 names the values, and the
        // two words of a TOML boolean.
        |t| match t {
            "on" | "true" => Some(true),
            "off" | "false" => Some(false),
            _ => None,
        },
        file.certification.certify_all,
        false,
    )?;
    let certify =
        pick(source, "certification.enabled", "DP_CERTIFY", |t| t.parse().ok(), file.certification.enabled, false)?;
    let check_given = source("DP_CHECK_SECONDS")?.is_some() || file.certification.check_seconds.is_some();
    let check =
        pick(source, "certification.check_seconds", "DP_CHECK_SECONDS", seconds, file.certification.check_seconds, 0.0)?;
    let deadline = |option: &str, env: &str, file| pick(source, option, env, seconds, file, 0.0);
    let proof_deadline = deadline(
        "certification.proof_deadline_seconds",
        "DP_PROOF_DEADLINE_SECONDS",
        file.certification.proof_deadline_seconds,
    )?;
    let label_deadline = deadline(
        "certification.label_deadline_seconds",
        "DP_LABEL_DEADLINE_SECONDS",
        file.certification.label_deadline_seconds,
    )?;
    if label_deadline.value > 0.0 && proof_deadline.value == 0.0 {
        return Err(format!(
            "{}: the time starts at the proof deadline, and certification.proof_deadline_seconds sets none",
            label_deadline.shown
        ));
    }
    let proof_megabytes = pick(
        source,
        "certification.proof_megabytes",
        "DP_PROOF_MEGABYTES",
        |t| t.parse().ok(),
        file.certification.proof_megabytes,
        dp_cert::PROOF_LIMIT >> 20,
    )?;
    let proof_producers = match (source("DP_PROOF_PRODUCERS")?, &file.certification.proof_producers) {
        (Some(text), _) => {
            let entries: Vec<String> =
                text.split(',').map(str::trim).filter(|e| !e.is_empty()).map(str::to_string).collect();
            producers(&entries).map_err(|e| format!("certification.proof_producers (DP_PROOF_PRODUCERS) = {text:?}: {e}"))?
        }
        (None, Some(entries)) => {
            producers(entries).map_err(|e| format!("certification.proof_producers (dp.toml) = {entries:?}: {e}"))?
        }
        // Without the option: the project's cvc5, in CPC.
        (None, None) => vec![Producer { prover: "cvc5".to_string(), format: Format::Cpc }],
    };
    // The checker and its signature files come from the environment of the
    // pinned tools, not from the project.
    let ethos = source("DP_ETHOS")?.unwrap_or_else(|| "ethos".to_string());
    let signature = source("DP_CPC_SIGNATURE")?;
    let checker = match (dp_shell::solver::find_executable(&ethos), &signature) {
        (Ok(ethos), Some(signature)) if std::path::Path::new(signature).join("Cpc.eo").is_file() => {
            Some(dp_cert::Checker { ethos, signature: signature.into() })
        }
        _ => None,
    };
    let trace_file = text("tracing.file", "DP_TRACE", &file.tracing.file)?;
    let retention = match (source("DP_TRACE_RETENTION")?, file.tracing.retention) {
        (Some(t), _) if t == "complete" => RetentionOption::Complete,
        (Some(t), _) if t == "bounded" => RetentionOption::Bounded,
        (Some(t), _) => {
            return Err(format!("tracing.retention (DP_TRACE_RETENTION) = {t:?}: not bounded or complete"))
        }
        (None, Some(r)) => r,
        (None, None) => RetentionOption::Bounded,
    };
    let keep = pick(source, "tracing.keep", "DP_TRACE_KEEP", |t| t.parse().ok(), file.tracing.keep, 1000)?;

    // The Portfolio that the portfolio option names. Every declaration of
    // the file is checked, whether or not a Portfolio is chosen (R2.1
    // criteria 2 to 5).
    let selected = text("portfolio.use", "DP_PORTFOLIO", &file.portfolio.selected)?;
    let option = selected.as_ref().map(|v| (v.value.as_str(), v.shown.as_str()));
    let chosen = solver_config::portfolio(&file, option, lock, &why3names::pinned())?;
    if let (Some(_), Some(v)) = (&address, &selected) {
        // The answer of a run is read, and its Goal is printed, with the
        // Driver of the prover configuration: the pinned why3find prints
        // with no other one on request. Refused, and not run without it.
        if let Some(solver) = chosen.iter().find(|s| s.driver.is_some()) {
            return Err(format!(
                "{}: [[solver]] {:?} names a driver, and this build runs a race only with the driver of the prover configuration",
                v.shown, solver.name
            ));
        }
        if let Some((solver, option)) =
            chosen.iter().find_map(|s| s.options.iter().find(|o| !dp_shell::solver::is_option(o)).map(|o| (s, o)))
        {
            return Err(format!(
                "{}: [[solver]] {:?} has the option {option:?}, which a Why3 command line cannot express",
                v.shown, solver.name
            ));
        }
    }
    // The parameters of racing. None of them has a proposed value.
    let hard_after = pick(
        source,
        "portfolio.hard_after_timeouts",
        "DP_HARD_AFTER_TIMEOUTS",
        |t| t.parse().ok(),
        file.portfolio.hard_after_timeouts,
        0,
    )?;
    let open_given = source("DP_MAX_OPEN_JOBS")?.is_some() || file.portfolio.max_open_jobs.is_some();
    let max_open =
        pick(source, "portfolio.max_open_jobs", "DP_MAX_OPEN_JOBS", |t| t.parse().ok(), file.portfolio.max_open_jobs, 0)?;
    if open_given && max_open.value == 0 {
        return Err(format!("{}: at least one open Job of a race", max_open.shown));
    }
    let race = pick(source, "portfolio.race_seconds", "DP_RACE_SECONDS", seconds, file.portfolio.race_seconds, 0.0)?;
    let first_pass = match (source("DP_FIRST_PASS")?, file.portfolio.first_pass) {
        (Some(t), _) if t == "cluster" => (FirstPass::Cluster, "portfolio.first_pass (DP_FIRST_PASS) = cluster"),
        (Some(t), _) if t == "local" => (FirstPass::Local, "portfolio.first_pass (DP_FIRST_PASS) = local"),
        (Some(t), _) => return Err(format!("portfolio.first_pass (DP_FIRST_PASS) = {t:?}: not local or cluster")),
        (None, Some(FirstPass::Cluster)) => (FirstPass::Cluster, "portfolio.first_pass (dp.toml) = cluster"),
        (None, _) => (FirstPass::Local, "portfolio.first_pass = local"),
    };

    let local_member = pick(
        source,
        "portfolio.local_member",
        "DP_LOCAL_MEMBER",
        |t| t.parse().ok(),
        file.portfolio.local_member,
        false,
    )?;

    // The Local_Fast_Pass budget, the fallback, the invalid-answer policy
    // and the sharing options.
    let fast_given = source("DP_FAST_PASS_SECONDS")?.is_some() || file.local.fast_pass_seconds.is_some();
    let fast = pick(source, "local.fast_pass_seconds", "DP_FAST_PASS_SECONDS", seconds, file.local.fast_pass_seconds, 0.0)?;
    let fallback = match (source("DP_FALLBACK")?, file.cluster.fallback) {
        (Some(t), _) => Fallback::parse(&t)
            .ok_or_else(|| format!("cluster.fallback (DP_FALLBACK) = {t:?}: not local or unresolved"))?,
        (None, Some(f)) => f,
        (None, None) => Fallback::Local,
    };
    let invalid_answer = match (source("DP_INVALID_ANSWER")?, file.portfolio.invalid_answer) {
        (Some(t), _) => InvalidAnswer::parse(&t)
            .ok_or_else(|| format!("portfolio.invalid_answer (DP_INVALID_ANSWER) = {t:?}: not continue or stop"))?,
        (None, Some(p)) => p,
        (None, None) => InvalidAnswer::Continue,
    };
    let within = pick(source, "sharing.within_goal", "DP_SHARING_WITHIN_GOAL", |t| t.parse().ok(), file.sharing.within_goal, false)?;
    let cross = pick(source, "sharing.cross_goal", "DP_SHARING_CROSS_GOAL", |t| t.parse().ok(), file.sharing.cross_goal, false)?;
    // R3.5 criterion 10: off unless the configuration sets it on.
    let partitioning =
        pick(source, "partitioning.enabled", "DP_PARTITIONING", |t| t.parse().ok(), file.partitioning.enabled, false)?;
    let depth = pick(source, "partitioning.depth", "DP_PARTITION_DEPTH", |t| t.parse().ok(), file.partitioning.depth, 1)?;
    if !(1..=dp_formats::partition::MAX_DEPTH as u64).contains(&depth.value) {
        return Err(format!("{}: a Partition tree has from 1 to {} splits on a path", depth.shown, dp_formats::partition::MAX_DEPTH));
    }

    // To the nearest microsecond: 16.124 seconds are 16124000 of them.
    let micros = |s: f64| (s * 1e6).round() as u64;
    let parsed_address = address.as_ref().and_then(|a| cluster_address(&a.value));
    let settings = Settings {
        cluster: address.is_some(),
        address_ok: parsed_address.is_some(),
        registry_given: registry.is_some() && operator_key.is_some(),
        pool_given: pool.is_some(),
        local_jobs: jobs.value,
        seeds: seeds.value,
        portfolio: chosen.len() as u64,
        fast_remote: first_pass.0 == FirstPass::Cluster,
        silence_limit: micros(silence.value),
        beat_period: micros(beat.value),
        certify: certify.value,
        checker_given: checker.is_some(),
        certify_all: certify_all.value,
        proof_megabytes: proof_megabytes.value,
        check_limit_given: check_given,
        check_limit: micros(check.value),
        trace_bounded: retention == RetentionOption::Bounded,
        trace_keep: keep.value,
        fast_budget_given: fast_given,
        fast_budget: micros(fast.value),
        within_goal_sharing: within.value,
        cross_goal_sharing: cross.value,
        partitioning: partitioning.value,
    };
    if let Some(error) = validate_config(&settings) {
        let shown = |v: &Option<Value<String>>| v.as_ref().map_or(String::new(), |v| v.shown.clone());
        return Err(match error {
            ConfigError::ClusterAddress => format!(
                "{}: not a Proof_Server address tcp://HOST:PORT (a DNS name, an IPv4 address or a bracketed IPv6 address, and a port from 1 to 65535)",
                shown(&address)
            ),
            ConfigError::ClusterRegistry => format!(
                "{}: the cluster option needs cluster.registry (DP_REGISTRY) and cluster.operator_key (DP_OPERATOR_KEY)",
                shown(&address)
            ),
            ConfigError::LocalJobs => format!("{}: at least one local solver process", jobs.shown),
            ConfigError::Seeds => format!("{}: between 1 and {MAX_SEEDS}", seeds.shown),
            ConfigError::SeedsWithoutCluster => {
                format!("{}: a race of several seeds needs the cluster option", seeds.shown)
            }
            ConfigError::PortfolioUse => format!(
                "{}: a Portfolio has at most {MAX_SEEDS} members and is not combined with {}",
                shown(&selected),
                seeds.shown
            ),
            ConfigError::FirstPassWithoutCluster => {
                format!("{}: the first pass can go to the Cluster only with the cluster option", first_pass.1)
            }
            ConfigError::HeartbeatMargin => format!(
                "{} with {}: the heartbeat period must be positive and at most half of the silence limit",
                beat.shown, silence.shown
            ),
            ConfigError::Certification => format!(
                "{}: certification needs the checker Ethos (DP_ETHOS, or `ethos` on PATH) and its signature files (DP_CPC_SIGNATURE)",
                certify.shown
            ),
            ConfigError::CertifyAll => format!("{}: needs certification.enabled", certify_all.shown),
            ConfigError::ProofSize => format!(
                "{}: a certificate has between 1 and {} megabytes",
                proof_megabytes.shown,
                dp_core::config::MAX_PROOF_MEGABYTES
            ),
            ConfigError::CheckLimit => format!("{}: the time limit of the checker must be positive", check.shown),
            ConfigError::TraceRetention => format!("{}: the bounded setting keeps at least one record", keep.shown),
            ConfigError::FastPassBudget => format!("{}: the Local_Fast_Pass budget must be a positive time", fast.shown),
            ConfigError::CrossGoalWithoutWithinGoal => {
                format!("{} with {}: cross-goal sharing needs within-goal sharing", cross.shown, within.shown)
            }
            ConfigError::SharingNotBuilt => {
                format!("{}: cross-goal sharing is not part of this build; the option cannot be on", cross.shown)
            }
            ConfigError::SharingWithoutPool => format!(
                "{}: within-goal sharing needs the cluster option and cluster.pool (DP_LEMMA_POOL), the Lemma_Pool",
                within.shown
            ),
            ConfigError::PartitioningNeeds => format!(
                "{}: partitioning needs the cluster option, whose Workers run the Jobs of the Partitions, and certification.enabled (DP_CERTIFY), which gives a partitioned Goal its only proof label",
                partitioning.shown
            ),
        });
    }

    // The registry is read only for a valid configuration, and accepted
    // only with the operator's signature.
    let cluster = match (parsed_address, registry, operator_key) {
        (Some(address), Some(registry), Some(key)) => {
            let verification = from_hex::<32>(&key.value)
                .and_then(|k| ed25519_dalek::VerifyingKey::from_bytes(&k).ok())
                .ok_or_else(|| format!("{}: not a verification key (64 hex digits)", key.shown))?;
            let path = dir.join(&registry.value);
            let bytes = files.read_file(&path).map_err(|e| format!("{}: {e}", registry.shown))?;
            let registry =
                Registry::verify(&bytes, &verification, dp_formats::limits::WORKER_REGISTRY).map_err(|e| format!("{}: {e}", registry.shown))?;
            Some(Cluster { address, registry, operator: verification, pool: pool.map(|p| p.value) })
        }
        _ => None,
    };
    // Portfolio racing without the cluster option (R2.2 criterion 27).
    let mut warnings = Vec::new();
    if let (Some(v), None) = (&selected, &cluster) {
        warnings.push(format!(
            "{}: portfolio racing needs the cluster option (--cluster, DP_CLUSTER or cluster.address), which is not set: \
             no Goal is classified as a Hard_Goal in this Session, and no Race runs",
            v.shown
        ));
    }
    let portfolio = match &cluster {
        Some(_) => chosen
            .iter()
            .map(|s| Member {
                prover: s.prover.clone(),
                seed: s.seed,
                config: Configuration {
                    name: s.name.clone(),
                    version: s.version.clone(),
                    options: s.options.clone(),
                    driver: s.driver.clone(),
                    pipeline: s.pipeline.clone(),
                },
            })
            .collect(),
        None => Vec::new(),
    };
    Ok(Options {
        jobs: jobs.value as usize,
        cluster,
        job_margin: Duration::from_secs_f64(margin.value),
        // In whole microseconds, as the rule of the heartbeat margin read
        // them: a value below one microsecond is no limit there, and is
        // none here.
        silence_limit: Duration::from_micros(micros(silence.value)),
        beat_period: Duration::from_micros(micros(beat.value)),
        connect_limit: Duration::from_secs_f64(connect.value),
        goal_limit: Duration::from_secs_f64(goal_limit.value),
        portfolio_seeds: seeds.value,
        portfolio,
        fast_remote: first_pass.0 == FirstPass::Cluster,
        local_racer: local_member.value,
        fallback_unresolved: fallback == Fallback::Unresolved,
        stop_on_invalid: invalid_answer == InvalidAnswer::Stop,
        hardness: match hard_after.value {
            0 => HardnessRule::EveryEscalated,
            at_least => HardnessRule::FastTimeouts { at_least },
        },
        max_open: if open_given { usize::try_from(max_open.value).unwrap_or(usize::MAX) } else { usize::MAX },
        race_limit: Duration::from_secs_f64(race.value),
        fast_budget: fast_given.then(|| Duration::from_secs_f64(fast.value)),
        checker: if certify.value { checker } else { None },
        certify_all: certify_all.value,
        sharing: within.value,
        partitioning: partitioning.value.then_some(depth.value as usize),
        cert_limits: (
            Duration::from_secs_f64(proof_deadline.value),
            Duration::from_secs_f64(label_deadline.value),
        ),
        check_limit: check_given.then(|| Duration::from_secs_f64(check.value)),
        proof_limit: (proof_megabytes.value as usize) << 20,
        proof_producers,
        trace: trace_file.map(|f| {
            let retention = match retention {
                RetentionOption::Complete => Retention::Complete,
                RetentionOption::Bounded => Retention::Bounded(keep.value as usize),
            };
            (dir.join(f.value), retention)
        }),
        trace_keep: keep.value as usize,
        warnings,
    })
}
