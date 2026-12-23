// Feature: creusot-distributed-proving, Property 5: Invalid configurations and pin mismatches fail closed
// P-ID: P1.1.6, P1.6.9, P2.1.3, P2.1.4, P2.2.13, P2.2.18, P5.5.6, P3.5.10

//! The configuration of a Session, from generated `dp.toml` files and
//! environments, through the loader that the Front_End runs before it
//! starts anything (`config::load_with`):
//!
//! - a valid configuration is accepted, with every option from the
//!   environment if it is set there, and else from the file;
//! - the same configuration with one option made wrong is refused, and
//!   the error names the option, where it was set and the wrong value;
//! - whatever is accepted, from any file and environment, keeps the rules
//!   of an accepted configuration: the heartbeat margin, a Portfolio
//!   without a member twice, races only with a Cluster.
//!
//! That a refused configuration starts nothing and writes nothing is
//! tested with the program itself (`tests/config.rs`).

use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use dp_core::race::HardnessRule;
use dp_formats::cluster::Registry;
use dp_frontend::config::{load_with, Options};
use dp_testkit::gen::config_text::{project_config, sound_declarations, test_lock, unsound_declarations};
use ed25519_dalek::SigningKey;
use proptest::prelude::*;

/// A valid configuration, option by option.
#[derive(Clone, Debug)]
struct Valid {
    cluster: bool,
    jobs: u64,
    seeds: u64,
    /// Thousandths of a second.
    silence_ms: u64,
    beat_ms: u64,
    margin_ms: u64,
    certify: bool,
    certify_all: bool,
    megabytes: u64,
    check_ms: Option<u64>,
    bounded: bool,
    keep: u64,
    /// Members of the Portfolio that the option names; none with seeds.
    race: usize,
    first_pass_cluster: bool,
    local_member: bool,
    /// The Local_Fast_Pass budget in thousandths of a second, the fallback
    /// `unresolved` and the invalid-answer policy `stop`.
    fast_ms: Option<u64>,
    unresolved: bool,
    stop: bool,
    /// The parameters of racing: fast timeouts of a Hard_Goal, open Jobs of
    /// a race, and its deadline in thousandths of a second.
    racing: (Option<u64>, Option<u64>, Option<u64>),
    /// The proof deadline and the certification deadline after it, in
    /// thousandths of a second; the second only with the first.
    deadlines: (Option<u64>, Option<u64>),
    /// Per option, whether it is set in the environment (else in the file).
    in_env: [bool; 17],
    /// The `partitioning` option: not set, set off, or on with the most
    /// splits on a path; on only with a Cluster and certification.
    partitioning: Option<Option<u64>>,
}

fn valid() -> impl Strategy<Value = Valid> {
    (
        (any::<bool>(), 1u64..9, 1u64..5, 1u64..30_000, 0u64..1000, 0u64..60_000),
        (any::<bool>(), any::<bool>(), 1u64..=4096, prop::option::of(1u64..600_000)),
        (any::<bool>(), 1u64..5000, 0usize..4, any::<bool>(), any::<bool>()),
        any::<[bool; 17]>(),
        (prop::option::of(1u64..60_000), any::<bool>(), any::<bool>()),
        (prop::option::of(0u64..5), prop::option::of(1u64..9), prop::option::of(0u64..60_000)),
        prop_oneof![
            Just((None, None)),
            prop::option::of(0u64..60_000).prop_map(|proof| (proof, None)),
            (1u64..60_000, 0u64..60_000).prop_map(|(proof, label)| (Some(proof), Some(label))),
        ],
        prop::option::of(prop::option::of(1u64..=12)),
    )
        .prop_map(|((cluster, jobs, seeds, beat_ms, slack, margin_ms), (certify, all, megabytes, check_ms), (bounded, keep, race, fast, local_member), in_env, (fast_ms, unresolved, stop), racing, deadlines, partitioning)| {
            let seeds = if cluster { seeds } else { 1 };
            Valid {
                partitioning: partitioning.map(|on| on.filter(|_| cluster && certify)),
                cluster,
                jobs,
                seeds,
                // Two heartbeats fit into the silence limit.
                silence_ms: 2 * beat_ms + slack,
                beat_ms,
                margin_ms,
                certify,
                certify_all: all && certify,
                megabytes,
                check_ms,
                bounded,
                keep,
                race: if seeds == 1 { race } else { 0 },
                first_pass_cluster: fast && cluster,
                local_member,
                fast_ms,
                unresolved,
                stop,
                racing,
                deadlines,
                in_env,
            }
        })
}

fn seconds(ms: u64) -> String {
    format!("{}.{:03}", ms / 1000, ms % 1000)
}

/// A project directory with what a configuration may name: a registry
/// that the operator signed, and a checker with its signature files.
struct Project {
    dir: PathBuf,
    key: String,
}

static NEXT: AtomicU64 = AtomicU64::new(0);

impl Project {
    fn new() -> Project {
        let dir = std::env::temp_dir().join(format!("dp-prop-config-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::SeqCst)));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("signature")).unwrap();
        fs::write(dir.join("signature/Cpc.eo"), "").unwrap();
        let operator = SigningKey::from_bytes(&[3; 32]);
        let registry = Registry { version: 1, workers: vec![("w1".into(), SigningKey::from_bytes(&[4; 32]).verifying_key().to_bytes())] };
        fs::write(dir.join("registry"), registry.sign(&operator)).unwrap();
        let key = operator.verifying_key().to_bytes().iter().map(|b| format!("{b:02x}")).collect();
        Project { dir, key }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

/// The file and the environment of a configuration: for each option its
/// table and key in `dp.toml`, its variable, and its value as text and as
/// TOML.
struct Written {
    /// (table, key) to the TOML value.
    file: BTreeMap<(&'static str, &'static str), String>,
    env: BTreeMap<&'static str, String>,
    /// `[[solver]]` tables, which only the file has.
    solvers: String,
}

impl Written {
    fn set(&mut self, in_env: bool, table: &'static str, key: &'static str, variable: &'static str, text: String, quoted: bool) {
        if in_env {
            self.env.insert(variable, text);
        } else {
            self.file.insert((table, key), if quoted { format!("\"{text}\"") } else { text });
        }
    }

    fn toml(&self) -> String {
        let mut out = String::new();
        let mut table = "";
        for ((t, key), value) in &self.file {
            if *t != table {
                out.push_str(&format!("[{t}]\n"));
                table = t;
            }
            out.push_str(&format!("{key} = {value}\n"));
        }
        out + &self.solvers
    }

    fn load(&self, project: &Project) -> Result<Options, String> {
        fs::write(project.dir.join("dp.toml"), self.toml()).unwrap();
        let env = self.env.clone();
        load_with(&mut dp_shell::store::OsFiles, &project.dir, &move |name| Ok(env.get(name).cloned()), None, &test_lock())
    }
}

fn write(v: &Valid, project: &Project) -> Written {
    let mut w = Written { file: BTreeMap::new(), env: BTreeMap::new(), solvers: String::new() };
    let e = v.in_env;
    // The checker comes from the environment of the pinned tools.
    w.env.insert("DP_ETHOS", "/bin/sh".into());
    w.env.insert("DP_CPC_SIGNATURE", project.dir.join("signature").display().to_string());
    if v.cluster {
        w.set(e[0], "cluster", "address", "DP_CLUSTER", "tcp://coordinator.example:7000".into(), true);
        w.set(e[0], "cluster", "registry", "DP_REGISTRY", "registry".into(), true);
        w.set(e[0], "cluster", "operator_key", "DP_OPERATOR_KEY", project.key.clone(), true);
    }
    w.set(e[1], "local", "jobs", "DP_JOBS", v.jobs.to_string(), false);
    w.set(e[2], "cluster", "portfolio_seeds", "DP_PORTFOLIO_SEEDS", v.seeds.to_string(), false);
    w.set(e[3], "cluster", "silence_seconds", "DP_SILENCE_SECONDS", seconds(v.silence_ms), false);
    w.set(e[4], "cluster", "beat_seconds", "DP_BEAT_SECONDS", seconds(v.beat_ms), false);
    w.set(e[5], "cluster", "job_margin_seconds", "DP_JOB_MARGIN_SECONDS", seconds(v.margin_ms), false);
    w.set(e[6], "certification", "enabled", "DP_CERTIFY", v.certify.to_string(), false);
    w.set(e[7], "certification", "certify_all", "DP_CERTIFY_ALL", v.certify_all.to_string(), false);
    w.set(e[8], "certification", "proof_megabytes", "DP_PROOF_MEGABYTES", v.megabytes.to_string(), false);
    if let Some(ms) = v.check_ms {
        w.set(e[9], "certification", "check_seconds", "DP_CHECK_SECONDS", seconds(ms), false);
    }
    if let Some(ms) = v.deadlines.0 {
        w.set(e[7], "certification", "proof_deadline_seconds", "DP_PROOF_DEADLINE_SECONDS", seconds(ms), false);
    }
    if let Some(ms) = v.deadlines.1 {
        w.set(e[8], "certification", "label_deadline_seconds", "DP_LABEL_DEADLINE_SECONDS", seconds(ms), false);
    }
    w.set(e[10], "tracing", "retention", "DP_TRACE_RETENTION", if v.bounded { "bounded" } else { "complete" }.into(), true);
    w.set(e[10], "tracing", "keep", "DP_TRACE_KEEP", v.keep.to_string(), false);
    w.set(e[11], "portfolio", "first_pass", "DP_FIRST_PASS", if v.first_pass_cluster { "cluster" } else { "local" }.into(), true);
    w.set(e[11], "portfolio", "local_member", "DP_LOCAL_MEMBER", v.local_member.to_string(), false);
    if let Some(ms) = v.fast_ms {
        w.set(e[12], "local", "fast_pass_seconds", "DP_FAST_PASS_SECONDS", seconds(ms), false);
    }
    w.set(e[13], "cluster", "fallback", "DP_FALLBACK", if v.unresolved { "unresolved" } else { "local" }.into(), true);
    w.set(e[14], "portfolio", "invalid_answer", "DP_INVALID_ANSWER", if v.stop { "stop" } else { "continue" }.into(), true);
    let (hard, open, race) = v.racing;
    if let Some(n) = hard {
        w.set(e[16], "portfolio", "hard_after_timeouts", "DP_HARD_AFTER_TIMEOUTS", n.to_string(), false);
    }
    if let Some(n) = open {
        w.set(e[16], "portfolio", "max_open_jobs", "DP_MAX_OPEN_JOBS", n.to_string(), false);
    }
    if let Some(ms) = race {
        w.set(e[16], "portfolio", "race_seconds", "DP_RACE_SECONDS", seconds(ms), false);
    }
    if let Some(on) = v.partitioning {
        w.set(e[6], "partitioning", "enabled", "DP_PARTITIONING", on.is_some().to_string(), false);
        if let Some(depth) = on {
            w.set(e[9], "partitioning", "depth", "DP_PARTITION_DEPTH", depth.to_string(), false);
        }
    }
    if v.race > 0 {
        w.set(e[15], "portfolio", "use", "DP_PORTFOLIO", "the-race".into(), true);
        for i in 0..v.race {
            w.solvers.push_str(&format!("[[solver]]\nname = \"m{i}\"\nprover = \"z3\"\nversion = \"5.3.2\"\nseed = {i}\noptions = [\"-v:{i}\"]\npipeline = [\"inline_trivial\"]\n"));
        }
        let names: Vec<String> = (0..v.race).map(|i| format!("\"m{i}\"")).collect();
        w.solvers.push_str(&format!("[[portfolios]]\nname = \"the-race\"\nsolvers = [{}]\n", names.join(", ")));
    }
    w
}

/// One way of making one option of a valid configuration wrong: the
/// change, and what the error has to say.
fn breaks(v: &Valid) -> Vec<(&'static str, Box<dyn Fn(&mut Written)>, Vec<String>)> {
    // Sets an option where the valid configuration has it, and says where.
    fn put(w: &mut Written, table: &'static str, key: &'static str, variable: &'static str, text: &str) {
        if w.env.contains_key(variable) {
            w.env.insert(variable, text.to_string());
        } else {
            w.file.insert((table, key), text.to_string());
        }
    }
    let mut out: Vec<(&'static str, Box<dyn Fn(&mut Written)>, Vec<String>)> = vec![
        ("no local job", Box::new(|w| put(w, "local", "jobs", "DP_JOBS", "0")), vec!["local.jobs".into(), "= 0".into()]),
        ("no seed", Box::new(|w| put(w, "cluster", "portfolio_seeds", "DP_PORTFOLIO_SEEDS", "0")), vec!["cluster.portfolio_seeds".into(), "= 0".into()]),
        ("too many seeds", Box::new(|w| put(w, "cluster", "portfolio_seeds", "DP_PORTFOLIO_SEEDS", "65")), vec!["cluster.portfolio_seeds".into(), "= 65".into()]),
        ("certify-all alone", Box::new(|w| {
            put(w, "certification", "enabled", "DP_CERTIFY", "false");
            put(w, "certification", "certify_all", "DP_CERTIFY_ALL", "true");
        }), vec!["certification.certify_all".into(), "= true".into()]),
        ("a jobs value that is no number", Box::new(|w| { w.env.insert("DP_JOBS", "four".into()); }), vec!["local.jobs (DP_JOBS)".into(), "four".into()]),
        ("a retention that is none", Box::new(|w| { w.env.insert("DP_TRACE_RETENTION", "some".into()); }), vec!["tracing.retention (DP_TRACE_RETENTION)".into(), "some".into()]),
        ("a first pass that is none", Box::new(|w| { w.env.insert("DP_FIRST_PASS", "both".into()); }), vec!["portfolio.first_pass (DP_FIRST_PASS)".into(), "both".into()]),
        ("an empty Portfolio", Box::new(|w| w.solvers.push_str("[[portfolios]]\nname = \"empty\"\nsolvers = []\n")), vec!["[[portfolios]]".into(), "\"empty\"".into()]),
        ("a Portfolio member that is no solver", Box::new(|w| w.solvers.push_str("[[portfolios]]\nname = \"other\"\nsolvers = [\"nobody\"]\n")), vec!["\"other\"".into(), "\"nobody\"".into()]),
        ("a solver that is not pinned", Box::new(|w| w.solvers.push_str("[[solver]]\nname = \"old\"\nprover = \"z3\"\nversion = \"0\"\n")), vec!["\"old\"".into(), "\"z3\"".into(), "\"0\"".into()]),
        ("a splitting step", Box::new(|w| w.solvers.push_str("[[solver]]\nname = \"split\"\nprover = \"z3\"\nversion = \"5.3.2\"\npipeline = [\"split_vc\"]\n")), vec!["\"split\"".into(), "\"split_vc\"".into()]),
        ("a Portfolio that is not declared", Box::new(|w| { w.env.insert("DP_PORTFOLIO", "nothing".into()); }), vec!["portfolio.use (DP_PORTFOLIO)".into(), "\"nothing\"".into()]),
        ("an option that dp.toml does not have", Box::new(|w| { w.file.insert(("local", "job"), "2".into()); }), vec!["dp.toml".into(), "job".into()]),
        ("a budget of no time", Box::new(|w| { w.env.insert("DP_FAST_PASS_SECONDS", "0".into()); }), vec!["local.fast_pass_seconds (DP_FAST_PASS_SECONDS)".into(), "= 0".into()]),
        ("a fallback that is none", Box::new(|w| { w.env.insert("DP_FALLBACK", "remote".into()); }), vec!["cluster.fallback (DP_FALLBACK)".into(), "remote".into()]),
        ("a fallback that is none, in the file", Box::new(|w| { w.env.remove("DP_FALLBACK"); w.file.insert(("cluster", "fallback"), "\"remote\"".into()); }), vec!["remote".into()]),
        ("no open Job", Box::new(|w| put(w, "portfolio", "max_open_jobs", "DP_MAX_OPEN_JOBS", "0")), vec!["portfolio.max_open_jobs".into(), "= 0".into()]),
        ("a number of timeouts that is none", Box::new(|w| { w.env.insert("DP_HARD_AFTER_TIMEOUTS", "often".into()); }), vec!["portfolio.hard_after_timeouts (DP_HARD_AFTER_TIMEOUTS)".into(), "often".into()]),
        ("a race that ends before it starts", Box::new(|w| { w.env.insert("DP_RACE_SECONDS", "-2".into()); }), vec!["portfolio.race_seconds (DP_RACE_SECONDS)".into(), "-2".into()]),
        ("a proof deadline that is no time", Box::new(|w| { w.env.insert("DP_PROOF_DEADLINE_SECONDS", "soon".into()); }), vec!["certification.proof_deadline_seconds (DP_PROOF_DEADLINE_SECONDS)".into(), "soon".into()]),
        ("a certification deadline after no proof deadline", Box::new(|w| {
            put(w, "certification", "proof_deadline_seconds", "DP_PROOF_DEADLINE_SECONDS", "0.0");
            put(w, "certification", "label_deadline_seconds", "DP_LABEL_DEADLINE_SECONDS", "2.0");
        }), vec!["certification.label_deadline_seconds".into(), "certification.proof_deadline_seconds".into()]),
        ("a policy that is none", Box::new(|w| { w.env.insert("DP_INVALID_ANSWER", "halt".into()); }), vec!["portfolio.invalid_answer (DP_INVALID_ANSWER)".into(), "halt".into()]),
        ("cross-goal sharing alone", Box::new(|w| { w.file.insert(("sharing", "cross_goal"), "true".into()); }), vec!["sharing.cross_goal".into(), "sharing.within_goal".into()]),
        ("sharing, which is not built", Box::new(|w| { w.env.insert("DP_SHARING_WITHIN_GOAL", "true".into()); }), vec!["sharing.within_goal (DP_SHARING_WITHIN_GOAL)".into(), "true".into()]),
        ("a certify-all that is neither on nor off", Box::new(|w| { w.env.insert("DP_CERTIFY_ALL", "maybe".into()); }), vec!["certification.certify_all (DP_CERTIFY_ALL)".into(), "maybe".into()]),
        ("a Partition tree of no split", Box::new(|w| { w.env.insert("DP_PARTITION_DEPTH", "0".into()); }), vec!["partitioning.depth (DP_PARTITION_DEPTH)".into(), "= 0".into()]),
        ("a Partition tree too deep", Box::new(|w| { w.env.remove("DP_PARTITION_DEPTH"); w.file.insert(("partitioning", "depth"), "13".into()); }), vec!["partitioning.depth".into(), "= 13".into()]),
        ("a partitioning that is neither on nor off", Box::new(|w| { w.env.insert("DP_PARTITIONING", "deep".into()); }), vec!["partitioning.enabled (DP_PARTITIONING)".into(), "deep".into()]),
        ("a time that is negative", Box::new(|w| { w.file.insert(("cluster", "beat_seconds"), "-1.0".into()); w.env.remove("DP_BEAT_SECONDS"); }), vec!["cluster.beat_seconds".into(), "-1".into()]),
    ];
    if !(v.cluster && v.certify) {
        // R3.5 criterion 10: the option is served by the Cluster and by
        // certification, and is refused where one is lacking.
        out.push(("partitioning without a Cluster or certification", Box::new(|w| { w.env.insert("DP_PARTITIONING", "true".into()); }), vec!["partitioning.enabled (DP_PARTITIONING)".into(), "cluster option".into(), "certification.enabled".into()]));
    }
    if v.bounded {
        out.push(("a bounded trace of nothing", Box::new(|w| put(w, "tracing", "keep", "DP_TRACE_KEEP", "0")), vec!["tracing.keep".into(), "= 0".into()]));
    }
    if v.certify {
        out.push(("a certificate of no size", Box::new(|w| put(w, "certification", "proof_megabytes", "DP_PROOF_MEGABYTES", "0")), vec!["certification.proof_megabytes".into(), "= 0".into()]));
        out.push(("a certificate too large", Box::new(|w| put(w, "certification", "proof_megabytes", "DP_PROOF_MEGABYTES", "4097")), vec!["certification.proof_megabytes".into(), "= 4097".into()]));
        out.push(("a checker with no time", Box::new(|w| { w.env.insert("DP_CHECK_SECONDS", "0".into()); }), vec!["certification.check_seconds".into(), "= 0".into()]));
        out.push(("no checker", Box::new(|w| { w.env.remove("DP_CPC_SIGNATURE"); }), vec!["certification.enabled".into(), "DP_CPC_SIGNATURE".into()]));
    }
    if v.cluster {
        out.push(("a beat that does not fit twice", Box::new(|w| {
            put(w, "cluster", "silence_seconds", "DP_SILENCE_SECONDS", "3.000");
            put(w, "cluster", "beat_seconds", "DP_BEAT_SECONDS", "1.501");
        }), vec!["cluster.beat_seconds".into(), "1.501".into(), "cluster.silence_seconds".into()]));
        out.push(("no beat", Box::new(|w| put(w, "cluster", "beat_seconds", "DP_BEAT_SECONDS", "0.000")), vec!["cluster.beat_seconds".into()]));
        for (what, address) in [("an address without a port", "coordinator.example"), ("a port that is none", "tcp://h:0"), ("an address with a path", "tcp://h:80/x"), ("no host", "tcp://:80")] {
            let quoted = format!("\"{address}\"");
            out.push((what, Box::new(move |w| {
                if w.env.contains_key("DP_CLUSTER") {
                    w.env.insert("DP_CLUSTER", address.to_string());
                } else {
                    w.file.insert(("cluster", "address"), quoted.clone());
                }
            }), vec!["cluster.address".into(), address.to_string()]));
        }
        out.push(("a registry that is not there", Box::new(|w| put(w, "cluster", "registry", "DP_REGISTRY", if w.env.contains_key("DP_REGISTRY") { "missing" } else { "\"missing\"" })), vec!["cluster.registry".into(), "missing".into()]));
        out.push(("a registry that another key signed", Box::new(|w| {
            let other: String = SigningKey::from_bytes(&[9; 32]).verifying_key().to_bytes().iter().map(|b| format!("{b:02x}")).collect();
            let quoted = format!("\"{other}\"");
            put(w, "cluster", "operator_key", "DP_OPERATOR_KEY", if w.env.contains_key("DP_OPERATOR_KEY") { &other } else { &quoted });
        }), vec!["cluster.registry".into()]));
    } else {
        out.push(("seeds without a Cluster", Box::new(|w| put(w, "cluster", "portfolio_seeds", "DP_PORTFOLIO_SEEDS", "2")), vec!["cluster.portfolio_seeds".into(), "= 2".into(), "cluster option".into()]));
        out.push(("a first pass on no Cluster", Box::new(|w| { w.env.insert("DP_FIRST_PASS", "cluster".into()); }), vec!["portfolio.first_pass".into(), "cluster".into()]));
        out.push(("a Cluster without its registry", Box::new(|w| { w.env.insert("DP_CLUSTER", "tcp://h:1".into()); }), vec!["cluster.address".into(), "tcp://h:1".into(), "cluster.registry".into()]));
    }
    if v.race > 0 {
        out.push(("a Portfolio member twice", Box::new(|w| w.solvers.push_str("[[portfolios]]\nname = \"twice\"\nsolvers = [\"m0\", \"m0\"]\n")), vec!["\"twice\"".into(), "\"m0\"".into()]));
        out.push(("two equal members", Box::new(|w| w.solvers.push_str("[[solver]]\nname = \"twin\"\nprover = \"z3\"\nversion = \"5.3.2\"\nseed = 0\noptions = [\"-v:0\"]\npipeline = [\"inline_trivial\"]\n[[portfolios]]\nname = \"twins\"\nsolvers = [\"m0\", \"twin\"]\n")), vec!["\"m0\"".into(), "\"twin\"".into()]));
        if v.cluster {
            for (what, line) in [("a driver", "driver = \"z3\""), ("an option with a quote", "options = [\"it's\"]")] {
                let text = format!("[[solver]]\nname = \"odd\"\nprover = \"z3\"\nversion = \"5.3.2\"\n{line}\n[[portfolios]]\nname = \"odd one\"\nsolvers = [\"m0\", \"odd\"]\n");
                out.push((what, Box::new(move |w| {
                    w.solvers.push_str(&text);
                    let quoted = if w.env.contains_key("DP_PORTFOLIO") { "odd one" } else { "\"odd one\"" };
                    put(w, "portfolio", "use", "DP_PORTFOLIO", quoted);
                }), vec!["portfolio.use".into(), "\"odd\"".into()]));
            }
            out.push(("a Portfolio with seeds", Box::new(|w| put(w, "cluster", "portfolio_seeds", "DP_PORTFOLIO_SEEDS", "2")), vec!["portfolio.use".into(), "cluster.portfolio_seeds".into()]));
        }
    }
    out
}

/// The rules that every accepted configuration keeps (Property 5).
fn rules(o: &Options) -> Result<(), TestCaseError> {
    prop_assert!(o.jobs >= 1 && o.max_open >= 1);
    prop_assert!((1..=64).contains(&o.portfolio_seeds));
    if o.cluster.is_some() {
        // R1.6 criterion 7: one lost heartbeat is not a lost Cluster.
        prop_assert!(!o.beat_period.is_zero() || o.silence_limit.is_zero());
        prop_assert!(o.silence_limit.is_zero() || o.beat_period * 2 <= o.silence_limit, "{:?} {:?}", o.beat_period, o.silence_limit);
    } else {
        prop_assert!(o.portfolio_seeds == 1 && o.portfolio.is_empty() && !o.fast_remote, "a race without a Cluster");
    }
    // A Portfolio has no member twice, at most 64, and is not combined with seeds.
    let mut names: Vec<&str> = o.portfolio.iter().map(|m| m.config.name.as_str()).collect();
    names.sort_unstable();
    names.dedup();
    prop_assert_eq!(names.len(), o.portfolio.len());
    prop_assert!(o.portfolio.len() <= 64 && (o.portfolio.is_empty() || o.portfolio_seeds == 1));
    // Certify-all only with a checker.
    prop_assert!(!o.certify_all || o.checker.is_some());
    prop_assert!(o.checker.is_none() || (1..=4096usize << 20).contains(&o.proof_limit));
    prop_assert!(o.check_limit.is_none_or(|limit| !limit.is_zero()) || o.checker.is_none());
    // A budget of the first pass is a positive time (R1.2 criterion 7).
    prop_assert!(o.fast_budget.is_none_or(|budget| !budget.is_zero()));
    // Partitioning only with the Cluster and a checker, and a tree of 1 to
    // 12 splits on a path (R3.5 criterion 10).
    prop_assert!(o.partitioning.is_none_or(|depth| (1..=12).contains(&depth) && o.cluster.is_some() && o.checker.is_some()));
    Ok(())
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("prop_config_load", 100))]

    #[test]
    fn a_valid_configuration_is_accepted_and_one_wrong_option_is_named(v in valid()) {
        let project = Project::new();
        let written = write(&v, &project);
        let options = match written.load(&project) {
            Ok(options) => options,
            Err(e) => return Err(TestCaseError::fail(format!("refused: {e}\n{}\n{:?}", written.toml(), written.env))),
        };
        // Every option has the value that was set, from the environment
        // or from the file.
        prop_assert_eq!(options.cluster.is_some(), v.cluster);
        prop_assert_eq!(options.jobs as u64, v.jobs);
        prop_assert_eq!(options.portfolio_seeds, v.seeds);
        prop_assert_eq!(options.silence_limit.as_millis() as u64, v.silence_ms);
        prop_assert_eq!(options.beat_period.as_millis() as u64, v.beat_ms);
        prop_assert_eq!(options.job_margin.as_millis() as u64, v.margin_ms);
        prop_assert_eq!(options.checker.is_some(), v.certify);
        prop_assert_eq!(options.certify_all, v.certify_all);
        prop_assert_eq!(options.proof_limit as u64, v.megabytes << 20);
        prop_assert_eq!(options.check_limit.map(|d| d.as_millis() as u64), v.check_ms);
        let limits = (options.cert_limits.0.as_millis() as u64, options.cert_limits.1.as_millis() as u64);
        prop_assert_eq!(limits, (v.deadlines.0.unwrap_or(0), v.deadlines.1.unwrap_or(0)));
        prop_assert_eq!(options.trace_keep as u64, v.keep);
        // The Portfolio, in its order; without a Cluster nothing races, and
        // the Session says so (R2.2 criterion 27, P2.2.18).
        let names: Vec<String> = (0..if v.cluster { v.race } else { 0 }).map(|i| format!("m{i}")).collect();
        prop_assert_eq!(options.portfolio.iter().map(|m| m.config.name.clone()).collect::<Vec<_>>(), names);
        // Each with its options and its steps (R2.1 criterion 2, P2.1.2).
        for (i, m) in options.portfolio.iter().enumerate() {
            prop_assert_eq!(&m.config.options, &vec![format!("-v:{i}")]);
            prop_assert_eq!(&m.config.pipeline, &vec!["inline_trivial".to_string()]);
            prop_assert_eq!((m.seed, m.config.version.as_str()), (Some(i as u64), "5.3.2"));
        }
        // The parameters of racing; without them every Escalated_Goal is a
        // Hard_Goal, and nothing but the calls bounds a race.
        prop_assert_eq!(options.hardness, match v.racing.0 {
            None | Some(0) => HardnessRule::EveryEscalated,
            Some(at_least) => HardnessRule::FastTimeouts { at_least },
        });
        prop_assert_eq!(options.max_open as u64, v.racing.1.unwrap_or(usize::MAX as u64));
        prop_assert_eq!(options.race_limit.as_millis() as u64, v.racing.2.unwrap_or(0));
        prop_assert_eq!(options.warnings.len(), usize::from(!v.cluster && v.race > 0), "{:?}", options.warnings);
        prop_assert!(options.warnings.iter().all(|w| w.contains("cluster option") && w.contains("Hard_Goal")));
        prop_assert_eq!(options.fast_remote, v.first_pass_cluster);
        prop_assert_eq!(options.local_racer, v.local_member);
        prop_assert_eq!(options.fast_budget.map(|d| d.as_millis() as u64), v.fast_ms);
        prop_assert_eq!(options.fallback_unresolved, v.unresolved);
        prop_assert_eq!(options.stop_on_invalid, v.stop);
        // Partitioning is off unless it is set on (R3.5 criterion 10, P3.5.10).
        prop_assert_eq!(options.partitioning, v.partitioning.flatten().map(|depth| depth as usize));
        if let Some(cluster) = &options.cluster {
            prop_assert_eq!(cluster.address.as_str(), "coordinator.example:7000");
            prop_assert_eq!(cluster.registry.workers.len(), 1);
        }
        rules(&options)?;

        // One option made wrong: refused, with the option and the value.
        // Each of the ways that apply to this configuration, in turn.
        let all = breaks(&v);
        prop_assert!(all.len() >= 25);
        for (what, change, expected) in &all {
            let mut broken = write(&v, &project);
            change(&mut broken);
            match broken.load(&project) {
                Ok(_) => return Err(TestCaseError::fail(format!("{what}: accepted\n{}\n{:?}", broken.toml(), broken.env))),
                Err(message) => {
                    for part in expected {
                        prop_assert!(message.contains(part.as_str()), "{}: {:?} does not say {:?}", what, message, part);
                    }
                }
            }
        }
    }

    /// Any file of the format, with any of the variables set to values of
    /// every kind: the loader ends, and what it accepts keeps the rules.
    #[test]
    fn whatever_is_accepted_keeps_the_rules(
        file in prop_oneof![
            project_config().boxed(),
            // With declarations that are sound, or sound but for one thing.
            (project_config().boxed(), prop_oneof![3 => sound_declarations().boxed(), 1 => unsound_declarations().prop_map(|u| u.config).boxed()])
                .prop_map(|(file, d)| dp_formats::dptoml::ProjectConfig { solver: d.solver, portfolios: d.portfolios, portfolio: d.portfolio, ..file })
                .boxed(),
        ],
        env in prop::collection::btree_map(
            prop::sample::select(vec![
                "DP_CLUSTER", "DP_REGISTRY", "DP_OPERATOR_KEY", "DP_JOBS", "DP_PORTFOLIO_SEEDS", "DP_JOB_MARGIN_SECONDS",
                "DP_SILENCE_SECONDS", "DP_BEAT_SECONDS", "DP_CERTIFY_ALL", "DP_CERTIFY", "DP_CHECK_SECONDS",
                "DP_PROOF_MEGABYTES", "DP_TRACE", "DP_TRACE_RETENTION", "DP_TRACE_KEEP", "DP_FIRST_PASS", "DP_LOCAL_MEMBER",
                "DP_FAST_PASS_SECONDS", "DP_FALLBACK", "DP_INVALID_ANSWER", "DP_SHARING_WITHIN_GOAL", "DP_SHARING_CROSS_GOAL",
                "DP_PORTFOLIO", "DP_HARD_AFTER_TIMEOUTS", "DP_MAX_OPEN_JOBS", "DP_RACE_SECONDS",
                "DP_PROOF_DEADLINE_SECONDS", "DP_LABEL_DEADLINE_SECONDS", "DP_PARTITIONING", "DP_PARTITION_DEPTH",
            ]),
            prop_oneof!["[0-9]{1,3}", "[0-9]{1,2}\\.[0-9]{1,3}", Just("true".to_string()), Just("false".to_string()),
                        Just("cluster".to_string()), Just("bounded".to_string()), Just("tcp://h:1".to_string()),
                        Just("unresolved".to_string()), Just("stop".to_string()), Just("on".to_string()), Just("p0".to_string()), "\\PC{0,6}"],
            0..6,
        ),
        with_checker in any::<bool>(),
        with_registry in any::<bool>(),
    ) {
        let project = Project::new();
        let mut file = file;
        if with_registry && file.cluster.address.is_some() {
            file.cluster.registry = Some("registry".into());
            file.cluster.operator_key = Some(project.key.clone());
        }
        fs::write(project.dir.join("dp.toml"), file.print()).unwrap();
        let mut env: BTreeMap<&str, String> = env;
        if with_checker {
            env.insert("DP_ETHOS", "/bin/sh".into());
            env.insert("DP_CPC_SIGNATURE", project.dir.join("signature").display().to_string());
        }
        let source = move |name: &str| Ok(env.get(name).cloned());
        let first = load_with(&mut dp_shell::store::OsFiles, &project.dir, &source, None, &test_lock());
        match &first {
            Ok(options) => rules(options)?,
            // An error says which option, or that the file is at fault.
            Err(message) => prop_assert!(
                ["cluster.", "local.", "portfolio.", "certification.", "tracing.", "sharing.", "partitioning.", "dp.toml", "[[solver]]"].iter().any(|part| message.contains(part)),
                "an error that names nothing: {:?}", message
            ),
        }
        // The same file and environment: the same answer.
        let second = load_with(&mut dp_shell::store::OsFiles, &project.dir, &source, None, &test_lock());
        prop_assert_eq!(first.is_ok(), second.is_ok());
        prop_assert_eq!(first.err(), second.err());
    }
}

/// Without a file and without a variable, the defaults are a valid
/// configuration, and they keep the rules.
#[test]
fn the_defaults_are_valid() {
    let project = Project::new();
    let options = load_with(&mut dp_shell::store::OsFiles, &project.dir, &|_| Ok(None), None, &test_lock()).unwrap();
    rules(&options).unwrap();
    assert!(options.cluster.is_none() && options.checker.is_none() && !options.certify_all);
    assert!(options.beat_period * 2 <= options.silence_limit);
    assert!(Path::new(&project.dir).exists());
}
