//! The project configuration file `dp.toml` (R2.1, R1.1; design decision
//! D-13). Every option is optional; a key that the format does not have is
//! an error that names it, so a misspelt option is never silently ignored.
//!
//! People write this file, so `parse` takes any TOML layout and comments.
//! `print` writes the one canonical text of a configuration (R2.1 criterion
//! 7): the tables and keys in the order of the grammar, an option that is
//! not set left out, one empty line between tables. What is read from the
//! print of a configuration is that configuration (P2.1.1).

use serde::Deserialize;

#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ProjectConfig {
    #[serde(default)]
    pub cluster: ClusterOptions,
    #[serde(default)]
    pub local: LocalOptions,
    #[serde(default)]
    pub tracing: TracingOptions,
    #[serde(default)]
    pub certification: CertificationOptions,
    #[serde(default)]
    pub portfolio: PortfolioOptions,
    #[serde(default)]
    pub sharing: SharingOptions,
    #[serde(default)]
    pub partitioning: PartitioningOptions,
    /// The Solver_Configurations that a Portfolio can name (R2.1).
    #[serde(default)]
    pub solver: Vec<SolverOption>,
    /// The declared Portfolios.
    #[serde(default)]
    pub portfolios: Vec<PortfolioDeclaration>,
}

/// What the Front_End does once the Cluster is lost (R1.6 criteria 5 to 7).
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum Fallback {
    Local,
    Unresolved,
}

impl Fallback {
    pub fn parse(text: &str) -> Option<Fallback> {
        match text {
            "local" => Some(Fallback::Local),
            "unresolved" => Some(Fallback::Unresolved),
            _ => None,
        }
    }
}

/// What an accepted Invalid answer does to its race (R2.2 criteria 15 to 17).
#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum InvalidAnswer {
    Continue,
    Stop,
}

impl InvalidAnswer {
    pub fn parse(text: &str) -> Option<InvalidAnswer> {
        match text {
            "continue" => Some(InvalidAnswer::Continue),
            "stop" => Some(InvalidAnswer::Stop),
            _ => None,
        }
    }
}

/// The sharing options (R3, R4). Sharing is not built yet: the options
/// exist so that a configuration that asks for it is refused, and not
/// silently run without it.
#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct SharingOptions {
    pub within_goal: Option<bool>,
    pub cross_goal: Option<bool>,
}

/// The `partitioning` option (R3.5 criterion 10, D-19): off unless the
/// project configuration sets it on.
#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct PartitioningOptions {
    pub enabled: Option<bool>,
    /// The most splits on a path of a Partition tree. A working knob, not
    /// a proposal for an open parameter.
    pub depth: Option<u64>,
}

/// A declared Solver_Configuration (R2.1 criterion 1).
#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct SolverOption {
    pub name: String,
    /// The prover as `why3find.json` and the Lock_File name it.
    pub prover: String,
    /// Its version, which the Lock_File has to list.
    pub version: String,
    /// The random seed; absent: the one of the prover configuration.
    pub seed: Option<u64>,
    /// The option list, which the solver gets unchecked (OQ-N37, TB-12).
    #[serde(default)]
    pub options: Vec<String>,
    /// The name of a Why3 driver; absent: the one of the prover
    /// configuration.
    pub driver: Option<String>,
    /// The Transformation_Pipeline: names of Why3 transformations, applied
    /// in order before the Goal is printed.
    #[serde(default)]
    pub pipeline: Vec<String>,
}

/// A declared Portfolio: a name and an ordered list of names of
/// Solver_Configurations (R2.1 criterion 1).
#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
pub struct PortfolioDeclaration {
    pub name: String,
    pub solvers: Vec<String>,
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum FirstPass {
    Local,
    Cluster,
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct PortfolioOptions {
    /// The portfolio option (R2.1 criterion 2): the name of the declared
    /// Portfolio whose members race on every prover call that goes to the
    /// Cluster. Absent: portfolio racing is off.
    #[serde(rename = "use")]
    pub selected: Option<String>,
    /// Where the first sequential pass runs: local, the default, or as a
    /// race on the Cluster.
    pub first_pass: Option<FirstPass>,
    /// The call's own prover also runs on this machine as a member of
    /// every race, when a local solver slot is free.
    pub local_member: Option<bool>,
    /// The invalid-answer policy; `continue` when absent.
    pub invalid_answer: Option<InvalidAnswer>,
    /// The hardness rule (`<TBD-10>`): an Escalated_Goal is a Hard_Goal when
    /// at least this many runs of its Local_Fast_Pass ended at their time
    /// limit. Absent or zero: every Escalated_Goal is one.
    pub hard_after_timeouts: Option<u64>,
    /// How many Jobs of one race are open at once at most (`<TBD-8>`);
    /// absent: all of them.
    pub max_open_jobs: Option<u64>,
    /// The time from the start of a race to its deadline (`<TBD-9>`);
    /// absent or zero: twice the time limit of the prover call and
    /// `cluster.job_margin_seconds`.
    pub race_seconds: Option<f64>,
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct ClusterOptions {
    /// `HOST:PORT`, with or without `tcp://`.
    pub address: Option<String>,
    /// Path of the operator-signed Worker registry.
    pub registry: Option<String>,
    /// The operator's verification key, 64 hexadecimal digits.
    pub operator_key: Option<String>,
    /// The Lemma_Pool: `HOST:PORT`.
    pub pool: Option<String>,
    /// Number of Jobs that race on one prover call.
    pub portfolio_seeds: Option<u64>,
    pub job_margin_seconds: Option<f64>,
    pub silence_seconds: Option<f64>,
    pub beat_seconds: Option<f64>,
    /// How long the Front_End waits for a connection to the Coordinator.
    pub connect_seconds: Option<f64>,
    /// How long after its escalation a Goal has its answer at the latest;
    /// zero: no such bound.
    pub goal_seconds: Option<f64>,
    /// The fallback option; `local` when absent.
    pub fallback: Option<Fallback>,
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct LocalOptions {
    /// Number of solver processes that run at once on this machine.
    pub jobs: Option<u64>,
    /// The Local_Fast_Pass time budget in seconds (R1.2 criterion 5).
    pub fast_pass_seconds: Option<f64>,
}

#[derive(Clone, Copy, Debug, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "kebab-case")]
pub enum RetentionOption {
    Bounded,
    Complete,
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct TracingOptions {
    /// The trace file; without it no trace is written.
    pub file: Option<String>,
    /// The `tracing_retention` option: bounded, the default, or complete.
    pub retention: Option<RetentionOption>,
    /// Number of records that the bounded setting keeps.
    pub keep: Option<u64>,
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq)]
#[serde(deny_unknown_fields)]
pub struct CertificationOptions {
    /// A reported proof that is not proved-standalone gets a certificate
    /// and a run of the pinned checker (R5.1).
    pub enabled: Option<bool>,
    /// Every reported proof does (R5.5).
    pub certify_all: Option<bool>,
    /// The time limit of one run of the checker, in seconds. Without it
    /// the limit follows from the time limit of the prover call.
    pub check_seconds: Option<f64>,
    /// How long after a Result needs a certificate its proofs are there
    /// (R5.1, the proof deadline), in seconds. Without it, or with zero,
    /// there is no such deadline, and none for the label.
    pub proof_deadline_seconds: Option<f64>,
    /// How long after the proof deadline the Result has its label (the
    /// certification deadline), in seconds. Without it, or with zero, there
    /// is no such deadline.
    pub label_deadline_seconds: Option<f64>,
    /// The largest certificate that the Session takes, in megabytes.
    pub proof_megabytes: Option<u64>,
    /// The proof-producer list (R5.1 criterion 11): what may be asked for
    /// the target proof of a Result, each as `prover:format` with the
    /// format `cpc`. Absent: the project's cvc5 in CPC. Empty:
    /// no proof is asked for, and such a Result is unchecked.
    pub proof_producers: Option<Vec<String>>,
}

/// Why a `dp.toml` was refused, with the byte offset in the text of what
/// the error is about (R7.10 criterion 2): the place of a syntax error,
/// or the line that sets an option to a value that it may not have.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigFileError {
    pub what: String,
    pub offset: usize,
}

impl std::fmt::Display for ConfigFileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "dp.toml: {} at byte {}", self.what, self.offset)
    }
}

/// The offset of the first line that sets the key `key`, or 0.
fn key_offset(text: &str, key: &str) -> usize {
    let mut at = 0;
    for line in text.split_inclusive('\n') {
        let rest = line.trim_start();
        if rest.strip_prefix(key).is_some_and(|after| after.trim_start().starts_with('=')) {
            return at + (line.len() - rest.len());
        }
        at += line.len();
    }
    0
}

/// The message of a TOML error with the line that it is about: a value of
/// the wrong type is reported by the parser without the name of its
/// option, and an error has to name the option (R1.1 criterion 6; found by
/// `prop_config.rs` on 2026-11-26).
fn located(text: &str, error: &toml::de::Error) -> String {
    let message = error.message();
    let Some(span) = error.span() else { return message.to_string() };
    let start = span.start.min(text.len());
    let number = text.as_bytes()[..start].iter().filter(|b| **b == b'\n').count() + 1;
    match text.lines().nth(number - 1).map(str::trim) {
        Some(line) if !line.is_empty() => format!("line {number}, `{line}`: {message}"),
        _ => format!("line {number}: {message}"),
    }
}

/// A TOML basic string.
fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            '\r' => out.push_str("\\r"),
            c if c.is_control() => out.push_str(&format!("\\u{:04X}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn list(items: &[String]) -> String {
    format!("[{}]", items.iter().map(|i| quoted(i)).collect::<Vec<_>>().join(", "))
}

/// The shortest decimal that reads back as the same number, always with a
/// point or an exponent.
fn time(seconds: f64) -> String {
    format!("{seconds:?}")
}

/// Adds a table with those of its keys that are set. An optional table
/// without any is left out.
fn table(out: &mut String, header: &str, keys: &[(&str, Option<String>)]) {
    if header.starts_with("[[") || keys.iter().any(|(_, value)| value.is_some()) {
        if !out.is_empty() {
            out.push('\n');
        }
        out.push_str(header);
        out.push('\n');
        for (key, value) in keys {
            if let Some(value) = value {
                out.push_str(&format!("{key} = {value}\n"));
            }
        }
    }
}

impl ProjectConfig {
    /// The canonical text of the configuration. An integer above the
    /// largest one of TOML (`i64::MAX`) has none that `parse` reads.
    pub fn print(&self) -> String {
        let text = |v: &Option<String>| v.as_deref().map(quoted);
        let number = |v: Option<u64>| v.map(|v| v.to_string());
        let flag = |v: Option<bool>| v.map(|v| v.to_string());
        let word = |v: Option<&str>| v.map(quoted);
        let mut out = String::new();
        let c = &self.cluster;
        table(&mut out, "[cluster]", &[
            ("address", text(&c.address)),
            ("registry", text(&c.registry)),
            ("operator_key", text(&c.operator_key)),
            ("pool", text(&c.pool)),
            ("portfolio_seeds", number(c.portfolio_seeds)),
            ("job_margin_seconds", c.job_margin_seconds.map(time)),
            ("silence_seconds", c.silence_seconds.map(time)),
            ("beat_seconds", c.beat_seconds.map(time)),
            ("connect_seconds", c.connect_seconds.map(time)),
            ("goal_seconds", c.goal_seconds.map(time)),
            ("fallback", word(c.fallback.map(|v| match v {
                Fallback::Local => "local",
                Fallback::Unresolved => "unresolved",
            }))),
        ]);
        let l = &self.local;
        table(&mut out, "[local]", &[("jobs", number(l.jobs)), ("fast_pass_seconds", l.fast_pass_seconds.map(time))]);
        let t = &self.tracing;
        table(&mut out, "[tracing]", &[
            ("file", text(&t.file)),
            ("retention", word(t.retention.map(|v| match v {
                RetentionOption::Bounded => "bounded",
                RetentionOption::Complete => "complete",
            }))),
            ("keep", number(t.keep)),
        ]);
        let c = &self.certification;
        table(&mut out, "[certification]", &[
            ("enabled", flag(c.enabled)),
            ("certify_all", flag(c.certify_all)),
            ("check_seconds", c.check_seconds.map(time)),
            ("proof_deadline_seconds", c.proof_deadline_seconds.map(time)),
            ("label_deadline_seconds", c.label_deadline_seconds.map(time)),
            ("proof_megabytes", number(c.proof_megabytes)),
            ("proof_producers", c.proof_producers.as_deref().map(list)),
        ]);
        let p = &self.portfolio;
        table(&mut out, "[portfolio]", &[
            ("use", text(&p.selected)),
            ("first_pass", word(p.first_pass.map(|v| match v {
                FirstPass::Local => "local",
                FirstPass::Cluster => "cluster",
            }))),
            ("local_member", flag(p.local_member)),
            ("invalid_answer", word(p.invalid_answer.map(|v| match v {
                InvalidAnswer::Continue => "continue",
                InvalidAnswer::Stop => "stop",
            }))),
            ("hard_after_timeouts", number(p.hard_after_timeouts)),
            ("max_open_jobs", number(p.max_open_jobs)),
            ("race_seconds", p.race_seconds.map(time)),
        ]);
        let s = &self.sharing;
        table(&mut out, "[sharing]", &[("within_goal", flag(s.within_goal)), ("cross_goal", flag(s.cross_goal))]);
        let p = &self.partitioning;
        table(&mut out, "[partitioning]", &[("enabled", flag(p.enabled)), ("depth", number(p.depth))]);
        let some_list = |items: &[String]| (!items.is_empty()).then(|| list(items));
        for s in &self.solver {
            table(&mut out, "[[solver]]", &[
                ("name", Some(quoted(&s.name))),
                ("prover", Some(quoted(&s.prover))),
                ("version", Some(quoted(&s.version))),
                ("seed", number(s.seed)),
                ("options", some_list(&s.options)),
                ("driver", text(&s.driver)),
                ("pipeline", some_list(&s.pipeline)),
            ]);
        }
        for p in &self.portfolios {
            table(&mut out, "[[portfolios]]", &[("name", Some(quoted(&p.name))), ("solvers", Some(list(&p.solvers)))]);
        }
        out
    }

    pub fn parse(text: &str) -> Result<ProjectConfig, ConfigFileError> {
        // The size limit, before any parsing (R7.10 criterion 5).
        if text.len() > crate::limits::SOLVER_CONFIGURATION {
            return Err(ConfigFileError {
                what: "larger than the size limit".to_string(),
                offset: crate::limits::SOLVER_CONFIGURATION,
            });
        }
        let config: ProjectConfig = toml::from_str(text).map_err(|e| ConfigFileError {
            what: located(text, &e),
            offset: e.span().map_or(0, |span| span.start.min(text.len())),
        })?;
        for (name, value) in [
            ("cluster.job_margin_seconds", config.cluster.job_margin_seconds),
            ("cluster.connect_seconds", config.cluster.connect_seconds),
            ("cluster.goal_seconds", config.cluster.goal_seconds),
            ("cluster.silence_seconds", config.cluster.silence_seconds),
            ("cluster.beat_seconds", config.cluster.beat_seconds),
            ("local.fast_pass_seconds", config.local.fast_pass_seconds),
            ("portfolio.race_seconds", config.portfolio.race_seconds),
            ("certification.check_seconds", config.certification.check_seconds),
            ("certification.proof_deadline_seconds", config.certification.proof_deadline_seconds),
            ("certification.label_deadline_seconds", config.certification.label_deadline_seconds),
        ] {
            if value.is_some_and(|v| !v.is_finite() || !(0.0..=86_400.0).contains(&v)) {
                let key = name.rsplit('.').next().unwrap_or(name);
                return Err(ConfigFileError {
                    what: format!("{name} = {}: not a time between 0 and a day", value.unwrap()),
                    offset: key_offset(text, key),
                });
            }
        }
        Ok(config)
    }
}

/// Where the cluster option of a Session was set.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClusterSource {
    /// The command-line flag `--cluster`.
    Flag,
    /// The environment variable `DP_CLUSTER`.
    Environment,
    /// `cluster.address` in `dp.toml`.
    File,
}

/// The cluster option of a Session (R1.1 criterion 9, P1.1.8): the
/// command-line flag if it is set, otherwise `DP_CLUSTER` if it is set,
/// otherwise `dp.toml` if it is set there; and not configured when none
/// of the three sets it. A value that is set and malformed is still the
/// option: it is refused, and a later source does not stand in for it.
pub fn cluster_option<'a>(
    flag: Option<&'a str>,
    environment: Option<&'a str>,
    file: Option<&'a str>,
) -> Option<(ClusterSource, &'a str)> {
    match (flag, environment, file) {
        (Some(value), _, _) => Some((ClusterSource::Flag, value)),
        (None, Some(value), _) => Some((ClusterSource::Environment, value)),
        (None, None, Some(value)) => Some((ClusterSource::File, value)),
        (None, None, None) => None,
    }
}

/// A DNS name: labels of letters, digits and hyphens, each of 1 to 63
/// characters that does not start or end with a hyphen, separated by
/// dots, 253 characters at most. A name of numbers only is no DNS name
/// here: it is an IPv4 literal or nothing.
fn dns_name(host: &str) -> bool {
    let label = |l: &str| {
        (1..=63).contains(&l.len())
            && l.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
            && !l.starts_with('-')
            && !l.ends_with('-')
    };
    host.len() <= 253 && host.split('.').all(label) && !host.split('.').all(|l| l.bytes().all(|b| b.is_ascii_digit()))
}

/// An IPv4 literal: four decimal numbers from 0 to 255 without leading
/// zeros, separated by dots.
fn ipv4_literal(host: &str) -> bool {
    let parts: Vec<&str> = host.split('.').collect();
    parts.len() == 4
        && parts.iter().all(|p| {
            !p.is_empty()
                && p.len() <= 3
                && p.bytes().all(|b| b.is_ascii_digit())
                && (*p == "0" || !p.starts_with('0'))
                && p.parse::<u16>().is_ok_and(|n| n <= 255)
        })
}

/// Reads a Proof_Server address (R1.1 criterion 10, P1.1.9;
/// `docs/formats/cluster-address.abnf`): `tcp://<host>:<port>` whose host
/// is a DNS name, an IPv4 literal or a bracketed IPv6 literal, and whose
/// port is a decimal number from 1 to 65535 without leading zeros.
/// Returns `<host>:<port>`, which is what a connection is made to.
pub fn cluster_address(text: &str) -> Option<String> {
    let address = text.strip_prefix("tcp://")?;
    let (host, port) = address.rsplit_once(':')?;
    let port_ok = !port.is_empty()
        && port.bytes().all(|b| b.is_ascii_digit())
        && !port.starts_with('0')
        && port.parse::<u16>().is_ok();
    let host_ok = match host.strip_prefix('[').and_then(|h| h.strip_suffix(']')) {
        // Between brackets: an IPv6 address in its text form, no zone.
        Some(inner) => {
            inner.bytes().all(|b| b.is_ascii_hexdigit() || b == b':' || b == b'.')
                && inner.parse::<std::net::Ipv6Addr>().is_ok()
        }
        None => ipv4_literal(host) || dns_name(host),
    };
    (port_ok && host_ok).then(|| address.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_option_is_optional_and_unknown_keys_are_named() {
        assert_eq!(ProjectConfig::parse("").unwrap(), ProjectConfig::default());
        let config = ProjectConfig::parse(
            "[cluster]\naddress = \"tcp://h:1\"\nportfolio_seeds = 3\nbeat_seconds = 0.5\n\
             [local]\njobs = 4\n[tracing]\nfile = \"t\"\nretention = \"complete\"\n[certification]\ncertify_all = false\n",
        )
        .unwrap();
        assert_eq!(config.cluster.address.as_deref(), Some("tcp://h:1"));
        assert_eq!(config.cluster.portfolio_seeds, Some(3));
        assert_eq!(config.local.jobs, Some(4));
        assert_eq!(config.tracing.retention, Some(RetentionOption::Complete));
        let e = ProjectConfig::parse("[cluster]\nadress = \"h:1\"\n").unwrap_err();
        assert!(e.what.contains("adress"), "{e}");
        let e = ProjectConfig::parse("[clustre]\n").unwrap_err();
        assert!(e.what.contains("clustre"), "{e}");
        assert!(ProjectConfig::parse("[local]\njobs = -1\n").is_err());
        assert!(ProjectConfig::parse("[local]\njobs = \"4\"\n").is_err());
        let e = ProjectConfig::parse("[cluster]\nbeat_seconds = -2\n").unwrap_err();
        assert!(e.what.contains("cluster.beat_seconds"), "{e}");
        assert!(ProjectConfig::parse("[tracing]\nretention = \"some\"\n").is_err());
    }

    #[test]
    fn cluster_addresses() {
        for (good, connect) in [
            ("tcp://host:80", "host:80"),
            ("tcp://10.0.0.1:65535", "10.0.0.1:65535"),
            ("tcp://a-b.example.org:1", "a-b.example.org:1"),
            ("tcp://[::1]:7000", "[::1]:7000"),
            ("tcp://[2001:db8::1]:7000", "[2001:db8::1]:7000"),
            ("tcp://x1.9:7", "x1.9:7"),
        ] {
            assert_eq!(cluster_address(good).as_deref(), Some(connect), "{good}");
        }
        for bad in [
            "host:80", "10.0.0.1:80", "http://host:80", "tcp://host", "tcp://host:", "tcp://:80", "tcp://host:0",
            "tcp://host:65536", "tcp://host:+80", "tcp://host:080", "tcp://ho st:80", "tcp://host:8 0", "tcp://host:80/x",
            "tcp://-host:80", "tcp://host-:80", "tcp://a..b:80", "tcp://a_b:80", "tcp://256.1.1.1:80", "tcp://1.2.3:80",
            "tcp://01.2.3.4:80", "tcp://::1:80", "tcp://[::1:80", "tcp://[host]:80", "tcp://[::1%eth0]:80", "tcp://[]:80",
            "TCP://host:80", "tcp://host:80 ", " tcp://host:80", "tcp://tcp://host:80", "", "tcp://",
        ] {
            assert_eq!(cluster_address(bad), None, "{bad:?}");
        }
        // The first source that sets the option is the option.
        use ClusterSource::*;
        assert_eq!(cluster_option(Some("f"), Some("e"), Some("d")), Some((Flag, "f")));
        assert_eq!(cluster_option(None, Some("e"), Some("d")), Some((Environment, "e")));
        assert_eq!(cluster_option(None, None, Some("d")), Some((File, "d")));
        assert_eq!(cluster_option(None, None, None), None);
    }
}
