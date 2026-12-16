//! The operator status report (R1.7 criteria 8, 9 and 12; design decision
//! D-20): the state of the Cluster as one canonical S-expression, and its
//! text rendering. The grammar is `docs/formats/status-report.abnf`.

use std::fmt::Write;

use crate::{
    cluster::{
        a, err_at, hash, items, located, n, number, optional, optional_number, text, DecodeError, Offer,
    },
    hash::Hash,
    sexp::{self, Sexp},
};

/// A registered Worker (criterion 8).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkerStatus {
    pub worker: String,
    pub connected: bool,
    pub eligible: bool,
    pub drained: bool,
    pub revoked: bool,
    /// The number of Jobs that it runs.
    pub running: u64,
    /// What it offered when it joined; nothing for one that is not
    /// connected.
    pub offers: Vec<Offer>,
}

/// Where a Job is (criterion 9).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JobPlace {
    Queued,
    /// Queued, and no eligible Worker can run it (R1.1 criterion 7).
    NoEligibleWorker,
    /// On this Worker.
    Running(String),
}

/// A queued or running Job, with its Goal_Version and its
/// Solver_Configuration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JobStatus {
    pub job_id: String,
    pub goal: String,
    pub goal_hash: Hash,
    pub prover: String,
    /// The solver binaries that its Front_End's Lock_File lists.
    pub binaries: Vec<Hash>,
    pub seed: Option<u64>,
    /// The reference time limit.
    pub micros: u64,
    pub place: JobPlace,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StatusReport {
    /// Which start of the Coordinator wrote it.
    pub incarnation: u64,
    /// The version of the Worker registry in use; none without a registry.
    pub registry: Option<u64>,
    /// Every registered Worker.
    pub workers: Vec<WorkerStatus>,
    /// Every queued Job, oldest first, and every running one.
    pub jobs: Vec<JobStatus>,
    /// The number of connected Front_Ends.
    pub front_ends: u64,
}

fn flag(v: bool) -> Sexp {
    a(if v { "yes" } else { "no" })
}

fn read_flag(s: &Sexp) -> Result<bool, DecodeError> {
    match s.as_str() {
        Some("yes") => Ok(true),
        Some("no") => Ok(false),
        _ => err_at(s, "yes or no"),
    }
}

impl WorkerStatus {
    fn encode(&self) -> Sexp {
        Sexp::list([
            a(&self.worker),
            flag(self.connected),
            flag(self.eligible),
            flag(self.drained),
            flag(self.revoked),
            n(self.running),
            Sexp::list(self.offers.iter().map(Offer::encode)),
        ])
    }

    fn decode(s: &Sexp) -> Result<WorkerStatus, DecodeError> {
        let [worker, connected, eligible, drained, revoked, running, offers] = items(s)? else {
            return err_at(s, "worker status");
        };
        Ok(WorkerStatus {
            worker: text(worker)?,
            connected: read_flag(connected)?,
            eligible: read_flag(eligible)?,
            drained: read_flag(drained)?,
            revoked: read_flag(revoked)?,
            running: number(running)?,
            offers: items(offers)?.iter().map(Offer::decode).collect::<Result<_, _>>()?,
        })
    }
}

impl JobStatus {
    fn encode(&self) -> Sexp {
        Sexp::list([
            a(&self.job_id),
            a(&self.goal),
            Sexp::atom(self.goal_hash.0),
            a(&self.prover),
            Sexp::list(self.binaries.iter().map(|h| Sexp::atom(h.0))),
            optional(self.seed),
            n(self.micros),
            match &self.place {
                JobPlace::Queued => Sexp::list([a("queued")]),
                JobPlace::NoEligibleWorker => Sexp::list([a("no-eligible-worker")]),
                JobPlace::Running(worker) => Sexp::list([a("running"), a(worker)]),
            },
        ])
    }

    fn decode(s: &Sexp) -> Result<JobStatus, DecodeError> {
        let [job_id, goal, goal_hash, prover, binaries, seed, micros, place] = items(s)? else {
            return err_at(s, "job status");
        };
        Ok(JobStatus {
            job_id: text(job_id)?,
            goal: text(goal)?,
            goal_hash: hash(goal_hash)?,
            prover: text(prover)?,
            binaries: items(binaries)?.iter().map(hash).collect::<Result<_, _>>()?,
            seed: optional_number(seed)?,
            micros: number(micros)?,
            place: match items(place)? {
                [tag] if tag.as_str() == Some("queued") => JobPlace::Queued,
                [tag] if tag.as_str() == Some("no-eligible-worker") => JobPlace::NoEligibleWorker,
                [tag, worker] if tag.as_str() == Some("running") => JobPlace::Running(text(worker)?),
                _ => return err_at(place, "the place of a Job"),
            },
        })
    }
}

impl StatusReport {
    pub fn encode(&self) -> Sexp {
        Sexp::list([
            a("status-report"),
            n(self.incarnation),
            optional(self.registry),
            Sexp::list(self.workers.iter().map(WorkerStatus::encode)),
            Sexp::list(self.jobs.iter().map(JobStatus::encode)),
            n(self.front_ends),
        ])
    }

    pub(crate) fn decode_value(s: &Sexp) -> Result<StatusReport, DecodeError> {
        let [tag, incarnation, registry, workers, jobs, front_ends] = items(s)? else {
            return err_at(s, "status report");
        };
        if tag.as_str() != Some("status-report") {
            return err_at(tag, "status report");
        }
        Ok(StatusReport {
            incarnation: number(incarnation)?,
            registry: optional_number(registry)?,
            workers: items(workers)?.iter().map(WorkerStatus::decode).collect::<Result<_, _>>()?,
            jobs: items(jobs)?.iter().map(JobStatus::decode).collect::<Result<_, _>>()?,
            front_ends: number(front_ends)?,
        })
    }

    /// The canonical print.
    pub fn print(&self) -> Vec<u8> {
        sexp::print(&self.encode())
    }

    pub fn parse(bytes: &[u8], limit: usize) -> Result<StatusReport, DecodeError> {
        let s = sexp::parse(bytes, limit).map_err(|e| DecodeError(e.into()))?;
        let report = located(&s, StatusReport::decode_value(&s))?;
        crate::canonical_check::check(crate::canonical_check::STATUS_REPORT, bytes, &report.print())
            .map_err(|e| DecodeError(e.into()))?;
        Ok(report)
    }

    /// The text rendering (criterion 12): a line for the Cluster, one for
    /// each Worker and one for each Job, with every value of the report. It
    /// is for people, and nothing reads it back. Names are from the network:
    /// control characters in them are escaped, so that a name cannot look
    /// like a line of the report.
    pub fn render(&self) -> String {
        let queued = self.jobs.iter().filter(|j| !matches!(j.place, JobPlace::Running(_))).count();
        let mut out = String::new();
        let registry = self.registry.map_or("no registry".to_string(), |v| format!("registry version {v}"));
        let _ = writeln!(
            out,
            "incarnation {}, {registry}: {} Front_Ends, {} Workers, {queued} queued Jobs, {} running Jobs",
            self.incarnation,
            self.front_ends,
            self.workers.len(),
            self.jobs.len() - queued,
        );
        for w in &self.workers {
            let said = |yes: bool, name: &'static str, no: &'static str| if yes { name } else { no };
            let _ = write!(
                out,
                "worker {}: {}, {}, {}, {}, runs {} Jobs, offers",
                name(&w.worker),
                said(w.connected, "connected", "not connected"),
                said(w.eligible, "eligible", "not eligible"),
                said(w.drained, "drained", "not drained"),
                said(w.revoked, "revoked", "not revoked"),
                w.running,
            );
            for o in &w.offers {
                let _ = write!(out, " {} (binary {}, Calibration {})", name(&o.prover), o.binary.to_hex(), millionths(o.velocity));
            }
            let _ = writeln!(out, "{}", if w.offers.is_empty() { " nothing" } else { "" });
        }
        for j in &self.jobs {
            let place = match &j.place {
                JobPlace::Queued => "queued".to_string(),
                JobPlace::NoEligibleWorker => "queued, no eligible Worker".to_string(),
                JobPlace::Running(worker) => format!("running on {}", name(worker)),
            };
            let _ = write!(
                out,
                "job {}: {place}, goal {} (hash {}), prover {}, seed {}, limit {} s, binaries",
                name(&j.job_id),
                name(&j.goal),
                j.goal_hash.to_hex(),
                name(&j.prover),
                j.seed.map_or("of the prover configuration".to_string(), |s| s.to_string()),
                millionths(j.micros),
            );
            for h in &j.binaries {
                let _ = write!(out, " {}", h.to_hex());
            }
            let _ = writeln!(out, "{}", if j.binaries.is_empty() { " none" } else { "" });
        }
        out
    }
}

fn name(text: &str) -> String {
    text.chars().flat_map(|c| if c.is_control() { c.escape_default().collect::<Vec<_>>() } else { vec![c] }).collect()
}

/// A number of millionths as a decimal number, exactly.
fn millionths(v: u64) -> String {
    format!("{}.{:06}", v / 1_000_000, v % 1_000_000)
}
