//! The status report (R1.7 criteria 8, 9 and 12): `status(s)` of the
//! dp-core Coordinator machine, with the names that the shell knows for the
//! numbers of the machine.

use dp_core::{
    coord::{self, JobId, State, WorkerId},
    verdict,
};
use dp_formats::{
    cluster::{Job, Offer},
    hash::Hash,
    status::{JobPlace, JobStatus, StatusReport, WorkerStatus},
};

/// What the shell knows of the machine's numbers.
pub trait Names {
    fn worker(&self, worker: WorkerId) -> String;
    fn prover(&self, prover: u64) -> String;
    /// The Job as its Front_End submitted it.
    fn job(&self, job: JobId) -> Option<&Job>;
}

/// A hash as dp-core compares it: four words.
pub fn core_hash(h: Hash) -> verdict::Hash {
    let w = |k: usize| u64::from_be_bytes(h.0[k * 8..k * 8 + 8].try_into().expect("eight bytes"));
    verdict::Hash { w0: w(0), w1: w(1), w2: w(2), w3: w(3) }
}

/// The hash with these words.
pub fn wire_hash(h: verdict::Hash) -> Hash {
    let mut bytes = [0; 32];
    for (place, word) in bytes.chunks_exact_mut(8).zip([h.w0, h.w1, h.w2, h.w3]) {
        place.copy_from_slice(&word.to_be_bytes());
    }
    Hash(bytes)
}

/// The report on `state`. `registry`: the version of the Worker registry in
/// use. Every Job of the machine is there; one that the shell does not know
/// has its number as its name.
pub fn report(state: &State, registry: Option<u64>, names: &impl Names) -> StatusReport {
    let report = coord::status(state);
    StatusReport {
        incarnation: report.incarnation,
        registry,
        workers: report
            .workers
            .iter()
            .map(|w| WorkerStatus {
                worker: names.worker(w.worker),
                connected: w.connected,
                eligible: w.eligible,
                drained: w.drained,
                revoked: w.revoked,
                running: u64::from(w.job.is_some()),
                offers: w
                    .offers
                    .iter()
                    .map(|o| Offer {
                        prover: names.prover(o.prover),
                        binary: wire_hash(o.binary),
                        velocity: o.velocity.unwrap_or(0),
                    })
                    .collect(),
            })
            .collect(),
        jobs: report
            .jobs
            .iter()
            .map(|j| {
                let place = match j.worker {
                    Some(worker) => JobPlace::Running(names.worker(worker)),
                    None if j.no_eligible => JobPlace::NoEligibleWorker,
                    None => JobPlace::Queued,
                };
                match names.job(j.job) {
                    Some(job) => JobStatus {
                        job_id: job.job_id.clone(),
                        goal: job.goal.clone(),
                        goal_hash: job.goal_hash,
                        prover: job.prover.clone(),
                        binaries: job.binaries.clone(),
                        seed: job.seed,
                        micros: job.micros,
                        place,
                    },
                    None => JobStatus {
                        job_id: j.job.to_string(),
                        goal: String::new(),
                        goal_hash: Hash([0; 32]),
                        prover: names.prover(j.prover),
                        binaries: Vec::new(),
                        seed: None,
                        micros: 0,
                        place,
                    },
                }
            })
            .collect(),
        front_ends: report.front_ends as u64,
    }
}
