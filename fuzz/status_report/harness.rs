//! The operator status report (R1.7 criterion 12, R7.10): what the operator's
//! tool reads from a Coordinator that nobody has to trust.
//!
//! - What the parser accepts is the canonical print of the report that it
//!   reads, and reads back to it.
//! - The text rendering has one line for the Cluster, one for each Worker
//!   and one for each Job, whatever the names in the report hold, and no
//!   control character but the line feeds between them.

use dp_formats::{
    cluster::Offer,
    hash::Hash,
    status::{JobPlace, JobStatus, StatusReport, WorkerStatus},
};

pub fn run(data: &[u8]) {
    let Ok(report) = StatusReport::parse(data, crate::LIMIT) else { return };
    let printed = report.print();
    assert_eq!(printed, data, "a status report that is not canonical was accepted");
    assert_eq!(StatusReport::parse(&printed, crate::LIMIT).as_ref(), Ok(&report));
    let text = report.render();
    assert!(text.ends_with('\n'));
    assert_eq!(text.matches('\n').count(), 1 + report.workers.len() + report.jobs.len(), "{text}");
    assert!(!text.chars().any(|c| c.is_control() && c != '\n'), "{text:?}");
}

pub fn report() -> StatusReport {
    let worker = |name: &str, eligible: bool| WorkerStatus {
        worker: name.into(),
        connected: true,
        eligible,
        drained: !eligible,
        revoked: false,
        running: u64::from(eligible),
        offers: vec![Offer { prover: "z3@4.13".into(), binary: Hash([2; 32]), velocity: 1_500_000 }],
    };
    let job = |job_id: &str, seed, place| JobStatus {
        job_id: job_id.into(),
        goal: "a.mlw/T/g".into(),
        goal_hash: Hash([6; 32]),
        prover: "z3@4.13".into(),
        binaries: vec![Hash([2; 32])],
        seed,
        micros: 5_000_000,
        place,
    };
    StatusReport {
        incarnation: 2,
        registry: Some(3),
        workers: vec![worker("w1", true), worker("w2", false)],
        jobs: vec![
            job("s1/7/0", None, JobPlace::Running("w1".into())),
            job("s1/8/0", Some(1), JobPlace::Queued),
            job("s1/9/0", None, JobPlace::NoEligibleWorker),
        ],
        front_ends: 1,
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    let empty = StatusReport { incarnation: 0, registry: None, workers: vec![], jobs: vec![], front_ends: 0 };
    vec![report().print(), empty.print()]
}
