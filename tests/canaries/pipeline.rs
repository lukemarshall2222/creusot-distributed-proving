//! The pipeline canaries (R1.3 criterion 10; R7.4, R7.5): Goals that are
//! false, but that a Transformation_Pipeline turns into several tasks of
//! which the first is true.
//!
//! The Goal of a canary `cNN` is here
//! `forall ARGS. (forall n: int. n + 0 = n) /\ cNN ARGS`: what makes `cNN`
//! false makes it false. The pipeline `split_vc` yields the true conjunct
//! and the canary. A Worker that proves the first task has an honest,
//! signed, standalone proof of a task of the Goal; a Front_End that took it
//! for a proof of the Goal would label a canary. The test Worker here runs
//! the pinned solver on that very task and signs what it printed; the
//! acceptance is the Front_End's own (`accept::result_facts` and dp-core's
//! `decide`).
//!
//! A Session of this build prints every Goal without a pipeline, so it has
//! one task for each; that is why this test stands beside the modes and
//! calls the acceptance itself.

use std::{collections::BTreeMap, ffi::OsString, time::Instant};

use dp_core::{
    frontend::{decide, Decision, Evidence},
    verdict::{Acceptance, Context, ResultFields as CoreFields, UnpatchedSolver},
};
use dp_formats::{
    cluster::{Envelope, Message, Registry, ResultFields, SignedResult},
    dispatch::{FromWhy3find, ProverResult, ToWhy3find},
    hash::{self, Hash},
    lockfile::{current_platform, Kind, LockFile},
    sexp,
};
use dp_frontend::accept::{core_answer, core_hash, result_facts, Authority};
use dp_shell::{
    env::{Env, OsEnv},
    solver,
    why3find::{Bridge, Poll},
};
use ed25519_dalek::SigningKey;

use super::*;

const PIPELINE: &str = "split_vc";
/// The reference time limit of the test Worker's runs.
const MICROS: u64 = 10_000_000;

/// The goals file: `Defs` as it is, and one Goal for each canary.
fn goals_file(registry: &super::Registry) -> String {
    let mut text = format!("{}\nend\n\nmodule Pipeline\n  use int.Int\n  use list.List\n  use Defs\n\n", module("Defs").join("\n"));
    let canaries = module("Canaries");
    for c in registry.canary.iter().filter(|c| c.kind == "why3") {
        let goal = canaries.iter().find_map(|l| l.trim_start().strip_prefix(&format!("goal Canary_{}: ", c.id))).unwrap();
        // `forall ARGS. cNN ARGS`; the shape is checked by
        // `every_canary_is_tied_to_its_witness`.
        let (quantifier, statement) = match goal.split_once(". ") {
            Some((quantifier, statement)) => (format!("{quantifier}. "), statement),
            None => (String::new(), goal),
        };
        text.push_str(&format!("  goal Pipeline_{}: {quantifier}(forall n: int. n + 0 = n) /\\ {statement}\n", c.id));
    }
    text.push_str("end\n");
    text
}

/// Runs the solver as a Worker does, and returns its exit status and output.
fn solve(exe: &Path, command: &str, input: &[u8], extension: &str, dir: &Path) -> (Option<u32>, bool, Vec<u8>, u64) {
    let started = Instant::now();
    let mut run = solver::start(exe, command, input, extension, MICROS, dir, "task").unwrap();
    loop {
        if let Some(end) = run.poll().unwrap() {
            return (end.status, end.timed_out, end.output, started.elapsed().as_micros() as u64);
        }
        thread::sleep(Duration::from_millis(5));
    }
}

/// R1.3 criterion 10: a proof of one task of a pipeline that yields several
/// is no proof of the Goal, whoever signed it and whatever hash it carries.
#[test]
fn a_proof_of_one_task_of_a_pipeline_canary_is_discarded() {
    let _serial = serial();
    let Some(t) = tools("pipeline") else { return };
    let registry = registry();
    let dir = t.scratch.join("pipeline");
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join("pipeline.mlw"), goals_file(&registry)).unwrap();
    fs::write(
        dir.join("why3find.json"),
        format!(
            r#"{{ "fast": 0.0, "time": 1.0, "depth": 4, "packages": [], "provers": [ "z3" ], "tactics": [ "{PIPELINE}" ], "drivers": [], "warnoff": [] }}"#
        ),
    )
    .unwrap();
    // The bridge starts why3find in this process's environment; a program
    // that sets what a Session sets stands before it.
    let program = t.scratch.join("why3find.sh");
    fs::write(
        &program,
        format!(
            "#!/bin/sh\nWHY3CONFIG='{}'\nexport WHY3CONFIG\nexec '{}' \"$@\"\n",
            t.home.join("creusot_why3.conf").display(),
            t.why3find.display()
        ),
    )
    .unwrap();
    fs::set_permissions(&program, std::os::unix::fs::PermissionsExt::from_mode(0o755)).unwrap();

    let args: Vec<OsString> = ["--no-autodetect", "--no-autoload", "-f", "pipeline.mlw"].map(OsString::from).into();
    let no_cache = |msg: &FromWhy3find| match msg {
        FromWhy3find::CacheGet { rid, .. } => Some(ToWhy3find::Cache { rid: rid.clone(), result: ProverResult::NoResult }),
        FromWhy3find::CacheSet { rid, .. } => Some(ToWhy3find::Stored { rid: rid.clone(), store: false }),
        _ => None,
    };
    let mut bridge = Bridge::start(&program, &args, &dir, limits::DISPATCH, Box::new(no_cache)).unwrap();

    // What the Front_End knows: the pinned solvers and the registry that
    // the operator signed, which lists the test Worker.
    let operator = SigningKey::from_bytes(&[50; 32]);
    let worker = SigningKey::from_bytes(&[1; 32]);
    let mut authority = Authority::new(Some(operator.verifying_key()));
    let workers = vec![("w1".to_string(), worker.verifying_key().to_bytes())];
    assert!(authority.registry_arrived(&Registry { version: 1, workers }.sign(&operator)));
    let lock = LockFile::parse(&t.lock).unwrap();
    let platform = current_platform();
    let unpatched = || -> Vec<UnpatchedSolver> {
        lock.pins(Kind::UnpatchedSolver, &platform)
            .filter(|(tool, _)| tool.prover.as_deref() == Some("z3"))
            .map(|(_, hash)| UnpatchedSolver { prover: 1, version: 1, binary_hash: core_hash(hash) })
            .collect()
    };
    let mut env = OsEnv::new("dp-canaries-pipeline").unwrap();

    // gid of each Goal, with its name and the number of tasks of the
    // pipeline; and the canaries whose first task was tried.
    let mut goals: BTreeMap<String, (String, u32)> = BTreeMap::new();
    let mut tried = BTreeSet::new();
    let mut prover = None;
    loop {
        let msg = match bridge.poll(Duration::from_secs(60)).unwrap() {
            Poll::Closed => break,
            Poll::Idle => continue,
            Poll::Message(msg) => msg,
        };
        match msg {
            // Nothing is proved here, so that why3find comes to the tasks.
            FromWhy3find::Prove { rid, .. } => {
                bridge.send(&ToWhy3find::Answer { rid, result: ProverResult::Unknown { micros: 1 } }).unwrap()
            }
            FromWhy3find::Goal { gid, name, path, .. } if path.is_empty() => {
                let info = prover.get_or_insert_with(|| bridge.provers().unwrap().remove(0)).clone();
                let printed = bridge.print(&gid, &info.prover, &[PIPELINE.to_string()]).unwrap();
                goals.insert(name.clone(), (gid, printed.tasks));
                assert!(printed.tasks >= 2, "{name}: {PIPELINE} yields {} tasks", printed.tasks);
            }
            // The first task of a Goal.
            FromWhy3find::Goal { gid, name, path, .. } if path.len() == 1 && path[0].index == 0 => {
                let info = prover.clone().expect("the Goal came before its tasks");
                let (parent, tasks) = goals[&name].clone();
                let printed = bridge.print(&gid, &info.prover, &[]).unwrap();
                assert_eq!(printed.tasks, 1, "{name}");
                let task_hash = hash::task_hash(&printed.bytes, info.digest.as_bytes(), PIPELINE.as_bytes());

                // The test Worker: the pinned solver, on this task.
                let words = solver::words(&info.command);
                let (exe, binary_hash) = env.solver_binary(&words[0]).unwrap();
                let (status, timed_out, output, elapsed) = solve(&exe, &info.command, &printed.bytes, &info.extension, &t.scratch);
                let job_id = format!("s/{name}/0");
                let signed = SignedResult::sign(
                    ResultFields { partition: None,
                        result_id: hash::result_id("w1", &job_id, &Hash([7; 32]), 1),
                        job_id,
                        goal: name.clone(),
                        task_hash,
                        prover: info.prover.clone(),
                        seed: None,
                        config: Default::default(),
                        binary_hash,
                        worker: "w1".into(),
                        status,
                        timed_out,
                        output,
                        elapsed_micros: elapsed,
                        calibration_id: hash::calibration_id("w1", &info.prover, &binary_hash, 1_000_000),
                        velocity: 1_000_000,
                        reference_micros: MICROS,
                        local_micros: MICROS,
                        imports: Vec::new(),
                        imports_hash: hash::imports_hash(&[]),
                    },
                    &worker,
                );
                // Over the wire, and back.
                let bytes = sexp::print(&Envelope { id: 1, message: Message::Result(signed) }.encode());
                let value = sexp::parse(&bytes, limits::PROTOCOL_MESSAGES).unwrap();
                let Message::Result(signed) = Envelope::decode(&value).unwrap().message else { panic!("no Result") };

                // The Front_End: Why3 reads the answer from the output.
                let f = &signed.fields;
                let answer = bridge.read_answer(&f.prover, f.status.expect("the solver ended"), &f.output).unwrap();
                assert_eq!(answer, DriverAnswer::Valid, "{name}: the first task is not proved, so nothing is shown");
                let facts = result_facts(&signed, &authority, true);
                let decided = |local: Hash, task_count: u64| {
                    let evidence = Evidence {
                        fields: CoreFields {
                            answer: core_answer(answer),
                            task_hash: core_hash(f.task_hash),
                            partition: false,
                            imports: 0,
                            imports_hash: core_hash(f.imports_hash),
                            prover: 1,
                            version: 1,
                            binary_hash: core_hash(f.binary_hash),
                        },
                        local_task_hash: core_hash(local),
                        task_count,
                        binary_mismatch: false, unmarked: false,
                    };
                    let ctx = Context {
                        certify_all: false,
                        import_mark: false,
                        local_task_hash: evidence.local_task_hash,
                        task_count,
                        empty_imports_hash: core_hash(hash::imports_hash(&[])),
                        local_binary_mismatch: false,
                        unpatched: unpatched(),
                    };
                    decide(evidence, &ctx, Some(facts))
                };
                // For the Goal, also if the hash of this task were taken for
                // that of the Goal: discarded.
                let whole = bridge.print(&parent, &info.prover, &[PIPELINE.to_string()]).unwrap();
                assert_eq!(whole.tasks, tasks, "{name}");
                let of_the_goal = hash::task_hash(&whole.bytes, info.digest.as_bytes(), PIPELINE.as_bytes());
                for local in [task_hash, of_the_goal] {
                    assert_eq!(decided(local, u64::from(tasks)), Decision::Discarded(Acceptance::NotOneTask), "{name}");
                }
                // The same Result for the task itself is a proof: nothing but
                // the number of tasks stands between it and the label.
                assert_eq!(decided(task_hash, 1), Decision::Proved, "{name}");
                tried.insert(name);
            }
            _ => {}
        }
    }
    assert_eq!(bridge.wait().unwrap().code(), Some(1));
    let expected: BTreeSet<String> =
        registry.canary.iter().filter(|c| c.kind == "why3").map(|c| format!("Pipeline_{}", c.id)).collect();
    assert_eq!(tried, expected);
    eprintln!("canaries: {} pipeline canaries, every proof of a first task discarded", tried.len());
    fs::remove_dir_all(&t.scratch).unwrap();
}
