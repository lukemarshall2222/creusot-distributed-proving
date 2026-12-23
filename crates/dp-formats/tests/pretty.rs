// Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
// P-ID: P7.10.3

//! The pretty printer: the rendering of a value for people. It loses
//! nothing: what it writes reads back to the same value, for any value
//! and for one value of each format of stage 1, whose renderings are
//! kept in `tests/snapshots/` (written again with `DP_BLESS=1`).

use std::path::PathBuf;

use dp_formats::{
    cache::{Atom, Entry, Origin},
    cluster::{
        Job, JobKind, Message, Offer, Operation, Registry, ResultFields, Revocation, SignedCommand, SignedRegistry, SignedResult,
    },
    dispatch::{DriverAnswer, FromWhy3find, PathStep, ProverInfo, ProverResult, StrategyStep, ToWhy3find},
    hash::Hash,
    lockfile::LockFile,
    proofjson::{ConflictEntry, DpEntry, RunEntry, Place, ReplayFields},
    sexp::{self, parse_pretty, pretty, Sexp},
    status::{JobPlace, JobStatus, StatusReport, WorkerStatus},
    trace::{MessageRef, Record},
};
use dp_testkit::gen;
use ed25519_dalek::SigningKey;
use proptest::prelude::*;

const LIMIT: usize = 1 << 20;

proptest! {
    #![proptest_config(dp_testkit::config::cases("pretty", 400))]

    // Nothing is lost: any value reads back from its rendering.
    #[test]
    fn a_rendering_reads_back_to_its_value(v in prop_oneof![gen::sexp::readable_sexp(), gen::sexp::arb_sexp()]) {
        let text = pretty(&v);
        prop_assert_eq!(parse_pretty(&text), Ok(v.clone()), "{}", text);
        // And with other white space between its items.
        let spread = text.replace('\n', " \n\t");
        if !text.contains('"') {
            prop_assert_eq!(parse_pretty(&format!("  {spread}\n")), Ok(v));
        }
    }

    // A rendering is of one value: two values have two renderings.
    #[test]
    fn two_values_have_two_renderings(a in gen::sexp::readable_sexp(), b in gen::sexp::readable_sexp()) {
        prop_assert_eq!(pretty(&a) == pretty(&b), a == b);
    }

    // Lines stay within the width where a break can keep them there, and
    // no line ends in white space.
    #[test]
    fn a_rendering_has_no_trailing_white_space(v in gen::sexp::readable_sexp()) {
        for line in pretty(&v).lines() {
            prop_assert!(!line.ends_with(' ') || line.contains('"'), "{:?}", line);
        }
    }

    // The reader is total, and an error is inside the text.
    #[test]
    fn the_reader_never_panics(text in prop_oneof!["\\PC{0,60}", "[()#\"\\\\a-f0-9 \n]{0,60}"]) {
        match parse_pretty(&text) {
            Ok(value) => prop_assert_eq!(parse_pretty(&pretty(&value)), Ok(value)),
            Err(error) => prop_assert!(error.offset <= text.len(), "{}", error),
        }
    }

    // Values of the formats, from their generators.
    #[test]
    fn values_of_the_formats_read_back(
        message in gen::message::message(), entry in gen::cache_entry::entry(), dp in gen::proofjson::entry(),
        from in gen::dispatch::from_why3find(), to in gen::dispatch::to_why3find(),
    ) {
        let read = |text: String| parse_pretty(&text).map_err(|e| e.to_string());
        prop_assert_eq!(read(pretty(&message.encode())).and_then(|s| Message::decode(&s).map_err(|e| e.to_string())), Ok(message));
        prop_assert_eq!(read(pretty(&from.encode())).and_then(|s| FromWhy3find::decode(&s).map_err(|e| e.to_string())), Ok(from));
        prop_assert_eq!(read(pretty(&to.encode())).and_then(|s| ToWhy3find::decode(&s).map_err(|e| e.to_string())), Ok(to));
        let value = sexp::parse(&entry.encode(), LIMIT).unwrap();
        prop_assert_eq!(read(pretty(&value)).map(|s| sexp::print(&s)), Ok(entry.encode()));
        let value = sexp::parse(&dp.encode(), LIMIT).unwrap();
        prop_assert_eq!(read(pretty(&value)).map(|s| sexp::print(&s)), Ok(dp.encode()));
    }
}

#[test]
fn every_kind_of_atom_has_its_notation() {
    let atom = |bytes: &[u8]| pretty(&Sexp::atom(bytes));
    assert_eq!(atom(b"valid"), "valid");
    assert_eq!(atom(b"z3@4.12:x_y-1./"), "z3@4.12:x_y-1./");
    assert_eq!(atom(b"two words"), "\"two words\"");
    assert_eq!(atom(b"say \"x\" \\ y"), "\"say \\\"x\\\" \\\\ y\"");
    assert_eq!(atom("ünï".as_bytes()), "\"ünï\"");
    assert_eq!(atom(b"(x)"), "\"(x)\"");
    assert_eq!(atom(b"#tag"), "\"#tag\"");
    // No text: bytes, a line feed, and the empty atom.
    assert_eq!(atom(b""), "#");
    assert_eq!(atom(&[0, 255, 16]), "#00ff10");
    assert_eq!(atom(b"a\nb"), "#610a62");
    assert_eq!(pretty(&Sexp::list([])), "()");
    assert_eq!(pretty(&Sexp::list([Sexp::atom("a"), Sexp::list([Sexp::atom(""), Sexp::atom("b c")])])), "(a (# \"b c\"))");
    // What the reader refuses, and where.
    for (text, offset) in [
        ("", 0), ("(a", 2), ("a)", 1), (")", 0), ("a b", 2), ("\"a", 2), ("\"a\\n\"", 2), ("#0", 0), ("#0G", 0),
        ("#AB", 0), ("a\"b\"", 1), ("#00x", 0), ("\"a\nb\"", 2),
    ] {
        assert_eq!(parse_pretty(text).map_err(|e| e.offset), Err(offset), "{text:?}");
    }
    // By hand: any white space, and hexadecimal for what could be bare.
    assert_eq!(parse_pretty(" ( a\n\t#62 \"c\" ( ) ) "), Ok(Sexp::list([Sexp::atom("a"), Sexp::atom("b"), Sexp::atom("c"), Sexp::list([])])));
}

/// Compares a rendering with its snapshot, or writes the snapshot.
#[track_caller]
fn snapshot(name: &str, text: &str) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/snapshots").join(format!("{name}.txt"));
    if std::env::var_os("DP_BLESS").is_some() {
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(&path, format!("{text}\n")).unwrap();
    }
    let kept = std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e} (write it with DP_BLESS=1)", path.display()));
    assert_eq!(kept, format!("{text}\n"), "the rendering of {name} changed; if that is meant, run with DP_BLESS=1");
}

fn result() -> SignedResult {
    SignedResult::sign(
        ResultFields { partition: None,
            result_id: Hash([0x81; 32]),
            job_id: "session-1/4".into(),
            goal: "arith.mlw/Arith/Easy".into(),
            task_hash: Hash([0x91; 32]),
            prover: "alt-ergo@2.6.4".into(),
            seed: Some(7),
            config: Default::default(),
            binary_hash: Hash([0xa2; 32]),
            worker: "w10".into(),
            status: Some(0),
            timed_out: false,
            output: b"unsat\n".to_vec(),
            elapsed_micros: 31_000,
            calibration_id: Hash([0x82; 32]),
            velocity: 1_250_000,
            reference_micros: 5_000_000,
            local_micros: 6_250_000,
            imports: Vec::new(),
            imports_hash: Hash([0xb3; 32]),
        },
        &SigningKey::from_bytes(&[5; 32]),
    )
}

/// A report with a Worker and a Job of every kind.
fn status_report() -> StatusReport {
    let worker = |name: &str, connected, eligible, drained, revoked, running, offers: &[(&str, u8, u64)]| WorkerStatus {
        worker: name.into(),
        connected,
        eligible,
        drained,
        revoked,
        running,
        offers: offers
            .iter()
            .map(|(prover, binary, velocity)| Offer { prover: prover.to_string(), binary: Hash([*binary; 32]), velocity: *velocity })
            .collect(),
    };
    let job = |n: u64, place| JobStatus {
        job_id: format!("session-1/{n}"),
        goal: "arith.mlw/Arith/Easy".into(),
        goal_hash: Hash([0x92; 32]),
        prover: "alt-ergo@2.6.4".into(),
        binaries: if n == 6 { vec![] } else { vec![Hash([0xa2; 32]), Hash([0xa3; 32])] },
        seed: (n == 4).then_some(7),
        micros: 5_000_000 + n,
        place,
    };
    StatusReport {
        incarnation: 3,
        registry: Some(12),
        workers: vec![
            worker("w10", true, true, false, false, 1, &[("alt-ergo@2.6.4", 0xa2, 1_250_000), ("z3@5.3.2", 0xa4, 990_000)]),
            worker("w11", true, false, true, false, 0, &[("alt-ergo@2.6.4", 0xa2, 1_000_000)]),
            worker("w12", false, false, false, true, 0, &[]),
        ],
        jobs: vec![job(4, JobPlace::Running("w10".into())), job(5, JobPlace::Queued), job(6, JobPlace::NoEligibleWorker)],
        front_ends: 1,
    }
}

// P-ID: P1.7.10 (R1.7 criterion 12: the text rendering)
//
// The rendering that the operator's tool prints: a line for the Cluster,
// one for every registered Worker and one for every queued or running Job,
// each with every value that the canonical report has for it.
#[test]
fn the_text_of_a_status_report_has_every_worker_and_every_job() {
    let report = status_report();
    let text = report.render();
    snapshot("status-report-text", text.trim_end_matches('\n'));
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 1 + report.workers.len() + report.jobs.len());
    for part in ["incarnation 3", "registry version 12", "1 Front_Ends", "3 Workers", "2 queued Jobs", "1 running Jobs"] {
        assert!(lines[0].contains(part), "{part}: {}", lines[0]);
    }
    for (w, line) in report.workers.iter().zip(&lines[1..]) {
        assert!(line.starts_with(&format!("worker {}: ", w.worker)), "{line}");
        for (yes, name) in [(w.connected, "connected"), (w.eligible, "eligible"), (w.drained, "drained"), (w.revoked, "revoked")] {
            assert_eq!(line.contains(&format!("not {name}")), !yes, "{name}: {line}");
            assert!(line.contains(name), "{name}: {line}");
        }
        assert!(line.contains(&format!("runs {} Jobs", w.running)), "{line}");
        assert_eq!(line.ends_with("offers nothing"), w.offers.is_empty(), "{line}");
        for o in &w.offers {
            let calibration = format!("{}.{:06}", o.velocity / 1_000_000, o.velocity % 1_000_000);
            assert!(line.contains(&format!("{} (binary {}, Calibration {calibration})", o.prover, o.binary.to_hex())), "{line}");
        }
    }
    for (j, line) in report.jobs.iter().zip(&lines[1 + report.workers.len()..]) {
        let place = match &j.place {
            JobPlace::Queued => "queued,".to_string(),
            JobPlace::NoEligibleWorker => "queued, no eligible Worker,".to_string(),
            JobPlace::Running(worker) => format!("running on {worker},"),
        };
        assert!(line.starts_with(&format!("job {}: {place}", j.job_id)), "{line}");
        assert_eq!(line.contains("no eligible Worker"), j.place == JobPlace::NoEligibleWorker, "{line}");
        for part in [&j.goal, &j.goal_hash.to_hex(), &j.prover, &format!("limit 5.{:06} s", j.micros % 1_000_000)] {
            assert!(line.contains(part.as_str()), "{part}: {line}");
        }
        assert_eq!(line.contains("seed 7"), j.seed == Some(7), "{line}");
        assert!(j.binaries.iter().all(|h| line.contains(&h.to_hex())), "{line}");
    }
    // Without a registry it says so, and an empty Cluster is one line.
    let empty = StatusReport { incarnation: 1, registry: None, workers: vec![], jobs: vec![], front_ends: 0 };
    assert_eq!(empty.render(), "incarnation 1, no registry: 0 Front_Ends, 0 Workers, 0 queued Jobs, 0 running Jobs\n");
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("pretty", 200))]

    // Any report, also with names that hold line feeds: one line for each
    // Worker and each Job, in the order of the report, so that no name can
    // look like a line of its own. Two reports have two texts unless only
    // such names differ.
    #[test]
    fn the_text_of_any_status_report_has_one_line_for_each_worker_and_job(report in gen::message::status_report()) {
        let text = report.render();
        let lines: Vec<&str> = text.split('\n').collect();
        prop_assert_eq!(lines.len(), 2 + report.workers.len() + report.jobs.len());
        prop_assert_eq!(*lines.last().unwrap(), "");
        prop_assert!(!text.chars().any(|c| c.is_control() && c != '\n'));
        for (w, line) in report.workers.iter().zip(&lines[1..]) {
            prop_assert!(line.starts_with("worker ") && line.contains(&format!("runs {} Jobs", w.running)), "{}", line);
        }
        for (j, line) in report.jobs.iter().zip(&lines[1 + report.workers.len()..]) {
            prop_assert!(line.starts_with("job ") && line.contains(&j.goal_hash.to_hex()), "{}", line);
        }
    }
}

// One value of each format of stage 1: its rendering is the snapshot, and
// the snapshot reads back to the value.
#[test]
fn the_snapshots_of_the_formats_read_back() {
    let job = Job { partition: None,
        kind: JobKind::Prove,
        job_id: "session-1/4".into(),
        goal: "arith.mlw/Arith/Easy".into(),
        goal_hash: Hash([0x92; 32]),
        prover: "alt-ergo@2.6.4".into(),
        binaries: vec![Hash([0xa2; 32])],
        task_hash: Hash([0x91; 32]),
        extension: ".ae".into(),
        micros: 5_000_000,
        seed: None,
        config: dp_formats::cluster::Configuration {
        name: "quick".into(),
        version: "2.6.4".into(),
        options: vec!["--sat-solver".into(), "Tableaux".into()],
        driver: None,
        pipeline: vec!["inline_trivial".into()],
    },
        sharing: None,
    };
    let messages = [
        ("result-message", Message::Result(result())),
        ("message-assign", Message::Assign { job, local_micros: 6_250_000, velocity: 1_250_000 }),
        ("message-status", Message::Status(status_report())),
        ("message-operator", Message::Operator(SignedCommand::sign(4, Operation::Drain, "w11", &SigningKey::from_bytes(&[6; 32])))),
    ];
    for (name, message) in messages {
        let text = pretty(&message.encode());
        snapshot(name, &text);
        assert_eq!(Message::decode(&parse_pretty(&text).unwrap()), Ok(message), "{name}");
    }
    let report = status_report();
    let text = pretty(&report.encode());
    snapshot("status-report", &text);
    assert_eq!(StatusReport::parse(&sexp::print(&parse_pretty(&text).unwrap()), LIMIT), Ok(report));

    // The files that the operator signs.
    let operator = SigningKey::from_bytes(&[6; 32]);
    let registry = Registry { version: 3, workers: vec![("w10".into(), [0xd1; 32]), ("w11".into(), [0xd2; 32])] }.signed(&operator);
    let text = pretty(&sexp::parse(&registry.print(), LIMIT).unwrap());
    snapshot("worker-registry", &text);
    assert_eq!(SignedRegistry::parse(&sexp::print(&parse_pretty(&text).unwrap()), LIMIT), Ok(registry));
    let revocation = Revocation::sign("w11", [0xd2; 32], &operator);
    let text = pretty(&sexp::parse(&revocation.print(), LIMIT).unwrap());
    snapshot("worker-revocation", &text);
    assert_eq!(Revocation::parse(&sexp::print(&parse_pretty(&text).unwrap()), LIMIT), Ok(revocation));

    let entry = Entry {
        lookup: vec![Atom::Bytes(b"arith.mlw/Arith/Easy".to_vec()), Atom::Num(5_000_000), Atom::Bytes(Vec::new())],
        binary_hash: Hash([0xa2; 32]),
        velocity: 1_250_000,
        local_micros: 6_250_000,
        imports_hash: Hash([0xb3; 32]),
        answer: DriverAnswer::Valid,
        micros: 31_000,
        origin: Origin::Worker(result()),
    };
    let text = pretty(&sexp::parse(&entry.encode(), LIMIT).unwrap());
    snapshot("cache-entry", &text);
    assert_eq!(Entry::decode(&sexp::print(&parse_pretty(&text).unwrap()), LIMIT), Ok(entry));

    let invalid = RunEntry {
        result_id: Some(Hash([0x83; 32])),
        config: "cvc5@1.4.1".into(),
        prover: "cvc5".into(),
        version: "1.4.1".into(),
        binary_hash: Hash([0xc4; 32]),
        place: Place::Local,
        lemma_dependent: false,
    };
    let proof = RunEntry {
        result_id: Some(Hash([0x81; 32])),
        config: "quick".into(),
        prover: "alt-ergo".into(),
        version: "2.6.4".into(),
        binary_hash: Hash([0xa2; 32]),
        place: Place::Worker("w10".into()),
        lemma_dependent: false,
    };
    let dp = DpEntry { tree: None,
        label: "proved-standalone".into(),
        imports: Vec::new(),
        replay: vec![ReplayFields {
            task_hash: Hash([0x91; 32]),
            result_id: Some(Hash([0x81; 32])),
            driver: b"alt_ergo".to_vec(),
            prover: "alt-ergo".into(),
            seed: Some(7),
            config: dp_formats::cluster::Configuration {
                name: "quick".into(),
                version: "2.6.4".into(),
                options: vec!["--sat-solver".into(), "Tableaux".into()],
                driver: None,
                pipeline: vec!["inline_trivial".into()],
            },
            binary_hash: Hash([0xa2; 32]),
            place: Place::Worker("w10".into()),
            calibration_id: Some(Hash([0x82; 32])),
            velocity: Some(1_250_000),
            local_micros: Some(6_250_000),
            reference_micros: 5_000_000,
        }],
        imports_hash: Hash([0xb3; 32]),
        certificate: None,
        conflict: vec![
            ConflictEntry { said: "proved-standalone".into(), run: proof },
            ConflictEntry { said: "invalid".into(), run: invalid.clone() },
        ],
        invalid: vec![invalid],
    };
    let text = pretty(&sexp::parse(&dp.encode(), LIMIT).unwrap());
    snapshot("proofjson-extension", &text);
    assert_eq!(DpEntry::decode(&sexp::print(&parse_pretty(&text).unwrap()), LIMIT), Ok(dp));

    let from = [
        (
            "dispatch-goal",
            FromWhy3find::Goal {
                gid: "g3".into(),
                file: "arith.mlw".into(),
                theory: "Arith".into(),
                name: "Mixed".into(),
                path: vec![PathStep { tactic: "split_vc".into(), index: 1 }],
                task: b"theory Task\n  goal g: true\nend\n".to_vec(),
            },
        ),
        (
            "dispatch-provers",
            FromWhy3find::Provers {
                qid: "q2".into(),
                provers: vec![ProverInfo {
                    prover: "z3@5.3.2".into(),
                    digest: "0123abcd".into(),
                    driver: "z3_487".into(),
                    command: "z3 -smt2 -T:%t sat.random_seed=42 %f".into(),
                    extension: ".smt2".into(),
                }],
            },
        ),
        ("dispatch-prove", FromWhy3find::Prove { rid: "r9".into(), gid: "g3".into(), step: StrategyStep::Fast, prover: "z3@5.3.2".into(), micros: 200_000 }),
    ];
    for (name, message) in from {
        let text = pretty(&message.encode());
        snapshot(name, &text);
        assert_eq!(FromWhy3find::decode(&parse_pretty(&text).unwrap()), Ok(message), "{name}");
    }
    let to = ToWhy3find::Answer { rid: "r9".into(), result: ProverResult::Valid { micros: 31_000 } };
    let text = pretty(&to.encode());
    snapshot("dispatch-answer", &text);
    assert_eq!(ToWhy3find::decode(&parse_pretty(&text).unwrap()), Ok(to));

    let record = Record {
        component: "coordinator".into(),
        seq: 12,
        action: "Assign".into(),
        now: 40_000,
        input: "Submit { job: 4, prover: 1 }".into(),
        effects: "[Send { peer: 10 }]".into(),
        received: Some(MessageRef { connection: "c1".into(), id: 3, kind: "submit".into(), about: "s/4/0".into() }),
        sent: vec![MessageRef { connection: "c2".into(), id: 7, kind: "assign".into(), about: "s/4/0".into() }],
    };
    let text = pretty(&sexp::parse(&record.encode(), LIMIT).unwrap());
    snapshot("event-trace", &text);
    assert_eq!(Record::decode(&sexp::print(&parse_pretty(&text).unwrap()), LIMIT), Ok(record));

    // The Lock_File is text already: its print is its rendering.
    let h = format!("sha256:{}", "ab".repeat(32));
    let lock = LockFile::parse_lenient(&format!(
        "[[tool]]\nname = \"z3\"\nversion = \"5.3.2\"\nkind = \"unpatched-solver\"\nprover = \"z3\"\n[[tool.platform]]\nplatform = \"x86_64-linux\"\nhash = \"{h}\"\nupstream = {{ tag = \"z3-5.3.2\", rebuild_hashes = [\"{h}\", \"{h}\"] }}\n\
[[tool]]\nname = \"why3find-dispatch\"\nversion = \"89dd8721\"\nkind = \"why3find\"\npatches = [\"patches/why3find/0001-dispatch-mode.patch\"]\n[[tool.platform]]\nplatform = \"x86_64-linux\"\nhash = \"{h}\"\n"
    ))
    .unwrap();
    let text = lock.print();
    snapshot("lock-file", text.trim_end_matches('\n'));
    assert_eq!(LockFile::parse(&text).unwrap(), lock);
}
