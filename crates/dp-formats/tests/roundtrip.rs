// Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
// P-ID: P7.10.1, P7.10.2, P7.10.3, P7.10.4, P7.10.6, P7.10.7, P7.10.9
// Feature: creusot-distributed-proving, Property 38: The corpus is exact, deterministic and complete
// P-ID: P6.1.3

//! The laws of the Format_Codec, for every format of stage 1 in one place:
//! the canonical S-expression, the protocol messages (the Result message
//! among them) with their identifiers, the operator status report, the
//! Worker registry and the revocations, the Result_Cache entry, the
//! `proof.json` extension, the two directions of `dispatch`, the event
//! trace record, the Lock_File, and the metadata and the exclusion list
//! of a corpus release (P6.1.3), the Provenance_Record and the Lemma
//! message (P3.2.6). The Lemma term (P3.3.4), whose text a solver writes,
//! and the project configuration `dp.toml`, which
//! people write, has laws of its own below.
//!
//! For any value v and any input t of a format:
//!
//! - `parse(print(v)) = v`, and `print(parse(print(v))) = print(v)`;
//! - if `parse(t)` succeeds, then `print(parse(t)) = t` (only the
//!   canonical form is accepted) and `parse(print(parse(t))) = parse(t)`;
//! - `parse` ends without a panic on any bytes, and an error that names
//!   an offset names one within the input;
//! - an input longer than the size limit is refused, and one that is
//!   exactly as long is not;
//! - bytes after a complete value are refused, and an item that is there
//!   twice is never ignored.

use std::fmt::Debug;

use dp_formats::{
    cache::Entry,
    cjson::{self, Json},
    cluster::{Envelope, Message, Revocation, SignedRegistry},
    corpus::{Exclusions, Metadata},
    dispatch::{FromWhy3find, ToWhy3find},
    dptoml::ProjectConfig,
    lemma,
    lockfile::LockFile,
    proofjson::DpEntry,
    provenance::{LemmaMessage, ProvenanceRecord},
    partition::{self, Node, PartitionTree},
    solver_channel::{self, ChannelMessage},
    sexp::{self, Sexp},
    status::StatusReport,
    trace::{MessageRef, Record},
};
use dp_testkit::gen;
use proptest::prelude::*;
use proptest::strategy::ValueTree;
use proptest::test_runner::{TestCaseError, TestRunner};

const LIMIT: usize = 1 << 20;

/// One format: how a value is printed and how bytes are read.
struct Format<V> {
    name: &'static str,
    print: fn(&V) -> Vec<u8>,
    parse: fn(&[u8], usize) -> Result<V, String>,
    /// The parser takes a size limit.
    limited: bool,
}

fn through_sexp<V>(bytes: &[u8], limit: usize, decode: impl Fn(&Sexp) -> Result<V, String>) -> Result<V, String> {
    decode(&sexp::parse(bytes, limit).map_err(|e| e.to_string())?)
}

const SEXP: Format<Sexp> =
    Format { name: "canonical-sexp", print: |v| sexp::print(v), parse: |b, l| sexp::parse(b, l).map_err(|e| e.to_string()), limited: true };
const MESSAGE: Format<Message> = Format {
    name: "protocol-messages",
    print: |v| sexp::print(&v.encode()),
    parse: |b, l| through_sexp(b, l, |s| Message::decode(s).map_err(|e| e.to_string())),
    limited: true,
};
const ENVELOPE: Format<Envelope> = Format {
    name: "protocol-messages (with the identifier)",
    print: |v| sexp::print(&v.encode()),
    parse: |b, l| through_sexp(b, l, |s| Envelope::decode(s).map_err(|e| e.to_string())),
    limited: true,
};
const STATUS: Format<StatusReport> = Format {
    name: "status-report",
    print: |v| v.print(),
    parse: |b, l| StatusReport::parse(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const REGISTRY: Format<SignedRegistry> = Format {
    name: "worker-registry",
    print: |v| v.print(),
    parse: |b, l| SignedRegistry::parse(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const REVOCATION: Format<Revocation> = Format {
    name: "worker-registry (revocation)",
    print: |v| v.print(),
    parse: |b, l| Revocation::parse(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const CACHE: Format<Entry> =
    Format { name: "cache-entry", print: |v| v.encode(), parse: |b, l| Entry::decode(b, l).map_err(|e| e.to_string()), limited: true };
const PROOFJSON: Format<DpEntry> = Format {
    name: "proofjson-extension",
    print: |v| v.encode(),
    parse: |b, l| DpEntry::decode(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const FROM_WHY3FIND: Format<FromWhy3find> = Format {
    name: "dispatch (from why3find)",
    print: |v| sexp::print(&v.encode()),
    parse: |b, l| through_sexp(b, l, |s| FromWhy3find::decode(s).map_err(|e| e.to_string())),
    limited: true,
};
const TO_WHY3FIND: Format<ToWhy3find> = Format {
    name: "dispatch (to why3find)",
    print: |v| sexp::print(&v.encode()),
    parse: |b, l| through_sexp(b, l, |s| ToWhy3find::decode(s).map_err(|e| e.to_string())),
    limited: true,
};
const TRACE: Format<Record> =
    Format { name: "event-trace", print: |v| v.encode(), parse: |b, l| Record::decode(b, l).map_err(|e| e.to_string()), limited: true };
const LOCK: Format<LockFile> = Format {
    name: "lock-file",
    print: |v| v.print().into_bytes(),
    parse: |b, _| LockFile::parse(std::str::from_utf8(b).map_err(|e| e.to_string())?).map_err(|e| e.to_string()),
    limited: false,
};

const CORPUS_METADATA: Format<Metadata> = Format {
    name: "corpus-metadata",
    print: |v| v.encode(),
    parse: |b, l| Metadata::decode(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const CORPUS_EXCLUSIONS: Format<Exclusions> = Format {
    name: "corpus-exclusions",
    print: |v| v.encode(),
    parse: |b, l| Exclusions::decode(b, l).map_err(|e| e.to_string()),
    limited: true,
};

const CJSON: Format<Json> = Format {
    name: "canonical-json",
    print: |v| cjson::print(v).into_bytes(),
    parse: |b, l| cjson::parse_canonical(b, l).map_err(|e| e.to_string()),
    limited: true,
};

const PROVENANCE: Format<ProvenanceRecord> = Format {
    name: "provenance-record",
    print: |v| v.print(),
    parse: |b, l| ProvenanceRecord::parse(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const LEMMA_MESSAGE: Format<LemmaMessage> = Format {
    name: "lemma-message",
    print: |v| v.print(),
    parse: |b, l| LemmaMessage::parse(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const SOLVER_CHANNEL: Format<ChannelMessage> = Format {
    name: "solver-channel",
    print: |v| v.print(),
    parse: |b, l| ChannelMessage::parse(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const PARTITION_TREE: Format<PartitionTree> = Format {
    name: "partition-tree",
    print: |v| v.print(),
    parse: |b, l| PartitionTree::parse(b, l).map_err(|e| e.to_string()),
    limited: true,
};
const LEMMA_TERM: Format<lemma::Term> = Format {
    name: "lemma-term",
    print: |v| v.print().into_bytes(),
    parse: |b, l| lemma::parse(b, l).map_err(|e| e.to_string()),
    limited: true,
};

/// The names of Coordinator states: the numbers themselves, and for a Job
/// the one given, if any.
struct Numbers(Option<dp_formats::cluster::Job>);

impl dp_coordinator::status::Names for Numbers {
    fn worker(&self, worker: u64) -> String {
        format!("w{worker}")
    }
    fn prover(&self, prover: u64) -> String {
        format!("prover-{prover}")
    }
    fn job(&self, _: u64) -> Option<&dp_formats::cluster::Job> {
        self.0.as_ref()
    }
}

/// The offset that an error names, if it names one.
fn offset(error: &str) -> Option<usize> {
    let at = error.rfind("at byte ")?;
    error[at + 8..].split(|c: char| !c.is_ascii_digit()).next()?.parse().ok()
}

/// A refusal is a refusal with an offset inside the input (R7.10
/// criterion 2, P7.10.4). An input that is not text has no offset when the
/// format is one of text.
fn refused<V: Debug>(format: &Format<V>, input: &[u8], what: &str) -> Result<(), TestCaseError> {
    match (format.parse)(input, LIMIT) {
        Ok(value) => Err(TestCaseError::fail(format!("{}: {what} was accepted as {value:?}", format.name))),
        Err(error) => {
            let offset = offset(&error);
            prop_assert!(offset.is_some() || !format.limited, "{}: {:?} names no offset", format.name, error);
            if let Some(offset) = offset {
                prop_assert!(offset <= input.len(), "{}: offset {} of {:?} is outside {} bytes", format.name, offset, error, input.len());
            }
            Ok(())
        }
    }
}

/// The values of a tree in the order of their first bytes, each with the
/// bytes of the print that it takes.
fn spans(value: &Sexp, at: usize, out: &mut Vec<(usize, usize)>) {
    let end = at + sexp::printed_len(value);
    out.push((at, end));
    if let Sexp::List(items) = value {
        let mut at = at + 1;
        for item in items {
            spans(item, at, out);
            at += sexp::printed_len(item);
        }
    }
}

/// The value `index` of a tree, in the same order.
fn nth<'a>(value: &'a mut Sexp, index: &mut usize) -> Option<&'a mut Sexp> {
    if *index == 0 {
        return Some(value);
    }
    *index -= 1;
    match value {
        Sexp::Atom(_) => None,
        Sexp::List(items) => items.iter_mut().find_map(|item| nth(item, index)),
    }
}

/// An error of a decoder above the parser is at a value that holds what
/// is wrong (R7.10 criterion 2): one value of a valid input is replaced by
/// a value of the other kind, an atom by a list and a list by an atom, and
/// a decoder that refuses the result names the first byte of that value or
/// of a value around it.
fn an_error_is_at_the_value<V: Debug + PartialEq>(
    format: &Format<V>,
    value: &V,
    at: &prop::sample::Index,
) -> Result<(), TestCaseError> {
    let mut tree = sexp::parse(&(format.print)(value), LIMIT).unwrap();
    let mut all = Vec::new();
    spans(&tree, 0, &mut all);
    let index = at.index(all.len());
    let node = nth(&mut tree, &mut index.clone()).unwrap();
    *node = match node {
        Sexp::Atom(_) => Sexp::list([]),
        Sexp::List(_) => Sexp::atom("x"),
    };
    let input = sexp::print(&tree);
    let mut all = Vec::new();
    spans(&tree, 0, &mut all);
    let (start, end) = all[index];
    let Err(error) = (format.parse)(&input, LIMIT) else { return Ok(()) };
    let offset = offset(&error).ok_or_else(|| TestCaseError::fail(format!("{}: {error:?} names no offset", format.name)))?;
    prop_assert!(
        all.iter().any(|(from, to)| *from == offset && *from <= start && end <= *to),
        "{}: {:?} is not at a value around the bytes {}..{} of {:?}",
        format.name,
        error,
        start,
        end,
        String::from_utf8_lossy(&input)
    );
    Ok(())
}

/// One change of a byte string: a byte set, removed or put in.
fn changed(bytes: &[u8], at: &prop::sample::Index, kind: u8, byte: u8) -> Vec<u8> {
    let mut out = bytes.to_vec();
    let i = at.index(out.len().max(1)).min(out.len().saturating_sub(1));
    match kind % 3 {
        0 if !out.is_empty() => out[i] = byte,
        1 if !out.is_empty() => {
            out.remove(i);
        }
        _ => out.insert(i.min(out.len()), byte),
    }
    out
}

fn laws<V: Debug + PartialEq>(
    format: &Format<V>,
    value: V,
    (at, kind, byte): (prop::sample::Index, u8, u8),
    junk: &[u8],
) -> Result<(), TestCaseError> {
    let name = format.name;
    let printed = (format.print)(&value);
    // parse(print(v)) = v, and print(parse(print(v))) = print(v).
    let read = (format.parse)(&printed, LIMIT);
    prop_assert_eq!(read.as_ref(), Ok(&value), "{}: parse(print(v))", name);
    prop_assert_eq!((format.print)(&read.unwrap()), printed.clone(), "{}: print(parse(print(v)))", name);

    // An input that differs from a valid one in one byte, and any bytes:
    // what is accepted is canonical and reads back to itself.
    for input in [changed(&printed, &at, kind, byte), junk.to_vec()] {
        match (format.parse)(&input, LIMIT) {
            Ok(other) => {
                let again = (format.print)(&other);
                prop_assert_eq!(&again, &input, "{}: an input that is not canonical was accepted", name);
                let reread = (format.parse)(&again, LIMIT);
                prop_assert_eq!(reread.as_ref(), Ok(&other), "{}: parse(print(parse(t)))", name);
            }
            Err(error) => {
                if let Some(offset) = offset(&error) {
                    prop_assert!(offset <= input.len(), "{}: offset {} of {:?} is outside {} bytes", name, offset, error, input.len());
                }
            }
        }
    }

    // The size limit: checked before anything is read.
    if format.limited {
        prop_assert!((format.parse)(&printed, printed.len()).is_ok(), "{}: refused at its own length", name);
        if !printed.is_empty() {
            let refused = (format.parse)(&printed, printed.len() - 1);
            prop_assert!(refused.is_err(), "{}: accepted over the size limit", name);
            let said = refused.unwrap_err();
            prop_assert!(said.contains("TooLarge") || said.contains("over the size limit"), "{}: over the limit, and another error: {}", name, said);
        }
    }

    // Bytes after the value, of every kind.
    for tail in [&b"0:"[..], b"()", b"\n", b" ", &[byte][..], &printed[..]] {
        refused(format, &[&printed[..], tail].concat(), "a value with bytes after it")?;
    }
    Ok(())
}

/// An item of the value that is there twice: the last item of the list
/// that the value prints as, again. The input is refused, or it is the
/// canonical print of another value: it is never read as the value
/// without the copy.
fn duplicated<V: Debug + PartialEq>(format: &Format<V>, value: &V) -> Result<(), TestCaseError> {
    let printed = (format.print)(value);
    let Ok(Sexp::List(mut items)) = sexp::parse(&printed, LIMIT) else { return Ok(()) };
    let Some(last) = items.last().cloned() else { return Ok(()) };
    items.push(last);
    let input = sexp::print(&Sexp::List(items));
    if let Ok(other) = (format.parse)(&input, LIMIT) {
        prop_assert!(&other != value, "{}: a duplicated item was ignored", format.name);
        prop_assert_eq!((format.print)(&other), input, "{}: a duplicated item was dropped", format.name);
    }
    Ok(())
}

fn change() -> impl Strategy<Value = (prop::sample::Index, u8, u8)> {
    (any::<prop::sample::Index>(), any::<u8>(), any::<u8>())
}

fn junk() -> impl Strategy<Value = Vec<u8>> {
    prop_oneof![
        proptest::collection::vec(any::<u8>(), 0..64),
        // Bytes that look like S-expressions.
        proptest::collection::vec(prop::sample::select(b"()0123456789:ab \n".to_vec()), 0..48),
    ]
}

/// A JSON value. A text of the evaluation is an object or an array, which
/// ends where its bracket closes; a number alone does not, and is not
/// generated at the top.
fn json() -> impl Strategy<Value = Json> {
    let number = prop_oneof![
        any::<u64>().prop_map(f64::from_bits),
        any::<i32>().prop_map(f64::from),
        (any::<i32>(), 0u32..12).prop_map(|(n, scale)| f64::from(n) / 10f64.powi(scale as i32)),
    ]
    .prop_filter_map("a number is finite", Json::number);
    let leaf = prop_oneof![
        Just(Json::Null),
        any::<bool>().prop_map(Json::Bool),
        number,
        any::<String>().prop_map(Json::String),
        "[a-z\\u{80}\\u{fb33}\\u{1f600}\"\\\\\n]{0,6}".prop_map(Json::String),
    ];
    let value = leaf.prop_recursive(4, 32, 6, |inner| {
        prop_oneof![
            proptest::collection::vec(inner.clone(), 0..6).prop_map(Json::Array),
            proptest::collection::btree_map(any::<String>(), inner, 0..6)
                .prop_map(|members| Json::object(members).expect("the names of a map differ")),
        ]
    });
    prop_oneof![
        proptest::collection::vec(value.clone(), 0..6).prop_map(Json::Array),
        proptest::collection::btree_map("[a-z_\\u{e9}\\u{1f600}\\u{fb33}]{0,5}", value, 0..6)
            .prop_map(|members| Json::object(members).expect("the names of a map differ")),
    ]
}

fn record() -> impl Strategy<Value = Record> {
    let message = || {
        ("[a-z0-9.:>]{0,12}", any::<u64>(), "[a-z-]{1,12}", "\\PC{0,12}")
            .prop_map(|(connection, id, kind, about)| MessageRef { connection, id, kind, about })
    };
    let messages = (prop::option::of(message()), proptest::collection::vec(message(), 0..3));
    ("[a-z-]{1,12}", any::<u64>(), "[A-Za-z]{1,16}", any::<u64>(), "\\PC{0,40}", "(\\PC|\n){0,40}", messages).prop_map(
        |(component, seq, action, now, input, effects, (received, sent))| Record {
            component, seq, action, now, input, effects, received, sent,
        },
    )
}

fn lock() -> impl Strategy<Value = LockFile> {
    let hash = "[0-9a-f]{64}".prop_map(|h| format!("sha256:{h}"));
    let name = "[a-z][a-z0-9.-]{0,8}";
    let platform = (name, hash.clone(), prop::option::of((prop::option::of(hash.clone()), prop::option::of(name), proptest::collection::vec(hash, 0..3))));
    let tool = (name, name, 0usize..5, proptest::collection::vec("[a-z/]{1,12}", 0..3), proptest::collection::vec(platform, 0..3));
    proptest::collection::vec(tool, 0..4).prop_map(|tools| {
        let mut text = String::new();
        for (name, version, kind, patches, platforms) in tools {
            let kind = ["unpatched-solver", "sharing-solver", "checker", "why3find", "library"][kind];
            let patches = if kind == "unpatched-solver" { Vec::new() } else { patches };
            text.push_str(&format!("[[tool]]\nname = \"{name}\"\nversion = \"{version}\"\nkind = \"{kind}\"\n"));
            if kind.ends_with("solver") {
                text.push_str("prover = \"p\"\n");
            }
            if !patches.is_empty() {
                text.push_str(&format!("patches = [{}]\n", patches.iter().map(|p| format!("\"{p}\"")).collect::<Vec<_>>().join(",")));
            }
            for (platform, hash, upstream) in platforms {
                text.push_str(&format!("[[tool.platform]]\nplatform = \"{platform}\"\nhash = \"{hash}\"\n"));
                if let Some((checksum, tag, rebuilds)) = upstream {
                    let mut fields: Vec<String> = Vec::new();
                    fields.extend(checksum.map(|c| format!("published_checksum = \"{c}\"")));
                    fields.extend(tag.map(|t| format!("tag = \"{t}\"")));
                    fields.push(format!("rebuild_hashes = [{}]", rebuilds.iter().map(|r| format!("\"{r}\"")).collect::<Vec<_>>().join(", ")));
                    text.push_str(&format!("upstream = {{ {} }}\n", fields.join(", ")));
                }
            }
        }
        LockFile::parse_lenient(&text).unwrap_or_else(|e| panic!("{e}: {text}"))
    })
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("roundtrip", 200))]

    #[test]
    fn canonical_sexp(v in gen::sexp::arb_sexp(), c in change(), j in junk()) {
        laws(&SEXP, v, c, &j)?;
    }

    #[test]
    fn canonical_json(v in json(), others in proptest::collection::vec(json(), 0..4), c in change(), j in junk()) {
        // The reader of any layout takes the canonical form too, and a
        // layout with white space reads as the same value.
        let printed = cjson::print(&v);
        let read = cjson::parse(printed.as_bytes(), LIMIT);
        prop_assert_eq!(read.as_ref(), Ok(&v));
        let spaced = format!(" \n{}\t {} \r{} \n", &printed[..1], &printed[1..printed.len() - 1], &printed[printed.len() - 1..]);
        let read = cjson::parse(spaced.as_bytes(), LIMIT);
        prop_assert_eq!(read.as_ref(), Ok(&v), "{}", spaced);
        // A double prints as the digits that read back as it.
        if let Json::Array(items) = &v {
            for item in items {
                if let Json::Number(n) = item {
                    prop_assert_eq!(cjson::print(item).parse::<f64>().ok(), Some(*n));
                }
            }
        }
        // JSON Lines: the records, each on its line; without the last
        // line feed, and with a line twice in one, it is no file.
        let records: Vec<Json> = std::iter::once(v.clone()).chain(others).collect();
        let file: String = records.iter().map(cjson::print_line).collect();
        let read = cjson::parse_lines(file.as_bytes(), LIMIT);
        prop_assert_eq!(read.as_ref(), Ok(&records));
        prop_assert!(cjson::parse_lines(&file.as_bytes()[..file.len() - 1], LIMIT).is_err());
        let joined = [printed.as_bytes(), file.as_bytes()].concat();
        prop_assert!(cjson::parse_lines(&joined, LIMIT).is_err());
        laws(&CJSON, v, c, &j)?;
    }

    #[test]
    fn protocol_messages(v in gen::message::message(), c in change(), j in junk()) {
        an_error_is_at_the_value(&MESSAGE, &v, &c.0)?;
        duplicated(&MESSAGE, &v)?;
        laws(&MESSAGE, v, c, &j)?;
    }

    #[test]
    fn protocol_messages_with_their_identifiers(v in gen::message::envelope(), c in change(), j in junk()) {
        an_error_is_at_the_value(&ENVELOPE, &v, &c.0)?;
        duplicated(&ENVELOPE, &v)?;
        laws(&ENVELOPE, v, c, &j)?;
    }

    #[test]
    fn status_report(v in gen::message::status_report(), c in change(), j in junk()) {
        an_error_is_at_the_value(&STATUS, &v, &c.0)?;
        duplicated(&STATUS, &v)?;
        laws(&STATUS, v, c, &j)?;
    }

    // P-ID: P1.7.10: `parse(print(status(s))) = status(s)` for the states
    // that the Coordinator machine goes through.
    #[test]
    fn the_status_of_every_coordinator_state(
        moves in gen::coordinator_ops::moves(),
        registry in any::<Option<u64>>(),
        known in any::<bool>(),
        c in change(),
        j in junk(),
    ) {
        use dp_core::{coord, machine::Machine};
        let mut state = coord::Coordinator::init(&coord::Config {
            silence_limit: 50,
            front_end_silence: 50,
            beat_period: 10,
            retries: 1,
            serial: 0,
            incarnation: 4,
            registry: (0..3).map(|worker| coord::Entry { worker, drained: false, revoked: false }).collect(),
        });
        let names = Numbers(known.then(|| gen::message::job().new_tree(&mut TestRunner::deterministic()).unwrap().current()));
        let mut player = gen::coordinator_ops::Player::default();
        for m in moves {
            let Some(input) = player.next(&state, m) else { continue };
            state = coord::step(state, input).state;
            let report = dp_coordinator::status::report(&state, registry, &names);
            // R1.7 criteria 8 and 9: every registered Worker, and every Job
            // that waits or runs.
            let running = state.workers.iter().filter(|w| w.busy.is_some()).count();
            prop_assert_eq!(report.workers.len(), state.registry.len());
            prop_assert_eq!(report.jobs.len(), state.queue.len() + running);
            prop_assert_eq!(report.workers.iter().map(|w| w.running).sum::<u64>(), running as u64);
            let read = StatusReport::parse(&report.print(), LIMIT);
            prop_assert_eq!(read.as_ref(), Ok(&report));
        }
        laws(&STATUS, dp_coordinator::status::report(&state, registry, &names), c, &j)?;
    }

    #[test]
    fn worker_registry(v in (gen::message::registry(), gen::result::key()), c in change(), j in junk()) {
        let v = v.0.signed(&v.1);
        an_error_is_at_the_value(&REGISTRY, &v, &c.0)?;
        duplicated(&REGISTRY, &v)?;
        // An identity that is there twice, with the same key or another.
        if let Some((name, key)) = v.registry.workers.first() {
            for key in [*key, [7; 32]] {
                let mut twice = v.clone();
                twice.registry.workers.push((name.clone(), key));
                refused(&REGISTRY, &twice.print(), "an identity that is there twice")?;
            }
        }
        // Neither kind of file is read as the other.
        refused(&REVOCATION, &v.print(), "a registry")?;
        laws(&REGISTRY, v, c, &j)?;
    }

    #[test]
    fn revocation(v in gen::message::revocation(), c in change(), j in junk()) {
        an_error_is_at_the_value(&REVOCATION, &v, &c.0)?;
        duplicated(&REVOCATION, &v)?;
        refused(&REGISTRY, &v.print(), "a revocation")?;
        laws(&REVOCATION, v, c, &j)?;
    }

    #[test]
    fn cache_entry(v in gen::cache_entry::entry(), c in change(), j in junk()) {
        an_error_is_at_the_value(&CACHE, &v, &c.0)?;
        duplicated(&CACHE, &v)?;
        laws(&CACHE, v, c, &j)?;
    }

    #[test]
    fn corpus_metadata(v in gen::corpus::metadata(), c in change(), j in junk()) {
        an_error_is_at_the_value(&CORPUS_METADATA, &v, &c.0)?;
        duplicated(&CORPUS_METADATA, &v)?;
        laws(&CORPUS_METADATA, v, c, &j)?;
    }

    #[test]
    fn corpus_exclusions(v in gen::corpus::exclusions(), c in change(), j in junk()) {
        an_error_is_at_the_value(&CORPUS_EXCLUSIONS, &v, &c.0)?;
        duplicated(&CORPUS_EXCLUSIONS, &v)?;
        laws(&CORPUS_EXCLUSIONS, v, c, &j)?;
    }

    #[test]
    fn proofjson_extension(v in gen::proofjson::entry(), c in change(), j in junk()) {
        an_error_is_at_the_value(&PROOFJSON, &v, &c.0)?;
        duplicated(&PROOFJSON, &v)?;
        // The member of `proof.json`: the base64 text of the same bytes.
        let member = v.to_member();
        let from_member = DpEntry::from_member(&member, LIMIT);
        prop_assert_eq!(from_member.as_ref(), Ok(&v));
        let other = String::from_utf8_lossy(&changed(member.as_bytes(), &c.0, c.1, c.2)).into_owned();
        if let Ok(read) = DpEntry::from_member(&other, LIMIT) {
            prop_assert_eq!(read.to_member(), other);
        }
        laws(&PROOFJSON, v, c, &j)?;
    }

    #[test]
    fn dispatch_from_why3find(v in gen::dispatch::from_why3find(), c in change(), j in junk()) {
        an_error_is_at_the_value(&FROM_WHY3FIND, &v, &c.0)?;
        duplicated(&FROM_WHY3FIND, &v)?;
        laws(&FROM_WHY3FIND, v, c, &j)?;
    }

    #[test]
    fn dispatch_to_why3find(v in gen::dispatch::to_why3find(), c in change(), j in junk()) {
        an_error_is_at_the_value(&TO_WHY3FIND, &v, &c.0)?;
        duplicated(&TO_WHY3FIND, &v)?;
        laws(&TO_WHY3FIND, v, c, &j)?;
    }

    #[test]
    fn event_trace(v in record(), c in change(), j in junk()) {
        an_error_is_at_the_value(&TRACE, &v, &c.0)?;
        duplicated(&TRACE, &v)?;
        // A trace of records reads back, and a trace that was cut does not.
        let line = [v.encode(), b"\n".to_vec()].concat();
        let trace = line.repeat(3);
        let read = Record::decode_all(&trace, LIMIT);
        prop_assert_eq!(read.as_ref().map(Vec::len), Ok(3));
        prop_assert!(Record::decode_all(&trace[..trace.len() - 1], LIMIT).is_err());
        prop_assert!(Record::decode_all(&trace[1..], LIMIT).is_err());
        laws(&TRACE, v, c, &j)?;
    }

    #[test]
    fn lock_file(v in lock(), c in change(), j in junk()) {
        // A key that is there twice, in a table of the file.
        let text = v.print();
        if let Some(at) = text.find("name = ") {
            let end = at + text[at..].find('\n').unwrap() + 1;
            let twice = format!("{}{}{}", &text[..end], &text[at..end], &text[end..]);
            prop_assert!(LockFile::parse(&twice).is_err() && LockFile::parse_lenient(&twice).is_err(), "a key twice: {}", twice);
        }
        laws(&LOCK, v, c, &j)?;
    }

    #[test]
    fn provenance_record(v in gen::provenance::arb_record(), c in change(), j in junk()) {
        an_error_is_at_the_value(&PROVENANCE, &v, &c.0)?;
        duplicated(&PROVENANCE, &v)?;
        // Names of a list in another order, and a name that is there twice.
        for names in [&v.deps, &v.partitions] {
            if names.len() >= 2 {
                let mut other = v.clone();
                let list = if std::ptr::eq(names, &v.deps) { &mut other.deps } else { &mut other.partitions };
                list.swap(0, 1);
                refused(&PROVENANCE, &other.print(), "names that are not in ascending order")?;
            }
            if let Some(first) = names.first() {
                let mut other = v.clone();
                let list = if std::ptr::eq(names, &v.deps) { &mut other.deps } else { &mut other.partitions };
                list.insert(0, first.clone());
                refused(&PROVENANCE, &other.print(), "a name that is there twice")?;
            }
        }
        // Neither of the two is read as the other.
        refused(&LEMMA_MESSAGE, &v.print(), "a Provenance_Record")?;
        laws(&PROVENANCE, v, c, &j)?;
    }

    #[test]
    fn lemma_message(
        text in gen::lemma::arb_lemma(&gen::lemma::Pool::new()),
        record in gen::provenance::arb_record(),
        key in gen::result::key(),
        c in change(),
        j in junk(),
    ) {
        let v = LemmaMessage::sign(text.text().into_bytes(), &record, &key);
        // The message carries the bytes of the text and of the record as
        // they are, and the record is read from them (P3.2.6).
        prop_assert_eq!(v.provenance(LIMIT), Ok(record.clone()));
        prop_assert_eq!(v.computed_id(), v.id);
        an_error_is_at_the_value(&LEMMA_MESSAGE, &v, &c.0)?;
        duplicated(&LEMMA_MESSAGE, &v)?;
        refused(&PROVENANCE, &v.print(), "a Lemma message")?;
        // The codec reads a message whose text or record is no text or
        // record: what they are is for the Admission_Checker.
        let other = LemmaMessage { text: j.clone(), record: j.clone(), ..v.clone() };
        prop_assert_eq!(LemmaMessage::parse(&other.print(), LIMIT), Ok(other.clone()));
        laws(&LEMMA_MESSAGE, v, c, &j)?;
    }

    #[test]
    fn solver_channel(
        v in gen::message::channel_message(),
        next in gen::message::channel_message(),
        c in change(),
        j in junk(),
    ) {
        an_error_is_at_the_value(&SOLVER_CHANNEL, &v, &c.0)?;
        duplicated(&SOLVER_CHANNEL, &v)?;
        // On the socket the messages follow each other: each is taken when
        // all of it is there, and not before.
        let (first, second) = (v.print(), next.print());
        let stream = [first.clone(), second.clone()].concat();
        prop_assert_eq!(solver_channel::take(&stream, LIMIT), Ok(Some((v.clone(), first.len()))));
        prop_assert_eq!(solver_channel::take(&stream[first.len()..], LIMIT), Ok(Some((next.clone(), second.len()))));
        for cut in 0..first.len() {
            prop_assert_eq!(solver_channel::take(&first[..cut], LIMIT), Ok(None), "the first {} bytes", cut);
        }
        // A message over the limit ends the channel as soon as that shows.
        if first.len() > 1 {
            prop_assert!(solver_channel::take(&stream, first.len() - 1).is_err());
        }
        // The Worker never reads its own direction as the solver's.
        prop_assert_eq!(v.is_export(), matches!(v, ChannelMessage::ExportLemma { .. } | ChannelMessage::ExportHint { .. }));
        laws(&SOLVER_CHANNEL, v, c, &j)?;
    }

    // The Partition tree (P3.5.7): the round trip keeps the tree with its
    // Driver hash and its Transformation_Pipeline hash, the hash of the
    // tree is of its print, and the Partition_Assumptions of a leaf are
    // read back from the problem of that leaf.
    #[test]
    fn partition_tree(v in gen::partition::arb_partition_tree(), other in gen::partition::arb_partition_tree(), c in change(), j in junk()) {
        an_error_is_at_the_value(&PARTITION_TREE, &v, &c.0)?;
        duplicated(&PARTITION_TREE, &v)?;
        prop_assert_eq!(PartitionTree::parse(&v.print(), LIMIT).map(|t| (t.driver_hash, t.pipeline_hash)), Ok((v.driver_hash.clone(), v.pipeline_hash.clone())));
        prop_assert_eq!(v.hash() == other.hash(), v == other);
        // A tree that the format does not have is not read: two leaves
        // with one identifier.
        if let Node::Split { literal, positive, .. } = &v.root {
            let twice = PartitionTree { root: Node::Split { literal: literal.clone(), positive: positive.clone(), negative: positive.clone() }, ..v.clone() };
            prop_assert!(!twice.well_formed());
            prop_assert!(PartitionTree::parse(&twice.print(), LIMIT).is_err());
        }
        let leaves = v.leaves();
        prop_assert_eq!(leaves.len(), v.splits() + 1);
        let print = gen::partition::PRINT.as_bytes();
        for (id, assumptions) in &leaves {
            prop_assert_eq!(v.assumptions(*id), Some(assumptions.clone()));
            let problem = partition::problem(print, assumptions).expect("a print with check-sat");
            prop_assert_eq!(partition::split_problem(&problem, assumptions.len()), Some((print.to_vec(), assumptions.clone())));
        }
        prop_assert_eq!(v.assumptions(leaves.len() as u64 + 1), None);
        laws(&PARTITION_TREE, v, c, &j)?;
    }

    // The Lemma term is the one format here whose texts a solver writes:
    // between two items of a list it is read with any white space, and
    // it prints with one space (P3.3.4, P7.10.1 to P7.10.4, P7.10.6,
    // P7.10.7). It is not among the formats of P7.10.9.
    #[test]
    fn lemma_term(
        v in gen::lemma::arb_lemma(&gen::lemma::Pool::new()),
        c in change(),
        j in junk(),
        spaces in proptest::collection::vec(prop::sample::select(vec![" ", "  ", "\n", "\t", " \r\n "]), 1..6),
    ) {
        let format = &LEMMA_TERM;
        let value = v.term.clone();
        prop_assert!(value.well_formed());
        let printed = (format.print)(&value);
        let read = (format.parse)(&printed, LIMIT);
        prop_assert_eq!(read.as_ref(), Ok(&value), "parse(print(v))");
        prop_assert_eq!((format.print)(&read.unwrap()), printed.clone(), "print(parse(print(v)))");

        // Other white space between the items: the same term.
        let mut turn = 0;
        let mut spaced = Vec::new();
        let mut quoted = None;
        for b in &printed {
            match (quoted, *b) {
                (None, b' ') => {
                    spaced.extend_from_slice(spaces[turn % spaces.len()].as_bytes());
                    turn += 1;
                    continue;
                }
                (None, b'"' | b'|') => quoted = Some(*b),
                (Some(q), b) if b == q => quoted = None,
                _ => {}
            }
            spaced.push(*b);
        }
        prop_assert_eq!((format.parse)(&spaced, LIMIT), Ok(value.clone()), "another spacing");

        // One byte changed, and any bytes: what is read prints to a text
        // that reads as the same term, and an error is within the input.
        for input in [changed(&printed, &c.0, c.1, c.2), j.clone()] {
            match (format.parse)(&input, LIMIT) {
                Ok(other) => {
                    prop_assert!(other.well_formed());
                    let again = (format.print)(&other);
                    prop_assert_eq!((format.parse)(&again, LIMIT), Ok(other.clone()), "parse(print(parse(t)))");
                }
                Err(error) => {
                    let offset = offset(&error).ok_or_else(|| TestCaseError::fail(format!("{error:?} names no offset")))?;
                    prop_assert!(offset <= input.len(), "offset {} of {:?} is outside {} bytes", offset, error, input.len());
                }
            }
        }

        // The size limit, before anything is read.
        prop_assert!((format.parse)(&printed, printed.len()).is_ok());
        let over = lemma::parse(&printed, printed.len() - 1);
        prop_assert_eq!(over.map_err(|e| e.what), Err(lemma::TOO_LONG));
        if !j.is_empty() {
            prop_assert_eq!(lemma::parse(&j, 0).map_err(|e| e.what), Err(lemma::TOO_LONG));
        }

        // Bytes after the term, and white space around it.
        // A token directly after a token is one longer token, so the
        // term again is a tail only after a parenthesis.
        let again: &[u8] = if printed.ends_with(b")") { &printed } else { b"(" };
        for tail in [&b"()"[..], b"\n", b" ", b")", b" x", b";", again] {
            refused(format, &[&printed[..], tail].concat(), "a term with bytes after it")?;
        }
        refused(format, &[&b" "[..], &printed[..]].concat(), "a term after white space")?;
    }
}

/// The text with comments, empty lines and other spacing, and its keys in
/// another order: what a person may write for the same configuration.
fn another_layout(text: &str, turn: usize) -> String {
    let mut out = String::from("# a comment\n\n");
    let mut keys: Vec<&str> = Vec::new();
    let flush = |keys: &mut Vec<&str>, out: &mut String| {
        if !keys.is_empty() {
            let by = turn % keys.len();
            keys.rotate_left(by);
        }
        for line in keys.drain(..) {
            let (key, value) = line.split_once(" = ").unwrap();
            out.push_str(&format!("  {key}   =\t{value} # of {key}\n"));
        }
    };
    for line in text.lines() {
        if line.starts_with('[') || line.is_empty() {
            flush(&mut keys, &mut out);
            out.push_str(line);
            out.push('\n');
        } else {
            keys.push(line);
        }
    }
    flush(&mut keys, &mut out);
    out
}

// The configuration file (R2.1 criterion 7, P2.1.1). It is the one format
// that people write, so a layout that is not the canonical one is read; the
// print of what was read is canonical.
proptest! {
    #![proptest_config(dp_testkit::config::cases("roundtrip_dp_toml", 300))]

    #[test]
    fn project_configuration(
        v in prop_oneof![gen::config_text::project_config(), gen::config_text::sound_declarations()],
        turn in any::<usize>(), (at, kind, byte) in change(), j in junk(),
    ) {
        let printed = v.print();
        // parse(print(v)) = v, and print(parse(print(v))) = print(v).
        let read = ProjectConfig::parse(&printed);
        prop_assert_eq!(read.as_ref(), Ok(&v), "{}", printed);
        prop_assert_eq!(read.unwrap().print(), printed.as_str());

        // The same configuration in another layout.
        let written = another_layout(&printed, turn);
        let read = ProjectConfig::parse(&written);
        prop_assert_eq!(read.as_ref(), Ok(&v), "{}", written);

        // Any accepted text t: parse(print(parse(t))) = parse(t). An error
        // names an offset within the text.
        for input in [changed(printed.as_bytes(), &at, kind, byte), j, [printed.as_bytes(), b"[[solver]]\n"].concat()] {
            let Ok(text) = std::str::from_utf8(&input) else { continue };
            match ProjectConfig::parse(text) {
                Ok(other) => prop_assert_eq!(ProjectConfig::parse(&other.print()), Ok(other), "{}", text),
                Err(error) => prop_assert!(error.offset <= text.len(), "{}", error),
            }
        }

        // A key twice in a table, and a name that is there twice among the
        // options, are refused.
        if let Some(at) = printed.find(" = ") {
            let start = printed[..at].rfind('\n').map_or(0, |n| n + 1);
            let end = at + printed[at..].find('\n').unwrap() + 1;
            let twice = format!("{}{}{}", &printed[..end], &printed[start..end], &printed[end..]);
            prop_assert!(ProjectConfig::parse(&twice).is_err(), "a key twice: {}", twice);
        }
    }
}

/// The canonical text, once in full: the order of the tables and keys is
/// part of the format (docs/formats/solver-configuration.abnf).
#[test]
fn the_canonical_text_of_declarations() {
    let text = "[cluster]\naddress = \"tcp://host:7000\"\nbeat_seconds = 0.5\n\n\
        [portfolio]\nuse = \"hard\"\nfirst_pass = \"cluster\"\n\n\
        [[solver]]\nname = \"a\"\nprover = \"z3\"\nversion = \"5.3.2\"\nseed = 3\noptions = [\"smt.arith.solver=2\", \"\\\"\\\\\\u0001\"]\n\
        driver = \"z3_4_12\"\npipeline = [\"inline_trivial\", \"eliminate_epsilon\"]\n\n\
        [[solver]]\nname = \"b\"\nprover = \"cvc5\"\nversion = \"1.4.1\"\n\n\
        [[portfolios]]\nname = \"hard\"\nsolvers = [\"b\", \"a\"]\n\n\
        [[portfolios]]\nname = \"none\"\nsolvers = []\n";
    let config = ProjectConfig::parse(text).unwrap();
    assert_eq!(config.print(), text);
    assert_eq!(config.solver[0].options[1], "\"\\\u{1}");
    assert_eq!(ProjectConfig::default().print(), "");
    // An error says where: the byte of a syntax error, the value of a wrong
    // type, the key that the format does not have.
    for (text, offset) in [("[[solver]\nname = 1\n", 8), ("[[solver]]\nname = 1\n", 18), ("[portfolio]\nrace = []\n", 12)] {
        assert_eq!(ProjectConfig::parse(text).unwrap_err().offset, offset, "{text:?}: {}", ProjectConfig::parse(text).unwrap_err());
    }
}

// The offsets of the errors of the S-expression parser, which every format
// but the Lock_File reads through: each kind at the byte where it is.
#[test]
fn an_error_names_the_byte_where_the_input_goes_wrong() {
    use dp_formats::sexp::ErrorKind::*;
    for (input, kind, at) in [
        (&b""[..], UnexpectedEnd, 0),
        (b"(", UnexpectedEnd, 1),
        (b"3:ab", UnexpectedEnd, 4),
        (b"(1:a", UnexpectedEnd, 4),
        (b"x", UnexpectedByte, 0),
        (b"(1:a x)", UnexpectedByte, 4),
        (b"1a", UnexpectedByte, 1),
        (b")", UnexpectedByte, 0),
        (b"01:a", LeadingZero, 0),
        (b"(1:a01:b)", LeadingZero, 4),
        (b"1:ab", TrailingBytes, 3),
        (b"()()", TrailingBytes, 2),
        (b"() ", TrailingBytes, 2),
    ] {
        let error = sexp::parse(input, LIMIT).unwrap_err();
        assert_eq!((error.kind, error.offset), (kind, at), "{:?}", String::from_utf8_lossy(input));
        assert!(error.offset <= input.len());
        assert_eq!(offset(&error.to_string()), Some(at));
    }
    // Over the limit: nothing is read, and the error is at the limit.
    let error = sexp::parse(b"(1:a1:b)", 7).unwrap_err();
    assert_eq!((error.kind, error.offset), (TooLarge, 7));
    // An atom that says it is longer than the limit allows.
    let error = sexp::parse(b"(99999999:a)", 12).unwrap_err();
    assert_eq!(error.kind, LengthTooLarge);
    // Lists nested deeper than the parser goes.
    let deep = [vec![b'('; sexp::MAX_DEPTH + 1], vec![b')'; sexp::MAX_DEPTH + 1]].concat();
    assert_eq!(sexp::parse(&deep, LIMIT).unwrap_err().kind, TooDeep);
    let deepest = [vec![b'('; sexp::MAX_DEPTH], vec![b')'; sexp::MAX_DEPTH]].concat();
    assert!(sexp::parse(&deepest, LIMIT).is_ok());
}

// The grammars in docs/formats: the length before every literal atom is
// the length of the atom, and every literal of a codec's tag is in the
// grammar of its format.
#[test]
fn the_grammars_spell_their_atoms_with_the_right_lengths() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/formats");
    let mut literals = 0;
    let mut grammars = std::collections::BTreeMap::new();
    for entry in std::fs::read_dir(&dir).unwrap().flatten() {
        let path = entry.path();
        if path.extension().is_none_or(|e| e != "abnf") {
            continue;
        }
        let text = std::fs::read_to_string(&path).unwrap();
        for part in text.split("%s\"").skip(1) {
            let literal = &part[..part.find('"').unwrap()];
            if let Some((length, atom)) = literal.split_once(':') {
                // `%s"32:" 32OCTET` is the length alone, before bytes that
                // the next rule gives.
                if !atom.is_empty() && !length.is_empty() && length.bytes().all(|b| b.is_ascii_digit()) {
                    assert_eq!(length.parse::<usize>().unwrap(), atom.len(), "{}: {literal:?}", path.display());
                    literals += 1;
                }
            }
        }
        grammars.insert(path.file_stem().unwrap().to_string_lossy().into_owned(), text);
    }
    assert!(literals > 80, "{literals} literal atoms");
    // The tags that the codecs print, from values of every kind.
    let tag = |bytes: Vec<u8>| -> String {
        let Ok(Sexp::List(items)) = sexp::parse(&bytes, LIMIT) else { panic!("not a list") };
        let atom = items[0].as_atom().unwrap();
        format!("%s\"{}:{}\"", atom.len(), String::from_utf8_lossy(atom))
    };
    let mut runner = TestRunner::deterministic();
    for _ in 0..400 {
        let message = gen::message::message().new_tree(&mut runner).unwrap().current();
        assert!(grammars["protocol-messages"].contains(&tag(sexp::print(&message.encode()))), "{message:?}");
        let from = gen::dispatch::from_why3find().new_tree(&mut runner).unwrap().current();
        assert!(grammars["dispatch"].contains(&tag(sexp::print(&from.encode()))), "{from:?}");
        let to = gen::dispatch::to_why3find().new_tree(&mut runner).unwrap().current();
        assert!(grammars["dispatch"].contains(&tag(sexp::print(&to.encode()))), "{to:?}");
    }
    let signed = gen::message::registry().new_tree(&mut runner).unwrap().current().signed(&ed25519_dalek::SigningKey::from_bytes(&[1; 32]));
    assert!(grammars["worker-registry"].contains(&tag(signed.print())));
    let revocation = gen::message::revocation().new_tree(&mut runner).unwrap().current();
    assert!(grammars["worker-registry"].contains(&tag(revocation.print())));
    let report = gen::message::status_report().new_tree(&mut runner).unwrap().current();
    for grammar in ["status-report", "protocol-messages"] {
        assert!(grammars[grammar].contains(&tag(report.print())));
    }
    let entry = gen::cache_entry::entry().new_tree(&mut runner).unwrap().current();
    assert!(grammars["cache-entry"].contains(&tag(entry.encode())));
    let dp = gen::proofjson::entry().new_tree(&mut runner).unwrap().current();
    assert!(grammars["proofjson-extension"].contains(&tag(dp.encode())));
    let lemma = LemmaMessage::sign(b"true".to_vec(), &gen::provenance::arb_record().new_tree(&mut runner).unwrap().current(), &ed25519_dalek::SigningKey::from_bytes(&[1; 32]));
    assert!(grammars["lemma-message"].contains(&tag(lemma.print())));
    let record = Record { component: "c".into(), seq: 1, action: "A".into(), now: 0, input: String::new(), effects: String::new(), received: None, sent: Vec::new() };
    assert!(grammars["event-trace"].contains(&tag(record.encode())));
}

// The offsets of the errors of the decoders above the parser, one of
// each format: the first byte of the value that is wrong.
#[test]
fn a_decoder_names_the_byte_of_the_value_that_is_wrong() {
    let at = |r: Result<(), String>| offset(&r.unwrap_err());
    let message = |b: &[u8]| through_sexp(b, LIMIT, |s| Message::decode(s).map(|_| ()).map_err(|e| e.to_string()));
    // The job name of a cancel is a list.
    assert_eq!(at(message(b"(6:cancel())")), Some(9));
    // A tag that no message has, and too many items: the message.
    assert_eq!(at(message(b"(5:bogus)")), Some(0));
    assert_eq!(at(message(b"(4:idle1:x)")), Some(0));
    // The second offer of a Worker has one item; the binary of an offer is
    // no hash; its velocity is no number.
    let hello = |offers: &[u8]| [b"(12:worker-hello1:w", offers, b"64:", &[9; 64], b")"].concat();
    let offer = |rest: &[u8]| hello(&[b"((1:p32:", &[7; 32][..], rest].concat());
    assert_eq!(at(message(&offer(b"1:1)(1:q))"))), Some(63));
    assert_eq!(at(message(&hello(b"((1:p1:x1:1))"))), Some(24));
    assert_eq!(at(message(&offer(b"2:01))"))), Some(59));
    assert!(message(&offer(b"1:1))")).is_ok());
    let from = |b: &[u8]| through_sexp(b, LIMIT, |s| FromWhy3find::decode(s).map(|_| ()).map_err(|e| e.to_string()));
    assert_eq!(at(from(b"(5:hello2:01)")), Some(8));
    assert_eq!(at(from(b"(5:hello10:4294967296)")), Some(8));
    let to = |b: &[u8]| through_sexp(b, LIMIT, |s| ToWhy3find::decode(s).map(|_| ()).map_err(|e| e.to_string()));
    assert_eq!(at(to(b"(6:stored1:r5:maybe)")), Some(12));
    assert_eq!(at(to(b"(5:cache1:r(5:valid1:x))")), Some(19));
    let record = |b: &[u8]| Record::decode(b, LIMIT).map(|_| ()).map_err(|e| e.to_string());
    assert_eq!(at(record(b"(5:trace1:c1:x1:a1:01:i1:e()())")), Some(11));
    assert_eq!(at(record(b"(5:other1:c1:01:a1:01:i1:e()())")), Some(1));
    assert_eq!(at(record(b"(5:trace)")), Some(0));
    // Two messages received by one step, and a message without its kind.
    assert_eq!(at(record(b"(5:trace1:c1:01:a1:01:i1:e((1:c1:01:k0:)(1:c1:01:k0:))())")), Some(26));
    assert_eq!(at(record(b"(5:trace1:c1:01:a1:01:i1:e()((1:c1:0)))")), Some(29));
    // In a trace, the offset is one in the trace: the second record
    // starts at byte 32.
    let good = b"(5:trace1:c1:01:a1:01:i1:e()())\n";
    let trace = |b: &[u8]| Record::decode_all(b, LIMIT).map(|_| ()).map_err(|e| e.to_string());
    assert_eq!(at(trace(&[&good[..], b"(5:trace1:c1:x1:a1:01:i1:e()())\n"].concat())), Some(32 + 11));
    assert_eq!(at(trace(&[&good[..], &good[..31]].concat())), Some(32 + 31));
    assert_eq!(at(trace(&[&good[..], &good[..20]].concat())), Some(32 + 20));
    assert_eq!(at(trace(&[&good[..], b"x"].concat())), Some(32));
}

// The member `dp` of proof.json is base64: an error is at a character of
// the member, which is the input.
#[test]
fn an_error_in_a_dp_member_is_at_a_character_of_the_member() {
    let at = |member: &str| {
        let error = DpEntry::from_member(member, LIMIT).unwrap_err().to_string();
        let offset = offset(&error).unwrap_or_else(|| panic!("{error:?} names no offset"));
        assert!(offset <= member.len(), "{error:?} of {member:?}");
        offset
    };
    // A character that base64 does not have; a length that it does not have.
    assert_eq!(at("KDg6ZHAt*W50cnk="), 8);
    assert_eq!(at("KDg6Z"), 5);
    // Padding before the end: the characters after it.
    assert_eq!(at("KDg=KDg6"), 4);
    // `(8:dp-entry)` is no entry, from its first byte; `(8:dp-entry` ends
    // at its byte 11, which is in the character 14 of the member.
    assert_eq!(at(&dp_formats::proofjson::base64_encode(b"(8:dp-entry)")), 0);
    assert_eq!(at(&dp_formats::proofjson::base64_encode(b"(8:dp-entry")), 14);
}

// The Lock_File is text: an error is at the byte of the syntax error, or
// at the `[[tool]]` line of the entry that is not well formed.
#[test]
fn an_error_in_a_lock_file_names_a_byte() {
    let hash = format!("sha256:{}", "0".repeat(64));
    let entry = |name: &str, version: &str| {
        format!("[[tool]]\nname = \"{name}\"\nversion = \"{version}\"\nkind = \"checker\"\n\n[[tool.platform]]\nplatform = \"p\"\nhash = \"{hash}\"\n")
    };
    let first = entry("a", "1");
    let text = format!("{first}\n{}", entry("b", ""));
    let error = LockFile::parse_lenient(&text).unwrap_err();
    assert_eq!(error.offset, first.len() + 1, "{error}");
    assert!(error.what.contains("missing version"), "{error}");
    assert_eq!(offset(&error.to_string()), Some(error.offset));
    // A syntax error, at its byte.
    let text = format!("{first}name = = 1\n");
    let error = LockFile::parse_lenient(&text).unwrap_err();
    assert!((first.len()..=text.len()).contains(&error.offset), "{error}");
    // Text that parses and is not canonical: the first byte that differs.
    let lock = LockFile::parse_lenient(&first).unwrap();
    let printed = lock.print();
    let spaced = printed.replacen("name = ", "name  = ", 1);
    let error = LockFile::parse(&spaced).unwrap_err();
    assert_eq!(error.offset, printed.find("name = ").unwrap() + 5, "{error}");
}

// The reserved words of the Lemma grammar: the function that the parser
// asks says of every word what the list says, and no reserved word is
// read as a term or as a name in one.
#[test]
fn the_reserved_words_of_the_lemma_grammar() {
    for word in lemma::RESERVED {
        assert!(lemma::reserved(word), "{word}");
        assert!(lemma::parse(word.as_bytes(), LIMIT).is_err(), "{word}");
        assert!(lemma::parse(format!("(f {word})").as_bytes(), LIMIT).is_err(), "{word}");
        for other in [format!("{word}x"), format!("x{word}"), word.to_lowercase() + "_", format!("|{word}|")] {
            assert!(!lemma::reserved(&other), "{other}");
            assert!(lemma::parse(other.as_bytes(), LIMIT).is_ok(), "{other}");
        }
    }
    let mut count = 0;
    for word in ["true", "and", "ite", "Int", "x", "AS", "Let", "", "exist", "foralls", "binary"] {
        assert!(!lemma::reserved(word), "{word}");
        count += 1;
    }
    assert_eq!((lemma::RESERVED.len(), count), (14, 11));
}
