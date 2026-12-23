// Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
// P-ID: P7.10.4, P7.10.7
//
// The edges that the mutation run of 2026-12-11 found untested
// (`sched/mutants-weekly`): a decoder says what it refuses and does not
// leave it to the canonical-input check behind it; the limits at exactly
// the limit; the escapes of JSON one by one; and the small readers of
// `dp.toml` and of the Worker registry.

use dp_formats::{
    cache::{Atom, Entry, Origin},
    cjson::{self, Json},
    cluster::{Message, Registry},
    dispatch::DriverAnswer,
    dptoml::{cluster_address, Fallback, InvalidAnswer, ProjectConfig},
    hash::Hash,
    proofjson::{base64_encode, proof_file, DpEntry, Place, ReplayFields},
    sexp::{self, Fault, Prefix, Sexp},
    tcb,
};

const LIMIT: usize = 1 << 20;

/// The tree of `bytes` with the value at `path` replaced by `value`,
/// printed.
fn with(bytes: &[u8], path: &[usize], value: Sexp) -> Vec<u8> {
    fn set(node: &mut Sexp, path: &[usize], value: Sexp) {
        match (path, node) {
            ([], node) => *node = value,
            ([first, rest @ ..], Sexp::List(items)) => set(&mut items[*first], rest, value),
            _ => panic!("no list on the path"),
        }
    }
    let mut tree = sexp::parse(bytes, LIMIT).unwrap();
    set(&mut tree, path, value);
    sexp::print(&tree)
}

fn list(tag: &str) -> Sexp {
    Sexp::list([Sexp::atom(tag)])
}

// A decoder refuses what is wrong itself, and says what: the check of the
// canonical form behind it would refuse most of these inputs too, with
// another reason, and is no reason to read a value loosely.
#[test]
fn a_decoder_says_what_it_refuses() {
    // A protocol message: a number with a leading zero, and an empty one.
    for number in ["01", "", "1x", "+1"] {
        let bytes = sexp::print(&Sexp::list([
            Sexp::atom("welcome"),
            Sexp::atom(number),
        ]));
        let error = Message::decode(&sexp::parse(&bytes, LIMIT).unwrap()).unwrap_err();
        assert_eq!((error.0.what.as_str(), error.0.offset), ("expected a canonical decimal number", 10), "{number:?}");
    }

    // A Result_Cache entry.
    let entry = Entry {
        lookup: vec![Atom::Bytes(b"k".to_vec()), Atom::Num(7)],
        binary_hash: Hash([1; 32]),
        velocity: 1_000_000,
        local_micros: 5,
        imports_hash: Hash([2; 32]),
        answer: DriverAnswer::ALL[0],
        micros: 9,
        origin: Origin::Local { result_id: None },
    };
    let bytes = entry.encode();
    assert_eq!(Entry::decode(&bytes, LIMIT), Ok(entry));
    let refused = |path: &[usize], value: Sexp| Entry::decode(&with(&bytes, path, value), LIMIT).unwrap_err().0.what;
    for number in ["01", "", "1x"] {
        assert_eq!(refused(&[2, 1], Sexp::atom(number)), "number", "{number:?}");
        assert_eq!(refused(&[1, 1, 1], Sexp::atom(number)), "number", "{number:?}");
    }
    // The origin is `local` or a Worker's Result, and no other word.
    assert_eq!(refused(&[4], list("other")), "origin");
    assert_eq!(refused(&[4], Sexp::list([Sexp::atom("other"), Sexp::list([]), Sexp::atom("")])), "origin");

    // The `dp` member of proof.json.
    let dp = DpEntry { tree: None,
        imports: Vec::new(),
        label: "unknown".into(),
        replay: vec![ReplayFields {
            task_hash: Hash([3; 32]),
            result_id: None,
            driver: b"d".to_vec(),
            prover: "p".into(),
            seed: Some(3),
            config: Default::default(),
            binary_hash: Hash([4; 32]),
            place: Place::Worker("w".into()),
            calibration_id: None,
            velocity: None,
            local_micros: None,
            reference_micros: 11,
        }],
        imports_hash: Hash([5; 32]),
        certificate: None,
        conflict: vec![],
        invalid: vec![],
    };
    let bytes = dp.encode();
    assert_eq!(DpEntry::decode(&bytes, LIMIT), Ok(dp));
    let refused = |path: &[usize], value: Sexp| DpEntry::decode(&with(&bytes, path, value), LIMIT).unwrap_err().0.what;
    // The fields of a replay: task hash, Result, driver, prover, seed,
    // configuration, binary hash, place, Calibration, velocity, local
    // limit, reference limit.
    for number in ["01", "", "1x", "00"] {
        assert_eq!(refused(&[2, 0, 11], Sexp::atom(number)), "number", "{number:?}");
        assert_eq!(refused(&[2, 0, 4, 0], Sexp::atom(number)), "number", "{number:?}");
    }
    assert_eq!(refused(&[2, 0, 9], Sexp::atom("none")), "optional number");
    assert_eq!(refused(&[2, 0, 1], Sexp::atom("none")), "optional hash");
    // A seed is there or not, and is never the marker absent: without one
    // the prover ran with that of its configuration.
    assert_eq!(refused(&[2, 0, 4], Sexp::atom("absent")), "seed");
    assert_eq!(refused(&[2, 0, 7], list("other")), "place");
    assert_eq!(refused(&[2, 0, 7], Sexp::list([Sexp::atom("other"), Sexp::atom("w")])), "place");
    assert_eq!(refused(&[2, 0, 7], Sexp::atom("nowhere")), "place");
    // The certificate, and the conflict field.
    assert_eq!(refused(&[5], Sexp::atom("none")), "certificate");
    assert_eq!(refused(&[7], list("other")), "conflict");
    assert_eq!(refused(&[7], Sexp::atom("none")), "conflict");
    // A conflict is between at least two Results, and each said something
    // that a Result can say.
    assert_eq!(refused(&[7], list("conflict")), "conflict");
    let entry = |said: &str| Sexp::list([Sexp::atom(said), Sexp::list([])]);
    assert_eq!(refused(&[7], Sexp::list([Sexp::atom("conflict"), entry("valid"), entry("invalid")])), "conflict entry");
    assert_eq!(refused(&[7], Sexp::list([Sexp::atom("conflict"), entry("certified"), entry("invalid")])), "run entry");
    assert_eq!(refused(&[8], Sexp::list([Sexp::list([])])), "run entry");
}

#[test]
fn a_fault_is_what_and_where() {
    assert_eq!(Fault::at_byte(3, "x"), Fault::at_byte(3, "x"));
    assert_ne!(Fault::at_byte(3, "x"), Fault::at_byte(4, "x"));
    assert_ne!(Fault::at_byte(3, "x"), Fault::at_byte(3, "y"));
    assert_ne!(Fault::at_byte(3, "x"), Fault::at_byte(4, "y"));
    assert_eq!(Fault::at_byte(3, "x").to_string(), "x at byte 3");
    // A fault at a value is where the value is, in the tree that holds it.
    let tree = sexp::parse(b"(1:a(1:b1:c))", LIMIT).unwrap();
    let inner = &tree.as_list().unwrap()[1].as_list().unwrap()[1];
    assert_eq!(Fault::at(inner, "x").located(&tree).offset, 8);
    assert_eq!(Fault::new("x").within(inner).located(&tree).offset, 8);
    assert_eq!(Fault::at(inner, "x").within(&tree).located(&tree).offset, 8);
    assert_eq!(Fault::at(inner, "x").located(&tree).shifted(100).offset, 108);
    // A value that is not in the tree leaves the offset as it is.
    assert_eq!(Fault::at(&Sexp::atom("z"), "x").located(&tree).offset, 0);
    assert_eq!(sexp::printed_len(&tree), 13);
    let said = sexp::parse_pretty("(").unwrap_err().to_string();
    assert!(said.contains("at byte 1"), "{said}");
}

// A stream is read up to the limit, the limit included.
#[test]
fn the_size_limit_is_the_largest_size() {
    assert_eq!(sexp::parse_prefix(b"(1:a)", 5), Ok(Prefix::Value(sexp::parse(b"(1:a)", 5).unwrap(), 5)));
    assert!(sexp::parse_prefix(b"(1:a)", 4).is_err());
    assert_eq!(sexp::parse_prefix(b"(1:a", 4), Ok(Prefix::Incomplete));
    assert!(sexp::parse_prefix(b"(1:a", 3).is_err());
    // The tables and the checker entries of a TCB_Document.
    let document = std::fs::read(concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/tcb.toml")).unwrap();
    assert!(tcb::tables(&document, document.len()).is_ok());
    assert!(tcb::tables(&document, document.len() - 1).is_err());
    assert!(tcb::checkers(&document, document.len()).is_ok());
    assert!(tcb::checkers(&document, document.len() - 1).is_err());
}

#[test]
fn the_escapes_of_json_one_by_one() {
    let read = |text: &str| cjson::parse(text.as_bytes(), LIMIT);
    assert_eq!(read(r#""\b\f\n\r\t\"\\\/""#), Ok(Json::string("\u{8}\u{c}\n\r\t\"\\/")));
    assert_eq!(read(r#""\b""#), Ok(Json::string("\u{8}")));
    assert_eq!(read(r#""\f""#), Ok(Json::string("\u{c}")));
    assert_eq!(read(r#""\r""#), Ok(Json::string("\r")));
    assert_eq!(read(r#""\t""#), Ok(Json::string("\t")));
    // A pair of surrogates is one character, at both ends of the range.
    // The escapes are put together here, so that no tool that handles
    // this file can take them for the characters.
    let escaped = |units: &[u16]| {
        let text: String = units.iter().map(|unit| format!("{}u{unit:04x}", '\\')).collect();
        format!("\"{text}\"")
    };
    assert_eq!(escaped(&[0xd83d, 0xde00]).len(), 14);
    assert_eq!(read(&escaped(&[0xd83d, 0xde00, 0xe9, 0x41])), Ok(Json::string("\u{1f600}\u{e9}A")));
    assert_eq!(read(&escaped(&[0xd800, 0xdc00])), Ok(Json::string("\u{10000}")));
    assert_eq!(read(&escaped(&[0xdbff, 0xdfff])), Ok(Json::string("\u{10ffff}")));
    assert_eq!(read(&escaped(&[0xd801, 0xdc37])), Ok(Json::string("\u{10437}")));
    assert_eq!(read(&escaped(&[0x20ac, 0x8, 0x1f])), Ok(Json::string("\u{20ac}\u{8}\u{1f}")));
    assert_eq!(read(&escaped(&[0xd83d, 0x41])).unwrap_err().what, "a surrogate without its pair");
    assert_eq!(read(&escaped(&[0xd83d])).unwrap_err().what, "a surrogate without its pair");
    assert_eq!(read(&escaped(&[0xde00])).unwrap_err().what, "a surrogate without its pair");
    assert_eq!(read(&escaped(&[0xd83d, 0xd83d])).unwrap_err().what, "a surrogate without its pair");
    assert_eq!(read(r#""\ud83dA""#).unwrap_err().what, "a surrogate without its pair");
    assert_eq!(read(r#""\ud83dx""#).unwrap_err().what, "a surrogate without its pair");
    // A space is the first character that is written as it is.
    assert_eq!(cjson::print(&Json::string(" a b")), "\" a b\"");
    assert_eq!(cjson::print(&Json::string("\u{1f} ")), "\"\\u001f \"");
    assert_eq!(Json::string("x").as_str(), Some("x"));
    assert_eq!(Json::string("").as_str(), Some(""));
    assert_eq!(Json::Null.as_str(), None);
    assert_eq!(Json::Bool(true).as_str(), None);
    // Objects count for the depth as arrays do.
    let deep = |n: usize| [r#"{"a":"#.repeat(n), "1".to_string(), "}".repeat(n)].concat();
    // The number in the innermost object is one level further in.
    assert!(read(&deep(cjson::MAX_DEPTH)).is_ok());
    assert_eq!(read(&deep(cjson::MAX_DEPTH + 1)).unwrap_err().what, "nested too deep");
    // Two numbers of 17 digits are as near to this double as each other:
    // the one with the even last digit, upwards here and downwards in
    // the table of the standard.
    assert_eq!(cjson::print(&Json::number(1_424_953_923_781_206.75).unwrap()), "1424953923781206.8");
    assert_eq!(cjson::print(&Json::number(1_424_953_923_781_206.25).unwrap()), "1424953923781206.2");
    assert_eq!(cjson::print(&Json::number(0.5).unwrap()), "0.5");
    assert_eq!(cjson::print(&Json::number(2.5).unwrap()), "2.5");
    assert_eq!(cjson::print(&Json::number(1e21).unwrap()), "1e+21");
    assert_eq!(cjson::print(&Json::number(999_999_999_999_999_900_000.0).unwrap()), "999999999999999900000");
    assert_eq!(cjson::print(&Json::number(0.000_001).unwrap()), "0.000001");
    assert_eq!(cjson::print(&Json::number(0.000_000_1).unwrap()), "1e-7");
    assert_eq!(cjson::print(&Json::number(-0.0).unwrap()), "0");
}

#[test]
fn the_small_readers_of_dp_toml() {
    assert_eq!(Fallback::parse("local"), Some(Fallback::Local));
    assert_eq!(Fallback::parse("unresolved"), Some(Fallback::Unresolved));
    assert_eq!(Fallback::parse("Local"), None);
    assert_eq!(Fallback::parse(""), None);
    assert_eq!(InvalidAnswer::parse("continue"), Some(InvalidAnswer::Continue));
    assert_eq!(InvalidAnswer::parse("stop"), Some(InvalidAnswer::Stop));
    assert_eq!(InvalidAnswer::parse("halt"), None);
    // An IPv4 address inside an IPv6 one has dots.
    assert_eq!(cluster_address("tcp://[::ffff:1.2.3.4]:80").as_deref(), Some("[::ffff:1.2.3.4]:80"));
    assert_eq!(cluster_address("tcp://[::1%eth0]:80"), None);
    // An option with a value that it may not have: the error is at the
    // line that sets it, after the white space before its name.
    let text = "[local]\njobs = 2\n\n[cluster]\n  beat_seconds = 1e9\n";
    let error = ProjectConfig::parse(text).unwrap_err();
    assert_eq!(error.offset, text.find("beat_seconds").unwrap(), "{error}");
    assert!(error.what.contains("cluster.beat_seconds"), "{error}");
    assert_eq!(error.to_string(), format!("dp.toml: {} at byte {}", error.what, error.offset));
    let text = "[cluster]\nsilence_seconds = -1.0\n";
    assert_eq!(ProjectConfig::parse(text).unwrap_err().offset, 10);
    // A syntax error is at its byte.
    let text = "[local]\njobs = = 2\n";
    let error = ProjectConfig::parse(text).unwrap_err();
    assert!((8..text.len()).contains(&error.offset), "{error}");
}

#[test]
fn the_registry_gives_the_key_of_a_worker_and_of_no_other() {
    let key = ed25519_dalek::SigningKey::from_bytes(&[7; 32]).verifying_key();
    let other = ed25519_dalek::SigningKey::from_bytes(&[8; 32]).verifying_key();
    let registry =
        Registry { version: 1, workers: vec![("w1".into(), key.to_bytes()), ("w2".into(), other.to_bytes())] };
    assert_eq!(registry.key("w1"), Some(key));
    assert_eq!(registry.key("w2"), Some(other));
    assert_eq!(registry.key("w3"), None);
    assert_eq!(registry.key(""), None);
}

#[test]
fn the_proof_file_and_the_member_of_a_goal() {
    let dir = std::path::Path::new("/project");
    assert_eq!(proof_file(dir, "src/a/b.rs"), dir.join("why3find.proofs").join("src.a.b.json"));
    assert_eq!(proof_file(dir, "/project/x.mlw"), dir.join("why3find.proofs").join("x.json"));
    // Padding before the last group: the group after the one that it
    // ends, however far in.
    let offset = |member: &str| DpEntry::from_member(member, LIMIT).unwrap_err().0.offset;
    assert_eq!(offset("KDg6KDg=KDg6"), 8);
    assert_eq!(offset("KDg6KDg6KDg=KDg6"), 12);
    assert_eq!(offset("KDg6KDg6KDg6*"), 12);
    // An entry that is refused at its byte 9, 10 and 11: three bytes of
    // the entry are four characters of the member.
    for (bytes, at) in [(&b"(8:dp-entry"[..], 14), (b"(8:dp-entr", 13), (b"(8:dp-ent", 12)] {
        assert_eq!(offset(&base64_encode(bytes)), at, "{}", String::from_utf8_lossy(bytes));
    }
}

/// R3.1 criteria 18 and 19: the provers that are Alt-Ergo, by the name
/// that a Job carries.
#[test]
fn the_prover_names_of_alt_ergo() {
    use dp_formats::cluster::names_alt_ergo;
    for name in ["alt-ergo", "alt-ergo@", "alt-ergo@2.6.0", "Alt-Ergo", "Alt-Ergo@2.6.0"] {
        assert!(names_alt_ergo(name), "{name}");
    }
    for name in ["cvc5", "cvc5@1.4.1", "z3@5.3.2", "", "@alt-ergo", "alt-ergo-fpa@2.6.0", "altergo", "stub@alt-ergo"] {
        assert!(!names_alt_ergo(name), "{name}");
    }
}
