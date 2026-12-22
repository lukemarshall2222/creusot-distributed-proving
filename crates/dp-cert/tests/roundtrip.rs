// Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
// P-ID: P5.2.9, P5.2.10, P7.10.1, P7.10.2, P7.10.3, P7.10.4, P7.10.6, P7.10.7

//! The proof codecs (R7.10): CPC proofs and Alethe proofs in their
//! supported fragment, Composed_Certificates, and the record of a checker
//! run that the Certificate_Store keeps.
//!
//! For any proof value, `parse(print(v)) = v`; for any text that the parser
//! accepts, `parse(print(parse(t))) = parse(t)` and the print is canonical;
//! a text over the size limit is refused before it is read; and a text
//! with bytes that are no command is refused with an offset inside it.

use dp_cert::{
    check::RECORD_LIMIT,
    compose::Composed,
    proof::{AletheCommand, AletheProof, CpcCommand, CpcProof, CpcStep, Proof, ProofError, Term},
};
use dp_core::fragment::Format;
use dp_cert::{CheckRecord, CheckerOutcome};
use dp_formats::{hash::Hash, limits};
use proptest::prelude::*;

/// An atom: a symbol, a keyword-free name, a number, a string with quotes
/// in it, or a quoted symbol.
fn atom() -> impl Strategy<Value = String> {
    prop_oneof![
        "[a-zA-Z@$_.!<=>+*/-][a-zA-Z0-9@$_.!<=>+*/-]{0,6}",
        "-?[0-9]{1,4}(\\.[0-9]{1,3})?",
        "\"([a-z (;)|]|\"\"){0,6}\"",
        "\\|[a-z (;)\"]{0,6}\\|",
        "#b[01]{1,6}",
    ]
}

fn name() -> impl Strategy<Value = String> {
    "[a-zA-Z@_][a-zA-Z0-9@_.]{0,5}"
}

fn term() -> impl Strategy<Value = Term> {
    let leaf = prop_oneof![atom().prop_map(Term::Atom), ":[a-z]{1,5}".prop_map(Term::Atom)];
    leaf.prop_recursive(4, 24, 5, |inner| prop::collection::vec(inner, 0..5).prop_map(Term::List))
}

/// A term that is no keyword: the conclusion of a step.
fn formula() -> impl Strategy<Value = Term> {
    term().prop_filter("a keyword", |t| !t.as_atom().is_some_and(|a| a.starts_with(':')))
}

fn terms() -> impl Strategy<Value = Option<Vec<Term>>> {
    prop::option::of(prop::collection::vec(term(), 0..4))
}

fn names() -> impl Strategy<Value = Option<Vec<String>>> {
    prop::option::of(prop::collection::vec(name(), 0..4))
}

fn cpc_step() -> impl Strategy<Value = CpcStep> {
    (name(), prop::option::of(formula()), name(), terms(), terms())
        .prop_map(|(name, conclusion, rule, premises, args)| CpcStep { name, conclusion, rule, premises, args })
}

fn cpc_command() -> impl Strategy<Value = CpcCommand> {
    prop_oneof![
        (name(), term()).prop_map(|(name, formula)| CpcCommand::Assume { name, formula }),
        (name(), term()).prop_map(|(name, formula)| CpcCommand::AssumePush { name, formula }),
        cpc_step().prop_map(CpcCommand::Step),
        cpc_step().prop_map(CpcCommand::StepPop),
    ]
}

fn cpc() -> impl Strategy<Value = CpcProof> {
    prop::collection::vec(cpc_command(), 0..8).prop_map(CpcProof)
}

fn alethe_command() -> impl Strategy<Value = AletheCommand> {
    prop_oneof![
        (name(), term()).prop_map(|(name, formula)| AletheCommand::Assume { name, formula }),
        (name(), prop::collection::vec(term(), 0..4), name(), names(), terms(), names()).prop_map(
            |(name, clause, rule, premises, args, discharge)| AletheCommand::Step { name, clause, rule, premises, args, discharge }
        ),
        (name(), terms()).prop_map(|(step, args)| AletheCommand::Anchor { step, args }),
    ]
}

fn alethe() -> impl Strategy<Value = AletheProof> {
    prop::collection::vec(alethe_command(), 0..8).prop_map(AletheProof)
}

/// The text with other white space between its tokens: more of it, and
/// none where a parenthesis stands.
fn respaced(text: &[u8], seed: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut k = 0;
    let (mut string, mut quoted) = (false, false);
    for (i, b) in text.iter().enumerate() {
        match b {
            b'"' if !quoted => string = !string,
            b'|' if !string => quoted = !quoted,
            _ => {}
        }
        if string || quoted || !matches!(b, b' ' | b'\n') {
            out.push(*b);
            continue;
        }
        let pick = seed.get(k % seed.len().max(1)).copied().unwrap_or(0);
        k += 1;
        let beside = |j: usize| matches!(text.get(j), Some(b'(' | b')'));
        match pick % 4 {
            0 if (i > 0 && beside(i - 1)) || beside(i + 1) => {}
            1 => out.extend(b" \t\r\n "),
            2 => out.extend(b"\n\n"),
            _ => out.push(*b),
        }
    }
    out
}

const LIMIT: usize = 1 << 20;

fn offset_inside(e: &ProofError, text: &[u8]) -> bool {
    e.offset <= text.len()
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("roundtrip_proofs", 1500))]

    // Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
    #[test]
    fn a_cpc_proof_is_read_back_from_its_print(proof in cpc(), seed in prop::collection::vec(any::<u8>(), 1..16)) {
        prop_assert!(proof.well_formed());
        let text = proof.print();
        prop_assert_eq!(&CpcProof::parse(&text, LIMIT).unwrap(), &proof);
        // Another text of the same proof prints to the canonical one.
        let other = respaced(&text, &seed);
        let read = CpcProof::parse(&other, LIMIT).unwrap();
        prop_assert_eq!(&read, &proof);
        prop_assert_eq!(read.print(), text);
    }

    #[test]
    fn an_alethe_proof_is_read_back_from_its_print(proof in alethe(), seed in prop::collection::vec(any::<u8>(), 1..16)) {
        prop_assert!(proof.well_formed());
        let text = proof.print();
        prop_assert_eq!(&AletheProof::parse(&text, LIMIT).unwrap(), &proof);
        let other = respaced(&text, &seed);
        let read = AletheProof::parse(&other, LIMIT).unwrap();
        prop_assert_eq!(&read, &proof);
        prop_assert_eq!(read.print(), text);
    }

    // P5.2.10, P7.10.4, P7.10.7: any bytes are refused or read, without a
    // panic, and what is refused is refused at a place inside the text.
    #[test]
    fn any_text_is_read_or_refused(
        proof in cpc(),
        other in alethe(),
        junk in prop::collection::vec(prop::sample::select(b"() \n\"|;:@ax1".to_vec()), 0..40),
        at in any::<prop::sample::Index>(),
    ) {
        for text in [proof.print(), other.print()] {
            let mut changed = text.clone();
            let at = at.index(changed.len() + 1);
            changed.splice(at..at, junk.iter().copied());
            for format in [Format::Cpc, Format::Alethe] {
                match Proof::parse(format, &changed, LIMIT) {
                    Ok(read) => prop_assert_eq!(Proof::parse(format, &read.print(), LIMIT).unwrap(), read),
                    Err(e) => prop_assert!(offset_inside(&e, &changed), "{e}"),
                }
                // P7.10.6: over the limit, the text is not read.
                if !text.is_empty() {
                    let e = Proof::parse(format, &text, text.len() - 1).unwrap_err();
                    prop_assert_eq!((e.offset, e.what), (0, "the text is over the size limit"));
                }
            }
            // Bytes after the last command are no proof.
            let mut trailing = text.clone();
            trailing.extend(b" x");
            prop_assert!(CpcProof::parse(&trailing, LIMIT).is_err() && AletheProof::parse(&trailing, LIMIT).is_err());
        }
    }

    #[test]
    fn a_composed_certificate_is_read_back_from_its_print(
        proof in prop_oneof![cpc().prop_map(Proof::Cpc), alethe().prop_map(Proof::Alethe)],
        input in prop::collection::vec(any::<u8>(), 0..80),
        driver in prop::collection::vec(any::<u8>(), 0..12),
        pipeline in prop::collection::vec(any::<u8>(), 0..12),
        flip in any::<prop::sample::Index>(),
    ) {
        let composed = Composed::new(&proof, &input, &driver, &pipeline);
        let bytes = composed.print();
        let read = Composed::parse(&bytes, limits::COMPOSED_CERTIFICATE).unwrap();
        prop_assert_eq!(&read, &composed);
        prop_assert_eq!(read.print(), bytes.clone());
        prop_assert_eq!(Proof::parse(read.format, &read.proof, LIMIT).unwrap(), proof);
        // A container with one byte changed is not read as another
        // certificate for the same Task_Hash: it is refused, or it is read
        // with what its own bytes say and prints to them.
        let mut changed = bytes.clone();
        let at = flip.index(changed.len());
        changed[at] ^= 1;
        match Composed::parse(&changed, limits::COMPOSED_CERTIFICATE) {
            Err(_) => {}
            Ok(other) => {
                prop_assert_eq!(other.print(), changed);
                prop_assert!(other != composed);
            }
        }
        prop_assert!(Composed::parse(&bytes, bytes.len() - 1).is_err());
        let mut trailing = bytes.clone();
        trailing.push(b' ');
        prop_assert!(Composed::parse(&trailing, limits::COMPOSED_CERTIFICATE).is_err());
    }
}

/// What a real cvc5 prints is read, and printed as it was.
#[test]
fn a_proof_as_cvc5_prints_it_is_its_own_canonical_print() {
    let text = "(assume @p1 (> x 2))\n\
(assume @p2 (forall (@list (@var \"z\" Int)) (> (f (@var \"z\" Int)) (@var \"z\" Int))))\n\
(step @p4 :rule bool-double-not-elim :args ((>= x 3)))\n\
(step @p46 :rule instantiate :premises (@p2) :args ((@list x)))\n\
(assume-push @p111 (>= x 3))\n\
(step @p87 false :rule eq_resolve :premises (@p46 @p4))\n\
(step-pop @p115 :rule scope :premises (@p87))\n\
(step @p88 :rule process_scope :premises (@p115) :args (false))\n\
(step @p110 false :rule chain_m_resolution :premises (@p88 @p46) :args (false (@list true true false) (@list (>= (+ x (* -1 (f x))) 0) (>= (f x) 3) (>= x 3))))\n";
    let proof = CpcProof::parse(text.as_bytes(), LIMIT).unwrap();
    assert_eq!(proof.print(), text.as_bytes());
    assert_eq!(proof.0.len(), 9);
    assert_eq!(proof.assumed().len(), 2);
}

fn check_record() -> impl Strategy<Value = CheckRecord> {
    (
        ("[a-z]{0,8}", "[0-9a-z.+-]{0,12}", any::<[u8; 32]>(), any::<[u8; 32]>()),
        prop::collection::vec("[ -~]{0,20}", 0..5),
        prop::option::of(prop_oneof![0u32..3, any::<u32>()]),
        prop::collection::vec(any::<u8>(), 0..80),
        prop_oneof![Just(CheckerOutcome::Accept), Just(CheckerOutcome::AcceptWithTrustSteps), Just(CheckerOutcome::Reject)],
    )
        .prop_map(|((checker, version, binary, signature), options, status, output, outcome)| CheckRecord {
            checker,
            version,
            binary_hash: Hash(binary),
            options,
            signature_hash: Hash(signature),
            status,
            output,
            outcome,
        })
}

proptest! {
    #![proptest_config(dp_testkit::config::cases("roundtrip_check_record", 1500))]

    // Feature: creusot-distributed-proving, Property 34: Exchanged formats parse strictly and print canonically
    #[test]
    fn a_checker_output_record_is_read_back_from_its_print(
        record in check_record(),
        other in check_record(),
        at in any::<prop::sample::Index>(),
        change in (0u8..3, any::<u8>()),
        junk in prop::collection::vec(any::<u8>(), 0..120),
    ) {
        let printed = record.print();
        prop_assert_eq!(CheckRecord::parse(&printed, printed.len()), Ok(record.clone()));
        // The limit is checked first, and a record of exactly its size is read.
        prop_assert!(CheckRecord::parse(&printed, printed.len() - 1).is_err());
        // Two records print alike only if they are one.
        prop_assert_eq!(other.print() == printed, other == record);
        // A changed byte, a missing byte and a byte too many: refused, or
        // another record in its own canonical form. Never the same one.
        let mut changed = printed.clone();
        let i = at.index(changed.len());
        match change.0 {
            0 => changed[i] ^= change.1 | 1,
            1 => { changed.remove(i); }
            _ => changed.insert(i, change.1),
        }
        match CheckRecord::parse(&changed, RECORD_LIMIT) {
            Ok(read) => {
                prop_assert_eq!(read.print(), changed);
                prop_assert_ne!(read, record.clone());
            }
            Err(e) => prop_assert!(e.starts_with("checker-output: "), "{}", e),
        }
        // Bytes after the record are refused.
        let mut longer = printed.clone();
        longer.push(b' ');
        prop_assert!(CheckRecord::parse(&longer, RECORD_LIMIT).is_err());
        // Any bytes: read only as their own canonical print.
        if let Ok(read) = CheckRecord::parse(&junk, RECORD_LIMIT) {
            prop_assert_eq!(read.print(), junk);
        }
    }
}

/// A number is written in one way: a leading zero, a sign and a status
/// beyond 32 bits are other spellings or no status.
#[test]
fn the_exit_status_of_a_record_has_one_spelling() {
    let record = CheckRecord::accepting(Hash([2; 32]), Hash([3; 32]));
    let printed = record.print();
    let text = |from: &str, to: &str| {
        let i = printed.windows(from.len()).position(|w| w == from.as_bytes()).expect("the status is in the print");
        let mut out = printed[..i].to_vec();
        out.extend_from_slice(to.as_bytes());
        out.extend_from_slice(&printed[i + from.len()..]);
        out
    };
    assert_eq!(CheckRecord::parse(&printed, RECORD_LIMIT), Ok(record.clone()));
    let signal = CheckRecord::parse(&text("1:0", "6:signal"), RECORD_LIMIT).unwrap();
    assert_eq!(signal, CheckRecord { status: None, ..record.clone() });
    let large = CheckRecord::parse(&text("1:0", "10:4294967295"), RECORD_LIMIT).unwrap();
    assert_eq!(large.status, Some(u32::MAX));
    for other in ["2:00", "2:+0", "2:-0", "10:4294967296", "0:", "4:none", "3:0x0"] {
        assert!(CheckRecord::parse(&text("1:0", other), RECORD_LIMIT).is_err(), "{other}");
    }
    // An outcome outside the table, and a hash of another length.
    assert!(CheckRecord::parse(&text("6:accept)", "8:accepted)"), RECORD_LIMIT).is_err());
    assert!(CheckRecord::parse(&text("5:ethos", "5:ethos1:x"), RECORD_LIMIT).is_err());
}

/// The size limits are those of the registry.
#[test]
fn the_formats_have_their_limits() {
    assert_eq!(limits::of("checker-output"), Some(RECORD_LIMIT));
    assert_eq!(limits::of("cpc-proof"), Some(limits::CPC_PROOF));
    assert_eq!(limits::of("alethe-proof"), Some(limits::ALETHE_PROOF));
    assert_eq!(limits::of("composed-certificate"), Some(limits::COMPOSED_CERTIFICATE));
    assert!(limits::COMPOSED_CERTIFICATE > limits::CPC_PROOF);
}

/// R5.4 criterion 1: the same certificate checked twice is one entry of
/// the Certificate_Store. The pinned checker names its reference file in
/// warnings, and that file has another path in every run (found by the
/// certificate canaries on 2026-12-21: the content hash of an entry
/// changed with every check). The record keeps `<input>` for the path.
// P-ID: P5.4.2
#[test]
fn the_record_of_a_run_does_not_depend_on_where_its_reference_file_was() {
    use dp_cert::output_for_record;
    let said = |path: &str| format!("{path}:132.70: Unprocessed attribute NONE\ncorrect\n").into_bytes();
    let one = output_for_record(&said("/tmp/nix-shell.a/dp-frontend-4288/run2199023255560.reference.smt2"), ".reference.smt2");
    let two = output_for_record(&said("/var/folders/x y/dp-frontend-5223/run7.reference.smt2"), ".reference.smt2");
    assert_eq!(String::from_utf8(one.clone()).unwrap(), "<input>:132.70: Unprocessed attribute NONE\ncorrect\n");
    // A directory with a space in its name: the words before the last one
    // of the path stay, so the two records differ. No path that a
    // Session uses has one: the directory is made by the Front_End.
    assert_ne!(one, two);
    let two = output_for_record(&said("/var/folders/xy/dp-frontend-5223/run7.reference.smt2"), ".reference.smt2");
    assert_eq!(one, two);
    // More than one path, a path in the middle of a line, and none.
    let text = b"warning at a/b.reference.smt2 and c.reference.smt2\n\tin d/reference.smt2: x\ncorrect\n";
    assert_eq!(
        String::from_utf8(output_for_record(text, "reference.smt2")).unwrap(),
        "warning at <input> and <input>\n\tin <input>: x\ncorrect\n"
    );
    assert_eq!(output_for_record(b"correct\n", ".reference.smt2"), b"correct\n");
    assert_eq!(output_for_record(b"correct\n", ""), b"correct\n");
    // What decides the outcome is not touched.
    for output in [&b"correct\n"[..], b"incorrect\n", b"", b"Error: x\n"] {
        assert_eq!(dp_cert::outcome(Some(0), &output_for_record(output, ".reference.smt2")), dp_cert::outcome(Some(0), output));
    }
}
