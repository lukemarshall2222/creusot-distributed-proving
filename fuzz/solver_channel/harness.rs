//! The solver channel (R3.1, R7.10): what a Sharing_Solver writes to the
//! Lemma socket of its Job. The solver is a patched program that runs on
//! inputs of anybody, and nobody trusts what it writes.
//!
//! - Reading must not panic. What the parser accepts is the canonical
//!   print of what it reads.
//! - A stream is taken message by message: what is taken is a message of
//!   exactly the bytes that were taken, a stream that is the start of a
//!   message takes nothing, and a stream is never read past the limit.
//! - The text of a message is carried as it is, whatever it is.

use dp_formats::solver_channel::{self, ChannelMessage};

pub fn run(data: &[u8]) {
    if let Ok(message) = ChannelMessage::parse(data, crate::LIMIT) {
        assert_eq!(message.print(), data, "the parser accepted a print that is not canonical");
        assert_eq!(solver_channel::take(data, crate::LIMIT), Ok(Some((message, data.len()))));
    }
    // As a stream, with a limit that the input may be over.
    for limit in [crate::LIMIT, 64] {
        let mut rest = data;
        while let Ok(Some((message, used))) = solver_channel::take(rest, limit) {
            assert!(used > 0 && used <= rest.len() && used <= limit, "{used} bytes of {} with the limit {limit}", rest.len());
            assert_eq!(message.print(), &rest[..used], "the message is not the bytes that were taken");
            rest = &rest[used..];
        }
    }
    // Any bytes are the text of a message.
    for message in [
        ChannelMessage::ExportLemma { text: data.to_vec() },
        ChannelMessage::ImportLemma { text: data.to_vec() },
        ChannelMessage::ExportHint { quantifier: data.to_vec(), terms: vec![data.to_vec(), Vec::new()] },
    ] {
        let printed = message.print();
        assert_eq!(ChannelMessage::parse(&printed, printed.len()), Ok(message));
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    let messages = [
        ChannelMessage::ExportLemma { text: b"(=> (< x y) (<= (+ x 1) y))".to_vec() },
        ChannelMessage::ExportLemma { text: Vec::new() },
        ChannelMessage::ExportHint { quantifier: b"H3".to_vec(), terms: vec![b"(f x)".to_vec(), b"0".to_vec()] },
        ChannelMessage::ExportHint { quantifier: b"H3".to_vec(), terms: Vec::new() },
        ChannelMessage::ImportLemma { text: b"(or p (not q))".to_vec() },
        ChannelMessage::ImportInstance { text: b"(=> true (p (f x)))".to_vec() },
    ];
    let mut seeds: Vec<Vec<u8>> = messages.iter().map(ChannelMessage::print).collect();
    seeds.push(seeds.concat());
    seeds.push(b"(12:export-lemma3:abc".to_vec());
    seeds
}
