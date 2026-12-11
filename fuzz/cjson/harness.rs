//! The canonical JSON codec (RFC 8785; R7.10, design decision D-7): the
//! encoding of evaluation raw data and manifests.
//!
//! - Whatever the reader of any layout accepts prints to a canonical form
//!   that reads back as the same value, by both readers.
//! - The canonical reader accepts exactly the print of the value.
//! - An error is at a byte of the input.
//! - A JSON Lines input that is accepted is the print of its records.
//! - An input over the size limit is refused, whatever it holds.

use dp_formats::cjson::{self, Json};

pub fn run(data: &[u8]) {
    let lenient = cjson::parse(data, crate::LIMIT);
    let canonical = cjson::parse_canonical(data, crate::LIMIT);
    match &lenient {
        Ok(value) => {
            let printed = cjson::print(value);
            assert_eq!(cjson::parse_canonical(printed.as_bytes(), usize::MAX).as_ref(), Ok(value), "the print does not read back");
            assert_eq!(cjson::parse(printed.as_bytes(), usize::MAX).as_ref(), Ok(value));
            match &canonical {
                Ok(same) => {
                    assert_eq!(same, value);
                    assert_eq!(printed.as_bytes(), data, "an input that is not canonical was accepted");
                }
                Err(error) => {
                    assert_ne!(printed.as_bytes(), data, "the canonical form was refused");
                    assert!(error.offset <= data.len());
                }
            }
        }
        Err(error) => {
            assert!(error.offset <= data.len(), "an error outside the input");
            assert_eq!(canonical.as_ref(), Err(error), "the canonical reader takes what the reader refuses");
        }
    }
    match cjson::parse_lines(data, crate::LIMIT) {
        Ok(records) => {
            let printed: String = records.iter().map(cjson::print_line).collect();
            assert_eq!(printed.as_bytes(), data, "lines that are not the print of their records were accepted");
        }
        Err(error) => assert!(error.offset <= data.len()),
    }
    // The limit is checked before anything is read.
    if !data.is_empty() {
        assert!(cjson::parse(data, data.len() - 1).is_err(), "an input over the limit was accepted");
        assert!(cjson::parse_lines(data, data.len() - 1).is_err());
    }
}

pub fn seeds() -> Vec<Vec<u8>> {
    let record = Json::object([
        ("file".to_string(), Json::string("src/lib.rs")),
        ("seed".to_string(), Json::Null),
        ("limit_us".to_string(), Json::uint(1_000_000).unwrap()),
        ("ratio".to_string(), Json::number(0.000_001_5).unwrap()),
        ("big".to_string(), Json::number(1e21).unwrap()),
        ("ok".to_string(), Json::Bool(true)),
        ("names".to_string(), Json::Array(vec![Json::string("\u{20ac}\n\"\\"), Json::string("\u{1f600}\u{fb33}")])),
        ("nested".to_string(), Json::object([("a".to_string(), Json::Array(vec![]))]).unwrap()),
    ])
    .unwrap();
    vec![
        cjson::print(&record).into_bytes(),
        [cjson::print_line(&record), cjson::print_line(&Json::Array(vec![Json::Bool(false)]))].concat().into_bytes(),
        b"[-0.0,1E2,1.50,\"\\u0041\\ud83d\\ude00\\/\"]".to_vec(),
        // Not canonical, or not JSON.
        b"{ \"b\" : 1, \"a\" : [ ] }".to_vec(),
        b"{\"a\":1,\"a\":2}".to_vec(),
        b"[1e999,\"\\ud800\",01]".to_vec(),
    ]
}
