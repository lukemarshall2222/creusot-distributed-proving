//! R7.10 criterion 5: the size limit of each format is one named value,
//! the one that the format registry states.

use dp_formats::{dptoml::ProjectConfig, limits, lockfile::LockFile};

const INDEX: &str = include_str!("../../../docs/formats/index.toml");

/// `(name, size_limit)` of the `[[format]]` entries of the registry.
fn registered() -> Vec<(String, String)> {
    let index: toml::Value = toml::from_str(INDEX).unwrap();
    index["format"]
        .as_array()
        .unwrap()
        .iter()
        .map(|f| (f["name"].as_str().unwrap().to_string(), f["size_limit"].as_str().unwrap().to_string()))
        .collect()
}

#[test]
fn the_registry_states_the_limits_of_the_codec() {
    let registered = registered();
    let named: Vec<(String, String)> =
        limits::REGISTERED.iter().map(|(name, limit)| (name.to_string(), limit.to_string())).collect();
    // The same formats in the same order, with the same values: a format
    // without a constant, or a constant without an entry, fails here.
    assert_eq!(registered, named);
    for (name, limit) in limits::REGISTERED {
        assert_eq!(limits::of(name), Some(limit));
        assert!(limit > 0, "{name}");
    }
    assert_eq!(limits::of("no-such-format"), None);
    // A Result message is a protocol message.
    assert!(limits::PROTOCOL_MESSAGES >= limits::RESULT_MESSAGE);
}

#[test]
fn no_limit_is_left_open() {
    assert!(!INDEX.contains("TBD-22"), "a size limit of the registry is not settled");
}

// The two formats whose codecs take no limit from a caller check their
// own, before parsing: the answer names the limit, not a place in the text.
#[test]
fn a_lock_file_and_a_configuration_over_the_limit_are_refused_unparsed() {
    // Not TOML at all: a parser that ran would report byte 0.
    let lock = "?".repeat(limits::LOCK_FILE + 1);
    let error = LockFile::parse(&lock).unwrap_err();
    assert_eq!((error.what.as_str(), error.offset), ("larger than the size limit", limits::LOCK_FILE));
    assert_eq!(LockFile::parse_lenient(&lock).unwrap_err().offset, limits::LOCK_FILE);
    let at_the_limit = LockFile::parse_lenient(&"?".repeat(limits::LOCK_FILE)).unwrap_err();
    assert_ne!(at_the_limit.what, "larger than the size limit");

    let config = "?".repeat(limits::SOLVER_CONFIGURATION + 1);
    let error = ProjectConfig::parse(&config).unwrap_err();
    assert_eq!((error.what.as_str(), error.offset), ("larger than the size limit", limits::SOLVER_CONFIGURATION));
    let at_the_limit = ProjectConfig::parse(&"?".repeat(limits::SOLVER_CONFIGURATION)).unwrap_err();
    assert_ne!(at_the_limit.what, "larger than the size limit");
}
