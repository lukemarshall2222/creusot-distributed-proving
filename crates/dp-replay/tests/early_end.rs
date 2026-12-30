// Feature: creusot-distributed-proving, Property 31: Offline replay confirms exactly what the evidence supports
// P-ID: P7.6.5 (the exit status is 0 only when every proof-labelled Verdict is confirmed)

//! A why3find that ends before it has gone through the proof files (found
//! 2026-12-22). The replay took the end of why3find's output for the end
//! of the run: a why3find that was gone after its greeting left a report
//! without an entry, and with it the exit status 0. Now a run is a replay
//! only if why3find said that it was done and the proof files had a Goal
//! entry.
//!
//! The why3find here is a script that writes the messages of a file and
//! ends. The Lock_File pins it, so that it is what the replay starts.

use std::{fs, os::unix::fs::PermissionsExt, path::PathBuf};

use dp_formats::{
    dispatch::FromWhy3find,
    hash::sha256,
    lockfile::{current_platform, Kind, LockFile},
    sexp,
};
use dp_replay::{replay, Config, ReplayError};

/// The Lock_File of this repository, or the one that the shell names.
fn lock_text() -> String {
    match std::env::var_os("DP_LOCK") {
        Some(path) => fs::read_to_string(path).unwrap(),
        None => include_str!("../../../deps/lock.toml").to_string(),
    }
}

/// A replay with a why3find that writes `messages` and ends. `None`, with
/// a notice, where the Lock_File has no pin of why3find for this platform
/// to put the script in the place of.
fn run(name: &str, messages: &[FromWhy3find]) -> Option<Result<usize, ReplayError>> {
    let text = lock_text();
    let lock = LockFile::parse(&text).unwrap();
    let Some((_, pinned)) = lock.pins(Kind::Why3find, &current_platform()).next() else {
        eprintln!("the Lock_File has no why3find for {}: test skipped", current_platform());
        return None;
    };
    let dir: PathBuf = std::env::temp_dir().join(format!("dp-replay-early-{}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let written: Vec<u8> = messages.iter().flat_map(|m| sexp::print(&m.encode())).collect();
    fs::write(dir.join("messages"), written).unwrap();
    let script = format!("#!/bin/sh\ncat '{}'\n", dir.join("messages").display());
    let why3find = dir.join("why3find");
    fs::write(&why3find, &script).unwrap();
    fs::set_permissions(&why3find, fs::Permissions::from_mode(0o755)).unwrap();
    let text = text.replace(&pinned.to_hex(), &sha256(script.as_bytes()).to_hex());
    let config = Config {
        why3find,
        lock: LockFile::parse(&text).unwrap(),
        lock_hash: sha256(text.as_bytes()),
        dir: dir.clone(),
        args: vec!["arith.mlw".into()],
        allowed_options: Vec::new(),
        checker: None,
    };
    let result = replay(config).map(|report| report.entries.len());
    fs::remove_dir_all(dir).unwrap();
    Some(result)
}

fn incomplete(result: Option<Result<usize, ReplayError>>, wanted: &str) {
    match result {
        None => {}
        Some(Err(ReplayError::Incomplete(why))) => assert!(why.contains(wanted), "{why}"),
        Some(other) => panic!("the run is taken for a replay: {:?}", other.map_err(|e| e.to_string())),
    }
}

#[test]
fn a_why3find_that_is_gone_after_its_greeting_replays_nothing() {
    incomplete(run("greeting", &[FromWhy3find::Hello { version: 1 }]), "before it had gone through the proof files");
    incomplete(run("silent", &[]), "before it had gone through the proof files");
}

#[test]
fn proof_files_without_a_goal_entry_are_no_replay() {
    incomplete(run("empty", &[FromWhy3find::Hello { version: 1 }, FromWhy3find::Done]), "no Goal entry");
}
