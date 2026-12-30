// Feature: creusot-distributed-proving, Requirement R1.6: the Coordinator stays up for the peers that it has
// (no P-ID of requirements.md states it; audit item 7 of 2026-12-22)

//! Connections that say nothing. The Coordinator drew the nonce of each
//! new connection from a file that it opened for it; with every file
//! descriptor of the process taken by idle connections the open failed,
//! and the Coordinator ended. Now the random source is open from the
//! start, a listener keeps a bounded number of connections, a connection
//! without a nonce is refused, and one that has sent nothing for a while
//! is closed.

use std::{
    io::{BufRead, BufReader, Read},
    net::{SocketAddr, TcpStream},
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

struct Coordinator(Child, SocketAddr);

impl Drop for Coordinator {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// A Coordinator with at most `descriptors` open files, on a port of its
/// own choosing.
fn start(descriptors: u32, more: &[&str]) -> Coordinator {
    let mut child = Command::new("sh")
        .arg("-c")
        .arg(format!("ulimit -n {descriptors}; exec \"$0\" \"$@\""))
        .arg(env!("CARGO_BIN_EXE_dp-coordinator"))
        .args(["--listen", "127.0.0.1:0"])
        .args(more)
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut line = String::new();
    BufReader::new(child.stderr.take().unwrap()).read_line(&mut line).unwrap();
    let address = line.trim().strip_prefix("dp-coordinator: listening on ").unwrap_or_else(|| panic!("{line}")).parse().unwrap();
    Coordinator(child, address)
}

/// A new connection on which the Coordinator has sent the first byte of
/// its challenge. `None` if it sends nothing within `wait`.
fn challenged(address: SocketAddr, wait: Duration) -> Option<TcpStream> {
    let mut stream = TcpStream::connect_timeout(&address, wait).ok()?;
    stream.set_read_timeout(Some(wait)).unwrap();
    let mut byte = [0u8; 1];
    matches!(stream.read(&mut byte), Ok(1)).then_some(stream)
}

#[test]
fn idle_connections_do_not_end_the_coordinator() {
    // With 40 descriptors and two for a connection, the connections below
    // take every one that the process has left.
    let mut coordinator = start(40, &[]);
    let address = coordinator.1;
    assert!(challenged(address, Duration::from_secs(5)).is_some(), "the Coordinator does not answer a first connection");
    let idle: Vec<TcpStream> =
        (0..100).filter_map(|_| TcpStream::connect_timeout(&address, Duration::from_millis(500)).ok()).collect();
    assert!(idle.len() > 20, "{} connections were made", idle.len());
    std::thread::sleep(Duration::from_secs(2));
    assert_eq!(coordinator.0.try_wait().unwrap(), None, "the Coordinator ended under {} idle connections", idle.len());
    // When they are gone, it takes connections again.
    drop(idle);
    let end = Instant::now() + Duration::from_secs(20);
    let mut answered = false;
    while !answered && Instant::now() < end {
        answered = challenged(address, Duration::from_secs(1)).is_some();
    }
    assert!(answered, "the Coordinator takes no connection after the idle ones were closed");
    assert_eq!(coordinator.0.try_wait().unwrap(), None);
}

#[test]
fn a_connection_that_says_nothing_is_closed() {
    let coordinator = start(256, &["--first-message-seconds", "1", "--beat-seconds", "0.5"]);
    let mut stream = challenged(coordinator.1, Duration::from_secs(5)).expect("a challenge");
    // The rest of the challenge, and then the end of the connection.
    stream.set_read_timeout(Some(Duration::from_secs(10))).unwrap();
    let started = Instant::now();
    let mut rest = Vec::new();
    let closed = stream.read_to_end(&mut rest);
    assert!(closed.is_ok(), "the connection is still open after {:?}: {closed:?}", started.elapsed());
    assert!(started.elapsed() >= Duration::from_millis(900), "closed after {:?}", started.elapsed());
}
