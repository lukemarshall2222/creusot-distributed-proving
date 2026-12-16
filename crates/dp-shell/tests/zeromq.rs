// Feature: creusot-distributed-proving, the transport is ZeroMQ on TCP (design: Transport, AS-4)

//! The connection of `dp_shell::net` against libzmq: a DEALER socket of
//! pyzmq talks to it in both directions, as the end that connects and as
//! the end that listens.
//!
//! Needs a `python3` with the module `zmq` (the Nix shells have it).
//! Without it the test passes with a notice; with `DP_REQUIRE_TOOLS` it
//! fails.

use std::{
    io::Write,
    net::TcpListener,
    process::{Command, Stdio},
    time::Duration,
};

use dp_formats::{
    cluster::{Envelope, Message},
    sexp,
};
use dp_shell::net::{Connection, Event};

/// The peer: a DEALER socket that sends the frames it is given, one
/// message each, and prints each message that it receives as one line of
/// hexadecimal digits. A message of more than one frame is printed with
/// `+` between the frames.
const PEER: &str = r#"
import sys, zmq
mode, address, count = sys.argv[1], sys.argv[2], int(sys.argv[3])
context = zmq.Context()
socket = context.socket(zmq.DEALER)
socket.setsockopt(zmq.LINGER, 5000)
if mode == "bind":
    socket.bind(address)
    print(socket.getsockopt_string(zmq.LAST_ENDPOINT), flush=True)
else:
    socket.connect(address)
for line in sys.stdin:
    socket.send(bytes.fromhex(line.strip()))
for _ in range(count):
    if not socket.poll(20000):
        sys.exit("nothing arrived")
    print("+".join(frame.hex() for frame in socket.recv_multipart()), flush=True)
socket.close()
context.term()
"#;

fn python_with_zmq() -> bool {
    let found = Command::new("python3")
        .args(["-c", "import zmq"])
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false);
    if !found {
        assert!(std::env::var_os("DP_REQUIRE_TOOLS").is_none(), "python3 has no module zmq");
        eprintln!("python3 has no module zmq: the test against libzmq is skipped");
    }
    found
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn messages() -> Vec<Message> {
    vec![
        Message::Heartbeat,
        Message::Cancel { job_id: "job-1".into() },
        // Longer than 255 bytes: the long form of a frame.
        Message::Failed { job_id: "j".into(), reason: "r".repeat(70_000) },
        Message::Welcome { incarnation: 7 },
    ]
}

/// The messages as they travel, with the identifiers that the first end to
/// send them on a connection gives them.
fn envelopes() -> Vec<Envelope> {
    messages().into_iter().enumerate().map(|(id, message)| Envelope { id: id as u64, message }).collect()
}

fn exchange(mut connection: Connection, mut peer: std::process::Child) {
    let sent = envelopes();
    let printed: Vec<Vec<u8>> = sent.iter().map(|m| sexp::print(&m.encode())).collect();
    // Peer to us.
    let mut stdin = peer.stdin.take().unwrap();
    for bytes in &printed {
        writeln!(stdin, "{}", hex(bytes)).unwrap();
    }
    drop(stdin);
    for msg in &sent {
        match connection.poll(Duration::from_secs(20)) {
            Event::Message(got) => assert_eq!(got, *msg),
            other => panic!("{other:?}"),
        }
    }
    // Us to the peer: it sees each message as one frame with the
    // canonical S-expression, and nothing else.
    for msg in &sent {
        connection.send(&msg.message).unwrap();
    }
    let out = peer.wait_with_output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let lines: Vec<&str> = std::str::from_utf8(&out.stdout).unwrap().lines().collect();
    let expected: Vec<String> = printed.iter().map(|b| hex(b)).collect();
    assert_eq!(lines[lines.len() - expected.len()..], expected[..]);
}

fn peer(mode: &str, address: &str) -> std::process::Child {
    Command::new("python3")
        .args(["-c", PEER, mode, address, &messages().len().to_string()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap()
}

#[test]
fn a_zeromq_dealer_that_connects_is_a_peer() {
    if !python_with_zmq() {
        return;
    }
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let child = peer("connect", &format!("tcp://{}", listener.local_addr().unwrap()));
    let (stream, _) = listener.accept().unwrap();
    exchange(Connection::new(stream).unwrap(), child);
}

#[test]
fn a_zeromq_dealer_that_listens_is_a_peer() {
    if !python_with_zmq() {
        return;
    }
    let mut child = peer("bind", "tcp://127.0.0.1:*");
    // The first line that the peer prints is its address.
    let mut stdout = std::io::BufReader::new(child.stdout.take().unwrap());
    let mut line = String::new();
    std::io::BufRead::read_line(&mut stdout, &mut line).unwrap();
    let address = line.trim().strip_prefix("tcp://").expect("an address").to_string();
    let connection = Connection::connect(&address).unwrap();
    // What the peer prints after its address is read to its end, so that
    // it never waits for a reader.
    let rest = std::thread::spawn(move || {
        let mut text = String::new();
        std::io::Read::read_to_string(&mut stdout, &mut text).unwrap();
        text
    });
    exchange_listening(connection, child);
    let printed: Vec<String> = envelopes().iter().map(|m| hex(&sexp::print(&m.encode()))).collect();
    let text = rest.join().unwrap();
    assert_eq!(text.lines().collect::<Vec<_>>(), printed);
}

/// As `exchange`, for a peer whose standard output the caller reads: it
/// checks what arrives here, and that the peer ends well, which it does
/// only after it received as many messages as were sent.
fn exchange_listening(mut connection: Connection, mut peer: std::process::Child) {
    let sent = envelopes();
    let mut stdin = peer.stdin.take().unwrap();
    for msg in &sent {
        writeln!(stdin, "{}", hex(&sexp::print(&msg.encode()))).unwrap();
    }
    drop(stdin);
    for msg in &sent {
        match connection.poll(Duration::from_secs(20)) {
            Event::Message(got) => assert_eq!(got, *msg),
            other => panic!("{other:?}"),
        }
    }
    for msg in &sent {
        connection.send(&msg.message).unwrap();
    }
    // The peer exits with success only after it received as many
    // messages as were sent.
    let status = peer.wait().unwrap();
    assert!(status.success());
}
