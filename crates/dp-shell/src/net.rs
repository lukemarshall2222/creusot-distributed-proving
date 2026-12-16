//! A connection that carries cluster messages as canonical S-expressions
//! over the ZeroMQ wire protocol on TCP (design: Transport, AS-4).
//!
//! The protocol is ZMTP 3.0 with the NULL security mechanism, written
//! here over `std::net`, so that the System needs no ZeroMQ library: a
//! greeting of 64 bytes, the command READY with the socket type DEALER,
//! and then frames. One cluster message is one ZeroMQ message of one
//! frame, whose body is the canonical S-expression of the message with its
//! identifier. This end numbers what it sends on a connection from 0 on. A
//! ZeroMQ DEALER, ROUTER or REP socket of another program can be the
//! other end.
//!
//! Nothing that matters for a label relies on the transport: Results are
//! signed end to end and re-checked locally.

use std::{
    io::{self, Read, Write},
    net::TcpStream,
    sync::mpsc::{self, Receiver, RecvTimeoutError},
    thread,
    time::Duration,
};

use dp_formats::{
    cluster::{Envelope, Message},
    sexp,
};

/// Size limit of one cluster message (`<TBD-22>` of the format).
pub const MESSAGE_LIMIT: usize = dp_formats::limits::PROTOCOL_MESSAGES;

/// The greeting of ZMTP 3.0 with the NULL mechanism: the signature, the
/// version 3.0, the mechanism name, not a server, and filler.
pub fn greeting() -> [u8; 64] {
    let mut g = [0u8; 64];
    g[0] = 0xff;
    g[9] = 0x7f;
    g[10] = 3;
    g[12..16].copy_from_slice(b"NULL");
    g
}

const MORE: u8 = 1;
const LONG: u8 = 2;
const COMMAND: u8 = 4;

/// The socket type that this end announces.
pub const SOCKET_TYPE: &str = "DEALER";

/// The socket types that a DEALER socket may be connected to.
const PEER_TYPES: [&[u8]; 3] = [b"DEALER", b"ROUTER", b"REP"];

fn frame_with(flags: u8, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(body.len() + 9);
    if body.len() <= 255 {
        out.extend([flags, body.len() as u8]);
    } else {
        out.push(flags | LONG);
        out.extend((body.len() as u64).to_be_bytes());
    }
    out.extend_from_slice(body);
    out
}

/// A message of one frame with this body.
pub fn frame(body: &[u8]) -> Vec<u8> {
    frame_with(0, body)
}

/// The frame of a cluster message with its identifier.
pub fn message_frame(id: u64, msg: &Message) -> Vec<u8> {
    frame(&sexp::print(&Envelope { id, message: msg.clone() }.encode()))
}

/// The command READY of the NULL mechanism, with the socket type.
pub fn ready() -> Vec<u8> {
    let mut body = vec![5];
    body.extend_from_slice(b"READY");
    body.push(11);
    body.extend_from_slice(b"Socket-Type");
    body.extend((SOCKET_TYPE.len() as u32).to_be_bytes());
    body.extend_from_slice(SOCKET_TYPE.as_bytes());
    frame_with(COMMAND, &body)
}

/// What this end sends first: the greeting and READY.
pub fn handshake() -> Vec<u8> {
    let mut out = greeting().to_vec();
    out.extend(ready());
    out
}

/// A frame at the start of `buf`.
#[derive(Debug, PartialEq, Eq)]
pub enum Frame {
    /// More bytes are needed.
    Incomplete,
    /// The flags, the body, and the number of bytes that the frame took.
    Whole(u8, Vec<u8>, usize),
}

/// Reads one frame. A body longer than `limit` is refused from the
/// frame's header, before any byte of it is kept.
pub fn parse_frame(buf: &[u8], limit: usize) -> Result<Frame, String> {
    let Some(&flags) = buf.first() else { return Ok(Frame::Incomplete) };
    if flags & !(MORE | LONG | COMMAND) != 0 {
        return Err(format!("a frame with the reserved flags {flags:#04x}"));
    }
    let (size, header) = if flags & LONG == 0 {
        let Some(&size) = buf.get(1) else { return Ok(Frame::Incomplete) };
        (u64::from(size), 2)
    } else {
        let Some(size) = buf.get(1..9) else { return Ok(Frame::Incomplete) };
        (u64::from_be_bytes(size.try_into().expect("eight bytes")), 9)
    };
    if size > limit as u64 {
        return Err(format!("a frame of {size} bytes, over the limit of {limit}"));
    }
    let size = size as usize;
    match buf.get(header..header + size) {
        Some(body) => Ok(Frame::Whole(flags & !LONG, body.to_vec(), header + size)),
        None => Ok(Frame::Incomplete),
    }
}

/// Checks the greeting of the peer: the signature, a version of at least
/// 3.0 and the NULL mechanism.
pub fn check_greeting(g: &[u8; 64]) -> Result<(), String> {
    if g[0] != 0xff || g[9] != 0x7f {
        return Err("not a ZeroMQ greeting".into());
    }
    if g[10] < 3 {
        return Err(format!("ZeroMQ protocol version {}, before 3.0", g[10]));
    }
    let mechanism = &g[12..32];
    if &mechanism[..4] != b"NULL" || mechanism[4..].iter().any(|b| *b != 0) {
        return Err("a security mechanism other than NULL".into());
    }
    Ok(())
}

/// Checks the command READY of the peer: its socket type is one that a
/// DEALER socket talks to.
pub fn check_ready(body: &[u8]) -> Result<(), String> {
    let Some(mut rest) = body.strip_prefix(b"\x05READY") else {
        return Err("the first command is not READY".into());
    };
    while !rest.is_empty() {
        let bad = || "a property of READY that ends early".to_string();
        let name_len = usize::from(rest[0]);
        let name = rest.get(1..1 + name_len).ok_or_else(bad)?;
        rest = &rest[1 + name_len..];
        let len = u32::from_be_bytes(rest.get(..4).ok_or_else(bad)?.try_into().expect("four bytes")) as usize;
        let value = rest.get(4..4 + len).ok_or_else(bad)?;
        rest = &rest[4 + len..];
        if name.eq_ignore_ascii_case(b"Socket-Type") {
            return if PEER_TYPES.contains(&value) {
                Ok(())
            } else {
                Err(format!("the socket type {:?}", String::from_utf8_lossy(value)))
            };
        }
    }
    Err("READY without a socket type".into())
}

/// What the reader of a connection has seen of the protocol so far.
enum Stage {
    Greeting,
    Ready,
    Messages,
}

/// What `Connection::poll` found.
#[derive(Debug)]
pub enum Event {
    Message(Envelope),
    /// Nothing arrived within the timeout.
    Idle,
    /// The peer closed the connection, or sent bytes that are not a message.
    /// Either way nothing more is read from it.
    Closed(Option<String>),
}

/// One end of a connection.
pub struct Connection {
    stream: TcpStream,
    incoming: Receiver<Result<Envelope, String>>,
    /// The identifier of the next message that this end sends.
    next: u64,
    closed: bool,
}

impl Connection {
    pub fn new(stream: TcpStream) -> io::Result<Connection> {
        stream.set_nodelay(true)?;
        let mut reader = stream.try_clone()?;
        let (tx, incoming) = mpsc::channel();
        thread::spawn(move || {
            let mut buf: Vec<u8> = Vec::new();
            let mut chunk = vec![0u8; 1 << 16];
            let mut stage = Stage::Greeting;
            let fail = |tx: &mpsc::Sender<Result<Envelope, String>>, e: String| {
                let _ = tx.send(Err(e));
            };
            loop {
                loop {
                    if let Stage::Greeting = stage {
                        let Some(g) = buf.get(..64) else { break };
                        if let Err(e) = check_greeting(g.try_into().expect("64 bytes")) {
                            return fail(&tx, e);
                        }
                        buf.drain(..64);
                        stage = Stage::Ready;
                        continue;
                    }
                    // A frame holds a message and the few bytes of its
                    // lengths: the limit of a message is checked with it.
                    let (flags, body, used) = match parse_frame(&buf, MESSAGE_LIMIT) {
                        Ok(Frame::Incomplete) => break,
                        Ok(Frame::Whole(flags, body, used)) => (flags, body, used),
                        Err(e) => return fail(&tx, e),
                    };
                    buf.drain(..used);
                    match stage {
                        Stage::Greeting => unreachable!("handled above"),
                        Stage::Ready => {
                            if flags != COMMAND {
                                return fail(&tx, "a message before READY".into());
                            }
                            if let Err(e) = check_ready(&body) {
                                return fail(&tx, e);
                            }
                            stage = Stage::Messages;
                        }
                        // A command after the handshake (a heartbeat of a
                        // later protocol version) carries no message.
                        Stage::Messages if flags & COMMAND != 0 => {}
                        Stage::Messages => {
                            if flags & MORE != 0 {
                                return fail(&tx, "a message of more than one frame".into());
                            }
                            let msg = sexp::parse(&body, MESSAGE_LIMIT)
                                .map_err(|e| e.to_string())
                                .and_then(|value| Envelope::decode(&value).map_err(|e| e.to_string()));
                            let bad = msg.is_err();
                            if tx.send(msg).is_err() || bad {
                                return;
                            }
                        }
                    }
                }
                match reader.read(&mut chunk) {
                    Ok(0) | Err(_) => return,
                    Ok(n) => buf.extend_from_slice(&chunk[..n]),
                }
            }
        });
        // This end's greeting and READY go out before any message.
        let mut stream = stream;
        stream.write_all(&handshake())?;
        Ok(Connection { stream, incoming, next: 0, closed: false })
    }

    pub fn connect(address: &str) -> io::Result<Connection> {
        Connection::new(TcpStream::connect(address)?)
    }

    pub fn send(&mut self, msg: &Message) -> io::Result<()> {
        let id = self.next;
        self.next += 1;
        self.stream.write_all(&message_frame(id, msg))
    }

    pub fn poll(&mut self, timeout: Duration) -> Event {
        if self.closed {
            return Event::Closed(None);
        }
        match self.incoming.recv_timeout(timeout) {
            Ok(Ok(msg)) => Event::Message(msg),
            Ok(Err(e)) => {
                self.closed = true;
                Event::Closed(Some(e))
            }
            Err(RecvTimeoutError::Timeout) => Event::Idle,
            Err(RecvTimeoutError::Disconnected) => {
                self.closed = true;
                Event::Closed(None)
            }
        }
    }
}

impl Drop for Connection {
    fn drop(&mut self) {
        let _ = self.stream.shutdown(std::net::Shutdown::Both);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::net::TcpListener;

    // The greeting, byte for byte as ZMTP 3.0 (RFC 23) gives it for the
    // NULL mechanism.
    #[test]
    fn the_greeting_is_that_of_zmtp_3_0_with_null() {
        let g = greeting();
        assert_eq!(g.len(), 64);
        assert_eq!(&g[..10], &[0xff, 0, 0, 0, 0, 0, 0, 0, 0, 0x7f]);
        assert_eq!(&g[10..12], &[3, 0]);
        assert_eq!(&g[12..16], b"NULL");
        assert!(g[16..].iter().all(|b| *b == 0));
        assert_eq!(check_greeting(&g), Ok(()));
    }

    // READY, byte for byte: a short command frame with the property
    // Socket-Type.
    #[test]
    fn ready_names_the_socket_type() {
        let mut expected = vec![0x04, 28, 5];
        expected.extend_from_slice(b"READY\x0bSocket-Type\x00\x00\x00\x06DEALER");
        assert_eq!(ready(), expected);
        let Frame::Whole(flags, body, used) = parse_frame(&ready(), 1 << 10).unwrap() else { panic!("a whole frame") };
        assert_eq!((flags, used), (COMMAND, ready().len()));
        assert_eq!(check_ready(&body), Ok(()));
    }

    #[test]
    fn a_frame_reads_back_and_a_part_of_it_is_incomplete() {
        for len in [0usize, 1, 255, 256, 70_000] {
            let body: Vec<u8> = (0..len).map(|i| i as u8).collect();
            let bytes = frame(&body);
            // Bodies of at most 255 bytes have the short form.
            assert_eq!(bytes.len(), len + if len <= 255 { 2 } else { 9 });
            assert_eq!(parse_frame(&bytes, 1 << 20), Ok(Frame::Whole(0, body, bytes.len())));
            for cut in 0..bytes.len().min(12) {
                assert_eq!(parse_frame(&bytes[..cut], 1 << 20), Ok(Frame::Incomplete));
            }
            assert_eq!(parse_frame(&bytes[..bytes.len() - 1], 1 << 20).ok(), (len > 0 || bytes.len() > 1).then_some(Frame::Incomplete));
        }
    }

    // The size limit is checked on the header: no body is needed to
    // refuse a frame, so none is kept.
    #[test]
    fn a_frame_over_the_limit_is_refused_from_its_header() {
        assert!(parse_frame(&frame(&[0; 100]), 100).is_ok());
        assert!(parse_frame(&frame(&[0; 101])[..2], 100).is_err());
        let mut huge = vec![LONG];
        huge.extend(u64::MAX.to_be_bytes());
        assert!(parse_frame(&huge, MESSAGE_LIMIT).is_err());
        assert!(parse_frame(&[0x80, 0], 100).is_err(), "reserved flags");
    }

    #[test]
    fn a_greeting_of_another_protocol_or_mechanism_is_refused() {
        let mut g = greeting();
        g[0] = 0;
        assert!(check_greeting(&g).is_err());
        let mut g = greeting();
        g[10] = 2;
        assert!(check_greeting(&g).is_err());
        let mut g = greeting();
        g[12..17].copy_from_slice(b"PLAIN");
        assert!(check_greeting(&g).is_err());
        let mut g = greeting();
        g[12..17].copy_from_slice(b"CURVE");
        assert!(check_greeting(&g).is_err());
        // A later minor version is accepted: its peer speaks 3.0 to us.
        let mut g = greeting();
        g[11] = 1;
        assert_eq!(check_greeting(&g), Ok(()));
    }

    #[test]
    fn ready_with_another_socket_type_or_none_is_refused() {
        let with = |socket: &[u8]| {
            let mut body = b"\x05READY\x0bSocket-Type".to_vec();
            body.extend((socket.len() as u32).to_be_bytes());
            body.extend_from_slice(socket);
            body
        };
        for socket in [&b"DEALER"[..], b"ROUTER", b"REP"] {
            assert_eq!(check_ready(&with(socket)), Ok(()));
        }
        for socket in [&b"PUB"[..], b"SUB", b"PUSH", b"REQ", b""] {
            assert!(check_ready(&with(socket)).is_err());
        }
        assert!(check_ready(b"\x05READY").is_err());
        assert!(check_ready(b"\x05ERROR").is_err());
        assert!(check_ready(b"\x05READY\x0bSocket-Type\x00\x00\x00\x09DEAL").is_err());
        // An identity before the socket type is passed over.
        let mut body = b"\x05READY\x08Identity\x00\x00\x00\x02id".to_vec();
        body.extend_from_slice(&with(b"ROUTER")[6..]);
        assert_eq!(check_ready(&body), Ok(()));
    }

    fn pair() -> (Connection, TcpStream) {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let raw = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        let (stream, _) = listener.accept().unwrap();
        (Connection::new(stream).unwrap(), raw)
    }

    fn closed(connection: &mut Connection) -> Option<String> {
        loop {
            match connection.poll(Duration::from_secs(10)) {
                Event::Closed(why) => return why,
                Event::Idle => panic!("the connection stays open"),
                Event::Message(m) => panic!("a message: {m:?}"),
            }
        }
    }

    // Two ends of this implementation: messages of every size class
    // arrive whole and in order, in both directions.
    #[test]
    fn two_ends_exchange_messages() {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut a = Connection::connect(&listener.local_addr().unwrap().to_string()).unwrap();
        let mut b = Connection::new(listener.accept().unwrap().0).unwrap();
        let long = Message::Failed { job_id: "j".into(), reason: "r".repeat(100_000) };
        for (id, msg) in [Message::Heartbeat, Message::Cancel { job_id: "x".repeat(300) }, long].into_iter().enumerate() {
            a.send(&msg).unwrap();
            b.send(&msg).unwrap();
            for end in [&mut a, &mut b] {
                match end.poll(Duration::from_secs(10)) {
                    Event::Message(got) => assert_eq!(got, Envelope { id: id as u64, message: msg.clone() }),
                    other => panic!("{other:?}"),
                }
            }
        }
    }

    // What a raw peer sees first is the greeting and READY, and what it
    // sends wrongly closes the connection with the reason.
    #[test]
    fn a_peer_that_breaks_the_protocol_is_closed() {
        let heartbeat = message_frame(0, &Message::Heartbeat);
        let cases: Vec<(Vec<u8>, &str)> = vec![
            (b"(1:0(9:heartbeat))".repeat(8), "not a ZeroMQ greeting"),
            ([&greeting()[..], &heartbeat].concat(), "before READY"),
            ([&handshake()[..], &frame_with(MORE, b"x")].concat(), "more than one frame"),
            ([&handshake()[..], &frame(b"(1:0(9:heartbeat)")].concat(), ""),
            ([&handshake()[..], &frame(b"(1:0(9:heartbeat))(1:1(9:heartbeat))")].concat(), ""),
            // A message without its identifier.
            ([&handshake()[..], &frame(b"(9:heartbeat)")].concat(), "identifier"),
            ([&handshake()[..], &[LONG], &u64::MAX.to_be_bytes()[..]].concat(), "over the limit"),
        ];
        for (bytes, reason) in cases {
            let (mut connection, mut raw) = pair();
            let mut seen = vec![0u8; handshake().len()];
            raw.read_exact(&mut seen).unwrap();
            assert_eq!(seen, handshake());
            raw.write_all(&bytes).unwrap();
            let why = closed(&mut connection).expect("a reason");
            assert!(why.contains(reason), "{why:?} does not name {reason:?}");
        }
        // A well-behaved raw peer: a command after the handshake is
        // passed over, and the message after it arrives.
        let (mut connection, mut raw) = pair();
        raw.write_all(&[&handshake()[..], &frame_with(COMMAND, b"\x04PING\x00\x00"), &heartbeat].concat()).unwrap();
        assert!(matches!(connection.poll(Duration::from_secs(10)), Event::Message(Envelope { id: 0, message: Message::Heartbeat })));
    }
}
