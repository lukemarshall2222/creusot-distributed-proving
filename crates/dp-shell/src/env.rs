//! The `Env` abstraction (design: "How the shells drive dp-core").
//!
//! A shell of the Coordinator or of a Worker touches the outside world only
//! through an `Env`: the network, the clock, the solver processes and the
//! files that it keeps. The
//! production adapter is [`OsEnv`]; the simulator of `dp-testkit` is
//! another, with a virtual clock, a network that loses, delays and
//! duplicates messages, and scripted solvers. The same shell code runs on
//! both.

use std::{
    collections::BTreeMap,
    fs,
    io::{self, Read, Write},
    net::{TcpListener, TcpStream},
    os::unix::net::{UnixListener, UnixStream},
    path::{Path, PathBuf},
    sync::mpsc::{self, Receiver, RecvTimeoutError, Sender},
    thread,
    time::{Duration, Instant},
};

use dp_formats::{
    cluster::Message,
    hash::{self, Hash},
    limits,
    solver_channel::{self, ChannelMessage},
};

use crate::{
    net::{Connection, Event},
    solver::{self, Run},
    store::{Files, OsFiles},
};

/// Identifies a connection of this process.
pub type Peer = u64;

#[derive(Debug)]
pub enum NetEvent {
    /// A peer connected to the address that this process listens on.
    Connected(Peer),
    /// A message with the identifier that its sender gave it.
    Message(Peer, u64, Message),
    /// The connection is gone, or the peer sent bytes that are no message.
    Disconnected(Peer),
}

/// One solver run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunSpec {
    /// The command line of the prover configuration.
    pub command: String,
    /// The Printed_Goal.
    pub input: Vec<u8>,
    /// Extension of the prover's input file, with its dot.
    pub extension: String,
    /// The local time limit in microseconds.
    pub micros: u64,
    /// A second input: the reference of a certificate check, with the
    /// extension of its file, which replaces `%r` in the command line.
    pub reference: Option<(Vec<u8>, String)>,
    /// How much of the output is kept; zero: the default of solver runs.
    /// Only standard output is kept then, as for a proof.
    pub output_limit: usize,
    /// The run gets a Lemma socket (R3.1): its solver may export to the
    /// Worker and be sent imports over it.
    pub channel: bool,
}

impl RunSpec {
    /// A solver run on one input.
    pub fn solver(command: String, input: Vec<u8>, extension: String, micros: u64) -> RunSpec {
        RunSpec { command, input, extension, micros, reference: None, output_limit: 0, channel: false }
    }
}

/// How a solver run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunEnd {
    pub status: Option<u32>,
    pub timed_out: bool,
    pub output: Vec<u8>,
    pub elapsed_micros: u64,
}

/// The file store of the component is the supertrait `Files`.
pub trait Env: Files {
    /// The clock, in microseconds.
    fn now(&self) -> u64;
    /// The next thing that arrived, waiting for at most `wait`.
    fn poll(&mut self, wait: Duration) -> Option<NetEvent>;
    /// Sends a message, with an identifier that no other message of this
    /// end of the connection has, and returns that identifier, or nothing
    /// if there is no such connection any more. A failure shows up as a
    /// disconnection of the peer.
    fn send(&mut self, peer: Peer, msg: &Message) -> Option<u64>;
    /// A name of the connection that its other end has for it as well, for
    /// the event trace; empty if there is no such connection any more.
    fn connection(&self, peer: Peer) -> String;
    fn close(&mut self, peer: Peer);
    /// Connects to `address`, waiting for at most `wait`.
    fn connect(&mut self, address: &str, wait: Duration) -> io::Result<Peer>;
    /// Random bytes that nobody can guess.
    fn random(&mut self) -> io::Result<Hash>;
    /// Finds the executable of a solver and hashes it.
    fn solver_binary(&mut self, program: &str) -> io::Result<(PathBuf, Hash)>;
    /// Starts a solver in its own process group.
    fn start(&mut self, run: u64, exe: &Path, spec: &RunSpec) -> io::Result<()>;
    /// Ends the process tree of a run; nothing is reported for it.
    fn kill(&mut self, run: u64);
    /// The runs that ended since the last call.
    fn finished(&mut self) -> io::Result<Vec<(u64, RunEnd)>>;
    /// What the solver of a run wrote to its Lemma socket since the last
    /// call: whole export messages, in order. A solver that writes what is
    /// no export message of the `solver-channel` format loses its socket,
    /// and runs on without it.
    fn channel_read(&mut self, _run: u64) -> Vec<ChannelMessage> {
        Vec::new()
    }
    /// Writes an import message to the Lemma socket of a run; a message for
    /// a solver that has not opened its socket yet waits for it. `false`:
    /// the run has no socket, or its solver does not read it.
    fn channel_write(&mut self, _run: u64, _message: &ChannelMessage) -> bool {
        false
    }
}

/// The Worker's end of the Lemma socket of one run.
struct Channel {
    path: PathBuf,
    listener: UnixListener,
    /// The solver, once it connected.
    stream: Option<UnixStream>,
    /// What the solver wrote and is no whole message yet.
    read: Vec<u8>,
    /// What the solver did not take yet, also from before it connected.
    unsent: Vec<u8>,
    /// The socket was closed: nothing is kept for the solver any more.
    closed: bool,
}

/// How much may wait for a solver that does not read its socket; with more,
/// the socket is closed.
const CHANNEL_BACKLOG: usize = 8 * limits::SOLVER_CHANNEL;

impl Channel {
    fn open(path: PathBuf) -> io::Result<Channel> {
        let _ = fs::remove_file(&path);
        let listener = UnixListener::bind(&path)?;
        listener.set_nonblocking(true)?;
        Ok(Channel { path, listener, stream: None, read: Vec::new(), unsent: Vec::new(), closed: false })
    }

    /// The solver's connection, if it made one. The first one counts.
    fn stream(&mut self) -> Option<&mut UnixStream> {
        if self.stream.is_none() && !self.closed {
            if let Ok((stream, _)) = self.listener.accept() {
                if stream.set_nonblocking(true).is_ok() {
                    self.stream = Some(stream);
                }
            }
        }
        self.stream.as_mut()
    }

    /// The solver gets nothing more, and nothing more of it is read.
    fn close(&mut self) {
        self.closed = true;
        self.stream = None;
        self.read.clear();
        self.unsent.clear();
        // Nobody else connects either.
        let _ = fs::remove_file(&self.path);
    }

    fn flush(&mut self) {
        self.stream();
        let Some(stream) = self.stream.as_mut() else {
            // The solver has not connected: what is for it waits, up to
            // the same limit.
            if self.unsent.len() > CHANNEL_BACKLOG {
                self.close();
            }
            return;
        };
        let mut failed = false;
        while !self.unsent.is_empty() {
            match stream.write(&self.unsent) {
                Ok(0) => {
                    failed = true;
                    break;
                }
                Ok(n) => {
                    self.unsent.drain(..n);
                }
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(_) => {
                    failed = true;
                    break;
                }
            }
        }
        if failed || self.unsent.len() > CHANNEL_BACKLOG {
            self.close();
        }
    }

    fn read(&mut self) -> Vec<ChannelMessage> {
        self.flush();
        let mut messages = Vec::new();
        let Some(stream) = self.stream() else { return messages };
        let mut bytes = [0u8; 1 << 16];
        let mut ended = false;
        let mut arrived = Vec::new();
        loop {
            match stream.read(&mut bytes) {
                Ok(0) => {
                    ended = true;
                    break;
                }
                Ok(n) => arrived.extend_from_slice(&bytes[..n]),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                Err(_) => {
                    ended = true;
                    break;
                }
            }
            // No more than a few messages at once.
            if arrived.len() > 2 * limits::SOLVER_CHANNEL {
                break;
            }
        }
        self.read.extend_from_slice(&arrived);
        loop {
            match solver_channel::take(&self.read, limits::SOLVER_CHANNEL) {
                Ok(Some((message, used))) if message.is_export() => {
                    self.read.drain(..used);
                    messages.push(message);
                }
                Ok(None) => break,
                // An import message from a solver, or bytes that are no
                // message: the solver is not one that follows the format.
                Ok(Some(_)) | Err(_) => {
                    ended = true;
                    break;
                }
            }
        }
        if ended {
            self.close();
        }
        messages
    }

    fn write(&mut self, message: &ChannelMessage) -> bool {
        if self.closed {
            return false;
        }
        // A solver that has not connected yet gets it when it does: an
        // import may arrive while the solver starts.
        self.unsent.extend_from_slice(&message.print());
        self.flush();
        !self.closed
    }
}

impl Drop for Channel {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// The production adapter: TCP, the OS clock and OS processes.
pub struct OsEnv {
    /// The clock: the system's time when this process started, and what
    /// its monotonic clock counted since. So times of the processes of one
    /// machine compare, and no change of the system's time moves this one.
    epoch: u64,
    start: Instant,
    tx: Sender<(NetEvent, Option<TcpStream>)>,
    rx: Receiver<(NetEvent, Option<TcpStream>)>,
    /// The open connections, each with the identifier of the next message
    /// that goes out on it.
    writers: BTreeMap<Peer, (TcpStream, u64)>,
    /// The name of every connection, kept when it is closed: what arrived
    /// before is read after.
    names: BTreeMap<Peer, String>,
    next_peer: std::sync::Arc<std::sync::atomic::AtomicU64>,
    runs: BTreeMap<u64, Run>,
    /// The Lemma sockets of the runs that have one.
    channels: BTreeMap<u64, Channel>,
    tmp: PathBuf,
    /// Hashes of solver binaries by path, with the stamp of the file when
    /// it was hashed.
    hashed: BTreeMap<PathBuf, (FileStamp, Hash)>,
    /// The system's random source, opened once: a read of it needs no
    /// file descriptor that the open connections may have used up.
    random: fs::File,
}

/// How many accepted connections one listener keeps open; one more is
/// closed at once. A working value, not a proposal for an open parameter:
/// a connection takes two file descriptors and a thread, and the usual
/// limit of a process is 256 descriptors, which the files, the solver
/// runs and the connections that the process makes itself share.
pub const MAX_CONNECTIONS: usize = 64;

/// One accepted connection among those that its listener counts; it is
/// counted until its reader ends.
struct Accepted(std::sync::Arc<std::sync::atomic::AtomicUsize>);

impl Drop for Accepted {
    fn drop(&mut self) {
        self.0.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
    }
}

/// What identifies the contents of a file between two looks at it without
/// reading it again: device, inode, size and the modification and status
/// change times (TB-17).
#[derive(Clone, Copy, PartialEq, Eq)]
struct FileStamp(u64, u64, u64, i64, i64, i64, i64);

fn file_stamp(path: &Path) -> io::Result<FileStamp> {
    use std::os::unix::fs::MetadataExt;
    let m = fs::metadata(path)?;
    Ok(FileStamp(m.dev(), m.ino(), m.size(), m.mtime(), m.mtime_nsec(), m.ctime(), m.ctime_nsec()))
}

/// Turns what arrives on one connection into events.
fn read_loop(peer: Peer, mut connection: Connection, tx: Sender<(NetEvent, Option<TcpStream>)>, accepted: Option<Accepted>) {
    thread::spawn(move || loop {
        // Counted until this thread ends.
        let _accepted = &accepted;
        let event = match connection.poll(Duration::from_secs(3600)) {
            Event::Message(envelope) => NetEvent::Message(peer, envelope.id, envelope.message),
            Event::Idle => continue,
            Event::Closed(_) => {
                let _ = tx.send((NetEvent::Disconnected(peer), None));
                return;
            }
        };
        if tx.send((event, None)).is_err() {
            return;
        }
    });
}

impl OsEnv {
    pub fn new(name: &str) -> io::Result<OsEnv> {
        let (tx, rx) = mpsc::channel();
        let tmp = std::env::temp_dir().join(format!("{name}-{}", std::process::id()));
        fs::create_dir_all(&tmp)?;
        Ok(OsEnv {
            epoch: std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |since| since.as_micros() as u64),
            start: Instant::now(),
            tx,
            rx,
            writers: BTreeMap::new(),
            names: BTreeMap::new(),
            next_peer: Default::default(),
            runs: BTreeMap::new(),
            channels: BTreeMap::new(),
            tmp,
            hashed: BTreeMap::new(),
            random: fs::File::open("/dev/urandom")?,
        })
    }

    fn fresh_peer(next: &std::sync::atomic::AtomicU64) -> Peer {
        next.fetch_add(1, std::sync::atomic::Ordering::SeqCst) + 1
    }

    /// Accepts connections on `address`, at most [`MAX_CONNECTIONS`] at a
    /// time; returns the bound address.
    pub fn listen(&mut self, address: &str) -> io::Result<std::net::SocketAddr> {
        self.listen_at_most(address, MAX_CONNECTIONS)
    }

    /// Accepts connections on `address` and keeps at most `most` of them
    /// open: one more is closed at once, and is no event. So the peers of
    /// a listener cannot use up the file descriptors of its process.
    pub fn listen_at_most(&mut self, address: &str, most: usize) -> io::Result<std::net::SocketAddr> {
        let listener = TcpListener::bind(address)?;
        let bound = listener.local_addr()?;
        let tx = self.tx.clone();
        let next = self.next_peer.clone();
        let open = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
        thread::spawn(move || {
            for stream in listener.incoming() {
                let Ok(stream) = stream else {
                    // Without a file descriptor for it, a connection that
                    // waits fails again at once: wait for one to close.
                    thread::sleep(Duration::from_millis(50));
                    continue;
                };
                if open.fetch_add(1, std::sync::atomic::Ordering::SeqCst) >= most {
                    open.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
                    continue;
                }
                let accepted = Accepted(open.clone());
                let peer = OsEnv::fresh_peer(&next);
                let Ok(writer) = stream.try_clone() else { continue };
                let Ok(connection) = Connection::new(stream) else { continue };
                if tx.send((NetEvent::Connected(peer), Some(writer))).is_err() {
                    return;
                }
                read_loop(peer, connection, tx.clone(), Some(accepted));
            }
        });
        Ok(bound)
    }
}

/// The two addresses of a connection, that of the end that made it first.
fn connection_name(from: io::Result<std::net::SocketAddr>, to: io::Result<std::net::SocketAddr>) -> String {
    match (from, to) {
        (Ok(from), Ok(to)) => format!("{from}>{to}"),
        _ => String::new(),
    }
}

/// Connects to the first address of `HOST:PORT` that answers, within `wait`
/// for all of them together. The look-up of the name is the system's, with
/// the system's own time limit, so it runs beside: a name server that does
/// not answer does not hold the caller longer than `wait` either.
fn connect_within(address: &str, wait: Duration) -> io::Result<TcpStream> {
    use std::net::ToSocketAddrs;
    let deadline = Instant::now() + wait;
    let late = || io::Error::new(io::ErrorKind::TimedOut, format!("no connection within {} s", wait.as_secs_f64()));
    let (tx, rx) = mpsc::channel();
    let name = address.to_string();
    thread::spawn(move || {
        let _ = tx.send(name.to_socket_addrs().map(|found| found.collect::<Vec<_>>()));
    });
    let mut last = io::Error::new(io::ErrorKind::NotFound, "the name has no address");
    for found in rx.recv_timeout(wait).map_err(|_| late())?? {
        let left = deadline.saturating_duration_since(Instant::now());
        if left.is_zero() {
            return Err(late());
        }
        match TcpStream::connect_timeout(&found, left) {
            Ok(stream) => return Ok(stream),
            Err(e) => last = e,
        }
    }
    Err(last)
}

impl Drop for OsEnv {
    fn drop(&mut self) {
        for (_, run) in std::mem::take(&mut self.runs) {
            run.cancel();
        }
        let _ = fs::remove_dir_all(&self.tmp);
    }
}

impl Env for OsEnv {
    fn now(&self) -> u64 {
        self.epoch + self.start.elapsed().as_micros() as u64
    }

    fn poll(&mut self, wait: Duration) -> Option<NetEvent> {
        let (event, writer) = match self.rx.recv_timeout(wait) {
            Ok(received) => received,
            Err(RecvTimeoutError::Timeout | RecvTimeoutError::Disconnected) => return None,
        };
        match (&event, writer) {
            (NetEvent::Connected(peer), Some(writer)) => {
                self.names.insert(*peer, connection_name(writer.peer_addr(), writer.local_addr()));
                self.writers.insert(*peer, (writer, 0));
            }
            (NetEvent::Disconnected(peer), _) => {
                self.writers.remove(peer);
            }
            _ => {}
        }
        Some(event)
    }

    fn send(&mut self, peer: Peer, msg: &Message) -> Option<u64> {
        let (writer, next) = self.writers.get_mut(&peer)?;
        let id = *next;
        let _ = writer.write_all(&crate::net::message_frame(id, msg));
        *next += 1;
        Some(id)
    }

    fn connection(&self, peer: Peer) -> String {
        self.names.get(&peer).cloned().unwrap_or_default()
    }

    fn close(&mut self, peer: Peer) {
        if let Some((writer, _)) = self.writers.remove(&peer) {
            let _ = writer.shutdown(std::net::Shutdown::Both);
        }
    }

    fn connect(&mut self, address: &str, wait: Duration) -> io::Result<Peer> {
        let stream = connect_within(address, wait)?;
        let writer = stream.try_clone()?;
        let connection = Connection::new(stream)?;
        let peer = OsEnv::fresh_peer(&self.next_peer);
        self.names.insert(peer, connection_name(writer.local_addr(), writer.peer_addr()));
        self.writers.insert(peer, (writer, 0));
        read_loop(peer, connection, self.tx.clone(), None);
        Ok(peer)
    }

    fn random(&mut self) -> io::Result<Hash> {
        let mut bytes = [0u8; 32];
        io::Read::read_exact(&mut self.random, &mut bytes)?;
        Ok(Hash(bytes))
    }

    fn solver_binary(&mut self, program: &str) -> io::Result<(PathBuf, Hash)> {
        let exe = solver::find_executable(program)?;
        // The binary is read and hashed again only if the file's stamp is
        // not the one seen when it was last hashed.
        let stamp = file_stamp(&exe)?;
        if let Some((seen, hash)) = self.hashed.get(&exe) {
            if *seen == stamp {
                return Ok((exe, *hash));
            }
        }
        let hash = hash::sha256(&fs::read(&exe)?);
        self.hashed.insert(exe.clone(), (stamp, hash));
        Ok((exe, hash))
    }

    fn start(&mut self, run: u64, exe: &Path, spec: &RunSpec) -> io::Result<()> {
        // A run whose socket cannot be made runs without one (R3.1
        // criterion 9): the path may be too long for a socket here.
        self.channels.remove(&run);
        let channel = if spec.channel {
            Channel::open(self.tmp.join(format!("run{run}.sock")))
                .map_err(|e| eprintln!("no Lemma socket for run {run}: {e}"))
                .ok()
        } else {
            None
        };
        let started = solver::start_with(
            exe,
            &spec.command,
            &spec.input,
            &spec.extension,
            spec.micros.max(1),
            &self.tmp,
            &format!("run{run}"),
            &solver::Extra {
                reference: spec.reference.as_ref().map(|(bytes, extension)| (bytes.as_slice(), extension.as_str())),
                output_limit: spec.output_limit,
                stdout_only: spec.output_limit != 0,
                channel: channel.as_ref().map(|c| c.path.as_path()),
            },
        )?;
        self.runs.insert(run, started);
        if let Some(channel) = channel {
            self.channels.insert(run, channel);
        }
        Ok(())
    }

    fn channel_read(&mut self, run: u64) -> Vec<ChannelMessage> {
        self.channels.get_mut(&run).map(Channel::read).unwrap_or_default()
    }

    fn channel_write(&mut self, run: u64, message: &ChannelMessage) -> bool {
        self.channels.get_mut(&run).is_some_and(|channel| channel.write(message))
    }

    fn kill(&mut self, run: u64) {
        self.channels.remove(&run);
        if let Some(run) = self.runs.remove(&run) {
            run.cancel();
        }
    }

    fn finished(&mut self) -> io::Result<Vec<(u64, RunEnd)>> {
        let mut ended = Vec::new();
        let ids: Vec<u64> = self.runs.keys().copied().collect();
        for id in ids {
            if let Some(done) = self.runs.get_mut(&id).expect("listed").poll()? {
                self.runs.remove(&id);
                self.channels.remove(&id);
                ended.push((
                    id,
                    RunEnd {
                        status: done.status,
                        timed_out: done.timed_out,
                        output: done.output,
                        elapsed_micros: done.elapsed.as_micros() as u64,
                    },
                ));
            }
        }
        Ok(ended)
    }
}

impl Files for OsEnv {
    fn read_file(&mut self, path: &Path) -> io::Result<Vec<u8>> {
        OsFiles.read_file(path)
    }

    fn write_file(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        OsFiles.write_file(path, bytes)
    }

    fn write_dir(&mut self, dir: &Path, files: &[(&str, &[u8])]) -> io::Result<()> {
        OsFiles.write_dir(dir, files)
    }

    fn append_file(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        OsFiles.append_file(path, bytes)
    }
}

#[cfg(test)]
mod channel_tests {
    use super::*;

    fn socket(name: &str) -> PathBuf {
        std::env::temp_dir().join(format!("dp-ch-{}-{name}", std::process::id()))
    }

    fn import(text: &[u8]) -> ChannelMessage {
        ChannelMessage::ImportLemma { text: text.to_vec() }
    }

    /// R3.1 criterion 10: what is in the delivered set of a Job is written
    /// to its solver, also when it came while the solver was starting.
    #[test]
    fn an_import_from_before_the_solver_connected_is_written_when_it_does() {
        let path = socket("early");
        let mut channel = Channel::open(path.clone()).unwrap();
        assert!(channel.write(&import(b"false")), "an import for a solver that starts is refused");
        assert!(channel.write(&import(b"(> x 2)")));
        let mut solver = UnixStream::connect(&path).unwrap();
        // The Worker reads the socket at each of its turns.
        assert!(channel.read().is_empty());
        let wanted = [import(b"false").print(), import(b"(> x 2)").print()].concat();
        let mut got = vec![0u8; wanted.len()];
        solver.read_exact(&mut got).unwrap();
        assert_eq!(got, wanted);
        // And what comes after goes out at once.
        assert!(channel.write(&import(b"true")));
        let mut next = vec![0u8; import(b"true").print().len()];
        solver.read_exact(&mut next).unwrap();
        assert_eq!(next, import(b"true").print());
    }

    /// A solver that never opens its socket holds no more than the backlog,
    /// and a closed socket takes nothing.
    #[test]
    fn what_waits_for_a_solver_that_never_connects_is_bounded() {
        let path = socket("never");
        let mut channel = Channel::open(path.clone()).unwrap();
        let big = import(&vec![b'a'; limits::SOLVER_CHANNEL / 2]);
        let mut taken = 0;
        while channel.write(&big) {
            taken += 1;
            assert!(taken <= 64, "the backlog has no limit");
        }
        assert!(taken >= 1);
        assert!(!channel.write(&import(b"false")));
        assert!(UnixStream::connect(&path).is_err(), "a closed socket still takes a solver");
    }
}

#[cfg(test)]
mod listener_tests {
    use super::*;

    // Audit item 7 of 2026-12-22: a listener keeps a bounded number of
    // connections open, so that its peers cannot use up the file
    // descriptors of its process.
    #[test]
    fn a_listener_keeps_at_most_its_number_of_connections_open() {
        let mut env = OsEnv::new("dp-listener-test").unwrap();
        let address = env.listen_at_most("127.0.0.1:0", 2).unwrap();
        let connected = |env: &mut OsEnv| {
            let mut peers = Vec::new();
            while let Some(event) = env.poll(Duration::from_millis(300)) {
                if let NetEvent::Connected(peer) = event {
                    peers.push(peer);
                }
            }
            peers
        };
        let first = TcpStream::connect(address).unwrap();
        let _second = TcpStream::connect(address).unwrap();
        assert_eq!(connected(&mut env).len(), 2);
        // One more is closed at once, and is no event.
        let mut third = TcpStream::connect(address).unwrap();
        third.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        assert_eq!(connected(&mut env).len(), 0);
        assert!(matches!(io::Read::read(&mut third, &mut [0u8; 1]), Ok(0) | Err(_)), "the third connection is open");
        // When one of the two has ended, the next is taken.
        drop(first);
        let end = Instant::now() + Duration::from_secs(10);
        let mut taken = 0;
        let mut kept = Vec::new();
        while taken == 0 && Instant::now() < end {
            kept.push(TcpStream::connect(address).unwrap());
            taken = connected(&mut env).len();
        }
        assert_eq!(taken, 1);
        // The random source needs no new file.
        assert_ne!(env.random().unwrap(), env.random().unwrap());
    }
}
