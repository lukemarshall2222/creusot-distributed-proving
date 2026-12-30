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
    writers: BTreeMap<Peer, (Writer, u64)>,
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
    /// `WRITE_QUEUE` and `WRITE_WAIT`, or what a test sets.
    write_queue: usize,
    write_wait: Duration,
}

/// How many accepted connections one listener keeps open; one more is
/// closed at once. A working value, not a proposal for an open parameter:
/// a connection takes two file descriptors and a thread, and the usual
/// limit of a process is 256 descriptors, which the files, the solver
/// runs and the connections that the process makes itself share.
pub const MAX_CONNECTIONS: usize = 64;

/// How many bytes wait for one connection before a send waits itself. A
/// message of any size is taken when nothing waits. A working value.
pub const WRITE_QUEUE: usize = 64 << 20;

/// How long a send waits for room in the queue of its connection, and how
/// long one write to a connection waits for the peer to take a byte. After
/// that the connection is closed, and its peer is lost as one that closed
/// it. A working value, below the working silence limits, so that a peer
/// that stops reading does not make the others look silent.
pub const WRITE_WAIT: Duration = Duration::from_secs(5);

/// What waits for a connection, in bytes; `None` when it is closed.
type Waiting = std::sync::Arc<(std::sync::Mutex<Option<usize>>, std::sync::Condvar)>;

/// The writing end of a connection. The messages go out in a thread of
/// its own, in their order: a peer that does not read holds up that thread
/// and not the component (R1.6, R3.1 criterion 9, P1.5.7). Found
/// 2026-12-22: `send` wrote to the socket itself, without a limit of time,
/// so one peer that stopped reading stopped the Coordinator for all, a
/// Worker for its Lemma_Pool, and a Front_End past every deadline.
struct Writer {
    stream: std::sync::Arc<TcpStream>,
    frames: Option<Sender<Vec<u8>>>,
    waiting: Waiting,
}

impl Writer {
    fn new(stream: TcpStream, wait: Duration) -> Writer {
        let _ = stream.set_write_timeout(Some(wait));
        let stream = std::sync::Arc::new(stream);
        let (frames, queue) = mpsc::channel::<Vec<u8>>();
        let waiting: Waiting = std::sync::Arc::new((std::sync::Mutex::new(Some(0)), std::sync::Condvar::new()));
        let (out, shared) = (stream.clone(), waiting.clone());
        thread::spawn(move || {
            let mut failed = false;
            // Ends when the writing end is dropped, after what waited.
            for frame in queue {
                failed = failed || !write_within(&out, &frame, wait);
                let mut waiting = shared.0.lock().unwrap_or_else(|e| e.into_inner());
                *waiting = match *waiting {
                    Some(bytes) if !failed => Some(bytes.saturating_sub(frame.len())),
                    _ => None,
                };
                shared.1.notify_all();
                if failed {
                    // The reader of this connection sees the end, and the
                    // component hears of a peer that is gone.
                    let _ = out.shutdown(std::net::Shutdown::Both);
                }
            }
            let _ = out.shutdown(std::net::Shutdown::Both);
        });
        Writer { stream, frames: Some(frames), waiting }
    }

    /// Puts a message in the queue. It waits for room at most `wait`; a
    /// connection that has none by then is closed.
    fn send(&mut self, frame: Vec<u8>, most: usize, wait: Duration) {
        let (lock, room) = &*self.waiting;
        let until = Instant::now() + wait;
        let mut waiting = lock.lock().unwrap_or_else(|e| e.into_inner());
        loop {
            match *waiting {
                None => return,
                Some(bytes) if bytes == 0 || bytes.saturating_add(frame.len()) <= most => break,
                Some(_) => {}
            }
            let left = until.saturating_duration_since(Instant::now());
            if left.is_zero() {
                *waiting = None;
                let _ = self.stream.shutdown(std::net::Shutdown::Both);
                return;
            }
            waiting = room.wait_timeout(waiting, left).unwrap_or_else(|e| e.into_inner()).0;
        }
        *waiting = waiting.map(|bytes| bytes + frame.len());
        drop(waiting);
        if let Some(frames) = &self.frames {
            let _ = frames.send(frame);
        }
    }

    /// Closes the connection after what waits for it has gone out, as far
    /// as the peer takes it. With `wait`, it returns when that has gone
    /// out, or after that time.
    fn close(mut self, wait: Option<Duration>) {
        if let Some(wait) = wait {
            let (lock, room) = &*self.waiting;
            let until = Instant::now() + wait;
            let mut waiting = lock.lock().unwrap_or_else(|e| e.into_inner());
            while waiting.is_some_and(|bytes| bytes > 0) {
                let left = until.saturating_duration_since(Instant::now());
                if left.is_zero() {
                    break;
                }
                waiting = room.wait_timeout(waiting, left).unwrap_or_else(|e| e.into_inner()).0;
            }
        }
        self.frames = None;
    }
}

/// Writes a message to a connection whose writes wait at most `wait` each.
/// The whole message has that time and 1 ms for every 16 bytes: a peer
/// that takes a byte now and then does not hold the connection for long.
fn write_within(mut stream: &TcpStream, frame: &[u8], wait: Duration) -> bool {
    let until = Instant::now() + wait + Duration::from_millis(frame.len() as u64 / 16);
    let mut at = 0;
    while at < frame.len() {
        match stream.write(&frame[at..]) {
            Ok(0) => return false,
            Ok(n) => at += n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
            Err(_) => return false,
        }
        if Instant::now() > until {
            return false;
        }
    }
    true
}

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
            write_queue: WRITE_QUEUE,
            write_wait: WRITE_WAIT,
        })
    }

    /// Other limits of writing than `WRITE_QUEUE` and `WRITE_WAIT`, for
    /// the connections that are made from now on.
    pub fn set_write_limits(&mut self, queue: usize, wait: Duration) {
        (self.write_queue, self.write_wait) = (queue, wait);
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
        // What was sent goes out before the process ends, as far as the
        // peers take it: each connection waits at most `write_wait` for a
        // peer that takes nothing.
        for (_, (writer, _)) in std::mem::take(&mut self.writers) {
            writer.close(Some(self.write_wait));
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
                self.writers.insert(*peer, (Writer::new(writer, self.write_wait), 0));
            }
            (NetEvent::Disconnected(peer), _) => {
                if let Some((writer, _)) = self.writers.remove(peer) {
                    writer.close(None);
                }
            }
            _ => {}
        }
        Some(event)
    }

    fn send(&mut self, peer: Peer, msg: &Message) -> Option<u64> {
        let (writer, next) = self.writers.get_mut(&peer)?;
        let id = *next;
        writer.send(crate::net::message_frame(id, msg), self.write_queue, self.write_wait);
        *next += 1;
        Some(id)
    }

    fn connection(&self, peer: Peer) -> String {
        self.names.get(&peer).cloned().unwrap_or_default()
    }

    fn close(&mut self, peer: Peer) {
        // What was sent before goes out first; the thread of the
        // connection closes it then.
        if let Some((writer, _)) = self.writers.remove(&peer) {
            writer.close(None);
        }
    }

    fn connect(&mut self, address: &str, wait: Duration) -> io::Result<Peer> {
        let stream = connect_within(address, wait)?;
        let writer = stream.try_clone()?;
        let connection = Connection::new(stream)?;
        let peer = OsEnv::fresh_peer(&self.next_peer);
        self.names.insert(peer, connection_name(writer.local_addr(), writer.peer_addr()));
        self.writers.insert(peer, (Writer::new(writer, self.write_wait), 0));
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
    use dp_formats::cluster::Message;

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

    fn accept(env: &mut OsEnv) -> Peer {
        let end = Instant::now() + Duration::from_secs(10);
        while Instant::now() < end {
            if let Some(NetEvent::Connected(peer)) = env.poll(Duration::from_millis(100)) {
                return peer;
            }
        }
        panic!("no connection");
    }

    // Audit item 5 of 2026-12-22 (R1.6, R3.1 criterion 9, P1.5.7): a peer
    // that does not read holds up no send for longer than the limit of
    // writing, the others get their messages meanwhile, and it is lost as
    // a peer that closed its connection.
    #[test]
    fn a_peer_that_does_not_read_holds_up_nobody() {
        let mut env = OsEnv::new("dp-stalled-peer-test").unwrap();
        env.set_write_limits(1 << 20, Duration::from_millis(500));
        let address = env.listen("127.0.0.1:0").unwrap();
        // It connects and never reads.
        let stalled_end = TcpStream::connect(address).unwrap();
        let stalled = accept(&mut env);
        let mut reader = OsEnv::new("dp-reading-peer-test").unwrap();
        let to_env = reader.connect(&address.to_string(), Duration::from_secs(5)).unwrap();
        let reading = accept(&mut env);
        // 64 MiB for it: more than the socket and the queue take.
        let big = Message::Failed { job_id: "j".into(), reason: "x".repeat(1 << 20) };
        let start = Instant::now();
        let mut slowest = Duration::ZERO;
        for i in 0..64 {
            let before = Instant::now();
            env.send(stalled, &big);
            slowest = slowest.max(before.elapsed());
            // The other peer is served between two of them.
            assert!(env.send(reading, &Message::Cancel { job_id: i.to_string() }).is_some());
        }
        // One send waited for room, for the limit and no longer; the
        // connection was closed then, and the rest went nowhere.
        assert!(slowest < Duration::from_secs(3), "a send took {slowest:?}");
        assert!(start.elapsed() < Duration::from_secs(5), "64 sends took {:?}", start.elapsed());
        let mut got = Vec::new();
        let end = Instant::now() + Duration::from_secs(10);
        while got.len() < 64 && Instant::now() < end {
            if let Some(NetEvent::Message(peer, _, Message::Cancel { job_id })) = reader.poll(Duration::from_millis(100)) {
                assert_eq!(peer, to_env);
                got.push(job_id);
            }
        }
        assert_eq!(got, (0..64).map(|i| i.to_string()).collect::<Vec<_>>());
        // The component hears that the peer is gone.
        let end = Instant::now() + Duration::from_secs(10);
        let mut gone = false;
        while !gone && Instant::now() < end {
            gone = matches!(env.poll(Duration::from_millis(100)), Some(NetEvent::Disconnected(peer)) if peer == stalled);
        }
        assert!(gone, "the peer that does not read is still a peer");
        assert!(env.send(stalled, &big).is_none());
        drop(stalled_end);
    }

    // What was sent before a connection is closed, or before the process
    // of the sender ends, arrives, in its order.
    #[test]
    fn what_was_sent_before_the_end_arrives() {
        let mut env = OsEnv::new("dp-last-message-test").unwrap();
        let address = env.listen("127.0.0.1:0").unwrap();
        let mut reader = OsEnv::new("dp-last-reader-test").unwrap();
        let big = "x".repeat(1 << 20);
        let read = |reader: &mut OsEnv, count: usize| {
            let mut got = Vec::new();
            let mut gone = false;
            let end = Instant::now() + Duration::from_secs(20);
            while !gone && Instant::now() < end {
                match reader.poll(Duration::from_millis(100)) {
                    Some(NetEvent::Message(_, _, Message::Failed { job_id, reason })) => {
                        assert_eq!(reason.len(), 1 << 20);
                        got.push(job_id);
                    }
                    Some(NetEvent::Disconnected(_)) => gone = true,
                    _ => {}
                }
            }
            assert!(gone, "the connection was not closed");
            assert_eq!(got, (0..count).map(|i| i.to_string()).collect::<Vec<_>>());
        };
        for closed in [true, false] {
            reader.connect(&address.to_string(), Duration::from_secs(5)).unwrap();
            let peer = accept(&mut env);
            for i in 0..16 {
                env.send(peer, &Message::Failed { job_id: i.to_string(), reason: big.clone() });
            }
            if closed {
                env.close(peer);
                read(&mut reader, 16);
            }
        }
        drop(env);
        read(&mut reader, 16);
    }
}
