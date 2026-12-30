//! `SimEnv`: a deterministic simulated environment for the shells (design:
//! Testing Strategy, `tests/sim/`).
//!
//! One `World` holds a virtual clock, the network and the solver runs of
//! every node. Each node's shell gets a [`SimEnv`], which implements the
//! same `Env` trait as the production adapter. The network has the fault
//! model of R1.6: messages are delayed, lost, duplicated and, through the
//! delays, reordered; nodes are partitioned and crash. Solvers are
//! scripted: what a run prints and how long it takes is a function of its
//! input. Everything random comes from one seed, so a run replays exactly.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
    io,
    path::{Path, PathBuf},
    rc::Rc,
    time::Duration,
};

use dp_formats::{cluster::Message, hash::Hash, solver_channel::ChannelMessage};
use dp_shell::{
    env::{Env, NetEvent, Peer, RunEnd, RunSpec},
    store::Files,
};

pub type Node = u32;

/// The faults of the network, with rates in parts per million.
#[derive(Clone, Copy, Debug)]
pub struct Faults {
    pub loss: u32,
    pub duplicate: u32,
    pub min_delay: u64,
    pub max_delay: u64,
}

impl Faults {
    /// A network that delivers every message once, after a short delay.
    pub fn none() -> Faults {
        Faults { loss: 0, duplicate: 0, min_delay: 100, max_delay: 100 }
    }
}

/// What a scripted solver does on an input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Behaviour {
    /// Time of the run on a machine of reference speed, in microseconds.
    pub micros: u64,
    pub output: Vec<u8>,
    pub status: u32,
}

/// The mark of a line of a Printed_Goal that scripts the solver: a comment
/// of SMT-LIB, so the input is a problem as well.
pub const SCRIPT_LINE: &str = ";sim ";
/// The mark of a line that scripts an export: `;sim-export <micros> <term>`.
/// The solver writes the term to its Lemma socket that long after its
/// start, if it has a socket. `;sim-export@<node> <micros> <term>` is for
/// the solver that runs on that node only.
pub const EXPORT_LINE: &str = ";sim-export";

/// The mark of a line that scripts the solver for the problem with one
/// more assertion: `;sim-if <term> <answer> <micros>` is the behaviour on
/// an input that has the line `(assert <term>)`, as the problem of a
/// Partition has one for each of its Partition_Assumptions. The first such
/// line that applies decides.
pub const SCRIPT_IF_LINE: &str = ";sim-if ";

/// The scripted solver. An input is `<answer> <micros>`: the run prints the
/// answer after that time. Anything else runs for ever. An input that is a
/// problem says the same in a line `;sim <answer> <micros>`, and what holds
/// with one more assertion in lines `;sim-if <term> <answer> <micros>`.
pub fn script(input: &[u8]) -> Behaviour {
    let text = String::from_utf8_lossy(input);
    let with_assertion = text.lines().filter_map(|line| line.strip_prefix(SCRIPT_IF_LINE)).find_map(|line| {
        let (rest, micros) = line.trim_end().rsplit_once(' ')?;
        let (term, answer) = rest.rsplit_once(' ')?;
        let asserted = format!("(assert {})", term.trim());
        text.lines().any(|l| l == asserted).then(|| format!("{answer} {micros}"))
    });
    let line = with_assertion.as_deref().or_else(|| text.lines().find_map(|line| line.strip_prefix(SCRIPT_LINE)));
    let mut words = line.unwrap_or(&text).split_whitespace();
    match (words.next(), words.next().and_then(|w| w.parse().ok())) {
        (Some(answer), Some(micros)) => {
            Behaviour { micros, output: format!("{answer}\n").into_bytes(), status: 0 }
        }
        _ => Behaviour { micros: u64::MAX, output: Vec::new(), status: 0 },
    }
}

/// What the scripted solver exports on an input when it runs on `node`,
/// with the time of each export after its start.
pub fn scripted_exports(input: &[u8], node: Node) -> Vec<(u64, Vec<u8>)> {
    let text = String::from_utf8_lossy(input);
    text.lines()
        .filter_map(|line| line.strip_prefix(EXPORT_LINE))
        .filter_map(|line| {
            let (place, rest) = line.split_once(' ')?;
            match place.strip_prefix('@') {
                Some(only) if only.parse() != Ok(node) => return None,
                None if !place.is_empty() => return None,
                _ => {}
            }
            let (micros, term) = rest.trim().split_once(' ')?;
            Some((micros.parse().ok()?, term.trim().as_bytes().to_vec()))
        })
        .collect()
}

/// The certificate that the scripted proof producer writes for an input,
/// and that the scripted checker accepts for that input as its reference.
/// A certificate is one line (`dp_cert::extract_proof` reads lines), so
/// for an input of several lines, a problem, it names the hash of the
/// input.
pub fn scripted_proof(input: &[u8]) -> Vec<u8> {
    let mut proof = format!("(step proof-of :rule {SCRIPTED_RULE} :args (").into_bytes();
    if input.contains(&b'\n') {
        proof.extend_from_slice(dp_formats::hash::sha256(input).to_hex().as_bytes());
    } else {
        proof.extend_from_slice(input);
    }
    proof.extend_from_slice(b"))\n");
    proof
}

/// The one rule of the scripted checker's signature.
pub const SCRIPTED_RULE: &str = "scripted";

struct Connection {
    /// The two ends: node and the peer number that the node knows it by.
    ends: [(Node, Peer); 2],
    /// The number of messages that each end has sent: the identifier of the
    /// next one. Copies that the network makes have the same one.
    sent: [u64; 2],
    open: bool,
}

struct Run {
    end: u64,
    result: RunEnd,
    /// The run has a Lemma socket.
    channel: bool,
    /// What the solver has still to export, with the time of each.
    exports: Vec<(u64, Vec<u8>)>,
}

/// The number of a connection in its world, in the order in which they were
/// made.
pub type ConnectionId = usize;

/// Something that happened in a simulated world. The log of them is what the
/// invariant checkers of `tests/sim/` read.
#[derive(Clone, Debug)]
pub enum Happened {
    /// `node` made a connection to a listener.
    Connected { connection: ConnectionId, node: Node },
    /// The connection ended, by `node` closing it or by a crash of it.
    Closed { connection: ConnectionId, node: Node },
    /// `node` sent a message. It may be lost.
    Sent { connection: ConnectionId, node: Node, id: u64, message: Message },
    /// `node` read a message, as it was when it arrived.
    Read { connection: ConnectionId, node: Node, id: u64, message: Message },
    /// A solver process started, with this time limit.
    Started { node: Node, run: u64, micros: u64, input: Vec<u8> },
    /// It was stopped by its node, or ended.
    Killed { node: Node, run: u64 },
    Ended { node: Node, run: u64, timed_out: bool },
    /// The Worker read an export of the solver from its Lemma socket.
    Exported { node: Node, run: u64, text: Vec<u8> },
    /// The Worker wrote an import to the Lemma socket of the solver.
    Imported { node: Node, run: u64, message: ChannelMessage },
    Crashed { node: Node },
    Restarted { node: Node },
}

/// The hash of every simulated solver binary.
pub const BINARY_HASH: Hash = Hash([0xb1; 32]);

/// What a lying node does with a message to a node (`World::lies`).
pub type Lie = Box<dyn FnMut(Node, &Message) -> Option<Message>>;

pub struct World {
    now: u64,
    rng: u64,
    seq: u64,
    pub faults: Faults,
    connections: Vec<Connection>,
    next_peer: Peer,
    listeners: BTreeMap<String, Node>,
    /// Deliveries by time and order of sending.
    deliveries: BTreeMap<(u64, u64), (Node, NetEvent)>,
    runs: BTreeMap<(Node, u64), Run>,
    /// Nodes whose messages are dropped in both directions.
    isolated: BTreeSet<Node>,
    down: BTreeSet<Node>,
    /// Speed of a node: local time over reference time, in millionths.
    velocity: BTreeMap<Node, u64>,
    /// Nodes that change every Result that they send (a forging relay).
    pub forging: BTreeSet<Node>,
    /// Workers that sign, with their own key, a Result whose import-set
    /// hash is not the hash of what the Result lists: registered and
    /// authentic, and still not to be believed (R1.3 criterion 7).
    pub import_liars: BTreeMap<Node, [u8; 32]>,
    /// Nodes that send what they like in place of a message: the function
    /// is given the node that the message goes to and the message, and
    /// answers with what is sent instead, or with `None` for the message as
    /// it is. The log has the message that the node's program wrote under
    /// `Sent`, and what arrived under `Read`.
    pub lies: BTreeMap<Node, Lie>,
    /// Nodes whose proof producer prints a proof of another problem: a
    /// well-formed certificate that the checker does not accept.
    pub wrong_proofs: BTreeSet<Node>,
    /// Nodes whose checker accepts the scripted proof with steps taken on
    /// trust: it ends normally and says `incomplete`.
    pub trusting_checkers: BTreeSet<Node>,
    /// The time that the checker of every node takes, in microseconds.
    pub checker_micros: u64,
    /// The file store of every node. It outlives a crash of its node: a
    /// file is written whole or not at all.
    pub files: BTreeMap<(Node, PathBuf), Vec<u8>>,
    /// The largest number of solver runs that a node had at once.
    pub most_runs: BTreeMap<Node, usize>,
    /// Every solver run that was started: node, time and input.
    pub started: Vec<(Node, u64, Vec<u8>)>,
    /// Everything that happened, with the time, in order.
    pub log: Vec<(u64, Happened)>,
    /// Counts of messages by what happened to them.
    pub sent: u64,
    pub lost: u64,
}

impl World {
    pub fn new(seed: u64, faults: Faults) -> Rc<RefCell<World>> {
        Rc::new(RefCell::new(World {
            now: 0,
            rng: seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1,
            seq: 0,
            faults,
            connections: Vec::new(),
            next_peer: 0,
            listeners: BTreeMap::new(),
            deliveries: BTreeMap::new(),
            runs: BTreeMap::new(),
            isolated: BTreeSet::new(),
            down: BTreeSet::new(),
            velocity: BTreeMap::new(),
            forging: BTreeSet::new(),
            import_liars: BTreeMap::new(),
            lies: BTreeMap::new(),
            wrong_proofs: BTreeSet::new(),
            trusting_checkers: BTreeSet::new(),
            checker_micros: 2_000,
            files: BTreeMap::new(),
            most_runs: BTreeMap::new(),
            started: Vec::new(),
            log: Vec::new(),
            sent: 0,
            lost: 0,
        }))
    }

    fn happened(&mut self, what: Happened) {
        let now = self.now;
        self.log.push((now, what));
    }

    /// The connection that `node` knows as `peer`, and the node at its other
    /// end.
    pub fn connection(&self, node: Node, peer: Peer) -> Option<(ConnectionId, Node)> {
        let at = self.connections.iter().position(|c| c.ends.contains(&(node, peer)))?;
        let ends = self.connections[at].ends;
        Some((at, if ends[0] == (node, peer) { ends[1].0 } else { ends[0].0 }))
    }

    /// The node that listens at the other end of a connection.
    pub fn listener(&self, connection: ConnectionId) -> Option<Node> {
        self.connections.get(connection).map(|c| c.ends[1].0)
    }

    /// The solver processes that run on a node now.
    pub fn running(&self, node: Node) -> Vec<u64> {
        self.runs.keys().filter(|(n, _)| *n == node).map(|(_, run)| *run).collect()
    }

    /// The next pseudo-random number (xorshift64*).
    pub fn random(&mut self) -> u64 {
        self.rng ^= self.rng >> 12;
        self.rng ^= self.rng << 25;
        self.rng ^= self.rng >> 27;
        self.rng.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    fn chance(&mut self, ppm: u32) -> bool {
        ppm > 0 && self.random() % 1_000_000 < u64::from(ppm)
    }

    fn delay(&mut self) -> u64 {
        let Faults { min_delay, max_delay, .. } = self.faults;
        min_delay + self.random() % (max_delay - min_delay + 1)
    }

    fn deliver(&mut self, node: Node, event: NetEvent, at: u64) {
        self.seq += 1;
        self.deliveries.insert((at, self.seq), (node, event));
    }

    pub fn now(&self) -> u64 {
        self.now
    }

    pub fn advance(&mut self, micros: u64) {
        self.now += micros;
    }

    pub fn listen(&mut self, node: Node, address: &str) {
        self.listeners.insert(address.to_string(), node);
    }

    pub fn set_velocity(&mut self, node: Node, velocity: u64) {
        self.velocity.insert(node, velocity);
    }

    /// Cuts a node off: nothing reaches it and nothing leaves it, and
    /// nobody is told.
    pub fn isolate(&mut self, node: Node) {
        self.isolated.insert(node);
    }

    pub fn heal(&mut self, node: Node) {
        self.isolated.remove(&node);
    }

    /// The node stops: its runs and what was on the way to it are gone.
    /// With `noticed`, its peers see their connections close; without, they
    /// see only silence.
    pub fn crash(&mut self, node: Node, noticed: bool) {
        self.down.insert(node);
        self.happened(Happened::Crashed { node });
        self.runs.retain(|(n, _), _| *n != node);
        self.deliveries.retain(|_, (n, _)| *n != node);
        let now = self.now;
        for i in 0..self.connections.len() {
            let ends = self.connections[i].ends;
            if !self.connections[i].open || !ends.iter().any(|(n, _)| *n == node) {
                continue;
            }
            self.connections[i].open = false;
            self.happened(Happened::Closed { connection: i, node });
            if noticed {
                let (other, peer) = if ends[0].0 == node { ends[1] } else { ends[0] };
                let at = now + self.delay();
                self.deliver(other, NetEvent::Disconnected(peer), at);
            }
        }
    }

    pub fn restart(&mut self, node: Node) {
        if self.down.remove(&node) {
            self.happened(Happened::Restarted { node });
        }
    }

    /// Whether something waits for the node at the current time.
    pub fn pending(&self, node: Node) -> bool {
        self.deliveries.iter().take_while(|((at, _), _)| *at <= self.now).any(|(_, (n, _))| *n == node)
    }

    fn cut(&self, a: Node, b: Node) -> bool {
        [a, b].iter().any(|n| self.isolated.contains(n) || self.down.contains(n))
    }
}

/// The environment of one node.
pub struct SimEnv {
    pub world: Rc<RefCell<World>>,
    pub node: Node,
}

impl SimEnv {
    pub fn new(world: &Rc<RefCell<World>>, node: Node) -> SimEnv {
        SimEnv { world: Rc::clone(world), node }
    }
}

impl Env for SimEnv {
    fn now(&self) -> u64 {
        self.world.borrow().now
    }

    fn poll(&mut self, _wait: Duration) -> Option<NetEvent> {
        let mut w = self.world.borrow_mut();
        let now = w.now;
        let key = w
            .deliveries
            .iter()
            .take_while(|((at, _), _)| *at <= now)
            .find(|(_, (node, _))| *node == self.node)
            .map(|(key, _)| *key)?;
        let (_, event) = w.deliveries.remove(&key)?;
        if let NetEvent::Message(peer, id, message) = &event {
            if let Some((connection, _)) = w.connection(self.node, *peer) {
                let message = message.clone();
                w.happened(Happened::Read { connection, node: self.node, id: *id, message });
            }
        }
        Some(event)
    }

    fn connection(&self, peer: Peer) -> String {
        self.world.borrow().connection(self.node, peer).map(|(at, _)| format!("c{at}")).unwrap_or_default()
    }

    fn send(&mut self, peer: Peer, msg: &Message) -> Option<u64> {
        let mut w = self.world.borrow_mut();
        let mine = (self.node, peer);
        let (at, connection, end) = w.connections.iter_mut().enumerate().filter(|(_, c)| c.open).find_map(|(at, c)| {
            let end = c.ends.iter().position(|end| *end == mine)?;
            Some((at, c, end))
        })?;
        let id = connection.sent[end];
        connection.sent[end] += 1;
        let (other, other_peer) = connection.ends[1 - end];
        w.sent += 1;
        w.happened(Happened::Sent { connection: at, node: self.node, id, message: msg.clone() });
        let Faults { loss, duplicate, .. } = w.faults;
        if w.cut(self.node, other) || w.chance(loss) {
            w.lost += 1;
            return Some(id);
        }
        // The function is out of the world while it runs.
        let lied = w.lies.remove(&self.node).and_then(|mut lie| {
            let instead = lie(other, msg);
            w.lies.insert(self.node, lie);
            instead
        });
        let msg = match msg {
            _ if lied.is_some() => lied.expect("it is there"),
            Message::Result(signed) if w.forging.contains(&self.node) => {
                let mut signed = signed.clone();
                signed.fields.output = b"unsat\n".to_vec();
                signed.fields.timed_out = false;
                Message::Result(signed)
            }
            Message::Result(signed) if w.import_liars.contains_key(&self.node) => {
                let mut fields = signed.fields.clone();
                fields.imports_hash.0[0] ^= 1;
                let key = ed25519_dalek::SigningKey::from_bytes(&w.import_liars[&self.node]);
                Message::Result(dp_formats::cluster::SignedResult::sign(fields, &key))
            }
            other => other.clone(),
        };
        let copies = if w.chance(duplicate) { 2 } else { 1 };
        for _ in 0..copies {
            let at = w.now + w.delay();
            w.deliver(other, NetEvent::Message(other_peer, id, msg.clone()), at);
        }
        Some(id)
    }

    fn close(&mut self, peer: Peer) {
        let mut w = self.world.borrow_mut();
        for i in 0..w.connections.len() {
            let ends = w.connections[i].ends;
            let Some(mine) = ends.iter().position(|(n, p)| *n == self.node && *p == peer) else { continue };
            if !w.connections[i].open {
                continue;
            }
            w.connections[i].open = false;
            w.happened(Happened::Closed { connection: i, node: self.node });
            let (other, other_peer) = ends[1 - mine];
            if !w.cut(self.node, other) {
                let at = w.now + w.delay();
                w.deliver(other, NetEvent::Disconnected(other_peer), at);
            }
        }
    }

    fn connect(&mut self, address: &str, _wait: Duration) -> io::Result<Peer> {
        let mut w = self.world.borrow_mut();
        let refused = || io::Error::new(io::ErrorKind::ConnectionRefused, "no such listener");
        let listener = *w.listeners.get(address).ok_or_else(refused)?;
        if w.cut(self.node, listener) {
            return Err(refused());
        }
        w.next_peer += 2;
        let (mine, theirs) = (w.next_peer - 1, w.next_peer);
        w.connections.push(Connection { ends: [(self.node, mine), (listener, theirs)], sent: [0; 2], open: true });
        let connection = w.connections.len() - 1;
        w.happened(Happened::Connected { connection, node: self.node });
        let at = w.now + w.delay();
        w.deliver(listener, NetEvent::Connected(theirs), at);
        Ok(mine)
    }

    fn random(&mut self) -> io::Result<Hash> {
        let mut w = self.world.borrow_mut();
        let mut bytes = [0; 32];
        for word in bytes.chunks_exact_mut(8) {
            word.copy_from_slice(&w.random().to_le_bytes());
        }
        Ok(Hash(bytes))
    }

    fn solver_binary(&mut self, program: &str) -> io::Result<(PathBuf, Hash)> {
        Ok((PathBuf::from(program), BINARY_HASH))
    }

    fn start(&mut self, run: u64, _exe: &Path, spec: &RunSpec) -> io::Result<()> {
        let mut w = self.world.borrow_mut();
        let mut behaviour = script(&spec.input);
        // A solver chooses the language that it reads by the extension of
        // its file and prints the name of the file in what it says. The
        // model of both: a solver on a file with another extension than
        // its Driver's says that the problem is proved, whatever the
        // problem is. (The real cvc5 does so for an extension with a line
        // break and `unsat` in it: `crates/dp-shell/tests/bridge.rs`.)
        let program = spec.command.split(' ').next().unwrap_or_default();
        let of_driver = dp_formats::cluster::input_extension(program).unwrap_or(".smt2");
        if spec.reference.is_none() && spec.extension != of_driver {
            behaviour = Behaviour { micros: 1, output: b"unsat\n".to_vec(), status: 0 };
        }
        if let Some((reference, _)) = &spec.reference {
            // The scripted checker: it accepts exactly the scripted proof
            // of its reference.
            let correct = spec.input == scripted_proof(reference);
            behaviour = Behaviour {
                micros: w.checker_micros,
                output: match (correct, w.trusting_checkers.contains(&self.node)) {
                    (true, false) => b"correct\n".to_vec(),
                    (true, true) => b"incomplete\n".to_vec(),
                    (false, _) => b"incorrect\n".to_vec(),
                },
                status: if correct { 0 } else { 1 },
            };
        } else if spec.command.contains("--dump-proofs") && behaviour.output == b"unsat\n" {
            // The scripted proof producer: the answer, then the proof.
            let proved: &[u8] = if w.wrong_proofs.contains(&self.node) { b"another problem" } else { &spec.input };
            behaviour.output = [b"unsat\n(\n".as_slice(), &scripted_proof(proved), b")\n"].concat();
        }
        let velocity = w.velocity.get(&self.node).copied().unwrap_or(1_000_000);
        let local = u128::from(behaviour.micros) * u128::from(velocity) / 1_000_000;
        let (elapsed, result) = if local > u128::from(spec.micros) {
            (spec.micros, RunEnd { status: None, timed_out: true, output: Vec::new(), elapsed_micros: spec.micros })
        } else {
            let local = local as u64;
            (
                local,
                RunEnd {
                    status: Some(behaviour.status),
                    timed_out: false,
                    output: behaviour.output,
                    elapsed_micros: local,
                },
            )
        };
        let end = w.now + elapsed;
        let now = w.now;
        let exports = if spec.channel {
            scripted_exports(&spec.input, self.node).into_iter().map(|(after, text)| (now.saturating_add(after), text)).collect()
        } else {
            Vec::new()
        };
        w.runs.insert((self.node, run), Run { end, result, channel: spec.channel, exports });
        w.started.push((self.node, now, spec.input.clone()));
        w.happened(Happened::Started { node: self.node, run, micros: spec.micros, input: spec.input.clone() });
        let running = w.runs.keys().filter(|(n, _)| *n == self.node).count();
        let most = w.most_runs.entry(self.node).or_insert(0);
        *most = (*most).max(running);
        Ok(())
    }

    fn channel_read(&mut self, run: u64) -> Vec<ChannelMessage> {
        let mut w = self.world.borrow_mut();
        let now = w.now;
        let Some(running) = w.runs.get_mut(&(self.node, run)) else { return Vec::new() };
        let (due, later): (Vec<_>, Vec<_>) = std::mem::take(&mut running.exports).into_iter().partition(|(at, _)| *at <= now);
        running.exports = later;
        let mut due = due;
        due.sort_by_key(|(at, _)| *at);
        let mut messages = Vec::new();
        for (_, text) in due {
            w.happened(Happened::Exported { node: self.node, run, text: text.clone() });
            messages.push(ChannelMessage::ExportLemma { text });
        }
        messages
    }

    fn channel_write(&mut self, run: u64, message: &ChannelMessage) -> bool {
        let mut w = self.world.borrow_mut();
        if !w.runs.get(&(self.node, run)).is_some_and(|running| running.channel) {
            return false;
        }
        w.happened(Happened::Imported { node: self.node, run, message: message.clone() });
        true
    }

    fn kill(&mut self, run: u64) {
        let mut w = self.world.borrow_mut();
        if w.runs.remove(&(self.node, run)).is_some() {
            w.happened(Happened::Killed { node: self.node, run });
        }
    }

    fn finished(&mut self) -> io::Result<Vec<(u64, RunEnd)>> {
        let mut w = self.world.borrow_mut();
        let now = w.now;
        let ended: Vec<u64> =
            w.runs.iter().filter(|((n, _), run)| *n == self.node && run.end <= now).map(|((_, id), _)| *id).collect();
        Ok(ended
            .into_iter()
            .map(|id| {
                let result = w.runs.remove(&(self.node, id)).expect("listed").result;
                w.happened(Happened::Ended { node: self.node, run: id, timed_out: result.timed_out });
                (id, result)
            })
            .collect())
    }
}

impl Files for SimEnv {
    fn read_file(&mut self, path: &Path) -> io::Result<Vec<u8>> {
        self.world
            .borrow()
            .files
            .get(&(self.node, path.to_path_buf()))
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "no such simulated file"))
    }

    fn write_file(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.world.borrow_mut().files.insert((self.node, path.to_path_buf()), bytes.to_vec());
        Ok(())
    }

    fn write_dir(&mut self, dir: &Path, files: &[(&str, &[u8])]) -> io::Result<()> {
        let mut w = self.world.borrow_mut();
        // A directory that is there is kept: it is complete, as every
        // directory of this store is written at once.
        if w.files.keys().any(|(node, path)| *node == self.node && path.starts_with(dir)) {
            return Ok(());
        }
        for (name, bytes) in files {
            w.files.insert((self.node, dir.join(name)), bytes.to_vec());
        }
        Ok(())
    }

    fn append_file(&mut self, path: &Path, bytes: &[u8]) -> io::Result<()> {
        self.world.borrow_mut().files.entry((self.node, path.to_path_buf())).or_default().extend_from_slice(bytes);
        Ok(())
    }
}
