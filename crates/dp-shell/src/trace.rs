//! Event traces (R1.5 criteria 10, 18 and 19; design decision D-11).
//!
//! Every step of a machine is one record: the component, its sequence
//! number, the TLA+ action, the input, the effects, the message that the
//! step received and the messages that it sent. With the bounded retention
//! setting only the most recent records are kept; with the complete setting
//! every record is written.
//!
//! A message gets its identifier when it is sent, which is after the step.
//! So the record of a step stays open until the next step, or until the turn
//! of the shell ends: what is sent before that goes into it. What a shell
//! sends in a turn before the turn's first step goes into that step's record.

use std::{
    collections::VecDeque,
    io,
    path::PathBuf,
};

use dp_core::trace::TlaAction;
use dp_formats::{
    cluster::Message,
    trace::{MessageRef, Record},
};

use crate::{
    env::{Env, Peer},
    store::Files,
};

/// The tracing retention setting of a component.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Retention {
    /// Keep the most recent records; the number is `<TBD-46>`.
    Bounded(usize),
    /// Keep every record. CI and evaluation runs set this.
    Complete,
}

pub struct TraceWriter {
    component: String,
    seq: u64,
    sink: Sink,
    /// The record of the last step, while messages may still be added.
    open: Option<Record>,
    /// The message that the next step receives.
    received: Option<MessageRef>,
    /// Messages that went out when no record was open.
    sent: Vec<MessageRef>,
}

enum Sink {
    None,
    /// The most recent records, kept in memory only: the default, so that
    /// a component that fails can say what it did last (D-11).
    Memory { keep: usize, ring: VecDeque<Vec<u8>> },
    /// Every record, appended to a file. Records wait in `buffer` until the
    /// turn ends, so that a process that is killed leaves the records of
    /// all its turns.
    Complete { path: PathBuf, buffer: Vec<u8> },
    Bounded { path: PathBuf, keep: usize, ring: VecDeque<Vec<u8>> },
}

impl TraceWriter {
    fn new(component: &str, sink: Sink) -> TraceWriter {
        TraceWriter { component: component.to_string(), seq: 0, sink, open: None, received: None, sent: Vec::new() }
    }

    /// A writer that keeps nothing.
    pub fn off(component: &str) -> TraceWriter {
        TraceWriter::new(component, Sink::None)
    }

    /// A writer that keeps the most recent `keep` records in memory. What
    /// it keeps is read with `kept`; nothing is written anywhere.
    pub fn in_memory(component: &str, keep: usize) -> TraceWriter {
        TraceWriter::new(component, Sink::Memory { keep, ring: VecDeque::new() })
    }

    /// The records that a bounded writer holds, oldest first, one per line.
    pub fn kept(&self) -> Vec<u8> {
        match &self.sink {
            Sink::Memory { ring, keep } | Sink::Bounded { ring, keep, .. } => {
                let mut all: Vec<Vec<u8>> = ring.iter().cloned().collect();
                all.extend(self.open.as_ref().map(line));
                let from = all.len().saturating_sub(*keep);
                all.split_off(from).concat()
            }
            Sink::None | Sink::Complete { .. } => Vec::new(),
        }
    }

    /// Number of steps recorded so far, kept or not.
    pub fn steps(&self) -> u64 {
        self.seq
    }

    /// A writer to a file of the component's file store. The complete
    /// setting appends every record to it; the bounded one writes the
    /// records that it kept when the writer is finished.
    pub fn to_file(env: &mut impl Files, component: &str, path: PathBuf, retention: Retention) -> io::Result<TraceWriter> {
        let sink = match retention {
            Retention::Complete => {
                // The file starts empty.
                env.write_file(&path, b"")?;
                Sink::Complete { path, buffer: Vec::new() }
            }
            Retention::Bounded(keep) => Sink::Bounded { path, keep, ring: VecDeque::new() },
        };
        Ok(TraceWriter::new(component, sink))
    }

    /// Whether records are kept at all.
    pub fn enabled(&self) -> bool {
        !matches!(self.sink, Sink::None)
    }

    /// The next step receives `message`, which came from `peer` with the
    /// identifier `id`.
    pub fn received(&mut self, env: &impl Env, peer: Peer, id: u64, message: &Message) {
        if self.enabled() {
            self.received = Some(MessageRef::of(env.connection(peer), id, message));
        }
    }

    /// The reference of the message that arrived, for a shell that takes the
    /// step later.
    pub fn reference(&self, env: &impl Env, peer: Peer, id: u64, message: &Message) -> Option<MessageRef> {
        self.enabled().then(|| MessageRef::of(env.connection(peer), id, message))
    }

    /// The next step receives the message of this reference.
    pub fn receives(&mut self, message: Option<MessageRef>) {
        self.received = message;
    }

    /// Sends a message to `peer`, and puts it into the trace.
    pub fn send(&mut self, env: &mut impl Env, peer: Peer, message: &Message) {
        let Some(id) = env.send(peer, message) else { return };
        if !self.enabled() {
            return;
        }
        let message = MessageRef::of(env.connection(peer), id, message);
        match &mut self.open {
            Some(record) => record.sent.push(message),
            None => self.sent.push(message),
        }
    }

    /// Begins the record of one step, with the effects that it returned.
    pub fn record(
        &mut self,
        env: &mut impl Files,
        action: &str,
        now: u64,
        input: &str,
        effects: &str,
    ) -> io::Result<()> {
        self.seq += 1;
        if !self.enabled() {
            return Ok(());
        }
        self.close(env)?;
        self.open = Some(Record {
            component: self.component.clone(),
            seq: self.seq,
            action: action.to_string(),
            now,
            input: input.to_string(),
            effects: effects.to_string(),
            received: self.received.take(),
            sent: std::mem::take(&mut self.sent),
        });
        Ok(())
    }

    /// Ends the record of the last step: nothing more is added to it.
    fn close(&mut self, env: &mut impl Files) -> io::Result<()> {
        let Some(record) = self.open.take() else { return Ok(()) };
        let line = line(&record);
        match &mut self.sink {
            Sink::None => {}
            Sink::Complete { buffer, .. } => buffer.extend_from_slice(&line),
            Sink::Bounded { keep, ring, .. } | Sink::Memory { keep, ring } => {
                ring.push_back(line);
                while ring.len() > *keep {
                    ring.pop_front();
                }
            }
        }
        // Enough for one write; a turn can have many steps.
        if matches!(&self.sink, Sink::Complete { buffer, .. } if buffer.len() >= 1 << 16) {
            return self.flush(env);
        }
        Ok(())
    }

    fn flush(&mut self, env: &mut impl Files) -> io::Result<()> {
        match &mut self.sink {
            Sink::Complete { path, buffer } if !buffer.is_empty() => env.append_file(path, &std::mem::take(buffer)),
            _ => Ok(()),
        }
    }

    /// The turn of the shell ends at `now`: its records are complete. A
    /// message for which the shell took no step of its machine, and what it
    /// answered, are a record of their own.
    pub fn end_turn(&mut self, env: &mut impl Files, now: u64) -> io::Result<()> {
        if self.received.is_some() || !self.sent.is_empty() {
            self.record(env, TlaAction::Discard.name(), now, "NoStep", "[]")?;
        }
        self.close(env)?;
        self.flush(env)
    }

    /// Writes the records that are kept.
    pub fn finish(&mut self, env: &mut impl Files) -> io::Result<()> {
        self.close(env)?;
        self.flush(env)?;
        match &mut self.sink {
            Sink::Bounded { path, ring, .. } => {
                let kept: Vec<u8> = ring.iter().flatten().copied().collect();
                env.write_file(path, &kept)
            }
            _ => Ok(()),
        }
    }
}

fn line(record: &Record) -> Vec<u8> {
    let mut line = record.encode();
    line.push(b'\n');
    line
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::store::OsFiles;
    use std::fs;

    fn lines(path: &PathBuf) -> Vec<String> {
        fs::read_to_string(path).unwrap().lines().map(str::to_string).collect()
    }

    // P-ID: P1.5.15
    #[test]
    fn bounded_keeps_the_last_records_in_order_and_complete_keeps_all() {
        let dir = std::env::temp_dir().join(format!("dp-trace-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let mut env = OsFiles;
        // 3 stands in for <TBD-46>; it is a test value.
        for (n, keep) in [(10usize, 3usize), (2, 3), (0, 3)] {
            let bounded = dir.join("bounded");
            let complete = dir.join("complete");
            let mut b = TraceWriter::to_file(&mut env, "fe", bounded.clone(), Retention::Bounded(keep)).unwrap();
            let mut c = TraceWriter::to_file(&mut env, "fe", complete.clone(), Retention::Complete).unwrap();
            for i in 0..n {
                b.record(&mut env, "Tick", i as u64, "x", "").unwrap();
                c.record(&mut env, "Tick", i as u64, "x", "").unwrap();
            }
            b.finish(&mut env).unwrap();
            c.finish(&mut env).unwrap();
            let all = lines(&complete);
            assert_eq!(all.len(), n);
            assert_eq!(lines(&bounded), all[n.saturating_sub(keep)..].to_vec());
        }
        fs::remove_dir_all(dir).unwrap();
    }

    // P-ID: P1.5.15
    #[test]
    fn the_default_writer_keeps_the_last_records_in_memory() {
        let mut env = OsFiles;
        let mut t = TraceWriter::in_memory("fe", 3);
        assert!(t.enabled() && t.kept().is_empty());
        for i in 0..10u64 {
            t.record(&mut env, "Tick", i, "x", "").unwrap();
        }
        t.finish(&mut env).unwrap();
        assert_eq!(t.steps(), 10);
        let kept = String::from_utf8(t.kept()).unwrap();
        let lines: Vec<&str> = kept.lines().collect();
        assert_eq!(lines.len(), 3);
        // The sequence numbers of the last three steps, in order.
        for (line, seq) in lines.iter().zip(["8", "9", "10"]) {
            let record = Record::decode(line.as_bytes(), dp_formats::limits::EVENT_TRACE).unwrap();
            assert_eq!(record.seq.to_string(), seq, "{line}");
        }
        // A writer that is off keeps nothing, and still counts.
        let mut off = TraceWriter::off("fe");
        off.record(&mut env, "Tick", 0, "x", "").unwrap();
        assert!(!off.enabled() && off.kept().is_empty() && off.steps() == 1);
    }
}
