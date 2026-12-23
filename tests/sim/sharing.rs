//! What the tests of within-goal sharing have in common: prints that are
//! problems and scripts at once, and what the log of a world says about the
//! exchange of Lemmas.

use dp_formats::{cluster::Message, provenance::LemmaMessage, solver_channel::ChannelMessage};
use dp_testkit::sim::{Happened, Node, World, EXPORT_LINE, SCRIPT_LINE};

use crate::POOL;

/// The Lemmas that the scripted solvers export: consequences of the
/// hypotheses of [`problem`], in the names of that print.
pub const LEMMAS: [&str; 4] = ["(=> p q)", "(or (not p) r)", "(=> q r)", "(or q (not p))"];

/// A Printed_Goal that the Canonicalizer reads, and whose scripted solver
/// answers `answer` after `micros` and exports `exports` on the way: each
/// one of [`LEMMAS`], at a time after its start, by the solver on one node
/// or by every solver of the print.
pub fn problem(answer: &str, micros: u64, exports: &[(u64, usize, Option<Node>)]) -> Vec<u8> {
    let mut text = format!("{SCRIPT_LINE}{answer} {micros}\n");
    for (at, lemma, node) in exports {
        let place = node.map(|n| format!("@{n}")).unwrap_or_default();
        text.push_str(&format!("{EXPORT_LINE}{place} {at} {}\n", LEMMAS[*lemma % LEMMAS.len()]));
    }
    text.push_str(
        "(set-logic ALL)\n\
         (declare-fun p () Bool)\n\
         (declare-fun q () Bool)\n\
         (declare-fun r () Bool)\n\
         ;; \"H1\"\n\
         (assert (=> p q))\n\
         ;; \"H2\"\n\
         (assert (=> q r))\n\
         ;; Goal \"g\"\n\
         ;; File \"a.mlw\", line 1, characters 0-1\n\
         (assert (not (=> p r)))\n\
         (check-sat)\n",
    );
    text.into_bytes()
}

/// What the Workers and the Lemma_Pool did with Lemmas in a run.
#[derive(Clone, Debug, Default)]
pub struct Exchange {
    /// The Lemma messages that the Lemma_Pool read, with the time.
    pub stored: Vec<(u64, LemmaMessage)>,
    /// What the Lemma_Pool sent on: time, target Job, Lemma.
    pub forwarded: Vec<(u64, String, LemmaMessage)>,
    /// The forwards that a Worker read: time, node, target Job, Lemma.
    pub received: Vec<(u64, Node, String, LemmaMessage)>,
    /// The imports that a Worker wrote to a solver: time, node, text.
    pub imported: Vec<(u64, Node, Vec<u8>)>,
    /// The exports that a Worker read from a solver.
    pub exported: Vec<(u64, Node, Vec<u8>)>,
    /// Job registrations and Job-end messages that Workers sent: time,
    /// node, Job, and whether it is a registration.
    pub registrations: Vec<(u64, Node, String, bool)>,
    /// Session-end messages that the Lemma_Pool read.
    pub session_ends: Vec<(u64, String)>,
    /// The Lemma messages that Workers sent to the Lemma_Pool.
    pub sent: Vec<(u64, Node, LemmaMessage)>,
    /// The import lists of the Results that Workers sent.
    pub results: Vec<(Node, Vec<dp_formats::hash::Hash>)>,
}

impl Exchange {
    pub fn of(world: &World) -> Exchange {
        let mut out = Exchange::default();
        for (at, what) in &world.log {
            match what {
                Happened::Read { node, message: Message::PoolLemma(lemma), .. } if *node == POOL => {
                    out.stored.push((*at, lemma.clone()));
                }
                Happened::Sent { node, message: Message::PoolLemma(lemma), .. } => out.sent.push((*at, *node, lemma.clone())),
                Happened::Sent { node, message: Message::Result(signed), .. } if *node >= crate::WORKERS => {
                    out.results.push((*node, signed.fields.imports.clone()));
                }
                Happened::Read { node, message: Message::SessionEnd { session }, .. } if *node == POOL => {
                    out.session_ends.push((*at, session.clone()));
                }
                Happened::Sent { node, message: Message::PoolForward { job_id, lemma }, .. } if *node == POOL => {
                    out.forwarded.push((*at, job_id.clone(), lemma.clone()));
                }
                Happened::Read { node, message: Message::PoolForward { job_id, lemma }, .. } => {
                    out.received.push((*at, *node, job_id.clone(), lemma.clone()));
                }
                Happened::Sent { node, message: Message::PoolRegister(registration), .. } => {
                    out.registrations.push((*at, *node, registration.job_id.clone(), true));
                }
                Happened::Sent { node, message: Message::PoolJobEnd { job_id }, .. } => {
                    out.registrations.push((*at, *node, job_id.clone(), false));
                }
                Happened::Imported { node, message: ChannelMessage::ImportLemma { text }, .. } => {
                    out.imported.push((*at, *node, text.clone()));
                }
                Happened::Exported { node, text, .. } => out.exported.push((*at, *node, text.clone())),
                _ => {}
            }
        }
        out
    }
}
