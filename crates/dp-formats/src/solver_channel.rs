//! The `solver-channel` format (R3.1 criteria 1 and 10, R4.4, R7.10): what
//! a Worker and the Sharing_Solver of one Job say to each other over the
//! Job's Lemma socket. The grammar is `docs/formats/solver-channel.abnf`.
//!
//! The solver exports Lemmas and the terms of Instantiation_Hints in the
//! names of the Printed_Goal that it runs on; the Worker writes the Lemmas
//! and the instances that it admitted, in the same names. A text is
//! carried as its bytes: the codec does not read it. The Worker reads an
//! exported text with the Lemma term parser, renames it and filters it
//! (R4.1 criteria 13, 17 and 19, R4.3 criterion 5).
//!
//! The solver is not trusted, and neither is what it writes here: the
//! socket lets it propose Lemmas and receive admitted ones, and nothing
//! else.
//!
//! The messages follow each other on the socket without anything between
//! them: a canonical S-expression says where it ends.

use crate::{
    canonical_check,
    cluster::{a, bytes, err_at, items, located, DecodeError},
    sexp::{self, Prefix, Sexp},
};

/// The exchanged format, as the format registry names it.
pub const FORMAT: &str = "solver-channel";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ChannelMessage {
    /// Solver to Worker: a Lemma that the solver derived, without `let`.
    ExportLemma { text: Vec<u8> },
    /// Solver to Worker: the solver instantiated the quantified Assertion
    /// with this name with these terms (R4.4 criterion 1).
    ExportHint { quantifier: Vec<u8>, terms: Vec<Vec<u8>> },
    /// Worker to solver: an admitted Lemma, to assume.
    ImportLemma { text: Vec<u8> },
    /// Worker to solver: the instance of an admitted Instantiation_Hint, to
    /// assume (R4.4 criterion 7).
    ImportInstance { text: Vec<u8> },
}

impl ChannelMessage {
    pub fn encode(&self) -> Sexp {
        match self {
            ChannelMessage::ExportLemma { text } => Sexp::list([a("export-lemma"), Sexp::atom(text)]),
            ChannelMessage::ExportHint { quantifier, terms } => {
                Sexp::list([a("export-hint"), Sexp::atom(quantifier), Sexp::list(terms.iter().map(Sexp::atom))])
            }
            ChannelMessage::ImportLemma { text } => Sexp::list([a("import-lemma"), Sexp::atom(text)]),
            ChannelMessage::ImportInstance { text } => Sexp::list([a("import-instance"), Sexp::atom(text)]),
        }
    }

    pub fn decode(s: &Sexp) -> Result<ChannelMessage, DecodeError> {
        let read = match items(s)? {
            [tag, text] if tag.as_str() == Some("export-lemma") => bytes(text).map(|text| ChannelMessage::ExportLemma { text }),
            [tag, quantifier, terms] if tag.as_str() == Some("export-hint") => bytes(quantifier).and_then(|quantifier| {
                let terms = items(terms)?.iter().map(bytes).collect::<Result<_, _>>()?;
                Ok(ChannelMessage::ExportHint { quantifier, terms })
            }),
            [tag, text] if tag.as_str() == Some("import-lemma") => bytes(text).map(|text| ChannelMessage::ImportLemma { text }),
            [tag, text] if tag.as_str() == Some("import-instance") => {
                bytes(text).map(|text| ChannelMessage::ImportInstance { text })
            }
            _ => err_at(s, "expected a message of the solver channel"),
        };
        located(s, read)
    }

    pub fn print(&self) -> Vec<u8> {
        sexp::print(&self.encode())
    }

    /// Reads a message of at most `limit` bytes.
    pub fn parse(input: &[u8], limit: usize) -> Result<ChannelMessage, DecodeError> {
        let s = sexp::parse(input, limit).map_err(|e| DecodeError(e.into()))?;
        let message = ChannelMessage::decode(&s)?;
        canonical_check::check(FORMAT, input, &message.print()).map_err(|e| DecodeError(e.into()))?;
        Ok(message)
    }

    /// The solver says it, not the Worker.
    pub fn is_export(&self) -> bool {
        matches!(self, ChannelMessage::ExportLemma { .. } | ChannelMessage::ExportHint { .. })
    }
}

/// The first message of what arrived on a socket, and how many bytes it
/// takes; `None` while the bytes are the start of one. An error ends the
/// channel: there is no way to find the next message after bytes that are
/// none.
pub fn take(stream: &[u8], limit: usize) -> Result<Option<(ChannelMessage, usize)>, DecodeError> {
    match sexp::parse_prefix(stream, limit).map_err(|e| DecodeError(e.into()))? {
        Prefix::Incomplete => Ok(None),
        Prefix::Value(_, used) => Ok(Some((ChannelMessage::parse(&stream[..used], limit)?, used))),
    }
}
