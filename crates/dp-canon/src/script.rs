//! The SMT-LIB script grammar of the Canonicalizer (R4.1 criterion 10,
//! `docs/formats/smtlib-script.abnf`): a Printed_Goal as a sequence of
//! commands and of the comments between them. The comments are kept,
//! because the goal marker is one (AS-24).
//!
//! A token is kept as it is written: `|a|` and `a` are two atoms here.
//! Comments inside a command are white space and are not kept.
//!
//! `parse(print(v)) = v` for every script value, and
//! `parse(print(parse(s))) = parse(s)` for every text that is read
//! (P4.1.13). Reading never panics (P4.1.14): the text has a size limit
//! and a nesting limit.

use std::fmt;

/// The size limit of a Printed_Goal that is read.
pub const LIMIT: usize = dp_formats::limits::SMTLIB_SCRIPT;

/// The deepest nesting of parentheses that is read.
pub const MAX_DEPTH: usize = 256;

/// A term, a sort, a command: a token or a parenthesized sequence.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Term {
    Atom(String),
    List(Vec<Term>),
}

impl Term {
    pub fn atom(text: impl Into<String>) -> Term {
        Term::Atom(text.into())
    }

    pub fn list(items: impl IntoIterator<Item = Term>) -> Term {
        Term::List(items.into_iter().collect())
    }

    pub fn as_atom(&self) -> Option<&str> {
        match self {
            Term::Atom(a) => Some(a),
            Term::List(_) => None,
        }
    }

    pub fn as_list(&self) -> Option<&[Term]> {
        match self {
            Term::Atom(_) => None,
            Term::List(items) => Some(items),
        }
    }

    /// The text of the term, with one space between two items.
    pub fn print(&self) -> String {
        let mut out = String::new();
        self.print_into(&mut out);
        out
    }

    pub fn print_into(&self, out: &mut String) {
        match self {
            Term::Atom(a) => out.push_str(a),
            Term::List(items) => {
                out.push('(');
                for (k, item) in items.iter().enumerate() {
                    if k > 0 {
                        out.push(' ');
                    }
                    item.print_into(out);
                }
                out.push(')');
            }
        }
    }

    /// Reads one term: the whole text, with white space around it.
    pub fn parse(text: &[u8], limit: usize) -> Result<Term, Error> {
        let script = Script::parse_items(text, limit, true)?;
        match script.items.as_slice() {
            [Item::Command(term)] => Ok(term.clone()),
            _ => Err(Error { offset: 0, what: "not one term" }),
        }
    }

    /// Whether every token of the term is a token of the grammar.
    pub fn well_formed(&self, depth: usize) -> bool {
        match self {
            Term::Atom(a) => token(a.as_bytes()).is_some(),
            Term::List(items) => depth < MAX_DEPTH && items.iter().all(|t| t.well_formed(depth + 1)),
        }
    }
}

/// What stands at the top of a script.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item {
    /// A comment between two commands: its text after the `;`, up to the
    /// end of the line.
    Comment(String),
    /// A command: a parenthesized sequence.
    Command(Term),
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Script {
    pub items: Vec<Item>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// A byte offset in the text.
    pub offset: usize,
    pub what: &'static str,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "smtlib-script: {} at byte {}", self.what, self.offset)
    }
}

impl std::error::Error for Error {}

/// The kinds of token.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Token {
    Numeral,
    Decimal,
    Hexadecimal,
    Binary,
    String,
    Symbol,
    Quoted,
    Keyword,
}

fn symbol_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b"~!@$%^&*_-+=<>.?/".contains(&b)
}

fn numeral(text: &[u8]) -> bool {
    !text.is_empty() && text.iter().all(u8::is_ascii_digit) && (text.len() == 1 || text[0] != b'0')
}

/// The kind of a token, if the bytes are one.
pub fn token(text: &[u8]) -> Option<Token> {
    let first = *text.first()?;
    match first {
        b'"' => {
            // A string literal: `""` stands for one quote.
            if text.len() < 2 || text[text.len() - 1] != b'"' || std::str::from_utf8(text).is_err() {
                return None;
            }
            let inner = &text[1..text.len() - 1];
            let mut k = 0;
            while k < inner.len() {
                if inner[k] == b'"' {
                    if inner.get(k + 1) != Some(&b'"') {
                        return None;
                    }
                    k += 1;
                }
                k += 1;
            }
            Some(Token::String)
        }
        b'|' => {
            let closed = text.len() >= 2 && text[text.len() - 1] == b'|';
            let inner = if closed { &text[1..text.len() - 1] } else { return None };
            (std::str::from_utf8(text).is_ok() && !inner.iter().any(|b| *b == b'|' || *b == b'\\')).then_some(Token::Quoted)
        }
        b':' => (text.len() > 1 && text[1..].iter().all(|b| symbol_char(*b))).then_some(Token::Keyword),
        b'#' => match text.get(1) {
            Some(b'x') => (text.len() > 2 && text[2..].iter().all(u8::is_ascii_hexdigit)).then_some(Token::Hexadecimal),
            Some(b'b') => (text.len() > 2 && text[2..].iter().all(|b| *b == b'0' || *b == b'1')).then_some(Token::Binary),
            _ => None,
        },
        b'0'..=b'9' => {
            if numeral(text) {
                return Some(Token::Numeral);
            }
            let dot = text.iter().position(|b| *b == b'.')?;
            let fraction = &text[dot + 1..];
            (numeral(&text[..dot]) && !fraction.is_empty() && fraction.iter().all(u8::is_ascii_digit)).then_some(Token::Decimal)
        }
        _ => text.iter().all(|b| symbol_char(*b)).then_some(Token::Symbol),
    }
}

impl Script {
    /// Reads a script of at most `limit` bytes.
    pub fn parse(text: &[u8], limit: usize) -> Result<Script, Error> {
        Script::parse_items(text, limit, false)
    }

    fn parse_items(text: &[u8], limit: usize, terms: bool) -> Result<Script, Error> {
        if text.len() > limit {
            return Err(Error { offset: 0, what: "the text is over the size limit" });
        }
        let mut items = Vec::new();
        // The lists that are open, innermost last.
        let mut open: Vec<Vec<Term>> = Vec::new();
        let mut at = 0;
        while at < text.len() {
            let b = text[at];
            match b {
                b' ' | b'\t' | b'\r' | b'\n' => at += 1,
                b';' => {
                    let end = text[at..].iter().position(|b| *b == b'\n').map_or(text.len(), |n| at + n);
                    if open.is_empty() && !terms {
                        let line = std::str::from_utf8(&text[at + 1..end])
                            .map_err(|_| Error { offset: at, what: "a comment is not UTF-8" })?;
                        items.push(Item::Comment(line.to_string()));
                    }
                    at = (end + 1).min(text.len());
                }
                b'(' => {
                    if open.len() >= MAX_DEPTH {
                        return Err(Error { offset: at, what: "the nesting is too deep" });
                    }
                    open.push(Vec::new());
                    at += 1;
                }
                b')' => {
                    let list = open.pop().ok_or(Error { offset: at, what: "a closing parenthesis without an opening one" })?;
                    match open.last_mut() {
                        Some(outer) => outer.push(Term::List(list)),
                        None => items.push(Item::Command(Term::List(list))),
                    }
                    at += 1;
                }
                _ => {
                    let end = match b {
                        b'"' => {
                            let mut k = at + 1;
                            loop {
                                match text.get(k) {
                                    None => return Err(Error { offset: at, what: "a string literal that does not end" }),
                                    Some(b'"') if text.get(k + 1) == Some(&b'"') => k += 2,
                                    Some(b'"') => break k + 1,
                                    Some(_) => k += 1,
                                }
                            }
                        }
                        b'|' => match text[at + 1..].iter().position(|b| *b == b'|') {
                            Some(n) => at + n + 2,
                            None => return Err(Error { offset: at, what: "a quoted symbol that does not end" }),
                        },
                        _ => text[at..]
                            .iter()
                            .position(|b| matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';' | b'"' | b'|'))
                            .map_or(text.len(), |n| at + n),
                    };
                    if token(&text[at..end]).is_none() {
                        return Err(Error { offset: at, what: "not a token" });
                    }
                    let atom = Term::Atom(String::from_utf8(text[at..end].to_vec()).expect("a token is UTF-8"));
                    match open.last_mut() {
                        Some(outer) => outer.push(atom),
                        None if terms => items.push(Item::Command(atom)),
                        None => return Err(Error { offset: at, what: "a token outside a command" }),
                    }
                    at = end;
                }
            }
        }
        if !open.is_empty() {
            return Err(Error { offset: text.len(), what: "a command that does not end" });
        }
        Ok(Script { items })
    }

    /// The canonical text: an item to a line, one space between two items
    /// of a list.
    pub fn print(&self) -> Vec<u8> {
        let mut out = String::new();
        for item in &self.items {
            match item {
                Item::Comment(text) => {
                    out.push(';');
                    out.push_str(text);
                }
                Item::Command(term) => term.print_into(&mut out),
            }
            out.push('\n');
        }
        out.into_bytes()
    }

    /// Whether the value is one that `parse` returns: commands are
    /// lists of tokens within the nesting limit, and a comment is one line.
    pub fn well_formed(&self) -> bool {
        self.items.iter().all(|item| match item {
            Item::Comment(text) => !text.contains('\n'),
            Item::Command(term) => matches!(term, Term::List(_)) && term.well_formed(0),
        })
    }
}
