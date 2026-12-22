//! The solver-introduced name patterns (R4.1 criterion 9, AS-27,
//! `docs/formats/solver-names.toml`): the forms of the names that the
//! pinned Z3 and cvc5 make up during a run, each as a regular expression,
//! and the Canonical_Name grammar as one, so that the two can be shown to
//! have no string in common (P4.1.7).
//!
//! The expressions are of a small dialect, read here, so that the
//! question "do two expressions share a string" has an exact answer:
//!
//! ```text
//! alternation = sequence *( "|" sequence )
//! sequence    = *repeated
//! repeated    = single *( "*" / "+" / "?" / "{" 1*2DIGIT "}" )
//! single      = "(" alternation ")" / "[" [ "^" ] 1*item "]" / "." / "\" byte / byte
//! item        = member [ "-" member ]
//! member      = "\" byte / byte          ; a byte is any but those with a meaning
//! ```
//!
//! An expression stands for whole names: `a+` is matched by `aa` and not
//! by `ba`. The bytes are those of ASCII from the space to the tilde.

use serde::{Deserialize, Serialize};

/// The list of the repository.
pub const SOLVER_NAMES: &str = include_str!("../../../docs/formats/solver-names.toml");

/// The size limit of the list.
pub const LIMIT: usize = dp_formats::limits::SOLVER_NAMES;

/// The Canonical_Name grammar (`docs/formats/canonical-name.abnf`) in the
/// dialect.
pub const CANONICAL_NAME: &str = "dp_[sfhgp]_[a-z2-7]{52}";

/// The most states that an expression may need.
const MAX_STATES: usize = 4096;

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Pattern {
    /// `z3` or `cvc5`.
    pub solver: String,
    /// What the solver uses the names for.
    pub what: String,
    pub regex: String,
}

#[derive(Clone, Debug, Default, PartialEq, Eq, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Patterns {
    #[serde(default)]
    pub pattern: Vec<Pattern>,
}

impl Patterns {
    /// Reads a list of at most `limit` bytes. Every expression of it is
    /// one of the dialect.
    pub fn parse(text: &[u8], limit: usize) -> Result<Patterns, String> {
        if text.len() > limit {
            return Err("solver-names: the text is over the size limit".to_string());
        }
        let text = std::str::from_utf8(text).map_err(|e| format!("solver-names: not UTF-8: {e}"))?;
        let list: Patterns = toml::from_str(text).map_err(|e| format!("solver-names: {e}"))?;
        for pattern in &list.pattern {
            if !matches!(pattern.solver.as_str(), "z3" | "cvc5") {
                return Err(format!("solver-names: `{}` is neither z3 nor cvc5", pattern.solver));
            }
            Regex::parse(&pattern.regex).map_err(|e| format!("solver-names: `{}`: {e}", pattern.regex))?;
        }
        Ok(list)
    }

    /// The canonical text of the list.
    pub fn print(&self) -> String {
        toml::to_string(self).expect("a list of strings is printed")
    }

    /// The list of the repository.
    pub fn pinned() -> Result<Patterns, String> {
        Patterns::parse(SOLVER_NAMES.as_bytes(), LIMIT)
    }

    /// The first pattern that the name matches.
    pub fn matching(&self, name: &str) -> Option<&Pattern> {
        self.pattern.iter().find(|p| Regex::parse(&p.regex).is_ok_and(|r| r.is_match(name.as_bytes())))
    }
}

/// A set of bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Bytes([u64; 4]);

impl Bytes {
    const NONE: Bytes = Bytes([0; 4]);

    fn one(b: u8) -> Bytes {
        let mut out = Bytes::NONE;
        out.add(b);
        out
    }

    fn add(&mut self, b: u8) {
        self.0[usize::from(b >> 6)] |= 1 << (b & 63);
    }

    fn has(&self, b: u8) -> bool {
        self.0[usize::from(b >> 6)] & (1 << (b & 63)) != 0
    }

    fn meets(&self, other: &Bytes) -> bool {
        self.0.iter().zip(&other.0).any(|(a, b)| a & b != 0)
    }

    /// The printable bytes that are not in the set.
    fn complement(&self) -> Bytes {
        let mut out = Bytes::NONE;
        for b in 0x20..=0x7e {
            if !self.has(b) {
                out.add(b);
            }
        }
        out
    }
}

#[derive(Clone, Debug)]
enum Node {
    Set(Bytes),
    Sequence(Vec<Node>),
    Either(Vec<Node>),
    Star(Box<Node>),
    Plus(Box<Node>),
    Maybe(Box<Node>),
    Times(Box<Node>, usize),
}

struct Parser<'a> {
    text: &'a [u8],
    at: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.text.get(self.at).copied()
    }

    fn alternation(&mut self, depth: usize) -> Result<Node, String> {
        if depth > 32 {
            return Err("the groups are nested too deeply".to_string());
        }
        let mut options = vec![self.sequence(depth)?];
        while self.peek() == Some(b'|') {
            self.at += 1;
            options.push(self.sequence(depth)?);
        }
        Ok(if options.len() == 1 { options.remove(0) } else { Node::Either(options) })
    }

    fn sequence(&mut self, depth: usize) -> Result<Node, String> {
        let mut parts = Vec::new();
        while let Some(b) = self.peek() {
            if b == b'|' || b == b')' {
                break;
            }
            let mut node = self.single(depth)?;
            loop {
                node = match self.peek() {
                    Some(b'*') => Node::Star(Box::new(node)),
                    Some(b'+') => Node::Plus(Box::new(node)),
                    Some(b'?') => Node::Maybe(Box::new(node)),
                    Some(b'{') => {
                        let end = self.text[self.at..].iter().position(|b| *b == b'}').ok_or("a count that does not end")?;
                        let digits = &self.text[self.at + 1..self.at + end];
                        if digits.is_empty() || digits.len() > 2 || !digits.iter().all(u8::is_ascii_digit) {
                            return Err("a count that is no number of one or two digits".to_string());
                        }
                        let count = digits.iter().fold(0usize, |n, d| n * 10 + usize::from(d - b'0'));
                        self.at += end;
                        Node::Times(Box::new(node), count)
                    }
                    _ => break,
                };
                self.at += 1;
            }
            parts.push(node);
        }
        Ok(Node::Sequence(parts))
    }

    fn member(&mut self) -> Result<u8, String> {
        let b = self.peek().ok_or("a class that does not end")?;
        self.at += 1;
        if b != b'\\' {
            return printable(b);
        }
        let escaped = self.peek().ok_or("an escape without a byte")?;
        self.at += 1;
        printable(escaped)
    }

    fn single(&mut self, depth: usize) -> Result<Node, String> {
        let b = self.peek().ok_or("an expression that ends early")?;
        self.at += 1;
        match b {
            b'(' => {
                let inner = self.alternation(depth + 1)?;
                if self.peek() != Some(b')') {
                    return Err("a group that does not end".to_string());
                }
                self.at += 1;
                Ok(inner)
            }
            b'[' => {
                let negated = self.peek() == Some(b'^');
                if negated {
                    self.at += 1;
                }
                let mut set = Bytes::NONE;
                let mut any = false;
                while self.peek() != Some(b']') {
                    let low = self.member()?;
                    let high = if self.peek() == Some(b'-') && self.text.get(self.at + 1) != Some(&b']') {
                        self.at += 1;
                        self.member()?
                    } else {
                        low
                    };
                    if high < low {
                        return Err("a range that runs backwards".to_string());
                    }
                    (low..=high).for_each(|b| set.add(b));
                    any = true;
                }
                self.at += 1;
                if !any {
                    return Err("a class without a member".to_string());
                }
                Ok(Node::Set(if negated { set.complement() } else { set }))
            }
            b'.' => Ok(Node::Set(Bytes::NONE.complement())),
            b'\\' => {
                let escaped = self.peek().ok_or("an escape without a byte")?;
                self.at += 1;
                Ok(Node::Set(Bytes::one(printable(escaped)?)))
            }
            b'*' | b'+' | b'?' | b'{' | b'}' | b']' => Err(format!("`{}` stands where nothing can be repeated or closed", b as char)),
            _ => Ok(Node::Set(Bytes::one(printable(b)?))),
        }
    }
}

fn printable(b: u8) -> Result<u8, String> {
    if (0x20..=0x7e).contains(&b) {
        Ok(b)
    } else {
        Err("a byte outside printable ASCII".to_string())
    }
}

/// A regular expression of the dialect, as an automaton: state 0 is the
/// start and state 1 the end.
#[derive(Clone, Debug)]
pub struct Regex {
    /// For each state, the steps without a byte.
    free: Vec<Vec<usize>>,
    /// For each state, the steps with a byte of a set.
    steps: Vec<Vec<(Bytes, usize)>>,
}

impl Regex {
    pub fn parse(text: &str) -> Result<Regex, String> {
        let mut parser = Parser { text: text.as_bytes(), at: 0 };
        let node = parser.alternation(0)?;
        if parser.at != text.len() {
            return Err("a closing parenthesis without an opening one".to_string());
        }
        let mut out = Regex { free: vec![Vec::new(), Vec::new()], steps: vec![Vec::new(), Vec::new()] };
        out.build(&node, 0, 1)?;
        Ok(out)
    }

    fn state(&mut self) -> Result<usize, String> {
        if self.free.len() >= MAX_STATES {
            return Err("the expression is too large".to_string());
        }
        self.free.push(Vec::new());
        self.steps.push(Vec::new());
        Ok(self.free.len() - 1)
    }

    /// Paths from `from` to `to` for the strings of the node.
    fn build(&mut self, node: &Node, from: usize, to: usize) -> Result<(), String> {
        match node {
            Node::Set(set) => self.steps[from].push((*set, to)),
            Node::Sequence(parts) => {
                let mut at = from;
                for (k, part) in parts.iter().enumerate() {
                    let next = if k + 1 == parts.len() { to } else { self.state()? };
                    self.build(part, at, next)?;
                    at = next;
                }
                if parts.is_empty() {
                    self.free[from].push(to);
                }
            }
            Node::Either(options) => {
                for option in options {
                    self.build(option, from, to)?;
                }
            }
            Node::Star(inner) | Node::Plus(inner) => {
                let (enter, leave) = (self.state()?, self.state()?);
                self.free[from].push(enter);
                self.build(inner, enter, leave)?;
                self.free[leave].push(enter);
                self.free[leave].push(to);
                if matches!(node, Node::Star(_)) {
                    self.free[from].push(to);
                }
            }
            Node::Maybe(inner) => {
                self.free[from].push(to);
                self.build(inner, from, to)?;
            }
            Node::Times(inner, count) => {
                let mut at = from;
                for k in 0..*count {
                    let next = if k + 1 == *count { to } else { self.state()? };
                    self.build(inner, at, next)?;
                    at = next;
                }
                if *count == 0 {
                    self.free[from].push(to);
                }
            }
        }
        Ok(())
    }

    fn closure(&self, states: &mut Vec<bool>) {
        let mut work: Vec<usize> = (0..states.len()).filter(|s| states[*s]).collect();
        while let Some(state) = work.pop() {
            for next in &self.free[state] {
                if !states[*next] {
                    states[*next] = true;
                    work.push(*next);
                }
            }
        }
    }

    /// Whether the whole of `name` is a string of the expression.
    pub fn is_match(&self, name: &[u8]) -> bool {
        let mut states = vec![false; self.free.len()];
        states[0] = true;
        self.closure(&mut states);
        for b in name {
            let mut next = vec![false; self.free.len()];
            for (state, _) in states.iter().enumerate().filter(|(_, on)| **on) {
                for (set, to) in &self.steps[state] {
                    if set.has(*b) {
                        next[*to] = true;
                    }
                }
            }
            self.closure(&mut next);
            states = next;
        }
        states[1]
    }

    /// Whether some string is a string of both expressions: a search of
    /// the pairs of states that a common string can reach.
    pub fn intersects(&self, other: &Regex) -> bool {
        let width = other.free.len();
        let mut seen = vec![false; self.free.len() * width];
        let mut work = vec![(0usize, 0usize)];
        seen[0] = true;
        while let Some((a, b)) = work.pop() {
            if a == 1 && b == 1 {
                return true;
            }
            let mut next: Vec<(usize, usize)> = Vec::new();
            next.extend(self.free[a].iter().map(|to| (*to, b)));
            next.extend(other.free[b].iter().map(|to| (a, *to)));
            for (set, to) in &self.steps[a] {
                next.extend(other.steps[b].iter().filter(|(theirs, _)| set.meets(theirs)).map(|(_, there)| (*to, *there)));
            }
            for (x, y) in next {
                if !seen[x * width + y] {
                    seen[x * width + y] = true;
                    work.push((x, y));
                }
            }
        }
        false
    }
}
