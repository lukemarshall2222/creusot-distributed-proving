//! Lemma terms (R3.3, R7.10): the vocabulary-independent Lemma grammar,
//! its canonical printer, and the reading of a term against a
//! Canonical_Vocabulary and the theory symbols of an SMT-LIB logic. The
//! grammar is `docs/formats/lemma-term.abnf`.
//!
//! A Lemma text is read in two steps. `parse` reads it as a term of SMT-LIB
//! 2.6 in which every symbol is an identifier; it needs no vocabulary, so
//! every receiver can do it (R3.2 criterion 6). `read` then says, for one
//! target, which symbols the term has and which of them are theory
//! symbols, whether it has binders, annotations or free variables, and
//! what its sort is. The Admission_Checker decides from that
//! (`dp_core::admission`).
//!
//! Nothing of soundness rests on this module: the Certificate_Checker reads
//! every imported Lemma again in the target's context (R5.3). A term that
//! the sort check does not know how to sort (a bit-vector, string or
//! floating-point operation, `match`, `lambda`) has no sort here and is
//! not admitted, which costs a Lemma and nothing else.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

/// The exchanged format, as the format registry names it.
pub const FORMAT: &str = "lemma-term";

/// The deepest nesting of parentheses that is read.
pub const MAX_DEPTH: usize = 256;

/// An input that is no Lemma term (R7.10 criterion 2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// The offset of the first byte that is not read.
    pub offset: usize,
    pub what: &'static str,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{FORMAT}: {} at byte {}", self.what, self.offset)
    }
}

impl std::error::Error for Error {}

/// What is said of a text over the size limit. It is said before anything
/// of the text is read (R3.3 criterion 6, R7.10 criterion 5).
pub const TOO_LONG: &str = "the text is over the size limit";

// ---- Tokens ----------------------------------------------------------------------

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
    b.is_ascii_alphanumeric()
        || matches!(b, b'~' | b'!' | b'@' | b'$' | b'%' | b'^' | b'&' | b'*' | b'_' | b'-' | b'+' | b'=' | b'<' | b'>' | b'.' | b'?' | b'/')
}

fn numeral(text: &[u8]) -> bool {
    !text.is_empty() && text.iter().all(u8::is_ascii_digit) && (text.len() == 1 || text[0] != b'0')
}

fn printable(b: u8) -> bool {
    (0x20..=0x7e).contains(&b)
}

/// The kind of a token, if the bytes are one. A token is of printable
/// ASCII characters.
pub fn token(text: &[u8]) -> Option<Token> {
    let first = *text.first()?;
    if !text.iter().all(|b| printable(*b)) {
        return None;
    }
    match first {
        b'"' => {
            if text.len() < 2 || text[text.len() - 1] != b'"' {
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
            if text.len() < 2 || text[text.len() - 1] != b'|' {
                return None;
            }
            let inner = &text[1..text.len() - 1];
            (!inner.iter().any(|b| *b == b'|' || *b == b'\\')).then_some(Token::Quoted)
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

/// The words that are no identifier in a term.
pub const RESERVED: &[&str] =
    &["!", "_", "as", "BINARY", "DECIMAL", "exists", "HEXADECIMAL", "forall", "lambda", "let", "match", "NUMERAL", "par", "STRING"];

/// Whether the word is one of `RESERVED`. A comparison with each word and
/// no loop over the list, which the bounded check of the parser
/// (`verification/kani/parsers.rs`) would have to unwind.
pub fn reserved(text: &str) -> bool {
    matches!(
        text,
        "!" | "_" | "as" | "BINARY" | "DECIMAL" | "exists" | "HEXADECIMAL" | "forall" | "lambda" | "let" | "match" | "NUMERAL" | "par" | "STRING"
    )
}

fn is_symbol(text: &str) -> bool {
    matches!(token(text.as_bytes()), Some(Token::Symbol | Token::Quoted)) && !reserved(text)
}

// ---- The tree of tokens ------------------------------------------------------------

/// A token or a list, with the offset at which it starts.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Raw {
    Atom(usize, String),
    List(usize, Vec<Raw>),
}

impl Raw {
    fn offset(&self) -> usize {
        match self {
            Raw::Atom(at, _) | Raw::List(at, _) => *at,
        }
    }
}

fn space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\r' | b'\n')
}

/// The end of the token that starts at `at`.
pub(crate) fn token_end(text: &[u8], at: usize) -> Result<usize, Error> {
    let closing = |quote: u8, doubled: bool| {
        let mut k = at + 1;
        while k < text.len() {
            if text[k] == quote {
                if doubled && text.get(k + 1) == Some(&quote) {
                    k += 2;
                    continue;
                }
                return Ok(k + 1);
            }
            k += 1;
        }
        Err(Error { offset: text.len(), what: "a token that does not end" })
    };
    match text[at] {
        b'"' => closing(b'"', true),
        b'|' => closing(b'|', false),
        _ => {
            let mut k = at;
            while k < text.len() && !space(text[k]) && !matches!(text[k], b'(' | b')' | b'"' | b'|' | b';') {
                k += 1;
            }
            Ok(k)
        }
    }
}

/// Reads one tree of tokens that is the whole text. No recursion: the
/// lists that are open are kept in `open`.
fn read_raw(text: &[u8]) -> Result<Raw, Error> {
    let mut open: Vec<(usize, Vec<Raw>)> = Vec::new();
    let mut at = 0;
    loop {
        if at >= text.len() {
            return Err(Error { offset: at, what: "the text ends before the term does" });
        }
        let b = text[at];
        let done = if space(b) {
            if open.is_empty() {
                return Err(Error { offset: at, what: "white space outside the term" });
            }
            at += 1;
            None
        } else if b == b'(' {
            if open.len() >= MAX_DEPTH {
                return Err(Error { offset: at, what: "parentheses nested too deep" });
            }
            open.push((at, Vec::new()));
            at += 1;
            None
        } else if b == b')' {
            let Some((start, items)) = open.pop() else {
                return Err(Error { offset: at, what: "a closing parenthesis that closes nothing" });
            };
            at += 1;
            Some(Raw::List(start, items))
        } else {
            let end = token_end(text, at)?;
            if end == at || token(&text[at..end]).is_none() {
                return Err(Error { offset: at, what: "no token of SMT-LIB" });
            }
            let Ok(atom) = std::str::from_utf8(&text[at..end]) else {
                return Err(Error { offset: at, what: "no token of SMT-LIB" });
            };
            let atom = Raw::Atom(at, atom.to_string());
            at = end;
            Some(atom)
        };
        if let Some(value) = done {
            match open.last_mut() {
                Some((_, items)) => items.push(value),
                None => {
                    if at != text.len() {
                        return Err(Error { offset: at, what: "bytes after the end of the term" });
                    }
                    return Ok(value);
                }
            }
        }
    }
}

// ---- Terms -------------------------------------------------------------------------

/// A sort: an identifier, or an identifier with arguments.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sort {
    pub name: String,
    /// The indices of an indexed identifier, `(_ name index…)`.
    pub indices: Vec<String>,
    pub arguments: Vec<Sort>,
}

impl Sort {
    pub fn simple(name: &str) -> Sort {
        Sort { name: name.to_string(), indices: Vec::new(), arguments: Vec::new() }
    }

    pub fn of(name: &str, arguments: Vec<Sort>) -> Sort {
        Sort { name: name.to_string(), indices: Vec::new(), arguments }
    }
}

/// A qualified identifier: `name`, `(_ name index…)`, or one of them in
/// `(as … sort)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identifier {
    pub name: String,
    pub indices: Vec<String>,
    pub sort: Option<Sort>,
}

impl Identifier {
    pub fn simple(name: &str) -> Identifier {
        Identifier { name: name.to_string(), indices: Vec::new(), sort: None }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binder {
    Forall,
    Exists,
    Lambda,
}

impl Binder {
    fn word(self) -> &'static str {
        match self {
            Binder::Forall => "forall",
            Binder::Exists => "exists",
            Binder::Lambda => "lambda",
        }
    }
}

/// The value of an attribute: a token, or a list of values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Atom(String),
    List(Vec<Value>),
}

/// A term of the vocabulary-independent Lemma grammar.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// A numeral, decimal, hexadecimal, binary or string literal.
    Literal(String),
    /// An identifier with its arguments; a constant or a variable when it
    /// has none.
    Apply(Identifier, Vec<Term>),
    Let(Vec<(String, Term)>, Box<Term>),
    Quantified(Binder, Vec<(String, Sort)>, Box<Term>),
    /// `(match t ((pattern t)…))`: a pattern is a symbol with its
    /// variables.
    Match(Box<Term>, Vec<(Vec<String>, Term)>),
    /// `(! t :keyword value…)`.
    Annotated(Box<Term>, Vec<(String, Option<Value>)>),
}

fn fail<T>(raw: &Raw, what: &'static str) -> Result<T, Error> {
    Err(Error { offset: raw.offset(), what })
}

fn symbol_of(raw: &Raw) -> Result<String, Error> {
    match raw {
        Raw::Atom(_, a) if is_symbol(a) => Ok(a.clone()),
        _ => fail(raw, "a symbol is expected"),
    }
}

/// An index of an indexed identifier: a numeral or a symbol.
fn index_of(raw: &Raw) -> Result<String, Error> {
    match raw {
        Raw::Atom(_, a) if is_symbol(a) || token(a.as_bytes()) == Some(Token::Numeral) => Ok(a.clone()),
        _ => fail(raw, "an index is expected"),
    }
}

/// `name` or `(_ name index…)`.
fn plain_identifier(raw: &Raw) -> Result<(String, Vec<String>), Error> {
    match raw {
        Raw::Atom(..) => Ok((symbol_of(raw)?, Vec::new())),
        Raw::List(_, items) => match items.as_slice() {
            [Raw::Atom(_, head), name, indices @ ..] if head == "_" && !indices.is_empty() => {
                Ok((symbol_of(name)?, indices.iter().map(index_of).collect::<Result<_, _>>()?))
            }
            _ => fail(raw, "an identifier is expected"),
        },
    }
}

fn sort_of(raw: &Raw) -> Result<Sort, Error> {
    if let Raw::List(_, items) = raw {
        let indexed = matches!(items.first(), Some(Raw::Atom(_, head)) if head == "_");
        if !indexed {
            let [head, arguments @ ..] = items.as_slice() else { return fail(raw, "a sort is expected") };
            if arguments.is_empty() {
                return fail(raw, "a sort is expected");
            }
            let (name, indices) = plain_identifier(head)?;
            return Ok(Sort { name, indices, arguments: arguments.iter().map(sort_of).collect::<Result<_, _>>()? });
        }
    }
    let (name, indices) = plain_identifier(raw)?;
    Ok(Sort { name, indices, arguments: Vec::new() })
}

/// A qualified identifier, if the tree is one.
fn identifier_of(raw: &Raw) -> Result<Identifier, Error> {
    if let Raw::List(_, items) = raw {
        if let [Raw::Atom(_, head), inner, sort] = items.as_slice() {
            if head == "as" {
                let (name, indices) = plain_identifier(inner)?;
                return Ok(Identifier { name, indices, sort: Some(sort_of(sort)?) });
            }
        }
    }
    let (name, indices) = plain_identifier(raw)?;
    Ok(Identifier { name, indices, sort: None })
}

fn list_of(raw: &Raw) -> Result<&[Raw], Error> {
    match raw {
        Raw::List(_, items) if !items.is_empty() => Ok(items),
        _ => fail(raw, "a list that is not empty is expected"),
    }
}

fn value_of(raw: &Raw) -> Value {
    match raw {
        Raw::Atom(_, a) => Value::Atom(a.clone()),
        Raw::List(_, items) => Value::List(items.iter().map(value_of).collect()),
    }
}

fn keyword(raw: &Raw) -> bool {
    matches!(raw, Raw::Atom(_, a) if token(a.as_bytes()) == Some(Token::Keyword))
}

fn term_of(raw: &Raw) -> Result<Term, Error> {
    let items = match raw {
        Raw::Atom(_, a) => {
            return match token(a.as_bytes()) {
                Some(Token::Numeral | Token::Decimal | Token::Hexadecimal | Token::Binary | Token::String) => {
                    Ok(Term::Literal(a.clone()))
                }
                Some(Token::Symbol | Token::Quoted) if is_symbol(a) => Ok(Term::Apply(Identifier::simple(a), Vec::new())),
                _ => fail(raw, "a term is expected"),
            };
        }
        Raw::List(_, items) => items,
    };
    let Some(head) = items.first() else { return fail(raw, "a term is expected") };
    let word = match head {
        Raw::Atom(_, a) => a.as_str(),
        Raw::List(..) => "",
    };
    match (word, &items[1..]) {
        ("let", [bindings, body]) => {
            let mut bound = Vec::new();
            for binding in list_of(bindings)? {
                let Raw::List(_, pair) = binding else { return fail(binding, "a binding is expected") };
                let [name, value] = pair.as_slice() else { return fail(binding, "a binding is expected") };
                bound.push((symbol_of(name)?, term_of(value)?));
            }
            Ok(Term::Let(bound, Box::new(term_of(body)?)))
        }
        ("forall" | "exists" | "lambda", [variables, body]) => {
            let binder = match word {
                "forall" => Binder::Forall,
                "exists" => Binder::Exists,
                _ => Binder::Lambda,
            };
            let mut bound = Vec::new();
            for variable in list_of(variables)? {
                let Raw::List(_, pair) = variable else { return fail(variable, "a sorted variable is expected") };
                let [name, sort] = pair.as_slice() else { return fail(variable, "a sorted variable is expected") };
                bound.push((symbol_of(name)?, sort_of(sort)?));
            }
            Ok(Term::Quantified(binder, bound, Box::new(term_of(body)?)))
        }
        ("match", [scrutinee, cases]) => {
            let mut read = Vec::new();
            for case in list_of(cases)? {
                let Raw::List(_, pair) = case else { return fail(case, "a match case is expected") };
                let [pattern, body] = pair.as_slice() else { return fail(case, "a match case is expected") };
                let pattern = match pattern {
                    Raw::Atom(..) => vec![symbol_of(pattern)?],
                    Raw::List(_, symbols) if symbols.len() >= 2 => symbols.iter().map(symbol_of).collect::<Result<_, _>>()?,
                    Raw::List(..) => return fail(pattern, "a pattern is expected"),
                };
                read.push((pattern, term_of(body)?));
            }
            Ok(Term::Match(Box::new(term_of(scrutinee)?), read))
        }
        ("!", [inner, attributes @ ..]) if !attributes.is_empty() => {
            let mut read = Vec::new();
            let mut k = 0;
            while k < attributes.len() {
                let Raw::Atom(_, name) = &attributes[k] else { return fail(&attributes[k], "a keyword is expected") };
                if !keyword(&attributes[k]) {
                    return fail(&attributes[k], "a keyword is expected");
                }
                k += 1;
                let value = match attributes.get(k) {
                    Some(next) if !keyword(next) => {
                        k += 1;
                        Some(value_of(next))
                    }
                    _ => None,
                };
                read.push((name.clone(), value));
            }
            Ok(Term::Annotated(Box::new(term_of(inner)?), read))
        }
        ("let" | "forall" | "exists" | "lambda" | "match" | "!" | "par" | "NUMERAL" | "DECIMAL" | "STRING" | "BINARY" | "HEXADECIMAL", _) => {
            fail(raw, "a reserved word in the wrong form")
        }
        ("_" | "as", _) => {
            // An identifier without arguments.
            Ok(Term::Apply(identifier_of(raw)?, Vec::new()))
        }
        (_, arguments) => {
            if arguments.is_empty() {
                return fail(raw, "an application without arguments");
            }
            let function = identifier_of(head)?;
            Ok(Term::Apply(function, arguments.iter().map(term_of).collect::<Result<_, _>>()?))
        }
    }
}

/// Reads a Lemma text under the vocabulary-independent Lemma grammar. A
/// text of more than `limit` bytes is refused before anything of it is
/// read.
pub fn parse(text: &[u8], limit: usize) -> Result<Term, Error> {
    if text.len() > limit {
        return Err(Error { offset: limit, what: TOO_LONG });
    }
    term_of(&read_raw(text)?)
}

fn print_sort(sort: &Sort, out: &mut String) {
    let plain = |out: &mut String| {
        if sort.indices.is_empty() {
            out.push_str(&sort.name);
        } else {
            out.push_str("(_ ");
            out.push_str(&sort.name);
            for index in &sort.indices {
                out.push(' ');
                out.push_str(index);
            }
            out.push(')');
        }
    };
    if sort.arguments.is_empty() {
        plain(out);
    } else {
        out.push('(');
        plain(out);
        for argument in &sort.arguments {
            out.push(' ');
            print_sort(argument, out);
        }
        out.push(')');
    }
}

fn print_identifier(identifier: &Identifier, out: &mut String) {
    if identifier.sort.is_some() {
        out.push_str("(as ");
    }
    if identifier.indices.is_empty() {
        out.push_str(&identifier.name);
    } else {
        out.push_str("(_ ");
        out.push_str(&identifier.name);
        for index in &identifier.indices {
            out.push(' ');
            out.push_str(index);
        }
        out.push(')');
    }
    if let Some(sort) = &identifier.sort {
        out.push(' ');
        print_sort(sort, out);
        out.push(')');
    }
}

fn print_value(value: &Value, out: &mut String) {
    match value {
        Value::Atom(a) => out.push_str(a),
        Value::List(items) => {
            out.push('(');
            for (k, item) in items.iter().enumerate() {
                if k > 0 {
                    out.push(' ');
                }
                print_value(item, out);
            }
            out.push(')');
        }
    }
}

fn print_into(term: &Term, out: &mut String) {
    match term {
        Term::Literal(text) => out.push_str(text),
        Term::Apply(function, arguments) => {
            if arguments.is_empty() {
                print_identifier(function, out);
            } else {
                out.push('(');
                print_identifier(function, out);
                for argument in arguments {
                    out.push(' ');
                    print_into(argument, out);
                }
                out.push(')');
            }
        }
        Term::Let(bindings, body) => {
            out.push_str("(let (");
            for (k, (name, value)) in bindings.iter().enumerate() {
                if k > 0 {
                    out.push(' ');
                }
                out.push('(');
                out.push_str(name);
                out.push(' ');
                print_into(value, out);
                out.push(')');
            }
            out.push_str(") ");
            print_into(body, out);
            out.push(')');
        }
        Term::Quantified(binder, variables, body) => {
            out.push('(');
            out.push_str(binder.word());
            out.push_str(" (");
            for (k, (name, sort)) in variables.iter().enumerate() {
                if k > 0 {
                    out.push(' ');
                }
                out.push('(');
                out.push_str(name);
                out.push(' ');
                print_sort(sort, out);
                out.push(')');
            }
            out.push_str(") ");
            print_into(body, out);
            out.push(')');
        }
        Term::Match(scrutinee, cases) => {
            out.push_str("(match ");
            print_into(scrutinee, out);
            out.push_str(" (");
            for (k, (pattern, body)) in cases.iter().enumerate() {
                if k > 0 {
                    out.push(' ');
                }
                out.push('(');
                if pattern.len() == 1 {
                    out.push_str(&pattern[0]);
                } else {
                    out.push('(');
                    out.push_str(&pattern.join(" "));
                    out.push(')');
                }
                out.push(' ');
                print_into(body, out);
                out.push(')');
            }
            out.push_str("))");
        }
        Term::Annotated(inner, attributes) => {
            out.push_str("(! ");
            print_into(inner, out);
            for (name, value) in attributes {
                out.push(' ');
                out.push_str(name);
                if let Some(value) = value {
                    out.push(' ');
                    print_value(value, out);
                }
            }
            out.push(')');
        }
    }
}

impl Term {
    /// The canonical text: one space between two items of a list, and no
    /// other white space.
    pub fn print(&self) -> String {
        let mut out = String::new();
        print_into(self, &mut out);
        out
    }

    /// Whether the value is one that `parse` gives: every name is a symbol,
    /// every literal a literal, every list that the grammar wants not
    /// empty is not empty, and the nesting is within the limit. The
    /// generators of the tests make values of this kind only.
    pub fn well_formed(&self) -> bool {
        parse(self.print().as_bytes(), usize::MAX).as_ref() == Ok(self)
    }
}

// ---- Theories ----------------------------------------------------------------------

/// The theories of an SMT-LIB logic, beyond Core.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Theories {
    pub ints: bool,
    pub reals: bool,
    pub arrays: bool,
    pub bit_vectors: bool,
    pub strings: bool,
    pub floats: bool,
    pub datatypes: bool,
    /// The sorts of the pinned solvers beyond SMT-LIB 2.6, in the logic
    /// `ALL` only.
    pub extensions: bool,
}

/// The theories that the name of a logic stands for (SMT-LIB 2.6, the
/// logic names of the standard; `ALL`, and `ALL_SUPPORTED` of older cvc5,
/// for all). A name that is none of them has only Core.
pub fn theories(logic: &str) -> Theories {
    if matches!(logic, "ALL" | "ALL_SUPPORTED" | "HO_ALL") {
        return Theories {
            ints: true,
            reals: true,
            arrays: true,
            bit_vectors: true,
            strings: true,
            floats: true,
            datatypes: true,
            extensions: true,
        };
    }
    let name = logic.strip_prefix("QF_").unwrap_or(logic);
    let both = name.contains("IRA");
    Theories {
        ints: both || name.contains("IA") || name.contains("IDL"),
        reals: both || name.contains("RA") || name.contains("RDL"),
        arrays: name.starts_with('A'),
        bit_vectors: name.contains("BV"),
        strings: name.contains('S'),
        floats: name.contains("FP"),
        datatypes: name.contains("DT"),
        extensions: false,
    }
}

const CORE: &[&str] = &["true", "false", "not", "=>", "and", "or", "xor", "=", "distinct", "ite"];
const INTS: &[&str] = &["+", "-", "*", "div", "mod", "abs", "<=", "<", ">=", ">", "divisible"];
const REALS: &[&str] = &["+", "-", "*", "/", "<=", "<", ">=", ">"];
const REALS_INTS: &[&str] = &["to_real", "to_int", "is_int"];
const ARRAYS: &[&str] = &["select", "store", "const"];
const BIT_VECTORS: &[&str] = &[
    "concat", "extract", "bvnot", "bvneg", "bvand", "bvor", "bvadd", "bvmul", "bvudiv", "bvurem", "bvshl", "bvlshr",
    "bvult", "bvnand", "bvnor", "bvxor", "bvxnor", "bvcomp", "bvsub", "bvsdiv", "bvsrem", "bvsmod", "bvashr",
    "repeat", "zero_extend", "sign_extend", "rotate_left", "rotate_right", "bvule", "bvugt", "bvuge", "bvslt",
    "bvsle", "bvsgt", "bvsge", "bv2nat", "int2bv", "bv2int", "int_to_bv", "ubv_to_int", "sbv_to_int",
];
const STRINGS: &[&str] = &[
    "str.++", "str.len", "str.<", "str.<=", "str.at", "str.substr", "str.prefixof", "str.suffixof", "str.contains",
    "str.indexof", "str.replace", "str.replace_all", "str.replace_re", "str.replace_re_all", "str.is_digit",
    "str.to_code", "str.from_code", "str.to_int", "str.from_int", "str.in_re", "str.to_re", "re.none", "re.all",
    "re.allchar", "re.++", "re.union", "re.inter", "re.*", "re.comp", "re.diff", "re.+", "re.opt", "re.range",
    "re.^", "re.loop", "char",
];
const FLOATS: &[&str] = &[
    "fp", "fp.abs", "fp.neg", "fp.add", "fp.sub", "fp.mul", "fp.div", "fp.fma", "fp.sqrt", "fp.rem",
    "fp.roundToIntegral", "fp.min", "fp.max", "fp.leq", "fp.lt", "fp.geq", "fp.gt", "fp.eq", "fp.isNormal",
    "fp.isSubnormal", "fp.isZero", "fp.isInfinite", "fp.isNaN", "fp.isNegative", "fp.isPositive", "fp.to_real",
    "to_fp", "to_fp_unsigned", "fp.to_ubv", "fp.to_sbv", "+oo", "-oo", "+zero", "-zero", "NaN", "roundNearestTiesToEven",
    "RNE", "roundNearestTiesToAway", "RNA", "roundTowardPositive", "RTP", "roundTowardNegative", "RTN",
    "roundTowardZero", "RTZ",
];
const DATATYPES: &[&str] = &["is"];
const FLOAT_SORTS: &[&str] = &["RoundingMode", "FloatingPoint", "Float16", "Float32", "Float64", "Float128"];
const EXTENSION_SORTS: &[&str] = &["Seq", "Set", "Bag", "Tuple", "->"];

impl Theories {
    fn bit_vector_constant(text: &str) -> bool {
        text.strip_prefix("bv").is_some_and(|digits| !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
    }

    /// Whether the name is a function symbol of the theories.
    pub fn function(&self, name: &str) -> bool {
        CORE.contains(&name)
            || (self.ints && INTS.contains(&name))
            || (self.reals && REALS.contains(&name))
            || (self.ints && self.reals && REALS_INTS.contains(&name))
            || (self.arrays && ARRAYS.contains(&name))
            || (self.bit_vectors && (BIT_VECTORS.contains(&name) || Theories::bit_vector_constant(name)))
            || (self.strings && STRINGS.contains(&name))
            || (self.floats && FLOATS.contains(&name))
            || (self.datatypes && DATATYPES.contains(&name))
    }

    /// Whether the name is a sort symbol of the theories.
    pub fn sort(&self, name: &str) -> bool {
        name == "Bool"
            || (self.ints && name == "Int")
            || (self.reals && name == "Real")
            || (self.arrays && name == "Array")
            || (self.bit_vectors && name == "BitVec")
            || (self.strings && matches!(name, "String" | "RegLan"))
            || (self.floats && FLOAT_SORTS.contains(&name))
            || (self.extensions && EXTENSION_SORTS.contains(&name))
    }

    /// Every function symbol and every sort symbol of all the theories:
    /// what `ALL` has.
    pub fn all_words() -> impl Iterator<Item = &'static str> {
        [CORE, INTS, REALS, REALS_INTS, ARRAYS, BIT_VECTORS, STRINGS, FLOATS, DATATYPES, FLOAT_SORTS, EXTENSION_SORTS]
            .into_iter()
            .flatten()
            .copied()
            .chain(["Bool", "Int", "Real", "Array", "BitVec", "String", "RegLan"])
    }
}

// ---- The vocabulary ----------------------------------------------------------------

/// The sort signature of a declared function: its arguments and its
/// result, over the sort parameters of its datatype if it is a
/// constructor or a selector of a parametric one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scheme {
    pub parameters: Vec<String>,
    pub arguments: Vec<Sort>,
    pub result: Sort,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SortDeclaration {
    /// `declare-sort`, or a datatype: the arity.
    Declared(usize),
    /// `define-sort`: the parameters and what the sort stands for.
    Defined(Vec<String>, Sort),
}

/// A Canonical_Vocabulary with the sort signature of each symbol: the
/// declared sorts, functions and constants of a Printed_Goal.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Vocabulary {
    sorts: BTreeMap<String, SortDeclaration>,
    functions: BTreeMap<String, Scheme>,
    constructors: BTreeSet<String>,
}

impl Vocabulary {
    pub fn new() -> Vocabulary {
        Vocabulary::default()
    }

    pub fn declare_sort(&mut self, name: &str, arity: usize) {
        self.sorts.insert(name.to_string(), SortDeclaration::Declared(arity));
    }

    pub fn define_sort(&mut self, name: &str, parameters: Vec<String>, body: Sort) {
        self.sorts.insert(name.to_string(), SortDeclaration::Defined(parameters, body));
    }

    pub fn declare_function(&mut self, name: &str, arguments: Vec<Sort>, result: Sort) {
        self.functions.insert(name.to_string(), Scheme { parameters: Vec::new(), arguments, result });
    }

    /// A constructor of a datatype with its selectors.
    pub fn declare_constructor(&mut self, parameters: &[String], whole: &Sort, name: &str, selectors: &[(String, Sort)]) {
        let arguments = selectors.iter().map(|(_, sort)| sort.clone()).collect();
        self.functions
            .insert(name.to_string(), Scheme { parameters: parameters.to_vec(), arguments, result: whole.clone() });
        self.constructors.insert(name.to_string());
        for (selector, sort) in selectors {
            self.functions.insert(
                selector.clone(),
                Scheme { parameters: parameters.to_vec(), arguments: vec![whole.clone()], result: sort.clone() },
            );
        }
    }

    /// The names of the vocabulary, in order.
    pub fn names(&self) -> impl Iterator<Item = &str> {
        let mut all: BTreeSet<&str> = self.sorts.keys().map(String::as_str).collect();
        all.extend(self.functions.keys().map(String::as_str));
        all.into_iter()
    }

    pub fn has(&self, name: &str) -> bool {
        self.sorts.contains_key(name) || self.functions.contains_key(name)
    }

    /// Whether every symbol of `self` is one of `other` with the same sort
    /// signature (the premise of P3.3.5).
    pub fn within(&self, other: &Vocabulary) -> bool {
        self.sorts.iter().all(|(name, declaration)| other.sorts.get(name) == Some(declaration))
            && self.functions.iter().all(|(name, scheme)| other.functions.get(name) == Some(scheme))
            && self.constructors.iter().all(|name| other.constructors.contains(name))
            && other.constructors.iter().all(|name| !self.functions.contains_key(name) || self.constructors.contains(name))
    }

    /// The vocabulary of a Printed_Goal: what its commands `declare-sort`,
    /// `define-sort`, `declare-fun`, `declare-const`, `define-fun`,
    /// `define-fun-rec`, `define-funs-rec`, `declare-datatypes` and
    /// `declare-datatype` declare. Every other command is passed over, and
    /// so is a comment. The text is the canonical print of the
    /// Canonicalizer, whose names are the Canonical_Vocabulary.
    pub fn of_script(text: &[u8], limit: usize) -> Result<Vocabulary, Error> {
        if text.len() > limit {
            return Err(Error { offset: limit, what: TOO_LONG });
        }
        let mut vocabulary = Vocabulary::new();
        let mut at = 0;
        while at < text.len() {
            if space(text[at]) {
                at += 1;
            } else if text[at] == b';' {
                while at < text.len() && text[at] != b'\n' {
                    at += 1;
                }
            } else {
                let end = command_end(text, at)?;
                let command = read_raw(&text[at..end]).map_err(|e| Error { offset: e.offset + at, what: e.what })?;
                vocabulary.declare(&command).map_err(|e| Error { offset: e.offset + at, what: e.what })?;
                at = end;
            }
        }
        Ok(vocabulary)
    }

    fn function_of(&mut self, name: &Raw, parameters: &Raw, result: &Raw) -> Result<(), Error> {
        let Raw::List(_, parameters) = parameters else { return fail(parameters, "a list of parameters is expected") };
        let mut arguments = Vec::new();
        for parameter in parameters {
            let Raw::List(_, pair) = parameter else { return fail(parameter, "a sorted variable is expected") };
            let [_, sort] = pair.as_slice() else { return fail(parameter, "a sorted variable is expected") };
            arguments.push(sort_of(sort)?);
        }
        self.declare_function(&symbol_of(name)?, arguments, sort_of(result)?);
        Ok(())
    }

    fn datatype_of(&mut self, name: &str, declaration: &Raw) -> Result<(), Error> {
        let Raw::List(_, parts) = declaration else { return fail(declaration, "a datatype is expected") };
        let (parameters, constructors): (Vec<String>, &[Raw]) = match parts.as_slice() {
            [Raw::Atom(_, par), Raw::List(_, parameters), Raw::List(_, constructors)] if par == "par" => {
                (parameters.iter().map(symbol_of).collect::<Result<_, _>>()?, constructors)
            }
            _ => (Vec::new(), parts),
        };
        let whole = Sort::of(name, parameters.iter().map(|p| Sort::simple(p)).collect());
        for constructor in constructors {
            let Raw::List(_, fields) = constructor else { return fail(constructor, "a constructor is expected") };
            let Some((made, selectors)) = fields.split_first() else { return fail(constructor, "a constructor is expected") };
            let mut read = Vec::new();
            for selector in selectors {
                let Raw::List(_, pair) = selector else { return fail(selector, "a selector is expected") };
                let [field, sort] = pair.as_slice() else { return fail(selector, "a selector is expected") };
                read.push((symbol_of(field)?, sort_of(sort)?));
            }
            self.declare_constructor(&parameters, &whole, &symbol_of(made)?, &read);
        }
        Ok(())
    }

    fn declare(&mut self, command: &Raw) -> Result<(), Error> {
        let Raw::List(_, items) = command else { return fail(command, "a command is expected") };
        let Some(Raw::Atom(_, head)) = items.first() else { return fail(command, "a command is expected") };
        match (head.as_str(), &items[1..]) {
            ("declare-sort", [name, Raw::Atom(_, arity)]) => {
                let Ok(arity) = arity.parse::<usize>() else { return fail(command, "an arity is expected") };
                self.declare_sort(&symbol_of(name)?, arity);
            }
            ("define-sort", [name, Raw::List(_, parameters), body]) => {
                let parameters = parameters.iter().map(symbol_of).collect::<Result<_, _>>()?;
                self.define_sort(&symbol_of(name)?, parameters, sort_of(body)?);
            }
            ("declare-fun", [name, Raw::List(_, arguments), result]) => {
                let arguments = arguments.iter().map(sort_of).collect::<Result<_, _>>()?;
                self.declare_function(&symbol_of(name)?, arguments, sort_of(result)?);
            }
            ("declare-const", [name, result]) => self.declare_function(&symbol_of(name)?, Vec::new(), sort_of(result)?),
            ("define-fun" | "define-fun-rec", [name, parameters, result, _]) => self.function_of(name, parameters, result)?,
            ("define-funs-rec", [Raw::List(_, declarations), Raw::List(..)]) => {
                for declaration in declarations {
                    let Raw::List(_, parts) = declaration else { return fail(declaration, "a declaration is expected") };
                    let [name, parameters, result] = parts.as_slice() else {
                        return fail(declaration, "a declaration is expected");
                    };
                    self.function_of(name, parameters, result)?;
                }
            }
            ("declare-datatypes", [Raw::List(_, sorts), Raw::List(_, declarations)]) => {
                if sorts.len() != declarations.len() {
                    return fail(command, "as many datatypes as sorts are expected");
                }
                let mut names = Vec::new();
                for sort in sorts {
                    let Raw::List(_, pair) = sort else { return fail(sort, "a sort declaration is expected") };
                    let [name, Raw::Atom(_, arity)] = pair.as_slice() else {
                        return fail(sort, "a sort declaration is expected");
                    };
                    let Ok(arity) = arity.parse::<usize>() else { return fail(sort, "an arity is expected") };
                    let name = symbol_of(name)?;
                    self.declare_sort(&name, arity);
                    names.push(name);
                }
                for (name, declaration) in names.iter().zip(declarations) {
                    self.datatype_of(name, declaration)?;
                }
            }
            ("declare-datatype", [name, declaration]) => {
                let name = symbol_of(name)?;
                let arity = match declaration {
                    Raw::List(_, parts) => match parts.as_slice() {
                        [Raw::Atom(_, par), Raw::List(_, parameters), _] if par == "par" => parameters.len(),
                        _ => 0,
                    },
                    Raw::Atom(..) => 0,
                };
                self.declare_sort(&name, arity);
                self.datatype_of(&name, declaration)?;
            }
            _ => {}
        }
        Ok(())
    }
}

/// The end of the command that starts with the parenthesis at `at`.
fn command_end(text: &[u8], at: usize) -> Result<usize, Error> {
    if text[at] != b'(' {
        return Err(Error { offset: at, what: "a command is expected" });
    }
    let mut depth = 0usize;
    let mut k = at;
    while k < text.len() {
        match text[k] {
            b'(' => {
                depth += 1;
                k += 1;
            }
            b')' => {
                depth -= 1;
                k += 1;
                if depth == 0 {
                    return Ok(k);
                }
            }
            b'"' | b'|' => k = token_end(text, k)?,
            b';' => return Err(Error { offset: k, what: "a comment inside a command" }),
            _ => k += 1,
        }
    }
    Err(Error { offset: text.len(), what: "the text ends before the command does" })
}

// ---- The reading against a vocabulary -----------------------------------------------

/// What a term is for one target: `dp_core::admission::Reading`, with the
/// names as texts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reading {
    /// Every function, constant and sort symbol that no binder of the term
    /// binds, once, in the order of the text, with whether it is a theory
    /// symbol of the logic.
    pub symbols: Vec<(String, bool)>,
    /// `forall` or `exists`.
    pub quantifier: bool,
    /// `let`, `match` or `lambda`.
    pub binder: bool,
    pub annotation: bool,
    /// An identifier without arguments that nothing binds, the vocabulary
    /// does not declare and the theories do not have: a variable that is
    /// free. It is among the symbols as well.
    pub free_variable: bool,
    /// The sort of the term; `None` if it is not well-sorted, or the sort
    /// check does not know its operations.
    pub sort: Option<Sort>,
}

impl Reading {
    pub fn well_sorted(&self) -> bool {
        self.sort.is_some()
    }

    pub fn boolean(&self) -> bool {
        self.sort.as_ref() == Some(&Sort::simple("Bool"))
    }

    /// The symbols that are neither of the vocabulary nor of the theories.
    pub fn foreign(&self, vocabulary: &Vocabulary) -> Vec<&str> {
        self.symbols.iter().filter(|(name, theory)| !theory && !vocabulary.has(name)).map(|(name, _)| name.as_str()).collect()
    }
}

struct Reader<'a> {
    vocabulary: &'a Vocabulary,
    theories: Theories,
    symbols: Vec<(String, bool)>,
    seen: BTreeSet<String>,
    quantifier: bool,
    binder: bool,
    annotation: bool,
    free_variable: bool,
    /// The bound variables, innermost last, each with its sort if it has
    /// one.
    bound: Vec<(String, Option<Shared>)>,
}

/// How many identifiers the sort of a term or of a part of it has at most:
/// a term with a larger one is read as not well-sorted. A working value;
/// the sorts of the Goals of the corpus have fewer than twenty.
pub const SORT_NODES: usize = 1 << 12;

/// A sort that the reader computed. Its parts are shared with the sorts
/// that it was made of, and a copy of it is a reference: the sort of a
/// variable is not written out again at each of its uses, and the sort of
/// an application of a constructor to two terms of one sort is not twice
/// as large in memory. Found 2026-12-22: with whole copies, a text of 14 KB
/// `(forall ((x S)) (= x … x))` took 400 MB, and nested applications of a
/// constructor of two parameters took time and memory that doubled with
/// each level.
#[derive(Clone, Debug)]
struct Shared(Rc<SharedSort>);

#[derive(Debug)]
struct SharedSort {
    name: String,
    indices: Vec<String>,
    arguments: Vec<Shared>,
    /// The number of identifiers of the sort written out.
    nodes: usize,
}

impl PartialEq for Shared {
    fn eq(&self, other: &Shared) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.nodes == other.0.nodes
                && self.0.name == other.0.name
                && self.0.indices == other.0.indices
                && self.0.arguments == other.0.arguments)
    }
}

impl Shared {
    /// `None` for a sort of more than `SORT_NODES` identifiers.
    fn new(name: &str, indices: &[String], arguments: Vec<Shared>) -> Option<Shared> {
        let nodes = arguments.iter().fold(1usize, |sum, a| sum.saturating_add(a.0.nodes));
        (nodes <= SORT_NODES)
            .then(|| Shared(Rc::new(SharedSort { name: name.to_string(), indices: indices.to_vec(), arguments, nodes })))
    }

    fn simple(name: &str) -> Shared {
        Shared(Rc::new(SharedSort { name: name.to_string(), indices: Vec::new(), arguments: Vec::new(), nodes: 1 }))
    }

    /// The sort written out: at most `SORT_NODES` identifiers.
    fn written(&self) -> Sort {
        Sort {
            name: self.0.name.clone(),
            indices: self.0.indices.clone(),
            arguments: self.0.arguments.iter().map(Shared::written).collect(),
        }
    }
}

fn bool_sort() -> Shared {
    Shared::simple("Bool")
}

fn int_sort() -> Shared {
    Shared::simple("Int")
}

fn real_sort() -> Shared {
    Shared::simple("Real")
}

/// `sort` with its parameters replaced; `None` if that is too large.
fn substitute(sort: &Sort, binding: &BTreeMap<String, Shared>) -> Option<Shared> {
    if sort.arguments.is_empty() && sort.indices.is_empty() {
        if let Some(bound) = binding.get(&sort.name) {
            return Some(bound.clone());
        }
    }
    let arguments = sort.arguments.iter().map(|a| substitute(a, binding)).collect::<Option<Vec<Shared>>>()?;
    Shared::new(&sort.name, &sort.indices, arguments)
}

/// Binds the parameters of `pattern` so that it is `actual`.
fn match_sort(pattern: &Sort, actual: &Shared, parameters: &[String], binding: &mut BTreeMap<String, Shared>) -> bool {
    if pattern.arguments.is_empty() && pattern.indices.is_empty() && parameters.contains(&pattern.name) {
        return match binding.get(&pattern.name) {
            Some(bound) => bound == actual,
            None => {
                binding.insert(pattern.name.clone(), actual.clone());
                true
            }
        };
    }
    pattern.name == actual.0.name
        && pattern.indices == actual.0.indices
        && pattern.arguments.len() == actual.0.arguments.len()
        && pattern.arguments.iter().zip(&actual.0.arguments).all(|(p, a)| match_sort(p, a, parameters, binding))
}

impl Reader<'_> {
    fn symbol(&mut self, name: &str, theory: bool) {
        if self.seen.insert(name.to_string()) {
            self.symbols.push((name.to_string(), theory));
        }
    }

    /// Notes the symbols of a sort and gives the sort with its defined
    /// sorts replaced, if it is a sort of the vocabulary and the theories.
    fn sort(&mut self, sort: &Sort) -> Option<Shared> {
        let declared = self.vocabulary.sorts.get(&sort.name).cloned();
        let theory = declared.is_none() && self.theories.sort(&sort.name);
        self.symbol(&sort.name, theory);
        for index in &sort.indices {
            if token(index.as_bytes()) != Some(Token::Numeral) {
                let known = self.theories.function(index) || self.theories.sort(index);
                self.symbol(index, known && !self.vocabulary.has(index));
            }
        }
        let arguments: Vec<Option<Shared>> = sort.arguments.iter().map(|a| self.sort(a)).collect();
        let arguments: Vec<Shared> = arguments.into_iter().collect::<Option<_>>()?;
        if !sort.indices.is_empty() {
            return None;
        }
        match declared {
            Some(SortDeclaration::Declared(arity)) => (arity == arguments.len()).then(|| Shared::new(&sort.name, &[], arguments)).flatten(),
            Some(SortDeclaration::Defined(parameters, body)) => {
                if parameters.len() != arguments.len() {
                    return None;
                }
                let binding: BTreeMap<String, Shared> = parameters.into_iter().zip(arguments).collect();
                // The body is over sorts that were declared before it.
                substitute(&body, &binding)
            }
            None => match (sort.name.as_str(), arguments.len()) {
                ("Bool", 0) => Some(bool_sort()),
                ("Int", 0) if self.theories.ints => Some(int_sort()),
                ("Real", 0) if self.theories.reals => Some(real_sort()),
                ("Array", 2) if self.theories.arrays => Shared::new("Array", &[], arguments),
                _ => None,
            },
        }
    }

    fn literal(&self, text: &str) -> Option<Shared> {
        match token(text.as_bytes())? {
            Token::Numeral if self.theories.ints => Some(int_sort()),
            Token::Numeral | Token::Decimal if self.theories.reals => Some(real_sort()),
            _ => None,
        }
    }

    /// The sort of an application of a theory function to arguments of
    /// these sorts.
    fn theory_application(&self, name: &str, arguments: &[Shared]) -> Option<Shared> {
        let all = |sort: &Shared| arguments.iter().all(|a| a == sort);
        let arithmetic = || {
            if self.theories.ints && all(&int_sort()) {
                Some(int_sort())
            } else if self.theories.reals && all(&real_sort()) {
                Some(real_sort())
            } else {
                None
            }
        };
        let n = arguments.len();
        match name {
            "true" | "false" if n == 0 => Some(bool_sort()),
            "not" if n == 1 && all(&bool_sort()) => Some(bool_sort()),
            "=>" | "and" | "or" | "xor" if n >= 2 && all(&bool_sort()) => Some(bool_sort()),
            "=" | "distinct" if n >= 2 && all(&arguments[0]) => Some(bool_sort()),
            "ite" if n == 3 && arguments[0] == bool_sort() && arguments[1] == arguments[2] => Some(arguments[1].clone()),
            "+" | "*" if n >= 2 => arithmetic(),
            "-" if n >= 1 => arithmetic(),
            "/" if n >= 2 && self.theories.reals && all(&real_sort()) => Some(real_sort()),
            "div" if n >= 2 && self.theories.ints && all(&int_sort()) => Some(int_sort()),
            "mod" if n == 2 && self.theories.ints && all(&int_sort()) => Some(int_sort()),
            "abs" if n == 1 && self.theories.ints && all(&int_sort()) => Some(int_sort()),
            "<=" | "<" | ">=" | ">" if n >= 2 => arithmetic().map(|_| bool_sort()),
            "to_real" if n == 1 && self.theories.ints && self.theories.reals && all(&int_sort()) => Some(real_sort()),
            "to_int" if n == 1 && self.theories.ints && self.theories.reals && all(&real_sort()) => Some(int_sort()),
            "is_int" if n == 1 && self.theories.ints && self.theories.reals && all(&real_sort()) => Some(bool_sort()),
            "select" if n == 2 && self.theories.arrays => {
                let array = &arguments[0];
                (array.0.name == "Array" && array.0.arguments.len() == 2 && array.0.arguments[0] == arguments[1])
                    .then(|| array.0.arguments[1].clone())
            }
            "store" if n == 3 && self.theories.arrays => {
                let array = &arguments[0];
                (array.0.name == "Array"
                    && array.0.arguments.len() == 2
                    && array.0.arguments[0] == arguments[1]
                    && array.0.arguments[1] == arguments[2])
                    .then(|| array.clone())
            }
            _ => None,
        }
    }

    /// The sort of a declared function at arguments of these sorts, with
    /// the result sort that `(as … sort)` gives, if any.
    fn declared_application(scheme: &Scheme, arguments: &[Shared], result: Option<&Shared>) -> Option<Shared> {
        if scheme.arguments.len() != arguments.len() {
            return None;
        }
        let mut binding = BTreeMap::new();
        for (pattern, actual) in scheme.arguments.iter().zip(arguments) {
            if !match_sort(pattern, actual, &scheme.parameters, &mut binding) {
                return None;
            }
        }
        if let Some(result) = result {
            if !match_sort(&scheme.result, result, &scheme.parameters, &mut binding) {
                return None;
            }
        }
        // A parameter that nothing fixes: the term has no one sort.
        scheme.parameters.iter().all(|p| binding.contains_key(p)).then(|| substitute(&scheme.result, &binding)).flatten()
    }

    fn term(&mut self, term: &Term) -> Option<Shared> {
        match term {
            Term::Literal(text) => self.literal(text),
            Term::Apply(function, arguments) => {
                let ascribed = function.sort.as_ref().map(|s| self.sort(s));
                let sorts: Vec<Option<Shared>> = arguments.iter().map(|a| self.term(a)).collect();
                let name = function.name.as_str();
                // A bound variable hides every symbol of its name.
                if function.indices.is_empty() {
                    if let Some((_, sort)) = self.bound.iter().rev().find(|(bound, _)| bound == name) {
                        return if arguments.is_empty() && ascribed.is_none() { sort.clone() } else { None };
                    }
                }
                for index in &function.indices {
                    if token(index.as_bytes()) != Some(Token::Numeral) {
                        let known = self.theories.function(index) || self.theories.sort(index);
                        self.symbol(index, known && !self.vocabulary.has(index));
                    }
                }
                let declared = self.vocabulary.functions.get(name);
                let theory = declared.is_none() && self.theories.function(name);
                self.symbol(name, theory);
                if declared.is_none() && !theory && arguments.is_empty() && function.indices.is_empty() {
                    self.free_variable = true;
                }
                let sorts: Vec<Shared> = sorts.into_iter().collect::<Option<_>>()?;
                let ascribed = match ascribed {
                    Some(sort) => Some(sort?),
                    None => None,
                };
                if !function.indices.is_empty() {
                    // A tester of a constructor is the one indexed
                    // identifier that the sort check knows.
                    let [constructor] = function.indices.as_slice() else { return None };
                    if name != "is" || !self.theories.datatypes || ascribed.is_some() || sorts.len() != 1 {
                        return None;
                    }
                    if !self.vocabulary.constructors.contains(constructor) {
                        return None;
                    }
                    let scheme = self.vocabulary.functions.get(constructor)?;
                    let mut binding = BTreeMap::new();
                    return match_sort(&scheme.result, &sorts[0], &scheme.parameters, &mut binding).then(bool_sort);
                }
                match declared {
                    Some(scheme) => Reader::declared_application(scheme, &sorts, ascribed.as_ref()),
                    None if theory => {
                        let sort = self.theory_application(name, &sorts)?;
                        match ascribed {
                            Some(wanted) => (wanted == sort).then_some(sort),
                            None => Some(sort),
                        }
                    }
                    None => None,
                }
            }
            Term::Let(bindings, body) => {
                self.binder = true;
                let sorts: Vec<Option<Shared>> = bindings.iter().map(|(_, value)| self.term(value)).collect();
                let before = self.bound.len();
                self.bound.extend(bindings.iter().map(|(name, _)| name.clone()).zip(sorts.iter().cloned()));
                let sort = self.term(body);
                self.bound.truncate(before);
                if sorts.iter().any(Option::is_none) {
                    return None;
                }
                sort
            }
            Term::Quantified(binder, variables, body) => {
                match binder {
                    Binder::Forall | Binder::Exists => self.quantifier = true,
                    Binder::Lambda => self.binder = true,
                }
                let sorts: Vec<Option<Shared>> = variables.iter().map(|(_, sort)| self.sort(sort)).collect();
                let before = self.bound.len();
                self.bound.extend(variables.iter().map(|(name, _)| name.clone()).zip(sorts.iter().cloned()));
                let sort = self.term(body);
                self.bound.truncate(before);
                if sorts.iter().any(Option::is_none) || *binder == Binder::Lambda {
                    return None;
                }
                (sort? == bool_sort()).then(bool_sort)
            }
            Term::Match(scrutinee, cases) => {
                self.binder = true;
                self.term(scrutinee);
                for (pattern, body) in cases {
                    let before = self.bound.len();
                    match pattern.as_slice() {
                        // One symbol: a constructor without arguments if
                        // the vocabulary has it, a variable otherwise.
                        [name] if self.vocabulary.functions.contains_key(name) => self.symbol(name, false),
                        [name] => self.bound.push((name.clone(), None)),
                        [constructor, variables @ ..] => {
                            let theory = !self.vocabulary.has(constructor) && self.theories.function(constructor);
                            self.symbol(constructor, theory);
                            self.bound.extend(variables.iter().map(|v| (v.clone(), None)));
                        }
                        [] => {}
                    }
                    self.term(body);
                    self.bound.truncate(before);
                }
                None
            }
            Term::Annotated(inner, _) => {
                self.annotation = true;
                self.term(inner)
            }
        }
    }
}

/// Reads a term against a vocabulary and the theory symbols of a logic
/// (R3.3 criterion 1).
pub fn read(term: &Term, vocabulary: &Vocabulary, logic: &str) -> Reading {
    let mut reader = Reader {
        vocabulary,
        theories: theories(logic),
        symbols: Vec::new(),
        seen: BTreeSet::new(),
        quantifier: false,
        binder: false,
        annotation: false,
        free_variable: false,
        bound: Vec::new(),
    };
    let sort = reader.term(term).map(|sort| sort.written());
    Reading {
        symbols: reader.symbols,
        quantifier: reader.quantifier,
        binder: reader.binder,
        annotation: reader.annotation,
        free_variable: reader.free_variable,
        sort,
    }
}
