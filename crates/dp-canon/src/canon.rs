//! `canonicalize` (design C8, R4.1): the Canonical_Names of a Printed_Goal.
//!
//! A name is a function of the text of the print, the
//! Partition_Assumptions, the goal path and the two hashes, and of
//! nothing else (criterion 2): no map of this file is iterated in an order
//! that a process or a machine chooses (P4.1.6).

use std::collections::{BTreeMap, BTreeSet};

use dp_formats::{
    hash::{self, Hash},
    sexp::{self, Sexp},
};

use crate::script::{token, Item, Script, Term, Token};

pub const TAG_SYMBOL: &str = "dp/canon/sym/v1";
pub const TAG_HYPOTHESIS: &str = "dp/canon/hyp/v1";
pub const TAG_PARTITION: &str = "dp/canon/part/v1";
pub const TAG_GOAL: &str = "dp/canon/goal/v1";

/// The deepest nesting of a canonical formula, labels replaced.
pub const MAX_DEPTH: usize = 512;

/// The most tokens and lists that the canonical formulas of one
/// Printed_Goal may have together. Replacing label references can make a
/// formula much longer than its text.
pub const MAX_NODES: usize = 1 << 21;

/// The form of the goal marker (AS-24), as `docs/formats/goal-marker.toml`
/// records it.
pub const GOAL_MARKER: &str = include_str!("../../../docs/formats/goal-marker.toml");

/// The five kinds of R4.1 criterion 5.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Kind {
    Sort,
    Function,
    Hypothesis,
    Goal,
    Partition,
}

impl Kind {
    /// The letter of the kind in a Canonical_Name.
    pub fn letter(self) -> char {
        match self {
            Kind::Sort => 's',
            Kind::Function => 'f',
            Kind::Hypothesis => 'h',
            Kind::Goal => 'g',
            Kind::Partition => 'p',
        }
    }

    pub fn of_letter(letter: u8) -> Option<Kind> {
        Some(match letter {
            b's' => Kind::Sort,
            b'f' => Kind::Function,
            b'h' => Kind::Hypothesis,
            b'g' => Kind::Goal,
            b'p' => Kind::Partition,
            _ => return None,
        })
    }
}

/// The hash function of the names: SHA-256, or a weak one in the tests of
/// collision detection (P4.1.11).
pub type Digest = fn(&[u8]) -> [u8; 32];

pub fn sha256(bytes: &[u8]) -> [u8; 32] {
    hash::sha256(bytes).0
}

const BASE32: &[u8; 32] = b"abcdefghijklmnopqrstuvwxyz234567";

/// The 52 base32 characters of a digest (RFC 4648 alphabet in lower case,
/// no padding).
pub fn base32(digest: &[u8; 32]) -> String {
    let mut out = String::with_capacity(52);
    let (mut bits, mut have) = (0u32, 0u32);
    for byte in digest {
        bits = (bits << 8) | u32::from(*byte);
        have += 8;
        while have >= 5 {
            have -= 5;
            out.push(BASE32[((bits >> have) & 31) as usize] as char);
        }
    }
    if have > 0 {
        out.push(BASE32[((bits << (5 - have)) & 31) as usize] as char);
    }
    out
}

/// What is hashed for a name: the tag and the parts as one canonical
/// S-expression.
pub fn preimage(tag: &str, parts: &[&[u8]]) -> Vec<u8> {
    let mut items = vec![Sexp::atom(tag)];
    items.extend(parts.iter().map(Sexp::atom));
    sexp::print(&Sexp::List(items))
}

fn name_of(kind: Kind, digest: &[u8; 32]) -> String {
    format!("dp_{}_{}", kind.letter(), base32(digest))
}

/// The kind of a Canonical_Name, if the text is one
/// (`docs/formats/canonical-name.abnf`).
pub fn canonical_name(text: &str) -> Option<Kind> {
    let bytes = text.as_bytes();
    if bytes.len() != 57 || &bytes[..3] != b"dp_" || bytes[4] != b'_' {
        return None;
    }
    bytes[5..].iter().all(|b| BASE32.contains(b)).then(|| Kind::of_letter(bytes[3])).flatten()
}

/// Whether the text has the form of the name of a bound variable in a
/// canonical formula: `v<depth>_<index>`.
pub fn bound_name(text: &str) -> bool {
    let Some(rest) = text.strip_prefix('v') else { return false };
    let Some((depth, index)) = rest.split_once('_') else { return false };
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    digits(depth) && digits(index)
}

/// What `canonicalize` reads (R4.1 criterion 2).
#[derive(Clone, Copy, Debug)]
pub struct Input<'a> {
    /// The Printed_Goal, as the Driver printed it.
    pub print: &'a [u8],
    /// The Partition_Assumptions of the Job, each a term over the source
    /// names of the print.
    pub partitions: &'a [Vec<u8>],
    /// The why3find goal path.
    pub goal_path: &'a str,
    pub driver_hash: &'a [u8],
    pub pipeline_hash: &'a [u8],
}

impl Input<'_> {
    /// The base Task_Hash of the print (R3.1).
    pub fn task_hash(&self) -> Hash {
        hash::task_hash(self.print, self.driver_hash, self.pipeline_hash)
    }
}

/// A canonicalization failure (R4.1 criterion 10): it names the Task_Hash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonFailure {
    pub task_hash: Hash,
    pub reason: String,
}

impl std::fmt::Display for CanonFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "canonicalization failure for the Task_Hash {}: {}", self.task_hash.to_hex(), self.reason)
    }
}

impl std::error::Error for CanonFailure {}

/// An Assertion or a Partition_Assumption with its name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Named {
    pub name: String,
    pub kind: Kind,
    /// The canonical formula.
    pub formula: String,
}

/// What the Canonicalizer says about a Printed_Goal (design C8, step 9).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonMap {
    pub task_hash: Hash,
    /// The SMT-LIB logic; empty if the print sets none.
    pub logic: String,
    /// The name map: (source name, kind) to Canonical_Name.
    pub names: BTreeMap<(String, Kind), String>,
    /// The name map the other way.
    pub sources: BTreeMap<String, (String, Kind)>,
    /// The Canonical_Vocabulary: each name of a declared symbol with its
    /// sort signature, in Canonical_Names.
    pub vocabulary: BTreeMap<String, String>,
    /// The Assertions in the order of the print.
    pub assertions: Vec<Named>,
    pub partitions: Vec<Named>,
    /// The name of the Negated_Goal_Assertion.
    pub goal: String,
    /// What each name is the hash of (design C8, step 8).
    pub descriptions: BTreeMap<String, Vec<u8>>,
    /// The canonical printed form of the print (P4.1.4).
    pub canonical: String,
}

impl CanonMap {
    /// The assignment as a text: what the Lean reference prints
    /// (P4.1.16).
    pub fn summary(&self) -> String {
        let mut out = format!("logic {}\n", self.logic);
        let mut symbols: Vec<(char, &str, &str)> =
            self.names.iter().map(|((source, kind), name)| (kind.letter(), source.as_str(), name.as_str())).collect();
        symbols.sort();
        for (letter, source, name) in symbols {
            out.push_str(&format!("{letter} {source} {name}\n"));
        }
        for a in self.assertions.iter().chain(&self.partitions) {
            out.push_str(&format!("{} {}\n", a.name, a.formula));
        }
        out.push_str(&format!("goal {}", self.goal));
        out
    }
}

/// A term with its references resolved: a declared symbol, any other
/// token, or a list.
#[derive(Clone, Debug, PartialEq, Eq)]
enum R {
    Sym(usize),
    Tok(String),
    List(Vec<R>),
}

fn tok(text: &str) -> R {
    R::Tok(text.to_string())
}

struct Decl {
    name: String,
    kind: Kind,
    /// Signature and definition: what a description has of the symbol.
    description: R,
    /// The sort signature, for the Canonical_Vocabulary.
    signature: R,
}

struct Label {
    term: R,
    nodes: usize,
    depth: usize,
}

#[derive(Default)]
struct Env {
    /// The bound variables, innermost last, with their names in a
    /// canonical formula.
    terms: Vec<(String, String)>,
    sorts: Vec<(String, String)>,
    /// The number of binders around.
    depth: usize,
}

impl Env {
    fn bound(list: &[(String, String)], name: &str) -> Option<String> {
        list.iter().rev().find(|(source, _)| source == name).map(|(_, canonical)| canonical.clone())
    }
}

#[derive(Default)]
struct Reader {
    decls: Vec<Decl>,
    functions: BTreeMap<String, usize>,
    sorts: BTreeMap<String, usize>,
    labels: BTreeMap<String, Label>,
    nodes: usize,
}

type Fallible<T> = Result<T, String>;

fn symbol(term: &Term) -> Fallible<&str> {
    match term {
        Term::Atom(a) if matches!(token(a.as_bytes()), Some(Token::Symbol | Token::Quoted)) => Ok(a),
        other => Err(format!("`{}` stands where a symbol is expected", shown(other))),
    }
}

fn items(term: &Term) -> Fallible<&[Term]> {
    term.as_list().ok_or_else(|| format!("`{}` stands where a list is expected", shown(term)))
}

/// A term for a message: its start.
fn shown(term: &Term) -> String {
    let text = term.print();
    match text.char_indices().nth(60) {
        Some((at, _)) => format!("{}…", &text[..at]),
        None => text,
    }
}

fn measure(term: &R) -> (usize, usize) {
    match term {
        R::Sym(_) | R::Tok(_) => (1, 0),
        R::List(list) => list.iter().map(measure).fold((1, 1), |(n, d), (m, e)| (n + m, d.max(e + 1))),
    }
}

impl Reader {
    fn count(&mut self, nodes: usize) -> Fallible<()> {
        self.nodes = self.nodes.saturating_add(nodes);
        if self.nodes > MAX_NODES {
            return Err("the canonical formulas are over the size limit".to_string());
        }
        Ok(())
    }

    fn declare(&mut self, name: &str, kind: Kind) -> Fallible<usize> {
        if crate::theory::RESERVED.contains(&name) {
            return Err(format!("the reserved word `{name}` is declared"));
        }
        if kind == Kind::Function && self.labels.contains_key(name) {
            return Err(format!("`{name}` is a label and a declared symbol"));
        }
        let index = self.decls.len();
        let map = if kind == Kind::Sort { &mut self.sorts } else { &mut self.functions };
        if map.insert(name.to_string(), index).is_some() {
            return Err(format!("`{name}` is declared twice"));
        }
        self.decls.push(Decl { name: name.to_string(), kind, description: R::List(Vec::new()), signature: R::List(Vec::new()) });
        Ok(index)
    }

    fn verbatim(&mut self, term: &Term) -> Fallible<R> {
        self.count(1)?;
        Ok(match term {
            Term::Atom(a) => tok(a),
            Term::List(list) => R::List(list.iter().map(|t| self.verbatim(t)).collect::<Fallible<_>>()?),
        })
    }

    fn sort(&mut self, term: &Term, env: &Env, level: usize) -> Fallible<R> {
        self.count(1)?;
        match term {
            Term::Atom(a) => Ok(match (Env::bound(&env.sorts, a), self.sorts.get(a)) {
                (Some(bound), _) => R::Tok(bound),
                (None, Some(index)) => R::Sym(*index),
                (None, None) => tok(a),
            }),
            Term::List(list) => {
                if level >= MAX_DEPTH {
                    return Err("a sort is nested too deeply".to_string());
                }
                if list.first().and_then(Term::as_atom) == Some("_") {
                    return self.verbatim(term);
                }
                Ok(R::List(list.iter().map(|t| self.sort(t, env, level + 1)).collect::<Fallible<_>>()?))
            }
        }
    }

    /// The variables of a binder list `((x S) …)`, with their sorts.
    fn binders(&mut self, list: &Term, env: &Env, level: usize) -> Fallible<(Vec<(String, String)>, R)> {
        let mut bound = Vec::new();
        let mut out = Vec::new();
        for (index, binder) in items(list)?.iter().enumerate() {
            let [variable, sort] = items(binder)? else { return Err(format!("`{}` is no sorted variable", shown(binder))) };
            let name = format!("v{}_{}", env.depth, index);
            out.push(R::List(vec![R::Tok(name.clone()), self.sort(sort, env, level + 2)?]));
            bound.push((symbol(variable)?.to_string(), name));
        }
        self.count(1 + 2 * out.len())?;
        Ok((bound, R::List(out)))
    }

    /// The term under more bound variables.
    fn under(&mut self, body: &Term, bound: Vec<(String, String)>, env: &mut Env, level: usize) -> Fallible<R> {
        let before = env.terms.len();
        env.terms.extend(bound);
        env.depth += 1;
        let out = self.term(body, env, level);
        env.depth -= 1;
        env.terms.truncate(before);
        out
    }

    fn term(&mut self, term: &Term, env: &mut Env, level: usize) -> Fallible<R> {
        let list = match term {
            Term::Atom(a) => {
                if let Some(bound) = Env::bound(&env.terms, a) {
                    self.count(1)?;
                    return Ok(R::Tok(bound));
                }
                if let Some(label) = self.labels.get(a) {
                    // R4.1 criterion 15: the labelled term stands for the reference.
                    if level + label.depth > MAX_DEPTH {
                        return Err("a canonical formula is nested too deeply".to_string());
                    }
                    let (copy, nodes) = (label.term.clone(), label.nodes);
                    self.count(nodes)?;
                    return Ok(copy);
                }
                self.count(1)?;
                return Ok(self.functions.get(a).map_or_else(|| tok(a), |index| R::Sym(*index)));
            }
            Term::List(list) => list,
        };
        if level >= MAX_DEPTH {
            return Err("a canonical formula is nested too deeply".to_string());
        }
        self.count(1)?;
        let level = level + 1;
        match (list.first().and_then(Term::as_atom), list.len()) {
            (Some(quantifier @ ("forall" | "exists" | "lambda")), 3) => {
                let (bound, binders) = self.binders(&list[1], env, level)?;
                Ok(R::List(vec![tok(quantifier), binders, self.under(&list[2], bound, env, level)?]))
            }
            (Some("let"), 3) => {
                let mut bound = Vec::new();
                let mut out = Vec::new();
                for (index, binding) in items(&list[1])?.iter().enumerate() {
                    let [variable, value] = items(binding)? else { return Err(format!("`{}` is no binding", shown(binding))) };
                    let name = format!("v{}_{}", env.depth, index);
                    out.push(R::List(vec![R::Tok(name.clone()), self.term(value, env, level + 2)?]));
                    bound.push((symbol(variable)?.to_string(), name));
                }
                self.count(1 + 2 * out.len())?;
                Ok(R::List(vec![tok("let"), R::List(out), self.under(&list[2], bound, env, level)?]))
            }
            (Some("match"), 3) => {
                let scrutinee = self.term(&list[1], env, level)?;
                let mut cases = Vec::new();
                for case in items(&list[2])? {
                    let [pattern, body] = items(case)? else { return Err(format!("`{}` is no case of a match", shown(case))) };
                    let mut bound = Vec::new();
                    let pattern = match pattern {
                        // A symbol alone is a constructor without
                        // arguments if one is declared, else a variable.
                        Term::Atom(a) => match self.functions.get(symbol(pattern)?) {
                            Some(index) if Env::bound(&env.terms, a).is_none() => R::Sym(*index),
                            _ => {
                                let name = format!("v{}_0", env.depth);
                                bound.push((a.clone(), name.clone()));
                                R::Tok(name)
                            }
                        },
                        Term::List(parts) => {
                            let Some((constructor, variables)) = parts.split_first() else {
                                return Err("a pattern without a constructor".to_string());
                            };
                            let constructor = symbol(constructor)?;
                            let mut out = vec![self.functions.get(constructor).map_or_else(|| tok(constructor), |index| R::Sym(*index))];
                            for (index, variable) in variables.iter().enumerate() {
                                let name = format!("v{}_{}", env.depth, index);
                                bound.push((symbol(variable)?.to_string(), name.clone()));
                                out.push(R::Tok(name));
                            }
                            R::List(out)
                        }
                    };
                    self.count(2 + bound.len())?;
                    cases.push(R::List(vec![pattern, self.under(body, bound, env, level + 2)?]));
                }
                Ok(R::List(vec![tok("match"), scrutinee, R::List(cases)]))
            }
            (Some("!"), n) if n >= 2 => self.annotated(list, env, level),
            (Some("as"), 3) => Ok(R::List(vec![tok("as"), self.term(&list[1], env, level)?, self.sort(&list[2], env, level)?])),
            (Some("_"), 3) if list[1].as_atom() == Some("is") => {
                Ok(R::List(vec![tok("_"), tok("is"), self.term(&list[2], env, level)?]))
            }
            (Some("_"), _) => self.verbatim(term),
            (Some(word @ ("forall" | "exists" | "lambda" | "let" | "match" | "!" | "as")), _) => {
                Err(format!("`{}` is no term with `{word}`", shown(term)))
            }
            _ => Ok(R::List(list.iter().map(|t| self.term(t, env, level)).collect::<Fallible<_>>()?)),
        }
    }

    /// `(! t attributes…)`: the patterns stay, every other attribute goes,
    /// and a `:named` label is remembered for the references to it.
    fn annotated(&mut self, list: &[Term], env: &mut Env, level: usize) -> Fallible<R> {
        let body = self.term(&list[1], env, level)?;
        let mut kept = Vec::new();
        let mut label = None;
        let mut at = 2;
        while at < list.len() {
            let key = match &list[at] {
                Term::Atom(a) if token(a.as_bytes()) == Some(Token::Keyword) => a.as_str(),
                other => return Err(format!("`{}` stands where an attribute is expected", shown(other))),
            };
            let value = list.get(at + 1).filter(|v| !matches!(v, Term::Atom(a) if token(a.as_bytes()) == Some(Token::Keyword)));
            at += if value.is_some() { 2 } else { 1 };
            match (key, value) {
                (":named", Some(name)) => {
                    let name = symbol(name)?;
                    if env.depth > 0 {
                        return Err(format!("the label `{name}` stands under a binder"));
                    }
                    if self.functions.contains_key(name) || self.labels.contains_key(name) || label.is_some() {
                        return Err(format!("the label `{name}` is defined twice or is a declared symbol"));
                    }
                    if crate::theory::RESERVED.contains(&name) {
                        return Err(format!("the reserved word `{name}` is a label"));
                    }
                    label = Some(name.to_string());
                }
                (":named", None) => return Err("a label without a name".to_string()),
                (":pattern", Some(terms)) => {
                    let terms = items(terms)?.iter().map(|t| self.term(t, env, level + 1)).collect::<Fallible<_>>()?;
                    kept.extend([tok(":pattern"), R::List(terms)]);
                }
                (":no-pattern", Some(term)) => kept.extend([tok(":no-pattern"), self.term(term, env, level)?]),
                (":pattern" | ":no-pattern", None) => return Err("a pattern attribute without a value".to_string()),
                _ => {}
            }
        }
        if let Some(name) = label {
            let (nodes, depth) = measure(&body);
            self.labels.insert(name, Label { term: body.clone(), nodes, depth });
        }
        if kept.is_empty() {
            return Ok(body);
        }
        self.count(1 + kept.len())?;
        let mut out = vec![tok("!"), body];
        out.extend(kept);
        Ok(R::List(out))
    }

    /// The parameters `((x S) …)` and the result sort of a definition,
    /// and its body under them.
    fn definition(&mut self, parameters: &Term, result: &Term, body: &Term) -> Fallible<(R, R, R)> {
        let mut env = Env::default();
        let (bound, binders) = self.binders(parameters, &env, 1)?;
        let result = self.sort(result, &env, 1)?;
        let body = self.under(body, bound, &mut env, 1)?;
        Ok((binders, result, body))
    }

    fn define(&mut self, index: usize, binders: R, result: R, body: R) {
        let sorts = match &binders {
            R::List(list) => R::List(list.iter().filter_map(|b| if let R::List(pair) = b { pair.get(1).cloned() } else { None }).collect()),
            _ => R::List(Vec::new()),
        };
        self.decls[index].signature = R::List(vec![sorts, result.clone()]);
        self.decls[index].description = R::List(vec![tok("define-fun"), binders, result, body]);
    }

    /// One datatype declaration `(par (A…) (constructors…))` or
    /// `(constructors…)` of the sort `index` with `arity` parameters.
    fn datatype(&mut self, index: usize, arity: usize, declaration: &Term) -> Fallible<R> {
        let parts = items(declaration)?;
        let (parameters, constructors) = match parts {
            [Term::Atom(par), parameters, constructors] if par == "par" => (items(parameters)?, items(constructors)?),
            _ => (&[][..], parts),
        };
        if parameters.len() != arity {
            return Err(format!("the datatype `{}` has {arity} parameters and binds {}", self.decls[index].name, parameters.len()));
        }
        let mut env = Env::default();
        let mut names = Vec::new();
        for (k, parameter) in parameters.iter().enumerate() {
            let name = format!("v0_{k}");
            env.sorts.push((symbol(parameter)?.to_string(), name.clone()));
            names.push(R::Tok(name));
        }
        // The sort that a constructor returns.
        let whole = if names.is_empty() {
            R::Sym(index)
        } else {
            R::List(std::iter::once(R::Sym(index)).chain(names.iter().cloned()).collect())
        };
        let names = R::List(names);
        let mut out = Vec::new();
        for constructor in constructors {
            let Some((name, selectors)) = items(constructor)?.split_first() else {
                return Err("a constructor without a name".to_string());
            };
            let made = self.declare(symbol(name)?, Kind::Function)?;
            let mut fields = vec![R::Sym(made)];
            let mut sorts = Vec::new();
            for selector in selectors {
                let [name, sort] = items(selector)? else { return Err(format!("`{}` is no selector", shown(selector))) };
                let field = self.declare(symbol(name)?, Kind::Function)?;
                let sort = self.sort(sort, &env, 3)?;
                self.decls[field].signature = R::List(vec![names.clone(), R::List(vec![whole.clone()]), sort.clone()]);
                self.decls[field].description = R::List(vec![tok("selector"), R::Sym(index)]);
                sorts.push(sort.clone());
                fields.push(R::List(vec![R::Sym(field), sort]));
            }
            self.count(3 * fields.len() + 8)?;
            self.decls[made].signature = R::List(vec![names.clone(), R::List(sorts), whole.clone()]);
            self.decls[made].description = R::List(vec![tok("constructor"), R::Sym(index)]);
            out.push(R::List(fields));
        }
        let constructors = R::List(out);
        self.decls[index].signature = tok(&arity.to_string());
        self.decls[index].description = R::List(vec![tok("datatype"), names.clone(), constructors.clone()]);
        Ok(if arity == 0 { constructors } else { R::List(vec![tok("par"), names, constructors]) })
    }

    /// One command: its canonical form, and the Assertion if it is one.
    fn command(&mut self, command: &Term, logic: &mut Option<String>) -> Fallible<(R, Option<R>)> {
        let list = items(command)?;
        let Some(head) = list.first().and_then(Term::as_atom) else { return Err("a command without a name".to_string()) };
        self.count(4)?;
        let plain = |out: R| Ok((out, None));
        match (head, &list[1..]) {
            ("set-logic", [name]) => {
                if logic.replace(symbol(name)?.to_string()).is_some() {
                    return Err("the logic is set twice".to_string());
                }
                plain(self.verbatim(command)?)
            }
            (
                "set-info" | "set-option" | "check-sat" | "get-info" | "get-model" | "get-proof" | "get-unsat-core"
                | "get-assignment" | "get-option" | "exit" | "echo",
                _,
            ) => plain(self.verbatim(command)?),
            ("declare-sort", [name, arity]) => {
                let Some(Token::Numeral) = arity.as_atom().and_then(|a| token(a.as_bytes())) else {
                    return Err(format!("`{}` is no arity", shown(arity)));
                };
                let arity = tok(arity.as_atom().unwrap_or_default());
                let index = self.declare(symbol(name)?, Kind::Sort)?;
                self.decls[index].signature = arity.clone();
                self.decls[index].description = R::List(vec![tok("declare-sort"), arity.clone()]);
                plain(R::List(vec![tok(head), R::Sym(index), arity]))
            }
            ("define-sort", [name, parameters, body]) => {
                let mut env = Env::default();
                let mut names = Vec::new();
                for (k, parameter) in items(parameters)?.iter().enumerate() {
                    let name = format!("v0_{k}");
                    env.sorts.push((symbol(parameter)?.to_string(), name.clone()));
                    names.push(R::Tok(name));
                }
                self.count(names.len())?;
                let body = self.sort(body, &env, 1)?;
                let index = self.declare(symbol(name)?, Kind::Sort)?;
                self.decls[index].signature = tok(&names.len().to_string());
                self.decls[index].description = R::List(vec![tok("define-sort"), R::List(names.clone()), body.clone()]);
                plain(R::List(vec![tok(head), R::Sym(index), R::List(names), body]))
            }
            ("declare-fun", [name, arguments, result]) => {
                let env = Env::default();
                let arguments = R::List(items(arguments)?.iter().map(|s| self.sort(s, &env, 2)).collect::<Fallible<_>>()?);
                let result = self.sort(result, &env, 1)?;
                let index = self.declare(symbol(name)?, Kind::Function)?;
                self.decls[index].signature = R::List(vec![arguments.clone(), result.clone()]);
                self.decls[index].description = R::List(vec![tok("declare-fun"), arguments.clone(), result.clone()]);
                plain(R::List(vec![tok(head), R::Sym(index), arguments, result]))
            }
            ("declare-const", [name, result]) => {
                let result = self.sort(result, &Env::default(), 1)?;
                let index = self.declare(symbol(name)?, Kind::Function)?;
                // A constant is a function without arguments.
                self.decls[index].signature = R::List(vec![R::List(Vec::new()), result.clone()]);
                self.decls[index].description = R::List(vec![tok("declare-fun"), R::List(Vec::new()), result.clone()]);
                plain(R::List(vec![tok(head), R::Sym(index), result]))
            }
            ("define-fun" | "define-fun-rec", [name, parameters, result, body]) => {
                // A recursive definition sees its own name.
                let early = if head == "define-fun-rec" { Some(self.declare(symbol(name)?, Kind::Function)?) } else { None };
                let (binders, result, body) = self.definition(parameters, result, body)?;
                let index = match early {
                    Some(index) => index,
                    None => self.declare(symbol(name)?, Kind::Function)?,
                };
                self.define(index, binders.clone(), result.clone(), body.clone());
                plain(R::List(vec![tok(head), R::Sym(index), binders, result, body]))
            }
            ("define-funs-rec", [declarations, bodies]) => {
                let (declarations, bodies) = (items(declarations)?, items(bodies)?);
                if declarations.len() != bodies.len() {
                    return Err("`define-funs-rec` with another number of bodies than of functions".to_string());
                }
                let mut indices = Vec::new();
                for declaration in declarations {
                    let [name, _, _] = items(declaration)? else { return Err(format!("`{}` is no function declaration", shown(declaration))) };
                    indices.push(self.declare(symbol(name)?, Kind::Function)?);
                }
                let (mut heads, mut out) = (Vec::new(), Vec::new());
                for ((declaration, body), index) in declarations.iter().zip(bodies).zip(indices) {
                    let [_, parameters, result] = items(declaration)? else { unreachable!("checked above") };
                    let (binders, result, body) = self.definition(parameters, result, body)?;
                    self.define(index, binders.clone(), result.clone(), body.clone());
                    heads.push(R::List(vec![R::Sym(index), binders, result]));
                    out.push(body);
                }
                plain(R::List(vec![tok(head), R::List(heads), R::List(out)]))
            }
            ("declare-datatypes", [sorts, declarations]) => {
                let (sorts, declarations) = (items(sorts)?, items(declarations)?);
                if sorts.len() != declarations.len() {
                    return Err("`declare-datatypes` with another number of declarations than of sorts".to_string());
                }
                let mut declared = Vec::new();
                for sort in sorts {
                    let [name, arity] = items(sort)? else { return Err(format!("`{}` is no sort declaration", shown(sort))) };
                    let arity: usize = arity
                        .as_atom()
                        .filter(|a| token(a.as_bytes()) == Some(Token::Numeral))
                        .and_then(|a| a.parse().ok())
                        .ok_or_else(|| format!("`{}` is no arity", shown(arity)))?;
                    declared.push((self.declare(symbol(name)?, Kind::Sort)?, arity));
                }
                let mut heads = Vec::new();
                let mut out = Vec::new();
                for ((index, arity), declaration) in declared.into_iter().zip(declarations) {
                    out.push(self.datatype(index, arity, declaration)?);
                    heads.push(R::List(vec![R::Sym(index), tok(&arity.to_string())]));
                }
                plain(R::List(vec![tok(head), R::List(heads), R::List(out)]))
            }
            ("declare-datatype", [name, declaration]) => {
                let arity = match items(declaration)? {
                    [Term::Atom(par), parameters, _] if par == "par" => items(parameters)?.len(),
                    _ => 0,
                };
                let index = self.declare(symbol(name)?, Kind::Sort)?;
                let out = self.datatype(index, arity, declaration)?;
                plain(R::List(vec![tok(head), R::Sym(index), out]))
            }
            ("assert", [term]) => {
                let formula = self.term(term, &mut Env::default(), 1)?;
                Ok((R::List(vec![tok(head), formula.clone()]), Some(formula)))
            }
            _ => Err(format!("`{}` is no command that a Printed_Goal has", shown(command))),
        }
    }
}

fn references(term: &R, out: &mut Vec<usize>) {
    match term {
        R::Sym(index) => out.push(*index),
        R::Tok(_) => {}
        R::List(list) => list.iter().for_each(|t| references(t, out)),
    }
}

/// The strongly connected components of the graph, each after every
/// component that it has an edge to (Tarjan's algorithm, without
/// recursion).
fn components(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    const UNSEEN: usize = usize::MAX;
    let n = edges.len();
    let (mut index, mut low, mut on_stack) = (vec![UNSEEN; n], vec![0; n], vec![false; n]);
    let (mut stack, mut out, mut next) = (Vec::new(), Vec::new(), 0);
    for root in 0..n {
        if index[root] != UNSEEN {
            continue;
        }
        let mut work = vec![(root, 0usize)];
        index[root] = next;
        low[root] = next;
        next += 1;
        stack.push(root);
        on_stack[root] = true;
        while let Some(&(v, k)) = work.last() {
            if let Some(&w) = edges[v].get(k) {
                work.last_mut().expect("not empty").1 += 1;
                if index[w] == UNSEEN {
                    index[w] = next;
                    low[w] = next;
                    next += 1;
                    stack.push(w);
                    on_stack[w] = true;
                    work.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
            } else {
                work.pop();
                if let Some(&(u, _)) = work.last() {
                    low[u] = low[u].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut component = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        component.push(w);
                        if w == v {
                            break;
                        }
                    }
                    out.push(component);
                }
            }
        }
    }
    out
}

/// The text of a resolved term: a declared symbol as `name` says.
fn print_term(term: &R, name: &dyn Fn(usize) -> String, out: &mut String) {
    match term {
        R::Sym(index) => out.push_str(&name(*index)),
        R::Tok(text) => out.push_str(text),
        R::List(list) => {
            out.push('(');
            for (k, item) in list.iter().enumerate() {
                if k > 0 {
                    out.push(' ');
                }
                print_term(item, name, out);
            }
            out.push(')');
        }
    }
}

fn atoms<'a>(term: &'a Term, out: &mut Vec<&'a str>) {
    match term {
        Term::Atom(a) => out.push(a),
        Term::List(list) => list.iter().for_each(|t| atoms(t, out)),
    }
}

/// The Canonical_Names of a Printed_Goal, with SHA-256.
pub fn canonicalize(input: &Input) -> Result<CanonMap, CanonFailure> {
    canonicalize_with(input, sha256)
}

/// `canonicalize` with the hash function `digest`.
pub fn canonicalize_with(input: &Input, digest: Digest) -> Result<CanonMap, CanonFailure> {
    let task_hash = input.task_hash();
    let script = Script::parse(input.print, crate::script::LIMIT)
        .map_err(|e| CanonFailure { task_hash, reason: format!("the Printed_Goal is not read: {e}") })?;
    canonicalize_script(&script, input, task_hash, digest)
}

/// `canonicalize` for a print that is read already. `task_hash` is the
/// base Task_Hash of the print.
pub fn canonicalize_script(script: &Script, input: &Input, task_hash: Hash, digest: Digest) -> Result<CanonMap, CanonFailure> {
    names(script, input, task_hash, digest).map_err(|reason| CanonFailure { task_hash, reason })
}

/// The commands of a print with the steps of a canonical formula that
/// give no Canonical_Names (R4.1, P4.1.3): every reference to a label is
/// the labelled term, the labels and the attributes other than patterns
/// are gone, and every bound variable has the name of its binder
/// position. The declared symbols keep their source names.
pub fn norm(print: &[u8]) -> Result<String, String> {
    let script = Script::parse(print, crate::script::LIMIT).map_err(|e| e.to_string())?;
    let mut reader = Reader::default();
    let mut logic = None;
    let mut commands = Vec::new();
    for item in &script.items {
        if let Item::Command(command) = item {
            commands.push(reader.command(command, &mut logic)?.0);
        }
    }
    let mut out = String::new();
    for command in &commands {
        print_term(command, &|index| reader.decls[index].name.clone(), &mut out);
        out.push('\n');
    }
    Ok(out)
}

fn names(script: &Script, input: &Input, task_hash: Hash, digest: Digest) -> Fallible<CanonMap> {
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Marker {
        comment: String,
    }
    let marker: Marker = toml::from_str(GOAL_MARKER).map_err(|e| format!("the goal marker is not read: {e}"))?;

    // A token of the print that has the form of a name of this file
    // would make a canonical formula mean two things.
    let partitions: Vec<Term> = input
        .partitions
        .iter()
        .map(|text| Term::parse(text, crate::script::LIMIT).map_err(|e| format!("a Partition_Assumption is not read: {e}")))
        .collect::<Fallible<_>>()?;
    let mut tokens = Vec::new();
    for item in &script.items {
        if let Item::Command(command) = item {
            atoms(command, &mut tokens);
        }
    }
    partitions.iter().for_each(|term| atoms(term, &mut tokens));
    if let Some(bad) = tokens.iter().find(|a| bound_name(a) || canonical_name(a).is_some()) {
        return Err(format!("the token `{bad}` has the form of a name that the Canonicalizer gives"));
    }
    drop(tokens);

    let mut reader = Reader::default();
    let mut logic = None;
    let mut commands = Vec::new();
    // The Assertions: the formula, and whether it is in the goal marker form.
    let mut assertions: Vec<(R, bool)> = Vec::new();
    let mut marked = false;
    for item in &script.items {
        match item {
            // The marker form: a comment of the marker stands between the
            // command before and the Assertion.
            Item::Comment(text) => marked |= text.starts_with(&marker.comment),
            Item::Command(command) => {
                let (canonical, assertion) = reader.command(command, &mut logic)?;
                commands.push(canonical);
                if let Some(formula) = assertion {
                    assertions.push((formula, marked));
                }
                marked = false;
            }
        }
    }
    match assertions.iter().filter(|(_, marked)| *marked).count() {
        1 => {}
        0 => return Err("no Assertion is in the goal marker form".to_string()),
        n => return Err(format!("{n} Assertions are in the goal marker form")),
    }
    let partitions: Vec<R> = partitions.iter().map(|term| reader.term(term, &mut Env::default(), 1)).collect::<Fallible<_>>()?;

    // The names of the declared symbols, a component of the reference
    // graph after those that it refers to.
    let decls = &reader.decls;
    let edges: Vec<Vec<usize>> = decls
        .iter()
        .map(|d| {
            let mut out = Vec::new();
            references(&d.description, &mut out);
            out
        })
        .collect();
    let mut given: Vec<Option<String>> = vec![None; decls.len()];
    let mut descriptions: BTreeMap<String, Vec<u8>> = BTreeMap::new();
    let mut record = |name: &str, hashed: Vec<u8>| match descriptions.get(name) {
        Some(other) if *other != hashed => Err(format!("the name {name} is the name of two descriptions")),
        _ => {
            descriptions.insert(name.to_string(), hashed);
            Ok(())
        }
    };
    for mut component in components(&edges) {
        component.sort_by(|a, b| (decls[*a].kind.letter(), &decls[*a].name).cmp(&(decls[*b].kind.letter(), &decls[*b].name)));
        let place: BTreeMap<usize, usize> = component.iter().enumerate().map(|(k, index)| (*index, k)).collect();
        let mut text = String::from("(");
        for (k, index) in component.iter().enumerate() {
            if k > 0 {
                text.push(' ');
            }
            text.push_str(&format!("({} {} ", decls[*index].kind.letter(), decls[*index].name));
            let name = |other: usize| match (place.get(&other), &given[other]) {
                (Some(k), _) => format!("#{k}"),
                (None, Some(name)) => name.clone(),
                // Not reached: a component comes after what it refers to.
                (None, None) => "#".to_string(),
            };
            print_term(&decls[*index].description, &name, &mut text);
            text.push(')');
        }
        text.push(')');
        for (k, index) in component.iter().enumerate() {
            let hashed = preimage(TAG_SYMBOL, &[input.driver_hash, input.pipeline_hash, text.as_bytes(), k.to_string().as_bytes()]);
            let name = name_of(decls[*index].kind, &digest(&hashed));
            record(&name, hashed)?;
            given[*index] = Some(name);
        }
    }
    let given: Vec<String> = given.into_iter().map(|name| name.unwrap_or_default()).collect();
    let name = |index: usize| given[index].clone();
    let shown = |term: &R| {
        let mut out = String::new();
        print_term(term, &name, &mut out);
        out
    };

    let mut map = CanonMap {
        task_hash,
        logic: logic.unwrap_or_default(),
        names: BTreeMap::new(),
        sources: BTreeMap::new(),
        vocabulary: BTreeMap::new(),
        assertions: Vec::new(),
        partitions: Vec::new(),
        goal: String::new(),
        descriptions: BTreeMap::new(),
        canonical: String::new(),
    };
    for (index, decl) in decls.iter().enumerate() {
        // Two symbols of one name: the hash function is a weak one, and
        // the name map would be no bijection.
        if map.sources.insert(given[index].clone(), (decl.name.clone(), decl.kind)).is_some() {
            return Err(format!("the name {} is the name of two declared symbols", given[index]));
        }
        map.names.insert((decl.name.clone(), decl.kind), given[index].clone());
        map.vocabulary.insert(given[index].clone(), shown(&decl.signature));
    }
    let task = task_hash.to_hex();
    for (formula, marked) in &assertions {
        let formula = shown(formula);
        let (kind, hashed) = if *marked {
            let parts: [&[u8]; 5] = [input.driver_hash, input.pipeline_hash, input.goal_path.as_bytes(), task.as_bytes(), formula.as_bytes()];
            (Kind::Goal, preimage(TAG_GOAL, &parts))
        } else {
            (Kind::Hypothesis, preimage(TAG_HYPOTHESIS, &[input.driver_hash, input.pipeline_hash, formula.as_bytes()]))
        };
        let name = name_of(kind, &digest(&hashed));
        record(&name, hashed)?;
        if *marked {
            map.goal = name.clone();
        }
        map.assertions.push(Named { name, kind, formula });
    }
    for formula in &partitions {
        let formula = shown(formula);
        let hashed = preimage(TAG_PARTITION, &[input.driver_hash, input.pipeline_hash, formula.as_bytes()]);
        let name = name_of(Kind::Partition, &digest(&hashed));
        record(&name, hashed)?;
        map.partitions.push(Named { name, kind: Kind::Partition, formula });
    }
    for command in &commands {
        print_term(command, &name, &mut map.canonical);
        map.canonical.push('\n');
    }
    map.descriptions = descriptions;
    Ok(map)
}

/// The names of the Printed_Goals of one Session, or of one Job (design
/// C8, step 8; R4.1 criterion 11): a name that two Printed_Goals give to
/// two descriptions is a canonicalization failure of both.
#[derive(Clone, Debug, Default)]
pub struct Collisions {
    /// For a name: what it was first the hash of, the Printed_Goals that
    /// have it, and whether it was seen for two descriptions.
    seen: BTreeMap<String, (Vec<u8>, BTreeSet<Hash>, bool)>,
    failed: BTreeSet<Hash>,
}

impl Collisions {
    /// Takes the names of a Printed_Goal. The answer has the Task_Hash of
    /// every Printed_Goal that is newly found to have a name of two
    /// descriptions.
    pub fn add(&mut self, map: &CanonMap) -> Vec<Hash> {
        let mut found = BTreeSet::new();
        for (name, hashed) in &map.descriptions {
            let (first, users, doubtful) =
                self.seen.entry(name.clone()).or_insert_with(|| (hashed.clone(), BTreeSet::new(), false));
            users.insert(map.task_hash);
            *doubtful |= first != hashed;
            if *doubtful {
                found.extend(users.iter().copied());
            }
        }
        found.into_iter().filter(|hash| self.failed.insert(*hash)).collect()
    }

    /// Whether the Printed_Goal has a canonicalization failure by a
    /// collision.
    pub fn failed(&self, task_hash: &Hash) -> bool {
        self.failed.contains(task_hash)
    }
}
