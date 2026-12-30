//! The proofs that are received for composition (R5.2, R7.10): CPC proofs
//! in their supported fragment, with a strict parser and a canonical
//! printer, and the skeleton that `compose_plan` reads.
//!
//! Grammar: `docs/formats/cpc-proof.abnf`.
//!
//! A proof is a sequence of commands. A command of the fragment has a fixed
//! shape; its formulas and arguments are terms, which are kept as they are
//! written: an atom (a symbol, a keyword, a number, a string or a quoted
//! symbol) or a list of terms. Nothing here says what a term means. The
//! checker does, on the printed certificate.
//!
//! The canonical print has one command on a line and one space between the
//! items of a list. A text that the parser accepts differs from the print
//! of its value in white space only.

use std::{collections::BTreeMap, collections::BTreeSet, fmt};

use dp_core::{
    compose_plan::Skeleton,
    fragment::{fragment_ok, Format},
};

/// A term, as written.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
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

    fn print_into(&self, out: &mut String) {
        match self {
            Term::Atom(a) => out.push_str(a),
            Term::List(items) => {
                out.push('(');
                for (i, item) in items.iter().enumerate() {
                    if i > 0 {
                        out.push(' ');
                    }
                    item.print_into(out);
                }
                out.push(')');
            }
        }
    }

    /// The canonical print of the term.
    pub fn print(&self) -> String {
        let mut out = String::new();
        self.print_into(&mut out);
        out
    }

    /// Whether the term is one that the parser can return: every atom is
    /// one token, and no list is deeper than the parser reads.
    pub fn well_formed(&self) -> bool {
        self.well_formed_at(1)
    }

    fn well_formed_at(&self, depth: usize) -> bool {
        match self {
            Term::Atom(a) => is_token(a),
            Term::List(items) => depth < MAX_DEPTH && items.iter().all(|t| t.well_formed_at(depth + 1)),
        }
    }
}

impl fmt::Display for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.print())
    }
}

/// How deep lists may be nested. A working value, not a proposal for an
/// open parameter; the parser is not recursive on the text and has the
/// limit so that what reads its values may be.
pub const MAX_DEPTH: usize = 512;

/// What a text is no proof for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofError {
    /// The format that the text was read as.
    pub format: &'static str,
    /// The byte at which it is wrong; at most the length of the text.
    pub offset: usize,
    pub what: &'static str,
}

impl fmt::Display for ProofError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {} at byte {}", self.format, self.what, self.offset)
    }
}

impl std::error::Error for ProofError {}

type Fail = (usize, &'static str);

fn is_space(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | b'\r')
}

fn ends_atom(b: u8) -> bool {
    is_space(b) || matches!(b, b'(' | b')' | b';' | b'"' | b'|')
}

/// The end of the token that starts at `i`, which is no parenthesis.
fn token_end(text: &[u8], i: usize) -> Result<usize, Fail> {
    match text[i] {
        b'"' => {
            // A string ends at a quote that is not doubled.
            let mut j = i + 1;
            loop {
                match text.get(j) {
                    None => return Err((i, "a string does not end")),
                    Some(b'"') if text.get(j + 1) == Some(&b'"') => j += 2,
                    Some(b'"') => return Ok(j + 1),
                    Some(_) => j += 1,
                }
            }
        }
        b'|' => {
            let mut j = i + 1;
            loop {
                match text.get(j) {
                    None => return Err((i, "a quoted symbol does not end")),
                    Some(b'|') => return Ok(j + 1),
                    Some(b'\\') => return Err((j, "a backslash in a quoted symbol")),
                    Some(_) => j += 1,
                }
            }
        }
        // A comment hides what follows it from a reader; cvc5 prints none.
        b';' => Err((i, "a comment")),
        _ => {
            let mut j = i;
            while j < text.len() && !ends_atom(text[j]) {
                j += 1;
            }
            Ok(j)
        }
    }
}

/// Whether `a` is one token: what the parser reads as one atom.
pub fn is_token(a: &str) -> bool {
    let bytes = a.as_bytes();
    !bytes.is_empty() && !matches!(bytes[0], b'(' | b')') && !is_space(bytes[0]) && token_end(bytes, 0) == Ok(bytes.len())
}

/// A term with the place where it starts.
#[derive(Debug)]
struct At {
    term: Term,
    start: usize,
    end: usize,
}

/// The terms of a text, which is nothing else but terms and white space.
fn terms(text: &str) -> Result<Vec<At>, Fail> {
    let bytes = text.as_bytes();
    // The lists that are open, each with the place of its parenthesis.
    let mut open: Vec<(usize, Vec<Term>)> = Vec::new();
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if is_space(b) {
            i += 1;
            continue;
        }
        let (term, start, end) = if b == b'(' {
            if open.len() + 1 >= MAX_DEPTH {
                return Err((i, "lists are nested too deeply"));
            }
            open.push((i, Vec::new()));
            i += 1;
            continue;
        } else if b == b')' {
            let Some((start, items)) = open.pop() else { return Err((i, "a parenthesis closes nothing")) };
            i += 1;
            (Term::List(items), start, i)
        } else {
            let end = token_end(bytes, i)?;
            let start = i;
            i = end;
            // The text is UTF-8 and a token ends at an ASCII byte.
            (Term::Atom(text[start..end].to_string()), start, end)
        };
        match open.last_mut() {
            Some((_, items)) => items.push(term),
            None => out.push(At { term, start, end }),
        }
    }
    match open.first() {
        Some((start, _)) => Err((*start, "a list does not end")),
        None => Ok(out),
    }
}

/// The terms of a text of at most `limit` bytes.
fn read(format: &'static str, text: &[u8], limit: usize) -> Result<Vec<At>, ProofError> {
    let fail = |(offset, what)| ProofError { format, offset, what };
    if text.len() > limit {
        return Err(fail((0, "the text is over the size limit")));
    }
    let text = std::str::from_utf8(text).map_err(|e| fail((e.valid_up_to(), "the text is not UTF-8")))?;
    terms(text).map_err(fail)
}

/// A term of a text that is one term.
pub fn parse_term(text: &[u8], limit: usize) -> Result<Term, ProofError> {
    let mut all = read("term", text, limit)?;
    if all.len() != 1 {
        let offset = all.get(1).map_or(text.len(), |t| t.start);
        return Err(ProofError { format: "term", offset, what: "not one term" });
    }
    Ok(all.remove(0).term)
}

/// The terms of a text that is terms and white space and nothing else:
/// the commands of a script without comments.
pub fn parse_terms(text: &[u8], limit: usize) -> Result<Vec<Term>, ProofError> {
    Ok(read("term", text, limit)?.into_iter().map(|at| at.term).collect())
}

/// A name: a symbol that is no keyword, no string and no quoted symbol.
fn is_name(a: &str) -> bool {
    !matches!(a.as_bytes()[0], b':' | b'"' | b'|')
}

fn name(term: Option<&Term>) -> Option<String> {
    term.and_then(Term::as_atom).filter(|a| is_name(a)).map(str::to_string)
}

fn items(term: &Term) -> Option<Vec<Term>> {
    match term {
        Term::List(items) => Some(items.clone()),
        Term::Atom(_) => None,
    }
}

/// The attributes of a command after position `from`: each of `keys` at
/// most once and in this order, each with one value.
fn attributes<'a>(command: &'a [Term], from: usize, keys: &[&str]) -> Option<Vec<Option<&'a Term>>> {
    let mut out = vec![None; keys.len()];
    let mut next = 0;
    let mut i = from;
    while i < command.len() {
        let key = command[i].as_atom()?;
        let at = (next..keys.len()).find(|k| keys[*k] == key)?;
        out[at] = Some(command.get(i + 1)?);
        next = at + 1;
        i += 2;
    }
    Some(out)
}

// ---- CPC ------------------------------------------------------------------------

/// A step of a CPC proof: `step` or `step-pop`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CpcStep {
    pub name: String,
    /// The conclusion, if the step states it.
    pub conclusion: Option<Term>,
    pub rule: String,
    pub premises: Option<Vec<Term>>,
    pub args: Option<Vec<Term>>,
}

/// A command of the supported fragment of CPC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CpcCommand {
    Assume { name: String, formula: Term },
    AssumePush { name: String, formula: Term },
    Step(CpcStep),
    StepPop(CpcStep),
}

impl CpcCommand {
    /// The name that the command gives its conclusion.
    pub fn name(&self) -> &str {
        match self {
            CpcCommand::Assume { name, .. } | CpcCommand::AssumePush { name, .. } => name,
            CpcCommand::Step(step) | CpcCommand::StepPop(step) => &step.name,
        }
    }
}

/// A CPC proof in the supported fragment.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct CpcProof(pub Vec<CpcCommand>);

fn cpc_step(command: &[Term]) -> Option<CpcStep> {
    let name = name(command.get(1))?;
    // The conclusion is there unless the rule follows the name at once.
    let (conclusion, from) = match command.get(2)? {
        Term::Atom(a) if a == ":rule" => (None, 2),
        Term::Atom(a) if a.starts_with(':') => return None,
        term => (Some(term.clone()), 3),
    };
    if command.get(from)?.as_atom() != Some(":rule") {
        return None;
    }
    let rule = name_of_rule(command.get(from + 1))?;
    let rest = attributes(command, from + 2, &[":premises", ":args"])?;
    Some(CpcStep {
        name,
        conclusion,
        rule,
        premises: rest[0].map(items).transpose_none()?,
        args: rest[1].map(items).transpose_none()?,
    })
}

fn name_of_rule(term: Option<&Term>) -> Option<String> {
    name(term)
}

/// `Some(None)` for an attribute that is absent, `None` for one whose
/// value is not of its kind.
trait TransposeNone<T> {
    fn transpose_none(self) -> Option<Option<T>>;
}

impl<T> TransposeNone<T> for Option<Option<T>> {
    fn transpose_none(self) -> Option<Option<T>> {
        match self {
            None => Some(None),
            Some(None) => None,
            Some(Some(value)) => Some(Some(value)),
        }
    }
}

fn cpc_command(term: &Term) -> Result<CpcCommand, &'static str> {
    let Term::List(command) = term else { return Err("an atom where a command is expected") };
    let head = command.first().and_then(Term::as_atom).ok_or("a command without a name")?;
    match head {
        "assume" | "assume-push" => {
            let (Some(name), Some(formula), 3) = (name(command.get(1)), command.get(2), command.len()) else {
                return Err("an assumption is a name and a formula");
            };
            let formula = formula.clone();
            Ok(if head == "assume" { CpcCommand::Assume { name, formula } } else { CpcCommand::AssumePush { name, formula } })
        }
        "step" | "step-pop" => {
            let step = cpc_step(command).ok_or("a step is a name, a conclusion if any, a rule, and premises and arguments if any")?;
            Ok(if head == "step" { CpcCommand::Step(step) } else { CpcCommand::StepPop(step) })
        }
        _ => Err("a command outside the supported fragment"),
    }
}

fn print_list(out: &mut String, key: &str, items: &Option<Vec<Term>>) {
    if let Some(items) = items {
        out.push(' ');
        out.push_str(key);
        out.push(' ');
        Term::List(items.clone()).print_into(out);
    }
}

impl CpcProof {
    /// Reads a proof of at most `limit` bytes.
    pub fn parse(text: &[u8], limit: usize) -> Result<CpcProof, ProofError> {
        let format = "cpc-proof";
        let mut out = Vec::new();
        for at in read(format, text, limit)? {
            out.push(cpc_command(&at.term).map_err(|what| ProofError { format, offset: at.start, what })?);
            let _ = at.end;
        }
        Ok(CpcProof(out))
    }

    /// The canonical print.
    pub fn print(&self) -> Vec<u8> {
        let mut out = String::new();
        for command in &self.0 {
            match command {
                CpcCommand::Assume { name, formula } | CpcCommand::AssumePush { name, formula } => {
                    out.push_str(if matches!(command, CpcCommand::Assume { .. }) { "(assume " } else { "(assume-push " });
                    out.push_str(name);
                    out.push(' ');
                    formula.print_into(&mut out);
                }
                CpcCommand::Step(step) | CpcCommand::StepPop(step) => {
                    out.push_str(if matches!(command, CpcCommand::Step(_)) { "(step " } else { "(step-pop " });
                    out.push_str(&step.name);
                    if let Some(conclusion) = &step.conclusion {
                        out.push(' ');
                        conclusion.print_into(&mut out);
                    }
                    out.push_str(" :rule ");
                    out.push_str(&step.rule);
                    print_list(&mut out, ":premises", &step.premises);
                    print_list(&mut out, ":args", &step.args);
                }
            }
            out.push_str(")\n");
        }
        out.into_bytes()
    }

    /// Whether the proof is one that the parser can return.
    pub fn well_formed(&self) -> bool {
        let terms = |items: &Option<Vec<Term>>| items.iter().flatten().all(|t| t.well_formed_at(2));
        self.0.iter().all(|command| match command {
            CpcCommand::Assume { name, formula } | CpcCommand::AssumePush { name, formula } => {
                is_token(name) && is_name(name) && formula.well_formed_at(2)
            }
            CpcCommand::Step(step) | CpcCommand::StepPop(step) => {
                is_token(&step.name)
                    && is_name(&step.name)
                    && is_token(&step.rule)
                    && is_name(&step.rule)
                    && step.conclusion.as_ref().is_none_or(|c| c.well_formed_at(2) && !c.as_atom().is_some_and(|a| a.starts_with(':')))
                    && terms(&step.premises)
                    && terms(&step.args)
            }
        })
    }

    /// The formulas of the `assume` commands, in their order.
    pub fn assumed(&self) -> Vec<&Term> {
        self.0.iter().filter_map(|c| if let CpcCommand::Assume { formula, .. } = c { Some(formula) } else { None }).collect()
    }
}

// ---- Matching ---------------------------------------------------------------------

/// The symbol for a name that a proof writes as a string.
fn symbol(text: &str) -> String {
    let simple = !text.is_empty()
        && !text.as_bytes()[0].is_ascii_digit()
        && text.bytes().all(|b| b.is_ascii_alphanumeric() || b"~!@$%^&*_-+=<>.?/".contains(&b));
    if simple {
        text.to_string()
    } else {
        format!("|{text}|")
    }
}

/// The variable that the proof term `(@var "x" T)` stands for.
fn variable(term: &Term) -> Option<(String, &Term)> {
    let Term::List(items) = term else { return None };
    let [head, Term::Atom(text), sort] = items.as_slice() else { return None };
    let text = text.strip_prefix('"')?.strip_suffix('"')?;
    (head.as_atom() == Some("@var") && !text.contains('"')).then(|| (symbol(text), sort))
}

const BINDERS: [&str; 3] = ["forall", "exists", "lambda"];

/// The text of a symbol without the bars of a quoted symbol.
fn unquoted(a: &str) -> &str {
    a.strip_prefix('|').and_then(|a| a.strip_suffix('|')).unwrap_or(a)
}

/// The variables of a binder that a CPC proof writes with a list:
/// `(forall (@list (@var "x" T) …) body)`. Each with its name and the
/// whole term, which is what the checker knows a variable by: its name
/// and its sort. `None` for any other term, for a list with something
/// that is no variable in it, and for one that has a name twice.
fn bound_list(items: &[Term]) -> Option<Vec<(String, &Term)>> {
    let [Term::Atom(binder), Term::List(list), _] = items else { return None };
    if !BINDERS.contains(&binder.as_str()) || list.first().and_then(Term::as_atom) != Some("@list") {
        return None;
    }
    let mut out: Vec<(String, &Term)> = Vec::new();
    for v in &list[1..] {
        let (name, _) = variable(v)?;
        if out.iter().any(|(other, _)| *other == name) {
            return None;
        }
        out.push((name, v));
    }
    Some(out)
}

/// The names that a binder in the syntax of a print binds:
/// `(forall ((x T) …) body)`. The checker reads that syntax too.
fn bound_pairs(items: &[Term]) -> Option<Vec<String>> {
    let [Term::Atom(binder), Term::List(pairs), _] = items else { return None };
    if !BINDERS.contains(&binder.as_str()) {
        return None;
    }
    pairs
        .iter()
        .map(|p| match p {
            Term::List(p) if p.len() == 2 => p[0].as_atom().map(symbol_of),
            _ => None,
        })
        .collect()
}

/// Whether the variable `term`, of the name `name`, is the one that the
/// innermost binder of that name binds.
fn is_bound(bound: &[(String, Option<&Term>)], name: &str, term: &Term) -> bool {
    bound.iter().rev().find(|(n, _)| n == name).is_some_and(|(_, v)| *v == Some(term))
}

/// Whether a formula has no free variable, and nothing that the checker
/// computes a term from (R5.3 criterion 19; `dp_core::fragment`).
///
/// A variable is `(@var "x" T)`; the checker knows it by its name and its
/// sort. It is bound where it stands in the body of a `forall`, `exists`
/// or `lambda` whose `@list` has the same term; anywhere else it counts as
/// free. The word `@var` in any other place, a `@list` of a binder with
/// something else than variables in it, and every symbol that starts with
/// `eo::` or `$` (the checker's own operators and the programs of the
/// signature, which make terms when the proof is read) make a formula one
/// that is not closed. The answer errs on that side only: a formula that
/// is closed in fact may be refused, and then its Result stays unchecked.
pub fn closed(term: &Term) -> bool {
    fn go<'a>(term: &'a Term, bound: &mut Vec<&'a Term>) -> bool {
        match term {
            Term::Atom(a) => {
                let a = unquoted(a);
                a != "@var" && !a.starts_with("eo::") && !a.starts_with('$')
            }
            Term::List(items) => {
                if items.first().and_then(Term::as_atom).map(unquoted) == Some("@var") {
                    return match variable(term) {
                        Some((_, sort)) => bound.contains(&term) && go(sort, bound),
                        None => false,
                    };
                }
                // A binder with a list that is not one of variables.
                if let [Term::Atom(binder), Term::List(list), _] = items.as_slice() {
                    if BINDERS.contains(&binder.as_str())
                        && list.first().and_then(Term::as_atom).map(unquoted) == Some("@list")
                        && bound_list(items).is_none()
                    {
                        return false;
                    }
                }
                if let Some(variables) = bound_list(items) {
                    // The sorts are read outside the binder.
                    if !variables.iter().all(|(_, v)| variable(v).is_some_and(|(_, sort)| go(sort, bound))) {
                        return false;
                    }
                    let before = bound.len();
                    bound.extend(variables.into_iter().map(|(_, v)| v));
                    let body = go(&items[2], bound);
                    bound.truncate(before);
                    return body;
                }
                items.iter().all(|t| go(t, bound))
            }
        }
    }
    go(term, &mut Vec::new())
}

/// The term in the form in which formulas are compared (R5.2, match): a
/// CPC proof writes a bound variable as `(@var "x" T)` and a list of them
/// as `(@list …)`, where the print of a Goal has `x` and `((x T))`; and a
/// quoted symbol that needs no quotes is the symbol.
///
/// A variable is the name only where its binder binds it. A free
/// `(@var "x" T)` stays as it is written, so that it is not the constant
/// `x` of a print. And under a binder of `x`, a bare `x` in a proof is the
/// constant, which a print cannot name there: it becomes `;x`, which no
/// term of a print is.
pub fn normal(term: &Term) -> Term {
    fn go<'a>(term: &'a Term, bound: &mut Vec<(String, Option<&'a Term>)>) -> Term {
        match term {
            Term::Atom(a) => {
                let name = symbol_of(a);
                // The innermost binder of the name is one of a proof.
                if bound.iter().rev().find(|(n, _)| *n == name).is_some_and(|(_, v)| v.is_some()) {
                    return Term::Atom(format!(";{name}"));
                }
                Term::Atom(name)
            }
            Term::List(items) => {
                if let Some((name, _)) = variable(term) {
                    if is_bound(bound, &name, term) {
                        return Term::Atom(name);
                    }
                    return Term::List(items.iter().map(|t| go(t, bound)).collect());
                }
                if let Some(variables) = bound_list(items) {
                    let pairs: Vec<Term> = variables
                        .iter()
                        .map(|(name, v)| {
                            let sort = variable(v).map_or_else(|| Term::List(Vec::new()), |(_, sort)| go(sort, bound));
                            Term::list([Term::Atom(name.clone()), sort])
                        })
                        .collect();
                    let before = bound.len();
                    bound.extend(variables.into_iter().map(|(name, v)| (name, Some(v))));
                    let body = go(&items[2], bound);
                    bound.truncate(before);
                    return Term::list([items[0].clone(), Term::List(pairs), body]);
                }
                if let Some(names) = bound_pairs(items) {
                    let Term::List(pairs) = &items[1] else { unreachable!("bound_pairs read a list") };
                    let pairs: Vec<Term> = pairs
                        .iter()
                        .map(|p| match p {
                            Term::List(p) => Term::list([Term::Atom(symbol_of(p[0].as_atom().unwrap_or_default())), go(&p[1], bound)]),
                            Term::Atom(_) => p.clone(),
                        })
                        .collect();
                    let before = bound.len();
                    bound.extend(names.into_iter().map(|name| (name, None)));
                    let body = go(&items[2], bound);
                    bound.truncate(before);
                    return Term::list([items[0].clone(), Term::List(pairs), body]);
                }
                Term::List(items.iter().map(|t| go(t, bound)).collect())
            }
        }
    }
    go(term, &mut Vec::new())
}

/// An atom as it is compared: a quoted symbol that needs no quotes is the
/// symbol.
fn symbol_of(a: &str) -> String {
    match a.strip_prefix('|').and_then(|a| a.strip_suffix('|')) {
        Some(inner) => symbol(inner),
        None => a.to_string(),
    }
}

/// A term of the print of a Goal in the form in which a CPC proof writes
/// it: the inverse of [`normal`] for bound variables.
pub fn in_cpc(term: &Term) -> Term {
    fn go(term: &Term, bound: &mut Vec<(String, Term)>) -> Term {
        match term {
            Term::Atom(a) => match bound.iter().rev().find(|(name, _)| name == unquoted(a)) {
                Some((name, sort)) => Term::list([Term::atom("@var"), Term::Atom(format!("\"{name}\"")), sort.clone()]),
                None => term.clone(),
            },
            Term::List(items) => {
                if let [Term::Atom(binder), Term::List(pairs), body] = items.as_slice() {
                    let read: Option<Vec<(String, Term)>> = pairs
                        .iter()
                        .map(|p| match p {
                            Term::List(p) if p.len() == 2 => {
                                let name = p[0].as_atom()?;
                                let name = name.strip_prefix('|').and_then(|n| n.strip_suffix('|')).unwrap_or(name);
                                (!name.contains('"')).then(|| (name.to_string(), go(&p[1], bound)))
                            }
                            _ => None,
                        })
                        .collect();
                    if let (true, Some(read)) = (BINDERS.contains(&binder.as_str()) && !pairs.is_empty(), read) {
                        let mut list = vec![Term::atom("@list")];
                        list.extend(read.iter().map(|(name, sort)| {
                            Term::list([Term::atom("@var"), Term::Atom(format!("\"{name}\"")), sort.clone()])
                        }));
                        let before = bound.len();
                        bound.extend(read);
                        let body = go(body, bound);
                        bound.truncate(before);
                        return Term::list([Term::atom(binder.clone()), Term::List(list), body]);
                    }
                }
                Term::List(items.iter().map(|t| go(t, bound)).collect())
            }
        }
    }
    go(term, &mut Vec::new())
}

/// The term with each symbol that `map` has replaced by its image: the
/// Canonical_Names of a Lemma text by the symbols that the local print
/// declares for them (R5.2 criterion 8).
pub fn renamed(term: &Term, map: &BTreeMap<String, String>) -> Term {
    match term {
        Term::Atom(a) => Term::Atom(map.get(a).cloned().unwrap_or_else(|| a.clone())),
        Term::List(items) => Term::List(items.iter().map(|t| renamed(t, map)).collect()),
    }
}

/// The canonical printed form by which formulas are compared.
pub fn key(term: &Term) -> String {
    normal(term).print()
}

/// Whether a formula of a received proof matches a text (P5.2.13): both
/// print to the same canonical form once the Canonical_Names of each are
/// replaced by the symbols of the local print.
pub fn matches(f: &Term, x: &Term, map: &BTreeMap<String, String>) -> bool {
    key(&renamed(f, map)) == key(&renamed(x, map))
}

/// The numbers that stand for formulas in `compose_plan`: one for each
/// canonical printed form.
#[derive(Clone, Debug, Default)]
pub struct Keys {
    numbers: BTreeMap<String, u64>,
}

impl Keys {
    pub fn new() -> Keys {
        Keys::default()
    }

    /// The number of the formula.
    pub fn of(&mut self, term: &Term) -> u64 {
        let next = self.numbers.len() as u64;
        *self.numbers.entry(key(term)).or_insert(next)
    }
}

// ---- Skeletons ----------------------------------------------------------------------

/// A proof of a Checkable_Proof_Format.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    Cpc(CpcProof),
}

impl Proof {
    pub fn parse(format: Format, text: &[u8], limit: usize) -> Result<Proof, ProofError> {
        match format {
            Format::Cpc => CpcProof::parse(text, limit).map(Proof::Cpc),
        }
    }

    pub fn print(&self) -> Vec<u8> {
        match self {
            Proof::Cpc(proof) => proof.print(),
        }
    }

    pub fn assumed(&self) -> Vec<&Term> {
        match self {
            Proof::Cpc(proof) => proof.assumed(),
        }
    }
}

/// The skeleton of a received proof (design C12, step 1), and the proof if
/// it is one of its format's supported fragment.
///
/// A text over the size limit, or one that is no sequence of commands, is
/// not parsed. A text with a command outside the fragment is parsed and
/// has that command, so that the plan aborts for the reason banned
/// command; a command of the fragment that has not its shape makes the
/// text one that is not parsed. An assumption that has not its shape is
/// one whose formula is not read as closed, and so a banned command.
pub fn skeleton(format: Format, text: &[u8], rules: &BTreeSet<String>, limit: usize, keys: &mut Keys) -> (Skeleton, Option<Proof>) {
    let unread = || Skeleton { parsed: false, format, commands: Vec::new(), open: Vec::new() };
    if text.len() > limit {
        return (unread(), None);
    }
    let Some(commands) = crate::fragment::commands(text, rules) else { return (unread(), None) };
    if !fragment_ok(format, &commands) {
        return (Skeleton { parsed: true, format, commands, open: Vec::new() }, None);
    }
    match Proof::parse(format, text, limit) {
        Ok(proof) => {
            let open = proof.assumed().into_iter().map(|f| keys.of(f)).collect();
            (Skeleton { parsed: true, format, commands, open }, Some(proof))
        }
        Err(_) => (unread(), None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn term(text: &str) -> Term {
        parse_term(text.as_bytes(), 1 << 16).unwrap()
    }

    #[test]
    fn a_term_is_kept_as_written_and_printed_with_single_spaces() {
        let t = term("(=  x\n\t\"a \"\" ) b\" |q r| (f) )");
        assert_eq!(t.print(), "(= x \"a \"\" ) b\" |q r| (f))");
        assert_eq!(term(&t.print()), t);
        assert!(t.well_formed());
        for bad in ["", "x y", "(x", "x)", "(x ; c\n)", "\"open", "|open", "|a\\b|", "()()"] {
            assert!(parse_term(bad.as_bytes(), 1 << 16).is_err(), "{bad:?}");
        }
        assert!(parse_term(b"(x)", 2).is_err());
        assert_eq!(parse_term(&[b'(', 0xff, b')'], 16).unwrap_err().offset, 1);
        assert!(!Term::atom("a b").well_formed() && !Term::atom("").well_formed() && !Term::atom("(").well_formed());
    }

    #[test]
    fn lists_have_a_depth_limit() {
        let deep = |n: usize| format!("{}{}", "(".repeat(n), ")".repeat(n));
        assert!(parse_term(deep(MAX_DEPTH - 1).as_bytes(), 1 << 16).is_ok());
        assert!(parse_term(deep(MAX_DEPTH).as_bytes(), 1 << 16).is_err());
    }

    #[test]
    fn the_commands_of_cpc_have_their_shapes() {
        let text = "(assume @p1 (> x 0))\n(assume-push @p2 (= x 1))\n(step @p3 :rule refl :args (x))\n\
(step @p4 false :rule contra :premises (@p1 @p3))\n(step-pop @p5 (=> (= x 1) false) :rule scope :premises (@p4))\n\
(step @p6 :rule process_scope :premises (@p5) :args (false))\n";
        let proof = CpcProof::parse(text.as_bytes(), 1 << 16).unwrap();
        assert_eq!(proof.0.len(), 6);
        assert_eq!(proof.print(), text.as_bytes());
        assert!(proof.well_formed());
        assert_eq!(proof.assumed(), [&term("(> x 0)")]);
        for bad in [
            "(assume @p1)",
            "(assume @p1 x y)",
            "(assume (p) x)",
            "(assume :p x)",
            "(step @p1)",
            "(step @p1 false)",
            "(step @p1 :rule)",
            "(step @p1 :rule (refl))",
            "(step @p1 :rule refl :args)",
            "(step @p1 :rule refl :args x)",
            "(step @p1 :rule refl :args (x) :premises (@p0))",
            "(step @p1 :rule refl :args (x) :args (y))",
            "(step @p1 :rule refl :other (x))",
            "(step @p1 :rule refl extra)",
            "(step @p1 :premises (@p0) :rule refl)",
            "(step @p1 false true :rule refl)",
            "(define @t1 () x)",
            "x",
        ] {
            let e = CpcProof::parse(bad.as_bytes(), 1 << 16).unwrap_err();
            assert_eq!((e.format, e.offset), ("cpc-proof", 0), "{bad}");
        }
        // The offset is that of the command.
        assert_eq!(CpcProof::parse(b"(assume @p1 x)\n (reset)", 1 << 16).unwrap_err().offset, 16);
    }

    #[test]
    fn formulas_are_compared_in_one_form() {
        let proof = term("(forall (@list (@var \"z\" Int) (@var \"a b\" (Array Int Int))) (> (f (@var \"z\" Int)) (@var \"z\" Int)))");
        let print = term("(forall ((z Int) (|a b| (Array Int Int))) (> (f z) z))");
        assert_eq!(normal(&proof), print);
        assert_eq!(key(&proof), key(&print));
        assert_eq!(in_cpc(&print), proof);
        assert_eq!(key(&term("(= |x| |y z|)")), "(= x |y z|)");
        // A free symbol of the name of a bound one is not the variable.
        assert_eq!(in_cpc(&term("(and z (exists ((z Int)) (= z 0)))")).print(), "(and z (exists (@list (@var \"z\" Int)) (= (@var \"z\" Int) 0)))");
        // Names of a Lemma text become the symbols of the local print.
        let map: BTreeMap<String, String> = [("c!f".to_string(), "f".to_string())].into();
        assert!(matches(&term("(> (f x) 0)"), &term("(> (c!f x) 0)"), &map));
        assert!(!matches(&term("(> (f x) 0)"), &term("(> (c!f x) 1)"), &map));
        let mut keys = Keys::new();
        assert_eq!(keys.of(&proof), keys.of(&print));
        assert_ne!(keys.of(&proof), keys.of(&term("x")));
    }

    // Found 2026-12-22: a variable was the name wherever it stood, so that
    // an assumption about the variable `x` passed for the Assertion about
    // the constant `x`.
    #[test]
    fn a_variable_is_its_name_only_where_its_binder_binds_it() {
        // Free: not the constant.
        assert_ne!(key(&term("(= (f (@var \"x\" Int)) 0)")), key(&term("(= (f x) 0)")));
        assert_eq!(normal(&term("(= (f (@var \"x\" Int)) 0)")).print(), "(= (f (@var \"x\" Int)) 0)");
        // Bound by a binder of another sort, or of another name: free.
        let other_sort = term("(forall (@list (@var \"x\" Bool)) (= (f (@var \"x\" Int)) 0))");
        assert_ne!(key(&other_sort), key(&term("(forall ((x Bool)) (= (f x) 0))")));
        let other_name = term("(forall (@list (@var \"y\" Int)) (= (f (@var \"x\" Int)) 0))");
        assert_ne!(key(&other_name), key(&term("(forall ((y Int)) (= (f x) 0))")));
        // After its binder has ended: free.
        let after = term("(and (forall (@list (@var \"x\" Int)) (p (@var \"x\" Int))) (p (@var \"x\" Int)))");
        assert_ne!(key(&after), key(&term("(and (forall ((x Int)) (p x)) (p x))")));
        // Under a binder of `x`, a bare `x` of a proof is the constant,
        // which the print cannot name there.
        let constant = term("(exists (@list (@var \"x\" Int)) (p x))");
        assert_ne!(key(&constant), key(&term("(exists ((x Int)) (p x))")));
        assert_ne!(key(&term("(exists (@list (@var \"x\" Int)) (p |x|))")), key(&term("(exists ((x Int)) (p x))")));
        // An inner binder of the same name and another sort hides the outer
        // variable in a print, and not in a proof.
        let hidden = term("(forall (@list (@var \"x\" Int)) (exists (@list (@var \"x\" Bool)) (p (@var \"x\" Int))))");
        assert_ne!(key(&hidden), key(&term("(forall ((x Int)) (exists ((x Bool)) (p x)))")));
        // A list with a name twice, or with something that is no variable.
        assert_ne!(
            key(&term("(forall (@list (@var \"x\" Int) (@var \"x\" Bool)) (p (@var \"x\" Int)))")),
            key(&term("(forall ((x Int) (x Bool)) (p x))"))
        );
        assert_ne!(key(&term("(forall (@list x) (p x))")), key(&term("(forall ((x Int)) (p x))")));
        // What is bound is still compared as before, nested and shadowed.
        for (proof, print) in [
            ("(forall (@list (@var \"x\" Int)) (exists (@list (@var \"y\" Int)) (< (@var \"x\" Int) (@var \"y\" Int))))", "(forall ((x Int)) (exists ((y Int)) (< x y)))"),
            ("(forall (@list (@var \"x\" Int)) (exists (@list (@var \"x\" Int)) (p (@var \"x\" Int))))", "(forall ((x Int)) (exists ((x Int)) (p x)))"),
            ("(and x (forall (@list (@var \"x\" Int)) (p (@var \"x\" Int))))", "(and x (forall ((x Int)) (p x)))"),
            ("(lambda (@list (@var \"a b\" (Array Int Int))) (select (@var \"a b\" (Array Int Int)) 0))", "(lambda ((|a b| (Array Int Int))) (select |a b| 0))"),
        ] {
            assert_eq!(key(&term(proof)), key(&term(print)), "{proof}");
            assert_eq!(in_cpc(&term(print)), term(proof), "{print}");
        }
    }

    #[test]
    fn a_formula_is_closed_if_every_variable_stands_under_its_binder() {
        for text in [
            "true",
            "(> x 0)",
            "(not (= (f 1) 0))",
            "(forall (@list (@var \"x\" Int)) (> (@var \"x\" Int) 0))",
            "(forall (@list (@var \"x\" Int) (@var \"y\" (Array Int Int))) (= (select (@var \"y\" (Array Int Int)) (@var \"x\" Int)) c))",
            "(forall (@list (@var \"x\" Int)) (exists (@list (@var \"y\" Int)) (< (@var \"x\" Int) (@var \"y\" Int))))",
            "(not (forall (@list (@var \"x\" Int)) (exists (@list (@var \"x\" Bool)) (p (@var \"x\" Int) (@var \"x\" Bool)))))",
            "(forall ((x Int)) (> x 0))",
            "(= \"@var\" s)",
            "(= \"eo::var\" \"$f\")",
        ] {
            assert!(closed(&term(text)), "{text}");
        }
        for text in [
            // The assumption of the first forged certificate.
            "(@var \"b\" Bool)",
            // That of the second.
            "(= (f (@var \"x\" Int)) 0)",
            "(not (@var \"b\" Bool))",
            // Another sort, another name, and after the binder.
            "(forall (@list (@var \"x\" Bool)) (= (f (@var \"x\" Int)) 0))",
            "(forall (@list (@var \"y\" Int)) (= (f (@var \"x\" Int)) 0))",
            "(and (forall (@list (@var \"x\" Int)) (p (@var \"x\" Int))) (p (@var \"x\" Int)))",
            // In the list of a binder that is none of the three, in a sort,
            // and under a binder in the syntax of a print.
            "(set.comprehension (@list (@var \"x\" Int)) true (@var \"x\" Int))",
            "(forall (@list (@var \"x\" (Array Int (@var \"t\" Type)))) true)",
            "(forall ((x Int)) (p (@var \"x\" Int)))",
            // A variable that is not written as one.
            "(@var \"b\")",
            "(@var b Bool)",
            "(|@var| \"b\" Bool)",
            "(f @var)",
            "((@var \"b\") Bool)",
            "(_ @var \"b\" Bool)",
            // What the checker computes a term from.
            "(eo::var \"b\" Bool)",
            "(p (eo::add 1 2))",
            "(|eo::var| \"b\" Bool)",
            "($mk_cong_rhs x true)",
            // A list of a binder with something else than variables, and
            // with a name twice.
            "(forall (@list x) (p x))",
            "(forall (@list (@var \"x\" Int) (@var \"x\" Bool)) (p (@var \"x\" Int)))",
        ] {
            assert!(!closed(&term(text)), "{text}");
        }
    }

    #[test]
    fn a_skeleton_says_why_a_text_is_no_proof_of_the_fragment() {
        let rules: BTreeSet<String> = ["refl".to_string()].into();
        let mut keys = Keys::new();
        let read = |text: &str, keys: &mut Keys| skeleton(Format::Cpc, text.as_bytes(), &rules, 64, keys);
        let (s, proof) = read("(assume @p1 (> x 0))\n(step @p2 :rule refl)\n(assume @p3 (> x 0))", &mut keys);
        assert!(s.parsed && proof.is_some() && fragment_ok(s.format, &s.commands));
        assert_eq!((s.commands.len(), s.open.len()), (3, 2));
        assert_eq!(s.open[0], s.open[1]);
        // A banned command and a rule that is not pinned: read, and outside.
        for text in ["(assume @p1 x)\n(reset)", "(step @p2 :rule other)"] {
            let (s, proof) = read(text, &mut keys);
            assert!(s.parsed && proof.is_none() && !fragment_ok(s.format, &s.commands), "{text}");
        }
        // An assumption without its shape is read as one of a formula that
        // is not closed: outside as well.
        let (s, proof) = read("(assume @p1)", &mut keys);
        assert!(s.parsed && proof.is_none() && !fragment_ok(s.format, &s.commands));
        // No commands, a step without its shape, and a text over the limit.
        for text in ["(assume @p1 x", "(step @p1 :rule refl :args)", &format!("(assume @p1 {})", "x".repeat(64))] {
            let (s, proof) = read(text, &mut keys);
            assert!(!s.parsed && proof.is_none(), "{text}");
        }
    }
}
