//! The Assertions of a printed Goal, read by this program itself (R5.3
//! criterion 9, design C13): the independent assumption check compares
//! what a certificate assumes with them, in addition to the checker's own
//! reference check.
//!
//! A print is an SMT-LIB script as a Driver writes it: comments, `let`,
//! and functions that are defined and not only declared. A proof names
//! none of these: its producer has read the script, and writes each
//! assertion as one term with the bindings and the definitions expanded.
//! So the Assertions are brought to that form here: comments dropped, a
//! `let` replaced by what it binds, an application of a defined function
//! by its body, and then the form of [`crate::proof::normal`].
//!
//! What is not understood gives no Assertion to match (`None` in the
//! list), never a guess: a certificate that assumes such an Assertion
//! fails this check, and its Result stays unchecked. The check can
//! therefore refuse a good certificate. It cannot accept a bad one by
//! itself, and it does not replace the checker's check. The checker makes
//! that check for an `assume` outside every scope only, which is why an
//! `assume` inside a scope is outside the supported fragment
//! (`dp_core::fragment`).

use std::collections::{BTreeMap, BTreeSet};

use crate::proof::{key, normal, parse_terms, ProofError, Term};

/// The print without its comments: from a `;` outside a string literal
/// and a quoted symbol to the end of its line.
pub fn without_comments(text: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(text.len());
    let mut i = 0;
    while i < text.len() {
        match text[i] {
            b';' => {
                while i < text.len() && text[i] != b'\n' {
                    i += 1;
                }
            }
            quote @ (b'"' | b'|') => {
                out.push(quote);
                i += 1;
                while i < text.len() {
                    out.push(text[i]);
                    i += 1;
                    if text[i - 1] == quote {
                        // `""` inside a string is a quote character.
                        if quote == b'"' && text.get(i) == Some(&b'"') {
                            out.push(b'"');
                            i += 1;
                        } else {
                            break;
                        }
                    }
                }
            }
            b => {
                out.push(b);
                i += 1;
            }
        }
    }
    out
}

/// A defined function: its parameters and its body, already expanded.
struct Definition {
    parameters: Vec<String>,
    body: Term,
}

const BINDERS: [&str; 3] = ["forall", "exists", "lambda"];

fn atoms(term: &Term, out: &mut BTreeSet<String>) {
    match term {
        Term::Atom(a) => {
            out.insert(a.clone());
        }
        Term::List(items) => items.iter().for_each(|t| atoms(t, out)),
    }
}

struct Expander<'a> {
    definitions: &'a BTreeMap<String, Definition>,
}

impl Expander<'_> {
    /// `term` with every name of `bound` replaced by its term, every `let`
    /// by what it binds and every defined function by its body. `None` for
    /// what this reader does not expand.
    fn expand(&self, term: &Term, bound: &BTreeMap<String, Term>) -> Option<Term> {
        match term {
            Term::Atom(a) => {
                if let Some(value) = bound.get(a) {
                    return Some(value.clone());
                }
                match self.definitions.get(a) {
                    Some(d) if d.parameters.is_empty() => Some(d.body.clone()),
                    // A defined function as a value is not expanded.
                    Some(_) => None,
                    None => Some(term.clone()),
                }
            }
            Term::List(items) => {
                let head = items.first().and_then(Term::as_atom);
                match (head, items.as_slice()) {
                    (Some("let"), [_, Term::List(bindings), body]) => {
                        let mut inner = bound.clone();
                        for binding in bindings {
                            let Term::List(pair) = binding else { return None };
                            let [Term::Atom(name), value] = pair.as_slice() else { return None };
                            // The bindings of one `let` are parallel.
                            inner.insert(name.clone(), self.expand(value, bound)?);
                        }
                        self.expand(body, &inner)
                    }
                    (Some(binder), [_, Term::List(variables), body]) if BINDERS.contains(&binder) => {
                        let mut inner = bound.clone();
                        let mut names = Vec::new();
                        for variable in variables {
                            let Term::List(pair) = variable else { return None };
                            let [Term::Atom(name), _] = pair.as_slice() else { return None };
                            inner.remove(name);
                            names.push(name.clone());
                        }
                        // A replacement that names a variable of this
                        // binder would be captured by it.
                        let mut free = BTreeSet::new();
                        inner.values().for_each(|v| atoms(v, &mut free));
                        if names.iter().any(|n| free.contains(n) || self.definitions.contains_key(n)) {
                            return None;
                        }
                        Some(Term::list([items[0].clone(), items[1].clone(), self.expand(body, &inner)?]))
                    }
                    // An annotated term is the term: a proof does not
                    // write the patterns and names of the script.
                    (Some("!"), [_, inner, attributes @ ..])
                        if attributes.first().and_then(Term::as_atom).is_some_and(|a| a.starts_with(':')) =>
                    {
                        self.expand(inner, bound)
                    }
                    (Some("!"), _) => None,
                    // Other binding forms are not read.
                    (Some("let" | "forall" | "exists" | "lambda" | "match" | "par"), _) => None,
                    (Some(name), _) if bound.get(name).is_none() && self.definitions.contains_key(name) => {
                        let d = &self.definitions[name];
                        if d.parameters.len() != items.len() - 1 || d.parameters.is_empty() {
                            return None;
                        }
                        let mut arguments = BTreeMap::new();
                        for (parameter, argument) in d.parameters.iter().zip(&items[1..]) {
                            arguments.insert(parameter.clone(), self.expand(argument, bound)?);
                        }
                        substitute(&d.body, &arguments)
                    }
                    _ => items.iter().map(|t| self.expand(t, bound)).collect::<Option<Vec<Term>>>().map(Term::List),
                }
            }
        }
    }
}

/// `term`, which has no `let` and no defined function, with the names of
/// `values` replaced. `None` if a binder of `term` would capture a name.
fn substitute(term: &Term, values: &BTreeMap<String, Term>) -> Option<Term> {
    Expander { definitions: &BTreeMap::new() }.expand(term, values)
}

/// The Assertions of a print, in its order, each in the form in which a
/// proof writes it; `None` for an Assertion that this reader does not
/// bring to that form.
pub fn assertions(print: &[u8], limit: usize) -> Result<Vec<Option<Term>>, ProofError> {
    let commands = parse_terms(&without_comments(print), limit)?;
    let mut definitions: BTreeMap<String, Definition> = BTreeMap::new();
    // A name that is defined in a way that is not read here: a term that
    // uses it has no form.
    let mut unread: BTreeSet<String> = BTreeSet::new();
    let mut out = Vec::new();
    for command in &commands {
        let Term::List(items) = command else { continue };
        match (items.first().and_then(Term::as_atom), items.as_slice()) {
            (Some("define-fun"), [_, Term::Atom(name), Term::List(parameters), _, body]) => {
                let names: Option<Vec<String>> = parameters
                    .iter()
                    .map(|p| match p {
                        Term::List(p) if p.len() == 2 => p[0].as_atom().map(str::to_string),
                        _ => None,
                    })
                    .collect();
                let expander = Expander { definitions: &definitions };
                let body = names.as_ref().and_then(|names| {
                    // The parameters stand for themselves in the body.
                    let own: BTreeMap<String, Term> = names.iter().map(|n| (n.clone(), Term::atom(n.clone()))).collect();
                    expander.expand(body, &own).filter(|b| !mentions(b, &unread))
                });
                match (names, body) {
                    (Some(parameters), Some(body)) => {
                        definitions.insert(name.clone(), Definition { parameters, body });
                    }
                    _ => {
                        definitions.remove(name);
                        unread.insert(name.clone());
                    }
                }
            }
            (Some("define-fun" | "define-fun-rec" | "define-const" | "define-sort"), [_, Term::Atom(name), ..]) => {
                definitions.remove(name);
                unread.insert(name.clone());
            }
            (Some("define-funs-rec"), [_, Term::List(declared), ..]) => {
                for d in declared {
                    if let Term::List(d) = d {
                        if let Some(name) = d.first().and_then(Term::as_atom) {
                            definitions.remove(name);
                            unread.insert(name.to_string());
                        }
                    }
                }
            }
            (Some("assert"), [_, formula]) => {
                let expander = Expander { definitions: &definitions };
                out.push(expander.expand(formula, &BTreeMap::new()).filter(|t| !mentions(t, &unread)).map(|t| normal(&t)));
            }
            _ => {}
        }
    }
    Ok(out)
}

fn mentions(term: &Term, names: &BTreeSet<String>) -> bool {
    match term {
        Term::Atom(a) => names.contains(a),
        Term::List(items) => items.iter().any(|t| mentions(t, names)),
    }
}

/// The independent assumption check (R5.3 criterion 9): every formula
/// that the certificate assumes is an Assertion of the print. The first
/// assumption that is none is returned.
pub fn assumptions_ok<'a>(assumed: &[&'a Term], assertions: &[Option<Term>]) -> Result<(), &'a Term> {
    let known: BTreeSet<String> = assertions.iter().flatten().map(key).collect();
    match assumed.iter().find(|a| !known.contains(&key(&normal(a)))) {
        Some(a) => Err(a),
        None => Ok(()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::parse_term;

    fn term(text: &str) -> Term {
        parse_term(text.as_bytes(), 1 << 16).unwrap()
    }

    fn forms(print: &str) -> Vec<Option<String>> {
        assertions(print.as_bytes(), 1 << 16).unwrap().iter().map(|a| a.as_ref().map(Term::print)).collect()
    }

    #[test]
    fn comments_end_at_the_line_and_not_inside_strings_and_quoted_symbols() {
        let text = b";; one\n(assert (= |a;b| \"x;\"\"y\")) ; two\n; three";
        assert_eq!(without_comments(text), b"\n(assert (= |a;b| \"x;\"\"y\")) \n".to_vec());
        assert_eq!(forms(";; \"H\"\n(assert ;; c\n (p x))\n(check-sat)\n"), [Some("(p x)".to_string())]);
    }

    #[test]
    fn bindings_definitions_and_annotations_are_expanded() {
        // A `let` is parallel, and an inner binding hides an outer one.
        assert_eq!(forms("(assert (let ((x a) (y b)) (let ((x y) (y x)) (f x y))))"), [Some("(f b a)".to_string())]);
        // A defined function is its body, also inside a later definition.
        let print = "(define-fun two () Int 2)\n(define-fun d ((x Int) (y Int)) Int (+ x y two))\n\
                     (define-fun e ((x Int)) Int (d x x))\n(assert (> (e (d 1 z)) two))";
        assert_eq!(forms(print), [Some("(> (+ (+ 1 z 2) (+ 1 z 2) 2) 2)".to_string())]);
        // Patterns and names are not part of the formula.
        assert_eq!(
            forms("(assert (forall ((x Int)) (! (p x) :pattern ((p x)))))\n(assert (! (q |y|) :named H))"),
            [Some("(forall ((x Int)) (p x))".to_string()), Some("(q y)".to_string())]
        );
        // A bound variable hides a binding of its name.
        assert_eq!(forms("(assert (let ((x a)) (and (p x) (exists ((x Int)) (p x)))))"), [Some("(and (p a) (exists ((x Int)) (p x)))".to_string())]);
    }

    #[test]
    fn what_is_not_understood_has_no_form() {
        // A replacement that a binder would capture.
        assert_eq!(forms("(assert (let ((y x)) (forall ((x Int)) (p x y))))"), [None]);
        assert_eq!(forms("(define-fun d ((y Int)) Bool (forall ((x Int)) (p x y)))\n(assert (d x))\n(assert (d z))"), [
            None,
            Some("(forall ((x Int)) (p x z))".to_string())
        ]);
        // Other binding forms, recursive definitions, and what uses them.
        assert_eq!(forms("(assert (match x ((A true) (B false))))"), [None]);
        assert_eq!(forms("(define-fun-rec f ((x Int)) Int (f x))\n(assert (> (f 1) 0))\n(assert (> g 0))"), [None, Some("(> g 0)".to_string())]);
        assert_eq!(forms("(define-fun d ((x Int)) Int x)\n(assert (d 1 2))\n(assert (map d))"), [None, None]);
        assert_eq!(forms("(assert (! (p x)))\n(assert (let (x) x))"), [None, None]);
        // A text that is no sequence of terms is an error.
        assert!(assertions(b"(assert (p x)", 1 << 16).is_err());
        assert!(assertions(b"(assert (p x))", 4).is_err());
    }

    #[test]
    fn a_certificate_may_assume_the_assertions_and_nothing_else() {
        let asserted = assertions(b"(assert (forall ((z Int)) (! (> (f z) z) :pattern ((f z)))))\n(assert (match x ((A true))))\n(assert (> x 3))", 1 << 16).unwrap();
        let bound = term("(forall (@list (@var \"z\" Int)) (> (f (@var \"z\" Int)) (@var \"z\" Int)))");
        let plain = term("(> x  3)");
        assert_eq!(assumptions_ok(&[&bound, &plain, &plain], &asserted), Ok(()));
        assert_eq!(assumptions_ok(&[], &asserted), Ok(()));
        for other in ["(> x 2)", "(match x ((A true)))", "(forall ((z Int)) (> (f z) z))x", "(> 3 x)"] {
            let Ok(other) = parse_term(other.as_bytes(), 1 << 16) else { continue };
            assert_eq!(assumptions_ok(&[&plain, &other], &asserted), Err(&other));
        }
    }
}
