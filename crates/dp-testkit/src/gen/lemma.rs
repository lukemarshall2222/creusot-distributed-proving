//! `arb_lemma`: Lemma texts over one vocabulary, with what a reader must
//! say of each (design, Testing Strategy; Properties 14 and 34).
//!
//! The vocabulary is a fixed pool of declarations with names of the form
//! of Canonical_Names. A base text is a ground term of a known sort over
//! the pool and the theories of the logic `ALL`, built sort by sort, so it
//! is well-sorted by construction. The other texts are a base text with
//! one thing put in: a symbol in the naming style of a solver-introduced
//! name (`docs/formats/solver-names.toml`), a binder (`forall`, `exists`,
//! `let`, `match`, `lambda`), an annotation, a free variable, a term of a
//! wrong sort, or so much padding that it is over a size limit; or bytes
//! that are no term at all.

use std::collections::BTreeSet;

use dp_formats::lemma::{Binder, Identifier, Sort, Term, Value, Vocabulary};
use proptest::prelude::*;

/// A name of the form of a Canonical_Name: the letter of a kind and a
/// number.
pub fn canonical(kind: char, number: usize) -> String {
    let mut digits = String::new();
    let mut n = number;
    for _ in 0..52 {
        digits.push((b'a' + (n % 26) as u8) as char);
        n /= 26;
    }
    format!("dp_{kind}_{digits}")
}

/// The declared symbols of the pool, by what they are.
#[derive(Clone, Debug)]
pub struct Pool {
    /// An uninterpreted sort.
    pub sort: String,
    /// A datatype of lists of integers: `nil`, and `cons` with `head` and
    /// `tail`.
    pub list: String,
    pub nil: String,
    pub cons: String,
    pub head: String,
    pub tail: String,
    /// A parametric datatype with one constructor `wrap` and its selector
    /// `unwrap`.
    pub wrapped: String,
    pub wrap: String,
    pub unwrap: String,
    pub ints: [String; 2],
    pub reals: [String; 1],
    pub bools: [String; 2],
    pub elements: [String; 2],
    pub lists: [String; 1],
    /// A constant of the sort of wrapped integers.
    pub boxed: String,
    /// `Int -> Int`.
    pub successor: String,
    /// `Int Int -> Bool`.
    pub relation: String,
    /// The uninterpreted sort to `Bool`.
    pub predicate: String,
    /// `(Array Int Bool)`.
    pub array: String,
}

impl Pool {
    pub fn new() -> Pool {
        let f = |n| canonical('f', n);
        Pool {
            sort: canonical('s', 0),
            list: canonical('s', 1),
            wrapped: canonical('s', 2),
            nil: f(0),
            cons: f(1),
            head: f(2),
            tail: f(3),
            wrap: f(4),
            unwrap: f(5),
            ints: [f(6), f(7)],
            reals: [f(8)],
            bools: [f(9), f(10)],
            elements: [f(11), f(12)],
            lists: [f(13)],
            boxed: f(14),
            successor: f(15),
            relation: f(16),
            predicate: f(17),
            array: f(18),
        }
    }

    /// The declarations as a script of SMT-LIB, which a solver reads.
    pub fn script(&self) -> String {
        let Pool { sort, list, nil, cons, head, tail, wrapped, wrap, unwrap, .. } = self;
        let mut out = String::new();
        out.push_str(&format!("(declare-sort {sort} 0)\n"));
        out.push_str(&format!("(declare-datatypes (({list} 0)) ((({nil}) ({cons} ({head} Int) ({tail} {list})))))\n"));
        out.push_str(&format!("(declare-datatypes (({wrapped} 1)) ((par (v0_0) (({wrap} ({unwrap} v0_0))))))\n"));
        for name in &self.ints {
            out.push_str(&format!("(declare-const {name} Int)\n"));
        }
        for name in &self.reals {
            out.push_str(&format!("(declare-fun {name} () Real)\n"));
        }
        for name in &self.bools {
            out.push_str(&format!("(declare-const {name} Bool)\n"));
        }
        for name in &self.elements {
            out.push_str(&format!("(declare-const {name} {sort})\n"));
        }
        for name in &self.lists {
            out.push_str(&format!("(declare-const {name} {list})\n"));
        }
        out.push_str(&format!("(declare-const {} ({wrapped} Int))\n", self.boxed));
        out.push_str(&format!("(declare-fun {} (Int) Int)\n", self.successor));
        out.push_str(&format!("(define-fun {} ((v1_0 Int) (v1_1 Int)) Bool (< v1_0 v1_1))\n", self.relation));
        out.push_str(&format!("(declare-fun {} ({sort}) Bool)\n", self.predicate));
        out.push_str(&format!("(declare-const {} (Array Int Bool))\n", self.array));
        out
    }

    pub fn vocabulary(&self) -> Vocabulary {
        Vocabulary::of_script(self.script().as_bytes(), usize::MAX).expect("the pool is a script")
    }

    /// Every declared name.
    pub fn names(&self) -> Vec<String> {
        self.vocabulary().names().map(str::to_string).collect()
    }
}

impl Default for Pool {
    fn default() -> Pool {
        Pool::new()
    }
}

/// The logic of the pool.
pub const LOGIC: &str = "ALL";

/// The sorts that a base term can have.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Bool,
    Int,
    Real,
    Element,
    List,
}

fn weighted<T: std::fmt::Debug + 'static>(arms: Vec<(u32, BoxedStrategy<T>)>) -> BoxedStrategy<T> {
    proptest::strategy::Union::new_weighted(arms).boxed()
}

fn any_of<T: std::fmt::Debug + 'static>(arms: Vec<BoxedStrategy<T>>) -> BoxedStrategy<T> {
    proptest::strategy::Union::new(arms).boxed()
}

pub fn constant(name: &str) -> Term {
    Term::Apply(Identifier::simple(name), Vec::new())
}

pub fn apply(name: &str, arguments: Vec<Term>) -> Term {
    Term::Apply(Identifier::simple(name), arguments)
}

fn leaf(pool: &Pool, kind: Kind) -> BoxedStrategy<Term> {
    let of = |names: &[String]| proptest::sample::select(names.to_vec()).prop_map(|name| constant(&name));
    match kind {
        Kind::Bool => prop_oneof![of(&pool.bools), Just(constant("true")), Just(constant("false"))].boxed(),
        Kind::Int => prop_oneof![of(&pool.ints), (0u32..40).prop_map(|n| Term::Literal(n.to_string()))].boxed(),
        Kind::Real => prop_oneof![
            of(&pool.reals),
            (0u32..40, 0u32..10).prop_map(|(n, d)| Term::Literal(format!("{n}.{d}")))
        ]
        .boxed(),
        Kind::Element => of(&pool.elements).boxed(),
        Kind::List => prop_oneof![of(&pool.lists), Just(constant(&pool.nil))].boxed(),
    }
}

/// A ground term of the sort over the pool and the theories: well-sorted
/// by construction.
pub fn arb_term(pool: &Pool, kind: Kind, depth: u32) -> BoxedStrategy<Term> {
    if depth == 0 {
        return leaf(pool, kind);
    }
    let sub = |kind| arb_term(pool, kind, depth - 1);
    let several = |kind, least: usize| proptest::collection::vec(arb_term(pool, kind, depth - 1), least..least + 2);
    let named = |name: &str, arguments: BoxedStrategy<Vec<Term>>| {
        let name = name.to_string();
        arguments.prop_map(move |arguments| apply(&name, arguments)).boxed()
    };
    let pair = |a: Kind, b: Kind| (sub(a), sub(b)).prop_map(|(a, b)| vec![a, b]).boxed();
    let tester = |constructor: &str| {
        let function = Identifier { name: "is".to_string(), indices: vec![constructor.to_string()], sort: None };
        sub(Kind::List).prop_map(move |list| Term::Apply(function.clone(), vec![list])).boxed()
    };
    let ite = |kind| (sub(Kind::Bool), sub(kind), sub(kind)).prop_map(|(c, a, b)| apply("ite", vec![c, a, b])).boxed();
    let boxed = constant(&pool.boxed);
    let unwrapped = apply(&pool.unwrap, vec![boxed]);
    match kind {
        Kind::Bool => weighted(vec![
            (2, leaf(pool, kind)),
            (1, named("not", sub(Kind::Bool).prop_map(|t| vec![t]).boxed())),
            (1, named("and", several(Kind::Bool, 2).boxed())),
            (1, named("or", several(Kind::Bool, 2).boxed())),
            (1, named("=>", several(Kind::Bool, 2).boxed())),
            (1, named("xor", pair(Kind::Bool, Kind::Bool))),
            (1, named("=", pair(Kind::Int, Kind::Int))),
            (1, named("=", pair(Kind::Element, Kind::Element))),
            (1, named("=", pair(Kind::List, Kind::List))),
            (1, named("distinct", several(Kind::Int, 2).boxed())),
            (1, named("<", pair(Kind::Int, Kind::Int))),
            (1, named("<=", several(Kind::Int, 2).boxed())),
            (1, named(">=", pair(Kind::Real, Kind::Real))),
            (1, named(">", pair(Kind::Real, Kind::Real))),
            (1, named(&pool.relation, pair(Kind::Int, Kind::Int))),
            (1, named(&pool.predicate, sub(Kind::Element).prop_map(|t| vec![t]).boxed())),
            (1, named("select", sub(Kind::Int).prop_map({
                let array = constant(&pool.array);
                move |index| vec![array.clone(), index]
            }).boxed())),
            (1, tester(&pool.cons)),
            (1, tester(&pool.nil)),
            (1, ite(Kind::Bool)),
            (1, named("is_int", sub(Kind::Real).prop_map(|t| vec![t]).boxed())),
        ]),
        Kind::Int => weighted(vec![
            (2, leaf(pool, kind)),
            (1, named("+", several(Kind::Int, 2).boxed())),
            (1, named("-", sub(Kind::Int).prop_map(|t| vec![t]).boxed())),
            (1, named("-", pair(Kind::Int, Kind::Int))),
            (1, named("*", pair(Kind::Int, Kind::Int))),
            (1, named("div", pair(Kind::Int, Kind::Int))),
            (1, named("mod", pair(Kind::Int, Kind::Int))),
            (1, named("abs", sub(Kind::Int).prop_map(|t| vec![t]).boxed())),
            (1, named(&pool.successor, sub(Kind::Int).prop_map(|t| vec![t]).boxed())),
            (1, named(&pool.head, sub(Kind::List).prop_map(|t| vec![t]).boxed())),
            (1, named("to_int", sub(Kind::Real).prop_map(|t| vec![t]).boxed())),
            (1, ite(Kind::Int)),
            (1, Just(unwrapped).boxed()),
        ]),
        Kind::Real => weighted(vec![
            (2, leaf(pool, kind)),
            (1, named("+", several(Kind::Real, 2).boxed())),
            (1, named("-", sub(Kind::Real).prop_map(|t| vec![t]).boxed())),
            (1, named("*", pair(Kind::Real, Kind::Real))),
            (1, named("/", pair(Kind::Real, Kind::Real))),
            (1, named("to_real", sub(Kind::Int).prop_map(|t| vec![t]).boxed())),
        ]),
        Kind::Element => weighted(vec![
            (2, leaf(pool, kind)),
            (1, ite(Kind::Element)),
        ]),
        Kind::List => weighted(vec![
            (2, leaf(pool, kind)),
            (1, named(&pool.cons, pair(Kind::Int, Kind::List))),
            (1, named(&pool.tail, sub(Kind::List).prop_map(|t| vec![t]).boxed())),
        ]),
    }
}

/// Names in the naming styles of the symbols that the pinned Z3 and cvc5
/// introduce (`docs/formats/solver-names.toml`), and other names that no
/// vocabulary of Canonical_Names has.
pub fn arb_foreign_name() -> BoxedStrategy<String> {
    any_of(vec![
        (0u32..1000).prop_map(|n| format!("k!{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("x!{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("sk!{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("@quantifiers_skolemize_{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("@purify_{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("_let_{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("$x{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("?x{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("BOUND_VARIABLE_{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("_arg_{n}")).boxed(),
        (0u32..1000).prop_map(|n| format!("|@(list Int)_{n}|")).boxed(),
        (0u32..1000).prop_map(|n| format!("|elem!{n}|")).boxed(),
        (0u32..1000).prop_map(|n| format!("skolem_{n}")).boxed(),
        Just("x".to_string()).boxed(),
        // The form of a Canonical_Name that is not one of the pool.
        (1000usize..2000).prop_map(|n| canonical('f', n)).boxed(),
    ])
}

/// What a reader must say of a text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expected {
    /// The symbols that are neither of the pool nor of the theories.
    pub foreign: BTreeSet<String>,
    pub quantifier: bool,
    pub binder: bool,
    pub annotation: bool,
    pub free_variable: bool,
    pub well_sorted: bool,
    pub boolean: bool,
}

impl Expected {
    fn hygienic() -> Expected {
        Expected {
            foreign: BTreeSet::new(),
            quantifier: false,
            binder: false,
            annotation: false,
            free_variable: false,
            well_sorted: true,
            boolean: true,
        }
    }

    /// The text passes import hygiene.
    pub fn passes(&self) -> bool {
        *self == Expected::hygienic()
    }
}

/// What was put into a base text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fault {
    None,
    ForeignConstant,
    ForeignFunction,
    ForeignSort,
    Forall,
    Exists,
    Let,
    Match,
    Lambda,
    Annotation,
    FreeVariable,
    /// A well-sorted term whose sort is not `Bool`.
    NotBool,
    /// A term that has no sort.
    IllSorted,
}

/// A Lemma text that is a term of the grammar, with what a reader must say
/// of it for the pool.
#[derive(Clone, Debug)]
pub struct LemmaText {
    pub term: Term,
    pub fault: Fault,
    pub expected: Expected,
}

impl LemmaText {
    pub fn text(&self) -> String {
        self.term.print()
    }
}

fn and(a: Term, b: Term) -> Term {
    apply("and", vec![a, b])
}

fn int_sort() -> Sort {
    Sort::simple("Int")
}

/// A base term with one fault, or with none.
pub fn arb_lemma_with(pool: &Pool, fault: Fault) -> BoxedStrategy<LemmaText> {
    let base = arb_term(pool, Kind::Bool, 3);
    let int = arb_term(pool, Kind::Int, 2);
    let done = move |term: Term, expected: Expected| LemmaText { term, fault, expected };
    let pool = pool.clone();
    match fault {
        Fault::None => base.prop_map(move |term| done(term, Expected::hygienic())).boxed(),
        Fault::ForeignConstant | Fault::FreeVariable => (base, int, arb_foreign_name())
            .prop_map(move |(base, int, name)| {
                let term = and(base, apply("=", vec![constant(&name), int]));
                // A constant that nothing declares is a variable that
                // nothing binds; it has no sort.
                let expected = Expected {
                    foreign: BTreeSet::from([name]),
                    free_variable: true,
                    well_sorted: false,
                    boolean: false,
                    ..Expected::hygienic()
                };
                done(term, expected)
            })
            .boxed(),
        Fault::ForeignFunction => (base, int, arb_foreign_name())
            .prop_map(move |(base, int, name)| {
                let term = and(base, apply("=", vec![apply(&name, vec![int.clone()]), int]));
                let expected = Expected {
                    foreign: BTreeSet::from([name]),
                    well_sorted: false,
                    boolean: false,
                    ..Expected::hygienic()
                };
                done(term, expected)
            })
            .boxed(),
        Fault::ForeignSort => (base, arb_foreign_name())
            .prop_map(move |(base, name)| {
                let function = Identifier { name: pool.nil.clone(), indices: Vec::new(), sort: Some(Sort::simple(&name)) };
                let term = and(base, apply("=", vec![Term::Apply(function, Vec::new()), constant(&pool.nil)]));
                let expected = Expected {
                    foreign: BTreeSet::from([name]),
                    well_sorted: false,
                    boolean: false,
                    ..Expected::hygienic()
                };
                done(term, expected)
            })
            .boxed(),
        Fault::Forall | Fault::Exists => (base, int)
            .prop_map(move |(base, int)| {
                let binder = if fault == Fault::Forall { Binder::Forall } else { Binder::Exists };
                let body = apply("=", vec![constant("qv"), int]);
                let term = and(base, Term::Quantified(binder, vec![("qv".to_string(), int_sort())], Box::new(body)));
                done(term, Expected { quantifier: true, ..Expected::hygienic() })
            })
            .boxed(),
        Fault::Let => (base, int)
            .prop_map(move |(base, int)| {
                let body = apply("=", vec![constant("lv"), constant("lv")]);
                let term = and(base, Term::Let(vec![("lv".to_string(), int)], Box::new(body)));
                done(term, Expected { binder: true, ..Expected::hygienic() })
            })
            .boxed(),
        Fault::Match => base
            .prop_map(move |base| {
                let cases = vec![
                    (vec![pool.nil.clone()], constant("true")),
                    (vec![pool.cons.clone(), "mh".to_string(), "mt".to_string()], apply("=", vec![constant("mh"), constant("mh")])),
                ];
                let term = and(base, Term::Match(Box::new(constant(&pool.lists[0])), cases));
                // The sort check does not sort a `match`.
                done(term, Expected { binder: true, well_sorted: false, boolean: false, ..Expected::hygienic() })
            })
            .boxed(),
        Fault::Lambda => base
            .prop_map(move |base| {
                let lambda = Term::Quantified(Binder::Lambda, vec![("lx".to_string(), int_sort())], Box::new(constant("lx")));
                let term = and(base, apply("=", vec![lambda.clone(), lambda]));
                done(term, Expected { binder: true, well_sorted: false, boolean: false, ..Expected::hygienic() })
            })
            .boxed(),
        Fault::Annotation => (base, prop_oneof![Just(0), Just(1), Just(2)])
            .prop_map(move |(base, form)| {
                let attributes = match form {
                    0 => vec![(":named".to_string(), Some(Value::Atom("n1".to_string())))],
                    1 => vec![(
                        ":pattern".to_string(),
                        Some(Value::List(vec![Value::List(vec![Value::Atom("f".to_string()), Value::Atom("x".to_string())])])),
                    )],
                    _ => vec![(":lemma".to_string(), None), (":weight".to_string(), Some(Value::Atom("3".to_string())))],
                };
                let term = Term::Annotated(Box::new(base), attributes);
                done(term, Expected { annotation: true, ..Expected::hygienic() })
            })
            .boxed(),
        Fault::NotBool => prop_oneof![
            arb_term(&pool, Kind::Int, 2),
            arb_term(&pool, Kind::Real, 2),
            arb_term(&pool, Kind::Element, 2),
            arb_term(&pool, Kind::List, 2)
        ]
        .prop_map(move |term| done(term, Expected { boolean: false, ..Expected::hygienic() }))
        .boxed(),
        Fault::IllSorted => (base, int, arb_term(&pool, Kind::Element, 1), 0usize..7)
            .prop_map(move |(base, int, element, form)| {
                let wrong = match form {
                    // A Bool where an Int is expected, and the other way.
                    0 => apply("+", vec![base.clone(), int]),
                    1 => apply("and", vec![base.clone(), int]),
                    // Two sorts in one equation.
                    2 => apply("=", vec![int, element]),
                    // A declared function at a wrong sort, and with a
                    // wrong number of arguments.
                    3 => apply("=", vec![apply(&pool.successor, vec![element]), int]),
                    4 => apply(&pool.relation, vec![int]),
                    // Integers and reals in one sum.
                    5 => apply("<", vec![apply("+", vec![int, Term::Literal("1.5".to_string())]), Term::Literal("2.0".to_string())]),
                    // A constant that is applied.
                    _ => apply(&pool.bools[0], vec![int]),
                };
                let term = and(base, wrong);
                done(term, Expected { well_sorted: false, boolean: false, ..Expected::hygienic() })
            })
            .boxed(),
    }
}

pub const FAULTS: [Fault; 13] = [
    Fault::None,
    Fault::ForeignConstant,
    Fault::ForeignFunction,
    Fault::ForeignSort,
    Fault::Forall,
    Fault::Exists,
    Fault::Let,
    Fault::Match,
    Fault::Lambda,
    Fault::Annotation,
    Fault::FreeVariable,
    Fault::NotBool,
    Fault::IllSorted,
];

/// Lemma texts of every kind, the hygienic ones as often as all others
/// together.
pub fn arb_lemma(pool: &Pool) -> BoxedStrategy<LemmaText> {
    let pool = pool.clone();
    prop_oneof![
        arb_lemma_with(&pool, Fault::None),
        proptest::sample::select(FAULTS.to_vec()).prop_flat_map(move |fault| arb_lemma_with(&pool, fault)),
    ]
    .boxed()
}

/// A hygienic Lemma text of more than `limit` bytes.
pub fn arb_oversized(pool: &Pool, limit: usize) -> BoxedStrategy<String> {
    (arb_term(pool, Kind::Bool, 2), 1usize..40)
        .prop_map(move |(base, more)| {
            let mut arguments = vec![base, constant("true")];
            let mut term = apply("and", arguments.clone());
            while term.print().len() <= limit + more {
                arguments.push(constant("true"));
                term = apply("and", arguments.clone());
            }
            term.print()
        })
        .boxed()
}

/// Bytes that are no term of the vocabulary-independent Lemma grammar: a
/// term with a piece cut out or put in, a reserved word out of place, an
/// empty list, bytes after the term, a comment, bytes that are no text.
pub fn arb_no_term(pool: &Pool) -> BoxedStrategy<Vec<u8>> {
    let text = arb_term(pool, Kind::Bool, 2).prop_map(|t| apply("and", vec![t.clone(), t]).print());
    any_of(vec![
        text.clone().prop_map(|t| t[..t.len() - 1].as_bytes().to_vec()).boxed(),
        text.clone().prop_map(|t| format!("{t})").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("{t} ").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!(" {t}").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("{t} {t}").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} ())").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} (let))").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} (forall () true))").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} (! true))").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} let)").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} :named)").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} (:var 0))").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} ; a comment\n true)").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} |a\\b|)").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} 01)").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} #xg)").into_bytes()).boxed(),
        text.clone().prop_map(|t| format!("(and {t} \"open)").into_bytes()).boxed(),
        text.prop_map(|t| {
            let mut bytes = t.into_bytes();
            bytes.insert(5, 0xff);
            bytes
        }).boxed(),
        Just(Vec::new()).boxed(),
        Just(b"()".to_vec()).boxed(),
        Just(b"(".to_vec()).boxed(),
        Just(b")".to_vec()).boxed(),
    ])
}
