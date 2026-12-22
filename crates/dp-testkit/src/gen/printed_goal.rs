//! Printed_Goals (`arb_printed_goal`; Properties 16 and 18): SMT-LIB
//! scripts as a Driver prints them, small and well sorted, so that the
//! pinned solvers read them too.
//!
//! A Printed_Goal is drawn from one pool of declarations. A declaration
//! of the pool has *variants*: other texts under the same source names.
//! Two variants of one *class* are the same declaration written in
//! another way (`declare-const` and `declare-fun` without arguments,
//! `declare-datatype` and `declare-datatypes`); two variants of different
//! classes are different declarations of one name (`c : Int` and
//! `c : Bool`). So for two Printed_Goals the generator knows, without the
//! Canonicalizer, which of their symbols have identical declarations
//! (R4.1): those of the same declaration whose `fingerprint` is the same.
//!
//! The pool has declared and defined sorts, a sort and a function of one
//! name, uninterpreted symbols of equal sorts, definitions with and
//! without recursion, a recursion group of functions and one of
//! datatypes, a datatype with a sort parameter, and a quoted name. The
//! Hypotheses have nested quantifiers, `let`, `match`, testers, patterns,
//! `:qid`, `:weight`, `:skolemid`, `:named` labels and references to
//! them, and a bound variable of the name of a declared symbol.
//!
//! One Printed_Goal has many texts: `Style` chooses the names of the
//! bound variables, whether the attributes other than patterns are
//! printed, whether the labels are printed or the references to them are
//! replaced by the labelled terms, and the comments and line breaks. The
//! canonical formulas are the same for all of them.

use std::collections::{BTreeMap, BTreeSet};

use proptest::prelude::*;

/// How the bound variables of a text are named.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bound {
    Short,
    Long,
    Quoted,
}

/// One way to print a Printed_Goal.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Style {
    pub bound: Bound,
    /// Whether `:qid`, `:weight` and `:skolemid` are printed.
    pub attributes: bool,
    /// Whether the labels are printed. Without them, every reference to
    /// a label is the labelled term.
    pub labels: bool,
    /// Comments that are no goal marker, and other line breaks.
    pub noise: bool,
}

impl Style {
    pub const PLAIN: Style = Style { bound: Bound::Short, attributes: true, labels: true, noise: false };

    /// The name of the bound variable `i`.
    pub fn var(&self, i: usize) -> String {
        match self.bound {
            Bound::Short => ["x", "y", "z", "n", "m", "r"][i % 6].to_string(),
            Bound::Long => format!("bv_{i}_"),
            Bound::Quoted => format!("|b {i}|"),
        }
    }

    /// The name of the variable `i` of a pattern of a `match`: no quoted
    /// one, which the pinned cvc5 does not read there.
    pub fn pattern_var(&self, i: usize) -> String {
        match self.bound {
            Bound::Quoted => format!("pb{i}"),
            _ => self.var(i),
        }
    }

    /// The attributes other than patterns, if they are printed.
    fn extra(&self, text: &str) -> String {
        if self.attributes { format!(" {text}") } else { String::new() }
    }

    /// `(! body attributes)`, or the body alone if nothing is printed.
    fn annotated(&self, body: &str, patterns: &str, extra: &str) -> String {
        let extra = self.extra(extra);
        match (patterns.is_empty(), extra.is_empty()) {
            (true, true) => body.to_string(),
            (true, false) => format!("(! {body}{extra})"),
            (false, _) => format!("(! {body} {patterns}{extra})"),
        }
    }
}

pub fn arb_style() -> impl Strategy<Value = Style> {
    (prop_oneof![Just(Bound::Short), Just(Bound::Long), Just(Bound::Quoted)], any::<bool>(), any::<bool>(), any::<bool>())
        .prop_map(|(bound, attributes, labels, noise)| Style { bound, attributes, labels, noise })
}

/// A variant of a declaration of the pool.
struct Variant {
    /// Variants of one class are one declaration.
    class: usize,
    /// The declarations of the pool that the text refers to.
    deps: &'static [usize],
    text: fn(&Style) -> String,
}

/// A declaration of the pool: one command, and the symbols that it
/// declares with the letters of their kinds (`s` a sort, `f` a function
/// or constant).
struct Decl {
    symbols: &'static [(&'static str, char)],
    variants: &'static [Variant],
}

macro_rules! fixed {
    ($class:expr, $deps:expr, $text:expr) => {
        Variant { class: $class, deps: &$deps, text: |_| $text.to_string() }
    };
}

const T: usize = 0;
const U: usize = 1;
const A: usize = 2;
const B: usize = 3;
const C: usize = 4;
const TF: usize = 5;
const F: usize = 6;
const P: usize = 7;
const Q: usize = 8;
const G: usize = 9;
const H: usize = 10;
const LST: usize = 11;
const LEN: usize = 12;
const EVEN: usize = 13;
const BOX: usize = 14;
const K: usize = 15;
const ARR: usize = 16;
const W: usize = 17;
const TREE: usize = 18;
const L: usize = 19;
const TR: usize = 20;
const SYN: usize = 21;
const S: usize = 22;
const ODD: usize = 23;

/// The pool. A declaration refers only to declarations before it.
const POOL: [Decl; 24] = [
    Decl { symbols: &[("t", 's')], variants: &[fixed!(0, [], "(declare-sort t 0)"), fixed!(1, [], "(define-sort t () Int)")] },
    Decl { symbols: &[("u", 's')], variants: &[fixed!(0, [], "(declare-sort u 0)")] },
    Decl { symbols: &[("a", 'f')], variants: &[fixed!(0, [T], "(declare-const a t)")] },
    Decl {
        symbols: &[("b", 'f')],
        variants: &[fixed!(0, [T], "(declare-const b t)"), fixed!(0, [T], "(declare-fun b () t)")],
    },
    Decl {
        symbols: &[("c", 'f')],
        variants: &[fixed!(0, [], "(declare-const c Int)"), fixed!(1, [], "(declare-const c Bool)")],
    },
    // A function of the name of a sort.
    Decl { symbols: &[("t", 'f')], variants: &[fixed!(0, [], "(declare-fun t (Int) Int)")] },
    Decl { symbols: &[("f", 'f')], variants: &[fixed!(0, [T], "(declare-fun f (t t) Bool)")] },
    Decl { symbols: &[("p", 'f')], variants: &[fixed!(0, [T], "(declare-fun p (t) Bool)")] },
    Decl { symbols: &[("q", 'f')], variants: &[fixed!(0, [], "(declare-fun q (Int) Bool)")] },
    Decl {
        symbols: &[("g", 'f')],
        variants: &[
            Variant { class: 0, deps: &[], text: |s| format!("(define-fun g (({x} Int) ({y} Int)) Int (+ {x} {y}))", x = s.var(0), y = s.var(1)) },
            Variant {
                class: 1,
                deps: &[],
                text: |s| format!("(define-fun g (({x} Int) ({y} Int)) Int (ite (< {x} {y}) {x} {y}))", x = s.var(0), y = s.var(1)),
            },
            Variant {
                class: 2,
                deps: &[],
                text: |s| {
                    format!("(define-fun g (({x} Int) ({y} Int)) Int (let (({z} (* {x} 2))) (+ {z} {y})))", x = s.var(0), y = s.var(1), z = s.var(2))
                },
            },
        ],
    },
    Decl {
        symbols: &[("h", 'f')],
        variants: &[
            Variant { class: 0, deps: &[G], text: |s| format!("(define-fun h (({x} Int)) Int (g {x} (g {x} 1)))", x = s.var(0)) },
            Variant { class: 1, deps: &[G], text: |s| format!("(define-fun h (({x} Int)) Int (g (g {x} 1) {x}))", x = s.var(0)) },
            Variant { class: 2, deps: &[G, TF], text: |s| format!("(define-fun h (({x} Int)) Int (+ (g {x} 1) (t {x})))", x = s.var(0)) },
        ],
    },
    Decl {
        symbols: &[("lst", 's'), ("nil", 'f'), ("cons", 'f'), ("head", 'f'), ("tail", 'f')],
        variants: &[
            fixed!(0, [], "(declare-datatypes ((lst 0)) (((nil) (cons (head Int) (tail lst)))))"),
            fixed!(0, [], "(declare-datatype lst ((nil) (cons (head Int) (tail lst))))"),
            fixed!(1, [T], "(declare-datatypes ((lst 0)) (((nil) (cons (head t) (tail lst)))))"),
        ],
    },
    Decl {
        symbols: &[("len", 'f')],
        variants: &[
            Variant {
                class: 0,
                deps: &[LST],
                text: |s| {
                    format!(
                        "(define-fun-rec len (({x} lst)) Int (match {x} ((nil 0) ((cons {y} {z}) (+ 1 (len {z}))))))",
                        x = s.var(0),
                        y = s.pattern_var(1),
                        z = s.pattern_var(2)
                    )
                },
            },
            Variant {
                class: 1,
                deps: &[LST],
                text: |s| format!("(define-fun-rec len (({x} lst)) Int (ite ((_ is nil) {x}) 0 (+ 1 (len (tail {x})))))", x = s.var(0)),
            },
        ],
    },
    Decl {
        symbols: &[("even", 'f'), ("odd", 'f')],
        variants: &[
            Variant {
                class: 0,
                deps: &[],
                text: |s| {
                    format!(
                        "(define-funs-rec ((even (({x} Int)) Bool) (odd (({y} Int)) Bool)) ((ite (<= {x} 0) true (odd (- {x} 1))) (ite (<= {y} 0) false (even (- {y} 1)))))",
                        x = s.var(0),
                        y = s.var(1)
                    )
                },
            },
            Variant {
                class: 1,
                deps: &[],
                text: |s| {
                    format!(
                        "(define-funs-rec ((even (({x} Int)) Bool) (odd (({y} Int)) Bool)) ((ite (<= {x} 0) true (odd (- {x} 1))) (ite (< {y} 1) false (even (- {y} 1)))))",
                        x = s.var(0),
                        y = s.var(1)
                    )
                },
            },
        ],
    },
    Decl {
        symbols: &[("box", 's'), ("mk", 'f'), ("get", 'f')],
        variants: &[Variant { class: 0, deps: &[], text: |s| format!("(declare-datatypes ((box 1)) ((par ({x}) ((mk (get {x}))))))", x = s.var(0)) }],
    },
    Decl {
        symbols: &[("k", 'f')],
        variants: &[fixed!(0, [BOX], "(declare-const k (box Int))"), fixed!(1, [BOX, T], "(declare-const k (box t))")],
    },
    Decl {
        symbols: &[("arr", 's')],
        variants: &[Variant { class: 0, deps: &[], text: |s| format!("(define-sort arr ({x}) (Array Int {x}))", x = s.var(0)) }],
    },
    Decl { symbols: &[("w", 'f')], variants: &[fixed!(0, [ARR], "(declare-const w (arr Bool))")] },
    Decl {
        symbols: &[
            ("tree", 's'),
            ("forest", 's'),
            ("leaf", 'f'),
            ("node", 'f'),
            ("kids", 'f'),
            ("fnil", 'f'),
            ("fcons", 'f'),
            ("fhd", 'f'),
            ("ftl", 'f'),
        ],
        variants: &[fixed!(
            0,
            [],
            "(declare-datatypes ((tree 0) (forest 0)) (((leaf) (node (kids forest))) ((fnil) (fcons (fhd tree) (ftl forest)))))"
        )],
    },
    Decl { symbols: &[("l", 'f')], variants: &[fixed!(0, [LST], "(declare-const l lst)")] },
    Decl { symbols: &[("tr", 'f')], variants: &[fixed!(0, [TREE], "(declare-const tr tree)")] },
    Decl { symbols: &[("syn", 's')], variants: &[fixed!(0, [U], "(define-sort syn () u)")] },
    Decl { symbols: &[("s", 'f')], variants: &[fixed!(0, [SYN], "(declare-const s syn)")] },
    Decl { symbols: &[("|odd name|", 'f')], variants: &[fixed!(0, [], "(declare-const |odd name| Int)")] },
];

/// A formula of the pool: the declarations that it needs, and its text.
struct Formula {
    needs: &'static [usize],
    text: fn(&Style) -> String,
}

macro_rules! formula {
    ($needs:expr, $text:expr) => {
        Formula { needs: &$needs, text: |_| $text.to_string() }
    };
}

const HYPOTHESES: [Formula; 14] = [
    formula!([P, A], "(p a)"),
    Formula {
        needs: &[F, A, B],
        text: |s| {
            let x = s.var(0);
            let body = s.annotated(&format!("(=> (f {x} a) (f {x} b))"), &format!(":pattern ((f {x} a))"), ":qid q1 :weight 3");
            format!("(forall (({x} t)) {body})")
        },
    },
    Formula {
        needs: &[Q, G],
        text: |s| {
            let (x, y, z) = (s.var(0), s.var(1), s.var(2));
            let inner = format!("(and (q (g {x} {y})) (forall (({z} Int)) (=> (< {z} {x}) (or (q {z}) (q {x})))))");
            format!("(forall (({x} Int)) (exists (({y} Int)) {}))", s.annotated(&inner, "", ":skolemid sk1"))
        },
    },
    Formula {
        needs: &[H],
        text: |s| {
            let (x, y) = (s.var(0), s.var(1));
            let body = s.annotated(&format!("(=> (= {x} {y}) (= (h {x}) (h {y})))"), &format!(":no-pattern (h {x})"), ":qid |a b|");
            format!("(forall (({x} Int) ({y} Int)) {body})")
        },
    },
    formula!([LEN, L], "(>= (len l) 0)"),
    Formula {
        needs: &[L],
        text: |s| format!("(match l ((nil true) ((cons {x} {y}) ((_ is nil) {y}))))", x = s.pattern_var(0), y = s.pattern_var(1)),
    },
    Formula {
        needs: &[EVEN, C],
        text: |s| format!("(let (({x} 4) ({y} (= c c))) (and {y} (even {x})))", x = s.var(0), y = s.var(1)),
    },
    formula!([K], "(and ((_ is mk) k) (= (mk (get k)) k))"),
    formula!([W], "(select w 0)"),
    formula!([TR], "(=> ((_ is node) tr) (not ((_ is fcons) (kids tr))))"),
    Formula { needs: &[S], text: |s| format!("(exists (({x} u)) (= {x} s))", x = s.var(0)) },
    Formula { needs: &[TF, A], text: |s| format!("(exists (({x} t)) (and (= {x} a) (= (t 1) (t 1))))", x = s.var(0)) },
    formula!([ODD, C], "(or (> |odd name| 0) (= c c))"),
    // A bound variable of the name of a declared symbol.
    formula!([Q, C], "(forall ((c Int)) (or (q c) (not (q c))))"),
];

/// A label: the Assertion that defines it (with `{}` where the label
/// goes around the labelled term), the labelled term, and an Assertion
/// that refers to it (with `{}` where the reference is).
struct Labelled {
    needs: &'static [usize],
    name: &'static str,
    term: &'static str,
    defines: &'static str,
    refers: &'static str,
}

const LABELS: [Labelled; 2] = [
    Labelled { needs: &[P, A], name: "lab1", term: "(p a)", defines: "{}", refers: "(or {} (not (p a)))" },
    Labelled { needs: &[G], name: "lab2", term: "(g 1 2)", defines: "(> {} 0)", refers: "(= {} (g 1 2))" },
];

const GOALS: [Formula; 5] = [
    formula!([P, A], "(not (=> (p a) (p a)))"),
    formula!([A, B], "(not (= a b))"),
    Formula { needs: &[Q], text: |s| format!("(not (forall (({x} Int)) (=> (q {x}) (q {x}))))", x = s.var(0)) },
    formula!([], "(not true)"),
    formula!([G], "(not (= (g 1 2) (g 1 2)))"),
];

/// Where the goal markers of a text are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Marker {
    /// Before the Negated_Goal_Assertion, as the Driver prints it. The
    /// flag: whether the line of the source position follows the marker.
    One(bool),
    /// Nowhere.
    Missing,
    /// Before the Negated_Goal_Assertion and before one more Assertion.
    Two,
    /// Before a command that is no Assertion, which stands before the
    /// Negated_Goal_Assertion.
    Misplaced,
}

/// A Printed_Goal of the pool.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrintedGoal {
    /// The declarations with the variant of each, by their place in the pool.
    pub decls: BTreeMap<usize, usize>,
    pub hypotheses: Vec<usize>,
    pub labels: Vec<usize>,
    pub goal: usize,
    pub marker: Marker,
    /// What decides the order of the commands, among the orders in which
    /// nothing is used before it is declared.
    pub order: Vec<u32>,
    pub logic: bool,
    pub goal_path: String,
    pub driver: Vec<u8>,
    pub pipeline: Vec<u8>,
}

enum Piece {
    Decl(usize),
    Hypothesis(usize),
    Defines(usize),
    Refers(usize),
    Goal,
}

impl PrintedGoal {
    fn pieces(&self) -> Vec<Piece> {
        let mut out: Vec<Piece> = self.decls.keys().map(|d| Piece::Decl(*d)).collect();
        out.extend(self.hypotheses.iter().map(|h| Piece::Hypothesis(*h)));
        for label in &self.labels {
            out.push(Piece::Defines(*label));
            out.push(Piece::Refers(*label));
        }
        out.push(Piece::Goal);
        out
    }

    /// The pieces in the order of the text: always the piece of the
    /// smallest key among those whose needs are printed.
    fn ordered(&self) -> Vec<Piece> {
        let mut rest: Vec<(u32, usize, Piece)> =
            self.pieces().into_iter().enumerate().map(|(i, piece)| (self.order.get(i).copied().unwrap_or(i as u32), i, piece)).collect();
        rest.sort_by_key(|(key, i, _)| (*key, *i));
        let mut printed = BTreeSet::new();
        let mut defined = BTreeSet::new();
        let mut out = Vec::new();
        while !rest.is_empty() {
            let ready = rest.iter().position(|(_, _, piece)| {
                let needs: &[usize] = match piece {
                    Piece::Decl(d) => POOL[*d].variants[self.decls[d]].deps,
                    Piece::Hypothesis(h) => HYPOTHESES[*h].needs,
                    Piece::Defines(l) => LABELS[*l].needs,
                    Piece::Refers(l) if defined.contains(l) => LABELS[*l].needs,
                    Piece::Refers(_) => return false,
                    Piece::Goal => GOALS[self.goal].needs,
                };
                needs.iter().all(|n| printed.contains(n))
            });
            let (_, _, piece) = rest.remove(ready.expect("the pool has no cycle, and every need is a declaration of the goal"));
            match &piece {
                Piece::Decl(d) => {
                    printed.insert(*d);
                }
                Piece::Defines(l) => {
                    defined.insert(*l);
                }
                _ => {}
            }
            out.push(piece);
        }
        out
    }

    /// The formulas of the Assertions in the order of the text, with
    /// whether each is the Negated_Goal_Assertion, and every label
    /// reference replaced by the labelled term if the style prints no
    /// labels.
    fn assertions(&self, style: &Style) -> Vec<(String, bool)> {
        self.ordered()
            .iter()
            .filter_map(|piece| match piece {
                Piece::Decl(_) => None,
                Piece::Hypothesis(h) => Some(((HYPOTHESES[*h].text)(style), false)),
                Piece::Defines(l) => {
                    let label = &LABELS[*l];
                    let inner = if style.labels { format!("(! {} :named {})", label.term, label.name) } else { label.term.to_string() };
                    Some((label.defines.replace("{}", &inner), false))
                }
                Piece::Refers(l) => {
                    let label = &LABELS[*l];
                    Some((label.refers.replace("{}", if style.labels { label.name } else { label.term }), false))
                }
                Piece::Goal => Some(((GOALS[self.goal].text)(style), true)),
            })
            .collect()
    }

    /// The text of the Printed_Goal in a style.
    pub fn text(&self, style: &Style) -> String {
        let mut out = String::new();
        if style.noise {
            out.push_str(";;; produced by a test\n");
        }
        if self.logic {
            out.push_str("(set-logic ALL)\n");
        }
        out.push_str("(set-info :smt-lib-version 2.6)\n");
        let mut assertions = self.assertions(style).into_iter();
        // With two markers, the second is before the first Assertion that
        // is not the goal; without such an Assertion, the goal is printed
        // twice.
        let mut second = self.marker == Marker::Two;
        for piece in self.ordered() {
            if let Piece::Decl(d) = piece {
                out.push_str(&(POOL[d].variants[self.decls[&d]].text)(style));
                out.push('\n');
                if style.noise {
                    out.push_str("; Goals are not marked by this line\n");
                }
                continue;
            }
            let (formula, goal) = assertions.next().expect("an Assertion for each piece that is no declaration");
            let marked = match (goal, self.marker) {
                (true, Marker::One(position)) => Some(position),
                (true, Marker::Two) => Some(true),
                (false, Marker::Two) if second => {
                    second = false;
                    Some(false)
                }
                (true, Marker::Misplaced) => {
                    out.push_str(";; Goal \"g\"\n(set-info :status unknown)\n");
                    None
                }
                _ => None,
            };
            if let Some(position) = marked {
                out.push_str(&format!(";; Goal \"{}\"\n", self.goal_path.replace('"', "'")));
                if position {
                    out.push_str(";; File \"lib.rs\", line 3, characters 4-9\n");
                }
            }
            if style.noise {
                out.push_str(&format!("(assert\n  {formula}   )\n\n"));
            } else {
                out.push_str(&format!("(assert {formula})\n"));
            }
            if goal && second && self.hypotheses.is_empty() && self.labels.is_empty() {
                out.push_str(&format!(";; Goal \"again\"\n(assert {formula})\n"));
            }
        }
        out.push_str("(check-sat)\n");
        out
    }

    /// Whether the text has exactly one Assertion in the goal marker form.
    pub fn well_marked(&self) -> bool {
        matches!(self.marker, Marker::One(_))
    }

    /// The formulas of the Hypotheses in a style, without labels: terms
    /// over the source names of the Printed_Goal.
    pub fn terms(&self, style: &Style) -> Vec<String> {
        let style = Style { labels: false, ..*style };
        self.assertions(&style).into_iter().map(|(formula, _)| formula).collect()
    }

    /// The place of the Negated_Goal_Assertion among the Assertions of
    /// the text (of the first of the two, if it is printed twice).
    pub fn goal_index(&self) -> usize {
        self.assertions(&Style::PLAIN).iter().position(|(_, goal)| *goal).expect("a goal")
    }

    /// The names of the labels of the text in a style that prints them.
    pub fn label_names(&self) -> Vec<&'static str> {
        self.labels.iter().map(|l| LABELS[*l].name).collect()
    }

    /// The number of Assertions of the text.
    pub fn assertion_count(&self) -> usize {
        let again = usize::from(self.marker == Marker::Two && self.hypotheses.is_empty() && self.labels.is_empty());
        self.hypotheses.len() + 2 * self.labels.len() + 1 + again
    }

    /// For every declared symbol, by source name and letter of the kind:
    /// what its declaration is. Two symbols of two Printed_Goals have
    /// identical declarations exactly if they have the same source name
    /// and kind and the same fingerprint: the same declarations of the
    /// pool, in variants of the same classes, are reached from them.
    pub fn fingerprints(&self) -> BTreeMap<(String, char), BTreeSet<(usize, usize)>> {
        let mut out = BTreeMap::new();
        for (d, variant) in &self.decls {
            let mut reached = BTreeSet::new();
            let mut work = vec![*d];
            while let Some(next) = work.pop() {
                let v = &POOL[next].variants[self.decls[&next]];
                if reached.insert((next, v.class)) {
                    work.extend(v.deps);
                }
            }
            let _ = variant;
            for (name, kind) in POOL[*d].symbols {
                out.insert((name.to_string(), *kind), reached.clone());
            }
        }
        out
    }
}

/// The declarations that `wanted` needs, each in the variant that
/// `choice` picks: a set closed under the needs of its variants.
fn closure(wanted: impl IntoIterator<Item = usize>, choice: &[usize]) -> BTreeMap<usize, usize> {
    let mut out = BTreeMap::new();
    let mut work: Vec<usize> = wanted.into_iter().collect();
    while let Some(d) = work.pop() {
        let variant = choice[d] % POOL[d].variants.len();
        if out.insert(d, variant).is_none() {
            work.extend(POOL[d].variants[variant].deps);
        }
    }
    out
}

pub fn arb_marker() -> impl Strategy<Value = Marker> {
    prop_oneof![
        8 => any::<bool>().prop_map(Marker::One),
        1 => Just(Marker::Missing),
        1 => Just(Marker::Two),
        1 => Just(Marker::Misplaced),
    ]
}

/// Printed_Goals with the markers that `marker` gives.
pub fn arb_printed_goal_with(marker: impl Strategy<Value = Marker>) -> impl Strategy<Value = PrintedGoal> {
    (
        (
            proptest::collection::vec(0..HYPOTHESES.len(), 0..7),
            proptest::sample::subsequence(vec![0usize, 1], 0..=2),
            0..GOALS.len(),
            proptest::collection::vec(0..POOL.len(), 0..5),
            proptest::collection::vec(0usize..6, POOL.len()),
        ),
        marker,
        proptest::collection::vec(any::<u32>(), 48),
        any::<bool>(),
        "[a-z]{1,6}(\\.[a-z]{1,6}){0,2}",
        0u8..3,
        0u8..3,
    )
        .prop_map(|((hypotheses, labels, goal, more, choice), marker, order, logic, goal_path, driver, pipeline)| {
            let wanted = hypotheses
                .iter()
                .flat_map(|h| HYPOTHESES[*h].needs)
                .chain(labels.iter().flat_map(|l| LABELS[*l].needs))
                .chain(GOALS[goal].needs)
                .copied()
                .chain(more);
            let decls = closure(wanted.collect::<Vec<_>>(), &choice);
            PrintedGoal {
                decls,
                hypotheses,
                labels,
                goal,
                marker,
                order,
                logic,
                goal_path,
                driver: vec![b'd', driver],
                pipeline: vec![b'p', pipeline],
            }
        })
}

/// Printed_Goals, most with one goal marker (`arb_printed_goal` of the
/// design's generator table).
pub fn arb_printed_goal() -> impl Strategy<Value = PrintedGoal> {
    arb_printed_goal_with(arb_marker())
}

/// Printed_Goals that have their names: one goal marker each.
pub fn arb_named_goal() -> impl Strategy<Value = PrintedGoal> {
    arb_printed_goal_with(any::<bool>().prop_map(Marker::One))
}

/// The number of declarations of the pool, and of the formulas.
pub const POOL_SIZE: (usize, usize, usize, usize) = (POOL.len(), HYPOTHESES.len(), LABELS.len(), GOALS.len());

/// A Printed_Goal with every declaration of the pool, in the variants
/// that `choice` picks, every Hypothesis and label, and the goal `goal`.
pub fn whole_pool(choice: usize, goal: usize) -> PrintedGoal {
    let picks = vec![choice; POOL.len()];
    PrintedGoal {
        decls: closure(0..POOL.len(), &picks),
        hypotheses: (0..HYPOTHESES.len()).collect(),
        labels: (0..LABELS.len()).collect(),
        goal: goal % GOALS.len(),
        marker: Marker::One(true),
        order: Vec::new(),
        logic: true,
        goal_path: "pool.whole".to_string(),
        driver: b"d".to_vec(),
        pipeline: b"p".to_vec(),
    }
}
