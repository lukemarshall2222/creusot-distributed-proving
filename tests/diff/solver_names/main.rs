// Feature: creusot-distributed-proving, Property 16: Canonical names mean identical declarations
// P-ID: P4.1.7, P4.1.19 (the Canonical_Name grammar against the names that the solvers make up)

//! The Canonical_Name grammar and the solver-introduced name patterns of
//! `docs/formats/solver-names.toml` (R4.1 criterion 9, AS-27).
//!
//! As languages: no string is a Canonical_Name and a match of a pattern,
//! or a Canonical_Name and the name of a bound variable of a canonical
//! formula; and no reserved word and no theory symbol is a
//! Canonical_Name.
//!
//! As a scan: the pinned Z3 and cvc5 run on generated Printed_Goals and
//! on the Printed_Goals of the CI corpus and print models, proofs,
//! Skolem reports and instantiation reports. Every name in these that
//! the Printed_Goal does not have and that is no theory symbol is a name
//! that the solver made up: it matches a pattern of the list, and it is
//! no Canonical_Name. And no source name of the Printed_Goal matches a
//! pattern (P4.1.19).
//!
//! The scan needs the pinned solvers of the development shell
//! (`DP_CREUSOT_HOME`). Without them it passes with a notice; with
//! `DP_REQUIRE_TOOLS` it fails.

use std::collections::{BTreeMap, BTreeSet};

use dp_canon::{
    canon::canonical_name,
    canonicalize,
    patterns::{Patterns, Regex, CANONICAL_NAME},
    script::{token, Token},
    theory, Input,
};
use dp_diff::{corpus_prints, solve, solvers};
use dp_testkit::gen::printed_goal::{arb_named_goal, arb_style, whole_pool, Style};
use proptest::{
    strategy::{Strategy, ValueTree},
    test_runner::{Config, TestRunner},
};

#[test]
fn no_canonical_name_is_a_word_of_a_theory_or_a_name_of_a_solver() {
    let grammar = Regex::parse(CANONICAL_NAME).unwrap();
    let patterns = Patterns::pinned().unwrap();
    assert!(patterns.pattern.iter().any(|p| p.solver == "z3") && patterns.pattern.iter().any(|p| p.solver == "cvc5"));
    for pattern in &patterns.pattern {
        let regex = Regex::parse(&pattern.regex).unwrap();
        assert!(!grammar.intersects(&regex), "a Canonical_Name matches `{}`", pattern.regex);
        // The comparison of two languages finds a common string where
        // there is one.
        assert!(regex.intersects(&regex), "`{}` matches nothing", pattern.regex);
    }
    for other in ["dp_.*", ".*", "dp_[a-z]_[a-z0-9]+", "[a-z_2-7]{57}"] {
        assert!(grammar.intersects(&Regex::parse(other).unwrap()), "{other}");
    }
    // The names of the bound variables of a canonical formula.
    assert!(!grammar.intersects(&Regex::parse("v[0-9]+_[0-9]+").unwrap()));
    for pattern in &patterns.pattern {
        assert!(!Regex::parse("v[0-9]+_[0-9]+").unwrap().intersects(&Regex::parse(&pattern.regex).unwrap()), "{}", pattern.regex);
    }
    let mut words = 0;
    for word in theory::words() {
        assert!(!grammar.is_match(word.as_bytes()) && canonical_name(word).is_none(), "{word}");
        words += 1;
    }
    assert!(words > 200, "{words} words");
}

/// The tokens of what a solver printed: comments and string literals
/// left out.
fn tokens(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let (mut out, mut at) = (Vec::new(), 0);
    while at < bytes.len() {
        match bytes[at] {
            b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' => at += 1,
            b';' => at = bytes[at..].iter().position(|b| *b == b'\n').map_or(bytes.len(), |n| at + n),
            b'"' => at = bytes[at + 1..].iter().position(|b| *b == b'"').map_or(bytes.len(), |n| at + n + 2),
            b'|' => {
                let end = bytes[at + 1..].iter().position(|b| *b == b'|').map_or(bytes.len(), |n| at + n + 2);
                out.push(text[at..end].to_string());
                at = end;
            }
            _ => {
                let end = bytes[at..].iter().position(|b| b" \t\r\n()\";|".contains(b)).map_or(bytes.len(), |n| at + n);
                out.push(text[at..end].to_string());
                at = end;
            }
        }
    }
    out
}

/// The forms `(head …)` at any depth of the text, with balanced
/// parentheses.
fn forms<'a>(text: &'a str, head: &str) -> Vec<&'a str> {
    let open = format!("({head} ");
    let mut out = Vec::new();
    let mut from = 0;
    while let Some(start) = text[from..].find(&open).map(|n| from + n) {
        let mut depth = 0;
        let mut end = text.len();
        for (k, b) in text.as_bytes()[start..].iter().enumerate() {
            match b {
                b'(' => depth += 1,
                b')' => {
                    depth -= 1;
                    if depth == 0 {
                        end = start + k + 1;
                        break;
                    }
                }
                _ => {}
            }
        }
        out.push(&text[start..end]);
        from = end.max(start + 1);
    }
    out
}

/// The parts of a solver's output in which every token that is not of
/// the Printed_Goal and not of a theory is a name that the solver made
/// up.
fn name_bearing(solver: &str, output: &str) -> String {
    let mut out = String::new();
    if solver == "z3" {
        // The declarations of the Skolem symbols before a proof, the
        // names of the shared subterms of a proof, the names of the
        // quantifiers that Z3 named, and a model.
        for declaration in forms(output, "declare-fun") {
            out.push_str(tokens(declaration).get(1).map_or("", String::as_str));
            out.push(' ');
        }
        for binding in output.split("(let ((").skip(1) {
            out.push_str(tokens(binding).first().map_or("", String::as_str));
            out.push(' ');
        }
        let all = tokens(output);
        for pair in all.windows(2) {
            if pair[0] == ":qid" || pair[0] == ":skolemid" {
                out.push_str(&pair[1]);
                out.push(' ');
            }
        }
        for definition in forms(output, "define-fun") {
            out.push_str(definition);
            out.push(' ');
        }
    } else {
        // Skolem reports, instantiation reports, a model, and the names
        // of the terms and steps of a proof.
        for head in ["skolem", "instantiations", "define-fun"] {
            for form in forms(output, head) {
                out.push_str(form);
                out.push(' ');
            }
        }
        for line in output.lines() {
            if ["(define ", "(assume ", "(assume-push ", "(step ", "(step-pop "].iter().any(|head| line.starts_with(head)) {
                out.push_str(tokens(line).get(1).map_or("", String::as_str));
                out.push(' ');
            }
        }
    }
    out
}

/// The made-up names of an output, each with the pattern it matches.
fn scan(solver: &str, input: &[u8], output: &str, patterns: &Patterns, found: &mut BTreeMap<(String, String), BTreeSet<String>>, what: &str) {
    let known: BTreeSet<String> = tokens(&String::from_utf8_lossy(input)).into_iter().collect();
    for name in tokens(&name_bearing(solver, output)) {
        let symbol = matches!(token(name.as_bytes()), Some(Token::Symbol | Token::Quoted));
        // Words of the reports themselves.
        let report = ["skolem", "instantiations", "define-fun", "declare-fun"].contains(&name.as_str());
        if !symbol || report || known.contains(&name) || theory::is_theory(&name) {
            continue;
        }
        assert!(canonical_name(&name).is_none(), "{what}: {solver} made up the Canonical_Name {name}");
        let pattern = patterns
            .pattern
            .iter()
            .find(|p| p.solver == solver && Regex::parse(&p.regex).unwrap().is_match(name.as_bytes()))
            .unwrap_or_else(|| panic!("{what}: the name `{name}` of {solver} matches no pattern of docs/formats/solver-names.toml"));
        found.entry((solver.to_string(), pattern.regex.clone())).or_default().insert(name);
    }
}

#[test]
fn every_name_that_a_pinned_solver_makes_up_matches_a_pattern() {
    let Some(solvers) = solvers() else { return };
    let patterns = Patterns::pinned().unwrap();
    let mut found = BTreeMap::new();
    let z3 = ["proof=true", "model=true", "-T:2"];
    let cvc5 = ["--tlimit=2000", "--produce-models", "--dump-models", "--dump-instantiations", "--dump-proofs"];

    // Generated Printed_Goals.
    let mut goals: Vec<_> = (0..6).map(|choice| (whole_pool(choice, choice), Style::PLAIN)).collect();
    let mut runner = TestRunner::new(Config::default());
    for _ in 0..dp_testkit::config::cases("solver_names", 30).cases {
        goals.push((arb_named_goal(), arb_style()).new_tree(&mut runner).unwrap().current());
    }
    for (goal, style) in &goals {
        let text = goal.text(style);
        let asked = format!("{text}(get-model)\n(get-proof)\n");
        scan("z3", text.as_bytes(), &solve(&solvers.z3, &z3, asked.as_bytes(), "names.smt2"), &patterns, &mut found, &text);
        scan("cvc5", text.as_bytes(), &solve(&solvers.cvc5, &cvc5, text.as_bytes(), "names.smt2"), &patterns, &mut found, &text);
    }
    let generated: BTreeSet<String> = found.keys().map(|(solver, _)| solver.clone()).collect();
    assert_eq!(generated.len(), 2, "names of both solvers on the generated Printed_Goals: {found:?}");

    // The CI corpus: each Printed_Goal before the solver of its Driver.
    let mut corpus = BTreeMap::new();
    for (file, text) in corpus_prints() {
        let input = Input { print: &text, partitions: &[], goal_path: &file, driver_hash: b"driver", pipeline_hash: b"pipeline" };
        let map = canonicalize(&input).unwrap_or_else(|e| panic!("{file}: {e}"));
        // P4.1.19.
        for (source, _) in map.names.keys() {
            assert!(patterns.matching(source).is_none(), "{file}: the source name {source} matches a pattern");
        }
        if map.logic.is_empty() {
            let asked = [&text[..], b"\n(get-model)\n(get-proof)\n"].concat();
            scan("z3", &text, &solve(&solvers.z3, &z3, &asked, "names.smt2"), &patterns, &mut corpus, &file);
        } else {
            // The logic `ALL_SUPPORTED` of the Driver is `ALL` for the pinned cvc5.
            let asked = String::from_utf8_lossy(&text).replacen("(set-logic ALL_SUPPORTED)", "(set-logic ALL)", 1);
            scan("cvc5", &text, &solve(&solvers.cvc5, &cvc5, asked.as_bytes(), "names.smt2"), &patterns, &mut corpus, &file);
        }
    }
    let on_corpus: BTreeSet<String> = corpus.keys().map(|(solver, _)| solver.clone()).collect();
    assert_eq!(on_corpus.len(), 2, "names of both solvers on the CI corpus: {:?}", corpus.keys());
    for (place, names) in [("generated Printed_Goals", &found), ("the CI corpus", &corpus)] {
        for ((solver, regex), names) in names {
            eprintln!("{place}: {} names of {solver} match `{regex}`, as {}", names.len(), names.iter().next().unwrap());
        }
    }
}
