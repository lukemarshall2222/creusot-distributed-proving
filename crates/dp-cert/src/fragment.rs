//! Reading a certificate for the supported-fragment check (R5.2, R5.3
//! criterion 19): the commands of a CPC proof, and the rules that the
//! pinned signature declares, and for each assumption whether its formula
//! is closed and whether it stands in a scope.
//! `dp_core::fragment::fragment_ok` decides.
//!
//! The reader is strict, because what it lets through is run by the
//! checker as a script. A proof is a sequence of parenthesised commands
//! with nothing between them but white space. Anything else at the top
//! level, a comment anywhere, an unbalanced parenthesis or an unclosed
//! string makes the proof one that is not in the fragment.

use std::{collections::BTreeSet, fs, io, path::Path};

use dp_core::fragment::{fragment_ok, Command, CommandKind, Format};

use crate::proof::{self, Term};

/// One token of a script.
#[derive(Debug, PartialEq, Eq)]
enum Token<'a> {
    Open,
    Close,
    /// A symbol, keyword, number, string or quoted symbol, as written.
    Atom(&'a [u8]),
}

/// The tokens of a script; `None` if it has a comment, an unclosed string
/// or an unclosed quoted symbol.
fn tokens(text: &[u8]) -> Option<Vec<Token<'_>>> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < text.len() {
        match text[i] {
            b' ' | b'\t' | b'\n' | b'\r' => i += 1,
            b'(' => {
                out.push(Token::Open);
                i += 1;
            }
            b')' => {
                out.push(Token::Close);
                i += 1;
            }
            // A comment hides what follows from this reader; cvc5 prints none.
            b';' => return None,
            b'"' => {
                // A string ends at a quote that is not doubled.
                let start = i;
                i += 1;
                loop {
                    match text.get(i)? {
                        b'"' if text.get(i + 1) == Some(&b'"') => i += 2,
                        b'"' => break,
                        _ => i += 1,
                    }
                }
                i += 1;
                out.push(Token::Atom(&text[start..i]));
            }
            b'|' => {
                let start = i;
                i += 1;
                while *text.get(i)? != b'|' {
                    i += 1;
                }
                i += 1;
                out.push(Token::Atom(&text[start..i]));
            }
            _ => {
                let start = i;
                while i < text.len() && !matches!(text[i], b' ' | b'\t' | b'\n' | b'\r' | b'(' | b')' | b';' | b'"' | b'|') {
                    i += 1;
                }
                out.push(Token::Atom(&text[start..i]));
            }
        }
    }
    Some(out)
}

/// The term that the tokens of one balanced list are; `None` for a list
/// that is nested more deeply than a proof is read, and for an atom that
/// is not UTF-8.
fn term(tokens: &[Token<'_>]) -> Option<Term> {
    let mut open: Vec<Vec<Term>> = Vec::new();
    for token in tokens {
        let done = match token {
            Token::Open => {
                if open.len() + 1 >= proof::MAX_DEPTH {
                    return None;
                }
                open.push(Vec::new());
                continue;
            }
            Token::Close => Term::List(open.pop()?),
            Token::Atom(atom) => Term::Atom(std::str::from_utf8(atom).ok()?.to_string()),
        };
        match open.last_mut() {
            Some(items) => items.push(done),
            None => return Some(done),
        }
    }
    None
}

/// Whether the tokens of an `assume` or `assume-push` command are a name
/// and a closed formula (`proof::closed`).
fn assumes_closed(command: &[Token<'_>]) -> bool {
    match term(command) {
        Some(Term::List(items)) => items.len() == 3 && proof::closed(&items[2]),
        _ => false,
    }
}

/// The commands of a proof, with each step's rule looked up in `rules`,
/// and each assumption read: whether its formula is closed, and whether it
/// stands inside a scope. `None` if the text is no sequence of commands.
pub fn commands(proof: &[u8], rules: &BTreeSet<String>) -> Option<Vec<Command>> {
    let tokens = tokens(proof)?;
    let mut out = Vec::new();
    // The scopes that are open: one more after each `assume-push`, one
    // fewer after each `step-pop`.
    let mut scopes = 0usize;
    let mut i = 0;
    while i < tokens.len() {
        // A command opens at the top level and has a name.
        let start = i;
        if tokens[i] != Token::Open {
            return None;
        }
        let Some(Token::Atom(name)) = tokens.get(i + 1) else { return None };
        let kind = match *name {
            b"assume" => CommandKind::Assume,
            b"step" => CommandKind::Step,
            b"assume-push" => CommandKind::AssumePush,
            b"step-pop" => CommandKind::StepPop,
            _ => CommandKind::Other,
        };
        // The rule: the atom after the keyword `:rule` among the items of
        // the command itself. A command with two is malformed.
        let mut depth = 1usize;
        let mut rule: Option<&[u8]> = None;
        let mut named = 0;
        i += 2;
        while depth > 0 {
            match tokens.get(i)? {
                Token::Open => depth += 1,
                Token::Close => depth -= 1,
                Token::Atom(b":rule") if depth == 1 => {
                    named += 1;
                    rule = match tokens.get(i + 1) {
                        Some(Token::Atom(rule)) => Some(rule),
                        _ => None,
                    };
                }
                Token::Atom(_) => {}
            }
            i += 1;
        }
        let rule_pinned =
            named == 1 && rule.and_then(|r| std::str::from_utf8(r).ok()).is_some_and(|r| rules.contains(r));
        let assumption = matches!(kind, CommandKind::Assume | CommandKind::AssumePush);
        let closed = assumption && assumes_closed(&tokens[start..i]);
        let nested = scopes > 0;
        match kind {
            CommandKind::AssumePush => scopes += 1,
            CommandKind::StepPop => scopes = scopes.saturating_sub(1),
            _ => {}
        }
        out.push(Command { kind, rule_pinned, closed, nested });
    }
    Some(out)
}

/// Whether a CPC proof may be given to the checker: it reads as commands,
/// has at least one, and `fragment_ok` accepts them.
pub fn in_fragment(proof: &[u8], rules: &BTreeSet<String>) -> bool {
    in_fragment_of(Format::Cpc, proof, rules)
}

/// The same for a proof of either format, with the rules of that format.
pub fn in_fragment_of(format: Format, proof: &[u8], rules: &BTreeSet<String>) -> bool {
    commands(proof, rules).is_some_and(|commands| !commands.is_empty() && fragment_ok(format, &commands))
}

/// For the log, and no check: what keeps a proof out of the supported
/// fragment, by the first command that `command_ok` refuses. `None` for a
/// proof that `in_fragment_of` accepts.
pub fn banned(format: Format, proof: &[u8], rules: &BTreeSet<String>) -> Option<String> {
    let Some(tokens) = tokens(proof) else {
        return Some("it has a comment, an unclosed string or an unclosed quoted symbol".to_string());
    };
    let Some(commands) = commands(proof, rules) else {
        return Some("it is no sequence of commands".to_string());
    };
    if commands.is_empty() {
        return Some("it has no command".to_string());
    }
    let shown = |token: Option<&Token>| match token {
        Some(Token::Atom(atom)) => String::from_utf8_lossy(atom).chars().take(60).collect::<String>(),
        _ => String::new(),
    };
    // The place of each command's name: the token after an opening
    // parenthesis at the top level.
    let (mut depth, mut number, mut at) = (0usize, 0usize, 0usize);
    while at < tokens.len() {
        match tokens[at] {
            Token::Open => {
                if depth == 0 {
                    if !dp_core::fragment::command_ok(format, commands[number]) {
                        // Its rule, if it names one among its own items.
                        let (mut inner, mut k, mut rule) = (1usize, at + 1, None);
                        while inner > 0 && k < tokens.len() {
                            match tokens[k] {
                                Token::Open => inner += 1,
                                Token::Close => inner -= 1,
                                Token::Atom(b":rule") if inner == 1 && rule.is_none() => rule = Some(shown(tokens.get(k + 1))),
                                Token::Atom(_) => {}
                            }
                            k += 1;
                        }
                        let name = shown(tokens.get(at + 1));
                        return Some(match (commands[number].kind, rule) {
                            (CommandKind::Step | CommandKind::StepPop, Some(rule)) => format!(
                                "command {} is a `{name}` with the rule `{rule}`, which is no single rule of the pinned rules",
                                number + 1
                            ),
                            (CommandKind::Step | CommandKind::StepPop, None) => {
                                format!("command {} is a `{name}` without a rule", number + 1)
                            }
                            (CommandKind::Assume | CommandKind::AssumePush, _) if !commands[number].closed => format!(
                                "command {} is a `{name}` of a formula that is not closed: a variable that no binder of it binds, or a term that the checker computes",
                                number + 1
                            ),
                            (CommandKind::Assume, _) => {
                                format!("command {} is an `assume` inside a scope, where the checker does not compare it with the reference", number + 1)
                            }
                            _ => format!("command {} is `{name}`", number + 1),
                        });
                    }
                    number += 1;
                }
                depth += 1;
            }
            Token::Close => depth = depth.saturating_sub(1),
            Token::Atom(_) => {}
        }
        at += 1;
    }
    None
}

/// The rules that the signature files under `dir` declare: the names of
/// their `declare-rule` commands. The files are those whose hash the
/// Lock_File pins.
pub fn rules(dir: &Path) -> io::Result<BTreeSet<String>> {
    let mut out = BTreeSet::new();
    let mut pending = vec![dir.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            if fs::metadata(&path)?.is_dir() {
                pending.push(path);
            } else if path.extension().is_some_and(|e| e == "eo") {
                rules_of(&fs::read(&path)?, &mut out);
            }
        }
    }
    Ok(out)
}

/// The names after `(declare-rule` in a signature file. Signature files
/// have comments; a line is read up to its first `;`.
fn rules_of(text: &[u8], out: &mut BTreeSet<String>) {
    for line in String::from_utf8_lossy(text).lines() {
        let code = line.split(';').next().unwrap_or_default();
        let mut rest = code;
        while let Some(at) = rest.find("(declare-rule") {
            rest = &rest[at + "(declare-rule".len()..];
            let name: String = rest
                .trim_start()
                .chars()
                .take_while(|c| !c.is_whitespace() && !matches!(c, '(' | ')'))
                .collect();
            if rest.starts_with(char::is_whitespace) && !name.is_empty() {
                out.insert(name);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // Feature: creusot-distributed-proving, Property 25: Certificates stay inside the supported fragment
    // P-ID: P5.2.11, P5.3.1 (a proof with a banned command is not in the fragment)

    fn pinned() -> BTreeSet<String> {
        ["refl", "trans", "arith-elim-lt", "scope"].iter().map(|r| r.to_string()).collect()
    }

    const PROOF: &str = "(assume @p1 (> x 0))\n(step @p2 :rule refl :args (0))\n(assume-push @p3 (= x \"a ) b\"))\n\
(step-pop @p4 :rule scope :premises (@p2))\n(step @p5 false :rule trans :premises (@p1 @p4))\n";

    // What the log says of a refused proof names its first refused
    // command, and says nothing of a proof in the fragment.
    #[test]
    fn the_first_refused_command_is_named() {
        let rules = pinned();
        assert_eq!(banned(Format::Cpc, PROOF.as_bytes(), &rules), None);
        for (proof, expected) in [
            (format!("(define @t1 () (+ x 1))\n{PROOF}"), "command 1 is `define`"),
            (format!("{PROOF}(declare-rule mine () :conclusion false)\n"), "command 6 is `declare-rule`"),
            (PROOF.replace(":rule trans", ":rule mine"), "command 5 is a `step` with the rule `mine`"),
            (PROOF.replace(":rule scope ", ""), "command 4 is a `step-pop` without a rule"),
            (format!("{PROOF}; a comment\n"), "it has a comment"),
            (format!("{PROOF}x\n"), "it is no sequence of commands"),
            (String::new(), "it has no command"),
        ] {
            let said = banned(Format::Cpc, proof.as_bytes(), &rules);
            assert!(said.as_deref().is_some_and(|s| s.starts_with(expected)), "{proof:?}: {said:?}");
            assert!(!in_fragment(proof.as_bytes(), &rules));
        }
    }

    #[test]
    fn a_proof_of_the_four_commands_with_pinned_rules_is_in_the_fragment() {
        let read = commands(PROOF.as_bytes(), &pinned()).unwrap();
        assert_eq!(read.len(), 5);
        assert_eq!(read[2], Command { kind: CommandKind::AssumePush, rule_pinned: false, closed: true, nested: false });
        assert!(in_fragment(PROOF.as_bytes(), &pinned()));
        // On one line, and with other white space.
        assert!(in_fragment(PROOF.replace('\n', " ").as_bytes(), &pinned()));
        assert!(in_fragment(PROOF.replace('\n', "\r\n\t").as_bytes(), &pinned()));
    }

    #[test]
    fn every_command_that_changes_what_the_checker_accepts_is_banned() {
        let forged = "(declare-rule dp_bad () :conclusion false)\n(step @p1 false :rule dp_bad)\n";
        assert!(!in_fragment(forged.as_bytes(), &pinned()));
        // The rule alone, which the signature does not declare.
        assert!(!in_fragment(b"(step @p1 false :rule dp_bad)\n", &pinned()));
        for command in [
            "(declare-rule dp_bad () :conclusion false)",
            "(program p ((x Bool)) (Bool) Bool (((p x) x)))",
            "(declare-oracle-fun o (Int) Bool run)",
            "(include \"other.eo\")",
            "(reference \"other.smt2\")",
            "(reset)",
            "(exit)",
            "(set-option :x true)",
            "(define @t1 () (> x 0))",
            "(declare-const x Int)",
            "(declare-type T ())",
            "(define-fun f () Bool false)",
            "(assert false)",
            "(push)",
            "(echo \"correct\")",
            "()",
            "((step @p9 :rule refl))",
            "(anchor :step @p9)",
        ] {
            // Wherever it stands: first, last, and after a command on its line.
            for text in [format!("{command}\n{PROOF}"), format!("{PROOF}{command}\n"), PROOF.replacen('\n', &format!(" {command}\n"), 1)] {
                assert!(!in_fragment(text.as_bytes(), &pinned()), "{command}");
            }
        }
    }

    // Found 2026-12-22. The pinned checker says `correct` to each of the
    // two, for a satisfiable reference (`tests/certs/tamper/`): the first
    // assumes a free variable in a scope and generalises it with `cong`
    // under a binder; the second assumes inside a scope, where the checker
    // does not compare an `assume` with the reference.
    const FREE_VARIABLE: &str = include_str!("../../../tests/certs/tamper/forged/free-variable.cpc");
    const NESTED_ASSUME: &str = include_str!("../../../tests/certs/tamper/forged/nested-assume.cpc");

    fn all_rules(proof: &str) -> BTreeSet<String> {
        proof.split(":rule ").skip(1).map(|r| r.split([' ', ')']).next().unwrap().to_string()).collect()
    }

    #[test]
    fn an_assumption_about_a_free_variable_and_an_assume_inside_a_scope_are_banned() {
        // Every rule of the two is one of the signature: the rules are not
        // what keeps them out.
        let rules = all_rules(&format!("{FREE_VARIABLE}{NESTED_ASSUME}"));
        assert!(!in_fragment(FREE_VARIABLE.as_bytes(), &rules));
        assert!(banned(Format::Cpc, FREE_VARIABLE.as_bytes(), &rules).unwrap().starts_with("command 1 is a `assume-push` of a formula that is not closed"));
        assert!(!in_fragment(NESTED_ASSUME.as_bytes(), &rules));
        assert!(banned(Format::Cpc, NESTED_ASSUME.as_bytes(), &rules).unwrap().starts_with("command 3 is a `assume` of a formula that is not closed"));
        // The second with the constant in place of the variable, which is
        // what this program compared the assumption with: still inside a
        // scope.
        let constant = NESTED_ASSUME.replacen("(= (f (@var \"x\" Int)) 0))\n(step @p1", "(= (f x) 0))\n(step @p1", 1);
        assert_ne!(constant, NESTED_ASSUME);
        assert!(!in_fragment(constant.as_bytes(), &rules));
        assert!(banned(Format::Cpc, constant.as_bytes(), &rules).unwrap().starts_with("command 3 is an `assume` inside a scope"));
        // The same assumptions where they may stand: closed in a scope,
        // and outside every scope, before one and after it has closed.
        let read = |text: &str| commands(text.as_bytes(), &pinned()).unwrap();
        let ok = |text: &str| in_fragment(text.as_bytes(), &pinned());
        assert!(ok("(assume-push @a (forall (@list (@var \"b\" Bool)) (@var \"b\" Bool)))\n(step-pop @s :rule scope :premises (@a))"));
        assert!(ok("(assume @a (> x 0))\n(assume-push @b true)\n(step-pop @c :rule scope)\n(assume @d (> x 1))"));
        assert!(!ok("(assume @a (> x 0))\n(assume-push @b true)\n(assume @d (> x 1))\n(step-pop @c :rule scope)"));
        // Two scopes, one closed: still inside the other.
        assert!(!ok("(assume-push @a true)\n(assume-push @b true)\n(step-pop @c :rule scope)\n(assume @d (> x 1))"));
        assert!(ok("(assume-push @a true)\n(assume-push @b true)\n(step-pop @c :rule scope)\n(step-pop @e :rule scope)\n(assume @d (> x 1))"));
        let nested: Vec<bool> = read("(assume @a x)\n(assume-push @b true)\n(step @c :rule refl)\n(step-pop @d :rule scope)\n(step @e :rule refl)").iter().map(|c| c.nested).collect();
        assert_eq!(nested, [false, false, true, true, false]);
        // An assumption that has not its shape, or is too deep to read, is
        // not closed.
        for text in ["(assume @a)", "(assume @a x y)", "(assume-push @a)"] {
            assert!(!read(text)[0].closed, "{text}");
        }
        let deep = format!("(assume @a {}x{})", "(f ".repeat(proof::MAX_DEPTH), ")".repeat(proof::MAX_DEPTH));
        assert!(!read(&deep)[0].closed);
        // A step may name a variable: what follows from closed assumptions
        // holds of every value of it.
        assert!(ok("(step @p1 (= (@var \"x\" Int) (@var \"x\" Int)) :rule refl :args ((@var \"x\" Int)))"));
    }

    #[test]
    fn a_text_that_is_no_sequence_of_commands_is_not_in_the_fragment() {
        for text in [
            "",
            "   \n",
            "unsat\n(step @p1 :rule refl)\n",
            "(step @p1 :rule refl",
            "(step @p1 :rule refl))",
            "(step @p1 :rule refl) x",
            "(step @p1 :rule refl) ; (declare-rule dp_bad)\n",
            "(step @p1 :rule refl :args (\"unclosed))",
            "(step @p1 :rule refl :args (|unclosed))",
        ] {
            assert!(!in_fragment(text.as_bytes(), &pinned()), "{text:?}");
        }
    }

    #[test]
    fn the_rule_of_a_step_is_the_one_that_the_checker_reads() {
        let ok = |text: &str| in_fragment(text.as_bytes(), &pinned());
        assert!(ok("(step @p1 :rule refl)"));
        // No rule, a rule that is a list, two rules, and a rule keyword
        // that is deeper than the command or inside a string.
        assert!(!ok("(step @p1 false)"));
        assert!(!ok("(step @p1 :rule (refl))"));
        assert!(!ok("(step @p1 :rule)"));
        assert!(!ok("(step @p1 :rule refl :rule dp_bad)"));
        assert!(!ok("(step @p1 :rule dp_bad :rule refl)"));
        assert!(!ok("(step @p1 (:rule refl) :rule dp_bad)"));
        assert!(!ok("(step @p1 \":rule refl\" :rule dp_bad)"));
        assert!(!ok("(step @p1 |:rule refl| :rule dp_bad)"));
        assert!(ok("(step @p1 (= \":rule dp_bad\" x) :rule refl)"));
        assert!(ok("(step @p1 (f (:rule dp_bad)) :rule refl)"));
        // A string with a doubled quote does not end at it, wherever in
        // the proof it stands.
        assert!(ok("(step @p1 (= \"a\"\"b\" x) :rule refl)"));
        assert!(ok("(assume @p0 (= x 0))\n(step @p1 (= \"\"\"\" x) :rule refl)\n(step @p2 (= \"a\"\"\" \"\"\"b\") :rule trans)"));
        // Each alone, so that a reader that loses its place in one string
        // cannot find it again in the next: a string that is one quote, an
        // empty string, and an empty string before a closing parenthesis.
        assert!(ok("(step @p1 (= \"\"\"\" x) :rule refl)"));
        assert!(ok("(step @p1 (= \"\" x) :rule refl)"));
        assert!(ok("(step @p1 :rule refl :args (\"\"))"));
        assert!(!ok("(step @p1 :rule dp_bad :args (\"\" \":rule refl\"))"));
        assert!(!ok("(step @p1 (= \"a\"\" :rule refl) x\") :rule dp_bad)"));
        // The name of a step is no command name.
        assert!(!ok("(stepx @p1 :rule refl)"));
        assert!(!ok("(|step| @p1 :rule refl)"));
    }

    #[test]
    fn the_rules_are_those_that_the_signature_files_declare() {
        let dir = std::env::temp_dir().join(format!("dp-rules-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("rules")).unwrap();
        fs::write(dir.join("Cpc.eo"), "(include \"rules/A.eo\")\n; (declare-rule commented ())\n(declare-rule refl ((T Type))\n  :conclusion true)\n").unwrap();
        fs::write(dir.join("rules/A.eo"), "(declare-rule arith-elim-lt ()) (declare-rule\ttrans ())\n(declare-rules x)\n(program p ())\n").unwrap();
        fs::write(dir.join("rules/notes.txt"), "(declare-rule from_notes ())\n").unwrap();
        let found: Vec<String> = rules(&dir).unwrap().into_iter().collect();
        assert_eq!(found, ["arith-elim-lt", "refl", "trans"]);
        fs::remove_dir_all(dir).unwrap();
    }
}
