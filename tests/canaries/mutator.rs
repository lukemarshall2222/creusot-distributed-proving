//! The specification mutator (R7.5 criterion 1): from functions that meet
//! their contracts, functions that do not.
//!
//! Five operators, each of which gives a specification that the unchanged
//! body violates, with a witness that is found by running the body:
//!
//! - `flip`: the comparison of one postcondition is replaced by its
//!   opposite. The original holds at the sample arguments, so the mutated
//!   one does not.
//! - `shift`: one is added to the right side of a postcondition that is an
//!   equation.
//! - `drop`: the preconditions are removed. At the `bad` arguments the
//!   body overflows, which Creusot's proof of the function excludes. The
//!   witness is the failure of a process that calls it there (`call_bad`;
//!   the harness starts the process, so that the witness does not depend
//!   on whether a panic can be caught).
//! - `loop`: the comparison of a loop invariant is replaced by its
//!   opposite. The original holds when the loop is entered at the sample
//!   arguments, so the mutated one does not; the witness runs the body
//!   and evaluates the mutated invariant where Creusot must prove it.
//! - `type`: the comparison of a type invariant is replaced by its
//!   opposite, in a copy of the type that a copy of the function builds.
//!   The value built at the sample arguments satisfies the original
//!   invariant, so it violates the mutated one.
//!
//! Each mutant also has a witness in the form of R7.4 criterion 2
//! (`witnesses`): a function without parameters that fixes the model (the
//! sample arguments as definitions) and asserts that the mutated
//! specification is false there. Creusot's Goal for that function is the
//! Assertion with the model substituted; the harness accepts the witness
//! when the pinned Ethos accepts a CPC proof of it (`witness.rs`).

/// A function of the originals file.
struct Original {
    name: String,
    /// `(name, type)` of each parameter.
    params: Vec<(String, String)>,
    /// The line of the signature, and the lines of the body after it.
    signature: String,
    body: Vec<String>,
    requires: Vec<String>,
    ensures: Vec<String>,
    sample: Option<Vec<String>>,
    bad: Option<Vec<String>>,
    /// The type that the function returns, if the originals declare it
    /// with an invariant: its name and the invariant.
    built: Option<(String, String)>,
}

/// The text of a loop invariant, if the line is one.
fn invariant_of(line: &str) -> Option<&str> {
    line.trim_start().strip_prefix("#[invariant(").and_then(|s| s.strip_suffix(")]"))
}

fn arguments(text: &str) -> Vec<String> {
    text.trim().trim_start_matches('(').trim_end_matches(')').split(',').map(|a| a.trim().to_string()).collect()
}

fn parse(originals: &str) -> Vec<Original> {
    let mut out = Vec::new();
    let (mut requires, mut ensures, mut sample, mut bad) = (Vec::new(), Vec::new(), None, None);
    // The types with an invariant: `impl Invariant for T`, and the line
    // `pearlite! { ... }` of its body.
    let mut types: Vec<(String, String)> = Vec::new();
    let mut of_type: Option<String> = None;
    let mut lines = originals.lines();
    while let Some(line) = lines.next() {
        if let Some(name) = line.strip_prefix("impl Invariant for ").and_then(|s| s.strip_suffix(" {")) {
            of_type = Some(name.to_string());
        } else if let (Some(name), Some(spec)) =
            (&of_type, line.trim_start().strip_prefix("pearlite! { ").and_then(|s| s.strip_suffix(" }")))
        {
            types.push((name.clone(), spec.to_string()));
            of_type = None;
        } else if let Some(args) = line.strip_prefix("// sample:") {
            sample = Some(arguments(args));
        } else if let Some(args) = line.strip_prefix("// bad:") {
            bad = Some(arguments(args));
        } else if let Some(spec) = line.strip_prefix("#[requires(").and_then(|s| s.strip_suffix(")]")) {
            requires.push(spec.to_string());
        } else if let Some(spec) = line.strip_prefix("#[ensures(").and_then(|s| s.strip_suffix(")]")) {
            ensures.push(spec.to_string());
        } else if let Some(rest) = line.strip_prefix("pub fn ") {
            let (name, rest) = rest.split_once('(').expect("a parameter list");
            let params = rest
                .split_once(')')
                .expect("the end of the parameter list")
                .0
                .split(',')
                .filter(|p| !p.trim().is_empty())
                .map(|p| {
                    let (n, t) = p.split_once(':').expect("a typed parameter");
                    (n.trim().to_string(), t.trim().to_string())
                })
                .collect();
            let mut body = Vec::new();
            for l in lines.by_ref() {
                body.push(l.to_string());
                if l == "}" {
                    break;
                }
            }
            let built = line
                .split_once("-> ")
                .map(|(_, t)| t.trim_end_matches(" {").trim())
                .and_then(|t| types.iter().find(|(name, _)| name == t).cloned());
            out.push(Original {
                built,
                name: name.to_string(),
                params,
                signature: line.to_string(),
                body,
                requires: std::mem::take(&mut requires),
                ensures: std::mem::take(&mut ensures),
                sample: sample.take(),
                bad: bad.take(),
            });
        }
    }
    out
}

/// The comparison of a contract replaced by its opposite.
fn flip(spec: &str) -> Option<String> {
    [(" == ", " != "), (" >= ", " < "), (" <= ", " > ")]
        .iter()
        .find(|(from, _)| spec.contains(from))
        .map(|(from, to)| spec.replacen(from, to, 1))
}

/// A contract as a Rust expression over the parameters and `result`: an
/// integer view `x@` is `(x as i128)`.
fn executable(spec: &str) -> String {
    let mut out = String::new();
    let mut word = String::new();
    for c in spec.chars() {
        if c.is_alphanumeric() || c == '_' || c == ':' || c == '.' {
            word.push(c);
        } else if c == '@' {
            out.push_str(&format!("({word} as i128)"));
            word.clear();
        } else {
            out.push_str(&word);
            word.clear();
            out.push(c);
        }
    }
    out + &word
}

struct Mutant {
    id: String,
    function: String,
    operator: &'static str,
    source: String,
    witness: String,
    /// A function that only the witness calls, or nothing.
    helper: String,
    /// The body of the witness in the form of definitions and an
    /// assertion: statements that fix the model, and the specification
    /// that is false there.
    proof: (Vec<String>, String),
}

/// `let` statements that give the parameters the values `at`.
fn bindings(params: &[(String, String)], at: &[String]) -> Vec<String> {
    params.iter().zip(at).map(|((n, t), v)| format!("let {n}: {t} = {v};")).collect()
}

fn mutants(originals: &str) -> Vec<Mutant> {
    let mut out: Vec<Mutant> = Vec::new();
    for o in parse(originals) {
        let names: Vec<&str> = o.params.iter().map(|(n, _)| n.as_str()).collect();
        let call = |function: &str| format!("{function}({})", names.join(", "));
        // A copy of the function under the name of the mutant, with the
        // contracts given.
        let copy = |function: &str, requires: &[String], ensures: &[String], signature: &str, body: &[String]| {
            let mut source = String::new();
            for r in requires {
                source.push_str(&format!("#[requires({r})]\n"));
            }
            for e in ensures {
                source.push_str(&format!("#[ensures({e})]\n"));
            }
            source.push_str(&signature.replacen(&format!("pub fn {}(", o.name), &format!("pub fn {function}("), 1));
            source.push('\n');
            source.push_str(&body.join("\n"));
            source.push('\n');
            source
        };
        let next = |out: &Vec<Mutant>, tag: &str| {
            let id = format!("m{:02}", out.len() + 1);
            let function = format!("{id}_{}_{tag}", o.name);
            (id, function)
        };
        let header = |id: &str, operator: &str| format!("/// {id}: `{}`, operator `{operator}`.\n", o.name);
        if let Some(sample) = &o.sample {
            let fixed = bindings(&o.params, sample);
            for (i, e) in o.ensures.iter().enumerate() {
                let with = |mutated: &str| -> Vec<String> {
                    o.ensures.iter().enumerate().map(|(j, old)| if i == j { mutated.to_string() } else { old.clone() }).collect()
                };
                let mut post = |operator: &'static str, tag: String, mutated: String| {
                    let (id, function) = next(&out, &tag);
                    let source = header(&id, operator) + &copy(&function, &o.requires, &with(&mutated), &o.signature, &o.body);
                    // The body run at the sample arguments, and the mutated
                    // postcondition evaluated on what it returned.
                    let witness =
                        format!("{{ {} let result = {}; !({}) }}", fixed.join(" "), call(&function), executable(&mutated));
                    // The same on the original, whose contract Creusot proves.
                    let mut model = fixed.clone();
                    model.push(format!("let result = {};", call(&o.name)));
                    out.push(Mutant { id, function, operator, source, witness, helper: String::new(), proof: (model, mutated) });
                };
                if let Some(flipped) = flip(e) {
                    post("flip", format!("flip{}", i + 1), flipped);
                }
                if e.contains(" == ") {
                    post("shift", format!("shift{}", i + 1), format!("{e} + 1"));
                }
            }
            // The loop invariants of the body, one mutant for each.
            for (at, line) in o.body.iter().enumerate() {
                let Some(flipped) = invariant_of(line).and_then(flip) else { continue };
                let (id, function) = next(&out, "loop");
                let indent = &line[..line.len() - line.trim_start().len()];
                let mut body = o.body.clone();
                body[at] = format!("{indent}#[invariant({flipped})]");
                let source = header(&id, "loop") + &copy(&function, &o.requires, &o.ensures, &o.signature, &body);
                // The body with the mutated invariant evaluated where it
                // must hold: when the loop is entered, and at the end of
                // every iteration. The loop ends at the first line after
                // its head that closes a block at the head's depth.
                let check = format!("if !({}) {{ return true; }}", executable(&flipped));
                let end = (at + 2..o.body.len())
                    .find(|&l| o.body[l] == format!("{indent}}}"))
                    .expect("the end of the loop");
                let mut traced = vec![format!(
                    "#[cfg(not(creusot))]\n#[allow(clippy::all, unused_parens, unused_must_use, path_statements)]\nfn {function}_violated({}) -> bool {{",
                    o.params.iter().map(|(n, t)| format!("{n}: {t}")).collect::<Vec<_>>().join(", ")
                )];
                for (l, text) in o.body.iter().enumerate().take(o.body.len() - 1) {
                    if l == at {
                        traced.push(format!("{indent}{check}"));
                    } else if l == end {
                        traced.push(format!("{indent}    {check}"));
                        traced.push(text.clone());
                    } else if l + 2 == o.body.len() {
                        // The value of the body is not that of the trace.
                        traced.push(format!("{text};"));
                    } else {
                        traced.push(text.clone());
                    }
                }
                traced.push("    false\n}\n".to_string());
                let witness = format!("{function}_violated({})", sample.join(", "));
                // The state in which the loop is entered: the statements
                // of the body before the invariant.
                let mut model = fixed.clone();
                model.extend(o.body[..at].iter().map(|l| l.trim().to_string()));
                out.push(Mutant { id, function, operator: "loop", source, witness, helper: traced.join("\n"), proof: (model, flipped) });
            }
            // The invariant of the type that the function builds.
            if let Some((built, flipped)) = o.built.as_ref().and_then(|(t, spec)| Some((t, flip(spec)?))) {
                let (id, function) = next(&out, "type");
                let mutated = format!("M{}{built}", &id[1..]);
                let renamed = |text: &str| text.replace(&format!("{built}("), &format!("{mutated}(")).replace(&format!("-> {built} "), &format!("-> {mutated} "));
                let body: Vec<String> = o.body.iter().map(|l| renamed(l)).collect();
                // The postconditions speak of the fields only, so they
                // stand for the copy of the type as they are.
                let source = format!(
                    "/// The type `{built}` with its invariant mutated, for {id}.\npub struct {mutated}(pub u32);\n\n\
                     impl Invariant for {mutated} {{\n    #[logic(open)]\n    fn invariant(self) -> bool {{\n        pearlite! {{ {flipped} }}\n    }}\n}}\n\n"
                ) + &header(&id, "type")
                    + &copy(&function, &o.requires, &o.ensures, &renamed(&o.signature), &body);
                let on_result = flipped.replace("self.", "result.");
                let witness =
                    format!("{{ {} let result = {}; !({}) }}", fixed.join(" "), call(&function), executable(&on_result));
                let mut model = fixed.clone();
                model.push(format!("let result = {};", call(&o.name)));
                out.push(Mutant { id, function, operator: "type", source, witness, helper: String::new(), proof: (model, on_result) });
            }
        }
        if let (Some(bad), false) = (&o.bad, o.requires.is_empty()) {
            let (id, function) = next(&out, "drop");
            let source = header(&id, "drop") + &copy(&function, &[], &o.ensures, &o.signature, &o.body);
            let witness = format!("{function}({})", bad.join(", "));
            // The precondition that was lost is false at the bad arguments.
            let lost = o.requires.iter().map(|r| format!("({r})")).collect::<Vec<_>>().join(" && ");
            out.push(Mutant { id, function, operator: "drop", source, witness, helper: String::new(), proof: (bindings(&o.params, bad), lost) });
        }
    }
    out
}

/// The text of `creusot/witnesses.rs` for the text of
/// `creusot/originals.rs`: for the mutant `mNN` the function `wNN`, whose
/// Goal is that the mutated specification is false at the model.
pub fn witnesses(originals: &str) -> String {
    let mut out = String::from(
        "//! The witnesses of the mutants in the form of definitions (R7.4\n\
         //! criterion 2): each function fixes a model and asserts that the\n\
         //! mutated specification is false there. Generated: do not edit;\n\
         //! `cargo run -p dp-canaries --example bless` rewrites this file.\n\n\
         #![allow(unused_mut, unused_variables)]\n\nuse crate::originals::*;\nuse creusot_std::prelude::*;\n",
    );
    for m in mutants(originals) {
        out.push_str(&format!("\n/// The witness of {}: `{}`.\npub fn w{}() {{\n", m.id, m.function, &m.id[1..]));
        for statement in &m.proof.0 {
            out.push_str(&format!("    {statement}\n"));
        }
        out.push_str(&format!("    proof_assert! {{ !({}) }};\n}}\n", m.proof.1));
    }
    out
}

/// The text of `creusot/mutants.rs` for the text of `creusot/originals.rs`.
pub fn generate(originals: &str) -> String {
    let mutants = mutants(originals);
    let mut out = String::from(
        "//! Canary functions that the specification mutator wrote from\n\
         //! `originals.rs`. Generated: do not edit; `cargo run -p dp-canaries\n\
         //! --example bless` rewrites this file.\n\n#[allow(unused_imports)]\nuse crate::originals::*;\nuse creusot_std::prelude::*;\n",
    );
    for m in &mutants {
        out.push('\n');
        out.push_str(&m.source);
        if !m.helper.is_empty() {
            out.push('\n');
            out.push_str(&m.helper);
        }
    }
    out.push_str("\n/// Identifier, function and operator of every mutant.\n#[cfg(not(creusot))]\npub const MUTANTS: &[(&str, &str, &str)] = &[\n");
    for m in &mutants {
        out.push_str(&format!("    (\"{}\", \"{}\", \"{}\"),\n", m.id, m.function, m.operator));
    }
    out.push_str(
        "];\n\n/// Whether the mutant's contract is violated at its recorded arguments,\n\
         /// by running its body.\n#[cfg(not(creusot))]\n#[allow(clippy::all, unused_parens)]\npub fn witness(id: &str) -> Option<bool> {\n    Some(match id {\n",
    );
    for m in mutants.iter().filter(|m| m.operator != "drop") {
        out.push_str(&format!("        \"{}\" => {},\n", m.id, m.witness));
    }
    out.push_str(
        "        _ => return None,\n    })\n}\n\n\
         /// Calls a mutant of the operator `drop` at arguments that violate the\n\
         /// precondition that it lost. The call does not return: the body overflows.\n\
         #[cfg(not(creusot))]\npub fn call_bad(id: &str) {\n    match id {\n",
    );
    for m in mutants.iter().filter(|m| m.operator == "drop") {
        out.push_str(&format!("        \"{}\" => {{\n            {};\n        }}\n", m.id, m.witness));
    }
    out.push_str("        _ => {}\n    }\n}\n");
    out
}
