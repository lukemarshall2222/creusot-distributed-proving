//! Solver_Configurations and Portfolios that are not valid stop the Session
//! before a solver starts and leave the project as it is (R2.1 criteria 3 to
//! 5, P2.1.3). The cases are those that the format has today; the pinned
//! version, the option list, the Driver and the Transformation_Pipeline come
//! with task 19.1, and an entry that names one is an error until then.
//!
//! A module of the suite `cluster`, whose stand-in solvers show whether a
//! solver starts.

use super::*;
use config::{change_nothing, dp_toml, Rejected};

fn entry(name: &str, prover: &str, more: &str) -> String {
    format!("[[solver]]\nname = {name:?}\nprover = {prover:?}\n{more}\n")
}

#[test]
fn an_invalid_solver_configuration_changes_nothing() {
    let (a, b) = (entry("a", "alt-ergo", ""), entry("b", "z3", ""));
    let cases = [
        // Criterion 3: a prover that is not there.
        (entry("a", "cvc9", "") + "[portfolio]\nrace = [\"a\"]\n", "portfolio member a: cvc9 is not a prover of the project"),
        // Criterion 4: no configuration file at all, two of one name, an
        // empty Portfolio, a name that nothing declares.
        (format!("{a}[portfolio]\nrace = [\"a\"\n"), "dp.toml"),
        (format!("{a}{}[portfolio]\nrace = [\"a\"]\n", entry("a", "z3", "")), "every member is the name of one [[solver]] entry"),
        (format!("{a}[portfolio]\nrace = []\n"), "a Portfolio has at least one member"),
        (format!("{a}{b}[portfolio]\nrace = [\"a\", \"c\"]\n"), "[\"a\", \"c\"]"),
        // A Transformation_Pipeline, with a splitting transformation.
        (entry("a", "alt-ergo", "pipeline = [\"split_vc\"]") + "[portfolio]\nrace = [\"a\"]\n", "pipeline"),
        (entry("a", "alt-ergo", "seed = \"many\""), "seed"),
        // Criterion 5: the same name twice.
        (format!("{a}{b}[portfolio]\nrace = [\"a\", \"b\", \"a\"]\n"), "no name is there twice"),
    ];
    let cases: Vec<Rejected> = cases.into_iter().map(|(text, expected)| (expected.to_string(), dp_toml(text))).collect();
    change_nothing("bad-solvers", cases);
}
