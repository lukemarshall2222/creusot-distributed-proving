//! Solver_Configurations and Portfolios that are not valid stop the Session
//! before a solver starts and leave the project as it is (R2.1 criteria 3 to
//! 5, P2.1.3), and portfolio racing without the cluster option warns and
//! proves on (R2.2 criterion 27, P2.2.18).
//!
//! A module of the suite `cluster`, whose stand-in solvers show whether a
//! solver starts.

use super::*;
use config::{change_nothing, dp_toml, Rejected};

/// The version that the Lock_File pins for a prover.
pub fn version(prover: &str) -> String {
    let lock = dp_formats::lockfile::LockFile::parse(include_str!("../../../deps/lock.toml")).unwrap();
    lock.tool.iter().find(|t| t.prover.as_deref() == Some(prover)).map_or_else(|| "1.0".into(), |t| t.version.clone())
}

/// A `[[solver]]` table for a pinned prover.
pub fn entry(name: &str, prover: &str, more: &str) -> String {
    format!("[[solver]]\nname = {name:?}\nprover = {prover:?}\nversion = {:?}\n{more}\n", version(prover))
}

/// A `[[portfolios]]` table.
pub fn declared(name: &str, solvers: &[&str]) -> String {
    format!("[[portfolios]]\nname = {name:?}\nsolvers = {solvers:?}\n")
}

#[test]
fn an_invalid_solver_configuration_changes_nothing() {
    let (a, b) = (entry("a", "alt-ergo", ""), entry("b", "z3", ""));
    let p = declared("p", &["a"]);
    let using = "[portfolio]\nuse = \"p\"\n";
    let cases = [
        // Criterion 3: a prover or a version that the Lock_File does not list.
        (format!("{using}{}{p}", entry("a", "cvc9", "")), "the Lock_File lists no prover \"cvc9\""),
        (format!("{using}{}{p}", a.replace(&version("alt-ergo"), "2.0.0")), "with version \"2.0.0\""),
        // Criterion 4: no configuration file at all; a name twice; an empty
        // Portfolio; a name that nothing declares.
        (format!("{using}{a}[[portfolios]]\nname = \"p\"\nsolvers = [\"a\"\n"), "at byte"),
        (format!("{using}{a}{}{p}", entry("a", "z3", "")), "two Solver_Configurations have one name"),
        (format!("{using}{a}{b}{p}{}", declared("p", &["b"])), "two Portfolios have one name"),
        (format!("{using}{a}{}", declared("p", &[])), "a Portfolio has at least one member"),
        (format!("{using}{a}{b}{}", declared("p", &["a", "c"])), "\"c\" at position 2: no [[solver]] entry has this name"),
        (format!("{using}{a}{}", declared("q", &["a"])), "portfolio.use (dp.toml) = \"p\": no [[portfolios]] entry has this name"),
        // A Driver and a step that Why3 does not provide, and a step that
        // splits: also when no Portfolio is chosen.
        (format!("{using}{}{p}", entry("a", "alt-ergo", "driver = \"alt_ergo_99\"")), "driver = \"alt_ergo_99\""),
        (format!("{using}{}{p}", entry("a", "alt-ergo", "pipeline = [\"no_such_step\"]")), "pipeline step \"no_such_step\""),
        (format!("{using}{}{p}", entry("a", "alt-ergo", "pipeline = [\"inline_trivial\", \"split_vc\"]")), "pipeline step \"split_vc\": a splitting transformation"),
        (entry("a", "alt-ergo", "pipeline = [\"split_vc\"]"), "a splitting transformation"),
        (format!("{using}{}{p}", entry("a", "alt-ergo", "seed = \"many\"")), "seed"),
        // Criterion 5: one name twice, and two names for one run.
        (format!("{using}{a}{b}{}", declared("p", &["a", "b", "a"])), "\"a\" at position 1 and \"a\" at position 3"),
        (format!("{using}{a}{}{}", entry("b", "alt-ergo", ""), declared("p", &["a", "b"])), "\"a\" at position 1 and \"b\" at position 2"),
        // R2.2 criterion 17.
        (format!("[portfolio]\nuse = \"p\"\ninvalid_answer = \"halt\"\n{a}{p}"), "halt"),
    ];
    let cases: Vec<Rejected> = cases.into_iter().map(|(text, expected)| (expected.to_string(), dp_toml(text))).collect();
    change_nothing("bad-solvers", cases);
}

/// P2.2.18: portfolio racing is on and there is no cluster option. One
/// warning at the start names the option and says that no Goal is a
/// Hard_Goal; the Session proves what it proves without a Portfolio.
#[test]
fn portfolio_racing_without_the_cluster_option_warns_and_proves_locally() {
    let Some(e) = env() else { return };
    let s = setup(&e, "no-cluster-portfolio");
    s.unmodelled("there is no Coordinator");
    fs::write(
        s.dir.join("dp.toml"),
        format!("[portfolio]\nuse = \"p\"\n{}{}", entry("a", "z3", ""), declared("p", &["a"])),
    )
    .unwrap();
    let out = Command::new(frontend())
        .args(["prove", "--no-autodetect", "--no-autoload", "-f", "arith.mlw"])
        .current_dir(&s.dir)
        .env("WHY3CONFIG", &e.why3_conf)
        .env("DP_WHY3FIND", &e.why3find)
        .env("DP_LOCK", &e.lock)
        .env_remove("DP_CLUSTER")
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    let warnings: Vec<&str> = stderr.lines().filter(|l| l.contains("warning")).collect();
    assert_eq!(warnings.len(), 1, "{stderr}");
    assert!(warnings[0].contains("cluster option") && warnings[0].contains("no Goal is classified as a Hard_Goal"), "{stderr}");
    assert!(stderr.contains("2 proved-standalone Verdicts (0 from Workers"), "{stderr}");
    fs::remove_dir_all(&s.dir).unwrap();
}

/// The lists that validation goes by are those of the Why3 that is
/// installed: its Drivers, and its transformations without the ones that
/// plugins add. Which of them split only Why3's library says
/// (deps/gen-why3-names.sh).
#[test]
fn the_names_are_those_of_the_installed_why3() {
    let Some(_) = env() else { return };
    let names = dp_formats::why3names::pinned();
    let why3 = |args: &[&str]| {
        let out = Command::new("why3").args(args).output().unwrap();
        assert!(out.status.success(), "{out:?}");
        String::from_utf8(out.stdout).unwrap()
    };
    let shown = why3(&["show", "--no-load-default-plugins", "transformations"]);
    let mut shown: Vec<&str> = shown.lines().filter(|l| !l.is_empty() && !l.starts_with(' ')).collect();
    shown.sort_unstable();
    let mut listed: Vec<&str> =
        [&names.transformations, &names.splitting, &names.with_arguments].into_iter().flatten().map(String::as_str).collect();
    listed.sort_unstable();
    assert_eq!(listed, shown);
    let data = why3(&["--print-datadir"]);
    let mut drivers: Vec<String> = fs::read_dir(Path::new(data.trim()).join("drivers"))
        .unwrap()
        .filter_map(|f| f.unwrap().file_name().to_string_lossy().strip_suffix(".drv").map(String::from))
        .collect();
    drivers.sort_unstable();
    assert_eq!(names.drivers, drivers);
}
