//! The declared Solver_Configurations and Portfolios of `dp.toml` against
//! the Lock_File and the pinned Why3 (R2.1 criteria 2 to 5). What is wrong
//! is dp-core's to decide (`validate_solvers`); this module finds the facts
//! for it and names the entries in the error.

use std::collections::BTreeMap;

use dp_core::config::{select_portfolio, validate_solvers, PortfolioFacts, SolverError, SolverFacts, Steps};
use dp_formats::{
    dptoml::{ProjectConfig, SolverOption},
    lockfile::LockFile,
    why3names::Why3Names,
};

/// Texts as numbers: equal numbers for equal texts, and only for those.
#[derive(Default)]
struct Numbers(BTreeMap<String, u64>);

impl Numbers {
    fn of(&mut self, text: String) -> u64 {
        let next = self.0.len() as u64;
        *self.0.entry(text).or_insert(next)
    }
}

/// What the pinned Why3 makes of the steps of a Transformation_Pipeline,
/// and the first step that is not one that it provides and that returns
/// one task.
fn steps<'a>(pipeline: &'a [String], why3: &Why3Names) -> (Steps, Option<&'a str>) {
    for step in pipeline {
        if why3.splitting.contains(step) {
            return (Steps::Splitting, Some(step));
        }
        if !why3.transformations.contains(step) {
            return (Steps::Unknown, Some(step));
        }
    }
    (Steps::Provided, None)
}

/// The declarations of a configuration, as dp-core reads them.
pub fn facts(config: &ProjectConfig, lock: &LockFile, why3: &Why3Names) -> (Vec<SolverFacts>, Vec<PortfolioFacts>) {
    let (mut names, mut portfolios, mut texts) = (Numbers::default(), Numbers::default(), Numbers::default());
    let solvers = config
        .solver
        .iter()
        .map(|s| SolverFacts {
            name: names.of(s.name.clone()),
            prover: texts.of(s.prover.clone()),
            version: texts.of(s.version.clone()),
            seed: s.seed,
            options: texts.of(format!("{:?}", s.options)),
            driver: texts.of(format!("{:?}", s.driver)),
            pipeline: texts.of(format!("{:?}", s.pipeline)),
            listed: !lock.listed(&s.prover, &s.version).is_empty(),
            driver_provided: s.driver.as_ref().is_none_or(|d| why3.drivers.contains(d)),
            steps: steps(&s.pipeline, why3).0,
        })
        .collect();
    let portfolios = config
        .portfolios
        .iter()
        .map(|p| PortfolioFacts {
            name: portfolios.of(p.name.clone()),
            members: p.solvers.iter().map(|n| names.of(n.clone())).collect(),
        })
        .collect();
    (solvers, portfolios)
}

/// The error of R2.1 criteria 3 to 5 for a declaration, which names every
/// entry that it is about.
fn shown(config: &ProjectConfig, why3: &Why3Names, error: SolverError) -> String {
    let solver = |k: usize| format!("[[solver]] number {} (dp.toml), name = {:?}", k + 1, config.solver[k].name);
    let portfolio = |k: usize| format!("[[portfolios]] number {} (dp.toml), name = {:?}", k + 1, config.portfolios[k].name);
    let member = |p: usize, m: usize| format!("{:?} at position {}", config.portfolios[p].solvers[m], m + 1);
    let step = |k: usize| steps(&config.solver[k].pipeline, why3).1.unwrap_or_default().to_string();
    match error {
        SolverError::NotListed { solver: k } => {
            let SolverOption { prover, version, .. } = &config.solver[k];
            format!("{}: the Lock_File lists no prover {prover:?} with version {version:?}", solver(k))
        }
        SolverError::UnknownDriver { solver: k } => format!(
            "{}: driver = {:?}: the pinned Why3 provides no such Driver",
            solver(k),
            config.solver[k].driver.as_deref().unwrap_or_default()
        ),
        SolverError::UnknownStep { solver: k } => {
            format!("{}: pipeline step {:?}: the pinned Why3 provides no such transformation without arguments", solver(k), step(k))
        }
        SolverError::SplittingStep { solver: k } => format!(
            "{}: pipeline step {:?}: a splitting transformation, which can return more than one task",
            solver(k),
            step(k)
        ),
        SolverError::SameSolverName { first, second } => {
            format!("{} and {}: two Solver_Configurations have one name", solver(first), solver(second))
        }
        SolverError::SamePortfolioName { first, second } => {
            format!("{} and {}: two Portfolios have one name", portfolio(first), portfolio(second))
        }
        SolverError::EmptyPortfolio { portfolio: k } => {
            format!("{}: a Portfolio has at least one member", portfolio(k))
        }
        SolverError::UnknownMember { portfolio: k, member: m } => {
            format!("{}: {}: no [[solver]] entry has this name", portfolio(k), member(k, m))
        }
        SolverError::SameMember { portfolio: k, first, second } => {
            format!("{}: {} and {}: one Solver_Configuration twice", portfolio(k), member(k, first), member(k, second))
        }
        SolverError::EqualMembers { portfolio: k, first, second } => format!(
            "{}: {} and {}: they are equal in prover, version, seed, options, driver and pipeline",
            portfolio(k),
            member(k, first),
            member(k, second)
        ),
    }
}

/// The members of the Session's Portfolio in Race order, which `selected`
/// names: the value of the portfolio option and how an error shows it.
/// None: portfolio racing is off. The declarations are checked either way.
pub fn portfolio<'a>(
    config: &'a ProjectConfig,
    selected: Option<(&str, &str)>,
    lock: &LockFile,
    why3: &Why3Names,
) -> Result<Vec<&'a SolverOption>, String> {
    let (solvers, portfolios) = facts(config, lock, why3);
    if let Some(error) = validate_solvers(&solvers, &portfolios) {
        return Err(shown(config, why3, error));
    }
    let Some((name, option)) = selected else { return Ok(Vec::new()) };
    // The number of the name among the Portfolios; one past them for a name
    // that none has.
    let number = config.portfolios.iter().position(|p| p.name == name).map_or(u64::MAX, |k| portfolios[k].name);
    let Some(k) = select_portfolio(&portfolios, number) else {
        return Err(format!("{option}: no [[portfolios]] entry has this name"));
    };
    let find = |n: &String| config.solver.iter().find(|s| &s.name == n).expect("validate_solvers found every member");
    Ok(config.portfolios[k].solvers.iter().map(find).collect())
}
