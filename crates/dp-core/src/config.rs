//! Validation of the project configuration (R1.1 criterion 6, R1.6
//! criterion 7; design: `validate_config`) and of the Solver_Configurations
//! and Portfolios that it declares (R2.1 criteria 2 to 5).
//!
//! The shell reads `dp.toml` and the environment, computes the facts that
//! need parsing (whether the cluster address is well formed), and passes
//! the values here. A Session starts no solver unless this function accepts
//! its configuration.

#[allow(unused_imports)] // `Int` is used by logic functions only
use creusot_std::logic::Int;
use creusot_std::prelude::{Clone, DeepModel, PartialEq, *};

/// The largest number of Jobs that race on one prover call. A working
/// bound, not a proposal for an open parameter.
pub const MAX_SEEDS: u64 = 64;

/// The largest certificate that a Session may be configured to take, in
/// megabytes. A working bound, as `MAX_SEEDS`.
pub const MAX_PROOF_MEGABYTES: u64 = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct Settings {
    /// The cluster option is set.
    pub cluster: bool,
    /// Its value is a well-formed address (the shell's address parser).
    pub address_ok: bool,
    /// The registry and the operator's verification key are given.
    pub registry_given: bool,
    /// The address of the Lemma_Pool is given.
    pub pool_given: bool,
    pub local_jobs: u64,
    pub seeds: u64,
    /// Number of members of the Session's Portfolio; zero: portfolio racing
    /// is off. Without the cluster option it stays unused, which is a
    /// warning and no error (R2.2 criterion 27). What its declaration has to
    /// satisfy is `validate_solvers`'s to decide.
    pub portfolio: u64,
    /// The first pass goes to the Cluster.
    pub fast_remote: bool,
    /// Zero: the Coordinator's silence is not watched.
    pub silence_limit: u64,
    pub beat_period: u64,
    /// Certification is on.
    pub certify: bool,
    /// The checker and its signature files are named.
    pub checker_given: bool,
    pub certify_all: bool,
    /// The largest certificate that the Session takes, in megabytes.
    pub proof_megabytes: u64,
    /// A time limit of the checker is set, and it is positive.
    pub check_limit_given: bool,
    pub check_limit: u64,
    /// The bounded tracing retention setting is chosen, with this many
    /// records.
    pub trace_bounded: bool,
    pub trace_keep: u64,
    /// A Local_Fast_Pass time budget is configured, in microseconds
    /// (R1.2 criterion 5).
    pub fast_budget_given: bool,
    pub fast_budget: u64,
    /// The two sharing options (R4.2 criterion 8).
    pub within_goal_sharing: bool,
    pub cross_goal_sharing: bool,
    /// The `partitioning` option (R3.5 criterion 10).
    pub partitioning: bool,
}

/// What is wrong with a configuration; each names one option.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum ConfigError {
    /// The cluster address is not `HOST:PORT`.
    ClusterAddress,
    /// The cluster option needs the registry and the operator key.
    ClusterRegistry,
    /// At least one local solver process.
    LocalJobs,
    /// Between 1 and `MAX_SEEDS` Jobs per prover call.
    Seeds,
    /// A race of several seeds needs the Cluster.
    SeedsWithoutCluster,
    /// A Portfolio has at most `MAX_SEEDS` members and is not combined with
    /// the seeds option.
    PortfolioUse,
    /// The first pass can go to the Cluster only if there is one.
    FirstPassWithoutCluster,
    /// The heartbeat period is positive, and two heartbeats fit into the
    /// silence limit, so one lost heartbeat is not a lost Cluster.
    HeartbeatMargin,
    /// Certification needs the checker and its signature files.
    Certification,
    /// Certifying every proof needs certification to be on.
    CertifyAll,
    /// A certificate has between 1 and `MAX_PROOF_MEGABYTES` megabytes.
    ProofSize,
    /// A time limit of the checker is positive.
    CheckLimit,
    /// The bounded retention setting keeps at least one record.
    TraceRetention,
    /// The Local_Fast_Pass time budget is a positive duration (R1.2
    /// criterion 7).
    FastPassBudget,
    /// Cross-goal sharing needs within-goal sharing (R4.2 criterion 8).
    CrossGoalWithoutWithinGoal,
    /// Cross-goal sharing is not part of this build: the option cannot be
    /// on.
    SharingNotBuilt,
    /// Within-goal sharing needs the Cluster and its Lemma_Pool (R3.1
    /// criterion 1).
    SharingWithoutPool,
    /// Partitioning needs the Cluster, which runs the Jobs of the
    /// Partitions, and certification, which gives a partitioned Goal its
    /// only proof label (R3.5 criterion 2).
    PartitioningNeeds,
}

#[logic(open)]
pub fn valid(s: Settings) -> bool {
    pearlite! {
        (s.cluster ==> s.address_ok && s.registry_given)
        && s.local_jobs@ >= 1
        && 1 <= s.seeds@ && s.seeds@ <= MAX_SEEDS@
        && (s.seeds@ > 1 ==> s.cluster)
        && (s.portfolio@ > 0 ==> s.portfolio@ <= MAX_SEEDS@ && s.seeds@ == 1)
        && (s.fast_remote ==> s.cluster)
        && (s.cluster && s.silence_limit@ > 0 ==>
              s.beat_period@ >= 1 && 2 * s.beat_period@ <= s.silence_limit@)
        && (s.certify ==> s.checker_given)
        && (s.certify_all ==> s.certify)
        && (s.certify ==> 1 <= s.proof_megabytes@ && s.proof_megabytes@ <= MAX_PROOF_MEGABYTES@)
        && (s.certify && s.check_limit_given ==> s.check_limit@ >= 1)
        && (s.trace_bounded ==> s.trace_keep@ >= 1)
        && (s.fast_budget_given ==> s.fast_budget@ >= 1)
        && !s.cross_goal_sharing
        && (s.within_goal_sharing ==> s.cluster && s.pool_given)
        && (s.partitioning ==> s.cluster && s.certify)
    }
}

/// Accepts a configuration or names the first option that is wrong.
#[ensures((result == None) == valid(*s))]
pub fn validate_config(s: &Settings) -> Option<ConfigError> {
    if s.cluster && !s.address_ok {
        return Some(ConfigError::ClusterAddress);
    }
    if s.cluster && !s.registry_given {
        return Some(ConfigError::ClusterRegistry);
    }
    if s.local_jobs < 1 {
        return Some(ConfigError::LocalJobs);
    }
    if s.seeds < 1 || s.seeds > MAX_SEEDS {
        return Some(ConfigError::Seeds);
    }
    if s.seeds > 1 && !s.cluster {
        return Some(ConfigError::SeedsWithoutCluster);
    }
    if s.portfolio > 0 && (s.portfolio > MAX_SEEDS || s.seeds != 1) {
        return Some(ConfigError::PortfolioUse);
    }
    if s.fast_remote && !s.cluster {
        return Some(ConfigError::FirstPassWithoutCluster);
    }
    if s.cluster && s.silence_limit > 0 && (s.beat_period < 1 || s.beat_period > s.silence_limit / 2) {
        return Some(ConfigError::HeartbeatMargin);
    }
    if s.certify && !s.checker_given {
        return Some(ConfigError::Certification);
    }
    if s.certify_all && !s.certify {
        return Some(ConfigError::CertifyAll);
    }
    if s.certify && (s.proof_megabytes < 1 || s.proof_megabytes > MAX_PROOF_MEGABYTES) {
        return Some(ConfigError::ProofSize);
    }
    if s.certify && s.check_limit_given && s.check_limit < 1 {
        return Some(ConfigError::CheckLimit);
    }
    if s.trace_bounded && s.trace_keep < 1 {
        return Some(ConfigError::TraceRetention);
    }
    if s.fast_budget_given && s.fast_budget < 1 {
        return Some(ConfigError::FastPassBudget);
    }
    if s.cross_goal_sharing && !s.within_goal_sharing {
        return Some(ConfigError::CrossGoalWithoutWithinGoal);
    }
    if s.cross_goal_sharing {
        return Some(ConfigError::SharingNotBuilt);
    }
    if s.within_goal_sharing && !(s.cluster && s.pool_given) {
        return Some(ConfigError::SharingWithoutPool);
    }
    if s.partitioning && !(s.cluster && s.certify) {
        return Some(ConfigError::PartitioningNeeds);
    }
    None
}

// ---- Solver_Configurations and Portfolios (R2.1) ----------------------------

/// What the pinned Why3 makes of the steps of a Transformation_Pipeline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum Steps {
    /// It provides every step, and each returns exactly one task.
    Provided,
    /// It does not provide one of them.
    Unknown,
    /// It provides them, and one can return more than one task (R1.3
    /// criterion 10).
    Splitting,
}

/// A declared Solver_Configuration. The shell numbers the texts: two fields
/// have one number exactly when their texts are equal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub struct SolverFacts {
    pub name: u64,
    pub prover: u64,
    pub version: u64,
    pub seed: Option<u64>,
    /// The whole option list.
    pub options: u64,
    pub driver: u64,
    /// The whole Transformation_Pipeline.
    pub pipeline: u64,
    /// The Lock_File lists the prover with this version.
    pub listed: bool,
    /// The pinned Why3 provides the Driver.
    pub driver_provided: bool,
    pub steps: Steps,
}

/// A declared Portfolio: its name, and the names that it lists, in order.
#[derive(Clone, Debug, PartialEq, Eq, DeepModel)]
pub struct PortfolioFacts {
    pub name: u64,
    pub members: Vec<u64>,
}

/// What is wrong with the declarations. The numbers are positions: of a
/// Solver_Configuration, of a Portfolio, and within a Portfolio.
#[derive(Clone, Copy, Debug, PartialEq, Eq, DeepModel)]
pub enum SolverError {
    /// The Lock_File does not list the prover and version (criterion 3).
    NotListed { solver: usize },
    UnknownDriver { solver: usize },
    UnknownStep { solver: usize },
    SplittingStep { solver: usize },
    /// Two Solver_Configurations of one name.
    SameSolverName { first: usize, second: usize },
    /// Two Portfolios of one name.
    SamePortfolioName { first: usize, second: usize },
    EmptyPortfolio { portfolio: usize },
    /// A name that no Solver_Configuration declares.
    UnknownMember { portfolio: usize, member: usize },
    /// One name twice in a Portfolio (criterion 5).
    SameMember { portfolio: usize, first: usize, second: usize },
    /// Two members that differ in nothing but their names (criterion 5).
    EqualMembers { portfolio: usize, first: usize, second: usize },
}

/// The tuples `(prover, version, seed, options, driver, pipeline)` are equal.
#[logic(open)]
pub fn same_tuple(a: SolverFacts, b: SolverFacts) -> bool {
    pearlite! {
        a.prover == b.prover && a.version == b.version && a.seed == b.seed
        && a.options == b.options && a.driver == b.driver && a.pipeline == b.pipeline
    }
}

/// A Solver_Configuration that some Session may run.
#[logic(open)]
pub fn solver_ok(s: SolverFacts) -> bool {
    pearlite! { s.listed && s.driver_provided && s.steps == Steps::Provided }
}

/// No two Solver_Configurations have one name.
#[logic(open)]
pub fn solver_names_distinct(s: Seq<SolverFacts>) -> bool {
    pearlite! { forall<i, j> 0 <= i && i < j && j < s.len() ==> s[i].name != s[j].name }
}

/// No two Portfolios have one name.
#[logic(open)]
pub fn portfolio_names_distinct(p: Seq<PortfolioFacts>) -> bool {
    pearlite! { forall<i, j> 0 <= i && i < j && j < p.len() ==> p[i].name != p[j].name }
}

/// A Portfolio of the declared Solver_Configurations `s` (P2.1.4): it has a
/// member, every member is declared, and no two are equal by name or by
/// tuple.
#[logic(open)]
pub fn portfolio_ok(s: Seq<SolverFacts>, members: Seq<u64>) -> bool {
    pearlite! {
        members.len() >= 1
        && (forall<m> 0 <= m && m < members.len()
              ==> exists<i> 0 <= i && i < s.len() && s[i].name == members[m])
        && (forall<a, b> 0 <= a && a < b && b < members.len() ==> members[a] != members[b])
        && (forall<a, b, i, j> 0 <= a && a < b && b < members.len()
              && 0 <= i && i < s.len() && 0 <= j && j < s.len()
              && s[i].name == members[a] && s[j].name == members[b]
              ==> !same_tuple(s[i], s[j]))
    }
}

/// The declarations that R2.1 criteria 3 to 5 accept.
#[logic(open)]
pub fn declarations_ok(s: Seq<SolverFacts>, p: Seq<PortfolioFacts>) -> bool {
    pearlite! {
        (forall<i> 0 <= i && i < s.len() ==> solver_ok(s[i]))
        && solver_names_distinct(s)
        && portfolio_names_distinct(p)
        && (forall<k> 0 <= k && k < p.len() ==> portfolio_ok(s, p[k].members@))
    }
}

#[ensures(result == (a == b))]
fn same_seed(a: Option<u64>, b: Option<u64>) -> bool {
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

#[ensures(result == same_tuple(*a, *b))]
fn equal_runs(a: &SolverFacts, b: &SolverFacts) -> bool {
    a.prover == b.prover
        && a.version == b.version
        && same_seed(a.seed, b.seed)
        && a.options == b.options
        && a.driver == b.driver
        && a.pipeline == b.pipeline
}

/// The position of the Solver_Configuration with this name.
#[ensures(match result {
    Some(k) => k@ < solvers@.len() && solvers[k@].name == name,
    None => forall<i> 0 <= i && i < solvers@.len() ==> solvers[i].name != name,
})]
fn find_solver(solvers: &[SolverFacts], name: u64) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= solvers@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> solvers[i].name != name)]
    while k < solvers.len() {
        if solvers[k].name == name {
            return Some(k);
        }
        k += 1;
    }
    None
}

/// Each Solver_Configuration on its own.
#[ensures((result == None) == forall<i> 0 <= i && i < solvers@.len() ==> solver_ok(solvers[i]))]
fn check_each(solvers: &[SolverFacts]) -> Option<SolverError> {
    let mut k = 0;
    #[invariant(k@ <= solvers@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> solver_ok(solvers[i]))]
    while k < solvers.len() {
        if !solvers[k].listed {
            return Some(SolverError::NotListed { solver: k });
        }
        if !solvers[k].driver_provided {
            return Some(SolverError::UnknownDriver { solver: k });
        }
        match solvers[k].steps {
            Steps::Provided => {}
            Steps::Unknown => return Some(SolverError::UnknownStep { solver: k }),
            Steps::Splitting => return Some(SolverError::SplittingStep { solver: k }),
        }
        k += 1;
    }
    None
}

#[ensures((result == None) == solver_names_distinct(solvers@))]
fn check_solver_names(solvers: &[SolverFacts]) -> Option<SolverError> {
    let mut b = 0;
    #[invariant(b@ <= solvers@.len())]
    #[invariant(forall<i, j> 0 <= i && i < j && j < b@ ==> solvers[i].name != solvers[j].name)]
    while b < solvers.len() {
        let mut a = 0;
        #[invariant(a@ <= b@)]
        #[invariant(forall<i> 0 <= i && i < a@ ==> solvers[i].name != solvers[b@].name)]
        while a < b {
            if solvers[a].name == solvers[b].name {
                return Some(SolverError::SameSolverName { first: a, second: b });
            }
            a += 1;
        }
        b += 1;
    }
    None
}

#[ensures((result == None) == portfolio_names_distinct(portfolios@))]
fn check_portfolio_names(portfolios: &[PortfolioFacts]) -> Option<SolverError> {
    let mut b = 0;
    #[invariant(b@ <= portfolios@.len())]
    #[invariant(forall<i, j> 0 <= i && i < j && j < b@ ==> portfolios[i].name != portfolios[j].name)]
    while b < portfolios.len() {
        let mut a = 0;
        #[invariant(a@ <= b@)]
        #[invariant(forall<i> 0 <= i && i < a@ ==> portfolios[i].name != portfolios[b@].name)]
        while a < b {
            if portfolios[a].name == portfolios[b].name {
                return Some(SolverError::SamePortfolioName { first: a, second: b });
            }
            a += 1;
        }
        b += 1;
    }
    None
}

/// The Portfolio at position `portfolio`, whose members these are.
#[requires(solver_names_distinct(solvers@))]
#[ensures((result == None) == portfolio_ok(solvers@, members@))]
fn check_members(solvers: &[SolverFacts], portfolio: usize, members: &Vec<u64>) -> Option<SolverError> {
    if members.is_empty() {
        return Some(SolverError::EmptyPortfolio { portfolio });
    }
    // Where each member is declared.
    let mut at: Vec<usize> = Vec::new();
    let mut b = 0;
    #[invariant(b@ <= members@.len() && at@.len() == b@)]
    #[invariant(forall<m> 0 <= m && m < b@ ==> at[m]@ < solvers@.len() && solvers[at[m]@].name == members[m])]
    #[invariant(forall<x, y> 0 <= x && x < y && y < b@
        ==> members[x] != members[y] && !same_tuple(solvers[at[x]@], solvers[at[y]@]))]
    while b < members.len() {
        let k = match find_solver(solvers, members[b]) {
            Some(k) => k,
            None => return Some(SolverError::UnknownMember { portfolio, member: b }),
        };
        let mut a = 0;
        #[invariant(a@ <= b@)]
        #[invariant(forall<x> 0 <= x && x < a@
            ==> members[x] != members[b@] && !same_tuple(solvers[at[x]@], solvers[k@]))]
        while a < b {
            if members[a] == members[b] {
                return Some(SolverError::SameMember { portfolio, first: a, second: b });
            }
            if equal_runs(&solvers[at[a]], &solvers[k]) {
                return Some(SolverError::EqualMembers { portfolio, first: a, second: b });
            }
            a += 1;
        }
        at.push(k);
        b += 1;
    }
    proof_assert! { forall<m, i> 0 <= m && m < members@.len() && 0 <= i && i < solvers@.len()
        && solvers[i].name == members[m] ==> i == at[m]@ };
    None
}

/// Accepts the declared Solver_Configurations and Portfolios, or names the
/// first entry that is wrong (R2.1 criteria 3 to 5, P2.1.4).
#[ensures((result == None) == declarations_ok(solvers@, portfolios@))]
pub fn validate_solvers(solvers: &[SolverFacts], portfolios: &[PortfolioFacts]) -> Option<SolverError> {
    if let Some(error) = check_each(solvers) {
        return Some(error);
    }
    if let Some(error) = check_solver_names(solvers) {
        return Some(error);
    }
    if let Some(error) = check_portfolio_names(portfolios) {
        return Some(error);
    }
    let mut k = 0;
    #[invariant(k@ <= portfolios@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> portfolio_ok(solvers@, portfolios[i].members@))]
    while k < portfolios.len() {
        if let Some(error) = check_members(solvers, k, &portfolios[k].members) {
            return Some(error);
        }
        k += 1;
    }
    None
}

/// The Portfolio that the portfolio option names (R2.1 criterion 2).
#[ensures(match result {
    Some(k) => k@ < portfolios@.len() && portfolios[k@].name == name,
    None => forall<i> 0 <= i && i < portfolios@.len() ==> portfolios[i].name != name,
})]
pub fn select_portfolio(portfolios: &[PortfolioFacts], name: u64) -> Option<usize> {
    let mut k = 0;
    #[invariant(k@ <= portfolios@.len())]
    #[invariant(forall<i> 0 <= i && i < k@ ==> portfolios[i].name != name)]
    while k < portfolios.len() {
        if portfolios[k].name == name {
            return Some(k);
        }
        k += 1;
    }
    None
}
