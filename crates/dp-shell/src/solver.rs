//! Running a solver process on a Printed_Goal (design decision D-16).
//!
//! The solver is started directly, as the leader of its own process group,
//! with the command line of the Why3 prover configuration. Its output and
//! exit status are kept; reading an answer from them is the job of the
//! pinned Why3 driver.

use std::{
    fs,
    io::{self, Read},
    os::unix::process::CommandExt,
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    time::{Duration, Instant},
};

/// Most output bytes of a run that are kept.
pub const OUTPUT_LIMIT: usize = 1 << 16;

/// Memory limit passed to provers in megabytes, Why3's default.
const MEMORY_LIMIT_MB: u64 = 1000;

/// The file that starting `program` runs: a path as given, or the first
/// match on PATH for a bare name, with symbolic links resolved.
pub fn find_executable(program: &str) -> io::Result<PathBuf> {
    if program.contains('/') {
        return fs::canonicalize(program);
    }
    let path = std::env::var_os("PATH").unwrap_or_default();
    for dir in std::env::split_paths(&path) {
        let candidate = dir.join(program);
        if candidate.is_file() {
            return fs::canonicalize(candidate);
        }
    }
    Err(io::Error::new(io::ErrorKind::NotFound, "not found on PATH"))
}

/// Splits a Why3 prover command line into words. Single quotes group a word.
pub fn words(command: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut word = String::new();
    let mut quoted = false;
    let mut any = false;
    for c in command.chars() {
        match c {
            '\'' => {
                quoted = !quoted;
                any = true;
            }
            c if c.is_whitespace() && !quoted => {
                if any {
                    out.push(std::mem::take(&mut word));
                    any = false;
                }
            }
            c => {
                word.push(c);
                any = true;
            }
        }
    }
    if any {
        out.push(word);
    }
    out
}

/// Replaces Why3's placeholders (`%f`, `%t`, `%.t`, `%T`, `%m`, `%%`) in one
/// word of a prover command line. `micros` is the time limit.
pub fn substitute(word: &str, file: &Path, micros: u64) -> io::Result<String> {
    let mut out = String::new();
    let mut rest = word;
    while let Some(i) = rest.find('%') {
        out.push_str(&rest[..i]);
        let after = &rest[i + 1..];
        let (value, len) = if after.starts_with(".t") {
            (format!("{:.6}", micros as f64 / 1e6), 2)
        } else {
            match after.chars().next() {
                Some('f') => (file.display().to_string(), 1),
                Some('t') => (micros.div_ceil(1_000_000).max(1).to_string(), 1),
                Some('T') => (micros.div_ceil(1000).max(1).to_string(), 1),
                Some('m') => (MEMORY_LIMIT_MB.to_string(), 1),
                Some('%') => ("%".to_string(), 1),
                _ => {
                    return Err(io::Error::new(
                        io::ErrorKind::Unsupported,
                        format!("placeholder in prover command word {word:?}"),
                    ));
                }
            }
        };
        out.push_str(&value);
        rest = &after[len..];
    }
    out.push_str(rest);
    Ok(out)
}

/// The command line of `command` with `seed` as the solver's random seed.
///
/// The seed is the only part of a command line that a Job can choose (the
/// rest is the Worker's own prover configuration), and it is a number. How a
/// seed is passed depends on the solver, which is recognized by the name of
/// its program; a solver without a known seed option runs unchanged.
pub fn with_seed(command: &str, seed: u64) -> String {
    let all = words(command);
    let program = all.first().map(|p| p.rsplit('/').next().unwrap_or(p).to_string()).unwrap_or_default();
    let quote = |w: &String| if w.contains(char::is_whitespace) { format!("'{w}'") } else { w.clone() };
    let mut out: Vec<String> = Vec::new();
    match program.as_str() {
        "z3" => {
            // Why3's command sets `sat.random_seed` and `smt.random_seed`.
            let mut found = false;
            for w in &all {
                match w.split_once("random_seed=") {
                    Some((prefix, _)) => {
                        found = true;
                        out.push(format!("{prefix}random_seed={seed}"));
                    }
                    None => out.push(quote(w)),
                }
            }
            if !found {
                out.push(format!("sat.random_seed={seed}"));
                out.push(format!("smt.random_seed={seed}"));
            }
        }
        "cvc5" | "cvc4" => {
            out.extend(all.iter().filter(|w| !w.starts_with("--seed=")).map(quote));
            // Keep the input file last.
            let file = out.iter().rposition(|w| w == "%f");
            let at = file.unwrap_or(out.len());
            out.insert(at, format!("--seed={seed}"));
        }
        _ => out.extend(all.iter().map(quote)),
    }
    out.join(" ")
}

/// The command line of `command` with the option list of a
/// Solver_Configuration, each option one argument, before the input file.
/// `None` when an option has a single quote or a control character, which a
/// Why3 command line cannot express.
pub fn with_options(command: &str, options: &[String]) -> Option<String> {
    if options.is_empty() {
        return Some(command.to_string());
    }
    if options.iter().any(|o| !is_option(o)) {
        return None;
    }
    let quote = |w: &String| if w.is_empty() || w.contains(char::is_whitespace) { format!("'{w}'") } else { w.clone() };
    let mut out: Vec<String> = words(command).iter().map(quote).collect();
    // Keep the input file last.
    let at = out.iter().rposition(|w| w == "%f").unwrap_or(out.len());
    // A `%` of an option stands for itself.
    out.splice(at..at, options.iter().map(|o| quote(&o.replace('%', "%%"))));
    Some(out.join(" "))
}

/// The options of a Solver_Configuration that a solver is started with
/// (OQ-N37): for each prover the exact names, each one an option of the
/// search of the pinned version and none that reads a file, loads code,
/// writes a file, changes what is printed, or changes the problem. An
/// option list comes from the Coordinator (to a Worker) or from the proof
/// file under audit (to the Replay_Tool), and neither is trusted:
/// Alt-Ergo's `--add-parser` loads a library, its `--prelude` reads axioms,
/// and Z3's `smt.arith.ignore_int` treats integers as reals. Anything else
/// than these names needs the word of who runs the solver
/// (`--allow-options`, `DP_ALLOW_OPTIONS`).
///
/// Z3: `NAME=VALUE` with `true`, `false` or an unsigned number.
pub const Z3_OPTIONS: &[&str] = &[
    "smt.arith.branch_cut_ratio",
    "smt.arith.nl",
    "smt.arith.nl.delay",
    "smt.arith.nl.grobner",
    "smt.arith.nl.horner",
    "smt.arith.nl.nra",
    "smt.arith.nl.order",
    "smt.arith.nl.rounds",
    "smt.arith.nl.tangents",
    "smt.arith.propagation_mode",
    "smt.arith.simplex_strategy",
    "smt.arith.solver",
    "smt.auto_config",
    "smt.case_split",
    "smt.dack",
    "smt.delay_units",
    "smt.ematching",
    "smt.macro_finder",
    "smt.mbqi",
    "smt.mbqi.max_cexs",
    "smt.mbqi.max_iterations",
    "smt.phase_selection",
    "smt.pull_nested_quantifiers",
    "smt.qi.eager_threshold",
    "smt.qi.lazy_threshold",
    "smt.qi.max_instances",
    "smt.qi.max_multi_patterns",
    "smt.relevancy",
    "smt.restart_factor",
    "smt.restart_strategy",
];

/// cvc5: `--NAME`, `--no-NAME`, or `--NAME=VALUE` with a value of letters,
/// digits and `-`.
pub const CVC5_OPTIONS: &[&str] = &[
    "cbqi",
    "cegqi",
    "cegqi-all",
    "cegqi-bv",
    "cegqi-full",
    "decision",
    "e-matching",
    "enum-inst",
    "enum-inst-interleave",
    "finite-model-find",
    "fmf-bound",
    "full-saturate-quant",
    "inst-max-level",
    "inst-when",
    "macros-quant",
    "mbqi",
    "miniscope-quant",
    "multi-trigger-linear",
    "multi-trigger-priority",
    "multi-trigger-when-single",
    "nl-cov",
    "nl-ext",
    "nl-ext-tplanes",
    "pre-skolem-quant",
    "quant-dsplit",
    "relevant-triggers",
    "simplification",
    "term-db-mode",
    "trigger-sel",
    "user-pat",
];

/// Alt-Ergo: `--NAME`, or `--NAME=VALUE` with a value of letters, digits
/// and `-`. The names are whole option names, `no-` included.
pub const ALT_ERGO_OPTIONS: &[&str] = &[
    "age-bound",
    "case-split-policy",
    "enable-adts-cs",
    "enable-restarts",
    "enable-sat-cs",
    "inst-after-bj",
    "instantiation-heuristic",
    "max-multi-triggers-size",
    "max-split",
    "nb-triggers",
    "no-arith-matching",
    "no-backjumping",
    "no-contracongru",
    "no-decisions",
    "no-ematching",
    "no-fm",
    "no-nla",
    "no-sat-learning",
    "no-tcp",
    "no-user-triggers",
    "normalize-instances",
    "sat-solver",
    "steps-bound",
    "tighten-vars",
    "triggers-var",
];

/// The option names of a prover, by the name of its program or, for a
/// program that is none of the three, by the name of the prover. `None`
/// for a prover whose options are not known: it gets no option.
fn options_of(command: &str, prover: &str) -> Option<(&'static str, &'static [&'static str])> {
    // A prover can be named with its version (`Z3@5.3.2`).
    let known = |name: &str| match name.split('@').next().unwrap_or(name).to_ascii_lowercase().as_str() {
        "z3" => Some(("z3", Z3_OPTIONS)),
        "cvc5" | "cvc4" => Some(("cvc5", CVC5_OPTIONS)),
        "alt-ergo" => Some(("alt-ergo", ALT_ERGO_OPTIONS)),
        _ => None,
    };
    let program = words(command).into_iter().next().unwrap_or_default();
    known(program.rsplit('/').next().unwrap_or(&program)).or_else(|| known(prover))
}

/// Whether `option` is one of the options that the prover of `command` is
/// started with: a name of its list, in the form of its prover.
pub fn option_allowed(command: &str, prover: &str, option: &str) -> bool {
    let Some((family, names)) = options_of(command, prover) else { return false };
    let word = |v: &str| !v.is_empty() && v.len() <= 32 && v.chars().all(|c| c.is_ascii_alphanumeric() || c == '-');
    let number = |v: &str| {
        let (whole, part) = v.split_once('.').unwrap_or((v, "0"));
        let digits = |d: &str| !d.is_empty() && d.len() <= 12 && d.chars().all(|c| c.is_ascii_digit());
        digits(whole) && digits(part)
    };
    match family {
        "z3" => match option.split_once('=') {
            Some((name, value)) => names.contains(&name) && (value == "true" || value == "false" || number(value)),
            None => false,
        },
        _ => {
            let Some(rest) = option.strip_prefix("--") else { return false };
            let (name, value) = match rest.split_once('=') {
                Some((name, value)) => (name, Some(value)),
                None => (rest, None),
            };
            let name = match (family, value) {
                ("cvc5", None) => name.strip_prefix("no-").unwrap_or(name),
                _ => name,
            };
            names.contains(&name) && value.is_none_or(word)
        }
    }
}

/// The first option of a Solver_Configuration that the prover of `command`
/// is not started with: one that is neither in the list of its prover nor,
/// letter for letter, one of `more`, the options that who runs the solver
/// allows besides.
pub fn refused_option<'a>(command: &str, prover: &str, options: &'a [String], more: &[String]) -> Option<&'a String> {
    options.iter().find(|o| !more.contains(o) && !option_allowed(command, prover, o))
}

/// Whether an option of a Solver_Configuration can be an argument of a Why3
/// command line.
pub fn is_option(option: &str) -> bool {
    !option.contains(|c: char| c == '\'' || c.is_control())
}

/// The number of seeds that the solver of `command` takes, if it has a
/// known seed option: its seeds are the numbers below that. `None` for a
/// solver that runs unseeded.
pub fn seed_range(command: &str) -> Option<u64> {
    let program = words(command).into_iter().next()?;
    match program.rsplit('/').next().unwrap_or(&program) {
        // An unsigned 32-bit option.
        "z3" => Some(1 << 32),
        // `--seed` is a 64-bit option; the same range as Z3 is used.
        "cvc5" | "cvc4" => Some(1 << 32),
        _ => None,
    }
}

/// The domain tag of the derived seeds.
pub const TAG_SEED: &str = "dp/seed/v1";

/// `derive(s, c, g, i)` of R6.3 criterion 2: the seed of repetition
/// `repetition` of a run of the prover `prover` (as why3find names it,
/// with the seed that its command configures) on the Goal with the hash
/// `goal`, under the run seed `run`. The hash of the five values is
/// reduced to the seed range of the solver; `None` for a solver that takes
/// no seed option, whose run is recorded as unseeded.
pub fn derived_seed(command: &str, run: u64, prover: &str, goal: &dp_formats::hash::Hash, repetition: u64) -> Option<u64> {
    use dp_formats::sexp::Sexp;
    let range = seed_range(command)?;
    let n = |v: u64| Sexp::atom(v.to_string());
    let configured = configured_seed(command).map_or_else(|| Sexp::list([]), |seed| Sexp::list([n(seed)]));
    let hash = dp_formats::hash::h(TAG_SEED, &[n(run), Sexp::atom(prover), configured, Sexp::atom(goal.0), n(repetition)]);
    let mut first = [0u8; 8];
    first.copy_from_slice(&hash.0[..8]);
    Some(u64::from_be_bytes(first) % range)
}

/// The seed that a command line sets, if it sets one.
pub fn configured_seed(command: &str) -> Option<u64> {
    words(command).iter().find_map(|w| {
        w.strip_prefix("--seed=").or_else(|| w.split_once("random_seed=").map(|(_, v)| v)).and_then(|v| v.parse().ok())
    })
}

/// What the name of the second input file of a run has between the name of
/// the run and the extension. A component that keeps the output of such a
/// run knows the paths of that file in it by this.
pub const REFERENCE: &str = ".reference";

/// A solver process that is running.
pub struct Run {
    child: Child,
    started: Instant,
    deadline: Instant,
    input: PathBuf,
    output: PathBuf,
    reference: Option<PathBuf>,
    output_limit: usize,
}

/// What a run needs beyond a solver run's defaults.
#[derive(Clone, Debug, Default)]
pub struct Extra<'a> {
    /// A second input file, with the extension of its name; its path
    /// replaces `%r` in the command line.
    pub reference: Option<(&'a [u8], &'a str)>,
    /// How much of the output is kept; zero: [`OUTPUT_LIMIT`].
    pub output_limit: usize,
    /// Only standard output is kept; standard error is dropped.
    pub stdout_only: bool,
    /// The Lemma socket of the run (R3.1): its path is the value of
    /// [`CHANNEL_VARIABLE`] in the environment of the solver.
    pub channel: Option<&'a Path>,
}

/// The environment variable that names the Lemma socket of a run to a
/// Sharing_Solver (`docs/formats/solver-channel.abnf`).
pub const CHANNEL_VARIABLE: &str = "DP_SOLVER_CHANNEL";

/// How a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Finished {
    /// The exit status, or `None` when the process tree was killed at its
    /// deadline or died from a signal.
    pub status: Option<u32>,
    /// True when the run was killed because its time was up.
    pub timed_out: bool,
    /// The first [`OUTPUT_LIMIT`] bytes of standard output and error.
    pub output: Vec<u8>,
    pub elapsed: Duration,
}

/// Starts `exe` on `input`, with the arguments of `command` (whose first
/// word, the program, is ignored in favour of `exe`).
///
/// Like why3find, the process tree is killed when half as much time again as
/// the limit has passed.
pub fn start(
    exe: &Path,
    command: &str,
    input: &[u8],
    extension: &str,
    micros: u64,
    dir: &Path,
    tag: &str,
) -> io::Result<Run> {
    start_with(exe, command, input, extension, micros, dir, tag, &Extra::default())
}

/// As [`start`], with a second input file, another output limit or without
/// standard error.
#[allow(clippy::too_many_arguments)]
pub fn start_with(
    exe: &Path,
    command: &str,
    input: &[u8],
    extension: &str,
    micros: u64,
    dir: &Path,
    tag: &str,
    extra: &Extra,
) -> io::Result<Run> {
    // The name of a file that a solver reads holds nothing that another
    // party chose but a plain extension: a solver prints that name.
    let plain = |extension: &str| match dp_formats::cluster::plain_extension(extension) {
        true => Ok(()),
        false => Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            format!("{extension:?} is no extension of an input file: a dot and one to eight letters or digits"),
        )),
    };
    plain(extension)?;
    let input_path = dir.join(format!("{tag}{extension}"));
    fs::write(&input_path, input)?;
    let reference = match extra.reference {
        Some((bytes, extension)) => {
            plain(extension)?;
            let path = dir.join(format!("{tag}{REFERENCE}{extension}"));
            fs::write(&path, bytes)?;
            Some(path)
        }
        None => None,
    };
    let output_path = dir.join(format!("{tag}.out"));
    let out = fs::File::create(&output_path)?;
    let args = words(command)
        .into_iter()
        .skip(1)
        .map(|w| match &reference {
            Some(path) if w.contains("%r") => Ok(w.replace("%r", &path.to_string_lossy())),
            _ => substitute(&w, &input_path, micros),
        })
        .collect::<io::Result<Vec<_>>>()?;
    let mut process = Command::new(exe);
    // A solver without a socket of its own gets none of another run.
    process.env_remove(CHANNEL_VARIABLE);
    if let Some(channel) = extra.channel {
        process.env(CHANNEL_VARIABLE, channel);
    }
    let child = process
        .args(args)
        .stdin(Stdio::null())
        .stdout(out.try_clone()?)
        .stderr(if extra.stdout_only { Stdio::null() } else { Stdio::from(out) })
        .process_group(0)
        .spawn()?;
    let started = Instant::now();
    let deadline = started + Duration::from_micros(micros.saturating_add(micros / 2));
    Ok(Run {
        child,
        started,
        deadline,
        input: input_path,
        output: output_path,
        reference,
        output_limit: if extra.output_limit == 0 { OUTPUT_LIMIT } else { extra.output_limit },
    })
}

impl Run {
    fn kill_group(&mut self) {
        // The solver leads its own process group: this ends the solver and
        // every process it started (R1.4 criterion 5, R1.5 criterion 17).
        // By the system's `kill` at its fixed places first: a `kill` that
        // PATH happens to hold may take other arguments, and a program
        // that cannot be started at all must not leave the group running.
        let group = format!("-{}", self.child.id());
        let signal = |signal: &str| -> Option<bool> {
            ["/bin/kill", "/usr/bin/kill", "kill"].iter().find_map(|program| {
                Command::new(program)
                    .args([signal, "--", &group])
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .status()
                    .ok()
                    .map(|status| status.success())
            })
        };
        signal("-KILL");
        let _ = self.child.kill();
        let _ = self.child.wait();
        // The members of a group are not signalled at one instant: a
        // member whose child was killed can run on for a moment before its
        // own signal arrives (seen on macOS under load, 2026-11-26: the
        // solver's shell exited by itself with the status of its killed
        // child, and the group still had members after the first signal),
        // and it may start a process in that moment. So the group is
        // signalled until the system says that none of it is left.
        for _ in 0..50 {
            // Signal 0 asks whether the group has a member; a failure to
            // ask is taken as an answer of yes.
            if signal("-0") == Some(false) {
                break;
            }
            signal("-KILL");
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    fn clean(&self) {
        let _ = fs::remove_file(&self.input);
        let _ = fs::remove_file(&self.output);
        if let Some(reference) = &self.reference {
            let _ = fs::remove_file(reference);
        }
    }

    /// `Some` once the solver has exited or its time is up.
    pub fn poll(&mut self) -> io::Result<Option<Finished>> {
        let status = self.child.try_wait()?;
        let late = Instant::now() >= self.deadline;
        if status.is_none() && !late {
            return Ok(None);
        }
        let elapsed = self.started.elapsed();
        // Also ends whatever an exited solver left running in its group.
        self.kill_group();
        let mut output = Vec::new();
        fs::File::open(&self.output)?.take(self.output_limit as u64).read_to_end(&mut output)?;
        self.clean();
        Ok(Some(Finished {
            status: status.and_then(|s| s.code()).and_then(|c| u32::try_from(c).ok()),
            timed_out: status.is_none(),
            output,
            elapsed,
        }))
    }

    /// Ends the process tree and discards its output.
    pub fn cancel(mut self) {
        self.kill_group();
        self.clean();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // OQ-N37 (audit item 4 of 2026-12-22): a solver is started only with
    // options of the list of its prover.
    #[test]
    fn only_listed_options_are_allowed() {
        let z3 = "/nix/store/x/bin/z3 -smt2 %f";
        for ok in ["smt.arith.solver=2", "smt.mbqi=false", "smt.qi.eager_threshold=10.5"] {
            assert!(option_allowed(z3, "z3", ok), "{ok}");
        }
        for no in [
            "smt.arith.ignore_int=true",
            "smt.arith.solver=two",
            "smt.arith.solver",
            "smt.arith.solver=2 x",
            "trace_file_name=x",
            "sat.drat.file=key",
            "other.smt2",
            "-v:10",
            "--smt.mbqi=true",
            "",
        ] {
            assert!(!option_allowed(z3, "z3", no), "{no}");
        }
        let cvc5 = "cvc5 --lang=smt2 %f";
        for ok in ["--no-e-matching", "--mbqi", "--trigger-sel=max", "--inst-max-level=3"] {
            assert!(option_allowed(cvc5, "CVC5", ok), "{ok}");
        }
        for no in ["--regular-channel=out", "--stats-internal", "--trigger-sel=a/b", "--trigger-sel=", "e-matching", "--e-matching x", "x.smt2", "-o", "--no-no-mbqi"] {
            assert!(!option_allowed(cvc5, "cvc5", no), "{no}");
        }
        let ae = "alt-ergo %f";
        for ok in ["--no-nla", "--sat-solver=CDCL-Tableaux", "--nb-triggers=3"] {
            assert!(option_allowed(ae, "Alt-Ergo", ok), "{ok}");
        }
        for no in ["--add-parser=./p.cmxs", "--prelude=x.ae", "--inequalities-plugin=p", "--no-no-nla", "--nla", "x.ae", "--where=lib"] {
            assert!(!option_allowed(ae, "Alt-Ergo", no), "{no}");
        }
        // The program decides; the name of the prover only for a program
        // that is none of the three; any other prover gets no option.
        assert!(!option_allowed("alt-ergo %f", "z3", "smt.mbqi=true"));
        assert!(option_allowed("./solver %f", "z3", "smt.mbqi=true"));
        assert!(option_allowed("./solver %f", "Z3@5.3.2", "smt.mbqi=true"));
        assert!(!option_allowed("./solver %f", "vampire", "--mode=casc"));
        // The first refused option, but for those that are allowed besides.
        let list = ["smt.mbqi=true".to_string(), "-v:1".to_string(), "x".to_string()];
        assert_eq!(refused_option(z3, "z3", &list, &[]), Some(&list[1]));
        assert_eq!(refused_option(z3, "z3", &list, &["-v:1".to_string()]), Some(&list[2]));
        assert_eq!(refused_option(z3, "z3", &list[..1], &[]), None);
    }

    #[test]
    fn seeds_change_only_the_seed_options() {
        assert_eq!(
            with_seed("z3 -smt2 -T:%t sat.random_seed=42 nlsat.randomize=false smt.random_seed=42 -st %f", 7),
            "z3 -smt2 -T:%t sat.random_seed=7 nlsat.randomize=false smt.random_seed=7 -st %f"
        );
        assert_eq!(with_seed("'/a b/z3' -smt2 %f", 7), "'/a b/z3' -smt2 %f sat.random_seed=7 smt.random_seed=7");
    }

    // R2.1 criterion 2 (P2.1.2): the option list of a Solver_Configuration is
    // on the command line of its run, each option one argument, unchanged.
    #[test]
    fn options_are_arguments_before_the_input_file() {
        let list = |o: &[&str]| o.iter().map(|o| o.to_string()).collect::<Vec<_>>();
        let z3 = "z3 -smt2 -T:%t %f";
        assert_eq!(with_options(z3, &[]).unwrap(), z3);
        assert_eq!(with_options(z3, &list(&["smt.arith.solver=2", "-v:1"])).unwrap(), "z3 -smt2 -T:%t smt.arith.solver=2 -v:1 %f");
        // One argument each, with its spaces, and empty too.
        let odd = list(&["a b", "", "50%f"]);
        let line = with_options("'/a b/z3' %f", &odd).unwrap();
        assert_eq!(line, "'/a b/z3' 'a b' '' 50%%f %f");
        assert_eq!(words(&line), ["/a b/z3", "a b", "", "50%%f", "%f"]);
        // What a Why3 command line cannot express is no command line.
        for bad in ["it's", "a\nb", "\0"] {
            assert_eq!(with_options(z3, &list(&["-v", bad])), None, "{bad:?}");
            assert!(!is_option(bad));
        }
    }

    // R6.3 criterion 2: the derived seed is a function of the run seed, the
    // prover with its configured seed, the Goal and the repetition, within
    // the solver's range; a solver without a seed option runs unseeded.
    #[test]
    fn a_derived_seed_depends_on_each_of_its_five_values() {
        let (g, other) = (dp_formats::hash::Hash([1; 32]), dp_formats::hash::Hash([2; 32]));
        let z3 = "z3 -smt2 -T:%t sat.random_seed=42 smt.random_seed=42 %f";
        let base = derived_seed(z3, 5, "z3@4.15", &g, 0).unwrap();
        assert_eq!(derived_seed(z3, 5, "z3@4.15", &g, 0), Some(base));
        assert!(base < 1 << 32);
        let others = [
            derived_seed(z3, 6, "z3@4.15", &g, 0),
            derived_seed(z3, 5, "z3@4.16", &g, 0),
            derived_seed("z3 -smt2 sat.random_seed=43 %f", 5, "z3@4.15", &g, 0),
            derived_seed(z3, 5, "z3@4.15", &other, 0),
            derived_seed(z3, 5, "z3@4.15", &g, 1),
        ];
        for seed in others {
            assert_ne!(seed, Some(base));
        }
        assert_eq!(configured_seed(z3), Some(42));
        assert_eq!(configured_seed("cvc5 --seed=9 %f"), Some(9));
        assert_eq!(configured_seed("cvc5 %f"), None);
        assert!(derived_seed("/nix/store/x/bin/cvc5 --lang=smt2 %f", 5, "cvc5", &g, 0).is_some());
        assert_eq!(derived_seed("alt-ergo %f", 5, "alt-ergo", &g, 0), None);
        // The value is fixed: the hardness script computes the same one.
        assert_eq!(base, 2_280_083_554);
        assert_eq!(
            with_seed("cvc5 --stats-internal --tlimit=%T %f", 3),
            "cvc5 --stats-internal --tlimit=%T --seed=3 %f"
        );
        assert_eq!(with_seed("cvc4 --seed=1 --lang=smt2 %f", 3), "cvc4 --lang=smt2 --seed=3 %f");
        // no known seed option: unchanged
        assert_eq!(with_seed("alt-ergo --timelimit %.t %f", 3), "alt-ergo --timelimit %.t %f");
        // the words of the seeded command are those of the original, plus the seed
        assert_eq!(words(&with_seed("'/a b/z3' -smt2 %f", 7))[0], "/a b/z3");
    }

    #[test]
    fn command_lines_split_and_substitute() {
        assert_eq!(
            words("'/a b/z3' -smt2  -T:%t %f"),
            vec!["/a b/z3", "-smt2", "-T:%t", "%f"]
        );
        let f = Path::new("/tmp/x.smt2");
        assert_eq!(substitute("-T:%t", f, 1_500_000).unwrap(), "-T:2");
        assert_eq!(substitute("--tlimit=%T", f, 1_500_000).unwrap(), "--tlimit=1500");
        assert_eq!(substitute("%.t", f, 200_000).unwrap(), "0.200000");
        assert_eq!(substitute("%f", f, 1).unwrap(), "/tmp/x.smt2");
        assert_eq!(substitute("100%%", f, 1).unwrap(), "100%");
        assert!(substitute("%l/lib", f, 1).is_err());
    }

    fn dir(name: &str) -> PathBuf {
        let d = std::env::temp_dir().join(format!("dp-solver-{}-{name}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        d
    }

    fn wait(mut run: Run) -> Finished {
        loop {
            if let Some(f) = run.poll().unwrap() {
                return f;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
    }

    #[test]
    fn output_and_status_are_kept() {
        let d = dir("ok");
        let run = start(Path::new("/bin/sh"), "sh -c 'cat %f; exit 7'", b"hello\n", ".txt", 5_000_000, &d, "j").unwrap();
        let f = wait(run);
        assert_eq!((f.status, f.timed_out, f.output.as_slice()), (Some(7), false, &b"hello\n"[..]));
        assert_eq!(fs::read_dir(&d).unwrap().count(), 0);
        fs::remove_dir_all(d).unwrap();
    }

    #[test]
    fn a_solver_that_ignores_termination_and_starts_children_is_killed() {
        let d = dir("stubborn");
        let marker = d.join("child-alive");
        // The child creates the marker only if its sleep ends by itself:
        // with `;` in place of `&&`, a child whose sleep was killed a
        // moment before the child itself created the marker in that
        // moment, and this test took a group that was killed completely
        // for one with a survivor (about one run in thirty under load).
        let script = format!("trap \"\" TERM; (sleep 2 && touch {}) & sleep 30", marker.display());
        let run = start(Path::new("/bin/sh"), &format!("sh -c '{script}'"), b"", ".txt", 200_000, &d, "j").unwrap();
        let group = format!("-{}", run.child.id());
        let f = wait(run);
        assert!(f.timed_out && f.status.is_none());
        assert!(f.elapsed < Duration::from_secs(2));
        // Nothing of the group is left when the run is reported: signal 0
        // finds no member.
        let asked = Command::new("/bin/kill").args(["-0", "--", &group]).stderr(Stdio::null()).status().unwrap();
        assert!(!asked.success(), "the group {group} has a member after the kill");
        std::thread::sleep(Duration::from_millis(2500));
        assert!(!marker.exists(), "a process of the solver's group lived on to the end of its sleep");
        fs::remove_dir_all(d).unwrap();
    }
}
