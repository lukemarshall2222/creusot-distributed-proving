# Implementation Plan: Distributed proving backend for Creusot

## Overview

The plan follows the Delivery Plan of `design.md`: dp-foundations, the corpus milestone, dp-distribution, dp-portfolio, dp-certificates, dp-within-goal-sharing (with canonical naming and, last, partitioning), dp-cross-goal-sharing, and the evaluation studies. Implementation is in Rust (all new components), OCaml only inside the why3find patch, Lean 4 for metatheory, TLA+ for protocols and Python for the Experiment_Runner, as the design fixes (D-2, C19).

Each stage writes its verification artifacts next to the code they check: Creusot contracts and Kani harnesses with the dp-core modules, Lean theorems before or with the decision functions they justify, TLA+ actions before the shells that implement them, and property, differential, simulation, integration, canary and fuzz tests in the same task group as the component. A Traceability_Table row is switched to in scope by the sub-task that adds the last artifact its Verification lines name (R7.11 criterion 12, see Notes). Each stage ends by wiring its components into the Front_End, Coordinator, Worker and Lemma_Pool shells and the Creusot_CLI backend path, extending the scope-switch self-test to the rows the stage switched, and a checkpoint. Task text cites the design's component IDs (C1–C20) and decision IDs (D-1 to D-20) where a task implements them.

Requirement references use the spec tooling's numbering (`N.c` is criterion c of "Requirement N"; R1.1–R1.7 are 1–7, R2.1–R2.3 are 8–10, R3.1–R3.6 are 11–16, R4.1–R4.4 are 17–20, R5.1–R5.5 are 21–25, R6.1–R6.4 are 26–29, R7.1–R7.13 are 30–42). Task text keeps R-IDs. Numeric parameters stay configuration named `<TBD-n>`; no task picks a value.

## Tasks

### Stage 1: dp-foundations

- [ ] 1. Scaffold the repository, pinned toolchain and CI skeleton
  - [x] 1.1 Create the Cargo workspace and crate skeletons
    - Crates `dp-core`, `dp-formats`, `dp-shell`, `dp-testkit`, `dp-frontend`, `dp-coordinator`, `dp-worker`, `dp-pool`, `dp-canon`, `dp-cert`, `dp-replay`; the other directories of the planned layout of `requirements.md` (`tests/`, `fuzz/`, `verification/tla/`, `verification/kani/`, `proofs/lean/DP/`, `eval/`, `tools/`, `docs/formats/`, `patches/`, `deps/`) are created by the first sub-task that adds a file to them, with no placeholder files, so a directory that a Verification line names exists exactly from that sub-task (R7.11 criterion 12)
    - dp-core has no dependency outside the pure-dependency allow-list of task 2.6 (R7.3)
    - _Requirements: 32.1, 32.2_
    - _Properties: 35_

  - [-] 1.2 Write the Nix flake that pins every tool (decision D-8 on OQ-N10)
    - Pinned nixpkgs; Rust toolchain; Why3, why3find and Creusot built from opam packages inside Nix; Alt-Ergo, Z3, cvc5, Ethos with the CPC signature files, Carcara with the Alethe rule list, Lean 4, TLC, Apalache, Kani, cargo-mutants, Python with the statistics libraries (TB-15)
    - OCI images for the integration cluster built by Nix; everything under `deps/` and `flake.nix`
    - As built: Ethos is pinned ten commits after the commit that cvc5 1.4.1 names, where `--reference` is not enforced; the Rust nightly of Kani comes from a second rust-overlay input; Alt-Ergo 2.6.4 is allowed as an unfree package. Open: the Alethe rule list (defined in stage 5), the two Linux platforms and the OCI images, which are not built yet
    - _Requirements: 36.1, 36.2, 36.9_
    - _Properties: 36_

  - [-] 1.3 Generate the Lock_File and implement the `ci/repro-build` checks
    - `deps/lock.toml` with the schema of Data Models (tool kinds, per-platform hashes, upstream checksum or tag with two rebuild hashes), generated from the Nix build
    - `ci/jobs/repro-build.sh`: two clean builds with equal hashes; schema and completeness against the tool list of R7.7 criterion 1; upstream checksum or double rebuild of every Unpatched_Solver and Certificate_Checker entry
    - As built: `deps/gen-lock.sh` and a partial `deps/lock.toml` (four solvers and patched why3find, aarch64-darwin). Finding: the Nix builds of the solvers and checkers are not bit-for-bit reproducible on macOS, so the two-rebuild evidence of R7.7 criterion 9 has to come from Linux or from upstream checksums. Open: the other tools and platforms, `ci/jobs/repro-build.sh`
    - Since 2026-11-26: `deps/gen-lock.sh` also pins Why3, Carcara, Lean, TLC, Apalache, Kani, cargo-mutants, the Rust toolchain (each by the hash of its entry point in the Nix build) and the Rust libraries (the hash of `Cargo.lock`): 17 entries for aarch64-darwin. `tools/lock-check/` with `expected.toml` checks criterion 6 (every tool of the list has one entry of its kind with a version and a hash, no entry is unlisted, a tool listed as pending has none, and the Rust libraries entry is the hash of the current `Cargo.lock`) in `ci/tcb-check`, and with `--evidence` reports criterion 9 and the platforms in `ci/repro-build`, which does not gate. Pending, each with its reason in `expected.toml`: the Alethe rule list, the OCaml toolchain and libraries, Lean libraries. Open: the entries for the two Linux platforms, and the upstream checksum or double rebuild of every solver and checker, which need Linux builds
    - _Requirements: 36.1, 36.2, 36.6, 36.9_
    - _Properties: 36_

  - [-] 1.4 Write the CI workflow skeleton (GitHub Actions, D-15)
    - Every `ci/` and `sched/` job of the R7.11 CI job list with the dependencies of the design's CI job graph, including `sched/fuzz-nightly`, which runs every target under `fuzz/` for `<TBD-24>` per target (the targets `ci/fuzz-smoke` runs briefly); `ci/traceability` depends on every other `ci/` job; every `sched/` job declares input paths and a schedule
    - One script per job under `ci/jobs/`; each discovers its inputs (specifications and `.cfg` files, Kani harnesses, fuzz targets, simulation scenarios, diff suites, canary modes), so later tasks add files without editing the workflow; a `ci/` job whose inputs do not exist yet passes with a notice (`ci/traceability` catches in-scope rows that name missing artifacts), while a `sched/` job without inputs records no run, so the rows that name it are pending (R7.11 criterion 8) rather than backed by a run that checked nothing; every job runs the components with the tracing retention setting complete (R1.5 criterion 19)
    - `ci/creusot` proves dp-core and `decode_label` with unmodified pinned why3find (legacy configuration); `ci/kani` runs every harness with the bounds recorded next to it
    - As built: `.github/workflows/ci.yml` on Linux with `ci/jobs/{patches,test,creusot,tlc,repro-build}.sh`, a `ci` development shell, and tests that fail when their tools are missing under `DP_REQUIRE_TOOLS`; `ci/repro-build` and the build of the remaining tools and images report without gating until they have passed once. Open: the other jobs of the R7.11 job list, the `sched/` jobs, `ci/traceability` as the last job, input discovery for jobs without inputs
    - Since 2026-11-26: one script per job of the CI job list under `ci/jobs/` (28 jobs, with `common.sh` for the test jobs), and two workflows whose steps are named by their jobs: `ci.yml` (the gating job with 19 steps, the jobs for Kani and the reproducible build that do not gate yet, and `ci/traceability` as a last job that needs the others) and `sched.yml`. `ci/test` no longer runs the suites that have jobs of their own. A script discovers its inputs: TLC configurations, Kani harnesses, fuzz targets, simulation scenarios, the suites of `tests/diff`, `tests/certs` and `tests/replay`, the modules of the cluster suite; a suite that is not registered as a test target fails its job. A `ci/` job without inputs passes with a notice (`ci/lean-partition`, `ci/corpus-check`, `ci/eval-smoke`, `ci/eval-report`); a `sched/` step without inputs is skipped (`sched/apalache-nightly`, `sched/eval`). `ci/traceability` fails when the workflows do not define exactly the jobs of the CI job list, and when a job has no script or a script no job. The test jobs set the complete retention; a trace file is written only where a test names one. Open: none of this has run on GitHub yet; job outcomes are not read back by `ci/traceability`
    - _Requirements: 40.9, 40.10, 5.19_
    - _Properties: 37_

  - [x] 1.5 Implement dp-shell with the `Env` abstraction and `SimEnv`
    - `Env` trait: transport, clock, process runner with process groups and tree kill, file store with temp-sync-rename writes, buffered append-only trace writer that is always on (D-11)
    - Tracing retention setting of each component (the `tracing_retention` option of `dp.toml` for the Front_End, the Coordinator's and each Worker's configuration): bounded, the default, keeps the most recent `<TBD-46>` trace records of the component and discards older ones; complete, which every CI job and every Experiment_Runner run sets, keeps every record; `<TBD-46>` is a named configuration parameter with no committed default
    - Production adapters: ZeroMQ TCP, OS clock, POSIX process groups, filesystem
    - `SimEnv`: one seeded discrete-event scheduler, virtual clocks, simulated network with the R1.6 fault model (crashes and restarts, partitions, delays up to D, duplicates, reordering, loss), scripted stub solvers, stub proof producers and stub checkers, exact seed replay and fault-schedule shrinking
    - As built: `crates/dp-shell/src/env.rs` has the `Env` trait (clock, transport, solver processes, solver binary hashes) and the production adapter `OsEnv`; `why3find.rs` has the `Why3find` trait over the bridge. The shells of the Coordinator, the Worker and the Front_End (`dp-frontend`'s session) are written over them. `crates/dp-testkit/src/sim.rs` has `SimEnv`: one seeded world with a virtual clock, machines of different speeds, a network that delays, loses, duplicates and so reorders messages, partitions, crashes with and without notice, a forging relay, and scripted solvers; a run replays exactly from its seed. `tests/sim/` runs the three real shells in it with a scripted why3find (11 tests, among them 300 random fault schedules, unequal Calibrations and a conflict). Open: the file store and the trace writer as parts of `Env` (a simulated Session uses no file), a trace that is on by default, a simulated Result_Cache, crashes of the Front_End
    - Since 2026-11-26: `Env` has a file store (`read_file`, and `write_file`, which is atomic); the Result_Cache, the stored revocations and the Coordinator's state file go through it, so in the simulator they are files of the simulated machine that outlive a crash of it. The trace is on by default: without a trace file the Front_End and the Coordinator keep the most recent records in memory (`tracing.keep`), and a Session that fails writes them to `.dp-cache/last-trace`. The simulator has a Result_Cache (`Setup.cache`) and crashes of the Front_End: a new Session on the same project answers every call again and runs nothing that the first one stored. Open: the Certificate_Store, the proof files and a complete trace file still use the file system directly; ZeroMQ; shrinking of fault schedules
    - Since 2026-11-26 (later): the file store is a trait of its own, `Files` in `store.rs`, which `Env` extends, so that the trace writer and the proof files build without the network; it also writes a directory of files that is absent or complete (`write_dir`) and adds to the end of a file (`append_file`). The Certificate_Store and its index of certificates by Task_Hash, the final write of the proof files, and the trace file under both retention settings go through `Env`; the trace writer takes the `Env` of its component with every record and holds back at most 8 KiB of a complete trace. In the simulator a Front_End that starts again checks the certificate that the first Session stored and produces none, a stored certificate that was changed is not used, and the Coordinator's complete trace is a file of its simulated machine (`tests/sim/faults.rs`, 30 tests; the trace example copies it out for trace validation). Open: the files that a solver or checker process reads and writes, the export and record files of measurement runs, the reading of `dp.toml`, the Lock_File and the keys at start; ZeroMQ; shrinking of fault schedules
    - Since 2026-12-11: the three open points are closed. Files: `read_text` in `store.rs`; `dp.toml` and the Worker registry are read through `Files` (`config::load_with`; `load` gives it the file system), and so are the Lock_File of the Front_End, the Coordinator, the Worker and the Replay_Tool, the key files, the Worker's `why3.conf`, the keys that `--generate-keys` writes and the report of the Replay_Tool; the record file and the export file of a measurement run go through the `Env` of the Session. ZeroMQ: `net.rs` speaks ZMTP 3.0 over TCP as a DEALER socket with the NULL mechanism (greeting, READY, one frame for a message; a message of several frames, a frame over the size limit and a bad greeting close the connection with a reason), with 8 unit tests of the frames, and `crates/dp-shell/tests/zeromq.rs` exchanges messages with libzmq in both directions (pyzmq, which is in the Python of the flake for it; without it the test skips, and fails under `DP_REQUIRE_TOOLS`). **A decision that is not in the design:** the transport is this project's own code for the wire protocol and links no ZeroMQ library; the library would be one more pinned native dependency of every component, and the messages are authenticated above the transport (R7.1 criterion 7). Shrinking: `gen::fault_schedule::shrink` reduces a failing schedule to one that still fails and from which no fault can be taken away (two tests). What still uses the file system directly, on purpose: the input and output files of a solver or checker process, which a real process has to find there (the process runner of `Env` owns them, and the simulator has no processes), and the reading of an executable to hash it
    - _Requirements: 32.2, 5.10, 4.5, 5.5, 5.18, 5.19_
    - _Properties: 10, 11_

  - [x] 1.6 Write unit tests for the dp-shell production adapters
    - Atomic writes under injected crash points, tree kill of a child that ignores termination and spawns children
    - Trace writer under both tracing retention settings with more than `<TBD-46>` records (a test value): the bounded setting keeps exactly the last `min(n, <TBD-46>)` records in emission order, the complete setting keeps all n (P1.5.15); this is the `crates/dp-shell/` check that R1.5's Verification lines name (`ci/test`)
    - As built (2026-11-26): `store.rs`: a write that is ended after each of its four steps leaves the old file or the new one and never a part, what it leaves does not stop the next writer, the temporary file of another writer is never taken for the file, and a write that fails cleans up; `solver.rs`: a solver that ignores termination and starts children is killed with its group (since the first shells); `trace.rs`: the bounded setting keeps exactly the last records in order, the complete one all, and the default writer the last ones in memory
    - Since 2026-11-26 (later): the test of the tree kill was wrong about one run in thirty under load, and what was written here on that day as a fault of the kill was this fault of the test. The members of a process group are not signalled at one instant; the child of the test, whose sleep was killed a moment before the child itself, went on to create its marker in that moment, and the test took the marker for a survivor. The log of the kill showed the group signalled twice and then empty. The child now creates the marker only if its sleep ends by itself, and the test also asks the system whether the group has a member when the run is reported (120 of 120 runs of the whole test binary under load). The kill still signals the group until it is empty, because a member can start a process in that moment
    - _Requirements: 4.5, 5.5, 5.10, 5.18, 5.19_

  - [x] 1.7 Create dp-testkit with the shared test configuration
    - Shared proptest configuration (at least 100 cases, raised by nightly jobs through an environment variable), committed `proptest-regressions/` location, Hypothesis profile in `eval/tests/conftest.py` for `eval/tests/metrics/`
    - One module per generator of the design's generator table; each module is filled by the first task below that names it
    - As built (2026-11-26): `dp_testkit::config::cases(file, base)`: at least 100 cases, multiplied by `DP_PROPTEST_FACTOR` (the nightly jobs set it), regression seeds in the committed `tests/proptest-regressions/<file>.txt`; all 15 property-test files use it. `dp_testkit::gen` has a module per generator of the table that a built task named: `result` (Results and single-field mutations), `cache_entry` (entries and one changed field), `coordinator_ops`, `checker_tuple`; `session_events`, `fault_schedule` and `config_text` are named modules that are still empty, with their generators in the test files or not written. Not done: the Hypothesis profile, which belongs to the evaluation tests
    - Since 2026-11-26 (later): the three modules are filled. `session_events` has the inputs of the Front_End machine with their evidence (moved from `prop_frontend.rs`); `fault_schedule` has the faults and schedules of the simulation tests (moved from `tests/sim/faults.rs`), the network, and fair schedules, which end with every node up and connected; `config_text` has valid settings, settings with one option changed in each of 16 ways, the contents of `dp.toml` files with their text, and texts that the format must refuse. Two test files use `config_text`, for task 4.8: `crates/dp-core/tests/heartbeat_margin.rs` (accepted exactly when no option is wrong, the error names a wrong option, every error is reached) and `crates/dp-formats/tests/prop_config.rs` (a text reads back, a fault is refused and named). The second found that a value of the wrong type was refused without the name of its option; the message now has the line. Not done: the Hypothesis profile
    - Since 2026-12-11: the Hypothesis profile. `eval/tests/conftest.py` registers and loads the profile `dp`: at least 100 examples, multiplied by `DP_PROPTEST_FACTOR` as the proptest configuration is, no deadline, and the example database in the committed `tests/hypothesis-regressions/`; `examples(base)` gives a test a larger base. `eval/tests/test_profile.py` checks it (6 tests, in `ci/eval-smoke`, also with the factor set). `eval/tests/metrics/` has no test yet: the metrics are written by the evaluation tasks, and their tests take the profile from this file
    - _Requirements: 40.4_
    - _Properties: 37_

- [-] 2. Implement the traceability, TCB, purity, patch and mutation tooling
  - [x] 2.1 Write `docs/traceability.toml` and the `docs/traceability.md` generator
    - One row per requirement from the Initial Traceability Table of `requirements.md` with Class, Properties, functions, trust items and the level-artifact-job triples of its Verification lines; every row starts with scope status deferred and is switched to in scope by the sub-task that delivers the last artifact its Verification lines name (R7.11 criterion 12, see Notes)
    - Canonical TOML printer; generator of `docs/traceability.md`
    - As built (2026-11-25): `docs/traceability.toml` has one row per requirement (42). Every field but the scope status is derived from `requirements.md` by `traceability-check --write`: the class and the functions from the Initial Traceability Table, the Property IDs from the Properties subsection, the artifact paths and CI jobs from the Verification lines. `docs/traceability.md` shows per row which artifacts exist. Two rows are in scope (R7.11, R7.12); the others are deferred, mostly because their Verification lines name planned paths that the build did not follow (for example `crates/dp-frontend/src/accept.rs`, whose code is in `session.rs`). Open: the trust items and the levels of a row; either the paths in `requirements.md` or the code layout has to move before most rows can be switched
    - Since 2026-11-25 (later): seven rows are in scope (R1.3, R2.3, R7.2, R7.8, R7.11, R7.12, R7.13). To get there the code was moved to the paths that the Verification lines name: the acceptance facts to `crates/dp-frontend/src/accept.rs` and the Result_Cache directory to `cache.rs` (both out of `session.rs`, with unit tests), the replay tests to `tests/replay/` and `tests/replay/tamper/`, and the tests with a Cluster on one machine to `tests/integration/cluster/` with one file per topic; and the named property tests were written (`prop_verdict.rs`, `prop_accept.rs`, `prop_cache_key.rs`, `prop_calibration.rs` in dp-core). The CI steps carry the job names that the rows name; `sched.yml` has the scheduled jobs
    - Since 2026-11-26: fourteen rows are in scope; R1.7, R5.3, R5.4, R7.3, R7.5, R7.7 and R7.9 were switched after `prop_operator.rs`, `crates/dp-cert/src/check.rs`, `tests/certs/tamper/`, `prop_store.rs`, `tests/integration/certs/store_faults.rs`, `verification/kani/`, `tests/integration/pins/` and `tools/patch-check/` were added
    - Since 2026-11-26 (later): a row also has the trust items that its Trust subsection cites (`trust`) and its Verification lines with their assurance levels, artifact paths and jobs (`verification`); both are derived by `--write` and compared by the check (criteria 1 and 7). Open: the rendered table does not show them
    - Since 2026-12-11: the rendered table shows them: `docs/traceability.md` has the columns Functions, Levels (the assurance levels of the Verification lines), Jobs and Trust items
    - _Requirements: 40.1, 40.5, 40.11_
    - _Properties: 37_

  - [x] 2.2 Implement `tools/traceability-check/` with scope-aware checking (C20)
    - Parse Verification lines of `requirements.md` into (level, artifact, job) triples; compare with the table rows and Property IDs (R7.11 criteria 2, 4, 6, 7); job outcomes on the commit and acceptable scheduled runs within `<TBD-25>` days from the CI API (criterion 3, TB-18); pending report and release-tag failure (criterion 8); job list, `ci/traceability` dependencies and declared input paths (criterion 10); scope status values (criterion 11)
    - Apply criteria 2, 3, 4, 6 and 7 only to rows whose scope status is in scope (R7.11); fail on a deferred row whose Verification lines name only existing artifact paths (criterion 12); an artifact path exists on a commit when it is a tracked file or a directory that holds a tracked file
    - Format registry check (R7.10 criterion 7): every entry of `docs/formats/index.toml` names an existing grammar file, codec module, round-trip test and fuzz target; an exchanged format of R7.10's list without an entry fails once a requirement that the list cites for it is in scope, or once R7.10 is in scope for a format that cites none, such as `dispatch` (see Notes, format registry)
    - Mutation target and exclusion checks (R7.13 criteria 5 to 7)
    - Switch rows R7.11 and R7.13 to in scope with the switch step (Notes): `tools/traceability-check/` is the last artifact of both rows (R7.11 criterion 12)
    - As built (2026-11-25): `tools/traceability-check/` fails on a requirement without a row and a row without a requirement, on a derived field that differs from `requirements.md`, on a row in scope with a missing artifact or a CI job that the workflow does not run, and on a deferred row whose artifacts all exist; an artifact exists when it is a tracked file or a directory that holds one. It runs in CI (`ci/jobs/trust.sh`). The first run made R7.12 and then R7.11 be switched. Open: job outcomes from the CI API (criterion 3), the pending report at a release tag, the format registry, the mutation targets
    - Since 2026-11-26 (later): the format registry check (`formats.rs`, R7.10 criterion 7) with `docs/formats/index.toml`: an entry names an existing grammar file under `docs/formats/`, codec module, round-trip test and fuzz target, and a size limit; a format that a requirement in scope is cited for must be registered. Four formats are registered, each with a grammar that was written for it: the Result message, the Result_Cache entry, the `proof.json` extension and the Certificate_Store manifest. **A decision that is not in the requirements:** six formats that are owed, because R1.3, R1.7, R5.3, R5.4, R7.7 or R7.8 is in scope, cannot be registered yet, and are recorded as `[[pending]]` with what is missing and why (protocol messages, status report, Worker registry, checker output, Lock_File, checker entries of `docs/tcb.toml`). A pending record does not fail the check; every run prints it. Without it `ci/traceability` would fail until those grammars, round-trip tests and fuzz targets exist; the user may prefer that. Since later that day three of the six are registered (protocol messages, status report, Lock_File); the Worker registry, the checker output and the checker entries of `docs/tcb.toml` are still pending. Open: job outcomes from the CI system (criterion 3) and the pending report at a release tag, the mutation targets (checked by `mutants-gate --check` in the same job)
    - Since 2026-12-11: job outcomes and pending (criteria 3 and 8), in `outcomes.rs`. `fetch.py` (standard library only) asks the CI system for the jobs of the run under test and for the runs of the scheduled workflow, and `traceability-check --outcomes <dir>` judges them: a `ci/` job that a row in scope names and that did not pass on the commit fails the check (the names are those of the steps, which carry the job names); for a `sched/` job, the acceptable run is the most recent run, at most `DP_SCHED_MAX_AGE_DAYS` old, on the commit under test or an ancestor of it with no file under the job's declared input paths changed since; the check fails if that run did not pass, and a job without one makes the requirements that name it pending, which every run prints and which fails on a commit that carries a release tag. `ci/traceability` runs it when `GITHUB_RUN_ID` is set (the job has `actions: read`, the whole history and the tags). Tests: 6 unit tests of the rules and `tests/outcomes.rs`, which runs the program on a Git repository and the two answers of the API, served by a local stand-in. **Decisions that are not in the requirements:** `<TBD-25>` has the working value 8 days in the workflow; and `tools/traceability-check/not-gating.toml` names the two jobs that the workflow reports and does not gate on (`ci/kani` and `ci/repro-build`, the jobs with `continue-on-error`), each with its reason; the check prints them on every run, and a record fails the check once its job passes. Not verified: anything against GitHub itself; `fetch.py` and the workflow change have run against the stand-in only, and the first run on GitHub will show whether the shapes of the answers are as assumed
    - _Requirements: 40.2, 40.3, 40.4, 40.6, 40.7, 40.8, 40.10, 40.11, 40.12, 39.7, 42.5, 42.6, 42.7_
    - _Properties: 37_

  - [x] 2.3 Write the traceability-checker self-test with seeded mutations
    - **Property 37: Every requirement is mechanically verified and the tests catch bugs** (traceability part)
    - Unit tests plus a self-test on mutated copies of `requirements.md`, `docs/traceability.toml` and the workflow: every change of P7.11.6 must fail the check, including scope-aware cases (a missing artifact fails only for in-scope rows)
    - Scope-switch cases (P7.11.11): adding the last missing artifact of a deferred row without switching the row fails `ci/traceability`, a missing artifact of a deferred row alone does not, and a directory artifact counts as existing only when it holds a tracked file
    - As built (2026-11-25): unit tests in the tool with seeded changes of the table and of the requirements (eleven kinds), and the scope cases: a missing artifact fails only for a row in scope, a complete deferred row fails, a directory counts only with a tracked file. Open: mutated copies of the workflow
    - Since 2026-11-26: `tools/traceability-check/tests/self_test.rs` runs the check on copies of this repository's `requirements.md`, `docs/traceability.toml`, the rendered table, the workflows and the list of tracked files, with one change each (12 tests): every artifact of every row in scope removed in turn; an artifact of a deferred row removed (no failure); every deferred row completed without being switched, completed but for one artifact, and with a file in place of a directory; a job renamed in the workflow and in a Verification line; `ci/lean-partition` removed; each dependency of the job of `ci/traceability` removed; the declared inputs of each scheduled job removed; a requirement without a row; a Verification line without a job under every row in scope and under a deferred one; the A1 and A3 lines of every Soundness-critical row in scope removed; a scope status removed. For this the checker gained the checks that the changes need: levels by class and complete Verification lines for rows in scope (criteria 4 and 6), `ci/traceability` after every other `ci/` job, and declared input paths of scheduled jobs (criteria 9 and 10; `sched.yml` declares them in a comment above each step). Open: the change on a release-tagged commit, which needs job outcomes from the CI system
    - Since 2026-11-26 (later): 15 tests; added: each artifact of each registry entry removed, each owed format taken out of the registry, and trust items and triples that differ from the requirements
    - **Validates: Requirements 40.1, 40.2, 40.3, 40.4, 40.5, 40.6, 40.7, 40.8, 40.9, 40.10, 40.11, 40.12, 42.5, 42.6, 42.7**

  - [x] 2.4 Write `docs/tcb.toml` and implement `tools/tcb-check/` (C20)
    - Items from Trusted items, Assumptions, Non-goals and F1–F4 of `requirements.md`, including AS-35 to AS-40 with status To check and TB-23 as a trusted item (part of NG-2, every label); checker entries, `checker_output`, `outcome_label` and `information_order` tables (Data Models)
    - `tools/tcb-check/` matches items against the Lock_File, the Trust subsections and the trust items of `docs/traceability.toml`, and regenerates `docs/tcb.md`
    - As built (2026-11-25): `docs/tcb.toml` lists the 78 items of `requirements.md` (23 TB, 40 AS, 11 NG, F1 to F4), each with the requirements whose Trust subsection cites it (derived by `tcb-check --write`), the eight tools of the Lock_File with what each is trusted for (written by hand), and the information order. `tools/tcb-check/` fails when the items, their status or their citing requirements differ from `requirements.md`, when a Trust subsection cites an undefined identifier, when a trusted item is cited nowhere and not marked as holding for every label, when the tools differ from the Lock_File or a solver, checker or printer is not tied to its Non-goal, and when the information order is not the one dp-core implements (which closes the open point of 4.3); it writes `docs/tcb.md`. Open: the `checker_output` and `outcome_label` tables
    - Since 2026-12-11: the two tables. `docs/tcb.toml` has `[[checker_output]]` (for ethos: exit status 0 with the answer `correct` is accept, status 0 with `incomplete` is accept-with-trust-steps, anything else is reject) and `[[outcome_label]]` (accept gives certified, accept-with-trust-steps gives checked-incomplete, reject gives no proof label); `dp_formats::tcb::tables` reads them strictly, with `classify` and `label`. `tcb-check` fails when a row is missing or doubled, when an outcome has no label or a label that is not the one dp-core implements, and renders both tables in `docs/tcb.md` (seeded tests). The code follows the tables and holds no copy: `dp_cert::outcome` classifies the checker's output through the document's rows, the Front_End reads the tables at Session start, and the fuzz harness of the checker output uses them. **A change of behaviour:** an answer `incomplete` of the checker was a rejection before; it is now checked-incomplete, which is no proof and stores no certificate (`tests/sim/faults.rs`, a Session whose checker accepts on trust)
    - _Requirements: 37.1, 37.2, 37.3, 37.4, 37.5, 37.6, 37.7, 37.8_
    - _Properties: 36_

  - [-] 2.5 Write self-tests for `ci/repro-build`, `tools/tcb-check/` and `tools/patch-check/`
    - **Property 36: Builds are reproducible and the trust story is consistent**
    - Seeded mutations: a Lock_File entry without hash, a missing tool, a patched build marked Unpatched_Solver, a trusted item without reason or requirement ID, a Trust-subsection ID missing from `docs/tcb.toml`, a patch without header fields or over `<TBD-21>` lines
    - As built (2026-11-25): for `tools/tcb-check/` only: thirteen seeded disagreements, each of which must be found
    - Since 2026-11-26: `tools/lock-check/tests/self_test.rs` (7 tests) and `tools/patch-check/tests/self_test.rs` (4 tests) on changed copies of this repository's `deps/lock.toml`, `expected.toml`, `Cargo.lock` and patches: each of the 17 tools without its entry; each entry without its hash line, with an empty or malformed hash, and without a platform; each patched build marked as an Unpatched_Solver; an entry of an unlisted tool, a second entry, another kind, a pending tool that is pinned; a changed `Cargo.lock`; the evidence of each Unpatched_Solver with two equal rebuilds, one rebuild, differing rebuilds and a right and a wrong published checksum; each header field of each patch removed; each dependency at and one line over the limit of changed lines; a patch that no entry names, an entry that names no patch, a patched build without a hash. Open: the dynamic part of `ci/repro-build` (the builds themselves), which needs Linux
    - **Validates: Requirements 36.1, 36.2, 36.6, 36.8, 36.9, 37.1, 37.2, 37.5, 37.6, 37.7, 37.8, 38.1, 38.2, 38.3, 38.4**

  - [x] 2.6 Implement `tools/purity-check/` (C20)
    - Dependency closure of dp-core against the allow-list; syntax scan for banned interfaces (file, network, clock, randomness, threads, processes, global mutable state); `registry.toml` against the public functions of dp-core and the in-scope rows (R7.3)
    - As built (2026-11-25): `tools/purity-check/` with `allow.toml` (creusot-std and what it depends on), a scan of dp-core's sources for names of files, network, clocks, randomness, threads, processes, environment, output, statics, `unsafe` and foreign code (comments and string contents are not scanned), and `registry.toml`, which must list exactly the 28 public functions of dp-core, 20 of them as decision functions with what they decide. Open: the comparison of the registry with the rows in scope
    - Since 2026-11-26: the registry is compared with the rows in scope (R7.3 criterion 4, P7.3.4): every function that `docs/traceability.toml` names for a requirement in scope is a registered decision function of dp-core. A function that dp-core does not have can be recorded under `[[missing]]` with its requirement and a reason, and is then printed on every run; the record fails once the function exists or is no longer owed. The first run found one: `fragment_ok`, which R5.3 names. It was written the same day (see 16.x below and `crates/dp-core/src/fragment.rs`), so nothing is recorded as missing
    - _Requirements: 32.2, 32.3, 32.4_
    - _Properties: 35_

  - [x] 2.7 Implement `tools/patch-check/` (C20)
    - Patch headers (purpose, requirement IDs, upstream status), application to the pinned upstream version, build, changed lines per dependency at most `<TBD-21>`, Lock_File hashes of patched builds, no patched build marked Unpatched_Solver (R7.9, R7.7 criterion 8)
    - Switch row R7.9 to in scope with the switch step (Notes): `tools/patch-check/` is its only artifact (R7.11 criterion 12)
    - As built (2026-11-26): `tools/patch-check/` does the static part: the header fields of each patch, at most 600 changed lines per dependency (a working value for `<TBD-21>`; the why3find patch has 402), every patch named by a Lock_File entry and every named patch there, and no patched build without a pinned hash or marked Unpatched_Solver; with unit tests of each seeded fault. It runs in `ci/jobs/trust.sh`. That a patch applies and builds stays in `ci/jobs/patches.sh`, which needs the Nix builds. Row R7.9 switched
    - _Requirements: 38.1, 38.2, 38.3, 38.4, 36.8_
    - _Properties: 36_

  - [x] 2.8 Implement `tools/mutants/` and the `sched/mutants-weekly` gate (C20)
    - cargo-mutants configuration for dp-core, dp-cert, dp-formats, dp-canon, dp-frontend and dp-replay; per-crate score threshold `<TBD-19>`; `targets.toml` generated from the `functions` fields of in-scope Soundness-critical rows; `exclusions.toml` schema whose equivalence artifacts (Creusot proof or Kani harness with recorded bounds) are run against their mutant; registered decision functions must be killed by dp-core or `tests/sim/` tests (R7.3 criterion 5)
    - As built (2026-11-25): `tools/mutants/` with `targets.toml` (every function that is no logic function of `verdict.rs`, `labels.rs`, `cache_key.rs` and `calibration.rs`, and `decide` of `frontend.rs`; threshold 100 %), `exclusions.toml`, and the gate `mutants-gate`, which reads cargo-mutants' outcomes and fails on a surviving mutant of a target, on a target without mutants, below the threshold, and on an exclusion that matches no survivor or names no artifact. `ci/jobs/mutants.sh` runs both (`sched/mutants-weekly` in `sched.yml`, nine minutes for 388 mutants); the static check of the targets against the Soundness-critical rows runs in `ci/jobs/trust.sh`. First run, before the property tests of this day: 19 of 83 mutants of the targets caught. Now: 166 caught, none survived, 4 excluded as equivalent, each with its diff in `tools/mutants/equivalent/` and a Creusot proof of the mutated function against its unchanged contract (`tools/mutants/equivalence.sh`). Open: the other crates of the task (dp-cert, dp-formats, dp-canon, dp-frontend, dp-replay); mutants of non-target functions are reported by cargo-mutants and not gated (62 survive in dp-core, most of them in logic functions, which no test can see)
    - Since 2026-11-26: the gate also judges whole crates by their score (`[[crate]]` in `targets.toml`: the package, the packages whose tests judge it, and a threshold): dp-formats, dp-cert, dp-replay and dp-frontend; dp-canon has no code. `ci/jobs/mutants-weekly.sh` runs cargo-mutants once for the targets and once per crate and gives every outcome file to the gate, with `DP_REQUIRE_TOOLS` set, so that a test that cannot find its tools fails instead of passing by skipping. First run (2 h 26 min for 1555 mutants, six at a time on this machine): targets 176 caught, none survived, 4 excluded (`fragment.rs` is a target now); dp-replay 73 of 73. Two faults of the measurement were found and are fixed in the script. The tests of dp-replay skipped, because the program dp-frontend was not built for them, and all its mutants survived unseen. And cargo-mutants takes its time limit from the tests of the mutated crate alone, while the mutants run the other test packages too, so a run that was only slow counted as a hanging mutant, which counts as caught; the script now gives a floor of 120 s. For dp-formats, dp-cert and dp-frontend the run therefore gives only bounds (421 of 421, 160 of 161 and 317 of 370 with the time limits counted; 366, 119 and 226 by a failing test), and their thresholds are the lower bounds, 86 %, 73 % and 61 %, to be raised to the scores of the first weekly run. The survivors led to tests that were missing: what counts as the checker's acceptance, a step taken on trust, an entry with one changed file, the command lines and the pipeline (dp-cert), strings in the proof reader, and a Session whose checker rejects a certificate (`tests/sim/faults.rs`: before, `accepted` could be ignored there without a test noticing). Open: the thresholds of three crates are bounds; 53 mutants of dp-frontend survive, 45 of them in `session.rs` (most in the measurement and reporting code); the weekly job has not run on GitHub, where it will take longer than here
    - Since 2026-12-11: the thresholds are scores. Two faults of the measurement were found and fixed first. A property test that failed on a mutant could spend the whole time limit making its input smaller, so the mutant was counted as one that hangs: the job sets `DP_PROPTEST_NO_SHRINK`, which the shared proptest configuration obeys. And the fuzz smoke test took 196 s for a reason of this day, the checker entry of the TCB_Document being read again for every input (`dp_cert::checker_entry` now reads it once; 13 s). `ci/jobs/mutants-weekly.sh` ran whole here (3 h 54 min, 2281 mutants) and its gate passes: targets 176 caught, none survived, 4 excluded; dp-formats 965 of 1059, dp-cert 157 of 161, dp-replay 86 of 86, dp-frontend 307 of 381. The mutants that reach the time limit (19, 22, 0 and 32) are loops that do not advance and Sessions that wait for a step which the mutant removed. For the 94 survivors of dp-formats, `crates/dp-formats/tests/edges.rs` was written (a decoder says what it refuses and does not leave it to the canonical check behind it; limits at exactly the limit; the escapes of JSON; the small readers of `dp.toml` and of the registry); the survivors were run again and 76 are caught, which makes 1041 of 1059. The 18 left are in the tie rule of the JSON number printer and in the pretty printer, most of them changes that no input can show. The thresholds in `targets.toml` are one point below the scores: 0.97, 0.96, 1.0 and 0.79. What is not done: 74 mutants of dp-frontend survive, 19 of them in the code of the measurement runs (`measure*`, which no test runs; measurement work is postponed), most others in counters of the report and in conditions of the Session loop; and the weekly job has not run on GitHub, where it will take longer than here and where nothing of it could be checked from this machine
    - _Requirements: 42.1, 42.2, 42.3, 42.4, 32.5_
    - _Properties: 35, 37_

  - [x] 2.9 Write self-tests for `tools/purity-check/`
    - **Property 35: The decision core is pure, deterministic and exercised** (purity part)
    - Seeded violations: a dp-core dependency outside the allow-list, a call to each banned interface, a registry entry naming no public function, an in-scope decision function without entry
    - As built (2026-11-25): unit tests in the tool: a use of each banned interface, a dependency outside the allow-list, a registry entry that names no public function, a public function without entry, a decision function that does not say what it decides
    - Since 2026-11-26: the scope check on seeded registries: a function in scope that is a helper only, one that dp-core does not have, one recorded as missing for another requirement, without a reason, although it exists, and for a requirement that no longer names it
    - **Validates: Requirements 32.2, 32.3, 32.4**

  - [x] 2.10 Write self-tests for the mutation gate
    - **Property 37: Every requirement is mechanically verified and the tests catch bugs** (mutation part)
    - A fixture crate with a surviving mutant of a soundness-critical target (gate fails), a matching exclusion with a passing Kani artifact (gate passes), a failing artifact (gate fails), a score below the threshold (gate fails)
    - As built (2026-11-25): unit tests of the gate on seeded outcomes: a surviving mutant of a target, the same with an exclusion, an exclusion without an artifact, at another line or for a caught mutant, a target without mutants, a score at and below the threshold. Not a fixture crate: the outcomes are written by hand in cargo-mutants' format
    - Since 2026-12-11: the fixture crate. `tools/mutants/tests/fixture/` is a workspace of its own with one target function, a test that leaves one mutant alive, and a Kani harness; `tools/mutants/tests/fixture.rs` runs cargo-mutants on it and gives the outcomes to the gate: the surviving mutant of the target fails the gate; with an exclusion whose Kani harness passes on the mutant (`kani` in `exclusions.toml`: the diff, the package, the harness and the recorded unwinding bound, which `mutants-gate` applies and runs) the gate passes; with an artifact that fails on the mutant the gate fails; and a threshold above the score fails. The test needs cargo-mutants and Kani, which the default shell of the flake has; it skips without them and fails under `DP_REQUIRE_MUTANTS`, which `ci/jobs/mutants-weekly.sh` sets (21 s here)
    - **Validates: Requirements 42.1, 42.2, 42.3, 42.4**

- [ ] 3. Implement dp-formats for the stage-1 formats
  - [x] 3.1 Implement the canonical S-expression codec and hashing (C16, D-7, TB-1)
    - Length-prefixed atoms, strict parser with the size limit `<TBD-22>` checked before parsing, duplicate-field and trailing-byte rejection, errors naming the format and a byte offset; canonical printer; pretty printer
    - `H(tag, x…)` with the domain tags of Data Models; `docs/formats/index.toml` registry with grammar file, codec module, round-trip test, fuzz target and size limit per format; each format's entry is added by the sub-task that adds the last of its four artifacts (R7.10 criterion 7, see Notes)
    - As built: `sexp.rs` (strict parser, canonical and pretty printers, stream prefix parser), `hash.rs`, `docs/formats/canonical-sexp.abnf`, property tests. Open: the fuzz target, `docs/formats/index.toml`, and `<TBD-22>`, which callers pass as a parameter
    - Since 2026-11-26: the fuzz target `fuzz/sexp/` (what the parser accepts is the canonical print; the stream parser and the parser of a whole value agree; the size limit is checked first), run by `ci/fuzz-smoke`; and `docs/formats/index.toml` (task 2.2). Open: `<TBD-22>` is still a parameter of the callers; the canonical S-expression itself is no entry of the registry, because it is the encoding under the exchanged formats and not one of R7.10's list
    - Since 2026-12-11: `<TBD-22>` is one named value per format, in `crates/dp-formats/src/limits.rs` (result message, protocol message and status report 2^28 bytes; cache entry 2^24; proof-file extension member, Lock_File and `dp.toml` 2^20; certificate manifest 2^16; `dispatch` message 2^30; one record of an event trace 2^28, which the registry had left open). The programs that read a format pass its constant, and none chooses a limit of its own; `crates/dp-formats/tests/limits.rs` fails when `docs/formats/index.toml` and the constants differ in a format, an order or a value, and when a limit of the registry is left open. The Lock_File and `dp.toml`, whose parsers took no limit, now check theirs before parsing. Not registered, so constants without a registry entry: the Worker registry, the TCB_Document, and the state files that only their writer reads. Tests and fuzz targets still pass limits of their own, to test the mechanism
    - _Requirements: 39.1, 39.2, 39.3, 39.5, 39.6_
    - _Properties: 34_

  - [x] 3.2 Implement the stage-1 format modules
    - `proof.json` extension in `crates/dp-formats/src/proofjson.rs` (`DpEntry` as a base64 member `dp`, `dp-lock`, conflict and Invalid fields, absent markers), Lock_File, Result_Cache entry, Result message, project configuration `dp.toml` (canonical TOML, holding the Solver_Configuration file grammar and the `tracing_retention` option), `dispatch` (the why3find bridge requests and replies, D-2, D-3), event trace record, canonical JSON (RFC 8785) helpers; grammars in `docs/formats/`
    - `decode_label` with its Creusot contract: any string outside the label set decodes to a non-proof outcome
    - As built: `proofjson.rs` (`DpEntry` with the label, the replay fields, the Invalid field, the conflict field and the absent markers, base64 member `dp`; the certificate and the Partition tree hash are always absent), `cache.rs`, `lockfile.rs`, `cluster.rs` (with offers, heartbeats and the Calibration and local limit in the signed Result), `dispatch.rs`; `decode_label` in dp-core `verdict.rs` with its Creusot contract (a name that is not exactly a proof label is a non-proof outcome). Open: `dp.toml`, the event trace record as a format module, canonical JSON helpers, grammars in `docs/formats/`
    - Since 2026-11-26: grammars in `docs/formats/` for the Result message, the Result_Cache entry, the `proof.json` extension, the Certificate_Store manifest, the protocol messages, the status report and the Lock_File, each registered in `docs/formats/index.toml`; `dp.toml` is `dptoml.rs` (since task 4.11). The Lock_File has a canonical layout and a printer (`LockFile::print`): the header line, then every tool and platform table with its fields in one order; `deps/gen-lock.sh` writes that layout (its second comment line is gone). Open: the event trace record as a format module, canonical JSON helpers, grammars for `dispatch`, `dp.toml` and the three formats that the registry lists as pending
    - Since 2026-11-26 (later): the event trace record is a format module (`trace.rs`: `Record`, and `decode_all` for a whole trace, which finds the end of a record by its lengths, because an input may hold line feeds); the trace writer of dp-shell prints through it. Grammars for `dispatch` and the event trace. Open: canonical JSON helpers, a grammar for `dp.toml`
    - Since 2026-12-11: canonical JSON, `cjson.rs` (RFC 8785): a value type whose objects are in the order of the UTF-16 code units of their names, the printer (numbers as ECMAScript prints a double, with the even digit of two that are as near; strings with the shortest escapes), a reader of any layout that refuses a member twice, a reader of the canonical form alone, and JSON Lines; every error has a byte offset, and the size limit is checked first. Tests: the number table of appendix B and the examples of the standard, the error offsets, the round-trip laws in `roundtrip.rs`, the fuzz target `fuzz/cjson/`, and `cjson_ecmascript.rs`, which compares 64,997 generated numbers and strings with `JSON.stringify` of node byte for byte (it runs where `node` is on the path, which is this machine and not the shells of the flake). The grammar is `docs/formats/canonical-json.abnf`. The record file of a measurement run is the first user: its lines are printed by `cjson` (`tests/sim/faults.rs` reads the records of a Session back with the canonical reader). The grammar of `dp.toml` is `docs/formats/solver-configuration.abnf`, registered since task 4.11, so nothing of this task is open. The formats of the evaluation that will use canonical JSON (run manifests, raw-measurement records as a registered format) belong to the evaluation tasks
    - _Requirements: 39.1, 39.4, 10.5, 31.1, 31.3, 31.7, 31.11, 34.3, 36.5_
    - _Properties: 30, 34_

  - [x] 3.3 Implement the canonical-input check (A3)
    - `crates/dp-formats/src/canonical_check.rs`: `print(parse(b)) = b` for Result messages, Result_Cache entries, the Lock_File and `proof.json` extension fields; failures discard the input (R1.3 criterion 8)
    - As built (2026-11-26): `canonical_check.rs` has the check, with the error that names the format and the offset of the first differing byte. Each decoder of the four formats calls it on what it read, so no caller gets a value without it: `Entry::decode`, `DpEntry::decode` and `from_member`, `Message::decode` (every protocol message, the Result message under its own name) and `LockFile::parse`. For the three S-expression formats the strict parser already left one form per value, and the check states that as one rule. For the Lock_File it is new behaviour: a text in any other layout than the printer's is refused, also with a comment or an empty line more, so one set of pins has one text and one hash; a Session and the replay tool stop on it (`tests/integration/pins/`, `tests/replay/tamper/`). `LockFile::parse_lenient` reads any layout and is for the tests of the tools that judge a Lock_File's contents. Tests: `crates/dp-formats/tests/prop_canonical.rs` (whatever a decoder accepts is its own print, after any byte was changed, removed or added), `lockfile_canonical.rs` (the repository's Lock_File is canonical; twelve changes of layout are refused at their byte), `fuzz/lock_file/`
    - _Requirements: 39.8, 3.8_
    - _Properties: 34_

  - [x] 3.4 Write round-trip, strictness and fuzz tests for the stage-1 formats
    - **Property 34: Exchanged formats parse strictly and print canonically**
    - `crates/dp-formats/tests/roundtrip.rs` (the three round-trip laws, offsets, size limit, duplicates, trailing bytes, canonical-only acceptance) for every stage-1 format, `dispatch` included; fuzz targets `fuzz/proofjson/`, `fuzz/config_parser/`, `fuzz/cache_entry/`, `fuzz/lock_file/`, `fuzz/result_message/` (the parser alone; task 15.13 puts it in front of `accept_result`), `fuzz/dispatch/` and `fuzz/trace_record/`, run by `ci/fuzz-smoke` and `sched/fuzz-nightly`
    - Registry entries in `docs/formats/index.toml` for the stage-1 formats, each naming its grammar file, codec module, round-trip test and fuzz target
    - As built so far (2026-11-26): the fuzz targets `fuzz/proofjson/`, `fuzz/config_parser/`, `fuzz/cache_entry/`, `fuzz/result_message/`, `fuzz/lock_file/` and `fuzz/sexp/` and the registry entries of seven formats exist; the round-trip laws are in the property tests of each format (`prop_*.rs`) and not in one `roundtrip.rs`. Open: `roundtrip.rs` with the offsets, size limits and duplicates for every format, `fuzz/dispatch/`, `fuzz/trace_record/`
    - Since 2026-11-26 (later): `crates/dp-formats/tests/roundtrip.rs` states the laws once and applies them to eight formats (the canonical S-expression, the protocol messages, the Result_Cache entry, the `proof.json` extension and its base64 member, both directions of `dispatch`, the event trace record, the Lock_File): the three round-trip laws, canonical-only acceptance of an input that differs from a valid one in one byte and of any bytes, the size limit at the length and one byte under it, six kinds of bytes after a value, an item that is there twice, and a key that is there twice in the Lock_File; with the offset of every kind of error of the S-expression parser, and a check that every literal atom of a grammar in `docs/formats/` has the length that it says and that the tags which the codecs print are in their grammars. The generators of the formats moved to dp-testkit (`gen::sexp`, `message`, `dispatch`, `proofjson`). Fuzz targets `fuzz/dispatch/` and `fuzz/trace_record/`; `dispatch` and the event trace are registered, so the registry has nine formats. Open: an error of a decoder above the S-expression parser names its format and the field, and no byte offset (R7.10 criterion 2 asks for one); the round-trip test of `dp.toml` is `prop_config.rs`
    - Since 2026-12-11: byte offsets (R7.10 criterion 2). A decoder above the parser reads a tree without offsets; since the parser takes the canonical print alone, the offset of a value in the input is its offset in the print of the tree. `sexp::Fault` is the error of those decoders: what was wrong and the value that it is about, and `located` gives the byte. Every error of `cluster.rs`, `dispatch.rs`, `cache.rs`, `proofjson.rs` and `trace.rs` names its value (an error about the number of items names the list); an error in a `dp` member is at a character of the base64 text, and one in a trace is at a byte of the whole trace. The Lock_File and `dp.toml` give the byte of a syntax error, the first byte that is not canonical, or the line of the entry or option that is refused. `roundtrip.rs`: every refusal of the S-expression formats names an offset inside the input; a property replaces one value of a valid input by one of the other kind and requires the error to be at that value or one around it, for six formats; and exact offsets for one error of each kind (three tests). `edges.rs` adds, after the mutation run of this day, that each decoder gives its own reason for a number that is not canonical, a tag that is no tag and a field that is neither absent nor a value
    - **Validates: Requirements 39.1, 39.2, 39.3, 39.4, 39.5, 39.6, 39.7, 39.8**

  - [-] 3.5 Write property tests for `proof.json` encoding
    - **Property 30: proof.json and the Creusot_CLI report labels faithfully** (encoding part)
    - `crates/dp-formats/tests/prop_proofjson.rs`: label, conflict, Invalid, replay fields with absent markers and import fields survive write and read; unknown labels decode to non-proof
    - As built: `prop_proofjson.rs` covers the label, the replay fields with absent markers, the conflict and Invalid fields, base64 with one text per value, and rejection of unknown labels. Open: import fields, which the encoding does not carry yet
    - **Validates: Requirements 31.1, 31.3, 31.7, 31.10, 31.11, 10.5, 10.7**

  - [x] 3.6 Write snapshot tests for the pretty printer
    - Pretty-printed forms of each stage-1 format re-parse to the same value
    - As built (2026-11-26): the pretty printer of `sexp.rs` wrote a rendering that abbreviated long atoms and was never read. It now loses nothing: bare words, quoted text, and `#` with hexadecimal digits for atoms that are no text; a list on one line if it fits in 100 columns and item by item otherwise. `parse_pretty` reads it back, and the same notation written by hand. `crates/dp-formats/tests/pretty.rs`: any value reads back from its rendering, two values have two renderings, the reader is total with offsets inside the text; and one value of each stage-1 format with its rendering kept in `tests/snapshots/` (12 files, written again with `DP_BLESS=1`), each of which reads back to its value. The Lock_File is text already, so its print is its snapshot
    - _Requirements: 39.3_

- [x] 4. Implement the dp-core decision core for the proved-standalone path
  - [x] 4.1 Implement the machine interface, trace actions and the Front_End machine skeleton (C4)
    - Create `machine.rs` (`Machine`, `Step`), `trace.rs` (`TlaAction`, generator of `verification/tla/actions.toml`) and `frontend.rs` (the Front_End machine of the Scheduler and Verdict_Recorder) handling Session start, Goal announced, print facts, cache facts, prover call, local process exit and final write; inputs carry `now`; ordered collections only, as strictly increasing vectors (Creusot has no `BTreeMap` contracts), with state rules as Creusot type invariants
    - As built: `frontend.rs` is the whole Front_End machine of the distributed slice (Session start, Goal announced, prover call, print facts, cache hit, local run, remote Result, Job not run, cancellation, Cluster lost, tick, why3find done) with Creusot contracts on `step` (a finished Session takes no step, Goals are kept, recorded Verdicts are kept) and on `decide` (a proof decision implies a standalone and authentic Result); `crates/dp-core/tests/prop_frontend.rs` runs random Sessions against it. Open: the generator of `verification/tla/actions.toml`, action names taken from `Coordinator.tla` (task 14), and the final write as an input
    - Since 2026-12-10: `verification/tla/actions.toml` exists and is generated. `TlaAction::spec` in `trace.rs` maps each of the 22 action names to the action of `Cluster.tla` that a step with that name is, and to nothing for a step of the Front_End or of a Worker, which the specification does not model, and for a Coordinator step that leaves its state as it is. `crates/dp-core/tests/actions.rs` writes the file (`DP_BLESS=1`) and fails when it is not current or names an action that `Cluster.tla` does not define. `verification/tla/trace_check.py` reads the file: a record whose action is not in it stops validation, and the script refuses to run when the names that it has rules for are not those that the table maps. The final write is the input `Why3findDone` with the action `FinalWrite`. The specification is `Cluster.tla` (task 14 names `Coordinator.tla` for the earlier, smaller model)
    - _Requirements: 32.1, 32.2, 5.10_
    - _Properties: 10, 35_

  - [x] 4.2 Implement `labels.rs` (`classify`, `most_informative`) with Creusot contracts
    - why3find's classification of prover answers (AS-31); information order read from the TCB_Document
    - Open: the information order is fixed in `labels.rs`; comparing it with the TCB_Document waits for `docs/tcb.toml` (task 2.4)
    - Since 2026-11-25: `docs/tcb.toml` has the information order, and `ci/tcb-check` fails when it is not the order that dp-core implements (`implemented_order` in `tools/tcb-check`); the answer table of the pinned why3find is in `prop_verdict.rs` (task 4.10)
    - _Requirements: 31.5, 31.6_
    - _Properties: 30_

  - [x] 4.3 Implement `verdict.rs` for the proved-standalone path with Creusot contracts (C4)
    - `accept_result` for local Results, `label` with the fail-safe rule (proved-standalone only under every condition of R7.1 criterion 2; every Result that needs certification is unchecked until stage 5), `record_verdict` (at most one Verdict, never changed), `cache_label`, `final_verdicts`; contracts state P7.1.1, P7.1.3, P7.1.5, P7.1.6
    - As built: `final_verdicts` is `final_label`, the end-of-Session label of one Goal; four planted weakenings of `label` and `record_verdict` were each rejected by Creusot
    - _Requirements: 30.1, 30.2, 30.4, 30.5, 30.6, 31.4, 5.1, 5.8, 5.13, 41.2_
    - _Properties: 1_

  - [x] 4.4 Implement `cache_key.rs` with Creusot contracts and a Kani harness (C15)
    - `encode_key` (length-prefixed canonical S-expression of the R7.5 lookup fields), `lookup_ok`, `validate_entry`; `verification/kani/cache_key.rs` for injectivity
    - As built: `cache_key.rs` with `encode_key`, the lemma `encoding_injective`, `lookup_ok` and `validate_entry`, all proved by Creusot; `calibration.rs` with `scale`. Open: the Kani harness `verification/kani/cache_key.rs`
    - Since 2026-11-26: `verification/kani/cache_key.rs` verifies that `lookup_ok` is equality of encodings (lists of up to three atoms, byte strings of up to two bytes) and that an encoding is accepted for itself. Injectivity of `encode_key` is proved by Creusot for all inputs (`encoding_injective`); two Kani harnesses for it were tried on 2026-12-10 and removed, because Kani decided neither within ten minutes (the note is in the harness file)
    - _Requirements: 34.1, 34.2, 34.5, 34.9, 34.10, 34.11_
    - _Properties: 29_

  - [x] 4.5 Implement `config.rs` `validate_config` for the project configuration
    - Create `crates/dp-core/src/config.rs`; checks: the cluster option value (well-formedness through the address parser that task 4.11 adds, D-13), Local_Fast_Pass budget with default `<TBD-1>`, fallback option, invalid-answer policy, certify-all value, cross-goal without within-goal sharing; heartbeat margin `<TBD-31>` + D < min(`<TBD-5>`, `<TBD-7>`, `<TBD-32>`)
    - As built: `crates/dp-core/src/config.rs`, proved by Creusot (`validate_config` accepts exactly the valid settings): the cluster address fact, registry and operator key with the cluster option, local jobs, seeds between 1 and 64 and only with the Cluster, the heartbeat period at most half of the silence limit, certify-all off (certification is not built), the bounded trace size. Open: the Local_Fast_Pass budget, the fallback option, the invalid-answer policy, the sharing options, and the heartbeat margin against D and `<TBD-5>`, `<TBD-7>`, `<TBD-32>`
    - Since 2026-12-10: the remaining checks, each with its option and, where it has one, its behaviour.
      - Local_Fast_Pass budget (`local.fast_pass_seconds`, `DP_FAST_PASS_SECONDS`): a budget that is set must be positive (`ConfigError::FastPassBudget`); a call of the first pass gets the smaller of the limit that why3find asks for and the budget, for its run, its Cache_Key and its answer (R1.2 criteria 5 to 7). No default is committed for `<TBD-1>`: without the option the limit is why3find's own.
      - Fallback option (`cluster.fallback`, `DP_FALLBACK`): `local` (the default) or `unresolved`; any other value is refused with the value. `unresolved` is built in the Front_End machine: once the Cluster is lost, a call that it was answering gets the most informative outcome of its race so far, and a later call that it would have answered is unresolved at once; nothing of them runs on this machine (R1.6 criteria 5 to 7). A Session whose Coordinator cannot be reached at its start now goes the same way (R1.1 criterion 5): before, it proved locally whatever the option said, because it never counted as having had a Cluster.
      - Invalid-answer policy (`portfolio.invalid_answer`, `DP_INVALID_ANSWER`): `continue` (the default) or `stop`; with `stop`, an accepted Invalid answer that is not lemma-dependent ends its race without a winner (R2.2 criteria 15 to 17).
      - Certify-all: `DP_CERTIFY_ALL` takes `on` and `off` as R5.5 criterion 5 names them, and `true` and `false`; in `dp.toml` it is a TOML boolean.
      - Sharing (`sharing.within_goal`, `sharing.cross_goal`): cross-goal without within-goal sharing is refused with both options named (R4.2 criterion 8). **A decision that is not in the requirements:** sharing is not built, so `within_goal = true` is refused too (`ConfigError::SharingNotBuilt`), and not accepted without effect; the check goes when stage 6 is built.
      - Heartbeat margin (R1.6 criterion 18): an accepted configuration has two heartbeat periods in its silence limit, which gives `<TBD-31>` + D < the silence limit for every delay D below one heartbeat period (`heartbeat_margin.rs`); dp-coordinator and dp-worker now refuse heartbeat options that break the same rule; and `tests/sim/` asserts the rule of the criterion itself for its constants and the largest delay of its fault model. The four parameters remain open; the Coordinator has one silence limit for Workers and Front_Ends (`<TBD-5>` and `<TBD-32>` are one value).
      - `validate_config` and the two new branches of the machine are proved by Creusot with the rest of dp-core
    - _Requirements: 1.6, 2.5, 2.7, 6.7, 6.18, 9.15, 9.17, 18.8, 25.5_
    - _Properties: 5_

  - [x] 4.6 Write property tests for labelling and Verdict recording
    - **Property 1: Proof labels come only from the two routes** (proved-standalone and legacy parts)
    - `crates/dp-core/tests/prop_verdict.rs` with umbrella `property_1_proof_label_routes` and `prop_record.rs`; fills `arb_session_events` in dp-testkit
    - As built (2026-12-10): `prop_verdict.rs` has the umbrella `property_1_proof_label_routes`. On any Result and any checker run it states the two labelling functions against R7.1 criteria 2 and 3 restated without dp-core; and it runs the Front_End machine over generated Sessions with certification on or off and certify-all on or off, and requires of every recorded Verdict its route: proved-standalone from a local run, an authentic Result or a cache hit of this step that meets criterion 2, never with certify-all; certified from a checker run of this step with every fact, on a call that awaited its certificate; `valid` to why3find only with such a Verdict; with certify-all every proof label certified, and with certification off (the legacy configuration, P7.12.2) every one proved-standalone. `the_generated_sessions_take_every_route` counts the routes over 1500 fixed Sessions in the three configurations, so the umbrella cannot pass by reaching nothing; four mutants applied by hand (a checker run taken for any call, certified without a store entry, proved-standalone under certify-all, the wrong label recorded) each fail it. `prop_record.rs` has the recording: the first Verdict of a Goal stays, Verdicts of different Goals commute, `verdict_of` finds what was recorded and nothing else, a proof label at the end of a Session was recorded, and the conflict mark. `arb_session_events` gained what the design's table names and the Sessions of `prop_frontend.rs` lacked: cache hits of local and of Workers' entries, outcomes of checker runs, and Sessions built from the lives of calls (`full_session`), because inputs in any order seldom took a call past its print. Not covered here: fault schedules and an adversarial Coordinator, which `tests/sim/` has
    - **Validates: Requirements 30.1, 30.2, 30.4, 30.5, 41.2**

  - [x] 4.7 Write property tests and run the Kani harness for the Cache_Key
    - **Property 29: Cache hits reuse only what nothing could have changed** (key part)
    - `crates/dp-core/tests/prop_cache_key.rs` with a weak test hash; fills `arb_cache_entry`
    - As built: `prop_cache_key.rs` (2026-11-25: the encoding is a function of the fields, a changed field changes it, fields of one length and other contents are told apart, and an entry is valid only with every validation field) and, since 2026-11-26, the Kani harnesses `verification/kani/cache_key.rs` (`lookup_ok` is equality of encodings, for lists of up to three atoms and byte strings of up to two bytes) and `verification/kani/calibration.rs` (`scale` is the rounded-down product for limits up to 256 microseconds and velocities up to 2^21 millionths; Kani's solver does not decide larger bounds in minutes, and no harness over all of `u64`). `ci/jobs/kani.sh` runs them and requires every harness verified; in CI it is a job that does not gate yet, because the flake's Kani has not been built on Linux. No weak test hash
    - Since 2026-12-10: the weak test hash. `prop_cache_key.rs` has a model of the store as the Front_End keeps it (one entry per key, which holds its own lookup fields) under a hash of two bits: over any sequence of stores and lookups of run descriptions that mostly differ in one field, a lookup returns only the last entry stored for its own description (P7.5.5); and a second test shows that under this hash a store that trusted its keys answers every colliding lookup wrongly, so the property is about `lookup_ok`. Also: the encoding has 14 atoms and one per option, with every field at its place; the import mark, each of the 15 ways of changing a description, and the seed 0 against no seed change it (P7.5.1, P7.5.3); and the lookup fields are named one by one, certify-all not among them, so that a new field does not compile until it is placed (P7.5.9). The generator of run descriptions moved to dp-testkit (`gen::run_description`). Kani: the four harnesses verify (29 s here); two more for `encode_key` were tried and removed, because Kani decided neither within ten minutes; Creusot proves that property. Determinism across processes (P7.5.2) is in `determinism.rs`. Open, and not of this subtask: the identity of the pinned checker is not among the lookup fields (P7.5.6). No label rests on that today, because a cached proof that needs a certificate is checked again in every Session; it belongs to the certification cache of stage 5
    - **Validates: Requirements 34.1, 34.2, 34.5, 34.9, 34.10, 34.11**

  - [x] 4.8 Write property tests for configuration validation
    - **Property 5: Invalid configurations and pin mismatches fail closed** (configuration part)
    - `crates/dp-formats/tests/prop_config.rs` and `crates/dp-core/tests/heartbeat_margin.rs`; fills `arb_config_text`
    - As built: `crates/dp-core/tests/heartbeat_margin.rs` (2026-11-26: `validate_config` accepts exactly when no option is wrong, an error names a wrong option, two heartbeats fit into the silence limit, every error is reached) and `crates/dp-formats/tests/prop_config.rs` (a `dp.toml` text reads back; an unknown option, a value of the wrong type and an impossible time are refused and named). Since 2026-12-10 the two are joined at the loader that the Front_End runs before it starts anything: `crates/dp-frontend/tests/prop_config_load.rs` generates valid configurations with each option in the file or in the environment, requires that they are accepted with every value as set, and then makes one option wrong in each of 12 to 24 ways that apply (no local job, seeds out of range or without a Cluster, a heartbeat that does not fit twice, certify-all alone, a certificate of no size, no checker, four malformed addresses, a registry that is missing or signed by another key, a Portfolio member that is unknown or there twice, values that are no numbers, an unknown key), each of which must be refused with the option, its source and its value in the message; and for any file of the format with any variables set, what is accepted keeps the rules of Property 5 (the heartbeat margin, races only with a Cluster, a Portfolio without a member twice, certify-all only with a checker). For this `config::load` takes its environment from a parameter (`load_with`). That a refused configuration starts nothing and leaves the project as it was is tested with the program (`tests/config.rs`). Left open, because the options do not exist yet (task 4.5): the Local_Fast_Pass budget (R1.2 criterion 7), the fallback option (R1.6 criterion 7), the invalid-answer policy (R2.2 criterion 17), cross-goal without within-goal sharing (R4.2 criterion 8), and the margin of R1.6 criterion 18 against the open parameters; and the address grammar of P1.1.9, which is task 4.11 (the parser also takes an address without `tcp://` and does not check the form of the host)
    - Since 2026-12-10 (later): complete with the options of task 4.5. `heartbeat_margin.rs` has the three new errors and the margin for every delay below a heartbeat; the generators of dp-testkit have the new options and refused values (a fallback and a policy that are none, a negative budget, a certify-all that is no boolean); `prop_config_load.rs` sets each new option in the file or the environment and breaks it (19 to 31 ways per configuration); `tests/config.rs` runs the program on each rejected value of R1.2 criterion 7, R1.6 criterion 7, R2.2 criterion 17, R4.2 criterion 8 and R5.5 criterion 5 and checks the message, the exit status 2 and that nothing was written; `prop_frontend.rs` and `tests/sim/faults.rs` test what the options do
    - **Validates: Requirements 1.6, 2.7, 6.7, 6.18, 9.17, 18.8, 25.5**

  - [x] 4.9 Write determinism tests for dp-core
    - **Property 35: The decision core is pure, deterministic and exercised** (determinism part)
    - `crates/dp-core/tests/determinism.rs`, the first file under `crates/dp-core/tests/`: every registered function and every stage-1 decision function (`classify`, `most_informative`, `accept_result`, `label`, `record_verdict`, `cache_label`, `final_verdicts`, `encode_key`, `lookup_ok`, `validate_entry`) returns equal outputs across processes and hash seeds; each later switch step adds the functions it registers
    - Switch row R7.3 to in scope with the switch step (Notes): `crates/dp-core/tests/` is its last artifact (R7.11 criterion 12)
    - As built (2026-11-26): `crates/dp-core/tests/determinism.rs` calls each of the 30 functions of the decision-function registry 300 times on inputs made from a counter (the three machines on runs of inputs from the test kit's generators with a fixed seed) and compares a digest of the printed outputs: twice in one thread, in four threads at once, and in four processes that the test starts, each with its own hash seeds and addresses and with another time zone and locale. A function with one output for all its inputs fails the test, the list of functions must be the list of the registry, and a third test shows that the processes do differ in what a hash map's order depends on. The plan names ten functions; `final_verdicts` is `final_label` here. Row R7.3 was switched earlier
    - **Validates: Requirements 32.1, 32.2**

  - [x] 4.10 Write property tests for `most_informative` and `classify`
    - **Property 30: proof.json and the Creusot_CLI report labels faithfully** (label-function part)
    - In `prop_verdict.rs`: minimum in the information order, independent of input order; every other prover answer maps as why3find maps it; recorded labels never depend on labels read from `proof.json`
    - As built (2026-12-10): in `prop_verdict.rs`. `most_informative` is the minimum in the information order (since 2026-11-25) and, new, does not depend on the order of its outcomes or on how often one occurs; the minimum of a union is the minimum of the minima; and the outcome of a Goal is the minimum of the classifications of its runs' answers (P7.2.4). `classify` against why3find: the table of the pinned why3find (89dd8721, `src/runner.ml`, the match on the answer of a finished prover) is written out in the test, and what why3find is told for each answer (`reply_of(classify(a))`) is what it would have made of the answer itself; an answer other than Valid and Invalid is failed, unknown or timeout whatever else is known of the run; no outcome is told as a proof (P7.2.6). Labels read from a file: `decode_label` gives a proof label for the two exact names only, and the functions that give recorded labels take no label; and in dp-frontend (`proofs.rs`, `prior_label_tests`) proof files that differ only in the `dp` members and the `dp-lock` that they already hold, with every label, forged and malformed members, are written to the same text by the final write (P7.2.7). Open: the table of why3find is a transcription, checked by reading the source on this day and not by a test that runs why3find on each answer; `tests/diff/legacy_compat/` compares whole runs
    - **Validates: Requirements 31.4, 31.5, 31.6**

  - [x] 4.11 Implement cluster option precedence and the Proof_Server address grammar (D-13)
    - `docs/formats/cluster-address.abnf`: `tcp://<host>:<port>` with a DNS name, an IPv4 literal or a bracketed IPv6 literal as host and a decimal port from 1 to 65535; address parser in the dp-formats project-configuration module, wired into `validate_config` for the cluster option check of task 4.5
    - Precedence function over the command-line flag, `DP_CLUSTER` and `dp.toml`: the first one set wins, and the cluster option is not configured when none is set; the Session shell calls it (task 6.1)
    - Property tests in `crates/dp-formats/tests/prop_config.rs` over generated combinations of set and unset flag, `DP_CLUSTER` and `dp.toml` values (P1.1.8) and over generated strings for the address grammar, every rejected string falling under R1.1 criterion 6 (P1.1.9)
    - As built: `crates/dp-formats/src/dptoml.rs` (`dp.toml` with unknown keys rejected, `cluster_address`) and `crates/dp-frontend/src/config.rs`: for each option the environment variable, then `dp.toml`, then the default; an error names the option, its source and its value, and the Session stops with status 2 before why3find or a solver starts (`crates/dp-frontend/tests/config.rs`). Open: command-line flags (the arguments go to why3find), the Solver_Configuration file grammar and Portfolios in `dp.toml`
    - Since 2026-12-10: the grammar as the requirement has it. `cluster_address` accepts exactly `tcp://<host>:<port>` with a DNS name (labels of letters, digits and hyphens; not of numbers only), an IPv4 literal or a bracketed IPv6 literal, and a port from 1 to 65535 without a leading zero; `docs/formats/cluster-address.abnf` states it. **Behaviour change:** an address without `tcp://`, which was accepted before, is refused now, and so is a host that is none of the three forms. `cluster_option` is the precedence function, and dp-frontend has the flag: `--cluster ADDRESS` or `--cluster=ADDRESS` anywhere among its arguments, taken before `DP_CLUSTER`, taken before `dp.toml`; why3find does not get the flag. Property tests in `prop_config.rs`: every address of the grammar is accepted; the parser agrees with the grammar written a second time by the shape of the text, on addresses with one thing changed and on any text (P1.1.9); the first source that sets the option wins, whatever the values (P1.1.8); and `tests/config.rs` runs the program with each source alone and before the others. The `dp.toml` file has its grammar (`docs/formats/solver-configuration.abnf`) and its registry entry, so the registry has ten formats. Open: `cargo creusot` has no flag of its own for the cluster option; it reaches dp-frontend through `--why3find-arg`
    - _Requirements: 1.9, 1.10, 1.6_
    - _Properties: 5_

- [x] 5. Write the dependency patches and the why3find bridge
  - [x] 5.1 Write the why3find dispatch patch (`patches/why3find/`, C2, D-3, AS-37, TB-23)
    - `why3find prove --dispatch`: Goal announcements with goal path and Goal_Hash input, prover calls tagged with the strategy step, cache reads and writes, legacy `proof.json` written only from dp-frontend's answers; bridge requests for printing with a Driver and Transformation_Pipeline with task count, deterministic untransformed task print, detected provers with command lines, Calibration; a closed pipe is fatal
    - As built: Calibration runs stay inside why3find and use its own cache; the bridge answers only for Goals announced in the current run
    - Since extended: the prover list carries the input file extension, and `read-answer` has Why3 read the answer of a recorded run with the prover's driver
    - _Requirements: 3.3, 3.10, 10.5, 31.3, 34.7, 41.1, 38.1_
    - _Properties: 30, 33_

  - [x] 5.2 Write the Creusot_CLI backend patch (`patches/creusot/`, C1, D-4, AS-2)
    - Backend option of `cargo creusot prove` that runs `dp-frontend prove` with the arguments of `why3find prove`, forwards labels, summary and conflicts, and returns dp-frontend's exit status; without the option Creusot_CLI runs unmodified why3find
    - As built: the option is `cargo creusot --backend PROGRAM` (Creusot 0.15 has no `prove` sub-command); Creusot proves dp-core through dp-frontend with it
    - _Requirements: 31.2, 31.9, 31.12, 38.1_
    - _Properties: 30_

  - [x] 5.3 Add the patched builds to the Lock_File and implement the bridge client
    - Lock_File entries for patched why3find and Creusot (never Unpatched_Solver kinds); `crates/dp-shell/src/why3find.rs`: client of the `dispatch` format over a pipe to the why3find child process, with no FFI (D-2), used by dp-frontend, dp-worker and dp-replay
    - Bridge request that addresses a Goal by its goal path without a proving run, for dp-replay (7.1); dp-frontend starts the patched why3find by its explicit path (`DP_WHY3FIND` in the development shell), because Creusot's wrapper puts the unpatched one on `PATH`
    - As built: `dp-formats/src/dispatch.rs`, `dp-shell/src/why3find.rs` with tests against the patched why3find, and a Lock_File entry for patched why3find. Open: the Lock_File entry for patched Creusot, the goal-by-path request, and use by dp-worker and dp-replay
    - Since 2026-11-25: the Lock_File has an entry of kind `creusot` for Creusot_CLI built with `patches/creusot/` (`deps/gen-lock.sh`), and `ci/patches` fails when a patch is named by no entry or an entry names a patch that is not there. Open: nothing checks the running Creusot_CLI against that entry, because the Front_End is its child process; the goal-by-path request; use by dp-worker
    - Since 2026-12-10: the running Creusot_CLI is checked. When the program that started dp-frontend is `cargo-creusot`, its executable is hashed at Session start and compared with the Lock_File entries of kind `creusot`; a mismatch stops the Session as any pin mismatch does (`tests/integration/cli_labels/`: with the hash of that entry alone changed the Session stops and names Creusot_CLI; with the Lock_File as it is the same Creusot_CLI is accepted). A Session that another program started has no Creusot_CLI to check. The bridge client is used by dp-frontend, by dp-replay and by dp-worker (for its Calibration). The goal-by-path request was not built as a request: dp-replay starts why3find in dispatch mode, takes the Goals as why3find announces them with their paths, asks for the print of each, and answers every prover call with no result, so no solver runs for the addressing (task 7.1). Open: the parent is found through `/proc` on Linux and through `ps` elsewhere, and the Linux path has not run yet
    - _Requirements: 38.2, 38.4, 36.1_
    - _Properties: 36_

- [x] 6. Implement dp-frontend in local mode
  - [x] 6.1 Implement the Session shell with configuration loading and pin checks (C3)
    - Cluster option precedence through the function of task 4.11 (flag, `DP_CLUSTER`, `dp.toml`; D-13), `validate_config`, tracing retention setting from `tracing_retention`, Lock_File hash check of every local executable at Session start and before each start, TCB_Document and registry loading, start of `why3find prove --dispatch` and the dispatch loop driving the Front_End machine; errors stop the Session before any solver starts and leave `proof.json` and `.why3find` unchanged
    - As built: `dp-frontend prove` with the Lock_File checks at Session start and before each solver start, and `session.rs` as the shell of the dp-core Front_End machine: it turns events into inputs with locally computed facts, records the trace before the effects (`DP_TRACE`, `DP_TRACE_RETENTION=complete`) and carries out the effects; it decides nothing. Configured by environment variables (`DP_WHY3FIND`, `DP_LOCK`, `DP_CLUSTER`, `DP_REGISTRY`, `DP_OPERATOR_KEY`). Open: `dp.toml`, `validate_config`, the cluster option precedence of task 4.11, and the TCB_Document
    - Since 2026-12-10: `dp.toml`, `validate_config` and the cluster option precedence came with tasks 4.5 and 4.11. The TCB_Document is loaded at the start of every Session: `docs/tcb.toml` has a checker entry for the CPC format (checker, option list, signature files, banned options), `crates/dp-formats/src/tcb.rs` decodes and checks the entries (a banned option, a missing `--require-proof-of-false`, a reference given otherwise than by `--reference=<input>`, a signature file that no option loads or that is not listed, two entries for a format), and a document that is refused stops the Session with status 2 before why3find or any solver starts. The checker's command line is built from the entry and from nothing else, in the Session, in `Checker::check` and so in dp-replay. The document is the one the program was built with (`dp_cert::TCB_DOCUMENT`, included at compile time), not a file found at run time: no `DP_TCB` exists, so nothing in the project or the environment can change the option list. `tools/tcb-check` checks the entries too and renders them in `docs/tcb.md`. Not here: the checker-output and outcome-label tables (task 2.4) and the grammar, round-trip cases and fuzz target of the entries (task 23.1)
    - _Requirements: 36.3, 36.7, 1.6, 1.2, 1.8, 1.9, 5.18_
    - _Properties: 5_

  - [x] 6.2 Implement local solver runs and dispatch answers
    - Solvers started directly in process groups with Why3's prover command lines and why3find's Calibration (D-16, AS-39); answer Valid only for proof-labelled Verdicts and the classified answer otherwise
    - As built: solvers run in process groups with Why3's command lines; Valid is answered only for proved-standalone. The version of a Solver_Configuration is the one the Lock_File pins for the binary, because Creusot's Why3 configuration states none. Open: why3find's Calibration (reference limits are used as local ones); answer patterns and input file extensions are restated from the pinned drivers for cvc5, cvc4, Z3 and Alt-Ergo 2.6 and should come from the bridge
    - Since changed: answers are read by Why3 through `read-answer`, and why3find's Calibration scales local time limits; the restated answer patterns are gone
    - _Requirements: 41.1, 41.2, 36.7_
    - _Properties: 1, 33_

  - [x] 6.3 Implement `crates/dp-frontend/src/accept.rs` facts for local Results (A3)
    - `print_local` through the bridge, Task_Hash, task count, canonical-form check, solver binary hash against `unpatched(Lock_File)`
    - As built, inside `session.rs`: `print_local` through the bridge, Task_Hash, task count and the solver binary hash. Open: the separate `accept.rs` module and the canonical-form check
    - Since 2026-12-10: `accept.rs` exists as its own module (the facts of a Result from the Cluster and of a stored one, with unit tests), and the canonical-form check is `dp-formats::canonical_check` (task 3)
    - _Requirements: 3.3, 3.5, 3.10, 39.8, 30.5_
    - _Properties: 3_

  - [x] 6.4 Implement the Result_Cache (`crates/dp-frontend/src/cache.rs`, C15)
    - Entries in `.dp-cache/`; legacy-layout writes only for proved-standalone (answer why3find's cache-write request with store or skip, AS-35); lookup compares stored lookup fields, then validation fields, then labels the entry under R7.1 criterion 6; entries written by unmodified why3find are misses
    - As built: in `session.rs` (not a separate `cache.rs`): entries in `.dp-cache/<Cache_Key>` written atomically for every labelled run except failed ones; a lookup after the print compares the stored lookup fields (`lookup_ok`), then the validation fields (`validate_entry`), checks a stored Worker Result against this Session's registry, and gives the entry to dp-core as a cache-hit input, which labels it under this Session's Lock_File; anything else is a miss. why3find's own cache lookups are always answered with a miss, and its cache writes are allowed only for proved-standalone Results. `crates/dp-frontend/tests/cache.rs` covers warm hits, entries under another key, non-canonical bytes, another binary hash, another local limit and re-labelling. Open: an end-to-end test of stored Worker Results (revoked or unregistered Worker), import-set entries, and the size limit `<TBD-22>`
    - Trust: a local entry of `.dp-cache/` is not authenticated, so whoever can write the directory can make a Session label a Goal proved-standalone (`crates/dp-replay/tests/replay.rs` shows it). Replay does not use the cache and does not confirm such a label; the design now says so (C15)
    - Since 2026-12-10: `cache.rs` is its own module. `tests/integration/cluster/stored.rs` tests stored Worker Results end to end with real tools: after a Session on the Cluster, Sessions without a Cluster take the stored Results as proofs while their Worker is registered and not revoked; with the operator's revocation kept in the project none rests on the revoked Worker; a revocations file with a changed byte revokes nobody; with a registry that names neither Worker, and with no registry at all, every stored Result is a miss and the proofs are found on this machine. Left to their own tasks: entries with a non-empty import set cannot exist before sharing does (tasks 27 and 28; today every entry carries the hash of the empty set and an entry with another hash is a miss), and `<TBD-22>` is a value that the requirements have not decided (the limit of an entry is a working value)
    - _Requirements: 34.3, 34.4, 34.6, 34.7, 34.9, 34.10, 34.11, 30.6, 41.3_
    - _Properties: 29_

  - [x] 6.5 Implement the final `proof.json` write and the Creusot_CLI report
    - Atomic rewrite after why3find's legacy write with `dp` members and `dp-lock`; conflict and Invalid fields; absent markers; report of labels, counts per label and conflicts; non-zero exit for a conflict whose proof is proved-standalone
    - As built: `proofs.rs` rewrites each proof file atomically after why3find's write: `dp` on every Goal entry (leaf of the proof tree), `dp-lock` with the Lock_File hash; an unproved Goal becomes an object with `dp` alone; an entry that why3find wrote as proved without a proof label of the Session is written as not proved. A Goal with a proof label and an Invalid answer of another run gets the conflict field and the Invalid entries (`verdict::conflict`, with its contract), the Front_End reports it and the Session does not exit with status zero. The Front_End prints the number of Goals by label. AS-19 holds for the pinned why3find (`local_session.rs`). Open: an end-to-end test of a conflict (it needs a prover that answers Invalid where another proves), labels on tactic nodes, and the report inside Creusot_CLI's own output
    - Since 2026-12-10: a conflict is tested end to end with real tools (`local_session.rs`): a stand-in for Alt-Ergo answers Invalid for one Goal and Z3 proves it; the entry keeps the label proved-standalone, has the conflict field and lists the Invalid answer with the stand-in's binary hash, the legacy member names Z3, the Session reports the conflict and exits with status 1 although why3find proved every Goal, and a second Session finds the conflict again from the Result_Cache. Without another prover the Goal's label is invalid, its entry lists the answer, and there is no conflict. Finding: none of the pinned Drivers of Alt-Ergo 2.6, Z3, cvc5 and CVC4 has a pattern for Invalid (a counterexample is read as Unknown), so with the pinned tools no conflict and no Invalid entry can arise; the test adds the pattern of Why3's Driver for older Alt-Ergo versions. The invalid-answer policy `stop` ends a Race; it does not keep a later prover call of why3find's sequential pass from proving the Goal, which the requirements do not ask for (R2.2 criterion 16 is about Races). Labels on tactic nodes: decided against. A Goal that a tactic split is labelled by its leaves, and a label on the tactic node would say unknown or timeout for a Goal that its children prove; the final write removes a `dp` member from such a node. The report in Creusot_CLI's output is checked by `tests/integration/cli_labels/` (the Front_End's lines reach the user through Creusot_CLI)
    - _Requirements: 10.1, 10.4, 10.5, 10.7, 31.1, 31.2, 31.3, 31.7, 31.8, 31.9, 31.11, 31.12, 36.5, 5.2, 5.14_
    - _Properties: 30_

- [x] 7. Implement offline replay for proved-standalone Verdicts
  - [x] 7.1 Implement `crates/dp-replay/` without networking code (C17)
    - Canonical decode of `proof.json`; Lock_File hash comparison at the start of the report; re-print through the bridge and Task_Hash comparison; local Calibration and re-run with the recorded seed and options at the scaled limit times `<TBD-20>`; one entry per Goal_Version; exit status zero only when every proof-labelled Verdict is confirmed, reserved status for contradicted; absent markers and unknown labels fail; certified Verdicts are reported not confirmed until task 23.7
    - As built: `dp-replay ARGS` runs `why3find prove -r ARGS` in dispatch mode and answers each prover call from the `dp` member of its entry: canonical decode, proof label through `decode_label`, `dp-lock` against the Lock_File in use, the recorded prover and binary hash against the local pinned Unpatched_Solver, the Task_Hash of its own print, local Calibration, and a re-run with the recorded seed at the scaled reference limit times 2 (a working value for `<TBD-20>`). One entry per Goal entry; exit status 0 only when every proof-labelled Verdict is confirmed, 3 for a contradicted one. It builds without the `cluster` feature of dp-shell, which holds the transport (`ci/jobs/test.sh` checks it). Open: certified Verdicts (reported not confirmed), the recorded option list (the local prover configuration's is used), replays in parallel, a machine-readable report, and the bridge request that addresses a Goal without a prover call (5.3)
    - Since 2026-12-10: every entry has exactly one outcome with the names of R7.6: confirmed, timed-out, unknown, contradicted, binary-mismatch, hash-mismatch, failed with its reason, and not-replayed for an entry without a proof. A proved-standalone entry whose recorded import-set hash is not that of the empty set is failed. An entry without a label or with a label outside the label set has the reason unknown label (R7.2 criterion 10). A certificate entry that is missing is failed, one that is damaged is hash-mismatch, a checker or signature files that are not the pinned or the recorded ones are binary-mismatch. Changed: a proof file of another Lock_File used to have nothing confirmed; now the mismatch is reported before any entry and the replay goes on with the local Lock_File, as criterion 6 says, so an entry is confirmed when the local pins and the re-run confirm it. The recorded option list: the recorded Driver is why3find's digest of the prover configuration, which covers its command line and extra options, and replay requires it to equal the local one, so the local command line is the recorded option list (the digest is MD5, why3find's own). `DP_REPLAY_REPORT=FILE` writes the report as JSON, with the re-run of each entry (prover, command line, seed, local Calibration, reference limit, scaled limit, limit with the replay factor). Certified Verdicts are replayed since task 23.7. Not built: replays in parallel (the requirement does not ask for it; why3find's walk makes one call at a time), and the goal-by-path request, which replay does without (task 5.3)
    - _Requirements: 35.1, 35.2, 35.5, 35.6, 35.7, 35.8, 35.9, 10.8, 31.10_
    - _Properties: 31_

  - [x] 7.2 Write the replay and tamper tests for proved-standalone Sessions
    - **Property 31: Offline replay confirms exactly what the evidence supports** (proved-standalone part)
    - `tests/replay/` and `tests/replay/tamper/`, run by `ci/replay` in a container without network
    - As built: `crates/dp-replay/tests/replay.rs`, eight cases with real provers: an honest Session is confirmed and nothing is changed, also without `.dp-cache/` and `.why3find`; not confirmed are a proof copied to another Goal, a legacy proof without a proof label, a damaged label, another Lock_File, another binary hash, a proof from a forged Result_Cache entry, and a file that unmodified why3find wrote. Open: `tests/replay/` as its own tree, the container without network, a contradicted case
    - Since 2026-12-10: `tests/replay/` is its own package (`main.rs`, `tamper/main.rs`), and `ci/replay` runs it where no network can be reached: in a network namespace of its own on Linux (`unshare -rn`) and under a sandbox profile that denies every network operation but sockets in the file system on macOS (Why3 talks to its prover server through one); a test of the suite checks that neither a connection on the machine nor one to another machine can be made. Where neither way exists the job says so and runs the tests with a network. Run on macOS only so far. New cases: a stand-in solver that answers with a proof, Invalid, another answer, or runs past its limit gives confirmed (status 0), contradicted (status 3), unknown and timed-out (status 1), with one entry per Goal entry, the recorded seed and reference limit, the local Calibration and the limit they give in the report; a recorded import set that is not empty; a label outside the label set; a Lock_File with one more pin (mismatch reported first, entries confirmed) and one that does not pin the solver as an Unpatched_Solver (binary-mismatch); a missing certificate entry. Not covered: a recorded seed that is not absent (seeds exist only for members of a Race, whose replay `tests/integration/cluster/race.rs` runs)
    - **Validates: Requirements 35.1, 35.2, 35.5, 35.6, 35.7, 35.8, 35.9, 10.8, 31.10**

- [x] 8. Write the Lean foundations
  - [x] 8.1 Prove `verdict_sound` in the Lean trace model
    - **Property 2: Verdict soundness in the Lean trace model** (unpartitioned part)
    - `proofs/lean/DP/Model.lean` (AS-12), `Trace.lean` with the reference `label`, `Verdict.lean` with `SolverSound`, `WorkerHonest`, `NoCollision`, `CheckerSound` and `verdict_sound` (P7.1.2)
    - As built (2026-12-10): `proofs/lean/DP/Model.lean` is the logic of AS-12: terms and formulas of many-sorted first-order logic, signatures with declared sorts and functions, `define-sort`, `define-fun`, recursive definitions, datatypes and the logic of the problem (integers interpreted, with `div` and `mod` by zero the model's choice; reals as the axioms of an ordered field, with `/` by zero the model's choice, since Lean's own library has no reals), models, `Sat`, `Unsat`, `Entails`, and derivations from open assumptions by valid rules and discharge with `derives_sound`. A problem is a signature and assertions, and `World.refutes_unsat` is now a theorem (a certificate refutes a problem when it is a derivation of false from assertions of it), no longer a field of the world; hashes, solvers, certificates and what the tools did stay abstract. `Trace.lean` has the reference `classify`, `label`, `labelFromChecker`, `acceptRemote`, `validEntry`, `mostInformative` and a trace of Results, checker runs, Result_Cache hits (a valid entry is labelled as the Result that it stores, one that is not valid is a miss) and Race ends (lost outcomes per Goal, a Race without a winner records the most informative one, a standalone Invalid answer ends the Race where the Session is set so), with first-wins recording and `finalLabel`. `Verdict.lean` proves `verdict_sound` (every recorded proof label is of a Goal whose local print is unsatisfiable, from `SolverSound`, `WorkerHonest`, `NoCollision`, `CheckerSound`; `WorkerHonest` covers the Results of valid cache entries too), `certified_sound` (part (b), from `CheckerSound` and `NoCollision` alone), `final_label_sound`, `verdict_stable` (late Results), `endRace_records`, `proof_label_from_evidence`, `cacheHit_as_result`, `cacheHit_invalid`, `mostInformative_le`, `mostInformative_mem`. `ci/lean` prints the axioms of the first four: `propext`, `Classical.choice`, `Quot.sound`. `ModelSanity.lean` has the checks of the integers (a model exists, `(div 1 0)` is the model's choice, `1 + 1 = 2` is not); the theorems of P3.4.12 with the reals, and with them that the axioms of the reals have a model, are of 26.1. The rules of a derivation are valid by their meaning; the calculus of `Proof.lean` with scopes, instantiation and case splits is of its own task. `mostInformative` and `validate` are compared with Rust since 2026-12-11 (8.4)
    - **Validates: Requirements 30.1, 30.2, 30.3**

  - [x] 8.2 Implement the `ci/lean` and `ci/lean-partition` checks
    - Lake project whose main library globs `DP/*.lean` except `Partition.lean`, which has its own target; fail on `sorry` and on axioms outside `propext`, `Classical.choice`, `Quot.sound` in `#print axioms`; import-closure check that `Verdict.lean` imports none of `Admission`, `Canon`, `Hints`, `Compose`, `Partition`, `Certifiable`
    - As built (2026-11-25): `ci/jobs/lean.sh` (step `ci/lean`; Lean is in the CI shell): `lake build`, no `sorry` in the sources, the axioms of `verdict_sound` and `certified_sound`, the imports of `Verdict.lean`, and the differential test of 8.4. Open: `ci/lean-partition`
    - As built (2026-12-11): `proofs/lean/lakefile.toml` has the library `DP`, which is what `DP.lean` imports, and the library `DPPartition` with the root `DP.Partition`, which is no default target. Lake's TOML globs cannot leave a file out, so `ci/lean` checks instead that `DP.lean` imports exactly every `DP/*.lean` except `Partition.lean`, and that neither `DP` nor `DP.Ref.Main` reaches `DP.Partition`. `proofs/lean/imports.sh` gives the import closure of a module; `ci/lean` fails if that of `Verdict.lean` holds one of `Admission`, `Canon`, `Hints`, `Compose`, `Partition`, `Certifiable`, beside the check of its direct imports. `ci/jobs/lean-partition.sh` (step `ci/lean-partition`) builds `DPPartition`, fails on `sorry` in `Partition.lean` and on axioms of `verdict_sound_partition` outside the three; it was run once on a scratch `Partition.lean`, and until that file exists (task of P3.5.9) it passes with a notice that nothing was checked
    - _Requirements: 30.1, 30.2, 30.3_
    - _Properties: 2_

  - [x] 8.3 Build the executable Lean references (`dp-lean-ref`)
    - `proofs/lean/DP/Ref/Main.lean` reads canonical S-expressions, runs a named reference definition and prints the result; first entry: `label`; Nix package for the binary
    - As built (2026-11-25): `proofs/lean/DP/Ref/Main.lean`, the executable `dp-lean-ref`: one request per line (`label`, `checker`, `accept`, `classify` with their facts as bits), one answer per line. Not S-expressions, and built by `lake`, not a Nix package
    - As built (2026-12-11): requests and answers are canonical S-expressions, one per line: a list of the name of a definition and its arguments as atoms, and an atom as the answer (`error` for what is not a request). Entries: `label`, `checker`, `accept`, `classify`, `most-informative`, `validate`. The Nix package is `lean-ref` of the flake (`deps/overlay.nix`), built from `proofs/lean` with the pinned Lean and listed among the packages that the `tools` job of the workflow builds; it was built on aarch64-darwin. `ci/lean` runs the test with the binary that its own `lake build` gives, from the same sources
    - _Requirements: 30.5, 23.11_
    - _Properties: 1, 27_

  - [x] 8.4 Write the `label` differential test against the Lean reference
    - **Property 1: Proof labels come only from the two routes** (Lean reference part)
    - `tests/diff/label_lean_vs_rust/` on generated Session events
    - As built (2026-11-25): `tests/diff/label_lean_vs_rust/` compares `label`, `label_from_checker_output`, `accept_remote` and `classify` of dp-core with the Lean references on every input (4,496 requests), not on generated Session events
    - Note (2026-12-11): the test also compares `most_informative` on every list of at most four outcomes and `validate_entry` on its three facts, with each way for an entry not to be listed (9,193 requests, and six that the reference must answer with `error`)
    - **Validates: Requirements 30.2, 30.4, 30.5**

- [x] 9. Build the canary harness and the legacy differential tests
  - [x] 9.1 Implement the canary generators and registry (C18)
    - `tests/canaries/`: specification mutator for Creusot postconditions, preconditions, loop invariants and type invariants; hand-written invalid goals; witness production (cvc5 models as definitions with Ethos-checked CPC validity proofs, form a; finite evaluation only for finite uninterpreted sorts, form b); exclusion list with reason no witness; cache canaries; `registry.toml`, `modes.toml` listing every required mode, `exclusions.toml`
    - As built (2026-11-25): `tests/canaries/` with `registry.toml` (12 hand-written invalid Goals in `goals/canaries.mlw`, 11 of them quantified, and 4 functions with a wrong postcondition, a violated precondition, a wrong loop invariant and a violated type invariant in `creusot/lib.rs`), `modes.toml` and `exclusions.toml` (empty). A canary is a predicate applied under a quantifier, and its witness is the negated predicate at one argument; a test checks these shapes and that the files and the registry list the same canaries. Open: the specification mutator (the Creusot canaries are written by hand), witnesses as cvc5 models with Ethos-checked proofs (the witnesses are Goals that a prover proves), cache canaries of their own
    - Since 2026-11-25 (later): the specification mutator `tests/canaries/mutator.rs` writes `creusot/mutants.rs` from four functions that meet their contracts (`creusot/originals.rs`): a flipped comparison in a postcondition, a postcondition shifted by one, and dropped preconditions give nine mutants. A test fails when the file is not what the mutator writes. The witness of a mutant is found by running its body: the mutated postcondition is false at sample arguments, or, for dropped preconditions, a process that calls the body at arguments outside the lost precondition fails. The Creusot mode of the harness proves the originals (as controls) and requires that no mutant gets a proof label. Open: loop and type invariants are not mutated
    - Since 2026-12-11: the mutator has two more operators, `loop` (the comparison of a loop invariant replaced by its opposite) and `type` (the same for the invariant of a type, in a copy of the type that a copy of the function builds); `creusot/originals.rs` has a function with a loop and a type with an invariant, and the mutator writes 15 mutants. Witnesses in the form of R7.4 criterion 2 (form a): the model is given as definitions and the statement with the model substituted is proved in CPC. For a hand-written Goal that is the Goal `Witness_cNN`; for a mutant the function `wNN` of `creusot/witnesses.rs`, which the mutator writes (it binds the sample arguments, calls the original function, whose contract is proved in the same run, and asserts that the mutated specification is false); for a hand-written canary function `wrNN` of `creusot/hand_witnesses.rs`. `tests/canaries/witness.rs` has cvc5 produce the proofs in a Session in which every proof needs a certificate, takes each certificate from the Certificate_Store and runs the pinned Ethos on it itself: all 12 + 15 + 4 witnesses are confirmed on every run. The exclusion list: a mutant without a confirmed witness must be in `exclusions.toml` with a reason that starts with `no witness`, and is then no Canary_Goal; a listed mutant whose witness is confirmed fails too; the list is empty. Cache canaries of the four kinds are in `tests/canaries/cache.rs` (see 9.3). Not as the task words it: the models are written down (sample arguments, values of the witness Goals) and not read from cvc5's model output, cvc5 produces the proofs only; no canary has variables over a finite uninterpreted sort, so none has a witness of form b; the Lemma, hint, certificate and pipeline canaries of criterion 4 come with the tasks that build what they attack
    - _Requirements: 33.1, 33.2, 33.3, 33.4, 33.14_
    - _Properties: 32_

  - [x] 9.2 Implement per-run witness re-validation (A3)
    - **Property 32: Canaries never reach a proof label** (witness part)
    - `tests/canaries/witness.rs` re-validates every witness and Lemma-canary model in its recorded form on every run
    - As built (2026-11-25), in `tests/canaries/main.rs` (no separate `witness.rs`): on every run unmodified pinned why3find proves every witness Goal and no canary, and the witnesses of the Creusot canaries are executed on the same source that Creusot is given
    - **Validates: Requirements 33.2, 33.3, 33.14**

  - [x] 9.3 Implement the canary harness for the local and warm-cache modes
    - **Property 32: Canaries never reach a proof label** (local and warm-cache modes)
    - Every Canary_Goal in every implemented mode with `<TBD-40>` seeds; cache canaries through `.dp-cache/`; unmodified pinned why3find after each Session (R7.5 criterion 8); failure on any proof label, on an enabled mode that did not run, on a missing required mode, and on fewer than `<TBD-44>` quantified Canary_Goals per mode; per-mode report of quantified goals and exclusion shares
    - As built (2026-11-25): one test runs every canary in eight modes with real tools: local, warm-cache, certification, certify-all, cluster, portfolio (with the first pass on the Cluster), replay, and creusot-cli. It fails on a proof label or a legacy proof of a canary, on a canary that did not run, on a listed mode that did not run, on a mode that is not listed, and on a mode with fewer quantified canaries or fewer proved witnesses than `modes.toml` states; after each Session unmodified pinned why3find reads the proof files and must not take a canary for proved. The replay mode forges every stored answer to Valid, which gives canaries the Session's labels (the local Result_Cache is trusted for labels), and requires that dp-replay confirms none. It runs in `ci/test` and takes about 140 s. Findings of its first runs: Why3 refused the certifying print of a Goal with a recursive function, and the refusal ended the Session (see 23.5). Open: `<TBD-40>` seeds (one run per mode), the simulator modes, per-mode exclusion shares (no canary is excluded)
    - Since 2026-12-11: `<TBD-40>` is `seeds = 3` in `modes.toml`. A seed changes a run where the System takes one: the cluster mode (seed s races s + 1 solver seeds on every prover call), the portfolio mode (the members have the solver seed s) and the new mode `sim-adversary`, the shells on the simulated network with the adversarial Coordinator of `tests/sim/`, whose schedule the seed fixes; there a canary is a call whose honest answer is no proof, because the simulator has no solver. These modes run with every seed, and the harness fails if one did not; the other modes take no seed and run once. `<TBD-44>` is `min_quantified` of each mode (10; 20 in the simulator). Every run prints, for each mode, the quantified canaries that ran and the share of mutants excluded for no witness, overall and among the quantified (0 of 15). The mode list is checked against the scope statuses of `docs/traceability.toml` (R7.4 criterion 17): a canary mode whose requirement is in scope and that `modes.toml` does not name fails with its name. Cache canaries through `.dp-cache/` and `.dp-certs/`, each planted for every canary between two Sessions and refused by the second: the entry of another Goal's proof under the canary's Cache_Key (forged Task_Hash); the stored Result of a Worker with the entry's answer changed to Valid (forged label); an entry with the answer Valid and the import-set hash of a set that it does not hold (import set removed; an entry has no import list before 3.5); and the reference of a witness's certificate under the Task_Hash of a canary whose stored answer claims a proof that needs a certificate. Finding, fixed: the forged label gave every canary the label proved-standalone, because the Front_End took the answer field of a stored Worker Result, which the Worker's signature does not cover; it now reads the answer from the signed run with the pinned driver, as for a Result that arrives, and an entry that states another answer is a miss (`tests/sim/faults.rs` has the case without tools). As before, and by R7.5: an entry with the mark local whose answer is changed is taken, and only dp-replay refuses its label (the replay mode). The tests with real tools run one at a time
    - **Validates: Requirements 33.5, 33.6, 33.7, 33.15, 33.16, 33.17, 34.8**

  - [x] 9.4 Write the legacy-compatibility differential test
    - **Property 33: Turning a feature on or off never flips a proof against a counter-model** (legacy part)
    - `tests/diff/legacy_compat/`: legacy configuration against unmodified pinned why3find within the `<TBD-26>` band, also from files that unmodified why3find wrote; runs on fixture projects from Creusot's test suite until task 12.7 provides the CI corpus
    - Switch row R7.12 to in scope with the switch step (Notes): `tests/diff/legacy_compat/` is its only artifact (R7.11 criterion 12)
    - **Validates: Requirements 41.1, 41.3**
    - As built: `tests/diff/legacy_compat/` compares the goals proved by dp-frontend and by unmodified why3find on Creusot's example files; all 24 files and 836 goals agree. Open: the CI corpus selection, the tolerance band `<TBD-26>`, cache and `proof.json` comparisons, and the row switch
    - Since 2026-12-11: `<TBD-26>` is 20 percent (`BAND_PERCENT`): a Goal that one run proves and the other does not is a difference unless a prover's time on it is within the band of the time limit; no Goal needed it. For each file a third run: the Front_End in a copy of the project that unmodified why3find left (its proof file and `.why3find`): it ends as from empty, proves the same Goals, and its summary shows no Result_Cache hit, so no legacy entry answered a prover call (R7.12 criterion 3). Every proof of both runs of the Front_End is labelled proved-standalone (P7.12.2). Proof files: the trees of tactics and provers are compared and the Goals proved with another tree are printed, without failing: on `hillel.coma` one Goal has two subgoals proved by z3 where unmodified why3find has cvc5 (a prover near the limit of the fast pass). Legacy cache: every entry that both wrote (same prover, same task hash) holds answers that agree (256 of the 325 entries of unmodified why3find on the seven files), and a file without such an entry fails; the Front_End writes fewer entries, because it writes none for a run that was no proof. Row R7.12 is in scope (2.1). Left to 12.7 by the task: the CI corpus (the seven default files stand for it; `DP_DIFF_FILES=all` runs all 24)

  - [x] 9.5 Write the legacy-reader differential test
    - **Property 30: proof.json and the Creusot_CLI report labels faithfully** (legacy reader part)
    - `tests/diff/legacy_reader/`: unmodified why3find reads non-proof entries as not proved and ignores extension fields; the legacy layout holds only proved-standalone entries
    - Switch row R2.3 to in scope with the switch step (Notes): `tests/diff/legacy_reader/` is its last artifact, after `prop_proofjson.rs` (3.5) and `tests/replay/` with `tamper/` (7.2); the portfolio cases of tasks 19.8 and 19.9 extend these files later (R7.11 criterion 12)
    - As built (2026-11-25): `tests/diff/legacy_reader/`: proofs that a solver reported and the Front_End did not accept leave no legacy proof and nothing that unmodified why3find replays as proved; a file with the extension members is replayed as the same file without them; a legacy proof stands exactly where the label is a proof label. Finding: after a Session the legacy layout in `.why3find` also holds the runs of why3find's own Calibration of each prover (they never leave why3find). They are for Calibration tasks, not for Goals of the project; the test shows this by comparing with a Session in which no proof is reported. P7.5.10 as worded (every entry has a Result labelled proved-standalone) does not hold for them. Open: the row switch
    - Since 2026-12-11: the row R2.3 is in scope in `docs/traceability.toml` (its artifacts `prop_proofjson.rs`, `tests/replay/` with `tamper/` and `tests/diff/legacy_reader/` exist, and `ci/traceability` checks the row); nothing was left to switch
    - **Validates: Requirements 31.3, 10.5, 34.7**

  - [x] 9.6 Write the warm-cache differential test
    - **Property 33: Turning a feature on or off never flips a proof against a counter-model** (cache part)
    - `tests/diff/cache_on_off/`: runs with a warm cache that differs in one lookup or validation field
    - As built (2026-11-25): `tests/diff/cache_on_off/`: a cache whose entries each differ from the stored ones in one lookup field (each position in turn) or one validation field (solver binary hash, Calibration value, local time limit, import-set hash) answers no prover call, and the Session gives the labels of a Session without a cache; the unchanged entries do answer
    - **Validates: Requirements 34.5, 34.9**

- [x] 10. Wire stage 1 end to end
  - [x] 10.1 Wire the Creusot_CLI backend path to dp-frontend local mode
    - `cargo creusot prove` with the backend option runs `dp-frontend prove`, which drives dispatch-mode why3find, the Result_Cache and the final `proof.json`; with every feature off this is the legacy configuration (R7.12)
    - As built (2026-11-25): the path existed since 5.2 (`cargo creusot --backend PROGRAM`); it is now tested end to end. Finding: two Sessions that start in one project directory at the same time both had why3find create `.why3find`, and the second stopped on it; the Front_End now creates the directory before it starts why3find
    - _Requirements: 31.2, 31.12, 41.1, 1.2_
    - _Properties: 30, 33_

  - [x] 10.2 Write the Creusot_CLI output snapshot test
    - **Property 30: proof.json and the Creusot_CLI report labels faithfully** (display part)
    - `tests/integration/cli_labels/`: labels, counts per label, conflict display and exit status
    - As built (2026-11-25): `tests/integration/cli_labels/` builds a small Creusot crate and runs `cargo creusot --backend dp-frontend` on it: a crate with one true and one false contract ends with the Front_End's exit status 1, both reports reach the user, and the proof files carry the labels; a proved crate ends with 0 and unmodified why3find accepts its proof files afterwards; a Lock_File that does not match the solvers ends with status 2 and no proof file. Not snapshots: the assertions name the lines and fields. Open: the display of a conflict through Creusot_CLI
    - Since 2026-12-11: the display of a conflict through Creusot_CLI. A crate with two functions whose contracts hold; a stand-in for Alt-Ergo answers Invalid on the Goal of one of them and Z3 proves it. `cargo creusot --backend` shows the line of the conflict (the proof file, the Goal, its label proved-standalone and the prover that answered Invalid), the count of Goals with a proof label and an Invalid answer, and the counts per label, and ends with the Front_End's status 1 although why3find proved every Goal; the proof file has the conflict field and the Invalid answer. Creusot_CLI gives its backend its own Why3 configuration, so the backend of this test is a script that sets the test's configuration (the Driver with a pattern for Invalid, which no pinned Driver has) and then is the Front_End. The suite runs in `ci/test`
    - **Validates: Requirements 31.2, 31.9, 31.12**

  - [x] 10.3 Write the configuration and pin integration tests
    - **Property 5: Invalid configurations and pin mismatches fail closed** (Session part)
    - `tests/integration/config/` and `tests/integration/pins/`: no solver process starts, the offending value or executable and both hashes are reported, the exit is non-zero, `proof.json` and `.why3find` stay byte-identical
    - As built (2026-11-26): `tests/integration/pins/`: a solver or a why3find that is not the pinned one, and a Lock_File that is malformed, has a hash that is no hash, marks a patched build as an Unpatched_Solver or has no entry for the platform, each stop the Session with status 2; the tool and both hashes are named, no proof file and no cache entry is written, and for a why3find that is not started the project directory is byte for byte as it was. `tests/integration/config/` does not exist: the configuration cases are in `crates/dp-frontend/tests/config.rs`
    - **Validates: Requirements 1.6, 2.7, 6.7, 9.17, 25.5, 36.3**

  - [x] 10.4 Extend the scope-switch self-test to the stage-1 rows
    - In the self-test of task 2.3, seeded mutations on a copy of the repository for each row that stage 1 switched (R7.11 and R7.13 in 2.2, R7.9 in 2.7, R7.3 in 4.9, R7.12 in 9.4, R2.3 in 9.5): setting the row back to deferred fails `ci/traceability` (R7.11 criterion 12), and deleting one of its artifacts fails it (criterion 2)
    - As built (2026-12-11): `a_row_that_stage_1_switched_cannot_be_set_back_or_lose_an_artifact` in `tools/traceability-check/tests/self_test.rs`, on copies of the repository's inputs held in memory, as the other cases of the self-test: each of R7.11, R7.13, R7.9, R7.3, R7.12 and R2.3 is in scope; set back to deferred the check fails for that row and for nothing else; with any one of its artifacts deleted it fails and names the row and the artifact; set back and with an artifact deleted at once, the row is excused, which is what its switch took away
    - _Requirements: 40.2, 40.12_
    - _Properties: 37_

- [-] 11. Checkpoint: dp-foundations gate
  - `ci/repro-build`, `ci/patches`, `ci/purity`, `ci/tcb-check`, `ci/lean` (`verdict_sound` with its import-closure check), `ci/creusot` (labels, verdict, cache key, `decode_label`), `ci/kani` (cache key), `ci/test`, `ci/fuzz-smoke`, `ci/diff` (`legacy_compat/`, `legacy_reader/`, `cache_on_off/`, `label_lean_vs_rust/`), `ci/replay`, `ci/canaries` (local and warm-cache modes), `ci/integration-cluster` (local-mode `cli_labels/`, `config/`, `pins/`) and `ci/traceability` pass, with rows R7.3, R7.9, R7.11, R7.12, R7.13 and R2.3 in scope, and `sched/mutants-weekly` has a passing run
  - Ensure all tests pass, ask the user if questions arise.
  - Run of 2026-12-11, on aarch64-darwin in the development shells, on the tree with tasks 10.2 and 10.4: `ci/patches`, `ci/purity`, `ci/tcb-check`, `ci/lean` (with `DP_REQUIRE_LEAN`), `ci/creusot`, `ci/kani` (4 harnesses), `ci/test` (which runs `cli_labels/`, `pins/` and the configuration cases; `ci/integration-cluster` runs the cluster suite), `ci/fuzz-smoke`, `ci/diff`, `ci/replay`, `ci/canaries`, `ci/integration-cluster` and `ci/traceability` pass, as do the other jobs of the gating list (certs, sim, tlc, trace-validation, lean-partition, corpus-check, eval-smoke, eval-report). The rows R7.3, R7.9, R7.11, R7.12, R7.13 and R2.3 are in scope (10.4 tests it). Not passed: `ci/repro-build` ends with 1. The Lock_File has no entries for the two Linux platforms, and on macOS none of alt-ergo, z3, cvc5, ethos, carcara and patched why3find is rebuilt bit for bit (tasks 1.2 and 1.3, which need Linux). The workspace package did not build under Nix since 2026-11-25, because its build ran the tests without the files that they include; it now builds without running them, and its rebuild gives the same output. `sched/mutants-weekly`: the passing run is that of 2026-12-11 for task 2.8, before tasks 3.1, 9 and 10; a run on this tree was started and stopped at the user's word, so the lines added since (among them the check of a stored Worker Result's answer in `session.rs`) have had no mutation run. Nothing here was run on GitHub

### Stage 2: dp-evaluation, corpus milestone

- [x] 12. Implement the Corpus_Exporter and the CI corpus
  - [x] 12.1 Implement the corpus configuration and metadata formats
    - Corpus configuration (projects at pinned commits, license allow-list, CI selection rule field of OQ-N50, reference Portfolio); corpus metadata and exclusion-list codecs in dp-formats with their grammars, round-trip cases in `crates/dp-formats/tests/roundtrip.rs` (P6.1.3), `fuzz/corpus_metadata/` (run by `ci/fuzz-smoke` and `sched/fuzz-nightly`) and registry entries; pre-registration template `eval/rq/templates/corpus.toml` with the R6.2 criterion 17 fields and `<TBD-1>`, `<TBD-16>`, `<TBD-36>`, `<TBD-17>` as named placeholders, which the parser reports as missing fields for any non-smoke run
    - As built so far: `eval/corpus/corpus.toml` (Creusot's examples and CreuSAT at pinned commits), `eval/scripts/corpus_hardness.py`, `DP_RECORD` and `DP_EXPORT_DIR` in dp-frontend, and an exploratory run in `eval/raw/exploratory-2026-11-17/`. Finding: every goal of both sources is proved by the default strategy (CreuSAT: 601 goals, 587 by the first sequential pass, 14 after it, none unsolved), so neither source has goals beyond the default strategy's reach. Open: the exporter proper, hardness classes with `<TBD-16>` and `<TBD-36>`, metadata, releases, licenses
    - Per-prover measurement (2026-11-18): `DP_MATRIX_SECONDS` makes dp-frontend also run every prover alone on every goal that gets a prover call and record the outcome; `eval/scripts/prover_matrix.py` classifies the goals. Exploratory run in `eval/raw/matrix-2026-11-18/`: of 2179 goals of Creusot's examples the first prover of the order does not prove 296 alone (224 are proved by a later prover, 72 by no single prover); of 748 goals of CreuSAT, 33 (24 and 9). These goals, listed with their Task_Hashes in `matrix/hard.jsonl`, are the candidates for the hard part of the corpus. Open: a run on a quiet machine, the check that why3find calls the provers in the order of `why3find.json`, and the selection as a pinned release
    - As built (2026-12-11): the corpus configuration `eval/corpus/corpus.toml`, read by `eval/corpus/config.py`, names the two sources with their licenses, the allow-list, the reference Portfolio (alt-ergo, cvc4, cvc5, z3), the CI selection rule (per project, the cheapest hard Goals first, at most 8 and within 60 s) and the source of the Canary_Goals. The codecs of the metadata and of the exclusion list are `crates/dp-formats/src/corpus.rs` (canonical S-expressions; a file that has a Goal twice, a candidate with two reasons, or a canary flag together with a hardness class is refused), with the grammars `docs/formats/corpus-metadata.abnf` and `corpus-exclusions.abnf`, the limits `CORPUS_METADATA` and `CORPUS_EXCLUSIONS`, two registry entries, the round-trip cases `corpus_metadata` and `corpus_exclusions` of `roundtrip.rs`, the generator `gen::corpus` and the target `fuzz/corpus_metadata/`. The template is `eval/rq/templates/corpus.toml`; `eval/scripts/corpus_hardness/prereg.py` reports a field that is absent or that holds a placeholder as missing, and starts no run other than a smoke run. The exploratory script moved to `eval/scripts/prove_files.py`
    - _Requirements: 26.2, 26.3, 27.2, 27.17, 39.1, 39.4, 39.7_
    - _Properties: 34, 38_

  - [x] 12.2 Implement the Corpus_Exporter (`eval/corpus/`, C19)
    - Drives dp-frontend in dispatch mode to capture the exact Printed_Goal of every candidate for each Driver and Transformation_Pipeline of the reference Portfolio; records metadata; applies hardness selection and the license rule; exclusion list with one reason each; every Canary_Goal with the canary flag; canonical release whose version is its content hash; CI corpus by the selection rule plus every Canary_Goal
    - As built (2026-12-11): the Front_End, with `DP_EXPORT_DIR` and `DP_EXPORT_INDEX`, prints every Goal that gets a prover call for every prover of the project and writes one index line per print (Goal_Hash, Driver hash, Task_Hash). `eval/corpus/release.py` makes the release as a function of the configuration and of one measurement: `metadata.csexp`, `exclusions.csexp`, `goals/`, `VERSION` (the hash of the first two; the prints are named by their hashes in the metadata) and the CI corpus `ci/`, which also holds the source file of each of its entries. `eval/corpus/export.py` is the command. Decisions: a candidate is a Goal of a file before any tactic; the time to a proof is the prover time of the whole proof search; the reasons of an exclusion are tried in the order license, not hard, export failure; a Canary_Goal that was proved or that has no print stops the export. Open: the Canary_Goals of a release are the 12 hand-written ones of `tests/canaries/goals/canaries.mlw`. Those that the Canary_Suite makes from Rust (4 functions and the mutants) are not exported, because their Coma files need Creusot to be generated, and no canary is generated from the source projects themselves
    - _Requirements: 26.1, 26.2, 26.3, 26.5, 26.6, 26.7, 26.8, 26.9, 26.10_
    - _Properties: 38_

  - [x] 12.3 Write the hardness measurement script (`eval/scripts/corpus_hardness/`)
    - Pinned dependencies, derived seeds, `<TBD-17>` repetitions, thresholds `<TBD-16>` and `<TBD-36>`, run manifest `eval/raw/corpus/<run-id>/manifest.json` and raw records `eval/raw/corpus/<run-id>/records.jsonl` (canonical JSON); reads `eval/rq/corpus.toml` and refuses a non-smoke run while that file is absent
    - As built (2026-12-11): `python3 eval/scripts/corpus_hardness fetch|run` (`measure.py`, `prereg.py`, `derive.py`). `run` proves every file from scratch once per repetition through the Front_End, with the pre-registered budget and limit in the project's `why3find.json`, and writes `manifest.json`, `records.jsonl`, `candidates.jsonl` and `goals/`. Seeds: with `DP_RUN_SEED` and `DP_REPETITION` the Front_End runs a local prover with `derived_seed` of `crates/dp-shell/src/solver.rs`; the script computes the same value in Python and fails the run on a difference. Alt-Ergo has no seed option in this build and is recorded as unseeded. A proved canary or a fault gives the status failed, a file without a measurement the status incomplete. Not recorded: the Calibrations (the manifest says so), and the solver binary hash per Job (the manifest has the pinned hashes of the Lock_File, which the Front_End checks before every run)
    - _Requirements: 26.4, 28.1, 28.2, 28.3, 28.4, 28.9_
    - _Properties: 38_

  - [x] 12.4 Write the corpus tests
    - **Property 38: The corpus is exact, deterministic and complete** (P-ID tests)
    - `eval/corpus/tests/` for P6.1.2 and P6.1.4 to P6.1.7: byte-identical exports, version identifiers, hard-exactly selection, canary inclusion, one exclusion reason per candidate
    - As built (2026-12-11): `eval/corpus/tests/test_release.py` over the generated inputs of `fixtures.py` (licenses inside and outside the allow-list, every kind of repetition, every way in which a print is broken, canaries), with the rule hard written a second time from the requirement's text; 11 faults put into `release.py` one at a time were each caught
    - **Validates: Requirements 26.2, 26.3, 26.4, 26.5, 26.6, 26.7, 26.8, 26.9, 26.10**

  - [x] 12.5 Write the export differential test
    - **Property 38: The corpus is exact, deterministic and complete** (exactness part)
    - `tests/diff/export_vs_why3find/`: dispatch-mode prints equal the bytes captured from unmodified why3find and hash to the recorded Task_Hash
    - As built (2026-12-11): every prover is replaced by a program that keeps a copy of the file that it is given and then runs the real prover; each file of the CI corpus is proved once per prover by unmodified why3find, without tactics. For the 28 entries, the 112 prints of this build in dispatch mode have the recorded Task_Hashes, are the files of the corpus and are among the copies. A second test, without tools, checks that the CI corpus decodes and that each print hashes to its name
    - **Validates: Requirements 26.1**

  - [x] 12.6 Write the umbrella property test for Property 38
    - **Property 38: The corpus is exact, deterministic and complete**
    - `property_38_corpus_exact` in `eval/corpus/tests/` over generated pinned-input fixtures
    - As built (2026-12-11): `test_property_38_corpus_exact` in `eval/corpus/tests/test_property_38.py`, 1000 cases
    - **Validates: Requirements 26.1, 26.4, 26.8, 26.9**

  - [x] 12.7 Generate the bootstrap CI corpus and the full-corpus canary job
    - Script that runs the exporter with the smoke flag and the test-only parameter file `eval/tests/fixtures/smoke-params.toml` (test values, not proposals for the TBDs, never eligible) and commits the CI corpus; one configuration entry that every `tests/diff/` suite reads; `sched/canaries-full` generates the Canary_Suite from the full corpus release
    - As built (2026-12-11): `eval/corpus/bootstrap.sh` fetches the sources, runs the smoke measurement and puts the CI corpus in `eval/corpus/ci/`. Run `smoke-2026-12-12` (the date is UTC) on this Mac: 207 files, 4082 candidates, no file without a measurement, no canary proved, no seed fault; raw data without the prints in `eval/raw/corpus/smoke-2026-12-12/`. Its release has 137 hard Goals (129 proved-hard, 8 unsolved, under the test values 0.2 s, 1 s, 5 s and one repetition) and the 12 canaries; 3933 candidates are excluded as not hard. The CI corpus has 28 entries: 8 of each source and the 12 canaries, 7.5 MB. These classes are test values on a busy machine and say nothing about the corpus. The entry is `ci_corpus` of `tests/diff/corpus.toml`, read by `dp_diff::ci_corpus()`. Open: of the suites of `tests/diff/`, only `export_vs_why3find/` runs on the CI corpus; `legacy_compat/`, `legacy_reader/`, `cache_on_off/` and `label_lean_vs_rust/` still run on their own inputs. `sched/canaries-full` runs the harness with a test (`tests/canaries/corpus.rs`) that the Canary_Goals of the release are those of the suite, from the same file; without a full release it checks the CI corpus and says so
    - _Requirements: 26.10, 33.11_
    - _Properties: 32, 38_

  - [x] 12.8 Extend the scope-switch self-test to R6.1's deferred state
    - R6.1's last artifact is the filled pre-registration `eval/rq/corpus.toml`, which needs decided `<TBD-1>`, `<TBD-16>`, `<TBD-17>` and `<TBD-36>` values and is outside this plan, so R6.1 stays deferred; seeded cases in the self-test of task 2.3: with the file absent, R6.1 deferred passes and R6.1 in scope fails (R7.11 criterion 2); adding a fixture `eval/rq/corpus.toml` without switching R6.1 fails (criterion 12)
    - As built (2026-12-11): `r6_1_is_deferred_for_its_pre_registration_alone` in `tools/traceability-check/tests/self_test.rs`; it also holds that `eval/rq/corpus.toml` is the only artifact of R6.1 that is missing
    - _Requirements: 40.2, 40.12_
    - _Properties: 37_

- [x] 13. Checkpoint: corpus milestone gate
  - `ci/corpus-check`, `ci/fuzz-smoke` (`fuzz/corpus_metadata/`) and `ci/diff` (including `export_vs_why3find/`) pass and `ci/traceability` is green for the in-scope rows
  - The design's gate also names an eligible `sched/eval` corpus run, and its deliverables name the first full release; both need a filled `eval/rq/corpus.toml` with decided TBD values, which is a decision rather than a coding task, so they are outside this checkpoint. The commit that adds that file must also switch R6.1 to in scope (R7.11 criterion 12)
  - Ensure all tests pass, ask the user if questions arise.
  - Run of 2026-12-15, on aarch64-darwin in the `ci` shell, on the tree of commit `b1f07c5`, one run without reruns: `ci/corpus-check` (16 tests), `ci/fuzz-smoke` (`corpus_metadata` among its targets), `ci/diff` (`export_vs_why3find/`: the 112 prints of the 28 entries of the CI corpus equal unmodified why3find's bytes) and `ci/traceability` pass, as do purity, tcb-check, test, certs, canaries, sim, replay, integration-cluster, tlc, trace-validation, eval-smoke, lean (with `DP_REQUIRE_LEAN`) and creusot; `ci/lean-partition` and `ci/eval-report` exit with 0 but have no inputs yet. Not run on this tree: `ci/patches`, `ci/kani`, `ci/repro-build` and a mutation run (see task 11). Nothing here was run on GitHub. `ci/traceability` is green with R6.1 deferred, because `eval/rq/corpus.toml` is absent; the CI corpus comes from a smoke run, and the eligible corpus run and the first full release of the design's gate are still open. The pending entry of the Worker registry in `docs/formats/index.toml` named this task as the one that adds its grammar; it now names task 16.1

### Stage 3: dp-distribution

- [x] 14. Model the Coordinator protocol in TLA+
  - [x] 14.1 Write `verification/tla/Coordinator.tla` with its safety invariants
    - **Property 8: Coordinator protocol safety**
    - Front_End, Coordinator, Workers, network as a bag, escalation, fallback, operator actions and the R1.6 fault actions; one action per `TlaAction` variant; invariants `AtMostOneVerdict`, `NonRaceProofRecorded`, eligibility, scaled limits, the reassignment bound, drain and revocation rules, first-wins (Property 4) and `NoEscalationAfterLocalProof`, `FastPassBeforeSubmission`, `CacheHitStaysLocal` (Property 6); TLC configuration with small test bounds (not proposals for `<TBD-4>`) and an Apalache configuration for `sched/apalache-nightly`
    - As built: `Coordinator.tla` as before (label soundness against an adversarial Coordinator and network), and `Cluster.tla`: the model of the dp-core Coordinator machine with joining, queueing, assignment, cancellation, lost peers and reassignment up to the retry limit; TLC checks that a Job is in one place, that only connected Workers run Jobs, that no Job of a lost Front_End stays, and that a Job goes only to a Worker that offers its prover. Trace validation: the Coordinator's shell records every step with its effects, `verification/tla/trace_check.py` turns a trace into a behaviour and TLC checks it against `Cluster.tla`; `ci/jobs/tlc.sh` does this for eight simulated runs with faults and requires that a corrupted trace is rejected. Open: time and heartbeats in the model, the Front_End and Worker machines in it, action names generated from the specification (`actions.toml`), Apalache, traces of real Clusters
    - As built (2026-12-15): `Coordinator.tla` is now the protocol that the requirements ask for: Front_End, Coordinator, Workers, the network as a bag with loss, copies and any order, escalation, both fallback options, the operator's commands, and the faults of R1.6 (crashes, restarts with a new incarnation, reconnection, silence that is real or only late). The earlier model of that name (acceptance against an adversarial Coordinator) is `Acceptance.tla`, unchanged but for its name; `Cluster.tla` stays the model of the Coordinator machine as built, against which traces are validated until task 17.4. Every `TlaAction` variant is an action of `Coordinator.tla` (checked by `crates/dp-core/tests/actions.rs`); `Certificate` is never enabled before task 21.4. 13 invariants and 13 step properties cover P1.1.2, P1.1.4, P1.1.7, P1.2.1 to P1.2.3, P1.4.1, P1.4.2, P1.4.6, P1.5.1, P1.5.2, P1.5.6, P1.5.7, P1.5.10, P1.5.12, P1.5.13, P1.6.2, P1.6.4 to P1.6.8, P1.6.10, P1.6.11, P1.7.1 to P1.7.5 and P1.7.9, over six configurations of TLC (`Coordinator.cfg`, `.operator`, `.restart`, `.goals`, `.hostile`, `.off`; `ci/jobs/tlc.sh` runs `<Spec>.<case>.cfg` with `<Spec>.tla`). Each property but `TypeOK` was seen to fail on a mistake seeded in the model (a one-time check by hand, which no job repeats); every action but `Certificate` is taken. `CoordinatorBounded.tla` with `CoordinatorBounded.apalache.json` is the input of `sched/apalache-nightly`: three Goals and three Workers from a connected Session, all runs of 5 steps and 200 random action sequences of 12; the job passed `--config`, which Apalache reads as a TLC file, and now passes `--config-file`. Run by hand on this Mac: 40 random sequences pass, and the check of all runs passes up to 4 steps; its fifth step had not ended after 31 minutes when this was written. Since 2026-12-16 the whole script has run and passes (see task 18)
    - Not in the model: a status report (criteria 8 and 9 of R1.7) and refused commands change no state and are left to `prop_operator.rs`; a Race has one Job (task 19.4); a cancellation is per Goal, with a Goal standing for a pair of Session and Goal_Version, so there is one Front_End; heartbeats are atomic
    - Where the built machines differ from the model, for tasks 15.6, 15.10 and 16: (1) a drain is forgotten when the Worker connects again or the Coordinator restarts, against R1.7 criterion 3; (2) a Job without an eligible Worker fails at once and is not kept queued (R1.1 criterion 7); (3) a Job that a Worker reports as not run is not given to another (R1.6 criterion 2); (4) the Front_End keeps a new incarnation but submits no replacement Jobs (R1.6 criterion 9); (5) messages have no identifiers. On (5) TLC found that a discarded submission must be remembered as well: otherwise its copy is taken when the Front_End is back
    - **Validates: Requirements 1.3, 1.4, 1.7, 4.1, 4.3, 4.4, 5.1, 5.2, 5.4, 5.7, 5.8, 5.13, 5.14, 5.15, 5.16, 6.1, 6.2, 6.3, 6.10, 6.16, 6.17, 7.1, 7.2, 7.3, 7.4, 7.5, 7.7, 7.8, 7.9, 2.1, 2.2, 2.4**
    - As built: a model of the first distributed slice with an adversarial Coordinator; TLC checks `VerdictSound`, `VerdictFinal` and `JobsEndOnce` at small test bounds, and finds a counterexample when the task binding or the signature check is removed. Open: the invariants this task names for heartbeats, Races, certification, fallback and operator actions

  - [x] 14.2 Add the liveness properties to `Coordinator.tla`
    - **Property 9: Every Escalated_Goal gets a Verdict in bounded time**
    - `EventualVerdict` and Job stop under F1 to F4, per-goal deadline under F3 alone, submission after connection, fallback decides every Escalated_Goal, replacement Jobs after an incarnation change
    - As built (2026-12-15): the fairness assumptions F1 to F4 are separate formulas, and each property is checked with the assumptions that it may use: `EventualVerdict`, `SessionEnds`, `JobsStop`, `LocalRunsStop` and `SubmittedWhenConnected` under F1 to F4 with a fault and a restart (`.live`) and with two Goals (`.live_goals`); `EscalatedGetsVerdict` under F3 alone with a Coordinator that sends anything (`.live_clock`; the bound itself is the invariant `BoundedVerdict`); `FallbackDecides` and `DeadCoordinatorLeft` without the clock, for both options (`.live_fallback_local`, `.live_fallback_unresolved`); `LocalDecides` without the cluster option (`.off`); `ClusterDecides` without faults and without the clock (`.live_cluster`); `OrphansStop` with solvers that never end (`.live_orphans`). Replacement Jobs (P1.6.7) are the step property `ReplacedAfterRestart` with `SubmittedWhenConnected`. Taking away the fairness that a property rests on gives a counterexample
    - Found by TLC: when a revocation overtakes a Result that the Coordinator has forwarded, the Front_End refuses the Result, the Job stays open there and is over at the Coordinator, and only the per-goal deadline decides the Goal. The requirements allow this (R1.7 criterion 6 does not end the Job, and R2.2 criterion 24 does not name the case); ending the Job as failed would decide it at once. Decided on 2026-12-15: the Job ends as failed. R2.2 criterion 24 and P1.3.4 say so, the model and the Front_End follow them, and `ClusterDecides` holds without its exception for revoked credentials
    - **Validates: Requirements 1.1, 1.5, 5.9, 6.4, 6.5, 6.6, 6.9, 6.20**

- [x] 15. Implement the dp-core decision functions for distribution
  - [x] 15.1 Implement `escalation.rs` with Creusot contracts (C4)
    - `escalate`, `cache_excludes`; strategy-step mapping in `frontend.rs` (first sequential pass is the Local_Fast_Pass with its limit clamped to the budget); contracts for P1.2.1 to P1.2.4 and P1.2.7
    - As built (2026-12-15): `escalation.rs` decides from the fast runs of a Goal and its Result_Cache hits where the Goal goes (`Cached`, `Kept`, `Open`, `Escalated`), with contracts for P1.2.1 to P1.2.4 and P1.2.7; `frontend.rs` sends a Job to the Cluster only for an Escalated_Goal, and `of_strategy` maps a strategy step to its pass, with the limit of the first sequential pass clamped to the budget. With `fast_remote` there is no Local_Fast_Pass. Fixed on the way: the certificate of a proof of the Local_Fast_Pass could be produced on the Cluster (R1.2 criterion 8); it is now a local run
    - Limits: why3find looks the Result_Cache up for each prover call, so P1.2.3 and P1.2.4 (a) hold from the hit on, and not for runs that started before it; a strategy without a first pass (one prover, or a replay) counts as a pass that has ended, so its Goals escalate at once; the budget bounds the reference time limit of the pass
    - _Requirements: 2.1, 2.2, 2.3, 2.4, 2.5, 2.6_
    - _Properties: 6_

  - [x] 15.2 Write the escalation property tests
    - **Property 6: Easy goals stay local** (P-ID tests)
    - `crates/dp-core/tests/prop_escalation.rs` with the P1.2 tests; extends `arb_session_events`
    - As built (2026-12-15): `prop_escalation.rs` runs generated Sessions of `session_events::strategy_session` (the calls that a strategy makes, with runs that end in any order, cache hits and a Cluster that comes and goes) and checks the P1.2 properties on every step, from the inputs and effects alone; one test shows that the generated Sessions take every route. Eight of nine seeded faults in the escalation code were caught at once; the ninth needed one more assertion (a fast call on an Escalated_Goal counts as a later one) and is caught with it
    - **Validates: Requirements 2.1, 2.2, 2.3, 2.4, 2.6**

  - [x] 15.3 Write the umbrella property test for Property 6
    - **Property 6: Easy goals stay local**
    - `property_6_easy_goals_stay_local` in `prop_escalation.rs`
    - As built (2026-12-15): `property_6_easy_goals_stay_local` states the whole property over the same generated Sessions
    - **Validates: Requirements 2.1, 2.2, 2.3, 2.4, 2.6**

  - [x] 15.4 Implement `calibration.rs` with a Kani harness (C5)
    - Create `crates/dp-core/src/calibration.rs`: `scale` without overflow and monotone, `calibration_ok`, `limits_match`; `verification/kani/calibration.rs` (P1.4.3)
    - As built (2026-12-15): `calibration_ok` and `limits_match` beside `scale`, with Creusot contracts; the Coordinator assigns and the Front_End accepts with the same functions. Kani has two more harnesses: `scale` is monotone (P1.4.3; limits up to 2^6 microseconds, velocities up to 2^20 millionths), and `limits_match` takes only the limits of the Job. The reference limit is not yet a signed field of a Result (R1.4 criterion 2, task 16.3)
    - _Requirements: 4.1, 4.3, 4.4, 4.6, 4.7_
    - _Properties: 8, 29_

  - [x] 15.5 Write the Calibration property tests
    - **Property 8: Coordinator protocol safety** (Calibration part)
    - `crates/dp-core/tests/prop_calibration.rs`; fills `arb_coordinator_ops`
    - As built (2026-12-15): `coordinator_ops::run` generates runs of the Coordinator with Workers whose offers lack a Calibration, have the Calibration zero or have another binary, and with copies of messages. `prop_calibration.rs` checks on every step that an assignment has the scaled limit and the Calibration of the Worker's last offer (P1.4.1), that only a Worker with a positive Calibration and a listed binary gets the Job (P1.4.2), and that the queued Jobs that nobody can run are exactly those that the Front_End was told of, once each time (P1.4.6); and that the Front_End refuses a Result with other limits (P1.4.4)
    - **Validates: Requirements 4.1, 4.3, 4.4**

  - [x] 15.6 Implement the Coordinator machine `coord.rs` with a Kani harness (C5)
    - Create `crates/dp-core/src/coord.rs`: `eligible`, `assign`, `on_heartbeat_timeout`, `on_failed`, `cancel`, `orphan_cancel`, `drop_session`, `apply_operator`, `status`, incarnation identifier, message deduplication; `verification/kani/coordinator.rs` for P1.5.1 and P1.5.6 on single transitions
    - `assign` treats every per-platform solver binary hash that the Lock_File entry of a Solver_Configuration lists as listed (`lock(c)` is the set of those hashes, OQ-N21, D-13), so each Result carries the hash of the binary the Worker ran
    - As built: `crates/dp-core/src/coord.rs`, proved by Creusot: queueing, `pick` (the first idle Worker that offers the prover, with its Calibration), assignment with the local limit `scale(reference limit, Calibration)`, cancellation, lost Front_Ends, heartbeats, silent peers, reassignment of a lost Worker's Job up to a retry limit, and re-assignment when a Worker says it is idle. `crates/dp-coordinator/src/shell.rs` is its shell over `Env`. Open then: operator commands and status, the incarnation identifier, registry and revocation traffic, the Kani harness; and only safety of single functions is proved (liveness is tested in `tests/sim/`)
    - As built (2026-12-15): the machine is rewritten around Worker identities that outlive their connections, and proved by Creusot. `dedup.rs` discards a message that was processed, also one whose first copy was refused. A Job names the binaries that the Lock_File lists for its prover, one for each platform, and goes to a Worker that has one of them. The messages `running` and `no-eligible-worker` and the command `register` are new in the protocol, and an offer carries the hash of the binary. `status` is a function of the machine
    - The differences found in task 14.1 that belong here are gone: a drain lasts until the operator registers the Worker again, over reconnects and restarts; a Job without an eligible Worker stays queued and the Front_End is told once; a Job that a Worker did not run is given again, to another Worker if one is idle, until the retry limit, and then fails with the reason of each attempt. `Cluster.tla` has the same changes, with `OneConnection`, `RevokedGone`, `DrainLasts` and `QueueKept` as new properties, checked by TLC at small test bounds; traces of the simulated Coordinator are behaviours of it
    - `verification/kani/coordinator.rs`: P1.5.1 and P1.5.6 on one call of `record_verdict`, from every Session with up to two Verdicts. The length is fixed in each harness; with a variable length the solver did not end
    - Left to later tasks: identifiers of messages on the wire, the shell numbers them by arrival until then (16.2, 16.3, 16.6); a registry that the Coordinator holds, until which the shell takes every Worker as registered, so an impostor that uses a Worker's name can displace its connection (16.1, 16.2); replacement Jobs of the Front_End after a new incarnation (16.4); the not-running report and deduplication in the Worker (15.10); Workers that are not connected in the printed status (16.6)
    - _Requirements: 1.3, 1.4, 1.7, 1.11, 5.4, 5.7, 5.15, 6.1, 6.2, 6.3, 6.10, 6.11, 6.16, 6.17, 7.1, 7.2, 7.3, 7.4, 7.5, 7.7, 7.8, 7.9, 7.10, 7.11_
    - _Properties: 4, 8_

  - [x] 15.7 Write the assignment and operator property tests
    - **Property 8: Coordinator protocol safety** (assignment and operator part)
    - `crates/dp-core/tests/prop_assign.rs`, `prop_operator.rs`; `prop_assign.rs` generates Lock_File entries that list several platform hashes (P1.1.10) besides the no-eligible-Worker cases (P1.1.2, P1.1.7)
    - As built (2026-11-26): `prop_operator.rs` over generated input sequences of the Coordinator machine: a command is taken exactly with the operator's signature and a serial number above every one taken, the reply says which, a command that is not taken changes nothing, a drained Worker gets no new Job (the Job it has may be sent to it again), a removed or revoked Worker is gone and its connection closed, a revocation is announced to every Front_End, a revoked Worker does not join, and a serial number taken before a restart is not taken again. `prop_assign.rs` is not written. Row R1.7 switched
    - As built (2026-12-15): `prop_assign.rs`. `any_listed_platform_will_do_and_nothing_else` generates Lock_Files whose entries list binaries for several platforms, and Workers that have some of them: a Job goes to a Worker with any listed binary and to no other, and without such a Worker it waits and is reported. The runs of the Coordinator are now chosen from its state (`coordinator_ops::moves`), so that they reach busy Workers that are lost, drained and revoked, and a test counts that every case is reached. The repeated commands and P1.7.1 to P1.7.9 are in `prop_operator.rs`. P1.7.10 needs the status format (16.6)
    - **Validates: Requirements 1.3, 1.4, 1.7, 1.11, 7.1, 7.2, 7.3, 7.4, 7.5, 7.7, 7.8, 7.9**

  - [x] 15.8 Write the idempotence property tests for the Coordinator and operator handler
    - **Property 4: Discards are no-ops and handlers are idempotent** (Coordinator, operator and Verdict_Recorder part)
    - `crates/dp-core/tests/prop_idempotent.rs` and the repeated-command cases of `prop_operator.rs`
    - As built (2026-12-15): `prop_idempotent.rs` gives the Coordinator and the Front_End (with its Verdict_Recorder) any input again after any run: the copies change nothing and have no effect but a log entry. It found a fault: the Coordinator did not record as processed a message that it discarded for another reason (a second hello, a Job from a Worker), so a copy could be taken later. Corrected in `coord.rs`. Messages have no identifier on the wire yet; the shells number them by arrival (16.2, 16.3, 16.6)
    - **Validates: Requirements 6.11, 6.13, 7.3, 7.5, 7.10, 7.11**

  - [x] 15.9 Write the umbrella property test for Property 8
    - **Property 8: Coordinator protocol safety**
    - `property_8_coordinator_safety` in `prop_assign.rs`
    - As built (2026-12-15): `property_8_coordinator_safety` checks each step of a generated run against a model written from the text of the requirements and not from `coord.rs` (who may run a Job and with which limit, one Job at a time, heartbeats, requeueing, cancellation, operator commands), and plays a Session for the at most one Verdict of a Goal (P1.5.1, P1.5.6, P1.5.13)
    - **Validates: Requirements 5.1, 5.2, 6.1, 6.2, 6.3**

  - [x] 15.10 Implement the Worker machine `worker.rs` for Unpatched_Solvers (C6)
    - Create `crates/dp-core/src/worker.rs`: `on_assign`, `on_cancel`, `on_exit`, not-running report, deduplication (the sharing functions `on_export`, `on_pool_item` and `pending_release` follow in task 28.1)
    - As built: `crates/dp-core/src/worker.rs`, proved by Creusot (a step stops a Job only if it ran, starts one only if it runs afterwards, and a disconnected Worker runs nothing): one Job at a time, a new assignment replaces the running one, cancellation, orphan stop and reconnection after the Coordinator's silence, heartbeats that say whether a Job runs. `crates/dp-worker/src/shell.rs` is its shell over `Env`; it computes the local limit from its own Calibration and signs both. `dp-worker run --why3find PATH` runs why3find's Calibration of every prover through the bridge at start; without it a Worker offers the reference speed. Open: the task blob fetch, Lemma traffic, hints
    - As built (2026-12-15): `on_assign`, `on_cancel` and `on_exit` are public functions with contracts. A cancellation of the running Job stops it and is answered with a cancelled report, one of another Job with a not-running report; both are the `Failed` message with its reason until 16.6 gives them their own. A message that was processed before is discarded, and a new connection starts anew. The task blob fetch stays with 16.3
    - _Requirements: 4.5, 5.5, 5.6, 6.12, 6.14_
    - _Properties: 4, 11_

  - [x] 15.11 Write the Worker cancellation property tests
    - **Property 4: Discards are no-ops and handlers are idempotent** (Worker part)
    - `crates/dp-core/tests/prop_cancel.rs`
    - As built (2026-12-15): `prop_cancel.rs` over generated runs of the Worker machine (`gen/worker_ops.rs`) and over the functions alone: a cancellation stops exactly the Job that it names, is answered once, and does nothing the second time. The time within which the solver's process tree ends (P1.5.8) is for the integration tests
    - **Validates: Requirements 5.6, 6.12**

  - [x] 15.12 Extend `verdict.rs` `accept_result` to remote Results with Creusot contracts
    - Decisions from A3 facts: canonical form, size, Ed25519 tag under the operator-signed registry view and held revocations, Task_Hash of `print_local`, task count, submitted pair, import-set hash, recomputed local limit; an authenticated Result naming an open Job that is discarded ends that Job failed
    - Registry view: of the Worker registries with a valid operator signature that the Front_End holds, the one with the highest version supplies the registered identities and verification data, whatever channel delivered each and in whatever order (D-9)
    - Contracts for P1.3.1, P1.3.2, P1.3.4 to P1.3.7 and P1.3.9 to P1.3.11
    - As built: `accept_remote` with its contract (authentic, registered, not revoked, submitted and bound to the local print), proved by Creusot. Open: the remaining criteria this task names (Partition, import-set hash, Calibration limits)
    - Operator commands and revocation (2026-11-18): the Coordinator machine takes `Drain`, `Remove` and `Revoke` only with the operator's signature and a serial number larger than the last one taken, reports its state on request, turns a revoked Worker away when it joins again, and has every Front_End told of a revocation as the operator signed it. The Front_End accepts a revocation only with the operator's signature and then refuses that Worker's Results, from the Cluster and from the Result_Cache, also when the Coordinator goes on using the Worker. `dp-coordinator status` and `dp-coordinator operate`; `Cluster.tla` has `Drain`. Tests: four in `tests/sim/faults.rs` and one with the real executables in `cluster.rs`. Trace validation found a fault of the first version: the shell kept the name of a Worker that it had dropped for silence, so a later command for that name went to the old connection. Open: revocations do not outlive a Coordinator restart or a Session, and a registry update is not part of the protocol
    - Since 2026-11-19: with `--state FILE` the Coordinator keeps the revocations it took (as signed), the last serial number and its incarnation across restarts; a state file that cannot be read stops the start. The incarnation grows with every start and is told to every peer that joins and in the status report. The Front_End keeps the revocations it has seen in `.dp-cache/revocations` (counted only with the operator's signature) and keeps the registry when the Coordinator is not reachable, so stored Results of Workers are still checked against both. `Cluster.tla` has `Restart`. Open: with connections, a restart already ends every assignment, so the incarnation is information only; a registry update is still not part of the protocol
    - Since 2026-11-25: a Result carries the import-set hash under the Worker's tag, and `accept_remote` discards a Result whose hash is not the one that the Front_End computes over the imports that the Result lists (R1.3 criterion 7; a Result lists none, so only the hash of the empty set is accepted). The time limits of a Result are a fact of their own with their own discard reason (R1.4 criterion 6); discarding is stricter than criterion 7, which only keeps the non-proof answer out of the Result_Cache. Both are in the contract of `accept_remote` (`authentic`), proved by Creusot; a simulator test has registered Workers sign a wrong import-set hash. Open: Partitions (no Result is for a Partition before task 20), listed imports (with Lemma sharing)
    - As built (2026-12-15): `ends_job` decides whether a discarded Result ends its Job: its tag is valid, its Worker is registered (revoked or not), and the Job was submitted. A Result for another prover or seed than the submitted ones is now a no-op, as R1.3 criterion 6 says; before, it ended the Job. `registry_in_use` picks the registry with the highest version among those that the operator signed, with contracts for P1.3.9 and P1.3.11, and `Authority` in `dp-frontend/src/accept.rs` holds the registry and the revocations. Left to later tasks: more channels than the configuration file for registries, kept registries, and revocation by credential instead of by Worker name (16.1); Partitions (20); listed imports (with Lemma sharing)
    - _Requirements: 3.1, 3.2, 3.3, 3.4, 3.6, 3.7, 3.8, 3.9, 3.10, 3.11, 4.6, 4.7, 6.13, 7.6, 9.24, 30.7_
    - _Properties: 3_

  - [x] 15.13 Write the Result acceptance property and fuzz tests
    - **Property 3: Accepted Results are bound to the local print, the submission and an authentic Worker**
    - `crates/dp-core/tests/prop_accept.rs` with umbrella `property_3_result_binding` (single-field mutations, forged tags, unregistered and revoked Workers, splitting pipelines, several signed registry versions delivered in every arrival order, P1.3.11); `fuzz/result_message/` extended to drive `accept_result` behind the parser (`ci/fuzz-smoke`, `sched/fuzz-nightly`); fills `arb_result`
    - As built (2026-11-25): `prop_accept.rs` (every combination of the six remote facts with a bound and an unbound print, the reason of each missing fact, any changed word of the Task_Hash, and `decide` never proving what was discarded; no umbrella test and no registry versions), and `fuzz/`: six harnesses (`result_message` for every message of the cluster protocol, `proofjson`, `cache_entry`, `cert_manifest`, `config_parser`, `checker_output`), each with seeds, the property that what a parser accepts is canonical and decodes to itself, and a libFuzzer entry (`fuzz/libfuzzer/`, a package outside the workspace; it type-checks, and no job runs it yet). `fuzz/smoke.rs` runs each harness on its seeds, on mutations of them and on random bytes from a fixed generator (about 114,000 inputs in a minute, `ci/fuzz-smoke` inside `ci/test`); `sched/fuzz-nightly` runs it 200 times as long from a start that changes each night. It found nothing. The harness of the Result message does not drive `accept_result` behind the parser
    - As built (2026-12-15): `property_3_result_binding` signs real Results, registries and revocations (`gen::result::arrival`) and takes the facts from the Front_End's own `accept.rs`: wrong Job, print, prover, seed, limit or import set, zero and two tasks, one field changed after signing, the key of another Worker, missing Workers, unsigned and older registries in every order of arrival, signed and unsigned revocations. Any changed field of an accepted Result makes it refused, and it then ends no Job. The fuzz harness of the Result message drives `accept_remote` behind the parser: a fuzzed Result is never accepted, and one that a registered Worker signs is accepted only if it is bound
    - **Validates: Requirements 3.1, 3.2, 3.3, 3.4, 3.5, 3.6, 3.7, 3.9, 3.10, 3.11, 7.6, 30.7**

- [x] 16. Implement the Cluster shells
  - [x] 16.1 Implement Worker and operator authentication (D-9)
    - Ed25519 Worker keys and tags with domain tags; operator registry key signing the versioned Worker registry and revocations; operator command key; `dp-operator` binary in `crates/dp-coordinator/` for key generation, registry signing, revocation, drain and status
    - Operator-signed Worker registry and revocation format: grammar in `docs/formats/`, codec in dp-formats, round-trip cases in `crates/dp-formats/tests/roundtrip.rs`, `fuzz/worker_registry/` (run by `ci/fuzz-smoke` and `sched/fuzz-nightly`) and its registry entry in `docs/formats/index.toml`
    - As built: Ed25519 tags on Results, the operator-signed registry, key generation and registry signing commands, with property tests. Open: revocations, registry versions from several channels, the operator command key
    - As built (2026-12-16): `dp-operator` (`crates/dp-coordinator/src/bin/`) does all of the operator's work and the Coordinator's own subcommands are gone: `keygen` (a key file is readable by its owner only and never written over; the same for `dp-worker keygen`), `sign-registry` and `revoke`, which use the operator signing key and need no connection, `send` for the files that they write, `drain`, `register` and `remove` with the operator command key and a serial number, and `status`. The registry and the revocation have a codec of their own (`crates/dp-formats/src/registry.rs`), a grammar (`worker-registry.abnf`), round-trip cases and `fuzz/worker_registry/`. A revocation is of a credential (Worker and key), so an identity can come back with a new key in a newer registry. A Worker proves its key when it connects: it signs the Coordinator's challenge, which is new for each connection, and the Coordinator refuses everyone that the registry does not list with that key. The Coordinator and the Front_End each check every signature, use the newest registry that they were given over any channel, and keep it (`--state`, `.dp-cache/registry`). `Coordinator.tla` has the registry and the two keys' commands as separate actions. This closes the open points of the note above
    - _Requirements: 3.2, 3.9, 3.11, 7.1, 7.5, 7.6, 7.11, 30.7, 39.1, 39.7_
    - _Properties: 3, 8, 34_

  - [x] 16.2 Implement the dp-coordinator shell (C5, D-1)
    - Separate Rust Coordinator service in the Proof_Server role around the dp-core Coordinator machine (D-1): ZeroMQ endpoints; Worker connections with offers and Calibrations; task blob store by Task_Hash; heartbeats every `<TBD-31>`; timeouts `<TBD-5>` and `<TBD-32>`; incarnation identifier at start; authenticated operator commands; status report printed with the codec of task 16.6 together with its text rendering (D-20); Session-drop to the Lemma_Pool
    - As built: a TCP shell around the Coordinator machine. Open: ZeroMQ, task blobs by Task_Hash, incarnation identifiers, traces
    - As built (2026-12-16): the Coordinator takes the registry and the two operator keys on its command line, sends each connection a challenge, stores each Printed_Goal once by the hash that it computes itself and for as long as a Job names it, asks the Front_End again for one that is missing, and answers `status` with the canonical report and its text. Front_Ends have a silence limit of their own (`--front-end-silence-seconds`). Every message has an identifier, so a copy is discarded. Not here: the Session-drop message to the Lemma_Pool, because there is no Lemma_Pool; it comes with the pool's shell (task 27.2). The time values are working values, not proposals for the TBDs
    - _Requirements: 1.3, 1.4, 1.7, 6.14, 6.16, 6.17, 6.19, 7.7, 7.8, 7.9, 7.12_
    - _Properties: 8_

  - [x] 16.3 Implement the dp-worker shell for Unpatched_Solvers (C6, D-16)
    - Offer with why3find Calibrations through the bridge; task blob fetch with Task_Hash check; solver start by dp-worker itself in its own process group with Why3's prover command line and the Job's seed, options and local limit (D-16, AS-39), binary hash checked just before and reported in the Result; tree termination within `<TBD-33>` after limit expiry and `<TBD-2>` after cancellation; signed Results with the fields of R1.3 criteria 1 and 2 and R1.4 criterion 2; heartbeats; deduplication
    - As built: runs only commands of its own Why3 configuration, checks the solver binary against its Lock_File before each start, signs Results that carry the solver's output and exit status. Open: why3find's Calibration, heartbeats, message deduplication, traces
    - As built (2026-12-16): the Worker answers the challenge, fetches a Printed_Goal by its Task_Hash, recomputes the hash and runs nothing else, asks again with each heartbeat and gives the Job back when the print does not come within the silence limit; it keeps the last 8 prints. Results have all fields of R1.3 criteria 1 and 2 and R1.4 criterion 2 (Result identifier, goal path, Calibration identifier, reference limit are new). It reports a cancelled Job and one that does not run apart from a failure. Heartbeats, deduplication and why3find's Calibration (`--why3find`) were there before this task
    - _Requirements: 1.3, 3.1, 3.2, 4.2, 4.5, 5.5, 5.6, 6.12, 6.14, 36.7_
    - _Properties: 3, 11_

  - [x] 16.4 Implement the cluster mode of dp-frontend (C3)
    - Connection within `<TBD-30>`; submission of Escalated_Goals with task blobs (configuration list of a non-Hard Escalated_Goal from why3find's reference-time parallel pass, D-17); cancellation after a Verdict; heartbeats; fallback after `<TBD-7>` silence (`local` or `unresolved`); incarnation change with one replacement Job per open Job; per-goal deadline `<TBD-3>` with local tree kill within `<TBD-45>`; remote facts in `accept.rs`
    - As built: prover calls after the first sequential pass go to the Cluster; Results are checked by `accept_remote` and read by the pinned driver; the Session proves locally without a Coordinator. Tested end to end with real provers, an unregistered Worker and a Coordinator that forges answers. Open: `dp.toml`, heartbeats and the silence timeout, Races, traces
    - As built (2026-12-16): connection within `cluster.connect_seconds`; the print goes once per connection, before the first Job that names it; a closed connection is made again until the silence limit passes, about ten attempts in that time; when the Coordinator is another start of itself, or the connection is another one, every open Job gets one replacement with a number of its own (P1.6.7). A Goal that was escalated has its answer after `cluster.goal_seconds` at the latest (P1.5.8), also after the fallback; its Jobs are cancelled and its local solvers stopped. A Job that no Worker can run goes to this machine or ends by the fallback option. The registry and the revocations that the Coordinator passes on count only with the operator's signature. Creusot proves the new functions of `frontend.rs` and `coord.rs`. The simulation found that reconnecting waited 100 ms whatever the silence limit was; the wait is now a tenth of the limit
    - _Requirements: 1.1, 1.2, 1.5, 1.8, 5.3, 5.9, 5.16, 5.17, 6.4, 6.5, 6.6, 6.8, 6.9, 6.15, 6.20, 9.25_
    - _Properties: 3, 9, 33_

  - [x] 16.5 Write unit tests for the status-report text rendering
    - The text rendering that the Coordinator delivers with the canonical status report (task 16.6) lists every registered Worker and every queued and running Job, with the values of the canonical value it renders (R1.7 criterion 12)
    - As built (2026-12-16): in `crates/dp-formats/tests/pretty.rs`: a report with a Worker and a Job of every kind, whose text has one line for each with every value of the canonical report, and is kept as a snapshot; and a property over any report, also with line feeds in its names, which are escaped so that a name cannot look like a line
    - _Requirements: 7.8, 7.9, 7.12_

  - [x] 16.6 Implement the stage-3 message formats and the operator status-report format (C16, D-20)
    - Grammars in `docs/formats/`, codec modules in dp-formats and registry entries in `docs/formats/index.toml` for the dp protocol messages that the Front_End, the Coordinator and the Workers exchange (Job submissions, task blobs, assignments, cancellations, heartbeats, failure, no-eligible-Worker and cancelled reports, incarnation identifiers; task 27.2 adds the Lemma_Pool messages) and for the operator status report, one canonical S-expression value of `status(s)` (R1.7 criteria 8, 9 and 12)
    - Round-trip, strictness and size-limit cases in `crates/dp-formats/tests/roundtrip.rs`, including `parse(print(status(s))) = status(s)` over Coordinator states generated with `arb_coordinator_ops` (P1.7.10); fuzz targets `fuzz/protocol_message/` and `fuzz/status_report/`, run by `ci/fuzz-smoke` and `sched/fuzz-nightly`
    - As built (2026-12-16): `protocol-messages.abnf` and `status-report.abnf` describe the messages as they are now, `result-message.abnf` the new fields; `docs/formats/index.toml` has the codec, the round-trip test and the fuzz target of each, and no entry of stage 3 is pending. `roundtrip.rs` has the laws for messages with and without their identifiers, for the status report, the registry and the revocation, and `parse(print(status(s))) = status(s)` after every step of runs of the Coordinator machine. New fuzz targets `protocol_message`, `status_report` and `worker_registry`; `result_message` keeps the Result alone
    - _Requirements: 7.12, 7.8, 7.9, 39.1, 39.2, 39.3, 39.4, 39.5, 39.6, 39.7_
    - _Properties: 34, 8_

- [x] 17. Build simulation, trace validation and the integration cluster
  - [x] 17.1 Implement the deterministic simulation harness and its scenarios
    - **Property 9: Every Escalated_Goal gets a Verdict in bounded time** (simulation part)
    - `tests/sim/` instantiates the production shells with `SimEnv`; scenarios: normal Sessions, `faults/`, two-Session; invariant checkers for the P-IDs that R1.1 to R1.7 assign to `tests/sim/`; `<TBD-13>` seeds in `ci/sim`, more in `sched/sim-nightly`; fills `arb_fault_schedule`
    - Switch row R2.1 to in scope with the switch step (Notes): `tests/sim/` is its last artifact, after `prop_config.rs`, `fuzz/config_parser/` and `tests/integration/config/` of stage 1; tasks 19.1 to 19.3 add the R2.1 checks to these files while the row is in scope (R7.11 criterion 12)
    - As built (2026-12-16): `tests/sim/lib.rs` runs the production shells over `SimEnv`, and `tests/sim/checks.rs` looks at the shells, the network and the solver processes after every round of every run and checks what R1.1 to R1.7 and R2.1 assign to `tests/sim/` (one Verdict per Goal, no proof label from a Result that was not accepted, the Job and process bounds, cancellations, heartbeats, the eligible set, drains, revocations, fallback). `the_checks_find_what_is_wrong` seeds mistakes and sees the checks find them. Scenarios: `sessions.rs` (normal Sessions, any fault schedule, two Sessions on one Coordinator, the Local_Fast_Pass, escalation without a connection, the per-goal limit) and `faults/main.rs`. The seeds of `ci/sim` (150 cases for each property, 100 for determinism) are a working value for `<TBD-13>`; `sched/sim-nightly` runs 50 times as many
    - `tests/integration/config/` of stage 1 did not exist; `solver_configurations.rs` there runs the rejected Solver_Configurations that the format has today (P2.1.3), as a module of the suite `cluster`. Tasks 19.1 and 19.2 add the pinned version, the option list, the Driver and the Transformation_Pipeline. Row R2.1 switched
    - **Validates: Requirements 1.1, 1.5, 5.9, 6.4, 6.5, 6.6, 6.9, 6.20**

  - [x] 17.2 Write the adversarial-Coordinator simulation scenario
    - **Property 3: Accepted Results are bound to the local print, the submission and an authentic Worker** (adversarial part)
    - `tests/sim/adversarial_coordinator.rs`: any message of the grammar, replays, swapped Results, self-registered Workers and forged revocations (P1.3.3, P1.3.9, P1.7.2); no proof label without the R7.1 conditions
    - Switch rows R1.3 and R1.7 to in scope with the switch step (Notes): this file is the last artifact of both, after `prop_accept.rs`, `fuzz/result_message/`, `prop_operator.rs` and `operator.rs`; `targets.toml` gains `accept_result`; registry entries for `accept_result` and the `coord.rs` functions of R1.7 (`eligible`, `apply_operator`, `status`) (R7.11 criterion 12)
    - As built (2026-11-25): `tests/sim/adversary.rs` stands where the Coordinator stands, with the real shells of the Front_End and of two Workers around it. It assigns Jobs honestly, with the Printed_Goal of another Job or with another time limit; answers as a registered Worker or as an invented one with a key of its own; reports Jobs as failed or withholds them; forwards Results unchanged, twice, with a changed answer, under another Job, or replays old ones; and sends revocations that the operator did not sign. `tests/sim/adversarial_coordinator.rs`: over 40 fixed seeds it does each of these 14 things at least once and calls are still proved, and for any seed and calls (60 cases, 5,000 in `sched/sim-nightly`) a call is answered Valid only if its own Printed_Goal is provable, and no revocation is taken. With the signature check switched off by hand the test fails at once. Rows R1.3 and R7.2 switched; R1.7 still lacks `prop_operator.rs`. Open: messages that are not well-formed (the fuzz harness covers the parser), operator commands from the adversary
    - As built (2026-12-16): the adversary now sends every kind of message of the grammar, commands in the operator's name, assignments with another reference limit, and nothing at all; the invariants of `checks.rs` hold on these runs, and every Goal has its answer within the per-goal limit (P1.5.7). Rows R1.3 and R1.7 were in scope already, with their registry entries; `verdict.rs` is a target of mutation testing as a whole, `accept_result` with it
    - **Validates: Requirements 3.4, 3.6, 3.9, 7.6, 30.2**

  - [x] 17.3 Write the simulation determinism test
    - **Property 35: The decision core is pure, deterministic and exercised** (simulation part)
    - Two runs with equal seeds and inputs make identical Scheduler decisions and traces
    - As built (2026-12-16): `tests/sim/determinism.rs`: two runs with one seed, with faults, give the same answers, the same event traces of every component byte for byte, and the same log of the network and the processes (100 cases); another seed gives another run
    - **Validates: Requirements 32.1, 32.2**

  - [x] 17.4 Implement trace validation
    - **Property 10: Implementation traces are behaviors of the specification**
    - `verification/tla/traces/CoordinatorTrace.tla`, merging of per-component traces into the partial order of sequence numbers and send-receive pairs, `ci/jobs/trace-validation.sh`; fails on a run without traces or a record whose action is absent from `actions.toml`
    - Switch row R1.5 to in scope with the switch step (Notes): `verification/tla/traces/` is its last artifact, after `cancel.rs` and `deadline.rs` (17.5) and the dp-shell trace-writer test (1.6); registry entries for `cancel`, `on_cancel`, `record_verdict` and `final_verdicts` (R7.11 criterion 12)
    - As built (2026-12-16): a trace record also names the message that a step received and those that it sent (`docs/formats/event-trace.abnf`), so `verification/tla/traces/validate.py` merges the traces of all components into a partial order by sequence numbers and send-receive pairs, and TLC looks for an order that `Coordinator.tla` allows (`CoordinatorTrace.tla`). `ci/trace-validation` takes the traces that `ci/sim` and `ci/integration-cluster` leave in `target/traces/`; a run without traces, an action that is not in `actions.toml` and a received message that nobody sent fail it, and so must a changed trace. Runs that `Coordinator.tla` does not have (several Sessions, several Jobs of a Race, a local member, certification, a component that breaks the protocol on purpose) have their records checked, and their Coordinator is checked against `Cluster.tla`. On 2026-12-16, of 141 runs (104 simulated, 37 of processes) 57 were behaviours of `Coordinator.tla`, 84 had their records checked, and none failed; the property tests draw new runs each time, so the shares vary
    - Found by it and corrected: (1) with the fallback option `unresolved` the Front_End still ran a call at home when the Cluster had run none of its Jobs (`end_lost_race`); (2) `Coordinator.tla` differed from the machines in places (what a join does, which reports end a Job, the number of Jobs), and TLC passes again on all its configurations. `live_goals` and `live_orphans` are bounded at one Job for each Goal, because larger bounds did not end
    - Known differences from the requirements, unchanged here: with the fallback option `local` a Job that the Cluster reports as failed or without an eligible Worker ends as a local run (as built in 16.4), not as a failed Job of its Race (R2.2 criteria 11 and 14, task 19); a heartbeat can be late by the tick that notices that it is due. Row R1.5 switched; `final_verdicts` is `final_label`
    - **Validates: Requirements 5.10, 5.11, 5.12**

  - [x] 17.5 Build the integration cluster and its cluster tests
    - **Property 11: Process trees end and heartbeats flow within their bounds**
    - Nix-built containers (one Coordinator, at least two Workers) with stub solvers that ignore termination and spawn children; `tests/integration/cluster/` with `cancel.rs`, `deadline.rs`, `calibration.rs`, `faults.rs`, `fallback.rs`, `config.rs`, `operator.rs` (criteria 1 and 3 to 12 of R1.7, including the canonical status report and its text rendering) and the basic submission tests of R1.1 criteria 1, 3, 4 and 7; traces and Sessions kept for `ci/trace-validation` and `ci/replay`
    - Switch row R1.6 to in scope with the switch step (Notes): `faults.rs` is its last artifact, after `tests/sim/faults/` (17.1) and `prop_idempotent.rs`; registry entries for `on_heartbeat_timeout`, `on_failed`, `orphan_cancel`, `drop_session` and the fallback decision (R7.11 criterion 12)
    - As built (2026-12-16): `tests/integration/cluster/` runs the programs as processes with real provers and with a stand-in for Alt-Ergo (`stub.rs`) that ignores every signal that can be ignored and starts processes that do the same; `peer.rs` is a Front_End or Worker that says exactly what a test wants. `cancel.rs` and `deadline.rs`: no process of the tree is left, within 2 s (working values of `<TBD-2>` and `<TBD-45>`); `calibration.rs`: two Calibrations, none, and a solver that ignores its limit; `faults.rs`: a killed Worker, a restarted Coordinator, one that is killed or stopped while a Job runs, under both fallback options; `fallback.rs`, `config.rs`, `operator.rs` and `submission.rs` (R1.1 criteria 1, 3, 4 and 7). Traces are kept for `ci/trace-validation` and three Sessions for `ci/replay`, which now runs after `ci/integration-cluster`
    - Open: the containers. The images of `deps/images.nix` were not started in a test; the tests run the same programs as processes on one machine
    - Found and corrected: (1) the Calibration of a Worker never took effect: why3find was asked with detected prover versions, whose names the offers do not have, and without a reference profile, against which a machine always has the speed 1. `dp-worker run` has `--profile WHY3FIND_JSON` for the reference profile that all Workers share, and a prover without a Calibration is offered with none, so it gets no Job; (2) a Session whose connection was closed or silent did not name the address (R1.1 criterion 5), and connected again without a pause to a server that closes every connection
    - Limit: after a restart of the Coordinator, a Session that is back before the Workers hears that no Worker is eligible and proves at home
    - Row R1.6 switched; `cancel`, `on_failed`, `on_heartbeat_timeout`, `orphan_cancel`, `drop_session`, `fall_back` and `end_lost_race` are public and registered, with their determinism cases
    - **Validates: Requirements 4.5, 5.5, 5.17, 6.14, 6.15, 6.19, 7.12**

  - [x] 17.6 Write the Local_Fast_Pass integration tests
    - **Property 6: Easy goals stay local** (integration part)
    - `tests/integration/fast_pass/`: proved goals never reach the Cluster, budget clamp observed on started processes
    - As built (2026-12-16): `tests/integration/fast_pass/` is part of the suite `cluster`, with a stand-in for the provers that writes down every run. `easy_goals.rs`: a Goal that the first pass proves never reaches a Worker, and one that it does not prove does; `budget.rs`: the time limits on the command lines of the started solvers are those of the budget, also where the project asks for more, and a malformed budget ends the Session; `certify_all.rs`: the first pass under certify-all
    - Limits: why3find has a first pass only with two provers or more and a `fast` time above zero, so with one prover every Goal escalates at once (as noted in 15.1); the budget bounds the reference time limit, and the local limit is that budget scaled by the machine's Calibration
    - **Validates: Requirements 2.1, 2.2, 2.6**

  - [x] 17.7 Write the cluster-off and distributed-versus-local tests
    - **Property 33: Turning a feature on or off never flips a proof against a counter-model** (cluster option part)
    - `tests/integration/cluster/cluster_off.rs` (no connection, every solver local) and `tests/diff/dist_vs_local/` on the CI corpus
    - Switch row R1.1 to in scope with the switch step (Notes): these two are its last artifacts; registry entries for `eligible` and `assign` serving R1.1 (R7.11 criterion 12)
    - As built (2026-12-16): `cluster_off.rs`: without the option every solver runs on this machine and nothing connects to a Coordinator that is up. `tests/diff/dist_vs_local/` proves every file of the CI corpus twice, with and without a Cluster of two Workers, and compares the proof files and the Result_Caches: no Goal may be proved in one run and answered Invalid in the other. On 2026-12-16 the 16 files gave no flip, and the same whole Goals were proved in both runs (534 each); the number of prover proofs differs where why3find splits a Goal in one run and not in the other
    - Limit: the pinned drivers read z3's `sat` as Unknown, so no run of the corpus gave an answer Invalid. That the comparison finds a flip is shown by a seeded one (`a_flip_is_found_wherever_it_is_recorded`)
    - Row R1.1 switched; `assign` is public and registered, with its determinism case
    - **Validates: Requirements 1.2, 1.8**

  - [x] 17.8 Add the distributed canary mode and pipeline canaries
    - **Property 32: Canaries never reach a proof label** (distributed mode)
    - Distributed mode under adversarial Coordinator schedules; pipeline canaries delivered as Results of a test Worker
    - As built (2026-12-16): the mode `cluster-adversary` of `tests/canaries/` puts the adversary of `tests/sim/adversary.rs` in the place of the Coordinator, between the real Front_End, two real Workers and real solvers, for every seed; the harness fails if no proof came from a Worker or if one of six kinds of forgery never happened. With the signature check switched off by hand it fails with proof labels on canaries. The mode `cluster` (an honest Coordinator) existed since 9.2
    - `tests/canaries/pipeline.rs`: for each of the 12 Why3 canaries a Goal that is false, of which the first task of `split_vc` is true. A test Worker runs the pinned solver on that task and signs the Result; it is discarded as `NotOneTask`, also if the hash of the task is taken for that of the Goal, and the same Result with a count of one is a proof. A Session prints every Goal without a Transformation_Pipeline today, so the test calls the Front_End's acceptance itself, not a whole Session
    - Found and corrected: since 17.2 (commit 0041be8) the canary tests did not compile, because `Cluster::adversarial` had gained an argument and `ci/canaries` was not run then
    - **Validates: Requirements 33.4, 33.5, 33.6, 33.7**

  - [x] 17.9 Write the umbrella property test for Property 9
    - **Property 9: Every Escalated_Goal gets a Verdict in bounded time**
    - `property_9_bounded_verdict` in `tests/sim/` over generated fault schedules
    - As built (2026-12-16): `property_9_bounded_verdict` in `tests/sim/sessions.rs` (200 cases): under any fault schedule, with a Coordinator that falls silent or with the adversary, and for per-goal limits of 40 to 400 ms, every call is answered by its limit and one heartbeat period, the final write has exactly one label for each Goal, and no solver is left. With a bound of three quarters of the limit it fails
    - **Validates: Requirements 1.1, 5.9, 6.4**

  - [x] 17.10 Extend the scope-switch self-test to the stage-3 rows
    - Seeded mutations in the self-test of task 2.3 for each row that stage 3 switched (R2.1 in 17.1, R1.6 in 17.5, R1.3 and R1.7 in 17.2, R1.5 in 17.4, R1.1 in 17.7): back to deferred fails `ci/traceability` (R7.11 criterion 12); a deleted artifact fails it (criterion 2); a deleted registry entry of one of the row's decision functions fails `ci/purity` (R7.3 criterion 4); `accept_result` removed from `targets.toml` fails `ci/traceability` (R7.13 criterion 6)
    - As built (2026-12-16): `tools/traceability-check/tests/self_test.rs` sets each of the six rows back to deferred and deletes each of its artifacts; `tools/purity-check/src/lib.rs` deletes each registry entry of a decision function that serves them; `tools/mutants/src/lib.rs` takes the target that holds `accept_result` out of `targets.toml`. Each mutation is found
    - _Requirements: 40.2, 40.12, 32.4, 42.6_
    - _Properties: 37_

- [x] 18. Checkpoint: dp-distribution gate
  - `ci/tlc`, `ci/trace-validation`, `ci/sim`, `ci/integration-cluster`, `ci/kani` (coordinator and calibration harnesses), `ci/diff` (`dist_vs_local/`), `ci/canaries` (distributed mode), `ci/fuzz-smoke` (`result_message/`, `worker_registry/`, `protocol_message/`, `status_report/`) and every earlier job pass; `ci/traceability` is green with R1.1, R1.3, R1.5, R1.6, R1.7 and R2.1 in scope; `sched/apalache-nightly` and `sched/sim-nightly` have acceptable runs
  - Ensure all tests pass, ask the user if questions arise.
  - Run of 2026-12-16, on aarch64-darwin in the development shells, on the tree of commit `d5710ba`: `ci/tlc`, `ci/integration-cluster` (38 tests), `ci/kani` (12 harnesses), `ci/diff` (with `dist_vs_local/`), `ci/canaries` (13 tests, with the distributed and the adversarial mode) and `ci/fuzz-smoke` pass, as do purity, tcb-check, traceability, test, certs, replay, lean (with `DP_REQUIRE_LEAN`), corpus-check, eval-smoke, creusot (444 files) and patches; `ci/lean-partition` and `ci/eval-report` exit with 0 but have no inputs yet. `ci/sim`, `ci/trace-validation` (63 traces), `ci/traceability` (R1.1, R1.3, R1.5, R1.6, R1.7 and R2.1 in scope) and `ci/purity` ran again and pass on the tree with the corrections of `tests/sim/` below; the other jobs were not repeated, because only `tests/sim/` changed. `ci/diff` was run twice: the first run ended with 101 because `DP_REQUIRE_LEAN` was set for it by mistake
  - `sched/apalache-nightly`: passes. Every run of up to 5 steps of `CoordinatorBounded.tla` (1 h 43 min) and 200 random runs of up to 12 steps (8 min; 165 had 12 steps, the others ended before because no step was possible) have no violation
  - `sched/sim-nightly`: passes after three corrections of the tests; no program was changed. Its earlier runs stopped at rare cases that the tests judged wrongly: the bound of a Session left out the wait for a certificate Job whose Result is lost; a report that a Job has ended counted although the Job's Result had come before it; and a message that arrives before the hello of its sender, and again after it, was not counted as processed the second time, which gave false reports of a silent Worker and of a cancellation that nobody asked for. Wide searches with the corrected checks (125000 fault schedules, and more than 180000 Sessions and cases of the adversary) found nothing more, and a Front_End that ignores the reports is still found
  - Not run: `ci/repro-build` and a mutation run (see task 11). Nothing here was run on GitHub, so the two scheduled jobs have no recorded run there

### Stage 4: dp-portfolio

- [x] 19. Implement Solver_Configurations, Portfolios and Races
  - [x] 19.1 Implement the Solver_Configuration file and its validation (C3, C16)
    - Canonical TOML grammar and codec for Solver_Configurations and Portfolios, extending the `dp.toml` grammar and codec of task 3.2; Portfolio chosen by the portfolio option; `validate_config` for unknown prover-version pairs, parse errors, duplicate names, empty Portfolios, unknown names, duplicate entries and splitting transformations; warning when portfolio racing is on without the cluster option
    - As built: `dp.toml` has `[[solver]]` entries (name, prover, seed) and `[portfolio]` (`race`, the names that race on every prover call that goes to the Cluster, and `first_pass`, local or cluster); `validate_config` rejects unknown and duplicate names, an empty Portfolio, a Portfolio without the cluster option or together with the seeds option, and more than 64 members; a member whose prover the project does not have stops the Session before a solver starts. The seeds slice (`DP_PORTFOLIO_SEEDS`) stays. Open: option lists (OQ-N37; a Worker runs only its own command line and the Job's seed), Hard_Goal classification, the canonical TOML codec with its round-trip and fuzz tests
    - Since 2026-12-16 the configuration has its final form, which replaces `portfolio.race`: `[[solver]]` entries (`name`, `prover`, `version`, and the optional `seed`, `options`, `driver`, `pipeline`), `[[portfolios]]` entries (`name`, `solvers`), and `[portfolio] use = "NAME"` (or `DP_PORTFOLIO`), which chooses one. `version` is required. Any layout is read; `ProjectConfig::print` writes the canonical text. `config::validate_solvers` in dp-core (Creusot: it accepts exactly the declarations that P2.1.4 allows) judges every declaration, chosen or not, and `dp-shell/src/solver_config.rs` names every entry at fault. The names of drivers and transformations come from `deps/why3-names.toml`, which `deps/gen-why3-names.sh` generates from the pinned Why3; transformations of plugins are not in it
    - A Portfolio without the cluster option is a warning now, not an error (R2.2 criterion 27). Options, a driver and a pipeline are read and checked, but a Portfolio whose members have them is refused where it would race: carrying them out in a Job is R2.1 criterion 6 (19.7). The hardness rule, the bound on open Jobs and the Race deadline have no option yet, for the same reason
    - _Requirements: 8.1, 8.2, 8.3, 8.4, 8.5, 8.7, 9.15, 9.17, 9.27_
    - _Properties: 5, 34_

  - [x] 19.2 Extend the configuration property and integration tests
    - **Property 5: Invalid configurations and pin mismatches fail closed** (Solver_Configuration part)
    - `prop_config.rs` and `tests/integration/config/` cases for R2.1 criteria 3 to 5 and R2.2 criterion 17; extends `arb_config_text`
    - As built (2026-12-16): generated declarations, sound ones and 14 kinds of unsound ones, against `validate_solvers` and the shell; `crates/dp-frontend/tests/config.rs` and `tests/integration/config/solver_configurations.rs` start `dp` with each kind and find no solver process, an error that names the entry, and unchanged files. The integration test also compares `deps/why3-names.toml` with the installed `why3`
    - **Validates: Requirements 8.3, 8.4, 8.5, 9.17**

  - [x] 19.3 Write round-trip and fuzz tests for the Solver_Configuration codec
    - **Property 34: Exchanged formats parse strictly and print canonically** (configuration codec)
    - `crates/dp-formats/tests/roundtrip.rs` cases and `fuzz/config_parser/` seeds for the configuration file (`ci/fuzz-smoke`, `sched/fuzz-nightly`)
    - As built (2026-12-16): `project_configuration` (what is printed reads as the same configuration, and the canonical text as itself) and `the_canonical_text_of_declarations` in `roundtrip.rs`; the fuzz target makes the same round trip of every text that it can read
    - **Validates: Requirements 8.1, 8.7, 39.4**

  - [x] 19.4 Add the Race actions and invariants to `Coordinator.tla`
    - **Property 7: Races decide by their first proof label** (model part)
    - Race formation, submission in Race order with at most `<TBD-8>` open, Race deadline `<TBD-9>`, Waiting state, stop and continue policies, fallback, per-goal deadline, late Results
    - As built (2026-12-16): a Race is a state and the state of each of its Jobs; the Job number `n` is of the entry `(n - 1) % Members`, as in the built machine. Constants stand for `<TBD-8>` (`MaxOpen`) and `<TBD-9>` (`RaceDeadline`); classification is the choice of the length of the configuration list. Certification is one step that gives a Result its label; its parts come with 21.4. Cancellations are one message per Job, as they are sent
    - Invariants and step properties: `OpenJobBound` (P2.2.3), `LostAwaitsNothing` and `UncheckedNeverWins` (P2.2.5), `RaceDeadlineCancels` (P2.2.7), `LateChangesNothing` (P2.2.8, criterion 23), `ProofWins` (P2.2.15), `FallbackEndsRaces` (P2.2.16), and also `WonIsProved` (P2.2.1), `RaceComposition` (P2.2.10), `StopPolicy` (P2.2.12) and `RaceDeadlineEnds` (criterion 13). P2.2.6 is `RaceEnds`, checked with the clock up to the Race deadline and the end of each certification as its only assumptions, against a Coordinator that sends anything. Six configurations are new: `.race`, `.race_stop`, `.race_restart`, `.race_hostile`, `.live_race`, `.live_members`. Twelve deliberate mistakes in the model are each found
    - `traces/` follows: runs with Races of several members are validated whole; only Races with the Front_End's own machine as a member are left to the check of the records
    - **Validates: Requirements 9.3, 9.6, 9.7, 9.8, 9.10, 9.11, 9.12, 9.13, 9.14, 9.22**

  - [x] 19.5 Implement `race.rs` with Creusot contracts (C4)
    - `classify_hard` with the hardness rule `<TBD-10>`, `form_race`, `next_submissions`, `on_job_end`, `end_race`; contracts for P2.2.1, P2.2.2, P2.2.5, P2.2.8, P2.2.12, P2.2.14, P2.2.15, P2.2.17, P2.2.19
    - As built (2026-12-16): `race.rs` also has `on_certificate`, `on_deadline`, `on_restart` and `verdict`. The contracts cover the nine properties named here, and P2.2.3 and P2.2.7 for submissions. `<TBD-8>`, `<TBD-9>` and `<TBD-10>` are arguments without a value. The Front_End machine does not call it yet: until 19.7 `frontend.rs` decides its Races itself, submits all members at once, and certifies after the Race
    - _Requirements: 9.1, 9.2, 9.3, 9.4, 9.5, 9.6, 9.7, 9.8, 9.9, 9.10, 9.11, 9.12, 9.13, 9.14, 9.16, 9.18, 9.20, 9.22, 9.23, 9.24, 9.25, 9.26_
    - _Properties: 7_

  - [x] 19.6 Write the Race property and fault-simulation tests
    - **Property 7: Races decide by their first proof label**
    - `crates/dp-core/tests/prop_race.rs` with umbrella `property_7_first_proof_label_wins` and the P2.2 tests; Race scenarios in `tests/sim/faults/`
    - As built (2026-12-16): `prop_race.rs` compares `race.rs` with a model of the requirement over generated event sequences. `tests/sim/` runs the Front_End machine as it is today: new scenarios for Races whose Jobs end by a Coordinator restart, a no-eligible-Worker report, a cancelled report and a refused authentic Result, and a check of every simulated run that a Race has one open Job per entry, submits in the order of the list, and replaces a Job only when its connection is lost (P2.2.3, P2.2.10). What the machine does not do before 19.7 (the bound `<TBD-8>`, the Race deadline `<TBD-9>`, classification) is tested on `race.rs` alone
    - Run of 2026-12-16 for 19.1 to 19.6, on aarch64-darwin: `ci/tlc` (21 configurations), `ci/sim`, `ci/trace-validation` (82 behaviours), `ci/integration-cluster` (40 tests), `ci/canaries`, `ci/fuzz-smoke`, `ci/creusot` (532 files), purity, traceability, tcb-check and the tests of the touched crates pass. Apalache found nothing in all runs of 3 steps and 40 random runs of up to 10; the full nightly lengths were not run. A mutation run of the functions of `race.rs` and `config.rs` left three mutants of `race.rs`: two are caught by tests added since, and the third is equivalent
    - **Validates: Requirements 9.1, 9.2, 9.3, 9.4, 9.5, 9.6, 9.7, 9.8, 9.9, 9.10, 9.11, 9.12, 9.13, 9.14, 9.15, 9.16, 9.18, 9.19, 9.20, 9.22, 9.23, 9.24, 9.25, 9.26, 9.27, 6.8**

  - [x] 19.7 Wire Races into the Front_End and `proof.json`
    - Hard_Goal classification at escalation; Race Jobs submitted with the Solver_Configuration exactly as parsed; conflict detection with accepted Invalid Results; late Results; replay fields of R2.3 for the recorded Result
    - As built: the Front_End machine races the Portfolio's members on a prover call (the shell knows what each Job number stands for and gives dp-core the fact that a Result is for its Job's own Solver_Configuration); with `first_pass = "cluster"` the first sequential pass races on the Cluster too. A Result is checked against the Front_End's print for the prover that ran, the driver of that prover reads its answer, and the replay fields and the Invalid entries name it; an Invalid answer and a proof inside one race are a conflict. dp-replay reruns the recorded prover, which may be another than the legacy members name. Tests: `tests/sim/faults.rs` (race won by another prover, conflict inside a race, first pass on the Cluster) and `crates/dp-frontend/tests/cluster.rs` with real provers and replay. Open: the local machine as a member of a race, Result_Cache entries for members with another prover than the call's (not stored), `race.rs` as its own module with the P2.2 contracts, and unmodified why3find's own replay of an entry whose legacy prover is not the winner
    - Since 2026-11-19: with `portfolio.local_member` the call's own prover also runs on the Front_End's machine as one more member of a race, when a local solver slot is free (the machine's `racer`; the session property test and `tests/sim/faults.rs` cover it); runs of every Portfolio member are stored in the Result_Cache under their own run description, a stored proof of any member answers a call, and stored non-proofs answer it only when every member has one; and the final write sets the legacy `prover` member to the prover that won, so unmodified why3find replays the proof with it (`cluster.rs` checks this with the real tools)
    - Since 2026-12-16: `frontend.rs` takes its Race decisions from `race.rs`. A Goal is a Hard_Goal by the rule `<TBD-10>`; a Race has at most `<TBD-8>` open Jobs and ends at `<TBD-9>` (options `portfolio.hard_after_timeouts`, `max_open_jobs`, `race_seconds`; values in tests are working values, not proposals); a member's options, driver and pipeline go to the Worker exactly as parsed, and its Result must name them. A Result after the end of its Race is labelled and logged (`LogEntry::Late`), can add a conflict, and changes no Verdict. `proof.json`, the Result message, the assignment and the Result_Cache entry have the new replay fields, and a field without a value is written as absent
    - Choices to know: there is one Race per prover call, not one per Goal, and its deadline counts from the submission of the call's Jobs. A Race that no Worker ran goes to the local machine under the fallback option. A Race whose deadline passes without a Result is Unresolved, or Failed when all its ended Jobs had none. Certifications still running when why3find finishes are stopped, and no Result is read after that. A member with its own driver is still refused when the configuration is read, because why3find has no way yet to print with it. A certified entry has the Task_Hash of the run's own print, and the certificate's manifest that of the certifying print
    - _Requirements: 8.2, 8.6, 9.1, 9.12, 9.19, 10.1, 10.4, 10.7, 31.7, 31.11_
    - _Properties: 7, 30_

  - [x] 19.8 Extend the `proof.json` and conflict tests for portfolio Sessions
    - **Property 30: proof.json and the Creusot_CLI report labels faithfully** (replay fields and conflicts)
    - `prop_proofjson.rs` replay-field cases; `tests/integration/cluster/race.rs` for conflict entries and the non-zero exit status
    - Switch row R7.2 to in scope with the switch step (Notes): `tests/integration/cluster/race.rs` is its last artifact; `targets.toml` gains `decode_label`, `most_informative`, `classify`; registry entries for `most_informative` and `classify` (R7.11 criterion 12)
    - As built (2026-12-16): `race.rs` checks with the real tools a conflict inside a Race (both Results named, non-zero exit status), an Invalid answer without a proof (no conflict), and a winner recorded and replayed with its whole Solver_Configuration. `prop_proofjson.rs` has the replay fields without a value and conflicts of two Results or more. Nothing was left to switch: R7.2 is in scope since 2026-11-25, the registry has the three functions, and `targets.toml` names the whole files `verdict.rs` and `labels.rs`. R2.2 stays deferred until `eval/scripts/rq2_portfolio/` exists
    - **Validates: Requirements 10.1, 10.4, 10.5, 10.7, 9.19, 31.7, 31.8, 31.12**

  - [x] 19.9 Extend the replay tests to portfolio winners
    - **Property 31: Offline replay confirms exactly what the evidence supports** (portfolio part)
    - `tests/replay/` with Race winners from `ci/integration-cluster` Sessions and absent-marker cases
    - As built (2026-12-16): `ci/replay` reads the Session `race-winner` that the integration suite keeps, and requires winners with a seed, options and a pipeline. The tampered cases have each field that can be absent (not replayable), another option list or Driver (not confirmed), and the certificate of another Goal in an entry that is otherwise its own
    - **Validates: Requirements 10.8, 35.2, 35.5, 35.7**

  - [x] 19.10 Add the portfolio canary mode
    - **Property 32: Canaries never reach a proof label** (portfolio mode)
    - As built (2026-12-16): the mode existed already; its Races now have members with options and pipelines at solver seed 1, and at most one open Job of a Race at solver seed 2
    - **Validates: Requirements 33.5, 33.6**

  - [x] 19.11 Extend the scope-switch self-test to the stage-4 row
    - Seeded mutations in the self-test of task 2.3 for R7.2 (switched in 19.8): back to deferred fails `ci/traceability` (R7.11 criterion 12); a deleted artifact fails it (criterion 2); a deleted registry entry of `most_informative` or `classify` fails `ci/purity` (R7.3 criterion 4); `decode_label` removed from `targets.toml` fails `ci/traceability` (R7.13 criterion 6)
    - As built (2026-12-16): `tools/traceability-check/tests/self_test.rs`, which calls `purity-check` and `mutants-gate` for the last two
    - Runs of 2026-12-16 and 2026-12-17 for 19.7 to 19.11, on aarch64-darwin: `ci/creusot` (572 files), `ci/sim`, `ci/trace-validation` (86 behaviours; 94 runs outside the specification had their records checked), `ci/integration-cluster` (43 tests), `ci/replay`, `ci/canaries`, `ci/fuzz-smoke`, `ci/diff`, `ci/purity` and the tests of the touched crates pass. (Correction of 2026-12-17: not those of dp-frontend. Two of its tests, `an_entry_under_another_key_is_a_miss` and `a_proof_and_an_invalid_answer_for_one_goal_are_a_conflict`, expected the output from before 19.7 and failed; they were repaired with task 21.) Not run: `ci/tlc` and Apalache (`Coordinator.tla` is unchanged), Kani, the mutation run
    - Open: the test `cluster_off::without_the_option_every_solver_runs_here` is not stable. It passes in the last run of the suite, and failed in 2 of 6 runs on its own without added load: under the fallback `unresolved` the Goal `Slow` was proved, where the test expects the timeout of the first pass. Whether the test or the Front_End is at fault is not known. `easy_goals::no_worker_sees_a_goal_that_the_first_pass_proves` fails on a heavily loaded machine, with the code of 19.6 as well
    - Open: `Coordinator.tla` takes it that an assignment sent again to a Worker that runs the Job arrives during the run. When it arrives later the Worker runs the Job once more, whose Result nobody waits for. `validate.py` names such a run as outside the specification (found by a random run; the validator of 19.6 rejects it too). Since 2026-12-17 it also names two forms that random runs found then: a run that a cancellation stopped before the assignment arrived, and an assignment sent again while the Result of the run was under way
    - _Requirements: 40.2, 40.12, 32.4, 42.6_
    - _Properties: 37_

- [x] 20. Checkpoint: dp-portfolio gate
  - `ci/creusot` (`race.rs`), `ci/tlc` (Race invariants), `prop_race.rs`, `prop_config.rs`, `ci/replay`, `ci/canaries` (portfolio mode) and every earlier job pass; `ci/traceability` is green with R7.2 in scope (R2.1 and R2.3 switched earlier, in 17.1 and 9.5)
  - Ensure all tests pass, ask the user if questions arise.
  - Run of 2026-12-20 and 2026-12-21, on aarch64-darwin, after task 21 and so on its tree: every gating job passes. `ci/creusot` (651 files, `race.rs` among them), `ci/tlc` (22 configurations, 53 minutes), `ci/lean`, `ci/kani` (12 harnesses), `ci/test` (92 test programs, with `prop_race.rs` and the configuration properties), `ci/sim`, `ci/trace-validation` (133 simulated runs: 61 behaviours of `Coordinator.tla`, 72 with their records checked; 51 runs of the real programs: 19 and 32; the 64 Coordinator traces against `Cluster.tla`; none failed), `ci/integration-cluster` (43 tests), `ci/replay`, `ci/canaries` (13 tests, all modes), `ci/certs`, `ci/diff`, `ci/fuzz-smoke`, `ci/purity`, `ci/tcb-check`, `ci/traceability` (R7.2 in scope), `ci/patches`, `ci/corpus-check`, `ci/eval-smoke`, `ci/lean-partition`, `ci/eval-report`
  - Run again after a change, each time passing: the jobs that build on dp-core after the fix of `stop_own_certificate` (task 21.4), and `ci/tlc` after its invariants were made stronger. `ci/traceability` and `ci/test` failed once each on a table that was not regenerated after the new mutation target, which is no defect of the code
  - `ci/canaries` failed in three runs before it passed twice, never on a canary: once no proof came from a Worker in portfolio mode (24 late Results), once why3find closed its pipe in a replay, once 4 of 10 witnesses were proved in cluster mode. The load of the machine was 30 to 47 in those runs and about 11 in the passing ones, and other sessions on it stop why3find processes. The job is sensitive to load: a witness that is not proved in time fails it. Its test now prints the output of the Session when witnesses are missing
  - Not run: Apalache, `ci/repro-build`, the full mutation run (only `certification.rs`, see 21.4), anything on GitHub

### Stage 5: dp-certificates

- [x] 21. Implement the certification decisions and their metatheory
  - [x] 21.1 Implement `label_from_checker_output` and `certification.rs` with Creusot contracts (C4, C11)
    - `labels.rs` `label_from_checker_output` (certified exactly for accept with every binding check passing and storage complete by the deadline); `certification.rs` `needs_cert`, `import_closure`, `oblig`, `extended_problem`, `lemma_problem`, `cert_start`, `deadlines` (proof and certification deadlines from `<TBD-14>` and `<TBD-15>`), `leaf_select`; `label` routes Results that need certification through them
    - As built: `label_from_checker_output` in `verdict.rs` with its Creusot contract (certified exactly when a certificate was produced, the checker and its signature files are the pinned ones, the reference was the Front_End's own print as one task, the checker accepted, no step is taken on trust, and the store entry is complete), and the Front_End machine's certification: a call whose outcome is a reported proof without a proof label waits in `Certifying` for the `Certificate` input, which is the only source of the label certified. Open: `certification.rs` with deadlines, local re-derivation, composition
    - Since 2026-12-17: `certification.rs` has the functions named here, and also `lemma_problem`, `leaves_start`, `may_certify` and `missed`; the contracts cover P5.1.4 to P5.1.9 and P5.1.11 (P5.1.2 in `label`). `label_from_checker_output` is in `verdict.rs` and takes the time of the outcome and the deadline. The Front_End machine has the two deadlines: the shell reports the proofs (`Input::Proof`), the machine says when the checker may start (`Effect::Check`), and a `Tick` after a deadline ends the certification as unchecked (`LogEntry::Uncertified`), stops its runs and cancels its Job. `<TBD-14>` and `<TBD-15>` are the options `certification.proof_deadline_seconds` and `label_deadline_seconds`; without them there is no deadline. The second needs the first
    - Correction of the label rule: an accepted certificate that could not be stored gave checked-incomplete; R5.3 criterion 18 and R5.4 criterion 6 say unchecked, and it is now. An accepted certificate with Trust_Steps is stored like every accepted one (R5.4 criterion 1) and gives checked-incomplete
    - Choices to know: one certification serves all Results of a Goal that wait for it, and a Result that joins it gets its deadlines, which are not later than its own. A deadline is noticed at the next tick of the Session, at most 200 ms later. The import closure, `oblig`, the extended and Lemma problems and `leaf_select` have no caller yet: Sessions have no imports and no Partitions before stages 6 and 7
    - _Requirements: 21.1, 21.3, 21.4, 21.5, 21.6, 21.7, 21.8, 21.9, 23.4, 23.5, 23.6, 23.11, 23.17, 23.18_
    - _Properties: 1, 17, 23, 27_

  - [x] 21.2 Write the certification-deadline property tests
    - **Property 23: Missing, late or unstored certification gives unchecked**
    - `crates/dp-core/tests/prop_certification.rs` with umbrella `property_23_missing_late_unstored_unchecked`
    - As built (2026-12-17): generated Sessions of the Front_End machine with proofs and checks that are missing, late, not accepted or not stored, against a model of the requirement; single cases for each deadline and for a Result that is accepted too late. P5.1.3 and P5.1.10 with a slow producer and a slow checker in `tests/sim/faults/`, and a missed certification deadline with the real cvc5 and Ethos in `crates/dp-frontend/tests/local_session.rs`
    - **Validates: Requirements 21.4, 21.5, 21.6, 21.7, 21.9, 9.26**

  - [x] 21.3 Write the local re-derivation property tests
    - **Property 17: Certification inputs are re-derived locally** (certification.rs part)
    - In `prop_certification.rs`: extended and Lemma problems built only from `print_local(B)`, the recorded tree, imported texts and recomputed instances; `oblig` is the used-Lemma closure of matched imports
    - As built (2026-12-17): `property_17_problems_from_local_data`, against reference functions written from the definitions of R5.1
    - **Validates: Requirements 21.1, 21.2, 21.3**

  - [x] 21.4 Add certification deadlines and `CertifiedHasStoredEntry` to `Coordinator.tla`
    - **Property 23: Missing, late or unstored certification gives unchecked** (model part)
    - Abstract certification outcomes and deadlines; `CertifiedHasStoredEntry` also serves Properties 27 and 28
    - As built (2026-12-17): a certification is producing, checking, accepted or stored, with a clock of its own and the constants `ProofDeadline` and `CertDeadline`. New invariants: `CertifiedHasStoredEntry` (P5.4.4), `CertificationInTime` (P5.1.3, P5.1.10) and `RaceBound` (the bound of a Race that P2.2.6 takes from P5.1.3). `RaceEnds` no longer assumes that a certification ends: the clock ends it. New configuration `Coordinator.certificates.cfg` (two Jobs of one Race, a Coordinator that sends anything). Since 2026-12-20 the invariant `CertificationInTime` compares the clock with the deadlines themselves and not through `Overdue`, and `UncheckedNeverWins` asks that a certification only moves forward (`CertOrder`): of four deliberate mistakes in the model (a certified label without a store entry, a deadline that is never noticed, a late step, a step back) the first form of the invariants found two, and the present one finds each. The mutation run of `certification.rs` (2026-12-21, 166 mutants) is a new target of `tools/mutants/targets.toml`: its first baseline failed on a case of `property_23` that a random run had not met before, a defect of the machine and not of the test: a call that is kept for a later outcome kept the certification of its own run after that run was stopped, and its label could come from it. `stop_own_certificate` in `frontend.rs` now takes the certification from the call (seed kept in `tests/proptest-regressions/property_23.txt`). After the fix: 86 mutants caught by a test and 12 by the time limit (loops that do not advance), 33 do not compile, 31 are of logic functions, and 4 survive that are equivalent (a comparison at equality in `cert_start`, `leaves_start` twice, `later`); they are in `exclusions.toml`, and Creusot proves each against the unchanged contract (`tools/mutants/equivalence.sh`)
    - Open: `traces/validate.py` still leaves runs with certification to the check of their records
    - **Validates: Requirements 21.6, 21.7, 23.17, 24.4**

  - [x] 21.5 Prove `compose_sound` and state `certifiable` in Lean
    - **Property 24: Composed certificates follow the plan and derive false from B's Assertions** (metatheory part)
    - `proofs/lean/DP/Proof.lean`, `Compose.lean` (`compose_sound`, P5.2.1), `Certifiable.lean` stating `certifiable` (P7.1.8) with `compose_sound` and its sharing premises as hypotheses until tasks 26.1, 31.1 and 33.1 discharge them
    - As built (2026-12-17): `Proof.lean` has natural-deduction proofs over the model's terms with instantiation by ground terms, and `Proof.sound`. `compose` discharges each supplied formula by a scope; `compose_sound` gives a derivation of false from the Assertions alone, and that they have no model. `certifiable` takes the admission and hint theorems as hypotheses, and `pass_sound` shows a pass that meets them, so they do not contradict each other. `ci/lean` audits the axioms of the three. The model's `checkLabel` has the deadline and the storage rule of 21.1
    - Finding about P7.1.8: its text asks the Dependency_Set claim only of the Lemmas in `oblig(r)` and concludes for every element of the extended problem. A Lemma outside `oblig(r)` whose claim is false breaks that. `certifiable` is therefore stated for a list of imports whose claims all hold. Whether the text of P7.1.8 changes is open
    - Runs of 2026-12-17 to 2026-12-21 for task 21, on aarch64-darwin, the last of each on the tree as committed: `ci/creusot` (651 files), `ci/lean` (axioms: `propext`, `Classical.choice`, `Quot.sound`), `ci/tlc` (22 configurations; `Coordinator.certificates` has 1,809,530 distinct states), `ci/kani` (12 harnesses), `ci/test` (92 test programs), `ci/sim`, `ci/trace-validation`, `ci/integration-cluster`, `ci/certs`, `ci/replay`, `ci/diff`, `ci/fuzz-smoke`, `ci/canaries`, `ci/purity`, `ci/tcb-check`, `ci/traceability` pass. Not run: Apalache (`CoordinatorBounded.tla` has the new constants and invariants, and `CertOrder` has no type annotation for it yet), the mutation run of the other targets and crates, `ci/repro-build`
    - **Validates: Requirements 22.1, 22.6, 30.3**

- [x] 22. Implement certificate composition and the supported fragment
  - [x] 22.1 Implement `fragment.rs` with Creusot contracts (C12)
    - `fragment_ok`: exactly the allow-lists of R5.2 with rule names from the Lock_File-pinned CPC signature or Alethe rule list; everything else banned, including `declare-rule`, `program`, `declare-oracle-fun`, `include`, `reference`, `reset`, `exit`, `set-option`, `define` (AS-36: if cvc5 needs `define`, the affected Results stay unchecked)
    - As built (2026-11-26, out of the plan's order, because of a fault that the registry check of 2.6 led to): R5.3 is in scope and names `fragment_ok`, which did not exist. Without it nothing read a certificate before the checker ran it, and the pinned Ethos runs a proof file as a script: it says `correct` to the two lines `(declare-rule dp_bad () :conclusion false)` and `(step @p1 false :rule dp_bad)` for a satisfiable reference. A registered Worker that produces certificates, or whoever can write the Certificate_Store, could have had any Goal labelled certified; the replay tool ran the same check. `extract_proof` dropped lines that start with `(declare-`, which did not cover a command behind another on its line, `program`, `define` or a stored proof. Now `crates/dp-core/src/fragment.rs` has `fragment_ok` with its Creusot contract (every command is `assume`, `assume-push`, or a `step` or `step-pop` whose rule is pinned), registered as a decision function and a mutation target; `crates/dp-cert/src/fragment.rs` reads a proof strictly (commands only at the top level, no comment, one `:rule` per step) and reads the rules from the `declare-rule` commands of the pinned signature files; and the Front_End (`cert_check`), `Checker::check` and the replay tool refuse a certificate outside the fragment before the checker starts, with the reason banned command. Proofs of the pinned cvc5 with the project's options are inside the fragment (AS-36 holds for the certificates of the test suites). Open: the fact is not an input of `label_from_checker_output` (P5.3.1 states it there; the shell gives a refused certificate no checker run at all); Alethe; the Lean model does not have the fragment
    - Since 2026-12-21: both formats. `fragment_ok(format, commands)`: for CPC `assume`, `assume-push`, and `step` and `step-pop` with a pinned rule; for Alethe `assume`, `anchor`, and `step` with a pinned rule; a command of the other format is banned (`anchor` in a CPC proof, `assume-push` and `step-pop` in an Alethe proof). The reader of dp-cert has `in_fragment_of(format, proof, rules)`. Creusot proves the contract. Left to their own tasks: the fragment fact as an input of `label_from_checker_output` (R5.3, task 23); the Alethe rule list is not in the Lock_File, because Carcara is not pinned, so no Alethe proof has a pinned rule yet outside tests; the Lean model has no fragment (it models what a checked certificate proves, not what is read)
    - _Requirements: 22.15, 22.16, 23.15, 23.19_
    - _Properties: 25_

  - [x] 22.2 Write the fragment property tests
    - **Property 25: Certificates stay inside the supported fragment**
    - `crates/dp-core/tests/prop_fragment.rs`; fills `arb_proof_skeleton`
    - As built (2026-11-26): `crates/dp-core/tests/prop_fragment.rs` (the check holds exactly when every command is allowed; one banned command anywhere fails the list), unit tests of the reader in `crates/dp-cert/src/fragment.rs` (17 banned commands in three places each, malformed texts, the rule that the checker reads), and `tests/certs/tamper/` with the real tools (the forged proof alone is accepted by the pinned checker, and with the screen it is not; the honest proof is in the fragment). Open: `arb_proof_skeleton`
    - Since 2026-12-21: `crates/dp-testkit/src/gen/proofs.rs` has `arb_format`, `arb_command` and `arb_proof_skeleton`; `prop_fragment.rs` is over both formats (the check holds exactly when every command is allowed in the format of the proof; a command of the other format fails it), and the reader's unit tests have `each_format_has_its_own_commands`
    - **Validates: Requirements 22.15, 22.16, 23.15, 23.19**

  - [x] 22.3 Implement the dp-cert proof parsers, skeletons and certificate printer (C12)
    - CPC and Alethe parsers with size limits into skeletons with canonical assumption keys; printer of Composed_Certificates (Lemma sub-proofs as `assume-push` of ¬L with namespaced steps, scope step and contradiction or double-negation step; Alethe `anchor` subproofs; target proof with references to justifications); container recording `print_local(B)` and its Task_Hash; `fuzz/cpc_proof/`, `fuzz/alethe_proof/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`)
    - The printed certificate declares no symbol of `print_local(B)`; Ethos rejects every assumption of a proof that declares them again
    - As built (2026-12-21): `crates/dp-cert/src/proof.rs` (terms kept as written, depth limit 512, size limit before reading, errors with format and byte offset; `CpcProof` and `AletheProof` with `parse`, `print`, `well_formed` and `assumed`; `skeleton`, which gives dp-core the commands and the numbers of the open assumptions, a formula's number being that of its canonical key) and `crates/dp-cert/src/compose.rs` (`compose` prints a plan; `Composed` is the container with the local print byte for byte, its Task_Hash, and the proof, and it refuses a wrong hash and a proof that is not its own canonical print). A CPC Lemma sub-proof is `assume-push` of ¬L, the Lemma proof with its names under `@l<id>.`, `step-pop` with `scope`, `process_scope` with the argument `false`, and `not_not_elim`, which concludes L under the name `@l<id>`; the Assertions are assumed once at the top (`@a<k>`), and the target proof stands last under `@t.`. An instance of a hint is one `instantiate` step from its Assertion. Fuzz targets `fuzz/cpc_proof/`, `fuzz/alethe_proof/` and, beyond the task's list, `fuzz/composed_certificate/`
    - With the real tools (`tests/certs/compose/`, in `ci/certs`): the pinned Ethos accepts the certificate that is composed from two proofs of the pinned cvc5 for the Goal without the Lemma, and does not accept the target proof alone, the certificate for the Goal without the Assertion that the Lemma rests on, a certificate forged for a Lemma that does not follow, or an instance at other terms or with a stronger conclusion; a Lemma whose refutation does not use ¬L is closed and accepted (criterion 20). This is AS-23 confirmed for CPC in these cases, not in general
    - Choices and limits: matching makes equal only cvc5's form of bound variables (`@var`, `@list`) and quoted simple symbols; any other difference of print is a mismatch, so a Result stays unchecked and nothing is accepted wrongly. A proof with a comment is not read. The printer refuses a plan with a Partition_Assumption source until task 29.2. The Alethe reader and printer (`anchor` sub-proofs) are written and tested for their shape only: no checker has read their output, Carcara not being pinned. The checker-ready form of an instantiation with more than one term or with patterns is task 32.4
    - _Requirements: 22.8, 22.9, 22.13, 22.15, 22.20, 39.1, 39.4, 39.5_
    - _Properties: 24, 34_

  - [x] 22.4 Write round-trip tests for the proof codecs
    - **Property 34: Exchanged formats parse strictly and print canonically** (proof codecs)
    - `crates/dp-cert/tests/roundtrip.rs` for CPC proofs, Alethe proofs and Composed_Certificates; their registry entries in `docs/formats/index.toml`
    - As built (2026-12-21): `roundtrip.rs` (print then parse is the identity, parse then print is the canonical text, respaced texts are read as the same proof and are not canonical, an inserted byte is refused or gives another proof, the size limit is checked first, a proof as cvc5 prints it is read); grammars `docs/formats/cpc-proof.abnf`, `alethe-proof.abnf` and `composed-certificate.abnf`; three registry entries with limits in `crates/dp-formats/src/limits.rs` (working values: proofs 2^28 bytes, a Composed_Certificate 2^29)
    - **Validates: Requirements 39.1, 39.2, 39.4, 39.5, 39.7, 22.13**

  - [x] 22.5 Implement `compose_plan.rs` with Creusot contracts and its Lean reference
    - Steps 1 to 6 and 8 of C12 with the named abort reasons (step 7 is added by task 29.2); Lean reference `compose_plan` added to `dp-lean-ref`
    - As built (2026-12-21): `crates/dp-core/src/compose_plan.rs`, registered as a decision function and a mutation target. Creusot proves: a plan is given only if every proof was read, is in the fragment and has the target's format, every target assumption has a source that R5.2 allows, the justifications are exactly the certification obligation, each once, each behind what it uses, each Lemma proof's assumptions have allowed sources, and the deadline has not come; and each reason is given only with its witness. The order: of the elements whose used Lemmas stand, the first in the import list, then the least identifier. `certification.rs`: `Element` has the names of its formula, and `oblig` guarantees that every member has a text. Lean: `proofs/lean/DP/Ref/ComposePlan.lean`, an executable reference with the request `compose-plan` of `dp-lean-ref`; it is a second implementation to compare with, and no theorem is proved about it (`compose_sound` is about the model's composition)
    - Readings that the texts left open: two more reasons than the named ones, so that the function is total: missing import (an import without a text) and missing proof (a Lemma of the obligation without a proof). Provenance mismatch is given when a Lemma proof assumes a formula of the Session that its Dependency_Set and used list do not name, lemma mismatch when it assumes a formula that the Session does not have; read to the letter, the design's step 5 would leave provenance mismatch without a case. A name in a Dependency_Set must be declared by the local print, also that of a Partition_Assumption (task 29.2 decides whether that stays)
    - Mutation run of `compose_plan.rs` and `fragment.rs` on 2026-12-21: not finished. It was stopped twice, the second time because four mutants at a time used too much memory on this machine. Of 181 mutants 142 were judged: 94 caught by a failing test, 13 by the time limit (loops that do not advance), 12 do not compile, 22 missed in logic functions, which exist for the proofs only and are no targets, and one missed in a function that runs: `replace < with <= in pick` (line 436), which assigns the identifier and rank that are already held, so no input can show it. It has no exclusion yet, because the artifact (Creusot's proof of the mutant) was not made; until it has one, the weekly gate fails on it. 39 mutants, in the functions after `lemma_sources` and in `fragment.rs`, were not judged
    - _Requirements: 22.1, 22.4, 22.5, 22.6, 22.7, 22.13, 22.14, 22.16, 22.17, 22.18, 22.19, 12.8, 12.9_
    - _Properties: 24_

  - [x] 22.6 Write the composition property and differential tests
    - **Property 24: Composed certificates follow the plan and derive false from B's Assertions**
    - `crates/dp-cert/tests/prop_compose.rs` with umbrella `property_24_composed_certificates`; `tests/diff/compose_lean_vs_rust/`
    - As built (2026-12-21): the generator `arb_composition` (`dp-testkit`) makes obligations with every fault; `dp_testkit::compose_spec` restates R5.2 without the function. `crates/dp-core/tests/prop_compose_plan.rs` compares `compose_plan` with it (same reason, or the required order and only allowed sources), with plans, reasons and orders by hand; `prop_compose.rs` does the same and reads the printed certificate as a checker would (what it assumes, the order, how each sub-proof is closed, no reference to a later name, no declaration), checks the container (P5.2.5) and that no plan means unchecked (P5.2.6). `tests/diff/compose_lean_vs_rust/` (in `ci/lean`): 20,000 generated and 7 hand-made problems, equal answers, every reason at least 20 times
    - Row R5.2 stays deferred: its artifact `prop_partition.rs` does not exist, and the switch is task 29.3
    - Runs of 2026-12-21, on aarch64-darwin: `ci/creusot` (703 files), `ci/lean` (with both differential tests), `ci/test`, `ci/certs`, `ci/diff`, `ci/replay`, `ci/fuzz-smoke` (18 targets), `ci/purity`, `ci/tcb-check`, `ci/traceability` pass. `ci/test` passed on its third run: the first two stopped at checks that wanted regenerated files (the Lock_File's hash of `Cargo.lock`, which has two new dependency lines, and the traceability table). `ci/diff` failed once in `legacy_compat` while another program loaded the machine, and that test passed when run again. Not run, as untouched: `ci/tlc`, `ci/kani`, `ci/sim`, `ci/trace-validation`, `ci/integration-cluster`, `ci/canaries`, the mutation run of the other targets and crates, `ci/repro-build`
    - **Validates: Requirements 22.1, 22.4, 22.5, 22.6, 22.7, 22.8, 22.9, 22.13, 22.14, 22.16, 22.17, 22.18, 22.19, 22.20**

- [ ] 23. Implement checking, storage and certify-all, and wire certification end to end
  - [-] 23.1 Implement the Certificate_Checker driver `crates/dp-cert/src/check.rs` (A3, C13)
    - Ethos and Carcara command lines with the `docs/tcb.toml` option lists; binding facts (binary hash just before start, option list, signature-file hashes, recorded input Task_Hash against `print_local(B)`, independent assumption check, `fragment_ok`, Alethe hole check while the Carcara part of AS-6 is To check); banned options never passed; process group killed at the certification deadline; output classifier from the fixed table; logged checker identity
    - Codecs, round-trip cases, fuzz targets (`ci/fuzz-smoke`, `sched/fuzz-nightly`) and registry entries for the checker entries of `docs/tcb.toml` and the checker-output record that the Certificate_Store keeps
    - Switch row R7.5 to in scope with the switch step (Notes): `check.rs` is its last artifact, after `cache_on_off/` (9.6); `targets.toml` gains `encode_key`; registry entries for `encode_key`, `lookup_ok`, `validate_entry` (R7.11 criterion 12)
    - Ethos outcome from the exit status and standard output only; warnings on standard error (for example for `:pattern`) are not part of it
    - As built: `crates/dp-cert/src/lib.rs`: cvc5 proves the Goal again with a CPC proof (`--no-proof-allow-trust`, `--dag-thresh=0`), the declarations are dropped, and Ethos checks the proof with the Front_End's print as `--reference` and `--require-proof-of-false`; accepted only on exit status 0 and the answer `correct`. The checker and the hash of its signature files are in the Lock_File (`deps/gen-lock.sh`, kinds checker and checker-signature). Open: Alethe and Carcara, the assumption check as a separate step, time limits from the configuration
    - Since 2026-12-21: the binding checks are whole for CPC. `label_from_checker_output` has every input of R5.3 criterion 11: `CheckFacts` gained the option list (criterion 13), the assumption check (9), the fragment (19) and the Alethe hole (15), and the label is certified or checked-incomplete only if all of them hold; Creusot proves the contract (703 files), and the Lean model (`CheckFacts`, `CheckEvent`, `labelFromChecker`) has the same four facts, with `certified_sound` and the other theorems proved as before. In `check.rs`: `options_listed` (the arguments of a run are the TCB_Document's list in its order, and none is banned), `no_hole`, `assumptions_asserted`, and `Checker::check_all`, which makes every check and the run and returns the record of the run; `Checker::check`, the Front_End and dp-replay use the same functions. The binary is hashed as it is about to run
    - The independent assumption check is `crates/dp-cert/src/reference.rs`: the Assertions of a print are read by this program (comments dropped, `let` and defined functions expanded, patterns and names of annotated terms dropped, which is how cvc5 writes them in a proof) and compared with the `assume` commands of the certificate. An Assertion that is not understood (a `match`, a recursive definition, a binder that would capture a name) matches nothing, so the check can refuse a good certificate and cannot accept by guessing; a certificate that fails is not given to the checker, and the reason assumption mismatch is logged. The certification tests with real cvc5 and Ethos pass with it, a Goal over an algebraic type among them. Of 112 corpus prints only two could be tried (the corpus was printed for another driver, which the pinned cvc5 does not parse); both have a `match`, which the certifying pipeline removes
    - The checker-output record (`CheckRecord`: checker name, version, binary hash, option list, hash of the signature files, exit status, output, outcome) is logged with the elapsed time for every checker run (criterion 12) and is the file `check` of the Certificate_Store entry (R5.4 criterion 1); the manifest names it by its hash, so entries of earlier builds do not load and are produced again. Registered formats, no longer pending: `checker-output` (`docs/formats/checker-output.abnf`, round trip in `crates/dp-cert/tests/roundtrip.rs`, fuzzed in `fuzz/checker_output/`) and `tcb-checker-entries` (`tcb::print`, `docs/formats/tcb-checker-entries.abnf`, `crates/dp-formats/tests/prop_tcb.rs`, `fuzz/tcb_checkers/`); both limits are working values (2^20 bytes)
    - Row R7.5 was switched on 2026-11-26; `cache_key.rs` is a mutation target as a file, so `encode_key` is one, and `encode_key`, `lookup_ok` and `validate_entry` are in the purity registry
    - Open, and the reason this subtask is not closed: the Carcara command line. Carcara is pinned (Lock_File, default development shell) but has no checker entry in `docs/tcb.toml`, no rows in the checker-output table, no pinned Alethe rule list, and is not in the `ci` shell. Tried by hand on 2026-12-21: for `x > y` and `y > x` the pinned cvc5 writes an Alethe proof with `hole` steps (untranslated rewrites), and the pinned Carcara answers `holey` with exit status 0; under criterion 15 such a Result is unchecked. The entry's form also needs a decision: `tcb.rs` requires `--reference=<input>` of every entry, and Carcara takes the problem as an argument. This belongs with the Alethe producer of 23.16 and the Carcara tests of 23.11. Also open: the checker is killed with its process group at the certification deadline by the Session (as every run is), which 23.11 tests with real tools
    - _Requirements: 23.1, 23.2, 23.3, 23.6, 23.7, 23.8, 23.9, 23.10, 23.12, 23.13, 23.14, 23.15, 23.16, 23.19, 36.4, 37.3, 37.4, 39.7_
    - _Properties: 27, 34_

  - [x] 23.2 Write the checker-outcome tests
    - **Property 27: Checker outcomes map to labels by one exact rule**
    - `prop_verdict.rs` checker-tuple cases with umbrella `property_27_checker_outcome_rule`; `fuzz/checker_output/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`) with the registry entry of the Certificate_Checker output format; `tests/certs/tamper/` (other input, option list, signature file); table and option agreement with `docs/tcb.toml`; `label_lean_vs_rust/` extended to checker tuples; fills `arb_checker_tuple`
    - Switch row R5.3 to in scope with the switch step (Notes): `tests/certs/tamper/` and `fuzz/checker_output/` are its last artifacts, after `check.rs` (23.1) and `tests/integration/certs/` (23.4); `targets.toml` gains `label_from_checker_output`, `fragment_ok`, `label`; registry entries for these three (R7.11 criterion 12)
    - As built: the checker cases of `prop_verdict.rs` and `fuzz/checker_output/` (2026-11-25), and since 2026-11-26 `crates/dp-cert/src/check.rs` (the checker's command line, what counts as its acceptance, trusted steps, and the checker itself, moved out of `lib.rs`) and `tests/certs/tamper/` with real cvc5 and Ethos: a proof is accepted for its own reference and for one with more assertions, and not for a reference with a missing, weaker, other or renamed assertion, nor for a satisfiable one; a proof that is empty, cut, reduced to its last step, has a step under another rule or an assumption that the reference lacks is not accepted. Row R5.3 switched
    - Since 2026-12-21: `property_27_checker_outcome_rule` in `prop_verdict.rs` (P5.3.1 over the tuples of `arb_checker_tuple`, which has the eleven facts, and any two times: the label of the rule; each fact failing alone and in a generated tuple; the deadline as the last instant in time), and every combination of the twelve inputs in `certified_needs_every_fact_of_the_check`. `tests/certs/tamper/` has the three cases that were missing, with the real tools: a certificate of another input (another print, Driver or pipeline has another Task_Hash; for the other print the assumption check and the checker both fail), a run with another option list (without `--reference` the pinned Ethos accepts a proof file for a Goal that lacks an assertion, without `--require-proof-of-false` it accepts a proof of nothing, and `options_listed` refuses these and five other lists), and a changed signature file (with one rule added to a copy of the signature files, a forged proof of false for a satisfiable Goal passes every check, and only the hash of the files differs). `label_lean_vs_rust/` compares all 4096 checker tuples. Table and option agreement: `tools/tcb-check` and `prop_tcb.rs`
    - **Validates: Requirements 23.1, 23.2, 23.3, 23.4, 23.5, 23.6, 23.7, 23.8, 23.9, 23.11, 23.12, 23.13, 23.14, 23.16, 23.17, 23.18, 37.3, 37.4**

  - [x] 23.3 Implement the Certificate_Store `crates/dp-cert/src/store.rs` (C14)
    - `.dp-certs/<content hash>/` written through a temporary directory with synced files and manifest, rename as the complete event, existing entries kept, storage failure reported; `proof.json` written only after the rename
    - Manifest codec with its grammar, round-trip cases in `crates/dp-formats/tests/roundtrip.rs`, `fuzz/cert_manifest/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`) and its registry entry
    - As built: `.dp-certs/<content hash>/` with the print, the proof and a canonical manifest; written and synced in a temporary directory, then renamed; an existing entry is kept; `load` checks the manifest against the content hash and the files against the manifest (unit tests in `dp-cert`)
    - _Requirements: 24.1, 24.2, 24.3, 24.4, 24.5, 24.6, 24.7, 39.7_
    - _Properties: 28, 34_

  - [x] 23.4 Write the Certificate_Store property and fault tests
    - **Property 28: The Certificate_Store is content-addressed and crash-safe**
    - `crates/dp-cert/tests/prop_store.rs` with umbrella `property_28_store_crash_safe`; `tests/integration/certs/store_faults.rs` with crash points
    - Switch rows R5.4, R7.7 and R7.8 to in scope with the switch step (Notes): `store_faults.rs` creates `tests/integration/certs/`, the last artifact of R7.7 and R7.8 and, with `prop_store.rs`, of R5.4 (R7.11 criterion 12)
    - As built (2026-11-26): `crates/dp-cert/tests/prop_store.rs` (an entry is read back and storing again changes nothing; entries that differ in any field have different names; any changed byte, a missing file and an entry under another name do not load; what an interrupted writer left is no entry) and `tests/integration/certs/store_faults.rs` with real tools (a store that cannot be written certifies nothing: the Goal is unchecked, until 2026-12-17 checked-incomplete, and names no certificate; a temporary directory and an entry with a missing file are not used, and the certificate is produced again). Finding: the shell did not record the outcome of a certificate that gave no proof label, so such a Goal was reported as unchecked where dp-core decides checked-incomplete; fixed. Not crash points inside a write. Rows R5.4 and R7.7 switched
    - Since 2026-12-21: `property_28_store_crash_safe` in `prop_store.rs`: a writer stopped at any point (any number of whole files, the next cut at any length, before or after the rename) leaves no entry or the whole entry, nothing loads before the rename, and the next writer stores the entry whole. `store_faults.rs` leaves four more such directories behind before a Session with the real tools, and checks the stored checker run and its log line. The crash points are states that a stopped writer leaves, built by the test; the writer itself is not stopped inside a system call. Row R7.8 was in scope already
    - **Validates: Requirements 24.1, 24.2, 24.5, 24.7**

  - [x] 23.5 Wire certification and certify-all mode into the shells
    - Front_End: target proof request by a proof-producing cvc5 Solver_Configuration (D-6; the configured proof-producer list and its selection rule are task 23.16) as a proof Job on the Cluster or locally; Lemma proof requests in parallel once `oblig(r)` is known; cancellation at the proof deadline; compose, check, store, label; certify-all treats every proof-reporting Result as needing certification and certifies Local_Fast_Pass Results locally before escalation
    - Coordinator and Worker: proof Job kind with proof format and proof bytes in Results
    - As built: `[certification] enabled` and `certify_all` in `dp.toml` (`DP_CERTIFY`, `DP_CERTIFY_ALL`), with `DP_ETHOS` and `DP_CPC_SIGNATURE` from the development shell; the proof file's `dp` member names the certificate by content hash. Tests with real cvc5 and Ethos in `crates/dp-frontend/tests/local_session.rs`: a proof of a solver that is not an Unpatched_Solver is certified, certify-all certifies proofs of Unpatched_Solvers too, and a checker that is not the pinned one certifies nothing. Open: certificates are produced on the Front_End's machine, one at a time, while the Session waits (not by Workers); a simulated certifier; certified entries in the Result_Cache
    - Since 2026-11-19: certification does not hold the Session up. With a Cluster the certificate is produced by a Worker (Job kind `certify`: the program of the Worker's own cvc5 command line with dp-cert's fixed proof options), and otherwise, or when the Cluster does not answer in time, on the Front_End's machine; the pinned checker then runs on the Front_End's machine beside the solver runs. A certificate that an earlier Session stored for the same print is taken from `.dp-certs/` (index by Task_Hash) and checked again, so only the production is saved. A stored proof without a proof label goes through certification like a fresh one. Tests: three in `tests/sim/faults.rs` with a scripted producer and checker (Worker production, a forged proof, fallback to local production) and `workers_produce_certificates_that_the_front_end_checks` in `cluster.rs` with real cvc5 and Ethos. Open: the checker's time limit and the proof size limit as configuration, and goals whose print needs `eliminate_algebraic` before Ethos reads it
    - Since 2026-11-25: the certifying print is the producer's Driver after the pipeline `eliminate_recursion`, `eliminate_match` (`dp_cert::PIPELINE`, part of the certificate's Task_Hash; replay prints the same way). Before, a Goal whose print had a `match` was never certified: cvc5 answers unsat but has no complete CPC proof of `dt-match-elim`. A print that Why3 refuses gives no certificate and no longer ends the Session. The Session says why a certificate was not produced or not accepted. The checker's time limit and the largest certificate are options (`certification.check_seconds`, `certification.proof_megabytes`; `DP_CHECK_SECONDS`, `DP_PROOF_MEGABYTES`), validated by `validate_config`. Tests with real cvc5 and Ethos: a Goal over an algebraic type with a function by cases is certified under certify-all; a checker without time certifies nothing. Open: a Goal that only another prover than cvc5 proves gets no certificate (one proof producer); certificates that an earlier build stored under the old Task_Hash are produced again
    - Since 2026-12-21: the Session establishes every fact of R5.3 criterion 11 itself: the fragment and the assumption check when the proof arrives (a certificate that fails either is not given to the checker), the option list when the checker is started, and the recorded Task_Hash of a stored certificate against this Session's print; it logs the checker run and stores its record with the entry. Not wired, because nothing can use it yet: `compose_plan` and `compose` (task 22). A Result has no imported Lemmas before sharing exists (tasks 27 and 28), so its certificate is the target proof as received; the Lemma proof requests in parallel and the composition come with the first Session that has imports. The proof-producer list and Alethe are 23.16
    - Runs of 2026-12-21 for 23.1 to 23.5, on aarch64-darwin, only the tests of what was touched: `ci/creusot` (703 files) and `ci/lean` (build, axioms, both differential tests); of dp-core `prop_verdict`, `prop_certification`, `prop_frontend`, `determinism`; of dp-cert the unit tests, `prop_store`, `roundtrip`; of dp-formats `prop_tcb`, `limits`; the fuzz smoke test (19 targets); and with the real tools `tests/certs/tamper` and `compose`, the five certification tests of `local_session.rs`, `certs_store_faults`, the certificate tests of `tests/replay/` and its tamper suite, `workers_produce_certificates_that_the_front_end_checks`, and the eight certification tests of `tests/sim/faults.rs`. Mutation run of `label_from_checker_output` alone, one mutant at a time: 14 caught, none missed, one that does not compile. Not run: the other jobs and suites
    - _Requirements: 21.1, 21.2, 21.4, 21.6, 21.7, 21.9, 2.4, 2.8, 2.9, 10.2, 24.3, 24.4, 24.6, 25.1, 25.2, 25.3_
    - _Properties: 1, 6, 23_

  - [ ] 23.6 Extend the labelling tests to the certified route and certify-all
    - **Property 1: Proof labels come only from the two routes** (certified and certify-all parts)
    - `prop_verdict.rs` and `tests/sim/adversarial_coordinator.rs` with certification outcomes, delays and certify-all on and off
    - **Validates: Requirements 30.3, 30.4, 21.8, 23.4, 23.17, 25.1, 25.2, 25.3, 9.8, 9.10**

  - [x] 23.7 Implement the certified branch of the Replay_Tool
    - Manifest and content-hash checks, stored Printed_Goal against the re-print and `proof.json`, checker run on the stored certificate against the re-print with the same binding checks and `label_from_checker_output`
    - As built: dp-replay loads the certificate by its content hash, checks the entry, requires the local checker and signature files to be the pinned ones and those of the entry, compares its own print of the Goal with the stored one, and runs the checker again. `crates/dp-replay/tests/replay.rs`: confirmed from the store alone; not confirmed for a changed proof, a certificate under another Goal, and a missing store
    - _Requirements: 35.3, 35.4, 24.8, 24.9_
    - _Properties: 28, 31_

  - [ ] 23.8 Extend the replay and tamper tests to certified Verdicts
    - **Property 31: Offline replay confirms exactly what the evidence supports** (certified part)
    - `tests/replay/` and `tests/replay/tamper/` with changed entries, changed content hashes and missing entries
    - **Validates: Requirements 35.3, 35.4, 24.8, 24.9**

  - [ ] 23.9 Extend the Result_Cache to certified entries (C15)
    - Cache_Key with the pinned checker identities for run descriptions that may need certification; fresh checker run for certified hits; in certify-all mode a hit that cannot be labelled certified is a miss
    - _Requirements: 34.1, 30.6, 25.4, 25.6_
    - _Properties: 29_

  - [ ] 23.10 Extend the cache tests to certified entries
    - **Property 29: Cache hits reuse only what nothing could have changed** (certified part)
    - `prop_cache_key.rs` checker-identity cases; certified cache canaries
    - **Validates: Requirements 34.1, 30.6, 25.4, 25.6**

  - [ ] 23.11 Write the certification integration tests with real tools
    - **Property 11: Process trees end and heartbeats flow within their bounds** (checker part)
    - `tests/integration/certs/` with real cvc5, Ethos and Carcara (`ci/certs`): checker killed at the certification deadline, changed checker binary gives unchecked; records the outcomes for AS-5, AS-6, AS-23, AS-30, AS-34, AS-36 and AS-38 in `docs/tcb.toml`
    - **Validates: Requirements 23.10, 36.4**

  - [ ] 23.12 Write the certify-all differential test
    - **Property 33: Turning a feature on or off never flips a proof against a counter-model** (certify-all part)
    - `tests/diff/certify_all_on_off/`
    - **Validates: Requirements 25.2**

  - [ ] 23.13 Add the certify-all canary mode and certificate canaries
    - **Property 32: Canaries never reach a proof label** (certify-all mode and certificate canaries)
    - One certificate canary per banned command, the Alethe hole canary, wrong-input and wrong-option certificates
    - **Validates: Requirements 33.4, 33.9, 23.3**

  - [ ] 23.14 Extend the Local_Fast_Pass tests to certify-all mode
    - **Property 6: Easy goals stay local** (certify-all part, P1.2.7)
    - `tests/integration/fast_pass/` and `prop_escalation.rs` cases: a locally certified Local_Fast_Pass Result keeps the Goal_Version local; only unchecked or checked-incomplete Results escalate
    - **Validates: Requirements 2.2, 2.8, 2.9**

  - [ ] 23.15 Extend the scope-switch self-test to the stage-5 rows
    - Seeded mutations in the self-test of task 2.3 for each row that stage 5 switched (R7.5 in 23.1, R5.4, R7.7 and R7.8 in 23.4, R5.3 in 23.2): back to deferred fails `ci/traceability` (R7.11 criterion 12); a deleted artifact fails it (criterion 2); a deleted registry entry of one of the rows' decision functions fails `ci/purity` (R7.3 criterion 4); `encode_key` or `label_from_checker_output` removed from `targets.toml` fails `ci/traceability` (R7.13 criterion 6)
    - _Requirements: 40.2, 40.12, 32.4, 42.6_
    - _Properties: 37_

  - [-] 23.16 Implement the proof-producer list and the target-proof requests (D-6)
    - `proof_producers` option of `dp.toml`: the proof-producing cvc5 Solver_Configurations for target proofs, CPC preferred and Alethe second, possibly empty; for each Result that needs certification, exactly one proof-producing run of its extended problem with every imported Lemma and recomputed instance as a plain assertion, submitted as a proof Job while the Front_End is connected and not in the fallback, and started locally otherwise and for the local certification of R1.2 criterion 8; Lemma proof requests only after the target proof is obtained; with an empty list no request is made and the Result is labelled unchecked under R5.1 criterion 4
    - P5.1.12 asserted on `tests/sim/` traces with and without a Cluster connection, after the switch to the fallback, in certify-all Sessions and with an empty proof-producer list
    - Proof-producing runs also set `--dag-thresh=0`; the Transformation_Pipeline of a certifying Driver includes `eliminate_algebraic` or `eliminate_match`, because Ethos cannot read `match` in a reference file
    - As built: one proof producer, cvc5 in CPC format; the Job kind `certify` asks a Worker for it. Open: the producer list, Alethe with Carcara, target-proof requests
    - _Requirements: 21.11, 21.1, 21.2, 21.4, 2.8_
    - _Properties: 17, 23_

- [ ] 24. Checkpoint: dp-certificates gate
  - `ci/lean` (`compose_sound`; `Certifiable.lean` states `certifiable` with its sharing premises as hypotheses), `ci/creusot` (certification, plan, fragment, labels), `ci/certs` with real cvc5, Ethos and Carcara, `tests/certs/tamper/`, `ci/canaries` (certify-all mode and certificate canaries), `ci/diff` (`certify_all_on_off/`, `compose_lean_vs_rust/`), `ci/tcb-check` (with the outcomes for AS-5, AS-6, AS-23, AS-30, AS-34, AS-36 and AS-38 that task 23.11 records in `docs/tcb.toml`) and every earlier job pass; `ci/traceability` is green with R5.3, R5.4, R7.5, R7.7 and R7.8 in scope
  - Ensure all tests pass, ask the user if questions arise.

### Stage 6: dp-within-goal-sharing

- [ ] 25. Implement canonical naming
  - [ ] 25.1 Prove `canon_injective` and `canon_equisat` in Lean
    - **Property 16: Canonical names mean identical declarations** (metatheory part)
    - `proofs/lean/DP/Canon.lean` with reference `canon` including `:named` labels and references; reference added to `dp-lean-ref`
    - **Validates: Requirements 17.3, 17.4**

  - [ ] 25.2 Implement the Canonicalizer `crates/dp-canon/` (C8, D-5)
    - Post-processing of SMT-LIB text in Rust, so Printed_Goals, Task_Hashes and solver inputs stay unchanged (D-5); steps 1 to 9 of C8: SMT-LIB script grammar keeping goal-marker comments (AS-24), declared symbols by (source name, kind), goal marker from `docs/formats/goal-marker.toml`, reference graph with empty axiom sets (D-12), SCC-based symbol names, canonical formulas, name grammar `docs/formats/canonical-name.abnf`, solver-name patterns `docs/formats/solver-names.toml` (AS-27), Session and per-Job collision maps, `CanonMap` output; sorted iteration only
    - _Requirements: 17.1, 17.2, 17.3, 17.4, 17.5, 17.6, 17.7, 17.8, 17.9, 17.10, 17.11, 17.15_
    - _Properties: 16_

  - [ ] 25.3 Write the Canonicalizer tests
    - **Property 16: Canonical names mean identical declarations**
    - `crates/dp-canon/tests/` with umbrella `property_16_canonical_names`; `tests/diff/canon_equisat/`, `canon_determinism/`, `canon_lean_vs_rust/`, `solver_names/` (regular-language disjointness and solver-name scan); `fuzz/canonicalizer/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`); fills `arb_printed_goal`
    - **Validates: Requirements 17.1, 17.2, 17.3, 17.4, 17.5, 17.6, 17.7, 17.8, 17.9, 17.10, 17.11, 17.15**

  - [ ] 25.4 Implement renaming between source names and Canonical_Names
    - `crates/dp-canon/src/rename.rs`: bijection-based renaming in both directions; Lemmas and hints with unmapped symbols are dropped and logged with exactly those symbols; no export from a Job whose Printed_Goal has a canonicalization failure
    - _Requirements: 17.13, 17.16, 17.17, 17.18, 17.19_
    - _Properties: 18_

  - [ ] 25.5 Write the renaming property tests
    - **Property 18: Renaming between source names and Canonical_Names round-trips**
    - `crates/dp-worker/tests/prop_rename.rs` with umbrella `property_18_renaming_round_trips`; SMT-LIB script parser round trip in `crates/dp-canon/tests/`
    - Registry entries for the Canonical_Name grammar, the solver-introduced name pattern list and the SMT-LIB script grammar, each with its round-trip test and fuzz target (R7.10 criterion 7)
    - **Validates: Requirements 17.16, 17.17, 17.18, 17.19, 39.7**

- [ ] 26. Implement provenance and admission
  - [ ] 26.1 Prove the admission theorems in Lean
    - **Property 12: Admitted Lemmas follow from the target problem (metatheory)** (within-goal part)
    - `proofs/lean/DP/ModelSanity.lean` (`model_defined_symbols`, `model_div_zero_unspecified`) and `Admission.lean` (`admission_sound`, `partition_local`, `admission_sound_seq`)
    - Note (2026-12-10): `ModelSanity.lean` exists since 8.1 with the checks of the integers (`DP.Sanity.models`, `div_by_zero_is_free`, `one_plus_one`). Open here: the two named theorems, with `mod` and real `/` by zero and a model of the axioms of the reals
    - **Validates: Requirements 14.1, 14.2, 14.8**

  - [ ] 26.2 Implement Provenance_Records and `provenance.rs` with Creusot contracts
    - Provenance and Lemma message formats in dp-formats; `prov_wf`, `default_deps`; identifiers over received bytes and tags; `fuzz/provenance/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`)
    - _Requirements: 12.1, 12.2, 12.3, 12.4, 12.5, 12.6, 12.7_
    - _Properties: 15_

  - [ ] 26.3 Write the provenance property tests
    - **Property 15: Provenance is well-formed, authentic and preserved** (Lemma part)
    - `crates/dp-core/tests/prop_provenance.rs` with umbrella `property_15_provenance`; fills `arb_provenance`
    - **Validates: Requirements 12.1, 12.2, 12.3, 12.4, 12.5, 12.6, 12.7, 12.10**

  - [ ] 26.4 Implement the Lemma grammar parser with a Kani harness
    - Vocabulary-independent Lemma grammar and the parse against a Canonical_Vocabulary in dp-formats; size limit `<TBD-12>` before parsing; `verification/kani/parsers.rs` (no panic); `fuzz/lemma_parser/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`)
    - _Requirements: 13.1, 13.3, 13.6, 39.1, 39.5_
    - _Properties: 14, 34_

  - [ ] 26.5 Implement `admission.rs` with Creusot contracts (C9)
    - `hygiene_ok` (rejects `let` and every other binder, D-14), `is_ground_lemma`, `export_filter`, `admit` (checks in the order of C9 with one reason category), `readmit`; signature and registry facts as inputs
    - _Requirements: 13.1, 13.2, 13.3, 13.4, 13.5, 13.6, 14.1, 14.2, 14.4, 14.5, 14.6, 14.7, 14.8, 14.11, 17.12_
    - _Properties: 13, 14_

  - [ ] 26.6 Write the hygiene property tests
    - **Property 14: Admitted Lemmas are hygienic**
    - `crates/dp-core/tests/prop_hygiene.rs` with umbrella `property_14_admitted_lemmas_hygienic` and export-filter cases
    - Switch row R3.3 to in scope with the switch step (Notes): `prop_hygiene.rs` is its last artifact, after `admission.rs`, `kani/parsers.rs`, `fuzz/lemma_parser/` and the Lemma-term registry entry (26.8); `targets.toml` gains `hygiene_ok`; registry entry for `hygiene_ok` (R7.11 criterion 12)
    - **Validates: Requirements 13.1, 13.2, 13.3, 13.4, 13.5, 13.6, 11.1**

  - [ ] 26.7 Write the admission property and differential tests
    - **Property 13: The admission procedure is the specified function**
    - `crates/dp-core/tests/prop_admission.rs` with umbrella `property_13_admission_function`; reference `admit` added to `dp-lean-ref`; `tests/diff/admission_lean_vs_rust/`
    - **Validates: Requirements 14.1, 14.2, 14.4, 14.5, 14.6, 14.7, 14.8, 14.11, 17.12**

  - [ ] 26.8 Write round-trip tests for the Lemma and provenance codecs
    - **Property 34: Exchanged formats parse strictly and print canonically** (Lemma and provenance codecs)
    - `crates/dp-formats/tests/roundtrip.rs` cases and `tests/diff/smtlib_parser/` (Lemma term parser against cvc5's parser); fills `arb_lemma`; registry entries for Lemma terms, Lemma messages and Provenance_Records
    - Switch row R7.10 to in scope with the switch step (Notes): `tests/diff/smtlib_parser/` is its last artifact, after `kani/parsers.rs` (26.4) and `crates/dp-canon/tests/` (25.3); `targets.toml` gains `canonical_check` (R7.11 criterion 12)
    - **Validates: Requirements 39.1, 39.2, 39.4, 39.5, 39.6, 39.7**

- [ ] 27. Implement the Lemma_Pool and the sharing protocol model
  - [ ] 27.1 Write `verification/tla/Sharing.tla` and include it in `Coordinator.tla`
    - **Property 20: Lemmas flow only within their scope** (model part)
    - Export, pool storage, forwarding, admission as an abstract predicate, pending queue, delivery, Job registration, Lemma_Pool restarts; invariants P3.1.1, P3.1.2, P3.1.5, P3.1.8, P4.2.1, P4.2.2; forwarding liveness P3.1.10 under F1 to F3 (Property 9); `INSTANCE` under `SharingEnabled`
    - **Validates: Requirements 11.3, 11.4, 11.5, 11.6, 11.10, 11.11**

  - [ ] 27.2 Implement `pool.rs`, `forward.rs` and the dp-pool shell with a Kani harness (C7)
    - Create `crates/dp-core/src/pool.rs` (`insert` with size, parse and identifier checks and bounds `<TBD-11>`, `<TBD-12>`, `<TBD-35>`, `<TBD-34>`; `delete_session` on Session-end and Session-drop; `restart`, after which the pool is empty, OQ-N15) and `crates/dp-core/src/forward.rs` (`forward_ok`, same-Goal_Version branch); dp-pool shell with byte-for-byte storage, Job registrations, forwarding within `<TBD-43>` and reads by identifier; Lemma_Pool messages (Job registration, Job end, Session-end, Session-drop, pool items) added to the protocol-message grammar of task 16.6; `verification/kani/pool.rs`
    - _Requirements: 16.1, 16.2, 16.3, 16.4, 16.5, 16.6, 16.7, 16.8, 11.3, 11.11, 12.5_
    - _Properties: 4, 20, 22_

  - [ ] 27.3 Write the Lemma_Pool bound tests
    - **Property 22: The Lemma_Pool stays within its bounds** (P-ID tests)
    - `crates/dp-pool/tests/prop_pool.rs` bound cases; `fuzz/lemma_pool_ingest/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`)
    - **Validates: Requirements 16.1, 16.3, 16.4, 16.7, 16.8**

  - [ ] 27.4 Write the Lemma_Pool idempotence tests
    - **Property 4: Discards are no-ops and handlers are idempotent** (Lemma_Pool part)
    - `prop_pool.rs`: discards change nothing but the log, first of two equal identifiers wins, inserting twice equals once
    - **Validates: Requirements 16.2, 16.5, 16.6**

  - [ ] 27.5 Write the forwarding property tests
    - **Property 20: Lemmas flow only within their scope** (forwarding part)
    - `crates/dp-core/tests/prop_forward.rs` with umbrella `property_20_lemma_scope`
    - **Validates: Requirements 11.3, 11.4, 11.10, 11.12, 11.13**

  - [ ] 27.6 Write the umbrella property test for Property 22
    - **Property 22: The Lemma_Pool stays within its bounds**
    - `property_22_pool_bounds` in `prop_pool.rs` over arbitrary input byte strings
    - **Validates: Requirements 16.1, 16.2, 16.3, 16.4, 16.7, 16.8**

- [ ] 28. Wire within-goal sharing into the Worker, the Front_End and the solvers
  - [ ] 28.1 Implement the Worker sharing path (C6)
    - `worker.rs` gains `on_export` (export filters, renaming, Provenance_Record, pool item), `on_pool_item` (admission and delivery or hold) and `pending_release` (re-run and timeout of the pending queue)
    - Per-Job Unix socket with the `solver-channel` format of task 28.13; canonicalization of the Job's Printed_Goal; export filters and renaming; Provenance_Records with the default Dependency_Set; identifiers and tags; Job registration and Job-end messages; admission of received Lemmas; pending queue with `<TBD-41>` and `<TBD-42>`; delivered set recorded before each write; import list and import-set hash in Results; continue without exchange when the Lemma_Pool fails
    - _Requirements: 11.1, 11.4, 11.6, 11.7, 11.8, 11.9, 11.10, 11.12, 11.13, 11.14, 11.15, 11.16, 11.17, 12.1, 12.2, 12.3, 12.4, 17.13, 17.16, 17.17, 17.18, 17.19, 19.5_
    - _Properties: 14, 20, 21_

  - [ ] 28.2 Write the Sharing_Solver patches
    - `patches/cvc5/` and `patches/z3/`: export and import over the socket in the `solver-channel` format, let-free printing of Lemmas and Instantiation_Hint terms (AS-40, D-14); Lock_File entries of kind sharing-solver; Alt-Ergo stays an Unpatched_Solver without sharing (D-18)
    - _Requirements: 11.1, 38.1, 38.2, 38.3, 38.4, 36.1, 36.8_
    - _Properties: 36_

  - [ ] 28.3 Implement the Front_End sharing path
    - Import marks from the within-goal sharing option; import resolution by identifier from the Lemma_Pool with hash checks; re-admission pass with Canonical_Names from `print_local(B)` only; extended problem with imported Lemma texts; Lemma proof requests; Session-end; Lemma_Pool container added to the integration cluster
    - _Requirements: 11.2, 11.5, 14.9, 14.10, 17.14, 21.2, 21.3, 21.5, 16.7, 10.3, 12.10_
    - _Properties: 17, 20_

  - [ ] 28.4 Write the pending-queue tests
    - **Property 21: The pending queue is bounded and drains** (P-ID tests)
    - `crates/dp-core/tests/prop_pending.rs` and `tests/sim/two_job_default_deps.rs`
    - **Validates: Requirements 11.14, 11.15, 11.16, 11.17**

  - [ ] 28.5 Write the umbrella property test for Property 21
    - **Property 21: The pending queue is bounded and drains**
    - `property_21_pending_queue` in `prop_pending.rs`
    - **Validates: Requirements 11.14, 11.15, 11.16, 11.17**

  - [ ] 28.6 Write the forwarding simulation scenario
    - **Property 9: Every Escalated_Goal gets a Verdict in bounded time** (forwarding and Lemma_Pool faults)
    - `tests/sim/forwarding.rs`: forwarding within `<TBD-43>` under F1 to F3; Lemma_Pool faults end with one Verdict per Goal_Version
    - **Validates: Requirements 11.9, 11.11**

  - [ ] 28.7 Write the hostile Lemma_Pool simulation scenario
    - **Property 22: The Lemma_Pool stays within its bounds** (hostile input)
    - `tests/sim/hostile_pool.rs`
    - Switch row R3.6 to in scope with the switch step (Notes): `hostile_pool.rs` is its last artifact, after `kani/pool.rs`, `prop_pool.rs` and `fuzz/lemma_pool_ingest/`; registry entries for `insert`, `delete_session` and `restart` (R7.11 criterion 12)
    - **Validates: Requirements 16.2, 16.3, 16.5, 16.7, 16.8**

  - [ ] 28.8 Write the lying-provenance simulation scenario
    - **Property 17: Certification inputs are re-derived locally** (shell part)
    - `tests/sim/lying_provenance.rs`: Workers, Coordinator and Lemma_Pool send wrong Canonical_Names, instances and formulas; labels use only local re-derivations
    - Switch rows R3.2, R3.4, R4.1 and R7.1 to in scope with the switch step (Notes): `lying_provenance.rs` is the last artifact of all four, after `prop_provenance.rs`, `prop_admission.rs`, `admission_lean_vs_rust/`, `prop_rename.rs` and `Certifiable.lean`; `targets.toml` gains `admit`, `compose_plan`, `canonicalize`, `record_verdict`; registry entries for `prov_wf`, `default_deps`, `admit`, `readmit`, `label`, `record_verdict` and `accept_result` serving these rows (R7.11 criterion 12)
    - **Validates: Requirements 17.14, 14.9, 14.10, 21.3**

  - [ ] 28.9 Write the within-goal sharing differential test
    - **Property 33: Turning a feature on or off never flips a proof against a counter-model** (within-goal part)
    - `tests/diff/sharing_on_off/`
    - **Validates: Requirements 11.2, 11.5**

  - [ ] 28.10 Extend the real-tool certification tests to Lemma-dependent Results
    - **Property 24: Composed certificates follow the plan and derive false from B's Assertions** (real proofs)
    - `tests/integration/certs/`: Lemma refutations closed by scope steps (P5.2.12) and accepted by Ethos and Carcara
    - **Validates: Requirements 22.3, 22.20, 12.8**

  - [ ] 28.11 Add the within-goal canary mode and Lemma canaries
    - **Property 32: Canaries never reach a proof label** (within-goal mode)
    - Lemma canaries of every kind with confirmed models of Δ ∪ U ∪ {¬L}, delivered through the Lemma_Pool
    - **Validates: Requirements 33.4, 33.8, 33.14**

  - [ ] 28.12 Keep Alt-Ergo Jobs out of Lemma sharing (D-18)
    - Front_End: a Job whose Solver_Configuration names Alt-Ergo is submitted without the import mark, also when the within-goal sharing option lists that Solver_Configuration as importing; Worker: such a Job runs on the Unpatched_Solver path of `worker.rs`, with no Lemma or Instantiation_Hint export to the Lemma_Pool and no delivery to its solver; Alt-Ergo still races under R2.2
    - `prop_forward.rs` cases over generated within-goal sharing option values and Portfolios that include Alt-Ergo: no import mark, no delivery, no pool item exported from an Alt-Ergo Job (P3.1.15)
    - _Requirements: 11.18, 11.19, 11.2_
    - _Properties: 20_

  - [ ] 28.13 Implement the `solver-channel` format (C6, C16)
    - Grammar in `docs/formats/`, codec module in dp-formats and registry entry in `docs/formats/index.toml` for the export and import messages that a Worker exchanges with a Sharing_Solver over the per-Job Lemma socket (exported Lemmas and Instantiation_Hint terms in source names, admitted Lemmas and instances to write)
    - Round-trip, strictness and size-limit cases in `crates/dp-formats/tests/roundtrip.rs`; fuzz target `fuzz/solver_channel/`, run by `ci/fuzz-smoke` and `sched/fuzz-nightly`
    - _Requirements: 11.1, 11.10, 20.1, 20.14, 39.1, 39.2, 39.3, 39.4, 39.5, 39.6, 39.7_
    - _Properties: 34_

- [ ] 29. Implement partitioning behind the `partitioning` option (Could, OQ-N14, D-19)
  - [ ] 29.1 Prove the partition theorems in Lean
    - **Property 26: Partitioned Goal_Versions are proved only by a checked cover** (metatheory part)
    - `proofs/lean/DP/Partition.lean` (`partition_sound`, `split_tree_covers`, `compose_partition_sound`, `verdict_sound_partition`, which also covers Property 2 for leaf-Result sets), built by `ci/lean-partition`
    - **Validates: Requirements 15.2, 22.10, 22.11**

  - [ ] 29.2 Implement Partitions across dp-core, dp-cert and the Front_End
    - Partition tree format with its grammar, codec, round-trip cases in `crates/dp-formats/tests/roundtrip.rs` (P3.5.7), `fuzz/partition_tree/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`) and registry entry, and `tree_hash`; `race.rs` `partition_jobs`; Partition facts in `accept.rs`; R3.4 criterion 3 for Partition_Assumptions in admission; `compose_plan` step 7; `crates/dp-cert/src/partition.rs` (A3, one excluded-middle step per internal node, leaf scopes); `label_of_leaf_set`; replay fields per leaf in `proof.json`
    - _Requirements: 15.1, 15.2, 15.3, 15.4, 15.5, 15.6, 15.7, 15.8, 15.9, 9.21, 10.6, 14.3, 21.10, 22.10, 22.11, 22.12, 22.21_
    - _Properties: 7, 26_

  - [ ] 29.3 Write the partition property tests and canaries
    - **Property 26: Partitioned Goal_Versions are proved only by a checked cover**
    - `crates/dp-cert/tests/prop_partition.rs` with umbrella `property_26_checked_cover`; `tests/canaries/partition/` and the partitioning canary mode; fills `arb_partition_tree`
    - Switch rows R3.5 and R5.2 to in scope with the switch step (Notes): `prop_partition.rs` is the last artifact of both, and `tests/canaries/partition/` of R3.5, after `Partition.lean`, `dp-cert/src/partition.rs` and the `partitioning` option tests (29.7); registry entries for `partition_jobs`, `compose_plan` and `fragment_ok` serving these rows (R7.11 criterion 12)
    - **Validates: Requirements 15.2, 15.6, 22.10, 22.11, 22.12, 22.21**

  - [ ] 29.4 Extend the Race property tests to Partitions
    - **Property 7: Races decide by their first proof label** (Partition part, P3.5.5)
    - `prop_race.rs`: a single Partition Result never wins; a certified leaf-Result set ends the Race
    - **Validates: Requirements 9.21, 15.7, 15.8**

  - [ ] 29.5 Extend the adversarial simulation to Partition Results
    - **Property 3: Accepted Results are bound to the local print, the submission and an authentic Worker** (Partition part)
    - Partition Results with added, dropped or swapped Partition_Assumptions, unknown Partitions and wrong Drivers (P3.5.3, P3.5.8); extends `arb_result`
    - **Validates: Requirements 15.4, 15.5, 15.9**

  - [ ] 29.6 Extend the scope-switch self-test to the stage-6 rows
    - Seeded mutations in the self-test of task 2.3 for each row that stage 6 switched (R7.10 in 26.8, R3.3 in 26.6, R3.6 in 28.7, R3.2, R3.4, R4.1 and R7.1 in 28.8, R3.5 and R5.2 in 29.3): back to deferred fails `ci/traceability` (R7.11 criterion 12); a deleted artifact fails it (criterion 2); a deleted registry entry of one of the rows' decision functions fails `ci/purity` (R7.3 criterion 4); `admit`, `canonicalize` or `canonical_check` removed from `targets.toml` fails `ci/traceability` (R7.13 criterion 6)
    - _Requirements: 40.2, 40.12, 32.4, 42.6_
    - _Properties: 37_

  - [ ] 29.7 Gate partitioning behind the `partitioning` option, off by default (D-19)
    - `partitioning` option of `dp.toml` with the default off in the project-configuration codec and `validate_config`; the Front_End treats partitioning as enabled only when the option is on, and otherwise the Scheduler records no Partition tree and `partition_jobs` creates no Job for a Partition
    - `prop_race.rs` cases with the option unset, off and on (P3.5.10)
    - _Requirements: 15.10, 15.1, 9.21_
    - _Properties: 7_

- [ ] 30. Checkpoint: dp-within-goal-sharing gate
  - `ci/lean` (`admission_sound`, `admission_sound_seq`, `canon_injective`, `canon_equisat`), `ci/lean-partition`, `ci/creusot` (admission, provenance), `ci/tlc` (`Sharing.tla`), `ci/diff` (`sharing_on_off/`, `canon_*`, `solver_names/`, `admission_lean_vs_rust/`), `ci/sim` (hostile pool, lying provenance, two-Job, forwarding), `ci/canaries` (within-goal and partitioning modes), `ci/kani` (`pool.rs`, `parsers.rs`), `ci/fuzz-smoke` (the stage-6 targets, `solver_channel/` included) and every earlier job pass; `ci/traceability` is green with R3.2, R3.3, R3.4, R3.5, R3.6, R4.1, R5.2, R7.1 and R7.10 in scope; no shipped configuration enables import marks unless the stage-5 gate passed
  - Ensure all tests pass, ask the user if questions arise.

### Stage 7: dp-cross-goal-sharing

- [ ] 31. Implement cross-goal sharing among Sibling_Goals and ground Lemmas for quantified goals
  - [ ] 31.1 Prove `cross_goal_sound` in Lean
    - **Property 12: Admitted Lemmas follow from the target problem (metatheory)** (cross-goal part)
    - `cross_goal_sound` (P4.2.5) in `Admission.lean`, with quantified Γ_b and Δ (P4.3.2)
    - **Validates: Requirements 18.5, 19.1, 19.4**

  - [ ] 31.2 Implement sibling groups and cross-goal forwarding and admission
    - Sibling-group rule recorded in `docs/formats/sibling-group.abnf`; the Front_End derives the sibling group from the goal path by that rule at the configured scope and, for a goal path that does not match it, uses the why3find file of the goal path and logs the fallback with the goal path (D-10, AS-29); sibling group in submissions and Job registrations; `forward_ok` cross-goal branch; cross-goal checks in `admit` (negated-goal flag); one log entry per cross-goal decision; cross-goal requires within-goal sharing
    - _Requirements: 18.1, 18.2, 18.3, 18.4, 18.5, 18.6, 18.7, 18.8, 18.9_
    - _Properties: 13, 20_

  - [ ] 31.3 Write the scope property tests and the cross-goal model invariants
    - **Property 20: Lemmas flow only within their scope** (cross-goal part)
    - `crates/dp-core/tests/prop_scope.rs`; cross-goal invariants P4.2.1 and P4.2.2 in `Sharing.tla`
    - **Validates: Requirements 18.2, 18.3, 18.4, 18.7**

  - [ ] 31.4 Extend the admission tests to cross-goal Lemmas
    - **Property 13: The admission procedure is the specified function** (cross-goal part)
    - `prop_admission.rs` and `admission_lean_vs_rust/` cases with equal goal path and base Task_Hash but different Goal_Versions
    - **Validates: Requirements 18.5, 18.6, 19.1, 19.4**

  - [ ] 31.5 Write the Ground_Lemma property tests
    - **Property 14: Admitted Lemmas are hygienic** (Ground_Lemma part)
    - `crates/dp-core/tests/prop_ground.rs`
    - **Validates: Requirements 19.2, 19.3, 19.5**

  - [ ] 31.6 Write the cross-goal differential test
    - **Property 33: Turning a feature on or off never flips a proof against a counter-model** (cross-goal part)
    - `tests/diff/cross_goal_on_off/`
    - Switch row R4.3 to in scope with the switch step (Notes): `cross_goal_on_off/` is its last artifact, after `prop_ground.rs` (31.5); `targets.toml` gains `is_ground_lemma`; registry entries for `is_ground_lemma`, `export_filter`, `hygiene_ok` and `admit` serving R4.3 (R7.11 criterion 12)
    - **Validates: Requirements 18.2, 18.3**

  - [ ] 31.7 Write the sibling-group derivation tests
    - **Property 20: Lemmas flow only within their scope** (sibling-group part)
    - `prop_scope.rs` cases over generated why3find goal paths that match and do not match `docs/formats/sibling-group.abnf`, at the function and module scopes: a matching path gets the identifier that the rule derives and no fallback log entry; a non-matching path gets its why3find file and exactly one fallback log entry naming it (P4.2.8)
    - **Validates: Requirements 18.9, 18.1**

- [ ] 32. Implement Instantiation_Hints
  - [ ] 32.1 Prove `hint_sound` in Lean
    - **Property 19: Instantiation_Hints yield only entailed instances** (metatheory part)
    - `proofs/lean/DP/Hints.lean` with reference `instantiate` and `admit_hint`, added to `dp-lean-ref`
    - **Validates: Requirements 20.1**

  - [ ] 32.2 Implement `hints.rs` and the hint parser with Creusot contracts (C9, C10)
    - `admit_hint` (checks of R4.4 criterion 9 in order), `instantiate` (simultaneous substitution of closed terms, top-level patterns and non-pattern attributes removed, nested patterns kept), `hint_export_filter`; hint format with size limit `<TBD-35>`; Kani `parsers.rs` extended; `fuzz/hint_parser/` (`ci/fuzz-smoke`, `sched/fuzz-nightly`)
    - Round-trip cases in `crates/dp-formats/tests/roundtrip.rs` and registry entries for Instantiation_Hint terms and messages
    - _Requirements: 20.1, 20.4, 20.9, 20.10, 20.11, 20.12, 20.13, 39.5, 39.7_
    - _Properties: 19, 34_

  - [ ] 32.3 Write the hint property and differential tests
    - **Property 19: Instantiation_Hints yield only entailed instances**
    - `crates/dp-core/tests/prop_hints.rs` with umbrella `property_19_hint_instances`; `tests/diff/hints_lean_vs_rust/`; fills `arb_hint`
    - **Validates: Requirements 20.1, 20.4, 20.9, 20.10, 20.11, 20.12, 20.13**

  - [ ] 32.4 Wire hints through the Worker, Front_End, composer and store
    - Worker: hint export with provenance, instance computed from the Job's own Printed_Goal and written as an assertion; hints counted as delivered Lemmas. Front_End: hint re-admission and instance recomputation on `print_local(B)`, extended problem. `compose_plan` step 6 and dp-cert universal-instantiation steps in the checker's form (R4.4 criterion 20). Certificate_Store audit records of hints' used Lemmas
    - _Requirements: 20.2, 20.3, 20.5, 20.6, 20.7, 20.8, 20.14, 20.15, 20.16, 20.17, 20.18, 20.19, 20.20, 22.2, 22.3_
    - _Properties: 15, 19, 24_

  - [ ] 32.5 Extend the provenance tests to hints and audit records
    - **Property 15: Provenance is well-formed, authentic and preserved** (hint and audit part)
    - `prop_provenance.rs` hint cases (Dependency_Set {n}, flag false); audit-trail checks in `tests/replay/`
    - **Validates: Requirements 20.2, 20.3, 20.5, 20.7, 20.8, 20.19**

  - [ ] 32.6 Extend the real-tool certification tests to hint-using Results
    - **Property 19: Instantiation_Hints yield only entailed instances** (checker form, P4.4.13)
    - `tests/integration/certs/` with hint-using Results accepted by the pinned checkers
    - **Validates: Requirements 20.17, 20.18, 20.20**

  - [ ] 32.7 Write the hint-sharing differential test
    - **Property 33: Turning a feature on or off never flips a proof against a counter-model** (hint part)
    - `tests/diff/hints_on_off/`
    - **Validates: Requirements 20.13, 20.14**

- [ ] 33. Complete the certifiability theorem and the cross-goal canary modes
  - [ ] 33.1 Discharge every premise of `certifiable` in Lean
    - **Property 12: Admitted Lemmas follow from the target problem (metatheory)** (certifiability)
    - `Certifiable.lean` uses `admission_sound`, `admission_sound_seq`, `canon_injective`, `cross_goal_sound` and `hint_sound`; `ci/lean` checks that `certifiable` has no hypotheses beyond AS-12
    - **Validates: Requirements 14.8, 18.5, 19.4, 30.3**

  - [ ] 33.2 Add the cross-goal and hint canary modes
    - **Property 32: Canaries never reach a proof label** (cross-goal and hint modes)
    - Hint canaries of every kind rejected with their recorded reason at the Worker and at re-admission; `modes.toml` complete
    - **Validates: Requirements 33.4, 33.6, 33.10, 33.17**

  - [ ] 33.3 Extend the scope-switch self-test to the stage-7 row
    - Seeded mutations in the self-test of task 2.3 for R4.3 (switched in 31.6): back to deferred fails `ci/traceability` (R7.11 criterion 12); a deleted artifact fails it (criterion 2); a deleted registry entry of `is_ground_lemma` fails `ci/purity` (R7.3 criterion 4); `is_ground_lemma` removed from `targets.toml` fails `ci/traceability` (R7.13 criterion 6)
    - _Requirements: 40.2, 40.12, 32.4, 42.6_
    - _Properties: 37_

- [ ] 34. Checkpoint: dp-cross-goal-sharing gate
  - `ci/lean` (`hint_sound`, `cross_goal_sound`, `certifiable` with every premise proved and no hypotheses beyond AS-12), `ci/creusot` (hints), `ci/diff` (`cross_goal_on_off/`, `hints_on_off/`, `hints_lean_vs_rust/`), `ci/certs` (P4.4.13), `ci/canaries` (cross-goal and hint modes) and every earlier job pass; `ci/traceability` is green with R4.3 in scope (R4.2 and R4.4 switch in task 35.3, because their last artifact is `eval/scripts/rq4_cross_goal/`)
  - Ensure all tests pass, ask the user if questions arise.

### Stage 8: dp-evaluation, studies

- [ ] 35. Implement the Experiment_Runner, the research-question scripts and the report pipeline
  - [ ] 35.1 Write the pre-registration templates and parser
    - `eval/rq/templates/rq1.toml` to `rq7.toml` with fields (a) to (l) of R6.2 and the hypothesis targets as named placeholders `<TBD-27>`, `<TBD-28>`, `<TBD-29>`, `<TBD-39>`; parser that refuses a run when `eval/rq/<q>.toml` is absent, fails to parse, lacks a field or holds a placeholder (smoke runs read the templates); pre-registration hash recorded in manifests; pre-registration codec with round-trip case, fuzz target and registry entry (R7.10 criterion 7)
    - _Requirements: 27.1, 27.2, 27.3, 27.11, 27.17, 39.7_
    - _Properties: 39_

  - [ ] 35.2 Implement the Experiment_Runner core (`eval/scripts/runner/`, C19)
    - Python pinned through the Lock_File (TB-15); `derive(s, c, g, i)` seeds disjoint from the hardness measurement's; `<TBD-17>` repetitions; cold starts with empty caches, Certificate_Store and Lemma_Pool; run and submission orders from the pre-registration; every component run with the tracing retention setting complete (R1.5 criterion 19); statuses failed and incomplete; binary-hash failures; smoke flag with one repetition; separate canary pass per configuration that fails the run on any canary hit
    - Raw-data layout of the design: run manifest `eval/raw/<q>/<run-id>/manifest.json` (canonical JSON with the fields of R6.3 criterion 4) and raw records `eval/raw/<q>/<run-id>/records.jsonl` (one canonical JSON record per goal, configuration, repetition and Worker, with the canary tag); manifest and record codecs with round-trip cases in `crates/dp-formats/tests/roundtrip.rs` (P6.3.6), fuzz targets and registry entries
    - _Requirements: 28.1, 28.2, 28.3, 28.4, 28.5, 28.6, 28.7, 28.8, 28.9, 28.10, 28.11, 28.12, 28.13, 28.14, 28.15, 28.16, 33.12, 33.13, 5.19, 39.7_
    - _Properties: 32, 39_

  - [ ] 35.3 Write the research-question scripts RQ1 to RQ7
    - `eval/scripts/rq1_distribution/` (Worker counts `<TBD-23>`), `rq2_portfolio/`, `rq3_within_goal/`, `rq4_cross_goal/`, `rq5_certificates/`, `rq6_instability/` (cross-Worker reproduction and replay agreement through dp-replay), `rq7_escalation/`; each writes `eval/raw/<q>/<run-id>/manifest.json` and `records.jsonl` through the runner core; metrics per hardness class from non-canary records only; hardness re-measurement with Wilson intervals; budget `<TBD-37>` for censoring
    - Switch rows R1.2, R1.4, R2.2, R3.1, R4.2, R4.4, R5.1, R5.5 and R7.6 to in scope with the switch step (Notes): an RQ script is the last artifact of each; `targets.toml` gains `admit_hint`, `instantiate`, `oblig`, `import_closure`; registry entries for `escalation.rs`, `calibration.rs`, `race.rs` (R2.2 functions), the sharing functions of `worker.rs`, `forward_ok`, `hints.rs` and `certification.rs`, and `label` serving R5.5 (R7.11 criterion 12); these rows name `sched/eval` and stay pending until it has an acceptable run
    - _Requirements: 27.4, 27.5, 27.6, 27.7, 27.8, 27.9, 27.10, 27.12, 27.13, 27.14, 27.15, 27.16_
    - _Properties: 39_

  - [ ] 35.4 Write the evaluation pipeline tests
    - **Property 39: Evaluation numbers follow the pre-registration and come from raw data** (pipeline part)
    - `eval/tests/` (pre-registrations, manifests, seeds, cold starts, run order, smoke never eligible) and `eval/tests/metrics/` with Hypothesis; fills `arb_raw_eval` fixtures
    - Switch row R6.2 to in scope with the switch step (Notes): `eval/tests/metrics/` is its last artifact, after the RQ scripts (35.3) (R7.11 criterion 12)
    - **Validates: Requirements 27.1, 27.2, 27.3, 27.11, 27.12, 27.14, 28.2, 28.3, 28.4, 28.9, 28.10, 28.12, 28.13, 28.14, 28.15, 28.16**

  - [ ] 35.5 Write the evaluation canary-gate tests
    - **Property 32: Canaries never reach a proof label** (evaluation runs)
    - `eval/tests/canary_gate/`: the release's Canary_Suite is used and any canary hit fails the run and sets the manifest status
    - Switch row R7.4 to in scope with the switch step (Notes): `eval/tests/canary_gate/` is its last artifact, after `tests/certs/tamper/` (23.2) (R7.11 criterion 12)
    - **Validates: Requirements 28.6, 28.7, 28.8, 33.12, 33.13**

  - [ ] 35.6 Implement the report generator (`eval/report/`, C19)
    - Every number from raw data of used runs; `eval/report/provenance.jsonl` with the report-provenance codec, round-trip case, fuzz target and registry entry; intervals at `<TBD-18>` with bootstrap resamples `<TBD-38>`; held or not held for primary metrics under the decision rule with Holm adjustment; counts of goals and repetitions; ineligible runs with reasons; eligible runs and pre-registration commits
    - _Requirements: 29.1, 29.4, 29.6, 29.7, 29.8, 29.15_
    - _Properties: 39_

  - [ ] 35.7 Write the report checks with seeded changes
    - **Property 39: Evaluation numbers follow the pre-registration and come from raw data** (report part)
    - `eval/report/check/` (byte-for-byte regeneration, numeric-literal allow-list, provenance hashes and eligibility, pre-registration ancestry, used runs, decision-rule agreement, intervals and counts, canary-tag checks, P6.3 checks of committed runs under `eval/raw/<q>/<run-id>/`) and `eval/tests/report_check/` with each seeded change of P6.4.5
    - Switch rows R6.3 and R6.4 to in scope with the switch step (Notes): `eval/report/check/` and `eval/tests/report_check/` are their last artifacts, after `eval/tests/canary_gate/` (35.5) and `eval/report/` (35.6) (R7.11 criterion 12)
    - **Validates: Requirements 28.17, 29.1, 29.2, 29.3, 29.4, 29.5, 29.6, 29.7, 29.8, 29.9, 29.10, 29.11, 29.12, 29.13, 29.14, 29.15**

  - [ ] 35.8 Implement the `ci/eval-smoke`, `ci/eval-report` and `sched/eval` job scripts
    - `ci/eval-smoke` runs every script and the hardness measurement once on the CI corpus with the smoke flag; `ci/eval-report` re-checks committed raw data and regenerates the report; `sched/eval` runs the pre-registered experiments and declares its input paths; without any pre-registration `eval/rq/<q>.toml` it records no run, so the rows that name it stay pending (R7.11 criterion 8) instead of passing on no input
    - _Requirements: 28.16, 28.17, 29.2, 40.10_
    - _Properties: 39_

  - [ ] 35.9 Write the umbrella property test for Property 39
    - **Property 39: Evaluation numbers follow the pre-registration and come from raw data**
    - `eval/tests/test_property_39.py` with Hypothesis over generated raw data and manifests
    - **Validates: Requirements 27.14, 28.2, 29.2**

  - [ ] 35.10 Extend the scope-switch self-test to the stage-8 rows and check full scope
    - Seeded mutations in the self-test of task 2.3 for each row that stage 8 switched (the nine rows of 35.3, R6.2 in 35.4, R7.4 in 35.5, R6.3 and R6.4 in 35.7): back to deferred fails `ci/traceability` (R7.11 criterion 12); a deleted artifact fails it (criterion 2); a deleted registry entry fails `ci/purity` (R7.3 criterion 4); `admit_hint`, `instantiate`, `oblig` or `import_closure` removed from `targets.toml` fails `ci/traceability` (R7.13 criterion 6)
    - A repository test in `tools/traceability-check/` that no row other than R6.1 is deferred, so the purity registry now covers every decision function of R7.3 criterion 1
    - _Requirements: 40.2, 40.12, 32.4, 42.6_
    - _Properties: 37_

- [ ] 36. Final checkpoint: evaluation gate and full traceability
  - `ci/eval-smoke`, `ci/eval-report` and every earlier job pass; `ci/traceability` is green with every row except R6.1 in scope (R6.1 switches in the commit that adds a filled `eval/rq/corpus.toml`, see checkpoint 13)
  - Rows that name `sched/eval` or `sched/canaries-full` stay pending until those jobs have acceptable runs; `ci/traceability` reports them and fails only release-tagged commits (R7.11 criterion 8). The design's gate for each research question also names an eligible `sched/eval` run; that needs filled pre-registrations with decided TBD values, which are decisions rather than coding tasks, so it is outside this checkpoint
  - Ensure all tests pass, ask the user if questions arise.

## Notes

- **Optional sub-tasks.** No sub-task is marked optional (`*`). Every sub-task was checked against the Verification lines of `requirements.md`: each check that a Verification line names, each sub-task that is the only check of a criterion, and each A1 proof, A2 model check, A3 per-run check, canary, fuzz target and mutation gate is required, because `ci/traceability` fails for an in-scope row whose artifact is missing. The dp-shell adapter tests (1.6) and the status-report rendering test (16.5) back checks that R1.5 and R1.7 now name. The umbrella property tests of Properties 6, 8, 9, 21, 22, 38 and 39 and the pretty-printer snapshot test (3.6) are not named by a Verification line on their own and stay required as well.
- **Switch step.** Switching a row to in scope means, in one commit: set the row's scope status in `docs/traceability.toml`; regenerate `docs/traceability.md` (R7.11 criterion 5); add `tools/purity-check/registry.toml` entries, with cases in `crates/dp-core/tests/determinism.rs`, for the decision functions of R7.3 criterion 1 that serve the row (R7.3 criterion 4); and, for a Soundness-critical row, regenerate `tools/mutants/targets.toml` from the `functions` fields (R7.13 criterion 6). Sub-tasks that perform a switch step write these shared files, so the dependency graph puts them in different waves.
- **Scope switching.** `requirements.md` (R7.11 criterion 12 and its Scope switching section) fails a deferred row whose artifacts all exist, so each row switches in the sub-task that adds the last artifact its Verification lines name: stage 1: R7.11 and R7.13 (2.2), R7.9 (2.7), R7.3 (4.9), R7.12 (9.4), R2.3 (9.5); stage 2: none; stage 3: R2.1 (17.1), R1.6 (17.5), R1.3 and R1.7 (17.2), R1.5 (17.4), R1.1 (17.7); stage 4: R7.2 (19.8); stage 5: R7.5 (23.1), R5.4, R7.7 and R7.8 (23.4), R5.3 (23.2); stage 6: R7.10 (26.8), R3.3 (26.6), R3.6 (28.7), R3.2, R3.4, R4.1 and R7.1 (28.8), R3.5 and R5.2 (29.3); stage 7: R4.3 (31.6); stage 8: R1.2, R1.4, R2.2, R3.1, R4.2, R4.4, R5.1, R5.5 and R7.6 (35.3), R6.2 (35.4), R7.4 (35.5), R6.3 and R6.4 (35.7); outside the plan: R6.1, which switches in the commit that adds a filled `eval/rq/corpus.toml` (checkpoint 13). design.md's Delivery Plan sentence about switching at stage start disagrees with requirements.md R7.11 and should be updated.
- **Rows that switch outside their Initial Traceability Table stage.** R2.3 switches in stage 1 and R2.1 in stage 3, not stage 4, because every artifact path that their Verification lines name exists earlier; R6.1 waits for `eval/rq/corpus.toml`. Because an artifact path can be a directory, or a file that later tasks extend, a row can be in scope before every check that its Verification lines describe has been written (for example R2.1 before tasks 19.1 to 19.3); the named CI jobs gate those checks from the commit that adds them. Checks of deferred rows still run in their CI jobs from the stage that writes them. Each stage's self-test sub-task (10.4, 12.8, 17.10, 19.11, 23.15, 29.6, 33.3, 35.10) seeds mutations for the rows that stage switched.
- **Format registry.** R7.10 criterion 7 fails on an exchanged format without a registry entry whatever the scope status of its requirements, which read literally fails `ci/traceability` until the last format (report provenance entries, stage 8) is registered. Task 2.2 therefore checks on every commit that each registry entry names an existing grammar file, codec module, round-trip test and fuzz target, and applies the missing-entry part once a requirement that R7.10's format list cites for the format is in scope (R7.10 itself for `dispatch`, which cites none). Each format's entry is added in the sub-task that adds the last of its four artifacts, before the switch of any requirement it cites. This is an interpretation: requirements.md R7.10 criterion 7 should state the same scope rule, or the user may choose another one.
- **TBD values.** Every numeric parameter is configuration named `<TBD-n>`, including `<TBD-46>`, the number of trace records each component keeps under the bounded tracing retention setting. TLA+, simulation, smoke and fixture configurations use test values that are marked as not proposals.
- **CI corpus.** Until an eligible `sched/eval` corpus run exists, differential tests read the bootstrap CI corpus of task 12.7, which is generated with the smoke flag and is never eligible evidence.
- **Generators.** dp-testkit declares every generator module in task 1.7; the task that first needs a generator fills it, and later tasks only extend it in later waves.

## Task Dependency Graph

```json
{
  "waves": [
    { "id": 0, "tasks": ["1.1"] },
    { "id": 1, "tasks": ["1.2", "1.4", "1.5", "1.7"] },
    { "id": 2, "tasks": ["1.3", "1.6", "2.1", "2.6", "2.8", "3.1"] },
    { "id": 3, "tasks": ["2.2", "2.4", "3.2"] },
    { "id": 4, "tasks": ["2.3", "2.7", "2.9", "2.10", "3.3", "3.6", "4.1"] },
    { "id": 5, "tasks": ["2.5", "3.4", "3.5", "4.2", "4.4", "4.5", "5.1", "5.2", "8.1"] },
    { "id": 6, "tasks": ["4.3", "4.11", "5.3", "8.2"] },
    { "id": 7, "tasks": ["4.9", "6.1", "8.3"] },
    { "id": 8, "tasks": ["4.6", "4.7", "4.8", "6.2", "6.3", "8.4"] },
    { "id": 9, "tasks": ["4.10", "6.4"] },
    { "id": 10, "tasks": ["6.5", "7.1"] },
    { "id": 11, "tasks": ["7.2", "9.1", "10.1"] },
    { "id": 12, "tasks": ["9.2", "9.4", "10.2", "10.3"] },
    { "id": 13, "tasks": ["9.3", "9.5", "9.6"] },
    { "id": 14, "tasks": ["10.4"] },
    { "id": 15, "tasks": ["12.1"] },
    { "id": 16, "tasks": ["12.2"] },
    { "id": 17, "tasks": ["12.3", "12.5"] },
    { "id": 18, "tasks": ["12.4", "12.7"] },
    { "id": 19, "tasks": ["12.6", "12.8"] },
    { "id": 20, "tasks": ["14.1", "15.1", "15.4", "16.1"] },
    { "id": 21, "tasks": ["14.2", "15.2", "15.5", "15.6"] },
    { "id": 22, "tasks": ["15.3", "15.7", "15.10", "15.12", "16.6"] },
    { "id": 23, "tasks": ["15.8", "15.9", "15.11", "15.13", "16.2"] },
    { "id": 24, "tasks": ["16.3", "16.4"] },
    { "id": 25, "tasks": ["16.5", "17.1"] },
    { "id": 26, "tasks": ["17.3", "17.5", "17.9"] },
    { "id": 27, "tasks": ["17.2", "17.6"] },
    { "id": 28, "tasks": ["17.4", "17.8"] },
    { "id": 29, "tasks": ["17.7"] },
    { "id": 30, "tasks": ["17.10"] },
    { "id": 31, "tasks": ["19.1", "19.4"] },
    { "id": 32, "tasks": ["19.2", "19.3", "19.5"] },
    { "id": 33, "tasks": ["19.6", "19.7"] },
    { "id": 34, "tasks": ["19.8", "19.9", "19.10"] },
    { "id": 35, "tasks": ["19.11"] },
    { "id": 36, "tasks": ["21.1", "21.5", "22.1", "22.3", "23.3"] },
    { "id": 37, "tasks": ["21.2", "21.4", "22.2", "22.4", "22.5"] },
    { "id": 38, "tasks": ["21.3", "22.6", "23.1"] },
    { "id": 39, "tasks": ["23.4", "23.5"] },
    { "id": 40, "tasks": ["23.2", "23.7", "23.9", "23.16"] },
    { "id": 41, "tasks": ["23.6", "23.8", "23.10", "23.11", "23.12", "23.14"] },
    { "id": 42, "tasks": ["23.13"] },
    { "id": 43, "tasks": ["23.15"] },
    { "id": 44, "tasks": ["25.1", "25.2", "26.1", "27.1"] },
    { "id": 45, "tasks": ["25.3", "25.4", "26.2"] },
    { "id": 46, "tasks": ["25.5", "26.3", "26.4", "27.2"] },
    { "id": 47, "tasks": ["26.5", "27.3", "27.5", "28.13"] },
    { "id": 48, "tasks": ["26.7", "26.8", "27.4"] },
    { "id": 49, "tasks": ["26.6", "27.6", "28.1", "28.2"] },
    { "id": 50, "tasks": ["28.3", "28.4"] },
    { "id": 51, "tasks": ["28.5", "28.6", "28.7", "28.9", "28.10", "28.12"] },
    { "id": 52, "tasks": ["28.8", "28.11"] },
    { "id": 53, "tasks": ["29.1", "29.2"] },
    { "id": 54, "tasks": ["29.5", "29.7"] },
    { "id": 55, "tasks": ["29.3", "29.4"] },
    { "id": 56, "tasks": ["29.6"] },
    { "id": 57, "tasks": ["31.1", "31.2", "32.1"] },
    { "id": 58, "tasks": ["31.3", "31.4", "31.5", "32.2"] },
    { "id": 59, "tasks": ["31.6", "31.7", "32.3", "32.4"] },
    { "id": 60, "tasks": ["32.5", "32.6", "32.7", "33.1"] },
    { "id": 61, "tasks": ["33.2"] },
    { "id": 62, "tasks": ["33.3"] },
    { "id": 63, "tasks": ["35.1"] },
    { "id": 64, "tasks": ["35.2"] },
    { "id": 65, "tasks": ["35.3", "35.6"] },
    { "id": 66, "tasks": ["35.4", "35.8"] },
    { "id": 67, "tasks": ["35.5", "35.9"] },
    { "id": 68, "tasks": ["35.7"] },
    { "id": 69, "tasks": ["35.10"] }
  ]
}
```
