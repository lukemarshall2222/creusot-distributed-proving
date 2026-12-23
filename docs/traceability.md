# Traceability

Generated from `docs/traceability.toml` by `traceability-check --write`; do not edit.

Levels are the assurance levels of the row's Verification lines; trust items are those that its Trust subsection cites, which `docs/tcb.md` explains.

| Requirement | Class | Scope | Properties | Functions | Levels | Jobs | Trust items | Artifacts that exist | Missing artifacts |
|---|---|---|---|---|---|---|---|---|---|
| R1.1 | Functional | in scope | 10 |  | A4 | `ci/integration-cluster`, `ci/diff`, `ci/test`, `ci/sim` | AS-2, AS-3, AS-4, AS-33, NG-7 | 8 of 8 |  |
| R1.2 | Performance | deferred | 7 |  | A1, A2, A4, A5 | `ci/creusot`, `ci/tlc`, `ci/test`, `ci/sim`, `ci/integration-cluster`, `sched/eval` | NG-3, AS-22 | 5 of 6 | `eval/scripts/rq7_escalation/` |
| R1.3 | Soundness-critical | in scope | 11 | `accept_result` | A1, A3, A4 | `ci/creusot`, `ci/sim`, `ci/canaries`, `ci/test`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `sched/sim-nightly`, `sched/mutants-weekly` | TB-1, TB-2, TB-13, AS-9, AS-3, AS-37, TB-23, NG-7 | 7 of 7 |  |
| R1.4 | Robustness | deferred | 6 |  | A2, A4, A5 | `ci/test`, `ci/kani`, `ci/integration-cluster`, `ci/sim`, `sched/eval` | AS-4, AS-20, AS-21, AS-39 | 4 of 5 | `eval/scripts/rq6_instability/` |
| R1.5 | Liveness | in scope | 15 |  | A2, A4 | `ci/tlc`, `sched/apalache-nightly`, `ci/trace-validation`, `ci/kani`, `ci/sim`, `sched/sim-nightly`, `ci/integration-cluster`, `ci/test` | F1, F4, F3, AS-14, AS-21, TB-7, TB-8 | 9 of 9 |  |
| R1.6 | Robustness | in scope | 15 |  | A2, A4 | `ci/tlc`, `sched/apalache-nightly`, `ci/sim`, `sched/sim-nightly`, `ci/test`, `ci/integration-cluster` | F1, F3, NG-8, AS-3 | 5 of 5 |  |
| R1.7 | Functional | in scope | 10 |  | A2, A4 | `ci/tlc`, `ci/test`, `ci/integration-cluster`, `ci/sim` | TB-13, AS-3, NG-7 | 6 of 6 |  |
| R2.1 | Functional | in scope | 5 |  | A4 | `ci/test`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `ci/integration-cluster`, `ci/sim` | TB-12 | 4 of 4 |  |
| R2.2 | Performance | deferred | 19 |  | A1, A2, A4, A5 | `ci/creusot`, `ci/tlc`, `sched/apalache-nightly`, `ci/test`, `ci/sim`, `sched/sim-nightly`, `ci/integration-cluster`, `sched/eval` | F1, F4 | 7 of 8 | `eval/scripts/rq2_portfolio/` |
| R2.3 | Functional | in scope | 6 |  | A4 | `ci/test`, `ci/integration-cluster`, `ci/replay`, `ci/diff` | AS-19 | 4 of 4 |  |
| R3.1 | Performance | deferred | 15 |  | A2, A4, A5 | `ci/tlc`, `ci/test`, `ci/diff`, `ci/sim`, `sched/sim-nightly`, `sched/eval` | AS-7, AS-10, NG-8, NG-7, TB-2 | 8 of 9 | `eval/scripts/rq3_within_goal/` |
| R3.2 | Soundness-critical | in scope | 9 | `admit`, `compose_plan` | A1, A3, A4 | `ci/creusot`, `ci/lean`, `ci/certs`, `ci/canaries`, `ci/test`, `ci/fuzz-smoke`, `ci/sim`, `sched/mutants-weekly`, `ci/integration-cluster`, `ci/replay` | TB-3, TB-11, AS-30, AS-23, AS-24, AS-11, TB-2 | 15 of 15 |  |
| R3.3 | Soundness-critical | in scope | 6 | `hygiene_ok` | A1, A2, A3, A4 | `ci/creusot`, `ci/lean`, `ci/certs`, `ci/canaries`, `ci/kani`, `ci/test`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `sched/mutants-weekly` | TB-14, TB-3, TB-11, AS-30, AS-40 | 9 of 9 |  |
| R3.4 | Soundness-critical | in scope | 13 | `admit` | A1, A3, A4 | `ci/lean`, `ci/creusot`, `ci/certs`, `ci/canaries`, `ci/diff`, `ci/test`, `ci/sim`, `sched/mutants-weekly` | TB-5, AS-12, TB-1, TB-3, TB-11, AS-30 | 10 of 10 |  |
| R3.5 | Soundness-critical | deferred | 10 | `accept_result`, `compose_plan`, `label` | A1, A3, A4 | `ci/lean-partition`, `ci/lean`, `ci/certs`, `ci/sim`, `ci/canaries`, `ci/creusot`, `ci/test`, `sched/mutants-weekly` | TB-3, AS-6 | 7 of 11 | `proofs/lean/DP/Partition.lean`, `crates/dp-cert/src/partition.rs`, `crates/dp-cert/tests/prop_partition.rs`, `tests/canaries/partition/` |
| R3.6 | Robustness | in scope | 6 |  | A2, A4 | `ci/kani`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `ci/test`, `ci/sim`, `sched/sim-nightly` |  | 5 of 5 |  |
| R4.1 | Soundness-critical | in scope | 20 | `canonicalize`, `admit` | A1, A3, A4 | `ci/lean`, `ci/creusot`, `ci/certs`, `ci/canaries`, `ci/test`, `ci/diff`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `ci/sim`, `sched/mutants-weekly` | TB-1, AS-9, AS-24, AS-27, AS-26, AS-25 | 14 of 14 |  |
| R4.2 | Performance | deferred | 8 |  | A1, A2, A4, A5 | `ci/tlc`, `ci/lean`, `ci/creusot`, `ci/test`, `ci/diff`, `ci/integration-cluster`, `ci/canaries`, `sched/eval` | AS-29, AS-11 | 5 of 8 | `crates/dp-core/tests/prop_scope.rs`, `tests/diff/cross_goal_on_off/`, `eval/scripts/rq4_cross_goal/` |
| R4.3 | Soundness-critical | deferred | 6 | `is_ground_lemma`, `hygiene_ok`, `admit` | A1, A3, A4 | `ci/lean`, `ci/creusot`, `ci/certs`, `ci/canaries`, `ci/test`, `ci/diff`, `sched/mutants-weekly` | AS-12, AS-27 | 6 of 8 | `crates/dp-core/tests/prop_ground.rs`, `tests/diff/cross_goal_on_off/` |
| R4.4 | Soundness-critical | deferred | 13 | `admit_hint`, `instantiate` | A1, A2, A3, A4, A5 | `ci/lean`, `ci/creusot`, `ci/certs`, `ci/canaries`, `ci/kani`, `ci/test`, `ci/diff`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `ci/sim`, `sched/mutants-weekly`, `sched/eval` | AS-8, AS-28, AS-6, AS-12, AS-40 | 8 of 15 | `proofs/lean/DP/Hints.lean`, `crates/dp-core/src/hints.rs`, `crates/dp-core/tests/prop_hints.rs`, `tests/diff/hints_lean_vs_rust/`, `tests/diff/hints_on_off/`, `fuzz/hint_parser/`, `eval/scripts/rq4_cross_goal/` |
| R5.1 | Soundness-critical | deferred | 12 | `oblig`, `import_closure` | A1, A2, A3, A4, A5 | `ci/creusot`, `ci/certs`, `ci/tlc`, `ci/test`, `ci/sim`, `sched/sim-nightly`, `sched/mutants-weekly`, `sched/eval` | AS-5, AS-34, AS-36 | 7 of 8 | `eval/scripts/rq5_certificates/` |
| R5.2 | Soundness-critical | deferred | 15 | `compose_plan`, `fragment_ok` | A1, A3, A4 | `ci/lean`, `ci/creusot`, `ci/certs`, `ci/canaries`, `ci/test`, `ci/diff`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `sched/mutants-weekly` | AS-6, AS-23, AS-34, AS-36, AS-12, TB-3 | 12 of 13 | `crates/dp-cert/tests/prop_partition.rs` |
| R5.3 | Soundness-critical | in scope | 13 | `label_from_checker_output`, `fragment_ok`, `label` | A1, A3, A4 | `ci/certs`, `ci/canaries`, `ci/creusot`, `ci/test`, `ci/diff`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `sched/mutants-weekly` | TB-3, TB-11, AS-6, AS-23, AS-30, AS-38 | 10 of 10 |  |
| R5.4 | Functional | in scope | 8 |  | A2, A4 | `ci/tlc`, `ci/test`, `ci/fuzz-smoke`, `ci/replay`, `ci/integration-cluster`, `ci/certs` | TB-1 | 7 of 7 |  |
| R5.5 | Soundness-critical | deferred | 7 | `label` | A1, A3, A4, A5 | `ci/creusot`, `ci/certs`, `ci/test`, `ci/diff`, `ci/integration-cluster`, `ci/canaries`, `sched/mutants-weekly`, `sched/eval` | TB-3, TB-11, NG-1, NG-2, NG-4, AS-12 | 7 of 8 | `eval/scripts/rq5_certificates/` |
| R6.1 | Functional | deferred | 7 |  | A4, A5 | `ci/corpus-check`, `sched/eval`, `ci/diff`, `ci/test`, `ci/fuzz-smoke` | AS-15, AS-16, AS-17, NG-11 | 5 of 6 | `eval/rq/corpus.toml` |
| R6.2 | Performance | deferred | 11 |  | A4, A5 | `sched/eval`, `ci/eval-smoke`, `ci/eval-report` | NG-11, TB-21, AS-39 | 2 of 11 | `eval/scripts/rq1_distribution/`, `eval/scripts/rq2_portfolio/`, `eval/scripts/rq3_within_goal/`, `eval/scripts/rq4_cross_goal/`, `eval/scripts/rq5_certificates/`, `eval/scripts/rq6_instability/`, `eval/scripts/rq7_escalation/`, `eval/rq/corpus.toml`, `eval/tests/metrics/` |
| R6.3 | Performance | deferred | 13 |  | A4, A5 | `sched/eval`, `ci/eval-smoke`, `ci/eval-report`, `ci/test` | AS-17, TB-20, NG-11 | 4 of 6 | `eval/report/check/`, `eval/tests/canary_gate/` |
| R6.4 | Performance | deferred | 11 |  | A4, A5 | `ci/eval-report`, `sched/eval` | TB-15 | 0 of 3 | `eval/report/`, `eval/report/check/`, `eval/tests/report_check/` |
| R7.1 | Soundness-critical | in scope | 8 | `label`, `record_verdict`, `accept_result` | A1, A3, A4 | `ci/lean`, `ci/creusot`, `ci/sim`, `ci/canaries`, `ci/certs`, `ci/test`, `ci/diff`, `sched/canaries-full`, `sched/sim-nightly`, `sched/mutants-weekly` | NG-3, NG-7, TB-12, TB-22, TB-3, TB-11, NG-2, NG-1, TB-5, TB-6, NG-4, TB-9, TB-1, TB-2, TB-10, AS-12, AS-30 | 12 of 12 |  |
| R7.2 | Soundness-critical | in scope | 9 | `decode_label`, `most_informative`, `classify` | A1, A3, A4 | `ci/creusot`, `ci/replay`, `ci/test`, `ci/fuzz-smoke`, `ci/diff`, `ci/integration-cluster` | AS-19, AS-31 | 10 of 10 |  |
| R7.3 | Process | in scope | 4 |  | A1, A2, A4 | `ci/purity`, `ci/creusot`, `ci/kani`, `ci/test`, `sched/mutants-weekly` | AS-13, TB-6, TB-7 | 6 of 6 |  |
| R7.4 | Soundness-critical | deferred | 10 |  | A3, A4 | `ci/canaries`, `sched/canaries-full`, `ci/certs`, `ci/eval-smoke`, `sched/mutants-weekly` | AS-18, TB-3 | 6 of 7 | `eval/tests/canary_gate/` |
| R7.5 | Soundness-critical | in scope | 10 | `encode_key` | A1, A2, A3, A4 | `ci/creusot`, `ci/kani`, `ci/sim`, `ci/certs`, `ci/test`, `ci/diff`, `ci/canaries`, `sched/mutants-weekly` | TB-10, TB-1, AS-35 | 9 of 9 |  |
| R7.6 | Soundness-critical | deferred | 8 |  | A3, A4, A5 | `ci/integration-cluster`, `ci/replay`, `sched/mutants-weekly`, `sched/eval` | NG-3, TB-3, TB-11, AS-17, AS-20, AS-30 | 4 of 5 | `eval/scripts/rq6_instability/` |
| R7.7 | Process | in scope | 6 |  | A4 | `ci/repro-build`, `ci/patches`, `ci/integration-cluster`, `ci/certs`, `ci/test` | TB-16, TB-17, TB-22 | 5 of 5 |  |
| R7.8 | Process | in scope | 6 |  | A4 | `ci/tcb-check`, `ci/test`, `ci/certs` |  | 4 of 4 |  |
| R7.9 | Process | in scope | 2 |  | A4 | `ci/patches` | AS-37, AS-2 | 1 of 1 |  |
| R7.10 | Soundness-critical | in scope | 9 | `canonical_check` | A2, A3, A4 | `ci/sim`, `ci/canaries`, `ci/replay`, `ci/certs`, `ci/kani`, `ci/test`, `ci/fuzz-smoke`, `sched/fuzz-nightly`, `ci/diff`, `ci/traceability` | TB-14, TB-3 | 9 of 9 |  |
| R7.11 | Process | in scope | 11 |  | A4 | `ci/traceability` | TB-18 | 2 of 2 |  |
| R7.12 | Functional | in scope | 3 |  | A4 | `ci/diff` | AS-17, AS-37 | 1 of 1 |  |
| R7.13 | Process | in scope | 6 |  | A4 | `sched/mutants-weekly`, `ci/traceability` | TB-19, AS-32 | 5 of 5 |  |
