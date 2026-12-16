#!/bin/sh
# ci/integration-cluster (R1): a Coordinator, Workers and the Front_End as
# processes on one machine, with real provers and with stand-ins that ignore
# their termination and start processes of their own. The event traces stay in
# target/traces/integration for ci/trace-validation, and the projects of
# honest Sessions in target/sessions/cluster for ci/replay.
set -eu
. ci/jobs/common.sh
for file in tests/integration/cluster/*.rs tests/integration/config/*.rs tests/integration/fast_pass/*.rs; do
  name=$(basename "$file" .rs)
  [ "$name" = main ] || grep -q "^mod $name;" tests/integration/cluster/main.rs || {
    echo "ci/integration-cluster: $file is no module of the suite" >&2; exit 1; }
done
rm -rf target/traces/integration target/sessions/cluster
export DP_TRACES="$(pwd)/target/traces/integration" DP_SESSIONS="$(pwd)/target/sessions/cluster"
# Each test runs several programs and solvers with time limits of a second.
cargo test -p dp-integration --test cluster -- --test-threads 4
