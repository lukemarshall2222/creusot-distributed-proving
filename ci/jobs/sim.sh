#!/bin/sh
# ci/sim (R1.5, R1.6): the real shells on the simulated network: normal
# Sessions, the fault schedules, two Sessions, the adversarial Coordinator and
# the determinism of a run. Every scenario of tests/sim is a test target; the
# files without tests are modules of the harness (lib.rs). The event traces
# stay in target/traces/sim, where ci/trace-validation reads them.
set -eu
for scenario in tests/sim/*.rs tests/sim/*/main.rs; do
  path=${scenario#tests/sim/}
  [ "$path" = lib.rs ] && continue
  grep -q "^\(pub \)\{0,1\}mod $(basename "$path" .rs);" tests/sim/lib.rs && continue
  grep -q "path = \"$path\"" tests/sim/Cargo.toml || { echo "ci/sim: $scenario is no test target" >&2; exit 1; }
done
rm -rf target/traces/sim
DP_TRACES=$(pwd)/target/traces/sim cargo test -p dp-sim
