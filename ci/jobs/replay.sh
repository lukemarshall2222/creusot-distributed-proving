#!/bin/sh
# ci/replay (R7.6): dp-replay on the files of honest Sessions, those of
# ci/integration-cluster among them, and on tampered ones, where no network can be reached; and dp-replay has no
# networking code.
set -eu
. ci/jobs/common.sh
registered tests/replay tests/replay/Cargo.toml
# The Sessions of the Cluster that ci/integration-cluster kept.
[ -d target/sessions/cluster ] || ci/jobs/integration-cluster.sh
export DP_SESSIONS="$(pwd)/target/sessions/cluster"
cargo test -p dp-replay
# P7.6.3: the suite runs without a network. The tests are built first; then
# they, the Sessions and the replays that they start run in a network
# namespace of their own (Linux) or under a sandbox profile that denies
# every network operation (macOS). A test of the suite checks that no
# connection can be made.
cargo test -p dp-replay-tests --no-run
# Sockets in the file system stay: Why3 talks to its own prover server
# through one.
profile='(version 1)(allow default)(deny network*)(allow network* (local unix))(allow network* (remote unix))'
if [ "$(uname)" = Darwin ] && /usr/bin/sandbox-exec -p "$profile" /usr/bin/true 2>/dev/null; then
  CARGO_NET_OFFLINE=true DP_EXPECT_NO_NETWORK=1 /usr/bin/sandbox-exec -p "$profile" cargo test -p dp-replay-tests
elif unshare -rn true 2>/dev/null; then
  CARGO_NET_OFFLINE=true DP_EXPECT_NO_NETWORK=1 unshare -rn cargo test -p dp-replay-tests
else
  # Not a pass without saying so: the replays are checked, the absence of
  # a network is not.
  echo "ci/replay: NOTICE: no way to run without a network here (no unshare -rn); P7.6.3 was not checked" >&2
  cargo test -p dp-replay-tests
fi
# R7.6 criterion 1: it builds on its own without the `cluster` feature of
# dp-shell, which holds the transport.
if cargo tree -p dp-replay -e features --prefix none | grep -q 'dp-shell feature "cluster"'; then
  echo "ci/replay: dp-replay depends on the cluster feature of dp-shell" >&2
  exit 1
fi
cargo check -p dp-replay
