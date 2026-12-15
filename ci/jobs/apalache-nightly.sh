#!/bin/sh
# sched/apalache-nightly (R1.5): Apalache on the specifications that have
# an Apalache configuration next to them (`<Spec>.apalache.json`). Without
# one, no run is recorded: the rows that name this job stay pending.
#
# Each is checked twice with the same start and invariants: every run of
# `length` steps, as the configuration says, and random choices of
# DP_APALACHE_RUNS longer action sequences of DP_APALACHE_LENGTH steps, each
# with every value that its steps can take.
set -eu
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
found=0
for config in verification/tla/*.apalache.json; do
  [ -f "$config" ] || continue
  spec=${config%.apalache.json}.tla
  apalache-mc check --config-file="$config" --out-dir="$out" "$spec"
  apalache-mc simulate --config-file="$config" --out-dir="$out" \
    --max-run="${DP_APALACHE_RUNS:-200}" --length="${DP_APALACHE_LENGTH:-12}" "$spec"
  found=$((found + 1))
done
[ "$found" -gt 0 ] || { echo "sched/apalache-nightly: no inputs yet (verification/tla/*.apalache.json); no run is recorded" >&2; exit 78; }
