#!/bin/sh
# ci/kani (R7.3): the Kani harnesses of verification/kani/, which are
# modules of dp-core under cfg(kani). Every harness must be verified, and
# none may be missing from the run.
#
# Run from the repository root in a shell with Kani (`nix develop`).
set -eu

expected=$(cat verification/kani/*.rs | grep -c '^#\[kani::proof\]')
# Not `out`: a Nix shell exports that name, and an environment that holds the
# whole report is too large to start another program.
report=$(cargo kani -p dp-core 2>&1) || { echo "$report" | tail -40; exit 1; }
echo "$report" | grep -E '^(Checking harness|VERIFICATION|Complete)' 
echo "$report" | grep -q "^Complete - $expected successfully verified harnesses, 0 failures, $expected total" || {
  echo "ci/kani: not every one of the $expected harnesses was verified" >&2
  exit 1
}
