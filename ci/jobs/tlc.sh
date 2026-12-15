#!/bin/sh
# ci/tlc (R1.5): TLC checks every specification under verification/tla that
# has a configuration next to it. `<Spec>.cfg` and `<Spec>.<case>.cfg` are
# configurations of `<Spec>.tla`.
#
# Run from the repository root inside `nix develop .#ci`.
set -eu

cd verification/tla
checked=0
for cfg in *.cfg; do
  spec=${cfg%%.*}.tla
  echo "ci/tlc: $cfg"
  out=$(tlc -workers auto -deadlock "$spec" -config "$cfg" 2>&1) || true
  echo "$out" | grep -E 'states generated, .* 0 states left|No error|Error' || true
  if ! echo "$out" | grep -q 'Model checking completed. No error has been found.'; then
    echo "$out" | tail -40
    echo "ci/tlc: $cfg failed" >&2
    exit 1
  fi
  checked=$((checked + 1))
done
rm -rf states
[ "$checked" -gt 0 ] || { echo "ci/tlc: no configuration found" >&2; exit 1; }
