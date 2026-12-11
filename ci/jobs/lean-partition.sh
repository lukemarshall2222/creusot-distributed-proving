#!/bin/sh
# ci/lean-partition (R3.5, P3.5.9): the partitioned soundness theorem,
# which has a Lean target of its own so that ci/lean does not depend on
# it. The target builds, `Partition.lean` has no `sorry`, and
# `verdict_sound_partition` has no axioms beyond those of Lean's logic.
#
# Run from the repository root inside a shell with Lean.
set -eu
[ -f proofs/lean/DP/Partition.lean ] || { echo "ci/lean-partition: no inputs yet (proofs/lean/DP/Partition.lean); nothing was checked" >&2; exit 0; }
cd proofs/lean
lake build DPPartition

if grep -n 'sorry' DP/Partition.lean; then
  echo "ci/lean-partition: a proof is left open" >&2
  exit 1
fi

audit=$(mktemp)
printf 'import DP.Partition\n#print axioms DP.verdict_sound_partition\n' > "$audit.lean"
lake env lean "$audit.lean" > "$audit" 2>&1 || { cat "$audit"; exit 1; }
cat "$audit"
grep -q "DP.verdict_sound_partition" "$audit" || { echo "ci/lean-partition: no axiom report for verdict_sound_partition" >&2; exit 1; }
if tr -d "[],\n'" < "$audit" | tr ' ' '\n' | grep -E '^[A-Za-z_.]+$' \
    | grep -vE "^(DP\.verdict_sound_partition|depends|does|not|depend|on|any|axioms|axioms:|propext|Classical\.choice|Quot\.sound)$"; then
  echo "ci/lean-partition: an axiom outside propext, Classical.choice and Quot.sound" >&2
  exit 1
fi
rm -f "$audit" "$audit.lean"
