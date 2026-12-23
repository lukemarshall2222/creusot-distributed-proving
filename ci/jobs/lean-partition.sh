#!/bin/sh
# ci/lean-partition (R3.5, P3.5.1, P3.5.6, P3.5.9; R5.2, P5.2.7): the
# partition theorems, which have a Lean target of their own so that
# ci/lean does not depend on them. The target builds, `Partition.lean`
# has no `sorry`, and `partition_sound`, `split_tree_covers`,
# `compose_partition_sound`, `verdict_sound_partition` and
# `verdict_sound_partitioned` have no axioms beyond those of Lean's logic.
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
theorems="partition_sound split_tree_covers compose_partition_sound verdict_sound_partition verdict_sound_partitioned"
names="partition_sound|split_tree_covers|compose_partition_sound|verdict_sound_partition|verdict_sound_partitioned"
{
  echo 'import DP.Partition'
  for theorem in $theorems; do echo "#print axioms DP.$theorem"; done
} > "$audit.lean"
lake env lean "$audit.lean" > "$audit" 2>&1 || { cat "$audit"; exit 1; }
cat "$audit"
for theorem in $theorems; do
  grep -q "DP.$theorem'* " "$audit" || { echo "ci/lean-partition: no axiom report for $theorem" >&2; exit 1; }
done
# Every word of the report is a theorem that was asked about, a word of
# Lean's sentence, or one of the three axioms. A name with a character
# outside letters, digits, `_`, `.` and `'` is refused with the rest.
if tr -d '[],' < "$audit" | tr ' ' '\n' | grep -v '^$' \
    | grep -vE "^('?DP\.($names)'?|depends|does|not|depend|on|any|axioms|axioms:|propext|Classical\.choice|Quot\.sound)$"; then
  echo "ci/lean-partition: an axiom outside propext, Classical.choice and Quot.sound" >&2
  exit 1
fi
rm -f "$audit" "$audit.lean"
