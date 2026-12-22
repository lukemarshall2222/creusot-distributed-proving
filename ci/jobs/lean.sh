#!/bin/sh
# ci/lean (R7.1, P7.1.2): the Lean library builds, `verdict_sound`,
# `certified_sound`, `final_label_sound`, `verdict_stable`, `compose_sound`
# (P5.2.1), `certifiable` (P7.1.8), `pass_sound`, `canon_injective`
# (P4.1.1, with its forms for Assertions and for the names of the
# reference), `canon_equisat` (P4.1.4), `admission_sound`,
# `admission_sound_seq`, `partition_local` (P3.4.1, P3.4.8, P3.4.9) and
# the model sanity checks `model_defined_symbols` and
# `model_div_zero_unspecified` are proved without `sorry` and
# without axioms beyond those of Lean's logic, `Verdict.lean` depends on
# the model and the trace alone, and the Rust decision functions and the
# Canonicalizer agree with the executable Lean references.
#
# Run from the repository root inside a shell with Lean and cargo.
set -eu

cd proofs/lean
lake build

# No `sorry` in the sources: Lean would only warn.
if grep -n 'sorry' DP/*.lean DP/Ref/*.lean; then
  echo "ci/lean: a proof is left open" >&2
  exit 1
fi

# The theorems rest on nothing but Lean's own axioms.
audit=$(mktemp)
theorems="verdict_sound certified_sound final_label_sound verdict_stable compose_sound certifiable pass_sound Canon.canon_injective Canon.canon_injective_assertions Canon.assign_injective Canon.canon_equisat Admission.admission_sound Admission.admission_sound_seq Admission.partition_local Sanity.model_defined_symbols Sanity.model_div_zero_unspecified"
{
  echo 'import DP'
  for theorem in $theorems; do echo "#print axioms DP.$theorem"; done
} > "$audit.lean"
lake env lean "$audit.lean" > "$audit" 2>&1 || { cat "$audit"; exit 1; }
cat "$audit"
for theorem in $theorems; do
  grep -q "DP.$theorem" "$audit" || { echo "ci/lean: no axiom report for $theorem" >&2; exit 1; }
done
if tr -d '[],\n' < "$audit" | tr ' ' '\n' | grep -E '^[A-Za-z_.]+$' \
    | grep -vE "^(DP\.(verdict_sound|certified_sound|final_label_sound|verdict_stable|compose_sound|certifiable|pass_sound|Canon\.canon_injective|Canon\.canon_injective_assertions|Canon\.assign_injective|Canon\.canon_equisat|Admission\.admission_sound|Admission\.admission_sound_seq|Admission\.partition_local|Sanity\.model_defined_symbols|Sanity\.model_div_zero_unspecified)|depends|does|not|depend|on|any|axioms|axioms:|'DP\.(verdict_sound|certified_sound|final_label_sound|verdict_stable|compose_sound|certifiable|pass_sound|Canon\.canon_injective|Canon\.canon_injective_assertions|Canon\.assign_injective|Canon\.canon_equisat|Admission\.admission_sound|Admission\.admission_sound_seq|Admission\.partition_local|Sanity\.model_defined_symbols|Sanity\.model_div_zero_unspecified)'|propext|Classical\.choice|Quot\.sound)$"; then
  echo "ci/lean: an axiom outside propext, Classical.choice and Quot.sound" >&2
  exit 1
fi
rm -f "$audit" "$audit.lean"

# The library is every DP/*.lean except Partition.lean, which has a target
# of its own (ci/lean-partition): DP.lean imports exactly these.
expected=$(for file in DP/*.lean; do
  module=$(basename "$file" .lean)
  [ "$module" = Partition ] || echo "DP.$module"
done | sort)
listed=$(sed -n 's/^import \(DP\.[A-Za-z0-9_.]*\)$/\1/p' DP.lean | sort)
if [ "$expected" != "$listed" ]; then
  echo "ci/lean: DP.lean does not import exactly the files of DP/ without Partition.lean" >&2
  echo "files: $expected" | tr '\n' ' ' >&2; echo >&2
  echo "imports: $listed" | tr '\n' ' ' >&2; echo >&2
  exit 1
fi
for root in DP DP.Ref.Main; do
  closure=$(sh imports.sh "$root")
  if echo "$closure" | grep -x 'DP\.Partition'; then
    echo "ci/lean: $root depends on Partition.lean" >&2
    exit 1
  fi
done

# P7.1.2: `verdict_sound` is no consequence of the sharing theorems.
# `Verdict.lean` imports the model and the trace alone, and through them
# none of the files of the other theorems.
if grep -E '^((public|private|meta) +)*import ' DP/Verdict.lean | grep -vE '^import DP\.(Trace|Model)$'; then
  echo "ci/lean: Verdict.lean imports more than the model and the trace" >&2
  exit 1
fi
closure=$(sh imports.sh DP.Verdict)
echo "ci/lean: Verdict.lean depends on:" $closure
for needed in DP.Verdict DP.Trace DP.Model; do
  echo "$closure" | grep -qx "$needed" || { echo "ci/lean: the imports of Verdict.lean were not read" >&2; exit 1; }
done
if echo "$closure" \
    | grep -xE 'DP\.(Admission|Canon|Hints|Proof|Compose|Partition|Certifiable)'; then
  echo "ci/lean: the imports of Verdict.lean reach a file that verdict_sound may not depend on" >&2
  exit 1
fi

# The differential test of the Rust functions against the references.
cd ../..
DP_LEAN_REF="$PWD/proofs/lean/.lake/build/bin/dp-lean-ref" cargo test -p dp-diff --test label_lean_vs_rust --test compose_lean_vs_rust --test canon_lean_vs_rust --test admission_lean_vs_rust
