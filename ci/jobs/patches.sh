#!/bin/sh
# ci/patches (R7.9): every patch under patches/ has its header, applies to
# the pinned upstream version and builds, the patched why3find passes its
# harness against the unpatched one with real provers, and the patched
# solvers pass the harness of the Lemma channel against the unpatched ones.
#
# Run from the repository root inside `nix develop .#ci`.
set -eu

# The static part: headers, sizes and Lock_File entries of the patches.
cargo run --quiet -p patch-check

# Building applies each patch to the pinned source; an apply or build error
# fails here.
patched=$(nix build .#why3find-dispatch --no-link --print-out-paths)
unpatched=$(nix build .#why3find --no-link --print-out-paths)
nix build .#creusot --no-link
z3=$(nix build .#z3 --no-link --print-out-paths | head -1)
cvc5=$(nix build .#cvc5 --no-link --print-out-paths | head -1)
why3=$(nix build .#why3 --no-link --print-out-paths | head -1)
python=$(nix build .#python --no-link --print-out-paths)

# The Sharing_Solvers: each speaks the solver channel over a real socket,
# uses what arrives, and answers as the unpatched solver without it.
cvc5_sharing=$(nix build .#cvc5-sharing --no-link --print-out-paths | head -1)
z3_sharing=$(nix build .#z3-sharing --no-link --print-out-paths | head -1)
"$python/bin/python3" patches/test/lemma_channel_harness.py \
  --patched "$cvc5_sharing/bin/cvc5" --baseline "$cvc5/bin/cvc5"
"$python/bin/python3" patches/test/lemma_channel_harness.py \
  --patched "$z3_sharing/bin/z3" --baseline "$z3/bin/z3"

project=$(mktemp -d)
trap 'rm -rf "$project"' EXIT
cat > "$project/arith.mlw" <<'MLW'
module Arith
  use int.Int

  let rec function sum (n: int) : int
    requires { n >= 0 }
    variant { n }
    ensures { 2 * result = n * (n + 1) }
  = if n = 0 then 0 else n + sum (n - 1)

  goal Easy: forall x y: int. x + y = y + x

  goal Split: (forall x: int. x * 0 = 0) /\ (forall a b: int. a < b -> a + 1 <= b)

  goal Wrong: forall x: int. x * x > x
end
MLW
echo '{ "fast": 0.2, "time": 1.0, "depth": 4, "packages": [], "provers": [ "z3", "cvc5" ], "tactics": [ "split_vc" ], "drivers": [], "warnoff": [] }' \
  > "$project/why3find.json"

PATH="$z3/bin:$cvc5/bin:$why3/bin:$PATH" "$python/bin/python3" \
  patches/why3find/test/dispatch_harness.py \
  --patched "$patched/bin/why3find" --baseline "$unpatched/bin/why3find" \
  "$project" arith.mlw
