#!/bin/sh
# The DP modules that a module of proofs/lean imports, directly or through
# other modules, itself included: one per line.
#
#   sh imports.sh <module>     run inside proofs/lean
set -eu
todo="$1"
seen=""
while :; do
  set -- $todo
  [ $# -gt 0 ] || break
  module=$1
  shift
  todo="$*"
  case " $seen " in *" $module "*) continue ;; esac
  seen="$seen $module"
  file="$(echo "$module" | tr . /).lean"
  [ -f "$file" ] || continue
  imported=$(sed -nE 's/^((public|private|meta) +)*import +(all +)?(DP(\.[A-Za-z0-9_]+)*)[[:space:]]*$/\4/p' "$file" | tr '\n' ' ')
  todo="$todo $imported"
done
for module in $seen; do echo "$module"; done
