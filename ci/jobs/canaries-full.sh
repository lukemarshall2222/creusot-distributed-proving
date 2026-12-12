#!/bin/sh
# sched/canaries-full (R7.4 criterion 11): the canary harness with every
# mode, as ci/canaries, its property tests with more cases, and the
# Canary_Goals of the full corpus release. The full release is the
# directory DP_CORPUS_RELEASE, or eval/corpus/release when that exists;
# until there is one (it needs the pre-registered hardness measurement),
# the harness checks the CI corpus and this job says so. (More seeds per
# mode are not a setting of the harness yet.)
set -eu
. ci/jobs/common.sh
: "${DP_PROPTEST_FACTOR:=20}"
export DP_PROPTEST_FACTOR
if [ -z "${DP_CORPUS_RELEASE:-}" ] && [ -f eval/corpus/release/metadata.csexp ]; then
  DP_CORPUS_RELEASE=$PWD/eval/corpus/release
fi
if [ -n "${DP_CORPUS_RELEASE:-}" ]; then
  export DP_CORPUS_RELEASE
else
  echo "sched/canaries-full: no full corpus release yet; the Canary_Goals of the CI corpus are checked" >&2
fi
cargo test -p dp-canaries
