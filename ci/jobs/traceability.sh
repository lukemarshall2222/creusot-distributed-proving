#!/bin/sh
# ci/traceability (R7.11, R7.13): the Traceability_Table agrees with the
# requirements, with the files of the commit and with the jobs of the
# workflows; the functions of the Soundness-critical rows are mutation
# targets. The workflow starts this job after every other ci/ job.
#
# In a run of the CI system it also reads how the other jobs ended and the
# runs of the scheduled jobs (criteria 3 and 8). On a developer machine
# there is no run to ask about, and the tool says that this was not read.
set -eu
status=0
if [ -n "${GITHUB_RUN_ID:-}" ]; then
  outcomes=$(mktemp -d)
  python3 tools/traceability-check/fetch.py "$outcomes"
  cargo run --quiet -p traceability-check -- --outcomes "$outcomes" || status=1
  rm -rf "$outcomes"
else
  cargo run --quiet -p traceability-check || status=1
fi
cargo run --quiet -p mutants-gate -- --check || status=1
exit "$status"
