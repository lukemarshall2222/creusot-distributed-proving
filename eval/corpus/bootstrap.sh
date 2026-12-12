#!/bin/sh
# The bootstrap of the CI corpus (R6.1 criterion 10, plan task 12.7).
#
#     eval/corpus/bootstrap.sh WORKDIR
#
# Fetches the sources of the corpus configuration at their pinned commits,
# runs the hardness measurement as a smoke run (one repetition, the test
# values of eval/tests/fixtures/smoke-params.toml), makes the release of
# that run in WORKDIR/release and puts its CI corpus in eval/corpus/ci/,
# which is committed. The manifest, the records and the capture records of
# the run go to eval/raw/corpus/<run-id>/; the Printed_Goals of all the
# candidates stay in WORKDIR.
#
# A CI corpus made this way is cut from a smoke release: its metadata say
# so, and it is evidence for nothing. It gives the differential tests and
# ci/eval-smoke real Goals to run on until the first release of a
# pre-registered measurement replaces it.
#
# Run inside the development shell. DP_BOOTSTRAP_PARALLEL is the number of
# files proved at a time (default 3); DP_BOOTSTRAP_RUN_ID names the run.
set -eu
work=${1:?usage: eval/corpus/bootstrap.sh WORKDIR}
run_id=${DP_BOOTSTRAP_RUN_ID:-smoke-$(date -u +%Y-%m-%d)}
mkdir -p "$work"
python3 eval/scripts/corpus_hardness fetch --sources "$work/sources"
cargo build --release -p dp-frontend
python3 eval/scripts/corpus_hardness run --smoke --run-id "$run_id" \
  --sources "$work/sources" --out "$work/measurement" \
  --frontend "$PWD/target/release/dp-frontend" --parallel "${DP_BOOTSTRAP_PARALLEL:-3}"
python3 eval/corpus/export.py --measurement "$work/measurement" --sources "$work/sources" --out "$work/release"
rm -rf eval/corpus/ci "eval/raw/corpus/$run_id"
cp -R "$work/release/ci" eval/corpus/ci
mkdir -p "eval/raw/corpus/$run_id"
cp "$work/measurement/manifest.json" "$work/measurement/records.jsonl" "$work/measurement/candidates.jsonl" "eval/raw/corpus/$run_id/"
echo "eval/corpus/ci: cut from the release $(cat eval/corpus/ci/RELEASE)"
