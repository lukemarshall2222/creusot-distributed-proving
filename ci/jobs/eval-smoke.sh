#!/bin/sh
# ci/eval-smoke (R6.2, R6.3): the tests of the evaluation scripts. The
# hardness measurement runs once, as a smoke run on the CI corpus, with
# the Front_End of this build and the tools of the development shell; the
# pre-registration and the metric computations are checked without them.
set -eu
ls eval/tests/* > /dev/null 2>&1 || { echo "ci/eval-smoke: no inputs yet (eval/tests/); nothing was checked" >&2; exit 0; }
. ci/jobs/common.sh
python3 -m pytest eval/tests
