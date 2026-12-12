#!/bin/sh
# ci/corpus-check (R6.1): the tests of the corpus configuration and of the
# Corpus_Exporter, over generated pinned inputs. (The exported prints are
# compared with unmodified why3find in ci/diff, and the codecs of the
# release's files are tested in ci/test and ci/fuzz-smoke.)
set -eu
ls eval/corpus/tests/* > /dev/null 2>&1 || { echo "ci/corpus-check: no inputs yet (eval/corpus/tests/); nothing was checked" >&2; exit 0; }
python3 -m pytest eval/corpus/tests
