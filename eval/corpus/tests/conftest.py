"""The tests of the Corpus_Exporter (`ci/corpus-check`). They use the
Hypothesis profile of the evaluation tests (`eval/tests/conftest.py`,
R7.11 criterion 4): the same minimum of examples, the same factor of the
nightly jobs and the same committed directory of failing examples."""

import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
EVAL = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(EVAL, "corpus"))
sys.path.insert(0, os.path.join(EVAL, "scripts", "corpus_hardness"))
sys.path.insert(0, HERE)

_spec = importlib.util.spec_from_file_location("dp_eval_profile", os.path.join(EVAL, "tests", "conftest.py"))
profile = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(profile)
