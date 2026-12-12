# Feature: creusot-distributed-proving, Property 38: The corpus is exact, deterministic and complete
# P-ID: P6.2.2
"""The pre-registration of the hardness measurement (R6.2 criteria 2 and
17): `eval/rq/corpus.toml` must name every field, and while it is absent
or a field holds its placeholder, no run other than a smoke run starts."""

import os
import subprocess
import sys

import pytest

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, os.path.join(REPO, "eval", "corpus"))
sys.path.insert(0, os.path.join(REPO, "eval", "scripts", "corpus_hardness"))

import config as corpus_config  # noqa: E402
import derive  # noqa: E402
import prereg  # noqa: E402

FILLED = """
corpus_configuration_hash = "%s"
reference_portfolio = ["alt-ergo", "cvc4", "cvc5", "z3"]
run_seed = 7
run_selection = "all eligible runs at this hash, pooled"
fast_budget_seconds = 0.25
hard_threshold_seconds = 2
repetitions = 5
reference_limit_seconds = 60
"""


def read(path):
    with open(os.path.join(REPO, path), "rb") as f:
        return f.read()


def test_the_template_names_every_field_and_fills_none_of_the_values():
    with pytest.raises(prereg.PreregError) as e:
        prereg.parse(read("eval/rq/templates/corpus.toml"), smoke=False)
    # Everything but the two fields that the template can state.
    assert set(e.value.fields) == set(prereg.FIELDS) - {"reference_portfolio", "run_selection"}
    for placeholder in ("<TBD-1>", "<TBD-16>", "<TBD-17>", "<TBD-36>"):
        assert placeholder in str(e.value)
    template = read("eval/rq/templates/corpus.toml").decode()
    for name in prereg.FIELDS:
        assert "\n%s = " % name in template


def test_a_filled_file_parses_and_fixes_the_values_of_criterion_17():
    config = corpus_config.load(os.path.join(REPO, corpus_config.DEFAULT))
    data = (FILLED % config.hash.hex()).encode()
    pre = prereg.parse(data, smoke=False)
    assert (pre.fast_micros, pre.hard_micros, pre.repetitions, pre.limit_micros) == (250_000, 2_000_000, 5, 60_000_000)
    assert (pre.run_seed, pre.smoke, pre.run_selection) == (7, False, prereg.POOLED)
    prereg.check_against(pre, config)
    assert pre.hash != prereg.parse(data + b"\n", smoke=False).hash
    listed = prereg.parse(data.replace(b'"all eligible runs at this hash, pooled"', b'["run-1", "run-2"]'), False)
    assert listed.run_selection == ("run-1", "run-2")
    # Another configuration, or another reference Portfolio, than the one
    # that the file fixes.
    for other in (FILLED % ("0" * 64), (FILLED % config.hash.hex()).replace('"cvc4", ', "")):
        with pytest.raises(prereg.PreregError):
            prereg.check_against(prereg.parse(other.encode(), smoke=False), config)


@pytest.mark.parametrize("name", list(prereg.FIELDS))
def test_a_file_without_a_field_or_with_a_placeholder_starts_no_run(name):
    lines = (FILLED % ("ab" * 32)).strip().split("\n")
    without = "\n".join(line for line in lines if not line.startswith(name + " ="))
    for text in (without, without + '\n%s = "<TBD-99>"' % name):
        with pytest.raises(prereg.PreregError) as e:
            prereg.parse(text.encode(), smoke=False)
        assert e.value.fields == (name,) and name in str(e.value)


@pytest.mark.parametrize("line", [
    'corpus_configuration_hash = "abc"', "reference_portfolio = []", 'reference_portfolio = ["z3", "z3"]',
    "run_seed = -1", 'run_seed = "7"', 'run_selection = "some runs"', "run_selection = []",
    "fast_budget_seconds = 0", "hard_threshold_seconds = -2", "reference_limit_seconds = true",
    "repetitions = 0", "repetitions = 2.5",
])
def test_a_malformed_field_is_named(line):
    name = line.split(" =")[0]
    lines = (FILLED % ("ab" * 32)).strip().split("\n")
    text = "\n".join(line if old.startswith(name + " =") else old for old in lines)
    with pytest.raises(prereg.PreregError) as e:
        prereg.parse(text.encode(), smoke=False)
    assert e.value.fields == (name,)
    with pytest.raises(prereg.PreregError):
        prereg.parse(b"not toml [", smoke=False)


def test_the_test_values_of_a_smoke_run_pre_register_nothing():
    data = read(prereg.SMOKE_PARAMS)
    pre = prereg.parse(data, smoke=True)
    # R6.3 criterion 16: the smoke flag and one planned repetition.
    assert pre.smoke and pre.repetitions == 1 and pre.config_hash is None
    with pytest.raises(prereg.PreregError) as e:
        prereg.parse(data, smoke=False)
    assert e.value.fields == ("smoke",)
    with pytest.raises(prereg.PreregError):
        prereg.parse(data.replace(b"repetitions = 1", b"repetitions = 2"), smoke=True)
    # A file that says "any" for the configuration is one of test values.
    with pytest.raises(prereg.PreregError):
        prereg.parse(data.replace(b"smoke = true", b"smoke = false"), smoke=False)


def test_without_the_pre_registration_no_run_of_the_measurement_starts(tmp_path):
    # R6.2 criterion 2. While eval/rq/corpus.toml is absent from this
    # repository, this is the state of the hardness measurement; with the
    # file there, the run is refused for the file named here.
    absent = str(tmp_path / "corpus.toml")
    with pytest.raises(prereg.PreregError):
        prereg.load(False, absent)
    out = tmp_path / "out"
    p = subprocess.run(
        [sys.executable, os.path.join(REPO, "eval", "scripts", "corpus_hardness"), "run", "--sources",
         str(tmp_path), "--out", str(out), "--params", absent], capture_output=True, text=True)
    assert p.returncode == 2 and "is absent: no run of the hardness measurement starts" in p.stderr
    assert not out.exists()
    template = os.path.join(REPO, "eval", "rq", "templates", "corpus.toml")
    p = subprocess.run(
        [sys.executable, os.path.join(REPO, "eval", "scripts", "corpus_hardness"), "run", "--sources",
         str(tmp_path), "--out", str(out), "--params", template], capture_output=True, text=True)
    assert p.returncode == 2 and "<TBD-36>" in p.stderr and not out.exists()


# R6.3 criterion 2: `derive` as the Front_End computes it. The value is
# the one that `a_derived_seed_depends_on_each_of_its_five_values` of
# crates/dp-shell/src/solver.rs fixes for the same five values.
def test_the_derived_seed_is_the_front_ends():
    z3 = "z3 -smt2 -T:%t sat.random_seed=42 smt.random_seed=42 %f"
    g = bytes([1]) * 32
    assert derive.derive(5, "z3@4.15", z3, g, 0) == 2_280_083_554
    others = {derive.derive(6, "z3@4.15", z3, g, 0), derive.derive(5, "z3@4.16", z3, g, 0),
              derive.derive(5, "z3@4.15", z3.replace("42", "43"), g, 0), derive.derive(5, "z3@4.15", z3, bytes(32), 0),
              derive.derive(5, "z3@4.15", z3, g, 1)}
    assert 2_280_083_554 not in others and all(0 <= s < 2 ** 32 for s in others)
    assert derive.configured_seed("cvc5 --seed=9 %f") == 9 and derive.configured_seed("cvc5 %f") is None
    assert derive.derive(5, "cvc5", "/nix/store/x/bin/cvc5 --lang=smt2 %f", g, 0) is not None
    # A solver without a known seed option runs unseeded.
    assert derive.derive(5, "alt-ergo", "alt-ergo %f", g, 0) is None
