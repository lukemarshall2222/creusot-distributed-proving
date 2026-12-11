# Feature: creusot-distributed-proving, Property 37: Every requirement is mechanically verified and the tests catch bugs
# P-ID: P7.11.4
"""The Hypothesis profile of `conftest.py`: no property test of the
evaluation runs fewer than the minimum number of examples, the factor of
the nightly jobs multiplies it, and failing examples go to the committed
directory."""

import conftest
from hypothesis import given, settings
from hypothesis import strategies as st


def test_no_test_runs_fewer_than_the_minimum_and_the_factor_multiplies():
    assert conftest.example_count(1, 1) == conftest.MIN_EXAMPLES
    assert conftest.example_count(100, 1) == 100
    assert conftest.example_count(600, 1) == 600
    assert conftest.example_count(600, 50) == 30_000
    assert conftest.example_count(10, 3) == 300
    # A factor below one does not lower the number.
    assert conftest.example_count(600, 0) == 600


def test_the_factor_is_read_from_the_variable_of_the_nightly_jobs():
    assert conftest.factor({}) == 1
    assert conftest.factor({"DP_PROPTEST_FACTOR": "50"}) == 50
    for unusable in ["0", "-3", "many", ""]:
        assert conftest.factor({"DP_PROPTEST_FACTOR": unusable}) == 1


def test_the_profile_is_the_one_in_force():
    current = settings()
    assert current.max_examples == conftest.example_count(conftest.MIN_EXAMPLES, conftest.factor())
    assert current.max_examples >= conftest.MIN_EXAMPLES
    assert current.deadline is None
    assert conftest.REGRESSIONS.is_dir(), conftest.REGRESSIONS
    assert conftest.REGRESSIONS.name == "hypothesis-regressions"
    assert (conftest.REGRESSIONS.parent / "proptest-regressions").is_dir()


def test_a_test_can_ask_for_more_examples():
    assert conftest.examples(500).max_examples == 500 * conftest.factor()
    assert conftest.examples(1).max_examples == conftest.MIN_EXAMPLES * conftest.factor()


ran = []


@given(st.integers())
def test_a_property_test_runs_under_the_profile(n):
    ran.append(n)


def test_the_property_test_above_ran_its_examples():
    # Hypothesis may stop early only when it has run out of distinct
    # examples, which the integers do not.
    assert len(ran) >= conftest.MIN_EXAMPLES
