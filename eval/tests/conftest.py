"""The shared Hypothesis configuration of the evaluation tests (R7.11
criterion 4), the counterpart of `dp_testkit::config::cases` for the
property tests in Python (`eval/tests/metrics/`).

Every property test runs at least `MIN_EXAMPLES` examples, and more in
the nightly jobs, which set `DP_PROPTEST_FACTOR` to multiply the number
of every test, in Rust and here. A failing example is kept in the
committed directory `tests/hypothesis-regressions/`, next to the
regression seeds of proptest, so that it is tried again first on every
later run. A test that needs more examples than the minimum asks for them
with `examples(base)`.
"""

import os
from pathlib import Path

from hypothesis import HealthCheck, settings
from hypothesis.database import DirectoryBasedExampleDatabase

# The fewest examples that a property test runs.
MIN_EXAMPLES = 100

REGRESSIONS = Path(__file__).resolve().parents[2] / "tests" / "hypothesis-regressions"


def factor(environ=os.environ):
    """The factor of the nightly jobs: `DP_PROPTEST_FACTOR`, 1 without it."""
    try:
        value = int(environ.get("DP_PROPTEST_FACTOR", "1"))
    except ValueError:
        return 1
    return value if value >= 1 else 1


def example_count(base, by):
    """The number of examples of a test that asks for `base` examples."""
    return max(base, MIN_EXAMPLES) * max(by, 1)


def examples(base):
    """The settings of a property test that asks for `base` examples:
    `@examples(500)` above `@given(...)`."""
    return settings(max_examples=example_count(base, factor()))


settings.register_profile(
    "dp",
    max_examples=example_count(MIN_EXAMPLES, factor()),
    database=DirectoryBasedExampleDatabase(str(REGRESSIONS)),
    # A metric computation over generated raw data has no time limit of
    # its own: a slow example is not a failure.
    deadline=None,
    suppress_health_check=[HealthCheck.too_slow],
    print_blob=True,
)
settings.load_profile("dp")
