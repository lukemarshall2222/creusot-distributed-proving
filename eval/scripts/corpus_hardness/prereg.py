"""The pre-registration of the hardness measurement (R6.2 criterion 17):
`eval/rq/corpus.toml` fixes the corpus configuration hash, the reference
Portfolio, the run seed, the run selection and the values of `<TBD-1>`,
`<TBD-16>`, `<TBD-17>` and `<TBD-36>`.

A field that is absent, that has the wrong type or that still holds its
placeholder (`"<TBD-n>"`, as in `eval/rq/templates/corpus.toml`) is a
missing field, and no run starts (R6.2 criterion 2). A smoke run
(`ci/eval-smoke`, the bootstrap of the CI corpus) reads a parameter file
of test values instead, which says `smoke = true`; such a file is refused
for any other run, and a run under it is never eligible.
"""

import hashlib
import re
import tomllib
from dataclasses import dataclass

PATH = "eval/rq/corpus.toml"
SMOKE_PARAMS = "eval/tests/fixtures/smoke-params.toml"

# Field -> (what it fixes, the placeholder of the template).
FIELDS = {
    "corpus_configuration_hash": ("the corpus configuration hash", None),
    "reference_portfolio": ("the reference Portfolio", None),
    "run_seed": ("the run seed", None),
    "run_selection": ("the run selection", None),
    "fast_budget_seconds": ("the budget of the Local_Fast_Pass", "<TBD-1>"),
    "hard_threshold_seconds": ("the median time above which a proved Goal is hard", "<TBD-16>"),
    "repetitions": ("the number of repetitions", "<TBD-17>"),
    "reference_limit_seconds": ("the reference time limit per Goal", "<TBD-36>"),
}

POOLED = "all eligible runs at this hash, pooled"


class PreregError(Exception):
    """`fields` names every field that is missing or malformed."""

    def __init__(self, message, fields=()):
        super().__init__(message)
        self.fields = tuple(fields)


@dataclass(frozen=True)
class Prereg:
    # None in a smoke parameter file that fixes no configuration.
    config_hash: bytes
    reference_portfolio: tuple
    run_seed: int
    run_selection: object
    fast_micros: int
    hard_micros: int
    repetitions: int
    limit_micros: int
    smoke: bool
    # The hash of the file's bytes, for the run manifest (R6.2 criterion 3).
    hash: bytes


def _micros(value):
    if isinstance(value, bool) or not isinstance(value, (int, float)) or value <= 0:
        return None
    return round(value * 1_000_000)


def parse(data, smoke):
    """The pre-registration of the bytes `data`, for a smoke run or not."""
    try:
        doc = tomllib.loads(data.decode())
    except (tomllib.TOMLDecodeError, UnicodeDecodeError) as e:
        raise PreregError("the pre-registration does not parse: %s" % e)
    is_smoke = doc.get("smoke", False)
    if is_smoke is not False and is_smoke is not True:
        raise PreregError("smoke is not a boolean", ["smoke"])
    if is_smoke and not smoke:
        raise PreregError("a parameter file of test values (smoke = true) pre-registers no run", ["smoke"])
    bad = []
    values = {}
    for name, (what, placeholder) in FIELDS.items():
        value = doc.get(name)
        if value is None:
            bad.append((name, "missing field %s (%s)" % (name, what)))
        elif isinstance(value, str) and re.fullmatch(r"<[^>]*>", value):
            bad.append((name, "missing field %s (%s): still the placeholder %s" % (name, what, value)))
        else:
            values[name] = value

    def check(name, ok):
        if name in values and not ok(values[name]):
            bad.append((name, "malformed field %s (%s)" % (name, FIELDS[name][0])))
            del values[name]

    check("corpus_configuration_hash", lambda v: isinstance(v, str) and (
        re.fullmatch(r"[0-9a-f]{64}", v) or (is_smoke and v == "any")))
    check("reference_portfolio", lambda v: isinstance(v, list) and v and all(isinstance(p, str) for p in v)
          and len(set(v)) == len(v))
    check("run_seed", lambda v: isinstance(v, int) and not isinstance(v, bool) and 0 <= v < 2 ** 64)
    check("run_selection", lambda v: v == POOLED or (isinstance(v, list) and v and all(isinstance(r, str) for r in v)))
    for name in ("fast_budget_seconds", "hard_threshold_seconds", "reference_limit_seconds"):
        check(name, lambda v: _micros(v) is not None)
    check("repetitions", lambda v: isinstance(v, int) and not isinstance(v, bool) and v >= 1)
    if bad:
        raise PreregError("; ".join(message for _, message in bad), [name for name, _ in bad])
    if is_smoke and values["repetitions"] != 1:
        # R6.3 criterion 16: a smoke run has one planned repetition.
        raise PreregError("a smoke run has one repetition", ["repetitions"])
    configured = values["corpus_configuration_hash"]
    return Prereg(
        None if configured == "any" else bytes.fromhex(configured),
        tuple(values["reference_portfolio"]), values["run_seed"],
        values["run_selection"] if values["run_selection"] == POOLED else tuple(values["run_selection"]),
        _micros(values["fast_budget_seconds"]), _micros(values["hard_threshold_seconds"]),
        values["repetitions"], _micros(values["reference_limit_seconds"]),
        bool(is_smoke), hashlib.sha256(data).digest())


def load(smoke, path=None):
    """The pre-registration of a run. Without `eval/rq/corpus.toml` no run
    other than a smoke run starts."""
    if path is None:
        path = SMOKE_PARAMS if smoke else PATH
    try:
        with open(path, "rb") as f:
            data = f.read()
    except FileNotFoundError:
        raise PreregError("the pre-registration %s is absent: no run of the hardness measurement starts" % path)
    return parse(data, smoke)


def check_against(prereg, config):
    """The pre-registration is one of this corpus configuration."""
    if prereg.config_hash is not None and prereg.config_hash != config.hash:
        raise PreregError("the pre-registration fixes another corpus configuration than eval/corpus/corpus.toml",
                          ["corpus_configuration_hash"])
    if tuple(prereg.reference_portfolio) != tuple(config.reference_portfolio):
        raise PreregError("the pre-registration and the corpus configuration name different reference Portfolios",
                          ["reference_portfolio"])
