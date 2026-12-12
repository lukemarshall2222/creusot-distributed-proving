"""`derive(s, c, g, i)` of R6.3 criterion 2, as the Front_End computes it
(`crates/dp-shell/src/solver.rs`, `derived_seed`): the seed of repetition
i of a run of the prover c on the Goal with the hash g under the run seed
s. The hash of the run seed, the prover's name, the seed that its command
line configures, the Goal_Hash and the repetition is reduced to the seed
range of the solver. A solver without a known seed option has no seed:
its Jobs are recorded as unseeded."""

import os
import shlex
import sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "corpus"))
import csexp  # noqa: E402

UNSEEDED = "unseeded"


def _words(command):
    try:
        return shlex.split(command)
    except ValueError:
        return command.split()


def seed_range(command):
    words = _words(command)
    program = words[0].rsplit("/", 1)[-1] if words else ""
    return {"z3": 1 << 32, "cvc5": 1 << 32, "cvc4": 1 << 32}.get(program)


def configured_seed(command):
    for word in _words(command):
        value = None
        if word.startswith("--seed="):
            value = word[len("--seed="):]
        elif "random_seed=" in word:
            value = word.split("random_seed=", 1)[1]
        if value is not None and value.isdigit():
            return int(value)
    return None


def derive(run_seed, prover, command, goal_hash, repetition):
    """The derived seed, or `None` for a solver that runs unseeded."""
    bound = seed_range(command)
    if bound is None:
        return None
    configured = configured_seed(command)
    digest = csexp.h(csexp.TAG_SEED, run_seed, prover, [] if configured is None else [configured], goal_hash, repetition)
    return int.from_bytes(digest[:8], "big") % bound
