"""Generated pinned inputs of the Corpus_Exporter: a corpus configuration
and the raw data of a hardness measurement, with everything in them that
the rules of R6.1 tell apart.

A fixture has projects with licenses inside and outside the allow-list,
candidates whose repetitions make them fast, easy, proved-hard or
unsolved, candidates whose prints are broken in each way that is an
export failure, and Canary_Goals.
"""

from dataclasses import replace

import config as corpus_config
import csexp
import release
from hypothesis import strategies as st

PORTFOLIO = ("alt-ergo", "z3")
ALLOWED = ("MIT", "Apache-2.0")
CANARY_PROJECT = "canaries"

CONFIG = corpus_config.Config(
    sources=(), canaries=corpus_config.Canaries(CANARY_PROJECT, "tests/canaries/goals", ("canaries.mlw",),
                                                "Canaries", "Canary_", "Witnesses", "Witness_", "NOASSERTION"),
    allow_licenses=ALLOWED, reference_portfolio=PORTFOLIO,
    ci=corpus_config.Ci("per-project", 2, 10_000_000), why3="w3", why3find="w3f", hash=bytes([9]) * 32)

BREAKS = ("none", "no-prover", "two-tasks", "no-bytes", "other-bytes", "no-capture")


def source(name, license):
    return corpus_config.Source(name, "https://example.org/" + name, "c0ffee" + name, "verif", "why3find.json",
                                license, "0.15.0")


@st.composite
def fixtures(draw):
    """(configuration, measurement, facts): `facts` maps the key of every
    candidate to what the generator decided about it."""
    params = release.Params(
        fast_micros=draw(st.integers(1, 5)) * 100_000, hard_micros=draw(st.integers(1, 20)) * 100_000,
        limit_micros=draw(st.integers(21, 60)) * 100_000, repetitions=draw(st.integers(1, 4)))
    licenses = draw(st.lists(st.sampled_from(["MIT", "Apache-2.0", "GPL-3.0-only", "proprietary"]), min_size=1,
                             max_size=3))
    sources = tuple(source("p%d" % i, license) for i, license in enumerate(licenses))
    config = replace(CONFIG, sources=sources,
                     ci=corpus_config.Ci("per-project", draw(st.integers(0, 3)), draw(st.integers(0, 80)) * 100_000))
    records, candidates, goals, facts = [], [], {}, {}

    def capture(key, how):
        """The capture record of a candidate and its bytes, broken in the way `how`."""
        if how == "no-capture":
            return
        prints = []
        for prover in PORTFOLIO if how != "no-prover" else PORTFOLIO[:1]:
            data = ("(goal %s %s %s for %s)" % (*key, prover)).encode()
            driver = "driver-of-" + prover
            name = csexp.task_hash(data, driver, "").hex()
            if how == "other-bytes" and prover == PORTFOLIO[0]:
                goals[name] = data + b" changed"
            elif not (how == "no-bytes" and prover == PORTFOLIO[0]):
                goals[name] = data
            prints.append({"prover": prover + "@", "version": "1." + prover, "driver": driver, "pipeline": "",
                           "extension": ".smt2", "tasks": 2 if how == "two-tasks" and prover == PORTFOLIO[0] else 1,
                           "task_hash": name})
        candidates.append({"project": key[0], "file": key[1], "path": key[2],
                           "goal_hash": csexp.h("test-goal", *key).hex(), "prints": prints})

    for s in sources:
        for n in range(draw(st.integers(0, 5))):
            key = (s.name, "verif/K_rlib/m/f%d.coma" % (n // 2), "M.vc_%d" % n)
            how = draw(st.sampled_from(BREAKS + ("none",) * 6))
            repetitions = []
            fast = draw(st.booleans()) and draw(st.booleans())
            for i in range(params.repetitions):
                proved = draw(st.integers(0, 5)) > 0
                micros = draw(st.integers(0, params.limit_micros))
                repetitions.append({"project": key[0], "file": key[1], "path": key[2], "repetition": i,
                                    "canary": False, "fast_proved": bool(fast and proved and i == 0), "proved": proved,
                                    "proof_micros": micros if proved else None, "spent_micros": micros, "jobs": []})
            records += repetitions
            capture(key, how)
            facts[key] = {"license": s.license, "broken": how != "none", "repetitions": repetitions, "canary": False}
    for n in range(draw(st.integers(0, 3))):
        key = (CANARY_PROJECT, "canaries.mlw", "Canaries.Canary_c%02d" % n)
        records += [{"project": key[0], "file": key[1], "path": key[2], "repetition": i, "canary": True,
                     "fast_proved": False, "proved": False, "proof_micros": None, "spent_micros": 7, "jobs": []}
                    for i in range(params.repetitions)]
        capture(key, "none")
        facts[key] = {"license": "NOASSERTION", "broken": False, "repetitions": None, "canary": True}
    order = draw(st.randoms(use_true_random=False))
    order.shuffle(records)
    order.shuffle(candidates)
    m = release.Measurement(run_id="run-%d" % draw(st.integers(0, 3)), smoke=draw(st.booleans()), status="complete",
                            params=params, config_hash=config.hash, records=records, candidates=candidates,
                            goals=goals, raw_hash=bytes([draw(st.integers(0, 3))]) * 32, canary_version="cafe")
    return config, m, facts


def read(files, name="metadata.csexp"):
    """The metadata of a release as (header, entries): each entry a
    dictionary of its fields, as text where the format has text."""
    tag, params, measurement, entries = csexp.load(files[name])
    assert tag == b"corpus-metadata"
    out = []
    for e in entries[1:]:
        _, source_, rust, goal, tools, prints, hardness, canary = e
        out.append({
            "project": source_[1].decode(), "commit": source_[2].decode(), "license": source_[3].decode(),
            "file": source_[4].decode(), "crate": rust[1].decode(), "module": rust[2].decode(),
            "function": rust[3].decode(), "path": goal[1].decode(), "goal_hash": goal[2],
            "siblings": goal[3].decode(), "status": goal[4].decode(),
            "tools": [t.decode() for t in tools[1:]],
            "prints": [{"prover": p[0].decode(), "version": p[1].decode(), "driver": p[2], "pipeline": p[3],
                        "task_hash": p[4], "extension": p[5].decode()} for p in prints[1:]],
            "hardness": None if len(hardness) == 1 else (
                hardness[1].decode(), int(hardness[2][0]) if hardness[2] else None, int(hardness[3])),
            "canary": canary[1].decode() if len(canary) == 2 else None,
        })
    header = {"params": [int(v) for v in params[1:]], "run_id": measurement[1].decode(), "raw_hash": measurement[2],
              "config_hash": measurement[3], "kind": measurement[4].decode()}
    return header, out


def excluded(files):
    """The exclusion list of a release: [(key, reason)]."""
    tag, *items = csexp.load(files["exclusions.csexp"])
    assert tag == b"corpus-exclusions"
    return [((p.decode(), f.decode(), g.decode()), reason.decode()) for p, f, g, reason in items]


def hard_by_the_rule(repetitions, params):
    """The rule *hard* of R6.1, written from the requirement's text and
    independently of `release.hardness`: the class, or `None`."""
    if any(r["fast_proved"] for r in repetitions):
        return None
    with_proof = sorted(r["proof_micros"] for r in repetitions if r["proved"])
    if len(with_proof) < len(repetitions):
        return "unsolved"
    n = len(with_proof)
    twice_the_median = 2 * with_proof[n // 2] if n % 2 else with_proof[n // 2 - 1] + with_proof[n // 2]
    # The median exceeds the threshold. The release records the median
    # rounded down, and a whole threshold is exceeded by the one exactly
    # when it is by the other.
    return "proved-hard" if twice_the_median // 2 > params.hard_micros else None
