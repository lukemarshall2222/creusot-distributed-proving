# Feature: creusot-distributed-proving, Property 38: The corpus is exact, deterministic and complete
# P-ID: P6.1.2, P6.1.4, P6.1.5, P6.1.6, P6.1.7
"""The release of the Corpus_Exporter over generated pinned inputs (R6.1
criteria 2 to 10): two exports are the same bytes, the version identifier
is the content hash, a candidate is exported exactly when it is hard,
every Canary_Goal is in the release and in the CI corpus with the flag,
and every candidate is exported or excluded with one reason."""

import copy
from dataclasses import replace

import config as corpus_config
import csexp
import fixtures
import pytest
import release
from conftest import profile
from fixtures import excluded, hard_by_the_rule, read
from hypothesis import given
from hypothesis import strategies as st


# P6.1.2 (criterion 8): the release is a function of the pinned inputs
# and of the measurement, whatever the order in which the raw data come.
@profile.examples(300)
@given(fixtures.fixtures(), st.randoms(use_true_random=False))
def test_two_exports_are_the_same_bytes(fixture, order):
    config, m, _ = fixture
    first = release.build(config, m)
    again = copy.deepcopy(m)
    order.shuffle(again.records)
    order.shuffle(again.candidates)
    again.goals = dict(reversed(list(again.goals.items())))
    second = release.build(config, again)
    assert first == second
    assert release.version_of(first) == release.version_of(second)


# P6.1.6 (criterion 9): the version identifier is the hash of the
# canonical printed form, so two releases have one version exactly when
# they have one form.
@profile.examples(300)
@given(fixtures.fixtures(), fixtures.fixtures())
def test_versions_are_equal_exactly_when_the_canonical_forms_are(a, b):
    one, other = release.build(a[0], a[1]), release.build(b[0], b[1])
    for files in (one, other):
        assert release.version_of(files) == csexp.h(
            csexp.TAG_CORPUS, files["metadata.csexp"], files["exclusions.csexp"]).hex()
        assert files["ci/RELEASE"] == files["VERSION"]
    form = lambda files: (files["metadata.csexp"], files["exclusions.csexp"])  # noqa: E731
    assert (release.version_of(one) == release.version_of(other)) == (form(one) == form(other))


# The version changes with the measurement that the release is made of.
@profile.examples(100)
@given(fixtures.fixtures())
def test_the_version_names_the_measurement(fixture):
    config, m, _ = fixture
    base = release.version_of(release.build(config, m))
    for changed in (replace(m, run_id=m.run_id + "x"), replace(m, raw_hash=bytes([7]) * 32),
                    replace(m, smoke=not m.smoke),
                    replace(m, params=replace(m.params, limit_micros=m.params.limit_micros + 1))):
        assert release.version_of(release.build(config, changed)) != base


# P6.1.4 (criterion 4): a candidate that is no canary, whose project has
# an allowed license and whose export succeeds is in the release exactly
# when it is hard under the measurement, with the class of the rule.
@profile.examples(500)
@given(fixtures.fixtures())
def test_exactly_the_hard_candidates_are_selected(fixture):
    config, m, facts = fixture
    files = release.build(config, m)
    header, entries = read(files)
    assert header["params"] == [m.params.fast_micros, m.params.hard_micros, m.params.limit_micros,
                                m.params.repetitions]
    assert (header["run_id"], header["raw_hash"], header["config_hash"]) == (m.run_id, m.raw_hash, config.hash)
    assert header["kind"] == ("smoke" if m.smoke else "full")
    by_key = {(e["project"], e["file"], e["path"]): e for e in entries}
    for key, fact in facts.items():
        if fact["canary"] or fact["license"] not in config.allow_licenses or fact["broken"]:
            continue
        cls = hard_by_the_rule(fact["repetitions"], m.params)
        assert (key in by_key) == (cls is not None), key
        if cls is not None:
            hardness = by_key[key]["hardness"]
            proofs = [r["proof_micros"] for r in fact["repetitions"] if r["proved"]]
            assert hardness[0] == cls
            assert hardness[2] == len(proofs)
            assert hardness[1] == (release.median(proofs) if proofs else None)
            assert by_key[key]["status"] == ("valid" if proofs else "unknown")


# P6.1.5 (criteria 5 and 10): every Canary_Goal is in the release and in
# the CI corpus with the flag and its witness, and no other entry has it.
@profile.examples(300)
@given(fixtures.fixtures())
def test_every_canary_is_in_the_release_and_in_the_ci_corpus(fixture):
    config, m, facts = fixture
    files = release.build(config, m)
    canaries = {key for key, fact in facts.items() if fact["canary"]}
    for name in ("metadata.csexp", "ci/metadata.csexp"):
        _, entries = read(files, name)
        flagged = {(e["project"], e["file"], e["path"]) for e in entries if e["canary"] is not None}
        assert flagged == canaries, name
        for e in entries:
            if e["canary"] is not None:
                number = e["path"].rsplit("_", 1)[1]
                assert e["canary"] == "tests/canaries/goals/canaries.mlw:Witnesses.Witness_" + number
                assert (e["status"], e["hardness"]) == ("invalid", None)
            else:
                assert e["status"] != "invalid" and e["hardness"] is not None


# P6.1.7 (criterion 6): every candidate is in the release, or in the
# exclusion list with exactly one reason, and not both.
@profile.examples(500)
@given(fixtures.fixtures())
def test_no_candidate_is_dropped_silently(fixture):
    config, m, facts = fixture
    files = release.build(config, m)
    _, entries = read(files)
    exported = [(e["project"], e["file"], e["path"]) for e in entries]
    left_out = excluded(files)
    assert len(set(exported)) == len(exported)
    assert len({key for key, _ in left_out}) == len(left_out)
    assert not set(exported) & {key for key, _ in left_out}
    assert set(exported) | {key for key, _ in left_out} == set(facts)
    assert all(reason in release.REASONS for _, reason in left_out)


# Criterion 7 (AS-15): no candidate of a project whose license is outside
# the allow-list is exported, and the reason is the license. Criterion 6:
# the other two reasons are those of the rule and of the capture.
@profile.examples(300)
@given(fixtures.fixtures())
def test_the_reason_of_an_exclusion_is_the_one_that_holds(fixture):
    config, m, facts = fixture
    files = release.build(config, m)
    for key, reason in excluded(files):
        fact = facts[key]
        if fact["license"] not in config.allow_licenses:
            assert reason == "license"
        elif hard_by_the_rule(fact["repetitions"], m.params) is None:
            assert reason == "not-hard"
        else:
            assert reason == "export-failure" and fact["broken"]
    _, entries = read(files)
    assert all(e["license"] in config.allow_licenses for e in entries if e["canary"] is None)


# Criterion 2: the fields of an entry, and criterion 1: its prints are
# the captured bytes, one per prover of the reference Portfolio, each
# hashing to its Task_Hash.
@profile.examples(300)
@given(fixtures.fixtures())
def test_an_entry_records_its_source_and_its_prints(fixture):
    config, m, _ = fixture
    files = release.build(config, m)
    _, entries = read(files)
    sources = {s.name: s for s in config.sources}
    captured = {(c["project"], c["file"], c["path"]): c for c in m.candidates}
    named = set()
    for e in entries:
        c = captured[(e["project"], e["file"], e["path"])]
        assert e["goal_hash"].hex() == c["goal_hash"]
        assert e["siblings"] == "%s:%s" % (e["project"], e["file"])
        assert [p["prover"] for p in e["prints"]] == sorted(config.reference_portfolio)
        for p in e["prints"]:
            data = files["goals/%s%s" % (p["task_hash"].hex(), p["extension"])]
            assert data == m.goals[p["task_hash"].hex()]
            assert csexp.task_hash(data, p["driver"], p["pipeline"]) == p["task_hash"]
            assert p["version"] == "1." + p["prover"]
            named.add("goals/%s%s" % (p["task_hash"].hex(), p["extension"]))
        if e["canary"] is None:
            s = sources[e["project"]]
            assert (e["commit"], e["license"]) == (s.commit, s.license)
            assert (e["crate"], e["module"]) == ("K", "m") and e["function"].startswith("f")
            assert e["tools"] == [s.creusot, config.why3, config.why3find]
    # The release holds the prints of its entries and no other.
    assert {name for name in files if name.startswith("goals/")} == named


# Criterion 10 (OQ-N50): the CI corpus is a part of the release, chosen
# by the rule of the configuration: per project at most `per_project`
# entries, the cheapest first, within the budget.
@profile.examples(300)
@given(fixtures.fixtures())
def test_the_ci_corpus_is_the_selection_of_the_rule(fixture):
    config, m, _ = fixture
    files = release.build(config, m)
    _, entries = read(files)
    _, ci = read(files, "ci/metadata.csexp")
    key = lambda e: (e["project"], e["file"], e["path"])  # noqa: E731
    assert all(e in entries for e in ci)
    assert [key(e) for e in ci] == sorted(key(e) for e in ci)
    cost = lambda e: m.params.limit_micros if e["hardness"][0] == "unsolved" else e["hardness"][1]  # noqa: E731
    for project in {e["project"] for e in entries if e["canary"] is None}:
        mine = sorted((e for e in entries if e["project"] == project and e["canary"] is None),
                      key=lambda e: (cost(e), e["file"], e["path"]))
        taken = [e for e in ci if e["project"] == project]
        assert len(taken) <= config.ci.per_project
        assert sum(cost(e) for e in taken) <= config.ci.budget_micros
        # A prefix of the order: nothing cheaper was passed over.
        assert sorted(taken, key=key) == sorted(mine[:len(taken)], key=key)
        if len(taken) < min(len(mine), config.ci.per_project):
            assert sum(cost(e) for e in mine[:len(taken) + 1]) > config.ci.budget_micros
    for name in files:
        if name.startswith("ci/goals/"):
            assert files[name] == files[name[len("ci/"):]]


def small():
    """One candidate of each kind, by hand."""
    config = replace(fixtures.CONFIG, sources=(fixtures.source("p", "MIT"), fixtures.source("q", "GPL-3.0-only")))
    params = release.Params(200_000, 1_000_000, 5_000_000, 3)

    def reps(key, times, fast=False, canary=False):
        return [{"project": key[0], "file": key[1], "path": key[2], "repetition": i, "canary": canary,
                 "fast_proved": fast and i == 0, "proved": t is not None, "proof_micros": t, "spent_micros": t or 9,
                 "jobs": []} for i, t in enumerate(times)]

    keys = {name: ("p", "verif/K_rlib/m/f.coma", "M.vc_" + name) for name in ("fast", "easy", "hard", "open", "edge")}
    keys["gpl"] = ("q", "verif/K_rlib/m/f.coma", "M.vc_gpl")
    keys["canary"] = ("canaries", "canaries.mlw", "Canaries.Canary_c01")
    records = (reps(keys["fast"], [10, 10, 10], fast=True) + reps(keys["easy"], [900_000, 1_000_000, 1_000_000])
               + reps(keys["hard"], [900_000, 1_000_001, 4_000_000]) + reps(keys["open"], [None, 2_000_000, 10])
               + reps(keys["edge"], [1_000_000, 1_000_000, 4_999_999]) + reps(keys["gpl"], [None, None, None])
               + reps(keys["canary"], [None, None, None], canary=True))
    goals, candidates = {}, []
    for key in keys.values():
        prints = []
        for prover in fixtures.PORTFOLIO:
            data = repr((key, prover)).encode()
            name = csexp.task_hash(data, "d-" + prover, "").hex()
            goals[name] = data
            prints.append({"prover": prover + "@1", "version": "1", "driver": "d-" + prover, "pipeline": "",
                           "extension": ".smt2", "tasks": 1, "task_hash": name})
        candidates.append({"project": key[0], "file": key[1], "path": key[2], "goal_hash": "ab" * 32,
                           "prints": prints})
    m = release.Measurement("r", True, "complete", params, config.hash, records, candidates, goals, bytes(32),
                            canary_version="v")
    return config, m, keys


# The rule on the values at its edges: the median must exceed the
# threshold, and one repetition without a proof makes a Goal unsolved.
def test_the_rule_on_candidates_written_by_hand():
    config, m, keys = small()
    files = release.build(config, m)
    _, entries = read(files)
    got = {e["path"]: e for e in entries}
    assert set(got) == {keys[n][2] for n in ("hard", "open", "canary")}
    assert got["M.vc_hard"]["hardness"] == ("proved-hard", 1_000_001, 3)
    assert got["M.vc_open"]["hardness"] == ("unsolved", 1_000_005, 2)
    assert (got["M.vc_hard"]["crate"], got["M.vc_hard"]["module"], got["M.vc_hard"]["function"]) == ("K", "m", "f")
    assert dict(excluded(files)) == {keys["fast"]: "not-hard", keys["easy"]: "not-hard", keys["edge"]: "not-hard",
                                    keys["gpl"]: "license"}


def test_the_place_of_a_goal_in_the_rust_source():
    assert release.rust_place("verif/CreuSAT_rlib/clause/impl_Clause/swap.coma") == ("CreuSAT", "clause", "impl_Clause::swap")
    assert release.rust_place("verif/CreuSAT_bin/main.coma") == ("CreuSAT", "", "main")
    assert release.rust_place("examples/bdd.coma") == ("", "", "bdd")
    assert release.median([5]) == 5 and release.median([1, 4]) == 2 and release.median([9, 1, 4]) == 4


# What stops an export: a measurement that is not complete or that ran
# under another configuration, a Canary_Goal that was proved or that has
# no print, and raw data that do not fit together.
def test_an_export_that_would_not_be_a_release_is_refused():
    config, m, keys = small()

    def refused(changed, config=config):
        with pytest.raises(release.ExportError):
            release.build(config, changed)

    for status in ("incomplete", "failed"):
        refused(replace(m, status=status))
    refused(m, replace(config, hash=bytes([1]) * 32))
    proved = copy.deepcopy(m)
    next(r for r in proved.records if r["canary"])["proved"] = True
    refused(proved)
    unprinted = copy.deepcopy(m)
    unprinted.candidates = [c for c in unprinted.candidates if c["project"] != "canaries"]
    refused(unprinted)
    short = copy.deepcopy(m)
    short.records = [r for r in short.records if not (r["path"] == "M.vc_hard" and r["repetition"] == 2)]
    refused(short)
    twice = copy.deepcopy(m)
    twice.candidates.append(twice.candidates[0])
    refused(twice)
    stray = copy.deepcopy(m)
    stray.records = [r for r in stray.records if r["path"] != "M.vc_easy"]
    refused(stray)
    foreign = copy.deepcopy(m)
    for r in foreign.records:
        if r["path"] == "M.vc_easy":
            r["project"] = "nowhere"
    foreign.candidates = [c for c in foreign.candidates if c["path"] != "M.vc_easy"]
    refused(foreign)


# The sources of the CI corpus: the file of every entry and the
# `why3find.json` of its project, and an export that lacks one is refused.
def test_the_ci_corpus_holds_the_sources_of_its_entries():
    config, m, keys = small()
    m.sources = {"p/verif/K_rlib/m/f.coma": b"coma", "p/why3find.json": b"{}", "canaries/canaries.mlw": b"mlw",
                 "canaries/why3find.json": b"{}", "q/unused": b""}
    files = release.build(config, m)
    assert {n: files[n] for n in files if n.startswith("ci/sources/")} == {
        "ci/sources/" + n: m.sources[n] for n in m.sources if n != "q/unused"}
    del m.sources["p/why3find.json"]
    with pytest.raises(release.ExportError):
        release.build(config, m)


def test_a_release_is_written_to_an_empty_directory_only(tmp_path):
    config, m, _ = small()
    files = release.build(config, m)
    out = tmp_path / "release"
    release.write(files, str(out))
    assert {str(p.relative_to(out)) for p in out.rglob("*") if p.is_file()} == set(files)
    assert all((out / name).read_bytes() == data for name, data in files.items())
    with pytest.raises(release.ExportError):
        release.write(files, str(out))


# The corpus configuration of this repository parses, and what a
# configuration must state is checked.
def test_the_corpus_configuration():
    config = corpus_config.load(profile.REGRESSIONS.parents[1] / "eval" / "corpus" / "corpus.toml")
    assert [s.name for s in config.sources] == ["creusot-examples", "creusat"]
    assert all(len(s.commit) == 40 and s.license in config.allow_licenses for s in config.sources)
    assert config.ci.rule == "per-project" and config.ci.per_project > 0
    text = (profile.REGRESSIONS.parents[1] / "eval" / "corpus" / "corpus.toml").read_text()
    for broken in (text.replace('license = "MIT"\n', ""), text.replace('rule = "per-project"', 'rule = "all"'),
                   text.replace('name = "creusat"', 'name = "creusot-examples"'),
                   text.replace('name = "canaries"', 'name = "creusat"'),
                   text.replace('reference_portfolio = ["alt-ergo", "cvc4", "cvc5", "z3"]', "reference_portfolio = []"),
                   text.replace("[ci]", "[cj]"), "not toml ["):
        assert broken != text
        with pytest.raises(corpus_config.ConfigError):
            corpus_config.parse(broken.encode())
    assert corpus_config.parse(text.encode()).hash != corpus_config.parse((text + "\n").encode()).hash
