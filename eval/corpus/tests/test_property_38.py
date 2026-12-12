# Feature: creusot-distributed-proving, Property 38: The corpus is exact, deterministic and complete
"""Property 38 as one statement over generated pinned inputs: for any
pinned inputs and hardness measurement, each exported Printed_Goal is the
captured bytes and hashes to its recorded Task_Hash; two exports are
byte-identical with equal version identifiers; a candidate that is no
canary is exported exactly when it is hard; every Canary_Goal is in the
release and in the CI corpus with the canary flag and no other entry has
it; and every candidate is exported or excluded with exactly one reason.

(The exactness of the captured bytes against unmodified why3find is the
differential test `tests/diff/export_vs_why3find/`.)"""

import copy

import csexp
import fixtures
import release
from conftest import profile
from fixtures import excluded, hard_by_the_rule, read
from hypothesis import given


@profile.examples(1000)
@given(fixtures.fixtures())
def test_property_38_corpus_exact(fixture):
    config, m, facts = fixture
    files = release.build(config, m)
    _, entries = read(files)
    _, ci = read(files, "ci/metadata.csexp")
    key = lambda e: (e["project"], e["file"], e["path"])  # noqa: E731
    exported = {key(e): e for e in entries}

    # Exact (R6.1 criterion 1): the bytes are those that were captured,
    # under the name of the hash of the bytes, the Driver and the pipeline.
    for e in entries:
        for p in e["prints"]:
            data = files["goals/%s%s" % (p["task_hash"].hex(), p["extension"])]
            assert data == m.goals[p["task_hash"].hex()]
            assert csexp.task_hash(data, p["driver"], p["pipeline"]) == p["task_hash"]

    # Deterministic (criteria 8 and 9).
    again = release.build(config, copy.deepcopy(m))
    assert again == files
    assert release.version_of(files) == csexp.h(
        csexp.TAG_CORPUS, files["metadata.csexp"], files["exclusions.csexp"]).hex()

    # Complete: selection (criterion 4), canaries (5 and 10), no silent
    # drops (6).
    left_out = dict(excluded(files))
    assert len(left_out) == len(excluded(files))
    for k, fact in facts.items():
        assert (k in exported) != (k in left_out), k
        if fact["canary"]:
            assert exported[k]["canary"] is not None and k in {key(e) for e in ci}
        elif fact["license"] in config.allow_licenses and not fact["broken"]:
            assert (k in exported) == (hard_by_the_rule(fact["repetitions"], m.params) is not None), k
    assert set(exported) | set(left_out) == set(facts)
    for e in entries + ci:
        assert (e["canary"] is not None) == facts[key(e)]["canary"]
