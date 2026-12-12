# Feature: creusot-distributed-proving, Property 38: The corpus is exact, deterministic and complete
# P-ID: P6.2.2
"""The hardness measurement as a smoke run on the CI corpus (R6.2,
Verification; R6.3 criteria 2, 4, 6, 9 and 16), and the release that the
Corpus_Exporter makes of it.

The run needs the development shell and the Front_End of this build. Where
they are missing the test is skipped with a notice; with
`DP_REQUIRE_TOOLS`, which CI sets, that is a failure.
"""

import json
import os
import shutil
import subprocess
import sys

import pytest

REPO = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, os.path.join(REPO, "eval", "corpus"))
sys.path.insert(0, os.path.join(REPO, "eval", "scripts", "corpus_hardness"))

import csexp  # noqa: E402

FRONTEND = os.path.join(REPO, "target", "debug", "dp-frontend")
CI_CORPUS = os.path.join(REPO, "eval", "corpus", "ci")

# What R6.3 criterion 4 has a run manifest record.
MANIFEST = [
    "corpus_version", "lock_file_hash", "tools", "machines", "run_seed", "bootstrap_seed", "derived_seeds", "params",
    "preregistration_hash", "canary_suite_version", "repository_commit", "run_order_position",
    "initial_state_hashes", "smoke", "planned_repetitions", "status",
]


@pytest.fixture(scope="module")
def run(tmp_path_factory):
    have = all(os.environ.get(v) for v in ("DP_WHY3FIND", "DP_LOCK", "DP_CREUSOT_HOME")) and os.path.exists(FRONTEND)
    if not have:
        assert not os.environ.get("DP_REQUIRE_TOOLS"), "development shell or target/debug/dp-frontend missing"
        pytest.skip("development shell or target/debug/dp-frontend missing")
    out = tmp_path_factory.mktemp("hardness") / "smoke-test"
    p = subprocess.run(
        [sys.executable, os.path.join(REPO, "eval", "scripts", "corpus_hardness"), "run", "--smoke",
         "--sources", os.path.join(CI_CORPUS, "sources"), "--out", str(out), "--frontend", FRONTEND,
         "--parallel", "2", "--file-timeout", "900"], capture_output=True, text=True)
    assert p.returncode == 0, p.stdout[-2000:] + p.stderr[-2000:]
    return out


def test_the_manifest_of_a_smoke_run(run):
    with open(run / "manifest.json") as f:
        manifest = json.load(f)
    for name in MANIFEST:
        assert name in manifest, name
    # Criterion 16, and a run that lost nothing.
    assert manifest["smoke"] is True and manifest["planned_repetitions"] == 1
    assert (manifest["status"], manifest["missing"], manifest["faults"]) == ("complete", [], [])
    assert manifest["question"] == "corpus" and manifest["run_id"] == "smoke-test"
    assert len(manifest["lock_file_hash"]) == 64 and manifest["machines"][0]["cores"] >= 1
    assert all(manifest["tools"][t]["hash"] for t in ("alt-ergo", "z3", "cvc5"))


def test_the_raw_records_of_a_smoke_run(run):
    with open(run / "manifest.json") as f:
        manifest = json.load(f)
    data = (run / "records.jsonl").read_bytes()
    records = [json.loads(line) for line in data.splitlines()]
    # Criterion 9: canonical JSON, one record per goal, configuration,
    # repetition and Worker, in the order of their keys.
    assert data == b"".join(csexp.json_line(r) for r in records)
    keys = [(r["project"], r["file"], r["path"], r["repetition"]) for r in records]
    assert keys == sorted(set(keys)) and all(r["repetition"] == 0 for r in records)
    assert csexp.h(csexp.TAG_CORPUS_RAW, data, (run / "candidates.jsonl").read_bytes()).hex() == manifest["raw_data_hash"]
    # Criterion 2: every seed used is in the manifest, and a Job of a
    # prover without a seed option has the mark unseeded. (The script
    # itself compares each seed with the derived one: no fault above.)
    jobs = [j for r in records for j in r["jobs"]]
    assert jobs and {j["seed"] for j in jobs if j["seed"] != "unseeded"} == set(manifest["derived_seeds"])
    assert all((j["seed"] == "unseeded") == j["prover"].startswith("alt-ergo") for j in jobs)
    assert all(len(j["task_hash"]) == 64 and j["limit_micros"] > 0 for j in jobs)
    # Criterion 6: the canary pass is tagged, and no canary was proved.
    canaries = [r for r in records if r["canary"]]
    assert canaries and all(r["project"] == "canaries" and not r["proved"] for r in canaries)
    assert manifest["proved_canaries"] == []


def test_the_exporter_makes_a_release_of_the_smoke_run(run, tmp_path):
    out = [tmp_path / "a", tmp_path / "b"]
    versions = []
    for directory in out:
        p = subprocess.run(
            [sys.executable, os.path.join(REPO, "eval", "corpus", "export.py"), "--measurement", str(run),
             "--out", str(directory), "--sources", os.path.join(CI_CORPUS, "sources")], capture_output=True, text=True)
        assert p.returncode == 0, p.stderr
        versions.append(p.stdout.strip())
    # R6.1 criteria 8 and 9, on real prints.
    files = [{str(f.relative_to(d)): f.read_bytes() for f in d.rglob("*") if f.is_file()} for d in out]
    assert files[0] == files[1] and versions[0] == versions[1] == files[0]["VERSION"].decode().strip()
    metadata = csexp.load(files[0]["metadata.csexp"])
    entries = metadata[3][1:]
    canaries = [e for e in entries if len(e[7]) == 2]
    with open(run / "records.jsonl") as f:
        measured = {json.loads(line)["path"] for line in f if json.loads(line)["canary"]}
    # Criterion 5: every Canary_Goal of the run, and criterion 1: each
    # print under the name of its hash.
    assert {e[3][1].decode() for e in canaries} == measured and measured
    for e in entries:
        for prover, _, driver, pipeline, task_hash, extension in e[5][1:]:
            data = files[0]["goals/%s%s" % (task_hash.hex(), extension.decode())]
            assert csexp.task_hash(data, driver, pipeline) == task_hash
    # A changed record is not the raw data of the manifest.
    changed = tmp_path / "changed"
    shutil.copytree(run, changed)
    with open(changed / "records.jsonl", "ab") as f:
        f.write(b"\n")
    p = subprocess.run(
        [sys.executable, os.path.join(REPO, "eval", "corpus", "export.py"), "--measurement", str(changed),
         "--out", str(tmp_path / "c")], capture_output=True, text=True)
    assert p.returncode == 2 and "not those of its manifest" in p.stderr
