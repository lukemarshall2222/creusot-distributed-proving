"""The Corpus_Exporter's release (R6.1, design C19): from the corpus
configuration and the raw data of one hardness measurement to the files
of a release.

`build` is a function of its arguments and of nothing else, so two
exports of the same pinned inputs and the same measurement give the same
bytes (criterion 8). It reads no clock and no directory order.

A measurement (`eval/scripts/corpus_hardness/`) gives:

- `records`: one per candidate and repetition, with `project`, `file`,
  `path` (why3find's goal path), `repetition`, `canary`, `fast_proved`
  (the Local_Fast_Pass proved it), `proved` and `proof_micros` (the time to
  the proof, in reference microseconds);
- `candidates`: one per candidate, with its `goal_hash` and its `prints`,
  one per prover: `prover`, `version`, `driver`, `pipeline`, `extension`,
  `tasks` and `task_hash`;
- `goals`: the Printed_Goals, by the hex of their Task_Hashes.

The files of a release, by their paths in it:

- `metadata.csexp`, `exclusions.csexp`: the formats of
  `crates/dp-formats/src/corpus.rs`;
- `goals/<task hash><extension>`: the Printed_Goals of the entries;
- `VERSION`: the version identifier, the hash of the two files above
  (the Printed_Goals are named by their hashes in the first);
- `ci/`: the CI corpus (criterion 10), with a `metadata.csexp` of its
  own for the entries that the CI selection rule takes and every
  Canary_Goal, their `goals/`, `RELEASE` with the version of the release
  that it is cut from, and, when the sources are given, `sources/` with
  the file of every entry and the `why3find.json` of its project, so
  that the differential tests can run Sessions on them.
"""

import os
from dataclasses import dataclass, field

import csexp

REASONS = ("not-hard", "export-failure", "license")


class ExportError(Exception):
    pass


@dataclass(frozen=True)
class Params:
    fast_micros: int
    hard_micros: int
    limit_micros: int
    repetitions: int


@dataclass
class Measurement:
    run_id: str
    smoke: bool
    status: str
    params: Params
    config_hash: bytes
    records: list
    candidates: list
    # Task_Hash in hex -> the bytes of the print.
    goals: dict
    raw_hash: bytes = b""
    # The version of the Canary_Suite's source: the hash of its files.
    canary_version: str = ""
    # Path in the CI corpus -> bytes, for `ci/sources/`.
    sources: dict = field(default_factory=dict)


def key(record):
    return (record["project"], record["file"], record["path"])


def median(values):
    """The median of whole numbers, as a whole number: the mean of the two
    middle ones, rounded down, for an even count."""
    ordered = sorted(values)
    half = len(ordered) // 2
    return ordered[half] if len(ordered) % 2 else (ordered[half - 1] + ordered[half]) // 2


def hardness(repetitions, params):
    """The rule *hard* of R6.1 for the repetitions of one candidate: `None`
    for a candidate that is not hard, else its class, the median time to a
    proof (`None` without a proof) and the number of repetitions with one.

    Hard: the Local_Fast_Pass proves it in no repetition, and the median
    time to a proof exceeds `hard_micros` (proved-hard) or a repetition
    ends without a proof (unsolved)."""
    if any(r["fast_proved"] for r in repetitions):
        return None
    times = [r["proof_micros"] for r in repetitions if r["proved"]]
    middle = median(times) if times else None
    if len(times) < len(repetitions):
        return ("unsolved", middle, len(times))
    if middle > params.hard_micros:
        return ("proved-hard", middle, len(times))
    return None


def rust_place(file):
    """(crate, module, function) of a Coma file that Creusot wrote as
    `…/<crate>_<kind>/<module>/…/<function>.coma`. A file that is not
    under such a directory is its own function, in no crate."""
    parts = file.split("/")
    stem = parts[-1].rsplit(".", 1)[0]
    for i, part in enumerate(parts[:-1]):
        for kind in ("_rlib", "_bin"):
            if part.endswith(kind):
                inner = parts[i + 1:-1]
                module = inner[0] if inner else ""
                return part[: -len(kind)], module, "::".join(inner[1:] + [stem])
    return "", "", stem


def _failure(candidate, portfolio, goals):
    """Why the candidate cannot be exported, or `None`: every prover of the
    reference Portfolio must have printed it as one task, and the bytes
    must be there and hash to the recorded Task_Hash (criterion 1)."""
    if candidate is None:
        return "no print was captured"
    by_prover = {}
    for p in candidate["prints"]:
        by_prover.setdefault(p["prover"].split("@")[0], []).append(p)
    for prover in portfolio:
        prints = by_prover.get(prover, [])
        if len(prints) != 1:
            return "%d prints for %s" % (len(prints), prover)
        p = prints[0]
        if p["tasks"] != 1:
            return "the driver of %s prints %d tasks" % (prover, p["tasks"])
        data = goals.get(p["task_hash"])
        if data is None:
            return "the print for %s is missing" % prover
        if csexp.task_hash(data, p["driver"], p["pipeline"]).hex() != p["task_hash"]:
            return "the print for %s does not hash to its Task_Hash" % prover
    if len(candidate["goal_hash"]) != 64:
        return "no Goal_Hash"
    return None


def _prints(candidate, portfolio):
    by_prover = {p["prover"].split("@")[0]: p for p in candidate["prints"]}
    return [
        [prover, by_prover[prover]["version"], by_prover[prover]["driver"], by_prover[prover]["pipeline"],
         bytes.fromhex(by_prover[prover]["task_hash"]), by_prover[prover]["extension"]]
        for prover in sorted(portfolio)
    ]


def _entry(e):
    h = e["hardness"]
    return [
        "entry",
        ["source", e["project"], e["commit"], e["license"], e["file"]],
        ["rust", e["crate"], e["module"], e["function"]],
        ["goal", e["path"], bytes.fromhex(e["goal_hash"]), e["siblings"], e["status"]],
        ["tools", e["creusot"], e["why3"], e["why3find"]],
        ["prints", *e["prints"]],
        ["hardness"] if h is None else ["hardness", h[0], [] if h[1] is None else [h[1]], h[2]],
        ["canary"] if e["canary"] is None else ["canary", e["canary"]],
    ]


def metadata_bytes(m, entries):
    p = m.params
    return csexp.dump([
        "corpus-metadata",
        ["params", p.fast_micros, p.hard_micros, p.limit_micros, p.repetitions],
        ["measurement", m.run_id, m.raw_hash, m.config_hash, "smoke" if m.smoke else "full"],
        ["entries", *(_entry(e) for e in entries)],
    ])


def exclusions_bytes(excluded):
    return csexp.dump(["corpus-exclusions", *([p, f, g, reason] for (p, f, g), reason in sorted(excluded.items()))])


def ci_selection(entries, ci, params):
    """The entries of the CI corpus (criterion 10): from each project the
    hard entries in the order of their times, the cheapest first, at most
    `per_project` and within the budget; and every Canary_Goal."""
    chosen = [e for e in entries if e["canary"] is not None]
    by_project = {}
    for e in entries:
        if e["canary"] is None:
            by_project.setdefault(e["project"], []).append(e)
    for project in sorted(by_project):
        def cost(e):
            # A Goal without a proof in some repetition can take the limit.
            return params.limit_micros if e["hardness"][0] == "unsolved" else e["hardness"][1]
        spent = 0
        taken = 0
        for e in sorted(by_project[project], key=lambda e: (cost(e), e["file"], e["path"])):
            if taken == ci.per_project or spent + cost(e) > ci.budget_micros:
                break
            chosen.append(e)
            spent += cost(e)
            taken += 1
    return sorted(chosen, key=key)


def build(config, m):
    """The files of the release of the measurement `m` under `config`:
    a dictionary from the path in the release to the bytes."""
    if m.status != "complete":
        raise ExportError("the hardness measurement %s is %s: no release is made of it" % (m.run_id, m.status))
    if m.config_hash != config.hash:
        raise ExportError("the hardness measurement was not run under this corpus configuration")
    if m.params.repetitions < 1:
        raise ExportError("a measurement without a repetition")
    by_candidate = {}
    for r in m.records:
        by_candidate.setdefault(key(r), []).append(r)
    captured = {}
    for c in m.candidates:
        if key(c) in captured:
            raise ExportError("two capture records for %s" % (key(c),))
        captured[key(c)] = c
    for k in captured:
        if k not in by_candidate:
            raise ExportError("a print without a measurement: %s" % (k,))
    projects = {s.name: s for s in config.sources}

    entries = []
    excluded = {}
    for k in sorted(by_candidate):
        repetitions = by_candidate[k]
        project, file, path = k
        numbers = sorted(r["repetition"] for r in repetitions)
        if numbers != list(range(m.params.repetitions)):
            raise ExportError("%s: repetitions %s of %d" % (k, numbers, m.params.repetitions))
        canary = repetitions[0]["canary"]
        if any(r["canary"] != canary for r in repetitions):
            raise ExportError("%s: a canary in one repetition only" % (k,))
        candidate = captured.get(k)
        if canary:
            # Criterion 5: every Canary_Goal is in the release. One that
            # was proved, or that cannot be exported, stops the export.
            if project != config.canaries.name:
                raise ExportError("%s: a canary outside the canary source" % (k,))
            if any(r["proved"] for r in repetitions):
                raise ExportError("%s: a Canary_Goal was proved in the hardness measurement" % (k,))
            why = _failure(candidate, config.reference_portfolio, m.goals)
            if why is not None:
                raise ExportError("%s: a Canary_Goal cannot be exported: %s" % (k, why))
            theory, _, goal = path.partition(".")
            c = config.canaries
            entries.append({
                "project": project, "commit": m.canary_version,
                "license": c.license, "file": file, "crate": "", "module": theory, "function": goal,
                "path": path, "goal_hash": candidate["goal_hash"], "siblings": "%s:%s" % (project, file),
                "status": "invalid", "creusot": "", "why3": config.why3, "why3find": config.why3find,
                "prints": _prints(candidate, config.reference_portfolio), "hardness": None,
                "canary": "%s/%s:%s.%s%s" % (c.directory, file, c.witness_theory, c.witness_prefix,
                                             goal[len(c.goal_prefix):]),
            })
            continue
        if project not in projects:
            raise ExportError("%s: a candidate of no source of the configuration" % (k,))
        source = projects[project]
        # One reason per excluded candidate (criterion 6), in this order.
        if source.license not in config.allow_licenses:
            excluded[k] = "license"
            continue
        hard = hardness(repetitions, m.params)
        if hard is None:
            excluded[k] = "not-hard"
            continue
        if _failure(candidate, config.reference_portfolio, m.goals) is not None:
            excluded[k] = "export-failure"
            continue
        crate, module, function = rust_place(file)
        entries.append({
            "project": project, "commit": source.commit, "license": source.license, "file": file,
            "crate": crate, "module": module, "function": function, "path": path,
            "goal_hash": candidate["goal_hash"], "siblings": "%s:%s" % (project, file),
            "status": "valid" if hard[2] > 0 else "unknown",
            "creusot": source.creusot, "why3": config.why3, "why3find": config.why3find,
            "prints": _prints(candidate, config.reference_portfolio), "hardness": hard, "canary": None,
        })

    files = {}
    metadata = metadata_bytes(m, entries)
    exclusions = exclusions_bytes(excluded)
    version = csexp.h(csexp.TAG_CORPUS, metadata, exclusions).hex()
    files["metadata.csexp"] = metadata
    files["exclusions.csexp"] = exclusions
    files["VERSION"] = (version + "\n").encode()

    def goals_of(chosen, prefix):
        for e in chosen:
            for p in e["prints"]:
                name = p[4].hex()
                files["%sgoals/%s%s" % (prefix, name, p[5])] = m.goals[name]

    goals_of(entries, "")
    ci = ci_selection(entries, config.ci, m.params)
    files["ci/metadata.csexp"] = metadata_bytes(m, ci)
    files["ci/RELEASE"] = (version + "\n").encode()
    goals_of(ci, "ci/")
    if m.sources:
        for e in ci:
            for name in ("%s/%s" % (e["project"], e["file"]), "%s/why3find.json" % e["project"]):
                if name not in m.sources:
                    raise ExportError("the source file %s of an entry of the CI corpus is missing" % name)
                files["ci/sources/" + name] = m.sources[name]
    return files


def version_of(files):
    return files["VERSION"].decode().strip()


def write(files, out):
    """Writes the files of a release under the directory `out`, which must
    not hold anything."""
    if os.path.exists(out) and os.listdir(out):
        raise ExportError("%s is not empty" % out)
    for name in sorted(files):
        path = os.path.join(out, name)
        os.makedirs(os.path.dirname(path), exist_ok=True)
        with open(path, "wb") as f:
            f.write(files[name])
