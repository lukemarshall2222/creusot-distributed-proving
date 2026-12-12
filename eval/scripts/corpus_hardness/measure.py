"""The hardness measurement of the corpus (R6.1; protocol of R6.3).

    python3 eval/scripts/corpus_hardness fetch --sources DIR
    python3 eval/scripts/corpus_hardness run --sources DIR --out DIR [--smoke] [--run-id ID]
            [--params FILE] [--frontend PROGRAM] [--parallel N] [--file-timeout SECONDS]
            [--max-files N] [--config FILE]

`fetch` checks every source of the corpus configuration out at its pinned
commit, as DIR/<name>. `run` proves every candidate from scratch with
why3find's default strategy through the Front_End, once per repetition,
and writes the raw data of the run under --out, which is
`eval/raw/corpus/<run-id>/` for a run that is kept:

  manifest.json     the run manifest (R6.3 criterion 4)
  records.jsonl     one record per candidate and repetition (criterion 9)
  candidates.jsonl  one record per candidate: its Goal_Hash and its prints
  goals/            the Printed_Goals, named by their Task_Hashes

A candidate is a Goal of a Coma file of a source: `<theory>.<goal>` of the
file, before any tactic. Each file is proved in a directory of its own,
with the `why3find.json` of its project in which the budget of the first
pass and the time limit are the pre-registered values. The Front_End
prints every Goal for every prover of the project (`DP_EXPORT_INDEX`) and
runs every prover that takes a seed option with the seed derived from the
run seed (`DP_RUN_SEED`, `DP_REPETITION`). The time to a proof of a
candidate is the prover time of all the runs of its proof search, in
reference microseconds.

The run reads `eval/rq/corpus.toml` and starts nothing while that file is
absent or lacks a field (R6.2 criterion 2). With --smoke it reads the
test values of `eval/tests/fixtures/smoke-params.toml`, runs one
repetition and sets the smoke flag. --max-files, for smoke runs only,
takes the first N files of each source.

The Canary_Goals of the configuration are run in the same way, as the
canary pass (R6.3 criterion 6): a Canary_Goal that is proved fails the run.

Run inside the development shell, which provides the provers, the
patched why3find (`DP_WHY3FIND`), the Lock_File (`DP_LOCK`) and Creusot's
prelude (`DP_CREUSOT_HOME`).
"""

import argparse
import concurrent.futures
import datetime
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import time
import tomllib

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
sys.path.insert(0, os.path.join(REPO, "eval", "corpus"))
sys.path.insert(0, HERE)

import config as corpus_config  # noqa: E402
import csexp  # noqa: E402
import derive  # noqa: E402
import prereg  # noqa: E402

CONFIGURATION = "default-strategy"


class RunError(Exception):
    pass


def complete(node):
    if isinstance(node, dict) and "prover" in node:
        return True
    if isinstance(node, dict) and isinstance(node.get("children"), list):
        return all(complete(c) for c in node["children"])
    return False


def depth(node):
    if isinstance(node, dict) and isinstance(node.get("children"), list):
        return 1 + max([depth(c) for c in node["children"]], default=0)
    return 0


def canary_why3find_json(config):
    """The `why3find.json` of the canary source: the provers of the
    reference Portfolio and why3find's splitting tactic."""
    return (json.dumps({
        "fast": 0.2, "time": 1.0, "depth": 4, "packages": [],
        "provers": list(config.reference_portfolio), "tactics": ["split_vc"], "drivers": [], "warnoff": [],
    }, indent=2) + "\n").encode()


def with_limits(why3find_json, params):
    """The project's `why3find.json` with the pre-registered budget of the
    first pass and time limit."""
    doc = json.loads(why3find_json)
    doc["fast"] = params.fast_micros / 1_000_000
    doc["time"] = params.limit_micros / 1_000_000
    return json.dumps(doc).encode()


def source_files(config, sources, max_files=None, allow_absent=False):
    """[(project, root directory, file, why3find.json bytes, canary)], in
    order. With `allow_absent`, a source without a directory has no file:
    the sources of a CI corpus hold the files of its entries only."""
    out = []
    for s in config.sources:
        root = os.path.join(sources, s.name)
        if not os.path.isdir(os.path.join(root, s.directory)):
            if allow_absent:
                continue
            raise RunError("source %s: %s is missing; run `fetch` first" % (s.name, os.path.join(root, s.directory)))
        with open(os.path.join(root, s.why3find_json), "rb") as f:
            settings = f.read()
        files = []
        for base, _, names in os.walk(os.path.join(root, s.directory)):
            files += [os.path.relpath(os.path.join(base, n), root) for n in names if n.endswith(".coma")]
        files.sort()
        for file in files[:max_files]:
            out.append((s.name, root, file, settings, False))
    c = config.canaries
    # The canary files of the sources, when they are there (a CI corpus
    # has them), else those of this repository.
    root = os.path.join(sources, c.name)
    if not all(os.path.exists(os.path.join(root, file)) for file in c.files):
        root = os.path.join(REPO, c.directory)
    for file in c.files:
        out.append((c.name, root, file, canary_why3find_json(config), True))
    return out


def check_commits(config, sources, smoke):
    """Every source is at its pinned commit. A directory without a
    repository, such as the sources of the CI corpus, passes in a smoke
    run only."""
    for s in config.sources:
        root = os.path.join(sources, s.name)
        if not os.path.exists(os.path.join(root, ".git")):
            if smoke:
                continue
            raise RunError("source %s: %s is no checkout, so its commit cannot be checked" % (s.name, root))
        head = subprocess.run(["git", "-C", root, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
        if head != s.commit:
            raise RunError("source %s is at %s, the configuration pins %s" % (s.name, head, s.commit))


def fetch(config, sources):
    for s in config.sources:
        root = os.path.join(sources, s.name)
        if not os.path.exists(os.path.join(root, ".git")):
            os.makedirs(sources, exist_ok=True)
            subprocess.run(["git", "clone", "--quiet", "--filter=blob:none", "--no-checkout", s.repository, root],
                           check=True)
        subprocess.run(["git", "-C", root, "checkout", "--quiet", s.commit], check=True)
        print("%s: %s" % (s.name, s.commit), flush=True)


def tool_env():
    home = os.environ.get("DP_CREUSOT_HOME")
    if not home or not os.environ.get("DP_WHY3FIND") or not os.environ.get("DP_LOCK"):
        raise RunError("DP_CREUSOT_HOME, DP_WHY3FIND or DP_LOCK is not set: run inside the development shell")
    env = dict(os.environ)
    env["PATH"] = os.path.join(home, "bin") + ":" + env["PATH"]
    env["DUNE_DIR_LOCATIONS"] = "why3find:lib:" + os.path.join(home, "share/why3find")
    env["WHY3CONFIG"] = os.path.join(home, "creusot_why3.conf")
    for name in ("DP_CLUSTER", "DP_MATRIX_SECONDS", "DP_RECORD"):
        env.pop(name, None)
    return env


def prove_file(frontend, env, root, file, settings, run_seed, repetition, goals_dir, timeout):
    """One file proved from scratch: the exit status (None when the run
    was cut off), the call records, the proofs and the export index."""
    work = tempfile.mkdtemp(prefix="corpus-")
    try:
        os.makedirs(os.path.dirname(os.path.join(work, file)) or work, exist_ok=True)
        shutil.copy(os.path.join(root, file), os.path.join(work, file))
        with open(os.path.join(work, "why3find.json"), "wb") as f:
            f.write(settings)
        record = os.path.join(work, ".record.jsonl")
        index = os.path.join(work, ".index.jsonl")
        env = dict(env, DP_RECORD=record, DP_EXPORT_DIR=goals_dir, DP_EXPORT_INDEX=index,
                   DP_RUN_SEED=str(run_seed), DP_REPETITION=str(repetition))
        start = time.time()
        error = None
        try:
            p = subprocess.run([frontend, "prove", "-f", "--no-autodetect", "--no-autoload", file],
                               cwd=work, env=env, capture_output=True, timeout=timeout)
            status = p.returncode
            if status not in (0, 1):
                error = p.stderr.decode(errors="replace")[-600:]
        except subprocess.TimeoutExpired:
            status, error = None, "file timeout"
            subprocess.run(["pkill", "-f", work], capture_output=True)

        def lines(path):
            if not os.path.exists(path):
                return []
            with open(path) as f:
                return [json.loads(line) for line in f]

        proofs = {}
        for base, _, names in os.walk(os.path.join(work, "why3find.proofs")):
            for n in names:
                with open(os.path.join(base, n)) as f:
                    for theory, goals in json.load(f).get("proofs", {}).items():
                        for goal, proof in goals.items():
                            proofs[(theory, goal)] = proof
        return {"status": status, "error": error, "wall": time.time() - start,
                "calls": lines(record), "proofs": proofs, "index": lines(index)}
    finally:
        shutil.rmtree(work, ignore_errors=True)


def records_of(project, file, canary, repetition, run, config, run_seed):
    """The raw records and the capture records of one file's run, and the
    faults found in it."""
    c = config.canaries
    ok = run["status"] in (0, 1)
    goal_hashes = {(i["theory"], i["goal"], i["path"]): i["goal_hash"] for i in run["index"]}
    commands = {i["prover"]: i["command"] for i in run["index"]}
    roots = set(run["proofs"]) | {(x["theory"], x["goal"]) for x in run["calls"]}
    records, captured, faults = [], [], []
    for theory, goal in sorted(roots):
        if canary and not (theory == c.theory and goal.startswith(c.goal_prefix)):
            # The witnesses of the canary file are no candidates.
            continue
        mine = [x for x in run["calls"] if x["theory"] == theory and x["goal"] == goal]
        proof = run["proofs"].get((theory, goal))
        proved = complete(proof)
        if not ok and not proved:
            # The file's run was cut off: no measurement of this candidate.
            continue
        jobs = []
        for x in mine:
            seed = x["seed"]
            command = commands.get(x["prover"])
            goal_hash = goal_hashes.get((theory, goal, x["path"]))
            if x["where"] == "local" and command is not None and goal_hash:
                expected = derive.derive(run_seed, x["prover"], command, bytes.fromhex(goal_hash), repetition)
                if expected != seed:
                    faults.append("%s %s.%s: %s ran with the seed %s, the derived seed is %s"
                                  % (file, theory, goal, x["prover"], seed, expected))
            jobs.append({
                "prover": x["prover"], "seed": derive.UNSEEDED if seed is None else seed, "step": x["step"],
                "path": x["path"], "limit_micros": x["limit_us"], "micros": x["time_us"], "label": x["label"],
                "where": x["where"], "task_hash": x["task_hash"],
            })
        spent = sum(x["time_us"] for x in mine)
        records.append({
            "project": project, "file": file, "path": "%s.%s" % (theory, goal),
            "configuration": CONFIGURATION, "repetition": repetition, "worker": "local", "canary": canary,
            "fast_proved": bool(proved and mine and depth(proof) == 0
                                and all(x["step"] == "fast" and x["path"] == "" for x in mine)),
            "proved": proved, "proof_micros": spent if proved else None, "spent_micros": spent,
            "result_cache_hits": sum(x["where"] not in ("local", "worker", "matrix") for x in mine),
            "jobs": jobs,
        })
        prints = sorted(
            ({"prover": i["prover"], "version": i["version"], "driver": i["driver"], "pipeline": i["pipeline"],
              "extension": i["extension"], "tasks": i["tasks"], "task_hash": i["task_hash"]}
             for i in run["index"] if (i["theory"], i["goal"], i["path"]) == (theory, goal, "")),
            key=lambda p: p["prover"])
        captured.append({"project": project, "file": file, "path": "%s.%s" % (theory, goal),
                         "goal_hash": goal_hashes.get((theory, goal, ""), ""), "prints": prints})
    return records, captured, faults


def lock_tools(lock_path):
    with open(lock_path, "rb") as f:
        data = f.read()
    system = {"arm64": "aarch64", "x86_64": "x86_64"}.get(platform.machine(), platform.machine()) + "-" + \
        platform.system().lower()
    tools = {}
    for tool in tomllib.loads(data.decode()).get("tool", []):
        hashes = [p["hash"] for p in tool.get("platform", []) if p.get("platform") == system]
        tools[tool["name"]] = {"version": tool["version"], "hash": hashes[0] if hashes else None}
    return hashlib.sha256(data).hexdigest(), tools, system


def canary_version(config):
    """The version of the Canary_Suite's source: the hash of its files."""
    c = config.canaries
    digest = hashlib.sha256()
    for file in sorted(c.files):
        with open(os.path.join(REPO, c.directory, file), "rb") as f:
            digest.update(csexp.dump([file, f.read()]))
    return digest.hexdigest()


def raw_hash(records, candidates):
    return csexp.h(csexp.TAG_CORPUS_RAW, records, candidates)


def run(args):
    config = corpus_config.load(args.config)
    with open(args.config, "rb") as f:
        assert hashlib.sha256(f.read()).digest() == config.hash
    pre = prereg.load(args.smoke, args.params)
    prereg.check_against(pre, config)
    if args.max_files is not None and not args.smoke:
        raise RunError("--max-files is for smoke runs")
    check_commits(config, args.sources, args.smoke)
    env = tool_env()
    lock_hash, tools, system = lock_tools(env["DP_LOCK"])
    frontend = args.frontend or os.path.join(REPO, "target", "release", "dp-frontend")
    if not os.path.exists(frontend):
        raise RunError("%s is missing: build the Front_End, or name it with --frontend" % frontend)
    out = os.path.abspath(args.out)
    if os.path.exists(out) and os.listdir(out):
        raise RunError("%s is not empty" % out)
    goals_dir = os.path.join(out, "goals")
    os.makedirs(goals_dir)
    run_id = args.run_id or os.path.basename(out)
    files = source_files(config, args.sources, args.max_files, allow_absent=pre.smoke)
    planned = [(i, f) for i in range(pre.repetitions) for f in files]

    class Limits:
        fast_micros, limit_micros = pre.fast_micros, pre.limit_micros

    def one(job):
        repetition, (project, root, file, settings, canary) = job
        result = prove_file(frontend, env, root, file, with_limits(settings, Limits), pre.run_seed, repetition,
                            goals_dir, args.file_timeout)
        print("repetition %d, %s/%s: status %s, %.1fs" % (repetition, project, file, result["status"], result["wall"]),
              flush=True)
        return job, result

    records, captured, faults, missing, proved_canaries = [], {}, [], [], []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.parallel) as pool:
        for (repetition, (project, root, file, settings, canary)), result in pool.map(one, planned):
            if result["status"] not in (0, 1):
                missing.append({"project": project, "file": file, "repetition": repetition,
                                "configuration": CONFIGURATION, "error": result["error"]})
            new, prints, found = records_of(project, file, canary, repetition, result, config, pre.run_seed)
            faults += found
            records += new
            for p in prints:
                k = (p["project"], p["file"], p["path"])
                # The print of a Goal does not depend on the repetition.
                if captured.setdefault(k, p) != p:
                    faults.append("%s: the prints of two repetitions differ" % (k,))
            proved_canaries += [r for r in new if r["canary"] and r["proved"]]

    records.sort(key=lambda r: (r["project"], r["file"], r["path"], r["repetition"]))
    records_bytes = b"".join(csexp.json_line(r) for r in records)
    candidates_bytes = b"".join(csexp.json_line(captured[k]) for k in sorted(captured))
    with open(os.path.join(out, "records.jsonl"), "wb") as f:
        f.write(records_bytes)
    with open(os.path.join(out, "candidates.jsonl"), "wb") as f:
        f.write(candidates_bytes)

    # R6.3 criteria 7, 8, 10: a proved canary or a fault fails the run; a
    # measurement that is not there leaves it incomplete.
    status = "failed" if proved_canaries or faults else "incomplete" if missing else "complete"
    seeds = sorted({j["seed"] for r in records for j in r["jobs"] if j["seed"] != derive.UNSEEDED})
    unseeded = sorted({j["prover"] for r in records for j in r["jobs"] if j["seed"] == derive.UNSEEDED})
    commit = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
    manifest = {
        "question": "corpus",
        "run_id": run_id,
        "status": status,
        "smoke": pre.smoke,
        "planned_repetitions": pre.repetitions,
        "date": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d"),
        "repository_commit": commit,
        "corpus_configuration_hash": config.hash.hex(),
        "preregistration_hash": pre.hash.hex(),
        "corpus_version": None,
        "lock_file_hash": lock_hash,
        "tools": tools,
        "sources": {s.name: s.commit for s in config.sources},
        "canary_suite_version": canary_version(config),
        "machines": [{"system": system, "os": platform.platform(), "cores": os.cpu_count(), "workers": 0,
                      "calibrations": None}],
        "configurations": [CONFIGURATION],
        "reference_portfolio": list(config.reference_portfolio),
        "run_seed": pre.run_seed,
        "bootstrap_seed": None,
        "derived_seeds": seeds,
        "unseeded_provers": unseeded,
        "params": {"fast_micros": pre.fast_micros, "hard_micros": pre.hard_micros,
                   "limit_micros": pre.limit_micros, "repetitions": pre.repetitions},
        "file_timeout_seconds": args.file_timeout,
        "run_order_position": 0,
        "initial_state_hashes": {CONFIGURATION: hashlib.sha256(b"").hexdigest()},
        "raw_data_hash": raw_hash(records_bytes, candidates_bytes).hex(),
        "records": len(records),
        "candidates": len(captured),
        "missing": missing,
        "faults": faults,
        "proved_canaries": [{"file": r["file"], "path": r["path"], "repetition": r["repetition"],
                             "configuration": CONFIGURATION, "jobs": r["jobs"]} for r in proved_canaries],
        "notes": [
            "calibrations: the Front_End scales every limit and time by the Calibration of the machine; "
            "the values are not written to the raw data",
            "initial state: every file is proved in a new directory, so the Result_Cache, the .why3find cache, "
            "the Certificate_Store and the Lemma_Pool are empty; the hash is that of no bytes",
        ],
    }
    with open(os.path.join(out, "manifest.json"), "w") as f:
        json.dump(manifest, f, indent=1, sort_keys=True)
        f.write("\n")
    print("%s: %s; %d records of %d candidates, %d files without a measurement, %d canaries proved, %d faults"
          % (run_id, status, len(records), len(captured), len(missing), len(proved_canaries), len(faults)), flush=True)
    for fault in faults[:20]:
        print("fault: " + fault, file=sys.stderr)
    return 0 if status == "complete" else 1


def main(argv=None):
    ap = argparse.ArgumentParser(prog="corpus_hardness")
    sub = ap.add_subparsers(dest="command", required=True)
    f = sub.add_parser("fetch")
    f.add_argument("--sources", required=True)
    f.add_argument("--config", default=os.path.join(REPO, corpus_config.DEFAULT))
    r = sub.add_parser("run")
    r.add_argument("--sources", required=True)
    r.add_argument("--out", required=True)
    r.add_argument("--smoke", action="store_true")
    r.add_argument("--params")
    r.add_argument("--run-id")
    r.add_argument("--frontend")
    r.add_argument("--parallel", type=int, default=1)
    r.add_argument("--file-timeout", type=float, default=3600)
    r.add_argument("--max-files", type=int)
    r.add_argument("--config", default=os.path.join(REPO, corpus_config.DEFAULT))
    args = ap.parse_args(argv)
    try:
        if args.command == "fetch":
            fetch(corpus_config.load(args.config), args.sources)
            return 0
        if args.params is None:
            args.params = os.path.join(REPO, prereg.SMOKE_PARAMS if args.smoke else prereg.PATH)
        return run(args)
    except (RunError, prereg.PreregError, corpus_config.ConfigError) as e:
        print("corpus_hardness: %s" % e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
