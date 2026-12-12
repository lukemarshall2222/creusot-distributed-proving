#!/usr/bin/env python3
"""The Corpus_Exporter (R6.1, design C19).

    python3 eval/corpus/export.py --measurement DIR --out DIR [--sources DIR] [--config FILE]

Makes the release of one hardness measurement
(`eval/scripts/corpus_hardness`, which captured the Printed_Goals through
the Front_End in dispatch mode) under the corpus configuration: the
metadata, the exclusion list, the Printed_Goals and the CI corpus; see
`release.py`. With --sources, the directory that the measurement read,
the CI corpus gets the source file of each of its entries. The version
identifier of the release is printed.

The raw data are checked against the hash in the run manifest first, so
a release is made of the data that the run wrote.
"""

import argparse
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(REPO, "eval", "scripts", "corpus_hardness"))

import config as corpus_config  # noqa: E402
import csexp  # noqa: E402
import release  # noqa: E402


def load_measurement(directory, config, sources=None):
    """The measurement of the raw data in `directory`."""
    with open(os.path.join(directory, "manifest.json")) as f:
        manifest = json.load(f)
    with open(os.path.join(directory, "records.jsonl"), "rb") as f:
        records_bytes = f.read()
    with open(os.path.join(directory, "candidates.jsonl"), "rb") as f:
        candidates_bytes = f.read()
    raw = csexp.h(csexp.TAG_CORPUS_RAW, records_bytes, candidates_bytes)
    if raw.hex() != manifest["raw_data_hash"]:
        raise release.ExportError("the raw data of %s are not those of its manifest" % directory)
    records = [json.loads(line) for line in records_bytes.splitlines()]
    candidates = [json.loads(line) for line in candidates_bytes.splitlines()]
    goals = {}
    for name in sorted(os.listdir(os.path.join(directory, "goals"))):
        with open(os.path.join(directory, "goals", name), "rb") as f:
            goals[name.split(".")[0]] = f.read()
    p = manifest["params"]
    m = release.Measurement(
        run_id=manifest["run_id"], smoke=manifest["smoke"], status=manifest["status"],
        params=release.Params(p["fast_micros"], p["hard_micros"], p["limit_micros"], p["repetitions"]),
        config_hash=bytes.fromhex(manifest["corpus_configuration_hash"]),
        records=records, candidates=candidates, goals=goals, raw_hash=raw,
        canary_version=manifest["canary_suite_version"])
    if sources is not None:
        import measure
        for project, root, file, settings, _ in measure.source_files(config, sources, allow_absent=manifest["smoke"]):
            with open(os.path.join(root, file), "rb") as f:
                m.sources["%s/%s" % (project, file)] = f.read()
            m.sources["%s/why3find.json" % project] = settings
    return m


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--measurement", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--sources")
    ap.add_argument("--config", default=os.path.join(REPO, corpus_config.DEFAULT))
    args = ap.parse_args(argv)
    try:
        config = corpus_config.load(args.config)
        files = release.build(config, load_measurement(args.measurement, config, args.sources))
        release.write(files, args.out)
    except (release.ExportError, corpus_config.ConfigError) as e:
        print("export: %s" % e, file=sys.stderr)
        return 2
    print(release.version_of(files))
    return 0


if __name__ == "__main__":
    sys.exit(main())
