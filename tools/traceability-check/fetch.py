#!/usr/bin/env python3
"""Downloads what the CI system says about job outcomes (R7.11 criterion 3,
TB-18) for `traceability-check --outcomes DIR`.

    fetch.py DIR

Reads GitHub Actions' variables: GITHUB_API_URL, GITHUB_REPOSITORY,
GITHUB_RUN_ID and GITHUB_TOKEN. Writes two files into DIR:

    ci-jobs.json      the jobs of this run of the workflow, with their steps
    sched-runs.json   {"runs": [...]}: the completed runs of the scheduled
                      workflow (sched.yml), each with its commit, the time
                      it was created and its jobs with their steps

Nothing is decided here: the checker reads the files. Only the standard
library is used.
"""

import json
import os
import sys
import urllib.request

PER_PAGE = 100
# The scheduled workflow runs at most twice a night; this many runs reach
# back further than any age that the checker accepts.
SCHED_RUNS = 100


def get(url, token):
    request = urllib.request.Request(url, headers={"Accept": "application/vnd.github+json"})
    if token:
        request.add_header("Authorization", f"Bearer {token}")
    with urllib.request.urlopen(request, timeout=60) as response:
        return json.load(response)


def pages(url, key, token, most):
    """The items under `key` of every page of a listing, up to `most`."""
    items = []
    page = 1
    while len(items) < most:
        separator = "&" if "?" in url else "?"
        batch = get(f"{url}{separator}per_page={PER_PAGE}&page={page}", token)[key]
        items.extend(batch)
        if len(batch) < PER_PAGE:
            break
        page += 1
    return items[:most]


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    out = sys.argv[1]
    try:
        api = os.environ.get("GITHUB_API_URL", "https://api.github.com").rstrip("/")
        repository = os.environ["GITHUB_REPOSITORY"]
        run = os.environ["GITHUB_RUN_ID"]
    except KeyError as missing:
        sys.exit(f"fetch.py: {missing} is not set")
    token = os.environ.get("GITHUB_TOKEN", "")
    base = f"{api}/repos/{repository}/actions"
    os.makedirs(out, exist_ok=True)

    jobs = pages(f"{base}/runs/{run}/jobs?filter=latest", "jobs", token, 1000)
    with open(os.path.join(out, "ci-jobs.json"), "w") as f:
        json.dump({"jobs": jobs}, f)

    runs = []
    for scheduled in pages(f"{base}/workflows/sched.yml/runs?status=completed", "workflow_runs", token, SCHED_RUNS):
        runs.append(
            {
                "head_sha": scheduled["head_sha"],
                "created_at": scheduled["created_at"],
                "jobs": pages(f"{base}/runs/{scheduled['id']}/jobs?filter=latest", "jobs", token, 1000),
            }
        )
    with open(os.path.join(out, "sched-runs.json"), "w") as f:
        json.dump({"runs": runs}, f)
    print(f"fetch.py: {len(jobs)} jobs of run {run}, {len(runs)} runs of the scheduled workflow")


if __name__ == "__main__":
    main()
