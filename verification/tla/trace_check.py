#!/usr/bin/env python3
"""Trace validation (R1.5 criterion 10): checks that a trace of the
Coordinator's shell is a behaviour of verification/tla/Cluster.tla.

    trace_check.py [--retries N] [--corrupt] [--keep] TRACE_FILE

The trace file has one canonical S-expression per step of the dp-core
Coordinator machine: component, sequence number, action, time, the input and
the effects. Each step becomes its action of the specification and one action
for each effect that the specification has: the loss of a peer whose
connection is closed, the failure of a Job, an assignment, and the report that
no Worker is eligible for a Job. Steps that change nothing in the model
(heartbeats, ticks, discards) are left out. TLC then searches for a behaviour
of Cluster.tla that takes exactly these actions; the invariants of Cluster.cfg
are checked on the way. The trace must be that of a Coordinator that started
without a state file, so that no Worker is drained at its start, and to which
the operator sent no registry that leaves out a drained Worker.

Exit status 0: the trace is a behaviour of the specification. 1: it is not
(the step where it leaves the specification is printed). With --corrupt one
`Assign` is changed to another Worker first; the check must then fail, which
shows that the validation can fail.

Run inside the development shell, which provides `tlc`.
"""

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile


def parse(data):
    """Parses canonical S-expressions: `N:bytes` atoms and lists."""
    pos = 0

    def value():
        nonlocal pos
        if data[pos:pos + 1] == b"(":
            pos += 1
            items = []
            while data[pos:pos + 1] != b")":
                items.append(value())
            pos += 1
            return items
        colon = data.index(b":", pos)
        length = int(data[pos:colon])
        atom = data[colon + 1:colon + 1 + length]
        pos = colon + 1 + length
        return atom.decode()

    out = []
    while pos < len(data):
        if data[pos:pos + 1] in b"\n":
            pos += 1
            continue
        out.append(value())
    return out


def field(text, name):
    m = re.search(r"\b%s: (\d+)" % name, text)
    return int(m.group(1)) if m else None


def action_table():
    """verification/tla/actions.toml: for each action name of dp-core the
    action of the specification that a step with that name is ("" if none)."""
    here = os.path.dirname(os.path.abspath(__file__))
    table = {}
    name = None
    for line in open(os.path.join(here, "actions.toml")):
        m = re.match(r'(name|spec) = "(.*)"$', line.strip())
        if m and m.group(1) == "name":
            name = m.group(2)
        elif m:
            table[name] = m.group(2)
    return table


# The action names whose steps this script turns into actions of the
# specification. It must be the set that the table maps to one.
HANDLED = {"FrontEndJoined", "WorkerJoined", "Submit", "CancelCall", "Forward", "JobNotRun", "PeerLost", "Operator", "Assign"}

HASH = r"Hash \{ w0: (\d+), w1: (\d+), w2: (\d+), w3: (\d+) \}"


def events(records):
    table = action_table()
    mapped = {name for name, spec in table.items() if spec}
    if mapped != HANDLED:
        raise SystemExit("actions.toml maps %s to the specification, and this script handles %s" % (sorted(mapped), sorted(HANDLED)))
    return events_of(records, table)


def binary(prover, words):
    """A solver binary of the specification: one of one prover."""
    return "b%s-%s" % (prover, "-".join(words))


def event(action, peer=None, job=None, worker=None, binaries=()):
    return {"action": action, "peer": peer, "job": job, "worker": worker, "binaries": sorted(set(binaries))}


def main_event(seq, action, inp, table):
    """The action that the step itself is, or None."""
    peer, job = field(inp, "peer"), field(inp, "job")
    if action in ("FrontEndJoined", "PeerLost"):
        return event(action, peer)
    if action == "WorkerJoined":
        # Only a prover with a positive Calibration can be used.
        offered = [
            binary(m[0], m[1:5])
            for m in re.findall(r"Offer \{ prover: (\d+), binary: %s, velocity: Some\((\d+)\) \}" % HASH, inp)
            if int(m[5]) > 0]
        return event(action, peer, worker=field(inp, "worker"), binaries=offered)
    if action == "Submit":
        prover = field(inp, "prover")
        return event(action, peer, job, binaries=[binary(prover, m) for m in re.findall(HASH, inp)])
    if action in ("CancelCall", "Forward", "JobNotRun"):
        return event(action, peer, job)
    if action == "Operator":
        operation = re.search(r"\boperation: (\w+)", inp).group(1)
        # Remove shows as the loss of the Worker alone.
        return None if operation == "Remove" else event(operation, worker=field(inp, "worker"))
    if action not in table:
        raise SystemExit("step %s: the action %s is not in actions.toml" % (seq, action))
    if table[action] and action != "Assign":
        raise SystemExit("step %s: no rule for the action %s" % (seq, action))
    return None


def events_of(records, table):
    """The actions of the specification that the trace takes, with the
    sequence number of the step that each comes from."""
    out = []
    for _, _, seq, action, _, inp, effects, _, _ in records:
        losses, others = [], []
        for kind, body in re.findall(r"\b(Drop|Fail|Assign|NoEligible) \{([^}]*)", effects):
            if kind == "Drop":
                losses.append(event("PeerLost", field(body, "peer")))
            elif kind == "Fail":
                losses.append(event("JobFailed", job=field(body, "job")))
            elif kind == "Assign":
                others.append(event("Assign", field(body, "worker"), field(body, "job")))
            else:
                others.append(event("NoEligible", job=field(body, "job")))
        main = main_event(seq, action, inp, table)
        main = [main] if main else []
        # A Worker that connects again, and one that is revoked, lose their
        # old connection first.
        steps = losses + main if action in ("WorkerJoined", "Operator") else main + losses
        out += [(seq, e) for e in steps + others]
    return out


def module(evs, retries):
    q = lambda prefix, n: '"-"' if n is None else '"%s%s"' % (prefix, n)
    names = lambda key: sorted({e[key] for _, e in evs if e[key] is not None})
    sets = lambda prefix, xs: "{%s}" % ", ".join(q(prefix, x) for x in xs)
    rows = [
        '[a |-> "%s", p |-> %s, j |-> %s, d |-> %s, bs |-> %s]' % (
            e["action"], q("p", e["peer"]), q("j", e["job"]), q("d", e["worker"]), sets("", e["binaries"]))
        for _, e in evs]
    return """---- MODULE TraceCluster ----
EXTENDS Cluster, Sequences
VARIABLE i
TracePeers == %s
TraceIds == %s
TraceJobs == %s
TraceBinaries == %s
TraceNone == "none"
Trace == <<
  %s
>>
Step(e) ==
  CASE e.a = "FrontEndJoined" -> FrontEndJoined(e.p)
    [] e.a = "WorkerJoined" -> WorkerJoined(e.p, e.d, e.bs)
    [] e.a = "Submit" -> Submit(e.p, e.j, e.bs)
    [] e.a = "Assign" -> Assign(e.p, e.j)
    [] e.a = "NoEligible" -> NoEligible(e.j)
    [] e.a = "CancelCall" -> CancelCall(e.p, e.j)
    [] e.a = "Forward" -> Forward(e.p, e.j)
    [] e.a = "JobNotRun" -> JobNotRun(e.p, e.j)
    [] e.a = "JobFailed" -> e.j \\notin Held /\\ failures[e.j] = Retries /\\ UNCHANGED vars
    [] e.a = "Drain" -> Drain(e.d)
    [] e.a = "Register" -> Register(e.d)
    [] e.a = "Revoke" -> Revoke(e.d)
    [] e.a = "PeerLost" -> PeerLost(e.p) \\/ (e.p \\notin workers \\cup frontEnds /\\ UNCHANGED vars)
TraceNext == i <= Len(Trace) /\\ Step(Trace[i]) /\\ i' = i + 1
TraceSpec == Init /\\ i = 1 /\\ [][TraceNext]_<<vars, i>>
NotDone == i <= Len(Trace)
====
""" % (sets("p", names("peer")), sets("d", names("worker") or ["none"]), sets("j", names("job")),
       sets("", sorted({b for _, e in evs for b in e["binaries"]})), ",\n  ".join(rows)), """SPECIFICATION TraceSpec
CONSTANTS
  Peers <- TracePeers
  Ids <- TraceIds
  Jobs <- TraceJobs
  Binaries <- TraceBinaries
  Retries = %d
  None <- TraceNone
INVARIANTS
  NotDone
  TypeOK
  OnePlace
  OnlyWorkersRun
  OneConnection
  RevokedGone
  NoOrphans
""" % retries


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--retries", type=int, default=2)
    ap.add_argument("--corrupt", action="store_true")
    ap.add_argument("--keep", action="store_true", help="keep the generated module and TLC's output")
    ap.add_argument("trace")
    args = ap.parse_args()

    records = [r for r in parse(open(args.trace, "rb").read()) if r[0] == "trace" and r[1] == "coordinator"]
    evs = events(records)
    if not evs:
        raise SystemExit("%s: no step of the Coordinator changes the model" % args.trace)
    if args.corrupt:
        assigns = [k for k, (_, e) in enumerate(evs) if e["action"] == "Assign"]
        workers = sorted({e["peer"] for _, e in evs if e["action"] == "WorkerJoined"})
        if not assigns or len(workers) < 2:
            raise SystemExit("%s: nothing to corrupt" % args.trace)
        k = assigns[len(assigns) // 2]
        seq, assigned = evs[k]
        other = next(w for w in workers if w != assigned["peer"])
        # The same Job is assigned once more, to a Worker that the machine
        # did not choose.
        evs.insert(k + 1, (seq, event("Assign", other, assigned["job"])))

    here = os.path.dirname(os.path.abspath(__file__))
    work = tempfile.mkdtemp(prefix="trace-check-")
    try:
        shutil.copy(os.path.join(here, "Cluster.tla"), work)
        tla, cfg = module(evs, args.retries)
        open(os.path.join(work, "TraceCluster.tla"), "w").write(tla)
        open(os.path.join(work, "TraceCluster.cfg"), "w").write(cfg)
        p = subprocess.run(
            ["tlc", "-deadlock", "-workers", "1", "TraceCluster.tla", "-config", "TraceCluster.cfg"],
            cwd=work, capture_output=True, text=True,
            # Several checks at once must not share TLC's temporary files.
            env=dict(os.environ, JAVA_TOOL_OPTIONS="-Djava.io.tmpdir=" + work))
        out = p.stdout + p.stderr
        if args.keep:
            open(os.path.join(work, "tlc.out"), "w").write(out)
            print("kept in", work)
        violated = re.findall(r"Invariant (\w+) is violated", out)
        if violated == ["NotDone"]:
            print("%s: %d steps, %d actions of the specification: a behaviour of Cluster.tla"
                  % (args.trace, len(records), len(evs)))
            return 0
        if violated:
            print("%s: invariant %s is violated on the trace" % (args.trace, ", ".join(violated)))
            return 1
        if "Model checking completed. No error has been found." in out:
            depth = re.search(r"depth of the complete state graph search is (\d+)", out)
            k = int(depth.group(1)) if depth else 1
            seq, e = evs[min(k, len(evs)) - 1]
            print("%s: not a behaviour of Cluster.tla: after %d actions, step %s (%s) is not enabled"
                  % (args.trace, k - 1, seq, " ".join("%s=%s" % (k, v) for k, v in e.items() if v)))
            return 1
        print(out[-3000:])
        print("%s: TLC failed" % args.trace)
        return 2
    finally:
        if not args.keep:
            shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
