#!/usr/bin/env python3
"""Trace validation (R1.5 criterion 10, Property 10): checks that the traces of
a run of the Front_End, the Coordinator and the Workers are a behaviour of
verification/tla/Coordinator.tla.

    validate.py [--slack MICROS] [--retries N] [--jobs N] [--corrupt] [--keep]
                [--unmodelled FILE] RUN_DIR...

A run directory holds `<component>.<start>.trace` for every start of every
component. Each trace is a sequence of records (docs/formats/event-trace.abnf).

Every run is checked in two ways.

1. The records: each file reads as records of one component, whose sequence
   numbers count from 1; every action is one of verification/tla/actions.toml;
   and every message that a step received was sent by a step of the other end.
2. The behaviour: the steps become actions of Coordinator.tla, and TLC looks for
   an order of them that the specification allows, among those that keep the
   order of each component, put the sending of a message before its receipt, and
   put a step before another one that is more than the slack later
   (CoordinatorTrace.tla).

The specification has one Session, and this check does not tell which steps of a
trace are the parts of a certification. A run with more than one Session or with
certification, or with a component that does not follow the protocol on
purpose, is listed with the reason, and only its records are checked.

Exit status 0: every run passed, and at least one is a behaviour. 1: a run did
not pass. 2: there was nothing to check, or a directory without traces.

With --corrupt one step of each run is changed, and the check must fail.

Run inside the development shell, which provides `tlc`."""

import argparse
import collections
import concurrent.futures
import glob
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
SPECS = os.path.dirname(HERE)
sys.path.insert(0, SPECS)
from trace_check import HASH, action_table, parse  # noqa: E402


class Bad(Exception):
    """The records of a run are not those of a run."""


class Unmodelled(Exception):
    """The specification has no such run."""


# ---- The records ------------------------------------------------------------

Message = collections.namedtuple("Message", "connection id kind about")


class Record:
    def __init__(self, fields, where):
        if len(fields) != 9 or fields[0] != "trace":
            raise Bad("%s: not a record of a trace" % where)
        _, self.component, seq, self.action, now, self.input, self.effects, received, sent = fields
        self.seq, self.now, self.where = int(seq), int(now), where
        message = lambda m: Message(m[0], int(m[1]), m[2], m[3])
        self.received = message(received[0]) if received else None
        self.sent = [message(m) for m in sent]
        self.name = re.match(r"\w+", self.input).group(0)

    def number(self, name):
        m = re.search(r"\b%s: (?:Some\()?(\d+)" % name, self.input)
        return int(m.group(1)) if m else None

    def effect_list(self):
        """The effects in order: the name and the numbers of each."""
        out = []
        for name, body in re.findall(r"\b([A-Z]\w+)(?: \{ ([^{}]*(?:\[[^\]]*\])?[^{}]*)\})?", self.effects):
            if name in ("Some", "None", "Attempt", "true", "false"):
                continue
            out.append((name, dict(re.findall(r"(\w+): ([\w]+)", body or ""))))
        return out


def read(path):
    data = open(path, "rb").read()
    try:
        values = parse(data)
    except (ValueError, IndexError, UnicodeDecodeError):
        raise Bad("%s: does not read as a trace" % path)
    records = [Record(v, "%s step %s" % (os.path.basename(path), v[2])) for v in values]
    if [r.seq for r in records] != list(range(1, len(records) + 1)):
        raise Bad("%s: a step is missing" % path)
    if len({r.component for r in records}) > 1:
        raise Bad("%s: the trace of more than one component" % path)
    return records


# Only these come from a component that has no trace: the operator's program.
FROM_OPERATOR = {"operator", "registry", "revocation", "status-request"}


def check_records(files, followed):
    """Checks `files` (name -> records). Returns which record sent the message
    that a record received: (file, index) -> (file, index). `followed`: every
    component of the run follows the protocol, and so has a trace."""
    actions = action_table()
    sent = {}
    for name, records in files.items():
        for k, r in enumerate(records):
            if r.action not in actions:
                raise Bad("%s: the action %s is not in actions.toml" % (r.where, r.action))
            for m in r.sent:
                sent[(m.connection, m.id, name)] = (k, m)
    receipts = {}
    for name, records in files.items():
        for k, r in enumerate(records):
            m = r.received
            if m is None:
                continue
            found = [(other, sent[(m.connection, m.id, other)]) for other in files
                     if other != name and (m.connection, m.id, other) in sent]
            if not found:
                if not followed or (m.kind in FROM_OPERATOR and r.component == "coordinator"):
                    continue
                raise Bad("%s: received %s, which nobody sent" % (r.where, m))
            other, (at, original) = found[0]
            if original != m:
                raise Bad("%s: received %s, but %s was sent" % (r.where, m, original))
            receipts[(name, k)] = (other, at)
    return receipts


# ---- The steps as actions of the specification ------------------------------

def event(a, g="", n=0, w="", x=""):
    return {"a": a, "g": g, "n": n, "w": w, "x": x}


class Run:
    """The events of one run, by component."""

    def __init__(self, files, receipts, retries, slack):
        self.files, self.receipts, self.retries, self.slack = files, receipts, retries, slack
        starts = collections.defaultdict(list)
        for name in files:
            component, start = name.rsplit(".", 2)[0], int(name.rsplit(".", 2)[1])
            starts[component].append((start, name))
        self.starts = {c: [name for _, name in sorted(s)] for c, s in starts.items()}
        if "coordinator" not in self.starts:
            raise Unmodelled("no trace of a Coordinator")
        if "front-end" not in self.starts:
            raise Unmodelled("no trace of a Front_End")
        if len(self.starts["front-end"]) > 1 or any(c.startswith("front-end-") for c in self.starts):
            raise Unmodelled("more than one Session")
        self.front_end = files[self.starts["front-end"][0]]
        self.read_calls()
        self.read_workers()
        # name -> for each record its events.
        self.events = {}
        self.front_end_events()
        self.coordinator_events()
        for component, names in self.starts.items():
            if component.startswith("worker-"):
                self.worker_events(names)

    # What the Front_End's trace says about each of its calls.
    def read_calls(self):
        # call -> the entries of its configuration list that it submitted,
        # by the numbers of the Jobs.
        self.submitted, self.answers, self.proved_jobs = {}, {}, set()
        # The Results whose Invalid answer ended a Race (the policy `stop`).
        self.stopping_jobs = set()
        self.unmodelled_calls = set()
        opened = {}
        cluster = False
        self.cluster_on = False
        # What says which fallback option the Session has.
        went_home = unresolved = False
        mode = {}
        self.mode = mode
        if not self.front_end:
            raise Bad("the trace of the Front_End is empty")
        for r in self.front_end:
            effects = r.effect_list()
            rid = r.number("rid")
            names = [name for name, _ in effects]
            if "Certify" in names or r.name == "Certificate":
                raise Unmodelled("certification")
            if r.name == "SessionStart":
                cluster = self.cluster_on = "cluster: true" in r.input
            submits = {e["rid"] for name, e in effects if name == "Submit"}
            if any(name == "StartLocal" and e["rid"] in submits for name, e in effects):
                raise Unmodelled("a Race with a local member")
            for name, e in effects:
                if name == "Submit":
                    self.submitted.setdefault(int(e["rid"]), {})[int(e["seed"])] = int(e["config"])
                if name == "Answer":
                    self.answers[int(e["rid"])] = (r, e["reply"])
            if r.action == "ClusterLost":
                cluster = False
                left = names[names.index("LeaveCluster") if "LeaveCluster" in names else 0:]
                unresolved |= "Answer" in left
                went_home |= "StartLocal" in left
            if r.name in ("JobNotRun", "NoEligibleWorker"):
                # (An answer can also come from the outcome of another Job.)
                unresolved |= "Answer" in names
                went_home |= "StartLocal" in names
            if r.action == "ProverCall":
                opened[rid] = "Later" if "pass: Later" in r.input else "Fast"
            if r.action == "PrintFacts":
                if r.number("task_count") != 1:
                    self.unmodelled_calls.add(rid)
                elif rid in self.submitted:
                    mode[rid] = "cluster"
                elif opened.get(rid) == "Later" and not cluster:
                    mode[rid] = "fallback"
                    unresolved |= self.cluster_on and "Answer" in names
                    went_home |= self.cluster_on and "StartLocal" in names
                else:
                    mode[rid] = "fast"
                    if "Answer" in names:
                        # Kept from the Local_Fast_Pass by the Result_Cache,
                        # or late: nothing was run for it.
                        self.unmodelled_calls.add(rid)
            if r.action == "CacheHit":
                mode[rid] = "cache"
                if "reply: Valid" not in r.effects:
                    self.unmodelled_calls.add(rid)
            if r.action == "RemoteResult" and "reply: Valid" in r.effects:
                self.proved_jobs.add((rid, r.number("seed")))
            elif r.action == "RemoteResult" and "CancelJob" in names and "answer: Invalid" in r.input:
                self.stopping_jobs.add((rid, r.number("seed")))
        self.fallback = "unresolved" if unresolved and not went_home else "local"
        # The length of each configuration list, as far as it was submitted:
        # a race that ends before its last entry is submitted is one of a
        # shorter list to the specification.
        self.sizes = {rid: 1 + max(jobs.values()) for rid, jobs in self.submitted.items()}
        self.members = max(self.sizes.values(), default=1)
        # The number of a Job in the specification is that of its entry, and
        # Members more for each Job of the same entry before it: only the
        # replacement of a Job has its entry.
        self.numbers = {}
        for rid, jobs in self.submitted.items():
            before = collections.Counter()
            for seed, entry in sorted(jobs.items()):
                self.numbers[(rid, seed)] = 1 + entry + self.members * before[entry]
                before[entry] += 1
        self.proved_jobs = {(rid, self.number(rid, seed)) for rid, seed in self.proved_jobs}
        self.stopping_jobs = {(rid, self.number(rid, seed)) for rid, seed in self.stopping_jobs}
        self.jobs = max([self.members, *self.numbers.values()])
        # call -> the numbers of its open Jobs, and of those that wait, as the
        # steps go on; the calls with a Job that has an outcome; and the
        # number of the last join.
        self.going = {rid: set() for rid in self.submitted}
        self.entries_left = {rid: set(range(1, 1 + size)) for rid, size in self.sizes.items()}
        self.with_outcome, self.heard = set(), 0
        for rid in opened:
            answer = self.answers.get(rid)
            # A local run without a proof: the Goal's next call is another Goal
            # of the specification.
            if rid not in mode or (mode[rid] == "fast" and answer and answer[1] != "Valid"):
                self.unmodelled_calls.add(rid)
        wrong = self.unmodelled_calls & set(self.submitted)
        if wrong:
            raise Bad("the calls %s were submitted and not run" % sorted(wrong))
        self.goals = {rid: "g%d" % rid for rid in opened if rid not in self.unmodelled_calls}
        self.joins = {}
        for r in self.front_end:
            for m in r.sent:
                if m.kind == "front-end-hello":
                    self.joins.setdefault(m.connection, len(self.joins) + 1)

    def number(self, rid, seed):
        if (rid, seed) not in self.numbers:
            raise Bad("the Job %d of the call %d was never submitted" % (seed, rid))
        return self.numbers[(rid, seed)]

    def submissions(self, effects):
        """The Jobs that a step of the Front_End submits."""
        steps = []
        for name, e in effects:
            if name == "Submit":
                rid, n = int(e["rid"]), self.number(int(e["rid"]), int(e["seed"]))
                self.going[rid].add(n)
                self.entries_left[rid].discard(n)
                steps.append(event("PrintFacts", self.goals[rid], n))
        return steps

    def job_ended(self, rid, n, answered, outcome):
        """What follows in the specification when a Job ends without a proof:
        nothing, unless the step answered the call because the Race deadline
        had passed. There a race with Jobs left goes on, and one that nobody
        ran goes home."""
        self.going[rid].discard(n)
        if outcome:
            self.with_outcome.add(rid)
        ended = not self.going[rid] and not self.entries_left[rid]
        home = self.fallback == "local" and rid not in self.with_outcome
        return [event("TickGoal", self.goals[rid])] if answered and not (ended and not home) else []

    def read_workers(self):
        self.credentials = {}
        refused, self.listed_later = set(), set()
        provers, offers = set(), {}
        for name in self.starts["coordinator"]:
            for r in self.files[name]:
                if r.name == "WorkerHello":
                    worker = r.received.about
                    if "registered: true" in r.input:
                        self.credentials[r.number("worker")] = worker
                        if worker in refused:
                            self.listed_later.add(worker)
                    else:
                        refused.add(worker)
                if r.name == "Submit" and r.action == "Submit":
                    provers.add((r.number("prover"), frozenset(re.findall(HASH, r.input))))
        self.provers = provers
        self.speeds = {}
        self.workers = set(self.credentials.values())

    def worker(self, r):
        return self.credential(r.number("worker"))

    def job(self, about):
        """A Job of the specification from the identifier of one."""
        _, call, seed = about.split("/")
        return "g%s" % call, self.number(int(call), int(seed))

    def offer(self, r):
        found = {int(m[0]): (tuple(m[1:5]), int(m[5])) for m in re.findall(
            r"Offer \{ prover: (\d+), binary: %s, velocity: Some\((\d+)\) \}" % HASH, r.input)}
        usable = [p in found and found[p][0] in listed and found[p][1] > 0 for p, listed in self.provers]
        if not all(usable):
            if any(usable):
                raise Unmodelled("a Worker that can run the Jobs of some provers only")
            return 101
        speed = tuple(found[p][1] for p, _ in sorted(self.provers, key=lambda p: p[0]))
        return self.speeds.setdefault(speed, len(self.speeds) + 1)

    def answer_of(self, job):
        return "proof" if job in self.proved_jobs else "invalid" if job in self.stopping_jobs else "noproof"

    def front_end_events(self):
        name = self.starts["front-end"][0]
        out = self.events[name] = []
        for k, r in enumerate(self.front_end):
            # The Session starts when it connects, before the first turn.
            first = [event("SessionStart")] if k == 0 else []
            out.append(first + self.front_end_step(r))

    def front_end_step(self, r):
        effects = r.effect_list()
        rid = r.number("rid")
        g = self.goals.get(rid)
        answered = [int(e["rid"]) for name, e in effects if name == "Answer"]
        if r.received and r.received.kind == "revocation":
            return [event("Revoked", w=r.received.about)]
        if r.action == "FinalWrite":
            open_calls = [c for c in self.goals if c not in self.answers]
            return [] if open_calls else [event("FinalWrite")]
        if r.action == "ClusterJoined":
            join = r.number("connection") + 1
            if join != self.heard and (self.heard, join) != (0, 1):
                # Each open Job has a replacement, which waits.
                for rid, jobs in self.going.items():
                    after = {n + self.members for n in jobs if n + self.members <= self.jobs}
                    self.going[rid] = {n for n in jobs if n + self.members not in after}
                    self.entries_left[rid] |= after
            self.heard = join
            return [event("ClusterJoined", n=join)] + self.submissions(effects)
        if r.action in ("Tick", "ClusterLost"):
            names = [name for name, _ in effects]
            late = len(answered)
            if r.action == "ClusterLost":
                late = names[:names.index("LeaveCluster")].count("Answer") if "LeaveCluster" in names else 0
            steps = [event("TickGoal", self.goals[c]) for c in answered[:late] if c in self.goals]
            return steps + ([event("ClusterLost")] if r.action == "ClusterLost" else [])
        if g is None or r.action == "Discard":
            return []
        if r.action == "ProverCall":
            return [event("GoalAnnounced", g)]
        if r.action == "CacheHit":
            return [event("CacheHit", g)]
        if r.action == "PrintFacts":
            mode = self.mode[rid]
            if mode == "fast":
                return [event("ProverCall", g)]
            steps = [event("ProverCall", g), event("Escalate", g, self.sizes.get(rid, min(self.sizes.values(), default=1)))]
            if mode == "cluster":
                return steps + self.submissions(effects)
            late = rid in answered and self.fallback == "local"
            return steps + ([event("TickGoal", g)] if late else [])
        if r.name == "LocalRun":
            if self.mode[rid] == "fast":
                return [event("FastPassProof", g)]
            return [event("FallbackExit", g, x="proof" if "reply: Valid" in r.effects else "noproof")]
        if r.name == "RemoteResult":
            n = self.number(rid, r.number("seed"))
            if self.answers.get(rid, (r,))[0].seq < r.seq:
                return [event("LateResult", g, n)]
            answer = self.answer_of((rid, n))
            follows = self.job_ended(rid, n, rid in answered and answer == "noproof", True)
            return [event("RemoteResult", g, n, x=answer)] + follows + self.submissions(effects)
        if r.name in ("JobNotRun", "NoEligibleWorker"):
            # (That no Worker is eligible is acted on after a wait, in a step
            # that receives nothing.)
            if r.received is None and r.name == "JobNotRun":
                raise Unmodelled("a Job that the Front_End could not print")
            n = self.number(rid, r.number("seed"))
            follows = self.job_ended(rid, n, rid in answered, False)
            return [event("NotRun" if r.name == "JobNotRun" else "NoWorker", g, n)] + follows + self.submissions(effects)
        if r.name == "CancelCall":
            return [event("Withdraw", g)]
        raise Bad("%s: no rule for the action %s" % (r.where, r.action))

    def coordinator_events(self):
        for start, name in enumerate(self.starts["coordinator"]):
            jobs, peers = {}, {}
            session = None
            out = self.events[name] = []
            for k, r in enumerate(self.files[name]):
                steps = []
                if start > 0 and k == 0:
                    steps += [event("Crash"), event("Restart")]
                peer = r.number("peer")
                effects = r.effect_list()
                about = r.received.about if r.received else None
                losses = [int(e["peer"]) for n, e in effects if n == "Drop"]
                if r.name == "Disconnected":
                    losses.append(peer)
                joined = any(n == "Welcome" for n, _ in effects)
                if r.action == "WorkerJoined" and joined:
                    # The steps of the old connection go with the new one.
                    for old in [p for p, w in peers.items() if w == self.worker(r)]:
                        del peers[old]
                    peers[peer] = self.worker(r)
                    steps += [event("Offline", w=self.worker(r)), event("WorkerJoined", n=self.offer(r), w=self.worker(r))]
                elif r.action == "FrontEndJoined":
                    if r.received.connection not in self.joins:
                        raise Unmodelled("more than one Session")
                    steps += [event("OldSessionGone"), event("FrontEndJoined", n=self.joins[r.received.connection])]
                    session = peer
                elif r.action == "Submit":
                    jobs[r.number("job")] = self.job(about)
                    steps.append(event("Submit", *self.job(about)))
                elif r.action == "CancelCall":
                    steps.append(event("Cancel", *self.job(about)))
                elif r.action in ("Forward", "JobNotRun", "ForwardCancelled"):
                    steps.append(event(r.action, *self.job(about), w=peers[peer]))
                elif r.action == "Registry":
                    steps += [event("Lists", w=self.credential(int(n)))
                              for n, revoked in re.findall(r"Listed \{ worker: (\d+), revoked: (\w+)", r.input)
                              if revoked == "false"]
                elif r.action == "Operator":
                    operation = re.search(r"\boperation: (\w+)", r.input).group(1)
                    if operation != "Remove":
                        steps.append(event(operation, w=self.worker(r)))
                    if operation == "Revoke":
                        # The loss of the Worker is part of the revocation.
                        for old in losses:
                            peers.pop(old, None)
                        losses = []
                for lost in losses:
                    if lost in peers:
                        steps.append(event("WorkerLost", w=peers.pop(lost)))
                    elif lost == session:
                        steps.append(event("SessionLost"))
                        session = None
                for n, e in effects:
                    if n == "Assign":
                        steps.append(event("Assign", *jobs[int(e["job"])], w=peers[int(e["worker"])]))
                    elif n == "NoEligible":
                        steps.append(event("ReportNoWorker", *jobs[int(e["job"])]))
                    elif n == "CancelReported":
                        steps.append(event("OrphanCancel", w=peers[int(e["worker"])]))
                out.append(steps)

    def credential(self, number):
        name = self.credentials.setdefault(number, "credential-%d" % number)
        self.workers.add(name)
        return name

    def worker_events(self, names):
        for start, name in enumerate(names):
            jobs, ended = {}, {}
            out = self.events[name] = []
            for k, r in enumerate(self.files[name]):
                w = r.component[len("worker "):]
                known = w in self.workers
                steps = [event("WorkerCrash", w=w)] if start > 0 and k == 0 else []
                kind = r.received.kind if r.received else None
                if kind == "assign" and r.action != "Discard":
                    jobs[r.number("job")] = self.job(r.received.about)
                    starts = "starts" if "Start " in r.effects else ""
                    # AssignAgain takes it that what is sent again to a Worker
                    # that runs the Job arrives while it does, and that it is
                    # sent again only when nothing that the Worker said about
                    # the Job is under way.
                    if starts and r.number("job") in ended and (name, k) in self.receipts:
                        sender, at = self.receipts[(name, k)]
                        when, report = ended[r.number("job")]
                        if self.files[sender][at].now <= when:
                            raise Unmodelled("an assignment sent again during a run and received after it")
                        if any(other == sender and i > at and source == (name, report)
                               for (other, i), source in self.receipts.items()):
                            raise Unmodelled("an assignment sent again while the end of the run is under way")
                    steps.append(event("WorkerAssign", *jobs[r.number("job")], w=w, x=starts))
                elif r.action == "CancelCall":
                    stops = "stops" if "Kill" in r.effects else ""
                    if stops:
                        ended[r.number("job")] = r.now, k
                    steps.append(event("WorkerCancel", *self.job(r.received.about), w=w, x=stops))
                elif r.action == "LocalExit":
                    g, n = jobs[r.number("job")]
                    ended[r.number("job")] = r.now, k
                    steps.append(event("WorkerExit", g, n, w, self.answer_of((int(g[1:]), n))))
                elif r.action == "JobNotRun":
                    steps.append(event("WorkerNotRun", *jobs[r.number("job")], w=w))
                elif r.action == "PeerLost":
                    steps += [event("Offline", w=w), event("RunGone", w=w)]
                # One that was never let in does nothing in the specification.
                out.append(steps if known else [])

    # ---- The partial order

    def merged(self):
        """The events of each component, each with the numbers of events of the
        others that come before it."""
        sequences, record_at, done = {}, {}, {}
        for component, names in self.starts.items():
            records = [(name, k, r) for name in names for k, r in enumerate(self.files[name])]
            count, counts = 0, []
            for i, (name, k, r) in enumerate(records):
                record_at[(name, k)] = (component, i)
                count += len(self.events[name][k])
                counts.append(count)
            sequences[component], done[component] = records, counts
        components = [c for c in sequences if done[c] and done[c][-1] > 0]
        out = {c: [] for c in components}
        for c in components:
            # How many records of each other component come before.
            before = dict.fromkeys(components, 0)
            for name, k, r in sequences[c]:
                for d in components:
                    if d == c:
                        continue
                    while before[d] < len(sequences[d]) and sequences[d][before[d]][2].now + self.slack < r.now:
                        before[d] += 1
                if (name, k) in self.receipts:
                    d, i = record_at[self.receipts[(name, k)]]
                    if d in before:
                        before[d] = max(before[d], i + 1)
                pre = {(d, done[d][n - 1]) for d, n in before.items() if d != c and n > 0 and done[d][n - 1] > 0}
                out[c] += [dict(e, pre=pre, where=r.where) for e in self.events[name][k]]
        return out


def corrupted(events):
    """One assignment goes to another Worker, or twice to the same one."""
    sequence = events["coordinator"]
    at = [k for k, e in enumerate(sequence) if e["a"] == "Assign"]
    if not at:
        return None
    k = at[len(at) // 2]
    workers = sorted({e["w"] for e in sequence if e["a"] == "WorkerJoined"} - {sequence[k]["w"]})
    if not workers:
        return None
    sequence[k] = dict(sequence[k], w=workers[0])
    return events


# ---- TLC --------------------------------------------------------------------

def quoted(s):
    return '"%s"' % s


def data_module(run, events):
    number = {c: i + 1 for i, c in enumerate(sorted(events))}
    rows = []
    for c in sorted(events):
        row = []
        for e in events[c]:
            pre = ", ".join("<<%d, %d>>" % (number[d], n) for d, n in sorted(e["pre"]))
            row.append('[a |-> "%s", g |-> "%s", n |-> %d, w |-> "%s", x |-> "%s", pre |-> {%s}]'
                       % (e["a"], e["g"], e["n"], e["w"], e["x"], pre))
        rows.append("<<\n  %s>>" % ",\n  ".join(row))
    registered = run.workers - run.listed_later
    names = lambda xs: "{%s}" % ", ".join(quoted(x) for x in sorted(xs))
    tla = """---- MODULE TraceData ----
EXTENDS Integers
Components == 1..%d
Events == <<
%s
>>
TraceGoals == %s
TraceWorkers == %s
TraceRegistered == %s
TraceOffers == {1}
TraceNoGoal == ""
TraceNoWorker == ""
====
""" % (len(rows), ",\n".join(rows), names(run.goals.values()), names(run.workers), names(registered))
    cfg = """SPECIFICATION TraceSpec
CONSTANTS
  Goals <- TraceGoals
  Workers <- TraceWorkers
  NoGoal <- TraceNoGoal
  NoWorker <- TraceNoWorker
  Registered <- TraceRegistered
  Offers <- TraceOffers
  ClusterOn = %s
  Fallback = "%s"
  Retries = %d
  Deadline = 1
  MaxIncarnation = %d
  Members = %d
  RaceSizes = {%s}
  MaxJobs = %d
  MaxOpen = %d
  RaceDeadline = 1
  ProofDeadline = 1
  CertDeadline = 1
  Answers = {"proof", "invalid", "noproof"}
  StopOnInvalid = %s
  MaxFaults = 1000000
  MaxCommands = 1000000
  Hostile = FALSE
  SharingEnabled = FALSE
INVARIANTS
  NotDone
  AtMostOneVerdict
  NonRaceProofRecorded
  NoEscalationAfterLocalProof
  CacheHitStaysLocal
  EligibleIsDefined
  AttemptBound
  BoundedVerdict
  OneJobPerWorker
  FallbackCovers
  OffMeansLocal
  RaceComposition
  WonIsProved
  LostAwaitsNothing
  RaceDeadlineEnds
  FallbackEndsRaces
CONSTRAINT Progress
""" % ("TRUE" if run.cluster_on else "FALSE", run.fallback, run.retries, len(run.starts["coordinator"]),
       run.members, ", ".join(str(n) for n in sorted({1, *run.sizes.values()})), run.jobs, run.members, "TRUE" if run.stopping_jobs else "FALSE")
    return tla, cfg


def tlc(run, events, keep):
    work = tempfile.mkdtemp(prefix="trace-validation-")
    try:
        shutil.copy(os.path.join(SPECS, "Coordinator.tla"), work)
        # Coordinator.tla includes the module of the Lemma traffic.
        shutil.copy(os.path.join(SPECS, "Sharing.tla"), work)
        shutil.copy(os.path.join(HERE, "CoordinatorTrace.tla"), work)
        tla, cfg = data_module(run, events)
        open(os.path.join(work, "TraceData.tla"), "w").write(tla)
        open(os.path.join(work, "CoordinatorTrace.cfg"), "w").write(cfg)
        p = subprocess.run(
            ["tlc", "-deadlock", "-workers", "1", "CoordinatorTrace.tla", "-config", "CoordinatorTrace.cfg"],
            cwd=work, capture_output=True, text=True,
            # TLC unpacks its own modules there, also when two run at once.
            env=dict(os.environ, JAVA_TOOL_OPTIONS="-Djava.io.tmpdir=%s" % work))
        out = p.stdout + p.stderr
        if keep:
            open(os.path.join(work, "tlc.out"), "w").write(out)
            print("kept in", work)
        violated = re.findall(r"Invariant (\w+) is violated", out)
        states = re.search(r"(\d+) distinct states found", out)
        if violated == ["NotDone"]:
            return True, "%s states" % (states.group(1) if states else "?")
        if violated:
            return False, "the invariant %s is violated on the way" % ", ".join(violated)
        if "Model checking completed. No error has been found." not in out:
            raise SystemExit("TLC failed:\n" + out[-3000:])
        # The furthest point that any order reached, and what comes next there.
        at = re.findall(r'<<"progress", (\d+), <<([\d, ]*)>>>>', out)
        pos = [int(n) for n in at[-1][1].split(",")] if at else [0] * len(events)
        lines = []
        for i, c in enumerate(sorted(events)):
            if pos[i] < len(events[c]):
                e = events[c][pos[i]]
                args = " ".join(str(e[k]) for k in "gnwx" if e[k])
                waits = [d for d, n in e["pre"] if n > pos[sorted(events).index(d)]]
                lines.append("    %s: %s %s%s" % (e["where"], e["a"], args, " (waits for %s)" % ", ".join(waits) if waits else ""))
        return False, "no order of the steps is a behaviour; the furthest one stops before\n" + "\n".join(lines)
    finally:
        if not keep:
            shutil.rmtree(work, ignore_errors=True)


def validate(directory, args):
    """(status, text): status is "behaviour", "records" or "failed"."""
    name = os.path.basename(directory.rstrip("/"))
    try:
        paths = sorted(glob.glob(os.path.join(directory, "*.trace")))
        if not paths:
            raise Bad("no trace")
        files = {os.path.basename(p): read(p) for p in paths}
        note = os.path.join(directory, "unmodelled")
        receipts = check_records(files, followed=not os.path.exists(note))
        steps = sum(len(records) for records in files.values())
        if os.path.exists(note):
            raise Unmodelled(open(note).read().strip().replace("\n", "; "))
        run = Run(files, receipts, args.retries, args.slack)
        events = run.merged()
        if args.corrupt:
            events = corrupted(events)
            if events is None:
                raise Unmodelled("nothing to corrupt")
        ok, text = tlc(run, events, args.keep)
        count = sum(len(sequence) for sequence in events.values())
        if ok:
            return "behaviour", "%s: %d steps, %d actions: a behaviour (%s)" % (name, steps, count, text)
        return "failed", "%s: %s" % (name, text)
    except Unmodelled as e:
        return "records", "%s: records checked; not in the specification: %s" % (name, e)
    except Bad as e:
        return "failed", "%s: %s" % (name, e)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--slack", type=int, default=0,
                    help="how far the clocks of two components can be apart, in microseconds")
    ap.add_argument("--retries", type=int, default=2)
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    ap.add_argument("--corrupt", action="store_true")
    ap.add_argument("--keep", action="store_true", help="keep the generated modules and TLC's output")
    ap.add_argument("--unmodelled", metavar="FILE",
                    help="write the directories of which only the records were checked to FILE")
    ap.add_argument("runs", nargs="+")
    args = ap.parse_args()
    count = collections.Counter()
    only_records = []
    with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
        for run, (status, text) in zip(args.runs, pool.map(lambda d: validate(d, args), args.runs)):
            count[status] += 1
            if status == "records":
                only_records.append(run)
            print(text, flush=True)
    print("%d runs: %d behaviours of Coordinator.tla, %d with their records checked, %d failed"
          % (len(args.runs), count["behaviour"], count["records"], count["failed"]))
    if args.unmodelled:
        with open(args.unmodelled, "w") as out:
            out.writelines(run + "\n" for run in only_records)
    if args.corrupt:
        return 0 if count["failed"] and not count["behaviour"] else 1
    if count["failed"]:
        return 1
    return 0 if count["behaviour"] else 2


if __name__ == "__main__":
    sys.exit(main())
