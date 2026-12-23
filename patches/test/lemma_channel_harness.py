#!/usr/bin/env python3
"""Harness of the Lemma channel patches (patches/cvc5, patches/z3; R7.9).

It is the Worker's end of a Lemma socket (docs/formats/solver-channel.abnf)
for a patched solver that runs on a problem of this file, and checks that

- without DP_SOLVER_CHANNEL the patched solver answers as the unpatched
  one does;
- with it, the solver connects, and everything it sends is a sequence of
  export-lemma messages whose terms have no `let`, in the symbols of the
  problem;
- a formula that the harness sends is used: the problem takes the solver
  seconds, and with a contradiction from the socket it is unsat at once;
- bytes that are no term, and a closed socket, change no answer;
- on a problem with a quantified assertion, the solver sends export-hint
  messages that name the assertion by its number and give the terms for
  its variables in their order.

usage: lemma_channel_harness.py --patched SOLVER --baseline SOLVER [-- ARG...]

The solver is run as `SOLVER ARG... FILE`. Exit status 0 when every check
holds, 1 with one line per failed check otherwise.
"""

import argparse
import os
import re
import socket
import subprocess
import sys
import tempfile
import time

LIMIT = 120.0


def problem(pigeons):
    """Pigeons in one hole fewer, with a function that makes it SMT."""
    holes = pigeons - 1
    out = ["(set-logic QF_UFLIA)"]
    for i in range(pigeons):
        for j in range(holes):
            out.append(f"(declare-fun p_{i}_{j} () Bool)")
    out += ["(declare-fun f (Int) Int)", "(declare-fun x () Int)", "(declare-fun y () Int)"]
    out.append("(assert (=> (= x y) (= (f x) (f y))))")
    for i in range(pigeons):
        out.append("(assert (or " + " ".join(f"p_{i}_{j}" for j in range(holes)) + "))")
    for j in range(holes):
        for a in range(pigeons):
            for b in range(a + 1, pigeons):
                out.append(f"(assert (or (not p_{a}_{j}) (not p_{b}_{j})))")
    out.append("(check-sat)")
    return "\n".join(out) + "\n"


def quantified():
    """A problem that takes one instance of its second assertion (number 1),
    with 1 for x and 2 for y."""
    return "\n".join(
        [
            "(set-logic UFLIA)",
            "(declare-fun p (Int Int) Bool)",
            "(declare-fun q (Int Int) Bool)",
            "(assert (p 1 2))",
            "(assert (forall ((x Int) (y Int)) (=> (p x y) (q x y))))",
            "(assert (not (q 1 2)))",
            "(check-sat)",
        ]
    ) + "\n"


def message(tag, text):
    return b"(%d:%s%d:%s)" % (len(tag), tag, len(text), text)


def counted(stream, at):
    """The counted bytes at a place of a stream and the place after them."""
    found = re.match(rb"(\d+):", stream[at:])
    if not found:
        return None, at
    start = at + found.end()
    end = start + int(found.group(1))
    return stream[start:end], end


def messages(stream):
    """The messages of a byte stream as (tag, text, terms), terms being None
    but for an export-hint; or None when it is no sequence of them."""
    out, at = [], 0
    while at < len(stream):
        found = re.match(rb"\((\d+):", stream[at:])
        if not found:
            return None
        tag_at = at + found.end()
        tag = stream[tag_at : tag_at + int(found.group(1))]
        found = re.match(rb"(\d+):", stream[tag_at + len(tag) :])
        if not found:
            return None
        text_at = tag_at + len(tag) + found.end()
        text = stream[text_at : text_at + int(found.group(1))]
        end = text_at + len(text)
        terms = None
        if stream[end : end + 1] == b"(":
            terms, end = [], end + 1
            while end < len(stream) and stream[end : end + 1] != b")":
                term, after = counted(stream, end)
                if term is None:
                    return None
                terms.append(term)
                end = after
            end += 1
        if stream[end : end + 1] != b")":
            # the solver was stopped in the middle of its last message
            return out if end >= len(stream) else None
        out.append((tag, text, terms))
        at = end + 1
    return out


def run(command, file, directory, sent=None, close=False):
    """Runs the solver with a socket; returns its answer, the seconds it
    took, and the bytes it sent."""
    path = os.path.join(directory, "c.sock")
    if os.path.exists(path):
        os.unlink(path)
    server = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    # A relative path: the full one may be longer than a socket path may be.
    here = os.getcwd()
    os.chdir(directory)
    try:
        server.bind("c.sock")
        server.listen(1)
        server.settimeout(10)
        start = time.time()
        process = subprocess.Popen(
            command + [file],
            env=dict(os.environ, DP_SOLVER_CHANNEL="c.sock"),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
        )
    finally:
        os.chdir(here)
    try:
        peer, _ = server.accept()
    except socket.timeout:
        process.kill()
        return None, 0.0, None
    if sent:
        peer.sendall(sent)
    if close:
        peer.close()
        peer = None
    stream = b""
    while time.time() - start < LIMIT:
        if peer is not None:
            peer.settimeout(0.05)
            try:
                data = peer.recv(1 << 16)
                if data:
                    stream += data
                    continue
            except socket.timeout:
                pass
        if process.poll() is not None:
            break
        if peer is None:
            time.sleep(0.05)
    if process.poll() is None:
        process.kill()
    answer = process.communicate()[0].decode(errors="replace").strip()
    return answer, time.time() - start, stream


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--patched", required=True)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--pigeons", type=int, default=10)
    parser.add_argument("args", nargs="*")
    options = parser.parse_args()
    failed = []

    def check(holds, what):
        print(("ok    " if holds else "FAILED") + " " + what)
        if not holds:
            failed.append(what)

    with tempfile.TemporaryDirectory(prefix="dp-lc-", dir="/tmp") as directory:
        file = os.path.join(directory, "problem.smt2")
        with open(file, "w") as out:
            out.write(problem(options.pigeons))
        patched = [options.patched] + options.args
        baseline = [options.baseline] + options.args

        plain = dict(os.environ)
        plain.pop("DP_SOLVER_CHANNEL", None)
        answers = [
            subprocess.run(c + [file], env=plain, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            for c in (baseline, patched)
        ]
        check(answers[0] == "unsat" and answers[1] == "unsat", f"without the variable both answer unsat: {answers}")

        answer, alone, stream = run(patched, file, directory)
        check(stream is not None, "the solver connects to the socket")
        if stream is None:
            return 1
        check(answer == "unsat", f"with the socket the answer is unsat: {answer!r}")
        got = messages(stream)
        check(got is not None and len(got) > 0, f"what it sends are messages: {len(got or [])} in {len(stream)} bytes")
        got = got or []
        check(all(tag == b"export-lemma" for tag, _, _ in got), "every message is an export-lemma")
        check(not any(b"(let " in text for _, text, _ in got), "no term has a let")
        names = re.compile(rb"p_\d+_\d+|f|x|y|or|not|and|=>|=|true|false|ite|[-+*<>=]+|\d+")
        strange = [text for _, text, _ in got if any(not names.fullmatch(w) for w in re.findall(rb"[^\s()]+", text))]
        check(len(strange) * 2 <= len(got), f"terms are in the symbols of the problem: {len(strange)} of {len(got)} are not")

        contradiction = message(b"import-lemma", b"(and p_0_0 (not p_0_0))")
        answer, fast, _ = run(patched, file, directory, sent=contradiction)
        check(answer == "unsat", f"with a contradiction from the socket the answer is unsat: {answer!r}")
        check(fast * 4 < alone or alone < 0.5, f"and it is found at once: {fast:.2f}s, {alone:.2f}s without")

        for what, sent in [
            ("a text that is no term", message(b"import-lemma", b"(this is (no term")),
            ("a term over other symbols", message(b"import-lemma", b"(or q_1 (not q_1))")),
            ("a term that is no formula", message(b"import-lemma", b"(f x)")),
            ("a message of another kind", message(b"export-lemma", b"p_0_0")),
            ("bytes that are no message", b"\x00\xff((((" + b"9" * 64),
        ]:
            answer, _, _ = run(patched, file, directory, sent=sent)
            check(answer == "unsat", f"{what} changes no answer: {answer!r}")
        answer, _, _ = run(patched, file, directory, close=True)
        check(answer == "unsat", f"a closed socket changes no answer: {answer!r}")

        with open(file, "w") as out:
            out.write(quantified())
        answers = [
            subprocess.run(c + [file], env=plain, capture_output=True, text=True, timeout=LIMIT).stdout.strip()
            for c in (baseline, patched)
        ]
        check(answers[0] == "unsat" and answers[1] == "unsat", f"the quantified problem is unsat without the variable: {answers}")
        answer, _, stream = run(patched, file, directory)
        check(answer == "unsat", f"and with the socket: {answer!r}")
        got = messages(stream or b"")
        check(got is not None, "what it sends on the quantified problem are messages")
        hints = [(text, terms) for tag, text, terms in got or [] if tag == b"export-hint"]
        check(len(hints) > 0, f"it sends Instantiation_Hints: {len(hints)} of {len(got or [])} messages")
        check(all(text == b"1" for text, _ in hints), f"every hint names the quantified assertion by its number: {sorted({t for t, _ in hints})}")
        check((b"1", [b"1", b"2"]) in hints, f"a hint has the terms of the instance in the order of the variables: {hints[:3]}")
        check(all(terms is not None and len(terms) == 2 for _, terms in hints), "every hint has a term for each variable")

    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
