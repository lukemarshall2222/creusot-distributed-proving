"""Canonical S-expressions, the hashes over them and canonical JSON lines,
as `crates/dp-formats` defines them (`sexp.rs`, `hash.rs`, `cjson.rs`).

A value is `bytes`, `str` (its UTF-8), a non-negative `int` (its decimal
text) or a list of values. An atom prints as its length, a colon and its
bytes; a list as its items between parentheses, with nothing between them.
"""

import hashlib
import json

TAG_TASK = "dp/task/v1"
TAG_CORPUS = "dp/corpus/v1"
TAG_CORPUS_RAW = "dp/corpus-raw/v1"
TAG_SEED = "dp/seed/v1"


def dump(value):
    if isinstance(value, bytes):
        return b"%d:%s" % (len(value), value)
    if isinstance(value, str):
        return dump(value.encode())
    if isinstance(value, bool):
        raise TypeError("a boolean has no canonical print")
    if isinstance(value, int):
        if value < 0:
            raise ValueError("a negative number has no canonical print")
        return dump(str(value))
    if isinstance(value, (list, tuple)):
        return b"(" + b"".join(dump(v) for v in value) + b")"
    raise TypeError("no canonical print for %r" % type(value))


def h(tag, *args):
    """`H(tag, args…)`: SHA-256 of the print of the list of the tag and the arguments."""
    return hashlib.sha256(dump([tag, *args])).digest()


def task_hash(printed_goal, driver, pipeline):
    return h(TAG_TASK, printed_goal, driver, pipeline)


def _no_floats(value):
    if isinstance(value, float):
        raise TypeError("a record holds whole numbers only: %r" % value)
    if isinstance(value, dict):
        for v in value.values():
            _no_floats(v)
    elif isinstance(value, (list, tuple)):
        for v in value:
            _no_floats(v)


def json_line(record):
    """One record of a JSON Lines file in canonical JSON (RFC 8785): members
    in the order of their names, no space, no float."""
    _no_floats(record)
    return (json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode()


def load(data):
    """The value of a canonical print: atoms as `bytes`, lists as lists.
    Anything else than one canonical value is an error."""
    def value(at):
        if at < len(data) and data[at:at + 1] == b"(":
            items, at = [], at + 1
            while data[at:at + 1] != b")":
                if at >= len(data):
                    raise ValueError("an open list at byte %d" % at)
                item, at = value(at)
                items.append(item)
            return items, at + 1
        colon = data.find(b":", at)
        digits = data[at:colon] if colon > at else b""
        if not digits.isdigit() or (digits != b"0" and digits.startswith(b"0")):
            raise ValueError("no value at byte %d" % at)
        end = colon + 1 + int(digits)
        if end > len(data):
            raise ValueError("an atom past the end at byte %d" % at)
        return data[colon + 1:end], end

    out, at = value(0)
    if at != len(data):
        raise ValueError("bytes after the value at byte %d" % at)
    return out
