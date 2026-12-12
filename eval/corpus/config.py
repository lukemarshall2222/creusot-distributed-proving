"""The corpus configuration `eval/corpus/corpus.toml` (R6.1): the source
projects at pinned commits with their licenses, the redistribution
allow-list, the reference Portfolio, the CI selection rule and the source
of the Canary_Goals."""

import hashlib
import tomllib
from dataclasses import dataclass

DEFAULT = "eval/corpus/corpus.toml"


class ConfigError(Exception):
    pass


@dataclass(frozen=True)
class Source:
    name: str
    repository: str
    commit: str
    directory: str
    why3find_json: str
    license: str
    creusot: str


@dataclass(frozen=True)
class Canaries:
    name: str
    directory: str
    files: tuple
    theory: str
    goal_prefix: str
    witness_theory: str
    witness_prefix: str
    license: str


@dataclass(frozen=True)
class Ci:
    rule: str
    per_project: int
    budget_micros: int


@dataclass(frozen=True)
class Config:
    sources: tuple
    canaries: Canaries
    allow_licenses: tuple
    reference_portfolio: tuple
    ci: Ci
    why3: str
    why3find: str
    # The hash of the file's bytes.
    hash: bytes

    def source(self, name):
        for source in self.sources:
            if source.name == name:
                return source
        raise ConfigError("no source named %s" % name)


def _field(table, name, kind, where):
    if name not in table:
        raise ConfigError("%s: missing field %s" % (where, name))
    value = table[name]
    if not isinstance(value, kind) or isinstance(value, bool) and kind is not bool:
        raise ConfigError("%s: field %s is not %s" % (where, name, kind.__name__))
    return value


def parse(data):
    """The configuration of the bytes `data`."""
    try:
        doc = tomllib.loads(data.decode())
    except (tomllib.TOMLDecodeError, UnicodeDecodeError) as e:
        raise ConfigError("corpus configuration: %s" % e)
    sources = []
    for i, s in enumerate(_field(doc, "source", list, "corpus configuration")):
        where = "source %d" % (i + 1)
        sources.append(Source(*(_field(s, f, str, where) for f in
                                ("name", "repository", "commit", "directory", "why3find_json", "license", "creusot"))))
    names = [s.name for s in sources]
    if len(set(names)) != len(names):
        raise ConfigError("corpus configuration: two sources with one name")
    c = _field(doc, "canaries", dict, "corpus configuration")
    canaries = Canaries(
        _field(c, "name", str, "canaries"), _field(c, "directory", str, "canaries"),
        tuple(_field(c, "files", list, "canaries")), _field(c, "theory", str, "canaries"),
        _field(c, "goal_prefix", str, "canaries"), _field(c, "witness_theory", str, "canaries"),
        _field(c, "witness_prefix", str, "canaries"), _field(c, "license", str, "canaries"))
    if canaries.name in names:
        raise ConfigError("corpus configuration: the canaries have the name of a source")
    export = _field(doc, "export", dict, "corpus configuration")
    portfolio = tuple(_field(export, "reference_portfolio", list, "export"))
    if not portfolio or len(set(portfolio)) != len(portfolio) or not all(isinstance(p, str) for p in portfolio):
        raise ConfigError("export: reference_portfolio is not a list of different provers")
    allow = tuple(_field(export, "allow_licenses", list, "export"))
    tools = _field(doc, "tools", dict, "corpus configuration")
    ci = _field(doc, "ci", dict, "corpus configuration")
    rule = _field(ci, "rule", str, "ci")
    if rule != "per-project":
        raise ConfigError("ci: unknown selection rule %s" % rule)
    return Config(
        tuple(sources), canaries, allow, portfolio,
        Ci(rule, _field(ci, "per_project", int, "ci"), _field(ci, "budget_seconds", int, "ci") * 1_000_000),
        _field(tools, "why3", str, "tools"), _field(tools, "why3find", str, "tools"),
        hashlib.sha256(data).digest())


def load(path=DEFAULT):
    with open(path, "rb") as f:
        return parse(f.read())
