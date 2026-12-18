"""Replay reviewed observations. Candidate observations never write to the ledger."""
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import re
import subprocess

from docket import CHAIN, GOALS, TABLES

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = "465ed31a3771982dd0d762fc9b8a7ecf9a740f45"
EDGES = {"f2-all": "implies", "f1": "iff", "natural": "conditional"}


@dataclass(frozen=True)
class Fact:
    seam: str
    lines: str
    key: str
    result: str
    anchor: str
    note: str

    @property
    def round(self):
        return int(self.seam[:-1])

    @property
    def ref(self):
        return f"{self.seam} L{self.lines}"


def read(text=None):
    if text is None:
        text = (HERE / "evidence.psv").read_text(encoding="utf-8")
    facts, seen = [], set()
    for line in text.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        fields = [v.strip() for v in line.split("|")]
        if len(fields) != 6 or not all(fields):
            raise ValueError(f"bad evidence row {line}")
        f = Fact(*fields)
        if not re.fullmatch(r"\d{2}[A-Z]", f.seam) or not re.fullmatch(r"[1-9]\d*(-[1-9]\d*)?", f.lines):
            raise ValueError(f"bad locator {f.ref}")
        if facts and f.seam < facts[-1].seam:
            raise ValueError(f"out of order {f.seam}")
        signature = (f.seam, f.key, f.result)
        if signature in seen:
            raise ValueError(f"duplicate {signature}")
        seen.add(signature)
        if f.key in EDGES:
            if f.result != EDGES[f.key]:
                raise ValueError(f"wrong edge type for {f.key}")
        elif f.key not in GOALS:
            raise ValueError(f"unknown target {f.key}")
        facts.append(f)
    return facts


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, encoding="utf-8")


def sources(facts):
    """Resolve original local objects, independent of worktree names and branch movement."""
    history = git("show", BASE + ":HISTORY.md")
    current = (ROOT / "HISTORY.md").read_text(encoding="utf-8")
    refs = dict(re.findall(r"^\| \*\*(\d\d[A-Z])\*\* \| .([a-f0-9]{7}). \|", history, re.M))
    refs.update(re.findall(r"^\| \*\*(\d\d[A-Z])\*\* \| .([a-f0-9]{7}). \|", current, re.M))
    selected = {s for s in refs if (44 <= int(s[:2]) <= 50) or (52 <= int(s[:2]) <= 56)}
    if len(selected) != 60 or selected - {f.seam for f in facts}:
        raise ValueError("incomplete 44–50 & 52–56 replay")
    reports, locators = {}, {}
    for f in facts:
        if f.seam not in reports:
            if f.seam not in refs:
                raise ValueError(f"missing source for {f.seam}")
            rev = refs[f.seam]
            folder = "rhofloor/sketches/blueprints/"
            paths = git("ls-tree", "-r", "--name-only", rev, "--", folder).splitlines()
            [path] = [p for p in paths if p.startswith(folder + "seam_" + f.seam.lower() + "_")
                      and p.endswith("/SEAM_REPORT.md")]
            locators[f.seam] = rev + ":" + path
            reports[f.seam] = git("show", locators[f.seam]).splitlines()
        bounds = list(map(int, f.lines.split("-")))
        lo, hi = bounds[0], bounds[-1]
        lines = reports[f.seam]
        if not (1 <= lo <= hi <= len(lines) and f.anchor in "\n".join(lines[lo-1:hi])):
            raise ValueError(f"anchor {f.anchor!r} missing at {f.ref}")
    return locators


@dataclass(frozen=True)
class Change:
    tag: str
    before: str
    after: str

    def describe(self):
        state = self.before if self.before == self.after else f"{self.before} → {self.after}"
        return f"{self.tag} · {state}"


def parse_bound(result):
    if not re.fullmatch(r"(?:0|[1-9]\d?)(?:/[1-9]\d?)?,-?(?:0|[1-9]\d?)(?:/[1-9]\d?)?", result):
        raise ValueError("expected power,log-power in n units, e.g. 2,-38/21")
    return tuple(map(Fraction, result.split(",")))


def fmt(bound):
    a, b = bound
    return f"n^{a}" + (f" log^{b} n" if b else "")


class Frontier:
    def __init__(self):
        self.cover = {k: set() for k in GOALS}
        self.best = {}
        self.edges = {}
        self.origin = {}
        self.changes = []

    def state(self, key):
        goal, got = GOALS[key], self.cover[key]
        if goal.mode == "tables":
            count = len(got & TABLES)
            source = " · geometry" if "geometry" in got else " · CQW" if "cqw" in got else ""
            return f"{count}/64{source}"
        if goal.mode == "bound":
            return fmt(self.best[key]) if key in self.best else "unpriced"
        if goal.mode == "method":
            return "excluded" if got else "untested"
        if key == "space":
            return next((s for s in ("Bu", "Bu/v", "Bv") if s in got), "open")
        return "covered" if got else "open"

    def complete(self, key):
        mode = GOALS[key].mode
        if mode == "bound":
            return self.best.get(key, (0, 0)) > (2, 0)
        if mode == "tables":
            return TABLES <= self.cover[key]
        if key == "space":
            return "Bu" in self.cover[key]
        return bool(self.cover[key])

    def step(self, key, result):
        goal = GOALS[key]
        before, got = self.state(key), self.cover[key]
        if result in goal.cases:
            cases = set(goal.cases[result])
            if not cases:
                tag = "SCOPE"
            elif cases - got:
                tag = "RETIRE" if goal.mode == "method" else "MODEL"
            elif key == "ip" and result == "chain.geometry" and "geometry" not in got:
                tag = "INPUT"
            else:
                tag = "REPEAT"
            got.update(cases)
            if key == "ip" and cases == CHAIN:
                got.add(result.split(".")[1])
        elif goal.mode == "bound":
            bound = parse_bound(result)
            old = self.best.get(key)
            if old is not None and bound <= old:
                tag = "REPEAT"
            else:
                tag = ("MODEL" if bound > (2, 0) and not self.complete(key)
                       else "PRICE" if old else "BASE")
                self.best[key] = bound
        else:
            raise ValueError(f"unknown observation for {key}. Use {' '.join(goal.cases)}")
        return Change(tag, before, self.state(key))

    def add(self, f):
        if f.key in EDGES:
            self.edges[f.key] = f.ref
            delta = Change("IF" if f.result == "conditional" else "HARD", f.result, f.result)
        else:
            delta = self.step(f.key, f.result)
            if delta.before != delta.after:
                self.origin[f.key] = f.ref
        self.changes.append((f, delta))

    @classmethod
    def replay(cls, facts, through=56):
        obj = cls()
        for f in facts:
            if f.round <= through:
                obj.add(f)
        return obj
