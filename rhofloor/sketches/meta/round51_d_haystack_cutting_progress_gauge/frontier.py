"""Replay reviewed observations. Candidate observations never write to the ledger."""
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
import re
import subprocess

from docket import CHAIN, GOALS, LANES, TABLES

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
FIRST_ROUND = 41
CAMPAIGN = 44
TOOLING = 51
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
        if not re.fullmatch(r"[1-9]\d+[A-Z]", f.seam) or not re.fullmatch(r"[1-9]\d*(-[1-9]\d*)?", f.lines):
            raise ValueError(f"bad locator {f.ref}")
        if facts and (f.round, f.seam) < (facts[-1].round, facts[-1].seam):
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
        else:
            lane = LANES.get(f.seam[-1])
            if lane is None or f.key not in (lane.walls if GOALS[f.key].mode == "method" else lane.targets):
                raise ValueError(f"missing lane assignment for {f.key} at {f.seam}")
        facts.append(f)
    if not facts:
        raise ValueError("empty evidence ledger")
    return facts


def history_refs(text=None, first_round=FIRST_ROUND):
    """Use audited rows, never counts in headings or mentions in the prose."""
    if text is None:
        text = (ROOT / "HISTORY.md").read_text(encoding="utf-8")
    refs = {}
    for line in text.splitlines():
        cells = line.strip().split("|")
        if len(cells) < 3 or cells[0]:
            continue
        seam = cells[1].strip().strip("*`")
        if not re.fullmatch(r"[1-9]\d+[A-Z]", seam):
            continue
        number = int(seam[:-1])
        branch = cells[3].strip().strip("`") if len(cells) > 3 else ""
        if number < first_round or number == TOOLING or re.search(r"(^|/)meta([-_/]|$)", branch, re.I):
            continue
        rev = cells[2].strip().strip("`")
        if not re.fullmatch(r"[0-9a-f]{7,40}", rev):
            raise ValueError(f"invalid HISTORY revision for {seam}")
        if seam in refs:
            raise ValueError(f"duplicate HISTORY row for {seam}")
        refs[seam] = rev
    return refs


def campaign_seams(refs):
    return {s for s in refs if int(s[:-1]) >= CAMPAIGN}


def round_ranges(seams):
    spans = []
    for number in sorted({int(s[:-1]) for s in seams}):
        if spans and spans[-1][1] + 1 == number:
            spans[-1][1] = number
        else:
            spans.append([number, number])
    return " & ".join(str(a) if a == b else f"{a}–{b}" for a, b in spans)


def summary(facts, refs):
    seams = campaign_seams(refs)
    return (f"{len(facts)} claim anchors · {len(refs)} reports · "
            f"all {len(seams)} seams in rounds {round_ranges(seams)}")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, encoding="utf-8")


def sources(facts, refs=None):
    """Require the full HISTORY roster, then verify every quoted range in Git."""
    if refs is None:
        refs = history_refs()
    observed = {f.seam for f in facts}
    missing = campaign_seams(refs) - observed
    if missing:
        raise ValueError("missing evidence for " + ", ".join(sorted(missing)))
    unknown = observed - refs.keys()
    if unknown:
        raise ValueError("missing HISTORY source for " + ", ".join(sorted(unknown)))
    reports, locators = {}, {}
    for f in facts:
        if f.seam not in reports:
            rev = refs[f.seam]
            folder = "rhofloor/sketches/blueprints/"
            paths = git("ls-tree", "-r", "--name-only", rev, "--", folder).splitlines()
            matches = [p for p in paths if p.startswith(folder + "seam_" + f.seam.lower() + "_")
                       and p.endswith("/SEAM_REPORT.md")]
            if len(matches) != 1:
                raise ValueError(f"expected one report for {f.seam} at {rev}, found {len(matches)}")
            locators[f.seam] = rev + ":" + matches[0]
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
    def replay(cls, facts, through=None):
        obj = cls()
        for f in facts:
            if through is None or f.round <= through:
                obj.add(f)
        return obj
