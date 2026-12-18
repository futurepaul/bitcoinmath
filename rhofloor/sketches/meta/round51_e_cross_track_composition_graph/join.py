"""Local seam lookup, contract comparison and evidence-bound round notes."""
import argparse
import re
import subprocess
import sys
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
BASE = "465ed31"
SKETCHES = "rhofloor/sketches"
LIMIT = 3


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args):
    run = subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True)
    require(run.returncode == 0, f"missing local object or path: {args[-1]}")
    return run.stdout


@cache
def ledger():
    # Earlier rows put the branch first. Never read a moving sibling HEAD.
    rows = {}
    for line in git("show", BASE + ":HISTORY.md").splitlines():
        seam = re.match(r"\| \*\*(\d+[A-Z])\*\* \|", line)
        tip = re.search(r"`([0-9a-f]{7,40})`", line)
        if seam and tip:
            name = seam[1]
            require(name not in rows, f"ambiguous ledger entry {name}")
            rows[name] = (tip[1], "Reject" in line.split("|")[3])
    return rows


def citations(rounds):
    """First mention of an earlier, differently lettered seam, once per ordered pair."""
    for name in ledger():
        if int(name[:-1]) not in rounds:
            continue
        seen = set()
        for i, line in enumerate(report(name)[2], 1):
            for donor in re.findall(r"\b(\d+[A-Z])\b", line):
                if (donor in ledger() and donor not in seen and donor[-1] != name[-1]
                        and int(donor[:-1]) < int(name[:-1])):
                    seen.add(donor)
                    yield donor, name, i


@cache
def report(seam):
    require(seam in ledger(), f"unknown seam {seam}")
    tip, rejected = ledger()[seam]
    folder = SKETCHES + "/blueprints"
    dirs = git("ls-tree", "--name-only", f"{tip}:{folder}").splitlines()
    hits = [d for d in dirs if d.startswith(f"seam_{seam.lower()}_")]
    require(len(hits) == 1, f"expected one report for {seam}@{tip}")
    path = f"{folder}/{hits[0]}/SEAM_REPORT.md"
    return tip, path, git("show", f"{tip}:{path}").splitlines(), rejected


def corpus():
    for seam in reversed(ledger()):
        yield seam, report(seam)
    prefix = SKETCHES + "/frontier_tracks"
    for path in git("ls-tree", "-r", "--name-only", BASE, prefix).splitlines():
        match = re.fullmatch(prefix + r"/track(\d+)_([^/]+)/[^/]*BRIEF.md", path)
        if match:
            yield "T" + match[1], (BASE, path, git("show", f"{BASE}:{path}").splitlines(), False)
    # Track 3 is a sibling effort. Only the local summary is available here.
    lines = git("show", BASE + ":HISTORY.md").splitlines()
    yield "T3", (BASE, "HISTORY.md", [s if i == 60 or 108 <= i <= 110 else ""
                                      for i, s in enumerate(lines, 1)], False)


def find(terms):
    """Unreviewed recall only. Never turn lexical hits into edges."""
    terms = [s.lower() for s in terms]
    require(all(terms), "empty search term")
    hits = []
    seen = set()
    for name, (tip, path, lines, rejected) in corpus():
        seen.add(name)
        for i, line in enumerate(lines, 1):
            key = line.lower()
            if all(term in key for term in terms):
                pos = min(key.index(term) for term in terms)
                start = max(0, pos - 30)
                label = "REJECT" if rejected else "lead"
                hits.append(f"{label} {name}@{tip}:L{i} {line[start:start+110]}")
                break
    print(f"{len(hits)} source hits in {len(seen)} records (same line, literal AND)")
    print(*hits[:LIMIT], sep="\n")


@dataclass(frozen=True)
class Card:
    name: str
    sign: str
    kind: str
    values: tuple
    evidence: str
    note: str

    @property
    def seam(self):
        return self.name.split(".")[0]

    def check_source(self):
        tip, _, lines, rejected = report(self.seam)
        require(not rejected, f"rejected source {self.name}")
        passages = []
        for anchor in self.evidence.split(","):
            span, cue = anchor.split(":", 1)
            lo, hi = map(int, span.split("-"))
            block = "\n".join(lines[lo-1:hi])
            require(1 <= lo <= hi <= len(lines) and cue and cue in block,
                    f"bad evidence {self.name}@{tip} {anchor}")
            passages.append(block)
        return "\n".join(passages)


def rows(file):
    for line in (HERE / file).read_text(encoding="utf-8").splitlines():
        if line.strip() and not line.startswith("#"):
            yield [s.strip() for s in line.split("|")]


def catalog():
    types, cards = {}, {}
    for head, evidence, note in rows("cards.txt"):
        name, verb, *values = head.split()
        if name == "type":
            require(verb not in types and values and len(set(values)) == len(values)
                    and evidence in ("lemma", "method"), f"bad signature {verb}")
            types[verb] = (values, evidence, note)
            continue
        sign, kind = verb[0], verb[1:]
        require(kind in types and sign in "+-?" and name not in cards and
                re.fullmatch(r"\d+[A-Z]\.[a-z]+", name), f"bad card {name}")
        require(len(values) == len(types[kind][0]) and note and evidence and
                (sign != "+" or "?" not in values), f"bad fields {name}")
        cards[name] = Card(name, sign, kind, tuple(values), evidence, note)
    return types, cards


def compare(types, give, want):
    """The last field is output. Earlier fields are preconditions on the use."""
    require(give.sign == "+" and want.sign in ("-", "?") and give.kind == want.kind,
            "need an offer and request of the same type")
    keys, mode, _ = types[give.kind]
    require(len(give.values) == len(want.values) == len(keys), "wrong field count")
    diff, unknown = [], []
    for key, a, b in zip(keys, give.values, want.values):
        if b == "?":
            unknown.append(f"{key}?={a}")
        elif key == "logpower":
            # A larger guaranteed exponent implies the weaker volume bound.
            require(re.fullmatch(r"\d+(/[1-9]\d*)?", b), "use a nonnegative rational logpower")
            if Fraction(a) < Fraction(b):
                diff.append(f"{key}={a} needs >= {b}")
        elif a != b:
            actual, needed = (a, b) if key == keys[-1] else (b, a)
            diff.append(f"{key}={actual} needs {needed}")
    status = "ADAPT" if mode == "method" else "IF" if want.sign == "?" else "FIT"
    if diff or unknown:
        status = "DIFF" if diff else "OPEN"
    return status, diff + unknown


def complements(c, other):
    return (c.kind == other.kind and (c.sign == "+") != (other.sign == "+")
            and c.seam != other.seam)


def match(types, cards, query, peer=None):
    if isinstance(query, Card):
        inputs = [query]
    else:
        inputs = [c for c in cards.values() if query in (c.name, c.seam)]
        require(inputs, f"unknown card or seam {query}")
    others = [c for c in cards.values() if peer is None or peer in (c.name, c.seam)]
    require(others, f"unknown card or seam {peer}")
    pairs = []
    for c in inputs:
        for other in others:
            if not complements(c, other):
                continue
            a, b = (c, other) if c.sign == "+" else (other, c)
            status, gaps = compare(types, a, b)
            rank = ("FIT", "ADAPT", "IF", "DIFF", "OPEN").index(status)
            # Prefer other tracks, then fewer obligations, then newer candidates.
            order = (a.seam[-1] == b.seam[-1], rank, len(gaps), -int(other.seam[:-1]))
            pairs.append((order, a, b, status, gaps, other))
    if not pairs:
        print("No indexed counterpart. Use find for untyped leads.")
        return
    # A second copy of the same lemma shouldn't hide the first counterexample.
    first, repeats, seen = [], [], set()
    for pair in sorted(pairs, key=lambda p: p[0]):
        key = pair[0][0], pair[3]
        (repeats if key in seen else first).append(pair)
        seen.add(key)
    for _, a, b, status, gaps, other in (first + repeats)[:LIMIT]:
        a.check_source()
        if b.name != "query":
            b.check_source()
        line = other.evidence.split("-")[0]
        reason = ", ".join(gaps) or other.note
        print(f"{status} {a.name} → {b.name}  {reason[:115]}  @{ledger()[other.seam][0]}:L{line}")


def receipts(types, cards, records):
    seen = set()
    for head, bridge, consequence in records:
        tag, source, target = head.split()
        a, b = cards[source], cards[target]
        status, gaps = compare(types, a, b)
        allowed = {"USED": {"FIT"}, "PORT": {"ADAPT"}, "STOP": {"DIFF"}, "TRY": {"IF", "OPEN"}}
        require(status in allowed[tag] and bridge and consequence and
                len(bridge + consequence) <= 110 and (source, target) not in seen,
                f"invalid receipt {head}: {status} {gaps}")
        seen.add((source, target))
        if tag != "TRY":
            require(b.sign == "-" and re.search(rf"\b{a.seam}\b", b.check_source()),
                    f"missing donor citation in {b.seam}")
        yield f"{tag:4} {a.seam} → {b.seam}  {bridge} → {consequence}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    sub.add_parser("demo", help="validate pinned sources and render selected receipts")
    sub.add_parser("types", help="show contract field order")
    sub.add_parser("refs", help="cross-letter citation leads, no inference").add_argument(
        "rounds", nargs="+", type=int)
    neighbors = sub.add_parser("match", help="top three typed neighbors")
    neighbors.add_argument("id")
    neighbors.add_argument("peer", nargs="?")
    sub.add_parser("show", help="expand one contract and its anchors").add_argument("id")
    sub.add_parser("find", help="literal same-line search in ledger reports and track briefs").add_argument(
        "terms", nargs="+")
    ask = sub.add_parser("ask", help="try a new request without editing the index")
    ask.add_argument("type")
    ask.add_argument("values", nargs="+")
    args = parser.parse_args()
    if args.mode == "find":
        find(args.terms)
        return
    if args.mode == "refs":
        for donor, name, line in citations(args.rounds):
            print(f"lead {donor} → {name}@{ledger()[name][0]}:L{line}")
        return
    types, cards = catalog()
    if args.mode == "types":
        for kind, (keys, mode, note) in types.items():
            print(f"{kind} ({mode}) {' '.join(keys[:-1])} -> {keys[-1]}   {note}")
    elif args.mode == "ask":
        keys = types[args.type][0]
        require(len(args.values) == len(keys), "supply " + " ".join(keys))
        match(types, cards, Card("query", "-", args.type, tuple(args.values), "", ""))
    elif args.mode == "match":
        match(types, cards, args.id, args.peer)
    elif args.mode == "show":
        c = cards[args.id]
        c.check_source()
        tip, path, _, _ = report(c.seam)
        print(f"{c.name} {c.sign}{c.kind}  {c.note}")
        print(" ".join(f"{k}={v}" for k, v in zip(types[c.kind][0], c.values)))
        print(f"{tip}:{path}\n{c.evidence}")
    else:
        for c in cards.values():
            c.check_source()
        notes = list(receipts(types, cards, rows("receipts.txt")))
        seams = {c.seam for c in cards.values()}
        sample = {s for s in seams if 48 <= int(s[:-1]) <= 50}
        print(f"{len(sample)} R48–50 reports  |  {len(cards)} cards incl. precedents  |  Stage 1")
        print(*notes, sep="\n")
        latest = max(int(s[:-1]) for s in seams)
        paired = {c.seam for c in cards.values() for other in cards.values()
                  if c.seam[-1] != other.seam[-1] and complements(c, other)}
        quiet = sorted(s for s in seams - paired if int(s[:-1]) == latest)
        if quiet:
            print(f"NONE {', '.join(quiet)}  No cross-track counterpart indexed. Citation leads may remain.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError) as error:
        sys.exit(f"join: {error}")
