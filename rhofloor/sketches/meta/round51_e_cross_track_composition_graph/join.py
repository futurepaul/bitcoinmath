"""Local seam lookup, typed transfers and evidence-bound round notes."""
import argparse
import re
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from pathlib import Path
from textwrap import shorten

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
SKETCHES = "rhofloor/sketches"
BLUEPRINTS = SKETCHES + "/blueprints"
LIMIT = 3
BRIDGE_BYTES = 1200
LEDGER_ROW = re.compile(r"^\s*\|\s*(?:\*\*)?(\d+[A-Z])(?:\*\*)?\s*\|")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def git(*args):
    run = subprocess.run(["git", "-C", ROOT, *args], capture_output=True, text=True)
    require(run.returncode == 0, f"missing local object or path: {args[-1]}")
    return run.stdout


def number(seam):
    return int(seam[:-1])


def parse_history(lines):
    # Some rows put a branch and tip together, others have a separate commit column.
    pins, briefs = {}, {}
    for line in lines:
        row = LEDGER_ROW.match(line)
        if row:
            name = row[1]
            fields = line.split("|")[2:]
            tip = re.search(r"`([0-9a-f]{7,40})`", fields[0])
            if not tip and "explore/" in fields[0] and len(fields) > 1:
                tip = re.fullmatch(r"\s*`([0-9a-f]{7,40})`\s*", fields[1])
            require(tip, f"missing ledger pin for {name}")
            require(name not in pins, f"ambiguous ledger entry {name}")
            # Only read the verdict, never a mention of rejection in the headline.
            index = 2 if len(fields) > 1 and (
                "explore/" in fields[1] or tip[1] not in fields[0]) else 1
            verdict = fields[index] if index < len(fields) else ""
            pins[name] = (tip[1], bool(re.search(r"\breject(?:ed)?\b", verdict, re.I)))
        # The tooling round has a common consolidation pin, no seam verdicts.
        if "`51A`–`51E`" in line and "onto local" in line:
            tip = re.search(r"onto local `main` \(`([0-9a-f]{7,40})`\)", line)
            require(tip and not briefs, "missing or ambiguous tooling consolidation pin")
            briefs = {"51" + lane: (tip[1], False) for lane in "ABCDE"}
    require(pins, "no seam ledger in HISTORY.md")
    return pins, briefs


@cache
def history():
    return (ROOT / "HISTORY.md").read_text(encoding="utf-8").splitlines()


@cache
def registry():
    return parse_history(history())


def ledger():
    return registry()[0]


@cache
def sources():
    pins, briefs = registry()
    return pins | briefs


@cache
def report(seam):
    """Only the audited object (or the recorded tooling merge) can anchor a card."""
    require(seam in sources(), f"unknown seam {seam}")
    tip, rejected = sources()[seam]
    if seam in ledger():
        folder, prefix, filename = BLUEPRINTS, f"seam_{seam.lower()}_", "SEAM_REPORT.md"
    else:
        folder, prefix, filename = SKETCHES + "/meta", f"round51_{seam[-1].lower()}_", "SOLUTION_BRIEF.md"
    dirs = git("ls-tree", "--name-only", f"{tip}:{folder}").splitlines()
    hits = [d for d in dirs if d.startswith(prefix)]
    require(len(hits) == 1, f"expected one report for {seam}@{tip}")
    path = f"{folder}/{hits[0]}/{filename}"
    return tip, path, git("show", f"{tip}:{path}").splitlines(), rejected


@cache
def local_reports():
    paths = {}
    for path in (ROOT / BLUEPRINTS).glob("seam_*/SEAM_REPORT.md"):
        name = path.parent.name.split("_")[1].upper()
        require(re.fullmatch(r"\d+[A-Z]", name) and name not in paths,
                f"invalid or duplicate local report {name}")
        paths[name] = path
    return paths


@cache
def lead_report(name):
    """Scan current text, including unpinned reports. Retain missing archived reports."""
    if name not in local_reports():
        return report(name)
    path = local_reports()[name]
    lines = path.read_text(encoding="utf-8").splitlines()
    if name in sources() and lines == report(name)[2]:
        return report(name)
    return "WORKTREE", str(path.relative_to(ROOT)), lines, sources().get(name, (None, False))[1]


def leads():
    return sorted(sources().keys() | local_reports().keys(), key=lambda s: (number(s), s))


def mentions(line):
    # Coefficients such as $32A$ and \(>20B\) are not citations.
    prose = re.sub(r"\$[^$\n]*\$|\\\([^\n]*?\\\)", " ", line)
    return re.findall(r"\b(\d+[A-Z])\b", prose)


def citations(rounds, *, pinned=False):
    """First mention of an earlier, differently lettered record per ordered pair."""
    names = sources() if pinned else leads()
    read = report if pinned else lead_report
    known = set(names)
    for name in names:
        if rounds and number(name) not in rounds:
            continue
        seen = set()
        for i, line in enumerate(read(name)[2], 1):
            for donor in mentions(line):
                if (donor in known and donor not in seen and donor[-1] != name[-1]
                        and number(donor) < number(name)):
                    seen.add(donor)
                    yield donor, name, i


def corpus():
    for seam in reversed(leads()):
        yield seam, lead_report(seam)
    prefix = ROOT / SKETCHES / "frontier_tracks"
    for path in sorted(prefix.glob("track*_*/*BRIEF.md")):
        match = re.fullmatch(r"track(\d+)_.*", path.parent.name)
        if match:
            lines = path.read_text(encoding="utf-8").splitlines()
            yield "T" + match[1], ("WORKTREE", str(path.relative_to(ROOT)), lines, False)
    # Track 3 is a sibling effort. Only the local summary is available here.
    lines = history()
    keep = {i for i, s in enumerate(lines) if s.startswith("- **Track 3**")}
    for i, s in enumerate(lines):
        if s.startswith("- **Sibling Track 3 Milestones"):
            keep.update(range(i, i + 3))
    yield "T3", ("WORKTREE", "HISTORY.md", [s if i in keep else ""
                                           for i, s in enumerate(lines)], False)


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
            match = re.fullmatch(r"([1-9]\d*)-([1-9]\d*):(\S.*)", anchor)
            require(match, f"bad evidence {self.name}@{tip} {anchor}")
            lo, hi, cue = int(match[1]), int(match[2]), match[3]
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
                re.fullmatch(r"\d+[A-Z]\.[a-z][a-z0-9]*", name), f"bad card {name}")
        require(len(values) == len(types[kind][0]) and note and evidence and
                (sign != "+" or "?" not in values), f"bad fields {name}")
        require(kind != "draft" or sign == "?", f"unreviewed draft {name}")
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
    selected = (first + repeats)[:LIMIT]
    # On a whole-seam query keep an incoming lead visible among newer exports.
    if len(inputs) > 1 and not any(p[2].seam == query for p in selected):
        incoming = next((p for p in first + repeats if not p[0][0] and p[2].seam == query), None)
        if incoming:
            selected[-1] = incoming
    for _, a, b, status, gaps, other in selected:
        a.check_source()
        if b.name != "query":
            b.check_source()
        line = other.evidence.split("-")[0]
        reason = ", ".join(gaps) or other.note
        print(f"{status} {a.name} → {b.name}  {reason[:115]}  @{sources()[other.seam][0]}:L{line}")


@dataclass(frozen=True)
class Receipt:
    tag: str
    donor: Card
    request: Card
    bridge: str
    effect: str

    def line(self, detail=False):
        a, b = self.donor, self.request
        pair = f"{a.name} → {b.name}" if detail else f"{a.seam} → {b.seam}"
        kind = f" [{a.kind}]" if detail else ""
        return f"{self.tag:4} {pair}{kind}  {self.bridge} → {self.effect}"


def receipts(types, cards, records):
    seen = set()
    for head, bridge, consequence in records:
        tag, source, target = head.split()
        a, b = cards[source], cards[target]
        status, gaps = compare(types, a, b)
        allowed = {"USED": {"FIT"}, "PORT": {"ADAPT"}, "STOP": {"DIFF"}, "TRY": {"IF", "OPEN"}}
        require(complements(a, b) and status in allowed.get(tag, ()) and bridge and consequence
                and len(bridge + consequence) <= 110 and (source, target) not in seen,
                f"invalid receipt {head}: {status} {gaps}")
        seen.add((source, target))
        a.check_source()
        passage = b.check_source()
        if tag == "TRY":
            require(b.sign == "?", f"expected a hypothetical request in {head}")
        else:
            require(b.sign == "-" and a.seam in mentions(passage),
                    f"missing donor citation in {b.seam}")
        yield Receipt(tag, a, b, bridge, consequence)


def missing(cards):
    covered = {c.seam for c in cards.values() if c.sign != "?"}
    return {s for s, (_, bad) in ledger().items() if not bad and s not in covered}


def warning(cards):
    gaps = sorted(missing(cards), key=lambda s: (-number(s), s))
    if gaps:
        return f"STALE missing typed coverage: {', '.join(gaps[:8])}" + (
            f" (+{len(gaps)-8} more, see coverage)" if len(gaps) > 8 else "")
    return ""


def coverage(cards, notes):
    counts = Counter(c.seam for c in cards.values())
    incoming = Counter(n.request.seam for n in notes)
    gaps = missing(cards)
    print(f"{len(ledger())} ledger seams | {len(cards)} cards | {len(notes)} receipts"
          " (counted at receiver) | Stage 1")
    print("round   typed/eligible   cards/receipts   lane=cards/receipts   ! missing, x rejected")
    for r in sorted({number(s) for s in sources()}):
        names = sorted(s for s in sources() if number(s) == r)
        eligible = [s for s in names if not sources()[s][1]]
        typed = sum(bool(counts[s]) and s not in gaps for s in eligible)
        cells = []
        for s in names:
            mark = "x" if sources()[s][1] else "!" if s in gaps else ""
            cells.append(f"{s[-1]}={counts[s]}/{incoming[s]}{mark}")
        label = f"R{r}" if names[0] in ledger() else f"R{r}meta"
        totals = f"{sum(counts[s] for s in names)}/{sum(incoming[s] for s in names)}"
        print(f"{label:<8}{typed}/{len(eligible):<15}{totals:<17}{' '.join(cells)}")
    print("By lane (all rounds including tooling, letters can change meaning)")
    for lane in sorted({s[-1] for s in sources()}):
        names = [s for s in sources() if s[-1] == lane]
        print(f"{lane}  {sum(counts[s] for s in names)} cards  {sum(incoming[s] for s in names)} receipts")
    eligible = {s for s, (_, bad) in ledger().items() if not bad}
    print(f"{len(eligible - gaps)}/{len(eligible)} eligible ledger seams typed | {len(gaps)} missing seams")
    if gaps:
        print("Missing typed coverage:", ", ".join(sorted(gaps, key=lambda s: (number(s), s))))
    print(warning(cards) or "All eligible ledger rounds fully typed.")
    unpinned = sorted(local_reports().keys() - ledger().keys(), key=lambda s: (number(s), s))
    if unpinned:
        print(f"{len(unpinned)} unpinned local reports (search only):", ", ".join(unpinned))


def panel(header, groups, budget):
    """Interleave categories. Never truncate an obligation or split a UTF-8 character."""
    lines = [header]
    for i in range(LIMIT):
        for group in groups:
            if i < len(group):
                line = group[i]
                if len(("\n".join(lines + [line]) + "\n").encode()) <= budget:
                    lines.append(line)
    if len(lines) == 1:
        lines.append("No indexed cross-lane transfers or stops. Use match or find.")
    print(*lines, sep="\n")


def related_notes(lane, notes):
    require(lane in {s[-1] for s in ledger()}, f"unknown lane {lane}")

    def priority(n):
        return (n.request.seam[-1] != lane, -number(n.request.seam), -number(n.donor.seam))

    return sorted((n for n in notes if lane in (n.request.seam[-1], n.donor.seam[-1])),
                  key=priority)


def intel(lane, types, notes, budget=BRIDGE_BYTES):
    """Show reviewed imports, the newest batch of incoming experiments, and warnings."""
    cross = [n for n in related_notes(lane, notes) if n.donor.seam[-1] != n.request.seam[-1]]
    incoming = [n for n in cross if n.request.seam[-1] == lane]
    uses = [n.line(True) for n in incoming if n.tag in ("USED", "PORT")]
    stops = [n.line(True) for n in cross if n.tag == "STOP"]
    tries = []
    trials = [n for n in incoming if n.tag == "TRY"]
    for n in trials:
        if n.request.seam != trials[0].request.seam:
            break
        fields = types[n.donor.kind][0]
        gaps = [f"{key} {value}" for key, value, want in zip(fields, n.donor.values, n.request.values)
                if want == "?"]
        tries.append(n.line(True) + (f"  [needs {', '.join(gaps)}]" if gaps else ""))
    panel(f"{lane} | incoming USED/PORT | TRY untested | STOP mismatch | show <card>",
          (uses, tries, stops), budget)


def scaffold(seam, cards):
    """Draft result bullets from the audited object. A draft cannot fill a coverage gap."""
    require(seam in ledger(), f"no audited ledger row for {seam}")
    tip, path, lines, rejected = report(seam)
    require(not rejected, f"rejected source {seam}")
    row, headline = next((i, line) for i, line in enumerate(history(), 1)
                         if (match := LEDGER_ROW.match(line)) and match[1] == seam)
    # Keep the audit context separate from report evidence. Headlines can contain math pipes.
    summary = headline.strip().strip("|").split(" | ")[-1]
    block = [f"# {seam}@{tip}:{path}", f"# HISTORY.md L{row}  {shorten(summary, 200, placeholder='…')}",
             "# Review each extract. Replace ?draft and both unknowns with a checked signature."]
    # Prefer the opening results list, stopping before the next section. Short prose
    # reports may have no bullets at all, so retain their first substantive paragraph.
    bullets = []
    prose = []
    bullet = re.compile(r"^(?:[-*]|\d+[.)])\s+")
    for i, line in enumerate(lines, 1):
        if line.startswith("#"):
            if bullets or (prose and re.match(r"^## (Loop |\d+[.)])", line)):
                break
            continue
        if bullet.match(line):
            bullets.append(i)
        elif line.strip() and not re.search(r"(?i)stage 1|^core \d|probe.*\.py", line):
            prose.append(i)
    starts = bullets or prose[:1]
    require(starts, f"no result text for {seam}@{tip}")
    for lo in starts:
        hi = lo
        while hi < len(lines) and lines[hi].strip() and not lines[hi].startswith("#"):
            if bullet.match(lines[hi]):
                break
            hi += 1
        passage = " ".join(s.strip() for s in lines[lo-1:hi])
        # Cues are literal and must not contain either file-format delimiter.
        cue = max(re.split(r"[,|]", bullet.sub("", lines[lo-1])), key=len).strip()[:64].strip()
        note = shorten(bullet.sub("", passage).replace("|", "∣"), 320, placeholder="…")
        name = f"{seam}.draft{lo}"
        require(name not in cards, f"draft exists: {name}")
        draft = Card(name, "?", "draft", ("?", "?"), f"{lo}-{hi}:{cue}", note)
        draft.check_source()
        block.append(f"{name} ?draft ? ? | {draft.evidence} | {note}")
    print(*block, sep="\n")


def bridges(lane, types, cards, notes, budget=BRIDGE_BYTES):
    """Spend the byte budget on cross-lane suggestions, preserving a warning slot."""
    related = related_notes(lane, notes)
    tries = [n.line(detail=True) for n in related if n.tag == "TRY"
             and n.donor.seam[-1] != n.request.seam[-1]]
    stops = [n.line(detail=True) for n in related if n.tag == "STOP"]
    uses = [n.line(detail=True) for n in related if n.tag in ("USED", "PORT")
            and n.donor.seam[-1] != n.request.seam[-1]]
    # A type fit without a receipt is a lead, never a reported transfer.
    credited = {(n.donor.name, n.request.name) for n in related}
    fits = []
    for b in cards.values():
        if b.sign != "-" or b.seam[-1] != lane:
            continue
        for a in cards.values():
            if (a.sign == "+" and a.kind == b.kind and a.seam[-1] != lane
                    and (a.name, b.name) not in credited):
                status, _ = compare(types, a, b)
                if status in ("FIT", "ADAPT"):
                    fits.append((number(b.seam), number(a.seam),
                                 f"{status} {a.name} → {b.name} [{a.kind}]  {a.note}"))
    leads = [s for _, _, s in sorted(fits, reverse=True)]
    panel(f"{lane} | donors → requests | TRY untested | STOP mismatch | FIT/ADAPT lead | show <card>",
          (tries, stops, uses, leads), budget)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    sub.add_parser("demo", help="validate pinned sources and render selected receipts")
    sub.add_parser("coverage", help="audit typed gaps by ledger round and lane")
    sub.add_parser("bridges", help="cross-track trials and failed transfers").add_argument(
        "lane", type=str.upper)
    sub.add_parser("intel", help="incoming transfers, fresh experiments and warnings").add_argument(
        "lane", type=str.upper)
    sub.add_parser("scaffold", help="draft unreviewed cards from an audited report").add_argument(
        "seam", type=str.upper)
    sub.add_parser("types", help="show contract field order")
    sub.add_parser("refs", help="cross-letter citation leads, no inference").add_argument(
        "rounds", nargs="*", type=int)
    neighbors = sub.add_parser("match", help="top three typed neighbors")
    neighbors.add_argument("id")
    neighbors.add_argument("peer", nargs="?")
    sub.add_parser("show", help="expand one contract and its anchors").add_argument("id")
    sub.add_parser("find", help="literal same-line search in current reports and briefs").add_argument(
        "terms", nargs="+")
    ask = sub.add_parser("ask", help="try a new request without editing the index")
    ask.add_argument("type")
    ask.add_argument("values", nargs="+")
    args = parser.parse_args(argv)
    types, cards = catalog()
    alert = warning(cards)
    if alert and args.mode != "coverage":
        print(alert, file=sys.stderr)
    if args.mode == "find":
        find(args.terms)
        return
    if args.mode == "refs":
        refs = list(citations(args.rounds))
        if not refs:
            scanned = [s for s in leads() if not args.rounds or number(s) in args.rounds]
            print(f"No earlier cross-letter leads in {len(scanned)} records. Use bridges for typed trials.")
        for donor, name, line in refs:
            tip, _, _, bad = lead_report(name)
            label = "REJECT" if bad or ledger().get(donor, (None, False))[1] else "lead"
            print(f"{label} {donor} → {name}@{tip}:L{line}")
        return
    if args.mode == "scaffold":
        scaffold(args.seam, cards)
    elif args.mode == "types":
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
        if args.mode == "coverage":
            coverage(cards, notes)
            return
        if args.mode in ("bridges", "intel"):
            reserved = len((alert + "\n").encode()) if alert else 0
            if args.mode == "intel":
                intel(args.lane, types, notes, BRIDGE_BYTES - reserved)
            else:
                bridges(args.lane, types, cards, notes, BRIDGE_BYTES - reserved)
            return
        print(f"{len(seams)} sources | {len(cards)} cards verified | {len(notes)} receipts | Stage 1")
        print(*(n.line() for n in notes), sep="\n")
        latest = max(int(s[:-1]) for s in seams)
        paired = {c.seam for c in cards.values() for other in cards.values()
                  if c.seam[-1] != other.seam[-1] and complements(c, other)}
        quiet = sorted(s for s in seams - paired if int(s[:-1]) == latest)
        if quiet:
            print(f"NONE {', '.join(quiet)}  No cross-track counterpart indexed. Citation leads may remain.")


if __name__ == "__main__":
    try:
        main()
    except (KeyError, ValueError, OSError) as error:
        sys.exit(f"join: {error}")
