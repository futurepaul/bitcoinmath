#!/usr/bin/env python3
"""Print verified round drafts or run local tool checks. Never writes ledgers."""
import argparse
import csv
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
SKETCHES = Path("rhofloor/sketches")
META = SKETCHES / "meta"
BLUEPRINTS = SKETCHES / "blueprints"
EVIDENCE = META / "round51_d_haystack_cutting_progress_gauge/evidence.psv"
FIELDS = ("seam", "commit", "verdict", "tally", "headline", "wall", "P2", "P3", "probe_notes")
PERSONAL = "/" + "home/|file:" + "//"
LANES = "FNSWX"


def command(*args, codes=(0,)):
    p = subprocess.run(args, cwd=ROOT, capture_output=True)
    if p.returncode not in codes:
        raise ValueError(f"{args[0]} {args[1]} failed ({p.returncode})")
    return p.stdout


def git(*args):
    return command("git", *args).decode("utf-8").strip()


def clean(text, label):
    if re.search(PERSONAL, text, re.I):
        raise ValueError(f"{label}: personal path")
    if "\x00" in text:
        raise ValueError(f"{label}: embedded NUL")
    return text


def one_line(text):
    return " ".join(text.split())


@dataclass(frozen=True)
class Seam:
    sid: str
    branch: str
    sha: str
    folder: Path
    lines: list[str]
    inferred: bool = False


def load_seam(folder, sid, entry):
    """Resolve the reviewed object even when branches have been pruned."""
    relative = folder.relative_to(ROOT)
    if folder.is_symlink() or not folder.is_dir():
        raise ValueError(f"{sid}: invalid seam directory")
    files = list(folder.iterdir())
    names = {p.name for p in files}
    if (len(files) != 2 or "SEAM_REPORT.md" not in names
            or not any(re.fullmatch(rf"probe_seam{sid.lower()}\w*\.py", p.name) for p in files)
            or any(not p.is_file() or p.is_symlink() for p in files)):
        raise ValueError(f"{sid}: expected exactly two regular files, report and matching probe")
    prefix = "explore/seam-" + sid.lower() + "-"
    inferred = False
    if entry:
        branch, rev = entry
        if not branch.startswith(prefix):
            raise ValueError(f"{sid}: ledger branch mismatch")
    else:
        refs = git("for-each-ref", "--format=%(refname:short)", "refs/heads/" + prefix + "*").splitlines()
        if len(refs) > 1:
            raise ValueError(f"{sid}: ambiguous branch tips")
        if refs:
            branch = refs[0]
            rev = "refs/heads/" + branch
        else:
            inferred = True
            branch = prefix + folder.name.split("_", 2)[-1].replace("_", "-")
            rev = git("log", "-1", "--no-merges", "--format=%H", "HEAD", "--", str(relative))
            if not rev:
                raise ValueError(f"{sid}: no committed seam")
    sha = git("rev-parse", "--verify", rev + "^{commit}")
    if not re.fullmatch("[0-9a-f]{40}", sha):
        raise ValueError(f"{sid}: invalid commit")
    tree = git("ls-tree", f"{sha}:{relative}").splitlines()
    if ({row.split("\t", 1)[1] for row in tree} != names
            or any(not row.startswith("100") for row in tree)):
        raise ValueError(f"{sid}: unexpected committed layout")
    lines = []
    for name in sorted(names):
        raw = command("git", "show", f"{sha}:{relative}/{name}")
        working = (folder / name).read_bytes()
        clean(working.decode("utf-8"), f"{sid}/{name}")
        if raw != working:
            raise ValueError(f"{sid}/{name}: differs from git show at {sha}")
        if name == "SEAM_REPORT.md":
            lines = raw.decode("utf-8").splitlines()
    return Seam(sid, branch, sha, relative, lines, inferred)


def headlines(lines):
    """Read the first summary list, preserving multiline displays and line ranges."""
    start = end = None
    for pos, line in enumerate(lines, 1):
        if re.match(r"^(?:[-*+]|\d+[.)])\s+", line):
            if start:
                yield start, end
            start = pos
        elif start and (line.startswith("#") or (not line.strip() and
                       (pos == len(lines) or not re.match(r"^(?:\s|[-*+] |\d+[.)] )", lines[pos])))):
            break
        if start and line.strip():
            end = pos
        if not start and re.match(r"^##+ (?:Loop|Proof)\b", line):
            break
    if start:
        yield start, end
    else:
        for pos, line in enumerate(lines, 1):
            if line.startswith("# "):
                yield pos, pos
                return
        raise ValueError("no headline in report")


def summary(lines):
    text = one_line(" ".join(lines))
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", text)
    text = re.sub(r"^(?:#|[-*+]|\d+[.)])\s+", "", text)
    return text.replace("**", "").replace("|", "∣")


def literal(lines):
    # A short contiguous substring from one physical line, never normalized prose.
    for line in lines:
        for phrase in re.findall(r"\*\*([^*|\t]{8,80})\*\*", line):
            if phrase.strip():
                return phrase.strip()
    for line in lines:
        for piece in re.split(r"\||\t|\*\*|\]\(", line):
            phrase = re.sub(r"^(?:#|[-*+]|\d+[.)])\s+", "", piece.strip())
            if len(phrase) >= 8:
                return phrase[:72].rstrip()
    raise ValueError("no usable literal in headline")


def verify_anchor(seam, span, anchor):
    match = re.fullmatch(r"([1-9]\d*)(?:-([1-9]\d*))?", span)
    if not match or not anchor.strip() or "|" in anchor:
        raise ValueError(f"{seam.sid}: malformed anchor")
    first, last = int(match[1]), int(match[2] or match[1])
    if not (first <= last <= len(seam.lines)) or not any(
            anchor in row for row in seam.lines[first-1:last]):
        raise ValueError(f"{seam.sid} L{span}: literal missing from git show at {seam.sha}")


def evidence(seam, bullets, existing):
    # Preserve established model IDs and qualifiers on a historical round replay.
    if existing:
        rows = [row.split(" | ") for row in existing]
    else:
        rows = []
        for i, (first, last) in enumerate(bullets, 1):
            block = seam.lines[first-1:last]
            title = summary(block)
            goal = dict(F="formula", N="sp", S="lines", W="thr", X="iso")[seam.sid[-1]]
            if goal == "sp" and "semantic DAG" in title:
                goal = "rcp"
            if goal == "lines" and "Frege" in title:
                goal = "frege_replay"
            span = str(first) if first == last else f"{first}-{last}"
            rows.append([seam.sid, span, goal, f"r{seam.sid.lower()}_{i}", literal(block), title])
    for row in rows:
        if (len(row) != 6 or row[0] != seam.sid or any(not col.strip() or "|" in col for col in row)
                or not all(re.fullmatch("[a-z][a-z0-9_]*", col) for col in row[2:4])):
            raise ValueError(f"{seam.sid}: malformed evidence row")
        verify_anchor(seam, row[1], row[4])
    return rows


def referee_files(directory, number, sids):
    if not directory:
        return {}
    if not directory.is_dir():
        raise ValueError("referee directory missing")
    reports = {}
    for path in sorted(directory.glob("*.md")):
        match = re.search(rf"(?<!\d)({number}[{LANES}])(?![a-z0-9])", path.stem, re.I)
        if not match:
            continue
        sid = match[1].upper()
        if sid not in sids or sid in reports or path.is_symlink():
            raise ValueError(f"{sid}: unknown, duplicate or linked referee report")
        reports[sid] = clean(path.read_text(encoding="utf-8"), sid + " referee")
    if not reports:
        raise ValueError("no matching referee markdown files")
    return reports


def parse_referee(text, seam):
    """Parse explicit tallies and tagged findings, rejecting ambiguous counts."""
    sid = seam.sid
    rows = [s.strip().replace("**", "").replace("`", "") for s in text.splitlines()]
    tally, verdict = None, ""
    fields = {"P2": [], "P3": []}
    section = None
    for raw in rows:
        row = re.sub(r"^(?:#+|[-*+]|\d+[.)])\s+", "", raw).strip(" |")
        if not row:
            continue
        declared = re.match(r"(?i)(?:reviewed |audited )?(?:commit|sha)\s*[:=]?\s*([a-f0-9]{7,40})\b", row)
        if declared and not seam.sha.startswith(declared[1].lower()):
            raise ValueError(f"{sid}: referee commit mismatch")
        meta = re.match(r"(?i)^(headline|(?:active )?wall|probe[ _]notes)\s*:\s*(.+)", row)
        if meta:
            key = meta[1].lower().removeprefix("active ").replace(" ", "_")
            fields[key] = meta[2]
            section = None
            continue
        found = re.match(r"(?i)(?:(?:referee )?verdict\s*[:|—-]?\s*)?"
                         r"(SOUND WITH MINOR FIXES|SOUND|REJECT(?:ED)?|MAJOR REVISION)\b", row)
        if found:
            if verdict and verdict != found[1].upper():
                raise ValueError(f"{sid}: conflicting referee verdicts")
            verdict = found[1].upper()
        counts = re.search(r"(?<![\d/])(\d+)\s*/\s*(\d+)\s*/\s*(\d+)\s*/\s*(\d+)\b", row)
        labeled = dict(re.findall(r"\bP([0-3])\s*[:=]\s*(\d+)\b", row, re.I))
        if not labeled:
            labeled = {k: n for n, k in re.findall(r"\b(\d+)\s+P([0-3])\b", row, re.I)}
        if counts or len(labeled) == 4:
            current = tuple(map(int, counts.groups() if counts else [labeled[str(i)] for i in range(4)]))
            if tally is not None and tally != current:
                raise ValueError(f"{sid}: conflicting referee tallies")
            tally = current
            section = None
            continue
        finding = re.match(r"(?i)^\[?(P[23])\b(?:[.-]\d+)?\]?\s*[.|:—–)-]*\s*(.*)", row)
        if finding:
            key, body = finding[1].upper(), finding[2].strip()
            if re.fullmatch(r"(?i)(?:findings?|issues?)?\s*(?:\(\d+\))?:?", body):
                section = key
                continue
            section = None
            if body.lower().rstrip(".") not in ("none", "0"):
                fields[key].append(body)
        elif raw.startswith("#"):
            section = None
        elif section and re.match(r"^(?:[-*+]|\d+[.)])\s+", raw):
            fields[section].append(row)
    if tally is None or not verdict:
        raise ValueError(f"{sid}: missing referee verdict or P0/P1/P2/P3 tally")
    if tally[2:] != (len(fields["P2"]), len(fields["P3"])):
        raise ValueError(f"{sid}: P2/P3 count mismatch against referee tally {tally}")
    return dict(verdict=verdict, tally="/".join(map(str, tally)), **fields)


def review(seam, bullets, archived, referee):
    lead = " ".join(summary(seam.lines[a-1:b]) for a, b in bullets)
    data = dict(seam=seam.sid, commit=seam.sha, verdict="PENDING", tally="0/0/0/0",
                headline=lead, wall="Pending review", P2=[], P3=[], probe_notes="Pending review")
    if referee is not None:
        parsed = parse_referee(referee, seam)
        data.update(parsed)
        if "probe_notes" not in parsed:
            notes = [s for s in data["P2"] + data["P3"] if re.search(r"\bP\d|probe", s, re.I)]
            data["probe_notes"] = " / ".join(notes) or "Check probe separately"
    elif archived:
        if archived["commit"] != seam.sha or archived["seam"] != seam.sid:
            raise ValueError(f"{seam.sid}: archived referee commit mismatch")
        data.update(archived)
    counts = tuple(map(int, data["tally"].split("/")))
    if len(counts) != 4 or counts[2:] != (len(data["P2"]), len(data["P3"])):
        raise ValueError(f"{seam.sid}: inconsistent audit counts")
    for key in ("P2", "P3"):
        data[key] = " | ".join(one_line(s).replace(" | ", " ∣ ") for s in data[key])
    values = [one_line(data[key]) for key in FIELDS]
    tsv = "\t".join(values)
    parsed, = csv.reader([tsv], delimiter="\t", strict=True)
    if parsed != values or tuple(len(parsed[i].split(" | ")) if parsed[i] else 0
                                 for i in (6, 7)) != counts[2:]:
        raise ValueError(f"{seam.sid}: invalid referee TSV")
    verdict = f"**{data['verdict']}**"
    if data["verdict"] != "PENDING":
        verdict += f" (`{data['tally']}`)"
    history = (f"| **{seam.sid}** | `{seam.sha}` | `{seam.branch}` | {verdict} | "
               f"{one_line(data['headline']).replace('|', '&#124;')} |")
    if history.count("|") != 6:
        raise ValueError(f"{seam.sid}: invalid history row")
    # Unreviewed records must never enter the audit index as a clean review.
    return history, tsv if data["verdict"] != "PENDING" else "# PENDING " + tsv


def cards(seam, bullets, audited):
    if audited:
        output = command("tools/join", "scaffold", seam.sid).decode()
        header = re.match(r"# (\w+)@([0-9a-f]+):(\S+)", output)
        if (not header or header[1] != seam.sid or not seam.sha.startswith(header[2])
                or header[3] != str(seam.folder / "SEAM_REPORT.md")):
            raise ValueError(f"{seam.sid}: scaffold provenance mismatch")
        rows = [line for line in output.splitlines() if line and not line.startswith("#")]
    else:
        # No join ledger pin yet. Use the same deliberately untyped draft syntax.
        rows = []
        for first, last in bullets:
            block = seam.lines[first-1:last]
            rows.append(f"{seam.sid}.draft{first} ?draft ? ? | {first}-{last}:{literal(block)}"
                        f" | {summary(block)}")
    seen = set()
    for row in rows:
        fields = row.split(" | ")
        if (len(fields) != 3 or not re.fullmatch(seam.sid + r"\.draft[a-z0-9_]* \?draft \? \?", fields[0])
                or not fields[2].strip() or fields[0] in seen):
            raise ValueError(f"{seam.sid}: invalid card draft")
        seen.add(fields[0])
        span, _, anchor = fields[1].partition(":")
        verify_anchor(seam, span, anchor)
    if not rows:
        raise ValueError(f"{seam.sid}: empty join scaffold")
    return rows


def draft(number, ref_dir=None):
    """Stage in memory. Do not print partial blocks if a later seam fails."""
    folders = {}
    for folder in sorted((ROOT / BLUEPRINTS).glob(f"seam_{number}*")):
        match = re.fullmatch(rf"seam_({number}[a-z])_[a-z0-9_]+", folder.name)
        if not match:
            if re.match(rf"seam_{number}\D", folder.name):
                raise ValueError("invalid seam folder slug")
            continue
        sid = match[1].upper()
        if sid in folders or sid[-1] not in LANES:
            raise ValueError(f"{sid}: duplicate or unsupported lane")
        folders[sid] = folder
    if not folders:
        raise ValueError(f"no seams for round {number}")
    refs = referee_files(ref_dir, number, folders)
    archive = json.loads(command("tools/recall", "ledger", str(number)))
    missing = set(archive["entries"]) - folders.keys()
    if missing:
        raise ValueError("missing audited folders: " + ", ".join(sorted(missing)))
    previous = command("git", "grep", "-hE", rf"^{number}[{LANES}] \|", "--", str(EVIDENCE),
                       codes=(0, 1)).decode().splitlines()
    manifest, history, records, claims, graph = [], [], [], [], []
    for sid, folder in folders.items():
        entry = archive["entries"].get(sid)
        seam = load_seam(folder, sid, entry)
        bullets = list(headlines(seam.lines))
        row, record = review(seam, bullets, archive["records"].get(sid), refs.get(sid))
        history.append(row)
        records.append(record)
        previous_rows = [s for s in previous if s.startswith(sid + " | ")] if entry else []
        rows = evidence(seam, bullets, previous_rows)
        claims.extend(" | ".join(r) for r in rows)
        graph.extend(cards(seam, bullets, bool(entry)))
        origin = "inferred branch" if seam.inferred else "branch"
        manifest.append(f"# {sid} {seam.sha} {origin} {seam.branch} {folder.name}")
    sections = [("HISTORY.md", history), ("referee_ledger.tsv", records),
                ("evidence.psv candidates (review goal and facet)", claims),
                ("join cards.txt drafts (replace ?draft and both unknowns)", graph)]
    result = "\n".join(manifest) + "\n"
    for title, rows in sections:
        result += "\n# " + title + "\n" + "\n".join(rows) + "\n"
    result += (f"\n# {len(folders)} seams, {len(claims)} evidence + {len(graph)} card anchors "
               "verified against git show\n")
    return clean(result, "draft")


def suites():
    """Use separate processes for directories with identically named modules."""
    for base in (ROOT / META, ROOT / "tools"):
        dirs = {p.parent for p in base.rglob("test*.py")
                if not any(part.startswith(".") for part in p.relative_to(base).parts)}
        for folder in sorted(dirs):
            yield folder, ["-m", "unittest", "discover", "-s", ".", "-p", "test*.py"]
    # Original discovery-engine suite is a standalone script.
    for probe in (ROOT / META).glob("round51_b_*/probe.py"):
        yield probe.parent, [probe.name]


def check():
    failures = []
    gauge = subprocess.run(["tools/gauge", "verify"], cwd=ROOT)
    if gauge.returncode:
        failures.append("gauge verify")
    paths = ["tools", str(META), *(str(BLUEPRINTS / ("seam_" + pattern))
             for pattern in ("2[7-9]*", "[3-9][0-9]*", "[1-9][0-9][0-9]*"))]
    leaks = subprocess.run(["git", "grep", "--untracked", "-IilE", PERSONAL, "--", *paths], cwd=ROOT)
    if leaks.returncode != 1:  # 0 is a match, >1 means the search itself failed.
        failures.append("git grep")
    else:
        print("No personal paths in tools, meta or audited seam directories (27+).", flush=True)
    count = 0
    for folder, args in suites():
        # recall checks its inherited CPU affinity, even when check starts on core 7.
        team = re.match(r"round\d+_([a-e])_", folder.name)
        core = 3 + "abcde".index(team[1]) if team else 7
        pin = ["taskset", "-c", str(core)] if sys.platform.startswith("linux") else []
        for mode in ([], ["-O"]):
            label = str(folder.relative_to(ROOT)) + " " + " ".join(mode + args)
            print("Checking " + label, flush=True)
            result = subprocess.run([*pin, sys.executable, "-B", *mode, *args], cwd=folder,
                                    env={**os.environ, "PYTHONDONTWRITEBYTECODE": "1"})
            count += 1
            if result.returncode:
                failures.append(label)
    if not count:
        failures.append("no suites discovered")
    if failures:
        print("Failed checks: " + ", ".join(failures), file=sys.stderr)
        return 1
    print(f"OK · gauge, git grep and {count} suite runs")
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    post = sub.add_parser("draft", help="emit candidate blocks for a committed round")
    post.add_argument("round", type=int)
    post.add_argument("--ref-dir", type=Path, help="ref_seam60f.md etc. with explicit tally and P2/P3 items")
    sub.add_parser("check", help="gauge verify, personal paths and offline suites in both modes")
    args = parser.parse_args()
    if args.mode == "check":
        return check()
    if args.round < 1:
        parser.error("round must be positive")
    sys.stdout.write(draft(args.round, args.ref_dir))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, csv.Error) as err:
        print("sync_round:", err.strerror if isinstance(err, OSError) else err, file=sys.stderr)
        sys.exit(1)
