#!/usr/bin/env python3
"""Bounded live pre-hunt briefing from gauge, recall and join."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[4]
LANES = "FNSWX"


def clip(text, size):
    raw = text.encode()
    if len(raw) <= size:
        return text
    suffix = "…" if size >= 3 else ""
    return raw[:max(0, size - len(suffix.encode()))].decode(errors="ignore") + suffix


def distribute(lines, size):
    """Share spare bytes from shorter lines, preserving their original order."""
    lines = list(lines)
    remaining = max(0, size - len(lines) + 1)
    for n, i in enumerate(sorted(range(len(lines)), key=lambda j: len(lines[j].encode()))):
        lines[i] = clip(lines[i], remaining // (len(lines) - n))
        remaining -= len(lines[i].encode())
    return clip("\n".join(lines), size)


def run(tool, mode, lane):
    try:
        proc = subprocess.run([ROOT / "tools" / tool, mode, lane], cwd=ROOT, text=True,
                              capture_output=True, timeout=5, encoding="utf-8")
    except (OSError, subprocess.TimeoutExpired, UnicodeError):
        return f"{tool} {mode} unavailable"
    if proc.returncode:
        if mode == "intel" and (proc.returncode == 2 or "invalid choice" in proc.stderr):
            return run("join", "bridges", lane)
        return f"{tool} {mode} failed (exit {proc.returncode})"
    warning = "STALE join coverage\n" if "STALE" in proc.stderr else ""
    return warning + proc.stdout.strip()


def frontier(text, compact=False):
    rows = text.splitlines()
    goals = [next((s for s in rows if s.startswith(kind + " ")), "")
             for kind in ("OPEN", "MODEL")]
    walls = [s for s in rows if s.startswith("STOP ")]
    lines = [s for s in goals if s]
    if not lines:
        return [text or "gauge unavailable"]
    if compact:
        return lines + walls[:1]
    other_models = [s.split()[1] for s in rows if s.startswith("MODEL ") and s not in goals]
    if other_models:
        lines.append("MODEL also " + " ".join(other_models))
    lines.extend(walls[:2])
    if walls[2:]:
        lines.append("STOP also " + " ".join(s.split()[1] for s in walls[2:]))
    lines.extend(s for s in rows if s.startswith("GAP "))
    return lines


def reviews(text):
    results = []
    for line in text.splitlines():
        if re.match(r"^\d+[A-Z] [a-f0-9]+ H\d+ ", line):
            results.append(line)
        elif results and line.startswith("  "):
            results[-1] += " | " + line.strip()
    return results or [text.split("\n", 1)[0] or "recall unavailable"]


def incoming(text, lane):
    """Keep the first incoming transfer of each kind and two untested leads."""
    by_kind = {"USED": [], "PORT": [], "TRY": []}
    for line in text.splitlines():
        match = re.match(r"\s*(USED|PORT|TRY)\s+(\d+([A-Z])\S*)\s*(?:→|->)\s*\d+([A-Z])\b", line)
        if match and match[3] != lane and match[4] == lane:
            by_kind[match[1]].append(" ".join(line.split()))
    rows = by_kind["USED"][:1] + by_kind["PORT"][:1] + by_kind["TRY"][:2]
    if "STALE" in text:
        rows.insert(0, "STALE join coverage")
    if not rows:
        return [text if text.startswith("join ") else f"No incoming transfers listed · tools/join intel {lane}"]
    return rows


def commands(recall):
    match = re.search(r"^Read · (\S+)/SEAM_REPORT.md \+ (probe_seam\w+\.py)", recall, re.M)
    probe = f"{match[1]}/{match[2]}" if match else ""
    return ("tools/peel --examples\n"
            "PYTHONPATH=tools python3 -c 'from peak import sqrt_interval; print(sqrt_interval(13,32))'\n"
            "tools/synth cegis --target 0x6 | tools/synth check\n"
            "tools/cert example 60n-leaf | tools/cert verify /dev/stdin\n"
            "tools/mutate " + (probe + " --seed 61 --limit 8 --check-opt" if probe else "--help"))


def dashboard(gauge, recall, size):
    # One snapshot per source. Full transfer text fits in the individual briefs.
    sections = {s[0]: s for s in gauge.split("\n\n") if s and s[0] in LANES}
    audits = {row.split()[0][-1]: row for row in reviews(recall)}
    out = []
    for lane in LANES:
        title = sections.get(lane, lane).splitlines()[0]
        targets = frontier(sections.get(lane, "gauge unavailable"), compact=True)
        latest = audits.get(lane, "review unavailable")
        per_lane = (size - 8) // len(LANES)
        # Spend a smaller budget on an actionable summary for every lane.
        if per_lane < 220:
            rows = [title + " · " + latest.split()[0], targets[0]]
        else:
            rows = [title + f" · tools/cockpit {lane}", *targets, *latest.split(" | ", 1)]
        out.append(distribute(rows, per_lane))
    return "\n\n".join(out)


def brief(lane, size=2400):
    with ThreadPoolExecutor(max_workers=2) as pool:
        if lane != "all":
            intel = pool.submit(run, "join", "intel", lane)
        gauge = pool.submit(run, "gauge", "briefing", lane)
        recall = run("recall", "lane", lane)
    if lane == "all":
        return dashboard(gauge.result(), recall, size)
    if size < 120:
        return clip(gauge.result(), size)
    targets = frontier(gauge.result())
    title = gauge.result().split("\n", 1)[0]
    audit_header = recall.split("\n", 1)[0]
    if audit_header.startswith("Lane "):
        title += " · " + audit_header.partition(" · ")[2]
    audits = reviews(recall)[:3]
    if size < 1600:
        audits = [row.split()[0] + " " + (row.partition(" | ")[2] or row) for row in audits]
    lines = [title, *targets, *audits, *incoming(intel.result(), lane)]
    footer = commands(recall)
    if size < 1200:
        footer = f"tools/recall cross {lane}"
    budget = size - len(footer.encode()) - 1
    return distribute(lines, budget) + "\n" + footer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lane", type=lambda s: "all" if s.lower() == "all" else s.upper(),
                        choices=[*LANES, "all"])
    parser.add_argument("--bytes", type=int, default=2400, help="maximum UTF-8 bytes, including newline")
    args = parser.parse_args()
    if args.bytes < 1:
        parser.error("--bytes must be positive")
    size = min(args.bytes, 2400) - 1
    sys.stdout.buffer.write((clip(brief(args.lane, size), size) + "\n").encode())


if __name__ == "__main__":
    main()
