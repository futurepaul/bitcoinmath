#!/usr/bin/env python3
"""Check Track 45. Pass --kernel to regenerate the Lean audit in the prescribed scope."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONTIER = ROOT / "RhoFloor" / "Frontier"
STATUS = FRONTIER / "TRACK45_LEAN_STATUS.md"
SOURCES = [FRONTIER / f"Track45{suffix}.lean" for suffix in ("CodeMC", "WalshUpgrade", "")]
PROVENANCE = {
    "SKETCH.md": "742ef1aa6ab5d2a23bcf225c64e5c6d2e3f47a35ffe89aa92330b6b3dde30309",
    "WISH_PROOFS.md": "3a0801fdfbc4047588ef2b6a6f53976ebc8244906b5b8706b3829f7bf2543fe7",
    "probe_track45.py": "b76fd8e410ef461385e9bf9f4944aca710ba1c21c66c3d35079f8a0cf6d862d9",
}
SCOPE = ["systemd-run", "--user", "--scope", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
         "taskset", "-c", "5", "env", "LEAN_NUM_THREADS=1"]
BANNED = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
          "extern ", "maxHeartbeats", "maxRecDepth", "linter.")
DECL = re.compile(r"^(lemma|theorem|abbrev|def|structure|instance) ([^\s:({]+)")
NS = "RhoFloor.Frontier.Track45."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
AUDIT = re.compile(r"'(\S+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def check(ok, message):
    if not ok:
        raise ValueError(message)


def source_index():
    index = {}
    lines = []
    for path in SOURCES:
        text = path.read_text()
        for token in BANNED:
            check(token.lower() not in text.lower(), f"{path.name} contains {token!r}")
        count = len(text.splitlines())
        check(count < (250 if path == SOURCES[-1] else 3500), f"line limit in {path}")
        lines.append(count)
        for number, line in enumerate(text.splitlines(), 1):
            match = DECL.match(line)
            if match:
                kind, name = match.groups()
                check(name not in index, f"duplicate name {name}")
                index[name] = (path, number, kind)
    return index, lines


def documentation(index, lines):
    status = STATUS.read_text()
    docs = [STATUS, HERE / "BRIEF.md", HERE / "PROOF_DRAFT.md"]
    for path in docs:
        check(len(path.read_text().splitlines()) < 4500, f"long document {path}")
    for name, digest in PROVENANCE.items():
        check(sha256((HERE / name).read_bytes()).hexdigest() == digest, f"changed Stage 1 file {name}")
    for path in [*SOURCES, STATUS, *HERE.iterdir()]:
        if path.suffix in (".py", ".md", ".lean"):
            check("file" + "://" not in path.read_text().lower(), f"local URI in {path.name}")
    for path, count in zip(SOURCES, lines):
        digest = sha256(path.read_bytes()).hexdigest()
        check(f"| {path.name} | {count} | `{digest}` |" in status, f"stale source digest for {path}")
    rows = re.findall(r"^\| \[L(\d+)\]\((Track45\w*\.lean)#L(\d+)\) \| (\w+) \| `([^`]+)` \|$",
                      status, re.M)
    expected = [(str(n), p.name, str(n), kind, name) for name, (p, n, kind) in index.items()]
    check(rows == expected, "declaration anchors differ from the source index")
    for path in docs[1:]:
        for name, line, target, num in re.findall(
                r"`([\w.]+)` \[L(\d+)\]\(([^()]+\.lean)#L(\d+)\)", path.read_text()):
            check(name in index and (path.parent / target).resolve() == index[name][0]
                  and line == num == str(index[name][1]), f"stale link for {name} in {path.name}")
    print(f"Sources OK   {sum(lines)} Lean lines ({' + '.join(map(str, lines))}), {len(rows)} exact anchors")
    print("Hygiene OK   Track 45 tokens, URLs, source hashes and all three Stage 1 hashes")
    return status


def parse_audit(text, index):
    deps = {}
    for match in AUDIT.finditer(text):
        name, raw = match.groups()
        check(name.startswith(NS) and name not in deps, f"unexpected declaration {name}")
        used = {entry.strip() for entry in raw.split(",")} if raw else set()
        check(used <= ALLOWED, f"unexpected dependency of {name}: {used - ALLOWED}")
        deps[name] = used
    check(not AUDIT.sub("", text).strip(), "extra diagnostics in the audit")
    check(list(deps) == [NS + name for name in index], "incomplete or reordered audit")
    return deps


def audit(index, status, kernel):
    recorded = status.split("<!-- audit-begin -->\n```text\n")[1].split("\n```\n<!-- audit-end -->")[0]
    deps = parse_audit(recorded, index)
    if kernel:
        def run(*cmd, stdin=None):
            result = subprocess.run(SCOPE + list(cmd), input=stdin, cwd=ROOT,
                                    capture_output=True, text=True, check=False)
            if result.returncode or "warning:" in result.stdout:
                raise RuntimeError(result.stderr + result.stdout)
            return result.stdout
        run("lake", "build", "RhoFloor.Frontier.Track45")
        requests = "import RhoFloor.Frontier.Track45\n" + "".join(
            f"#print axioms {NS}{name}\n" for name in index)
        fresh = run("lake", "env", "lean", "-DwarningAsError=true", "--stdin", stdin=requests)
        check(parse_audit(fresh, index) == deps, "Lean disagrees with the recorded audit")
        print("Kernel OK    Targeted Lake build and fresh audit match the recorded dependencies")
    kinds = Counter(row[2] for row in index.values())
    print(f"Audit OK     {kinds['theorem']} theorems, {kinds['lemma']} lemmas, "
          f"{len(deps)} declarations total, no extra dependencies")


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            p = row.bit_length()
            if p not in pivots:
                pivots[p] = row
                break
            row ^= pivots[p]
    return len(pivots)


def polar_rank(table, n):
    return rank(sum((table[0] ^ table[1 << i] ^ table[1 << j] ^ table[(1 << i) ^ (1 << j)]) << j
                    for j in range(n)) for i in range(n))


def controls():
    chain, hidden, expected = [], [], []
    for word in range(32):
        a, b, c, d, e = [(word >> i) & 1 for i in range(5)]
        g = a & b
        h = c & (g ^ d)
        chain.append((e ^ h) & (a ^ d ^ g))
        q = (b & e) ^ (c & d)
        z = (1 ^ q) & a
        hidden.append((q ^ z) & (1 ^ z))
        expected.append(q)
        check(chain[-1] == ((a & q) ^ (e & (a ^ d)) ^ (c & d)), "chain ANF")
    derivative = [chain[x] ^ chain[x ^ 1] for x in range(32)]
    check(polar_rank(derivative, 5) == polar_rank(hidden, 5) == 4, "rank-four controls")
    check(hidden == expected and 32 - 2 * sum(hidden) == 8, "quadratic and its Walsh bias")
    for table, size in ((chain, 3), (hidden, 4)):
        for mask in range(32):
            w = sum((-1) ** (y + (mask & x).bit_count()) for x, y in enumerate(table))
            check(w % (1 << (5 - size)) == 0, "nonzero-frequency Walsh divisibility")

    def pf(mask):
        return sum((mask >> i & 1) * (mask >> (5 - i) & 1) for i in range(3)) % 2

    pairs = 0
    for u, v in product(range(64), repeat=2):
        wedge = sum((u >> i & 1) * (v >> (5-i) & 1) for i in range(6)) % 2
        if pf(u) and pf(v) and not wedge:
            check(not pf(u ^ v), "Pfaffian polarization")
            pairs += 1
    check(pairs == 448, "rank-four pair count")
    print("Controls OK  Two 32-row truth tables, all 64 Walsh coefficients and 448 Pfaffian pairs")


def check_field(k, modulus):
    q = 1 << k

    def mul(x, y):
        z = 0
        while y:
            if y & 1:
                z ^= x
            x <<= 1
            if x >= q:
                x ^= modulus
            y >>= 1
        return z

    def trace(x):
        total = 0
        for _ in range(k):
            total ^= x
            x = mul(x, x)
        check(total in (0, 1), "field trace")
        return total

    for c in range(1, q):
        bit = lambda x, y: (c & mul(x, y)).bit_count() % 2
        rows = [sum(bit(1 << i, 1 << j) << j for j in range(k)) for i in range(k)]
        check(rank(rows) == k, "nonzero product mask")
        for prefix in range(4):
            w = sum((-1) ** (bit(x, y) if t + 1 == 1 << prefix else 0)
                    for t, x, y in product(range(1 << prefix), range(q), range(q)))
            check(w == q * (((1 << prefix) - 1) * q + 1) and w & -w == q, "gated field bias")
    f = [trace(mul(mul(i % q, (i >> k) % q), i >> (2*k))) for i in range(q**3)]
    check(len(f) - 2*sum(f) == q*(2*q - 1), "triple-product bias")
    if k in (2, 3):
        for w in range(1, q**3):
            check(polar_rank([f[x] ^ f[x ^ w] for x in range(len(f))], 3*k) == 2*k,
                  "triple-product slice rank")
        pairs = [(i, j) for i in range(k) for j in range(i+1, k)]
        check(2*k + len(pairs) == {2: 5, 3: 9}[k], "upper bound gate count")
        for u in range(q**3):
            x, y, z = u % q, (u >> k) % q, u >> (2*k)
            diagonal = [(x & y) >> i & 1 for i in range(k)]
            cross = [((x >> i ^ x >> j) & (y >> i ^ y >> j)) & 1 for i, j in pairs]
            out = 0
            for t in range(k):
                entry = lambda i, j: trace(mul(mul(1 << i, 1 << j), 1 << t))
                coeff = [entry(i, i) for i in range(k)]
                value = 0
                for (i, j), g in zip(pairs, cross):
                    a = entry(i, j)
                    coeff[i] ^= a
                    coeff[j] ^= a
                    value ^= a & g
                for a, g in zip(coeff, diagonal):
                    value ^= a & g
                out ^= value & (z >> t)
            check(out == f[u], "compiled trace witness")


def coding():
    def plotkin(n, dim, d, b):
        q = 1 << b
        a = min(n, (q*d-1)//(q-1))
        return (1 << max(0, dim-b*(n-a))) * (q*d-(q-1)*a) <= q*d

    for k in range(1, 97):
        d = (k+1)//2
        g = sum((d + (1 << i) - 1) >> i for i in range(k))
        check(g >= 2*k-(k-1).bit_length()-1, "pure-variable floor")
        best = 10*k
        for m1 in range(3*k//2, 4*k+1):
            if plotkin(m1, 3*k, k, 3):
                check(45*k <= 21*m1+7*((8*k).bit_length()-1)+21, "eight-symbol slope")
            for m2 in range(k, 3*k+1):
                if m2 == k and not plotkin(m1, k, k, 1):
                    continue
                if plotkin(m1, 3*k-m2, k, 2):
                    check(20*k <= 6*(m1+m2)+3*((4*k).bit_length()-1)+6, "four-symbol slope")
                    best = min(best, m1+m2)
        check(best < 10*k and (best == (2, 5, 9)[k-1] if k <= 3 else best >= 3*k),
              f"finite bound at k={k}")
    print("Coding OK    Shortening, integer bounds and binary residual costs for k = 1..96")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kernel", action="store_true", help="build and rerun every #print axioms query")
    args = parser.parse_args()
    index, lines = source_index()
    status = documentation(index, lines)
    audit(index, status, args.kernel)
    controls()
    for k, modulus in enumerate((3, 7, 11, 19), start=1):
        check_field(k, modulus)
    print("Fields OK    k = 1..4, D = 2..5, all nonzero masks, 576 witness inputs and 574 slices")
    coding()
    print("Track 45 verification passed")


if __name__ == "__main__":
    main()
