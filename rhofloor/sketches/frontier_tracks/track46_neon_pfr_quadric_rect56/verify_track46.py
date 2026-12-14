#!/usr/bin/env python3
"""Check Track 46. Use --audit after building the four modules for a live Lean audit."""

from collections import Counter
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import argparse
import re
import subprocess

HERE = Path(__file__).resolve().parent
RHO = HERE.parents[2]
ROOT = RHO.parent
F = RHO / "RhoFloor" / "Frontier"
STATUS = F / "TRACK46_LEAN_STATUS.md"
PREFIX = "RhoFloor.Frontier.Track46."
IMPORTS = {
    "Track46RectCore": ["Track41RectCore"],
    "Track46Rect": ["Track20", "Track31", "Track37Rect", "Track41RectCore",
                    "Track41Rect", "Track46RectCore"],
    "Track46Hyperbolic": ["Track41Hyperbolic"],
    "Track46": ["Track46RectCore", "Track46Rect", "Track46Hyperbolic"],
}
PROVENANCE = {
    "SKETCH.md": "e5589a24c50e9cc886e268a7a61954bde7e1859bbe39432a47a03bfa304447ff",
    "WISH_PROOFS.md": "c4975db9bc91fb1d362ea88f0dbe6f4a3bdcd0f44c659df9ccdc8b0a5d796e3b",
    "probe_track46.py": "2a27d1f5df04dba44e5dcbafc8913102d72316c5938b7656263348e5c4dd139e",
}
BAD = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
       "extern ", "maxheartbeats", "maxrecdepth", "linter.")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
WRAPPER = ["systemd-run", "--user", "--scope", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
           "taskset", "-c", "3", "env", "LEAN_NUM_THREADS=1"]


def declarations():
    result = {}
    for module, imports in IMPORTS.items():
        path = F / (module + ".lean")
        src = path.read_text()
        lines = src.splitlines()
        assert len(lines) < (500 if module == "Track46" else 4500), path
        assert src.endswith("\n")
        assert not [s for s in BAD if s in src.lower()], path
        assert re.findall(r"(?m)^\s*(?:public )?import (.*)$", src) == [
            "RhoFloor.Frontier." + i for i in imports], path
        assert re.findall(r"(?m)^\s*set_option (.*)$", src) == [
            "autoImplicit false", "relaxedAutoImplicit false"], path
        ns = ""
        public = []
        for n, line in enumerate(lines, 1):
            if line == "namespace Sheets":
                ns = "Sheets."
            if line == "end Sheets":
                ns = ""
            match = re.match(r"^(theorem|lemma) (\S+)", line)
            if match:
                public.append((ns + match[2], n, match[1]))
        result[module] = (len(lines), public, sha256(path.read_bytes()).hexdigest())
    return result


def anchors(decls):
    for module, (length, public, digest) in decls.items():
        yield f"| [{module}](./{module}.lean) | {length} | {len(public)} | {digest} |"
    for module, (_, public, _) in decls.items():
        for name, line, kind in public:
            yield f"| [{name}](./{module}.lean#L{line}) | [L{line}] | {kind} |"


def hygiene(decls):
    for name, digest in PROVENANCE.items():
        assert sha256((HERE / name).read_bytes()).hexdigest() == digest, name
    status = STATUS.read_text()
    expected = list(anchors(decls))
    actual = [line for line in status.splitlines() if line.startswith("| [")]
    assert actual == expected, "Stale declarations, digests or line anchors"
    n = sum(len(public) for _, public, _ in decls.values())
    assert n == 50
    uri = "file:" + "//"
    files = [STATUS, HERE / "BRIEF.md", HERE / "PROOF_DRAFT.md", Path(__file__)]
    files.extend(F / (name + ".lean") for name in decls)
    for p in files:
        assert uri not in p.read_text().lower(), p
    proc = subprocess.run(["git", "grep", "-iIlF", uri, "--", "*.lean", "*.md", "*.py"],
                          cwd=ROOT, capture_output=True, text=True, check=False)
    assert proc.returncode == 1, proc.stdout or proc.stderr
    lengths = ", ".join(f"{m} {size}" for m, (size, _, _) in decls.items())
    print(f"PASS  {lengths}")
    print(f"PASS  {n} public proofs with exact anchors, source digests, imports and raw token checks")
    print("PASS  Stage 1 hashes unchanged, no local file URIs in tracked Lean, Markdown or Python")


def audit(decls):
    names = [PREFIX + name for _, public, _ in decls.values() for name, _, _ in public]
    assert len(set(names)) == len(names)
    src = "import RhoFloor.Frontier.Track46\n" + "".join(f"#print axioms {n}\n" for n in names)
    proc = subprocess.run(WRAPPER + ["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                          input=src, text=True, capture_output=True, cwd=RHO, check=False)
    assert proc.returncode == 0, proc.stdout + proc.stderr
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                      proc.stdout)
    assert Counter(n for n, _ in rows) == Counter(names), proc.stdout
    totals = Counter()
    for n, deps in rows:
        used = frozenset(a.strip() for a in deps.split(",") if a.strip())
        assert used <= ALLOWED, (n, used)
        totals[tuple(sorted(used))] += 1
    for used, count in sorted(totals.items()):
        print(f"PASS  #print axioms for {count} proofs using [{', '.join(used)}]")


def check_rect():
    # Consecutive three-bit blocks encode the rows of a binary 3 by 3 matrix.
    gl = []
    for y in range(512):
        a, b, c = y & 7, (y >> 3) & 7, y >> 6
        if len({0, a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c}) == 8:
            gl.append(y)
    assert len(gl) == 168
    assert {x ^ y for x in gl for y in gl} == set(range(512))
    # A nonzero binary quadratic minor in three variables cannot be supported on a line.
    mon = [sum(1 << v for v in range(8) if (v >> i) & (v >> j) & 1)
           for i, j in combinations_with_replacement(range(3), 2)]
    forms = {0}
    for term in mon:
        forms |= {f ^ term for f in forms}
    assert len(forms) == 64 and min(f.bit_count() for f in forms if f) == 2
    # Regression for the rejected span inference in Stage 1, dimension four.
    hyperplane, plane = set(range(8)), {0, 1, 8, 9}
    assert {x ^ y for x in hyperplane for y in plane} == set(range(16))
    # F4 is represented modulo X^2 + X + 1.
    sq = [0, 1, 3, 2]
    assert {x for x in range(4) if sq[x] ^ x ^ 1 == 0} == {2, 3}
    for m in range(2, 65):
        assert (min(m + 1, 6) < m + 1) == (m >= 6)
        if m >= 5:
            t = m + 1 - m + 5
            assert (t, 2**t, 4**t) == (6, 64, 4096)
    print("PASS  All 512 binary triple shifts, 64 quadratic minors, span regression and F4 roots")


def check_quadric():
    # Independent exhaustive enumeration in dimension four, with repetition.
    space = range(16)
    q = [(x & (x >> 2)).bit_count() % 2 for x in space]
    zero = {x for x in space if not q[x]}
    def polar(x, y):
        return q[x] ^ q[y] ^ q[x ^ y]
    def extend(u, x):
        return u | frozenset(v ^ x for v in u)
    flats = {frozenset({0})}
    for x in space:
        flats |= {extend(u, x) for u in flats}
    assert len(flats) == 67
    perp = {u: {x for x in space if not any(polar(x, y) for y in u)} for u in flats}
    lag = [u for u in flats if perp[u] == u]
    assert len(lag) == 15
    sheets = []
    for u in lag:
        cosets = {frozenset(x ^ v for v in u) for x in space}
        assert all(c & zero for c in cosets)
        good = [c for c in cosets if c <= zero]
        assert len(good) == 1
        sheets.append(good[0])
    assert len(set(sheets)) == len(lag)
    for i, j in product(range(15), repeat=2):
        assert len(sheets[i] & sheets[j]) == len(lag[i] & lag[j]) >= 1
    # Determine the displacement from images of a symplectic basis and test all points.
    maps = 0
    for images in product(range(1, 16), repeat=4):
        if any(polar(images[i], images[j]) != (i+2 == j)
               for j in range(4) for i in range(j)):
            continue
        maps += 1
        shifts = [z for z in space if all(polar(y, z) == q[y] for y in images)]
        assert len(shifts) == 1 and q[shifts[0]] == 0
        values = [shifts[0]]
        for y in images:
            values += [v ^ y for v in values]
        assert len(set(values)) == 16 and [q[y] for y in values] == q
    assert maps == 720
    assert (3 * 5 * 9 * 17 * 33) == 75735
    print(f"PASS  Unique affine lifts for all {maps} binary symplectic maps in dimension four")
    covers = 0
    repeated = 0
    for family in combinations_with_replacement(range(15), 4):
        if set().union(*(sheets[i] for i in family)) != zero:
            continue
        covers += 1
        repeated += len(set(family)) < 4
        m = [sum(x in sheets[i] for i in family) for x in space]
        c = [sum(x in lag[i] for i in family) for x in space]
        e = [m[x] - (x in zero) for x in space]
        sat = frozenset({0} | {v for v in space if c[v] == 2})
        assert sat in flats and sat <= perp[sat]
        assert sum(len(lag[i] & sat) for i in family) == 2 + 2 * len(sat)
        hat = [sum((-1)**polar(v, x) * e[x] for x in space) for v in space]
        assert hat[0] == 6
        assert all(hat[v] == (-1)**q[v] * (2*c[v]-1) * 2 for v in range(1, 16))
        for u, a in product(flats, space):
            lhs = sum((-1)**polar(v, a) * hat[v] for v in u)
            assert lhs == len(u) * sum(e[a ^ y] for y in perp[u]) >= 0
        triangles = 0
        for x, y in product(range(1, 16), repeat=2):
            if polar(x, y):
                assert c[x] + c[y] + c[x ^ y] <= 3
                triangles += c[x] * c[y] * c[x ^ y]
            elif x != y:
                assert c[x] + c[y] <= 2 + c[x ^ y]
        assert sum(x*(x-1) for x in m) == sum(x*(x-1) for x in c)
        assert 2 * (sum(x**3 for x in c) - sum(x**3 for x in m)) == triangles
    assert covers > repeated > 0
    print(f"PASS  Q2 has 15 maximal sheets and {covers} four-sheet covers up to order ({repeated} repeated)")
    print(f"PASS  {covers * len(flats) * 16} slices, all triangles, pairs, saturated spaces and moments")


def check_caps():
    checks = 0
    for k in range(2, 16):
        for s in range(3, 2**(k-1)+2):
            total = 4**k + s
            mass = s * (2 * 4**k - 1)
            a, b, c = [(2**r - 1)*(s-1) + 1 for r in (k, k-1, k-2)]
            assert a + b < total
            assert mass < (total-b)*(2**(k+2)-1)
            assert mass < total*(2**(k+1)-1)
            assert mass < (total-a)*(2**(k+1)-1) + a*(2**k-1)
            assert mass < (total-c)*(2**(k+1)-1)
            checks += 1
    for k in (16, 17):
        pairs = min(g*(g-1)+(k-g)*(k-g-1) for g in range(k+1))
        bound = 527 - 31*k + pairs//2
        assert bound == {16: 87, 17: 64}[k]
        for d in range(5):
            for r in range(d+1):
                hit = min(h for h in range(33) if k + 2**r - 1 <= 2*h + 2**r)
                assert hit == 8
                triples = bound - (19-k)*(32-hit)
                if triples <= 2**d-1:
                    assert (k, d, triples) == (16, 4, 15)
                    # Every nonzero saturated direction is already used by three linear sheets.
                    assert 2**(5-d) < hit
    print(f"PASS  Four parity cases for {checks} parameter pairs, both multiplicity exclusions")


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit", action="store_true", help="Run Lean on all public proof names")
    opts = parser.parse_args()
    decls = declarations()
    hygiene(decls)
    check_rect()
    check_quadric()
    check_caps()
    if opts.audit:
        audit(decls)
    print("PASS  Track 46 verification complete")


if __name__ == "__main__":
    main()
