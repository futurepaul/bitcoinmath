#!/usr/bin/env python3
"""Exact Track 73 certificate replay. Add --lean to rebuild and audit all modules."""
import ast
import hashlib
import itertools
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FRONT = ROOT / "RhoFloor" / "Frontier"
PREFIX = "RhoFloor.Frontier.Track73"
WRAP = ["systemd-run", "--user", "--scope", "-p", "MemoryMax=8G", "-p",
        "MemorySwapMax=0", "taskset", "-c", "1", "env", "LEAN_NUM_THREADS=1"]
MASK = 65535
POINTS = range(16)
BASIS = [0, 1, 2, 4, 8, 3, 5, 9, 6, 10, 12, 7, 11, 13, 14]
CHARS = [sum(((x & m).bit_count() % 2) << x for x in POINTS) for m in POINTS]
PLANES = [c ^ neg for c in CHARS[1:] for neg in (0, MASK)]
FORBIDDEN = re.compile(r"sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|"
                       r"maxHeartbeats|maxRecDepth|linter\.|bv_decide", re.I)


def require(ok, what):
    if not ok:
        raise ValueError(what)


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ValueError(f"accepted a mutation in {fn.__name__}")


def check_row(row):
    t, size, den, coeff, dual = row
    require(0 <= t < 65536 and 1 <= size <= 768 and den > 0, "row domain")
    if dual:
        require(len(dual) == 16 and min(dual) >= 0 and sum(dual) > 0, "dual mass")
        for m in BASIS[:11]:
            require(sum(a * (-1 if (t ^ CHARS[m]) >> x & 1 else 1)
                        for x, a in enumerate(dual)) == 0, "dual column")
    if t == 0x6996:
        require(dual and not coeff and t == CHARS[15], "parity exception")
        return
    require(len(coeff) == (15 if dual else 11), "basis length")
    for x in POINTS:
        require(sum(a * (-1 if (t ^ CHARS[m]) >> x & 1 else 1)
                    for a, m in zip(coeff, BASIS)) >= den, "primal margin")


def is_uac(t):
    for a in [MASK] + PLANES:
        if not any((outside := a & h) and (t & outside) in (0, outside) for h in PLANES):
            return False
    return True


def optimality(src):
    data = re.findall(r"norm_floor \(mu := (\[.*?\])", src)
    require(len(data) == 3, "optimality certificates")
    for weights, (t, bound, dim) in zip(data, [(0x6bd, 19, 11), (0x359, 9, 11), (0x679, 7, 15)]):
        mu = ast.literal_eval(weights)
        a = [[Fraction(-1 if (t ^ CHARS[m]) >> x & 1 else 1) for m in BASIS[:dim]] + [Fraction(1)]
             for x in POINTS]
        require(len(mu) == 16 and min(mu) >= 0 and sum(mu) == 2*bound, "dual objective")
        require(all(abs(sum(mu[x]*a[x][j] for x in POINTS)) <= 2 for j in range(dim)), "dual radius")
        if t == 0x359:
            # At the optimum all positive-weight constraints must be tight.
            a = [row for row, y in zip(a, mu) if y]
            require(len(a) == dim, "support size")
            for j in range(dim):
                i = next((k for k in range(j, dim) if a[k][j]), None)
                require(i is not None, "rank of the tight constraints")
                a[i], a[j] = a[j], a[i]
                a[j] = [v / a[j][j] for v in a[j]]
                for k in range(dim):
                    if k != j:
                        a[k] = [u - a[k][j]*v for u, v in zip(a[k], a[j])]
            require(a[0][-1] == Fraction(3, 2), "fractional optimum")


def check_atlas(src):
    rows = [ast.literal_eval("(" + s + ")") for s in re.findall("⟨([^⟩]+)⟩", src)]
    require(len(rows) == 222, "row count")
    syms = [[sum(((x >> i) & 1) << j for j, i in enumerate(p)) ^ z for x in POINTS]
            for p in itertools.permutations(range(4)) for z in POINTS]
    seen, counts, maxima, resilient = set(), Counter(), Counter(), set()
    for row in rows:
        check_row(row)
        t, size, den, coeff, dual = row
        orbit = {sum(((t >> y) & 1) << x for x, y in enumerate(lut)) for lut in syms}
        orbit |= {u ^ MASK for u in orbit}
        require(min(orbit) == t and len(orbit) == size and not seen & orbit, "NPN partition")
        seen.update(orbit)
        cut, quad = is_uac(t), not dual
        hard = not cut and not quad
        spectrum = [16 - 2 * (t ^ c).bit_count() for c in CHARS]
        bent = all(abs(v) == 4 for v in spectrum)
        mono = max(map(abs, spectrum)) == 14
        res = hard and all(spectrum[m] == 0 for m in BASIS[:5])
        require((not bent or quad) and (not mono or cut), "exceptional families")
        if res:
            resilient.add(t)
        for name, ok in zip(("UAC", "Q", "union", "hard", "bent", "mono", "res"),
                            (cut, quad, not hard, hard, bent, mono, res)):
            if ok:
                counts[name] += 1
                counts[name + "_size"] += size
                maxima[name] = max(maxima[name], Fraction(sum(map(abs, coeff)), den))
    require(len(seen) == 65536 and resilient == {0x1EE1, 0x1BE4}, "coverage")
    for tag, n, k in [("UAC", 52, 7224), ("Q", 181, 57574), ("union", 193, 58944),
                      ("hard", 29, 6592), ("bent", 4, 896), ("mono", 5, 512), ("res", 2, 144)]:
        require((counts[tag], counts[tag + "_size"]) == (n, k), tag)
    require([maxima[t] for t in ("Q", "bent", "hard")] == [19, 9, 7], "norm maxima")
    t, n, den, coeff, dual = rows[0]
    rejects(check_row, (t, n, den, [-1] + coeff[1:], dual))
    t, n, den, coeff, dual = next(r for r in rows if r[-1])
    rejects(check_row, (t, n, den, coeff, [dual[0] + 1] + dual[1:]))
    print("NPN 222/65536, UAC 52/7224, Q 181/57574, union 193/58944, hard 29/6592, resilient 2/144")


def check_cuts(src):
    seen = set()
    for t, chain in re.findall(r"\((0x\w+), (\[.*?\])\)", src):
        t = int(t, 16)
        seen.add(t)
        a = set(POINTS)
        for k, b in ast.literal_eval(chain.replace("true", "True").replace("false", "False")):
            outside = {x for x in a if ((k & x).bit_count() ^ (k >> 4)) & 1}
            require(all((t >> x & 1) == b for x in outside), "cut label")
            a -= outside
        require(not a, "unfinished chain")
    require(len(seen) == 52, "chains")
    for raw in re.findall("⟨([^⟩]+)⟩", src):
        t, h, left, right = ast.literal_eval("(" + raw + ")")
        require(t not in seen, "duplicate cut row")
        seen.add(t)
        a = {x for x in POINTS if not (((h & x).bit_count() ^ (h >> 4)) & 1)}
        for b, steps in enumerate((left, right)):
            span = {x for x in a if t >> x & 1 == b}
            for x, y, z in steps:
                require({x, y, z} <= span, "invalid closure step")
                span.add(x ^ y ^ z)
            require(a and a == span, "fiber does not span")
    require(len(seen) == 222, "cut rows")


def schedule(L, factor):
    d = 11
    t = factor * L**2 * d // 2
    p, u = Fraction(9 * L * d, 2), Fraction(2, 9 * L)
    require(4*p <= t and p <= Fraction(3, 4)*u*t and 2*u*(d+2*t*L) < t, "schedule")


def check_dense():
    def volume(n, d):
        return sum(math.comb(n, i) for i in range(d + 1))

    require((volume(17, 2), volume(8, 4), volume(18, 2)) == (154, 163, 172), "D=2 cutoff")
    for k in range(1, 12):
        m = 20*k
        require(volume(m, 20*k) < volume(m*m//k, 10*k), "density bound")
    for m in range(1, 41):
        for r in range(m//2+1):
            a = m-2*r
            c = math.comb(m, 2) - math.comb(2*r, 2) - 2*r*a
            require(c == math.comb(a, 2) and c+a == math.comb(a+1, 2), "codimension")
        edges = list(itertools.combinations(range(m), 2))
        require(len({j-i for i, j in edges}) == m-1, "Toeplitz")
        require(len({i+j for i, j in edges if (i+j) % 2}) == m-1, "Hankel")
    edges = list(itertools.combinations(range(6), 2))

    def pf(y, vertices):
        if not vertices:
            return 1
        a, *rest = vertices
        return sum((y >> edges.index((a, b)) & 1) * pf(y, [j for j in rest if j != b])
                   for b in rest) % 2

    wedges = {sum((((a >> i & b >> j) ^ (a >> j & b >> i)) & 1) << k
                  for k, (i, j) in enumerate(edges)) for a in range(64) for b in range(64)}
    image = {a ^ b for a in wedges for b in wedges}
    star = sum(1 << edges.index((i, i+1)) for i in (0, 2, 4))
    require(all(pf(y, range(6)) == 0 for y in image) and pf(star, range(6)) == 1, "Pfaffian")
    print(f"DenseQuad 154 < 163 < 172, {len(wedges)} wedges and {len(image)} two-wedge sums, Pf6(Y*) = 1")


def check_masks(masks, mc):
    require(len(set(masks)) == len(masks) == 12 and all(m.bit_count() == 9 for m in masks),
            "widths")
    valid = [(m, {g & m for g in mc}) for m in masks]
    require({f for f in range(65536) if all(f & m in s for m, s in valid)} == mc, "9-bit cover")


def check_oracle(cover, lower):
    affine = [v ^ c for v in CHARS for c in (0, MASK)]
    mc = {a ^ (b & c) for a in affine for b in affine for c in affine}
    require(len(mc) == 1152 and 0x6ac0 not in mc, "MCSP truth set")
    require(all((c ^ 0x6ac0).bit_count() in (6, 10) for c in CHARS), "bent negative")
    masks = ast.literal_eval(re.search(r"def masks .*? := (\[.*\])", cover)[1])
    check_masks(masks, mc)
    rejects(check_masks, masks[:-1] + [0x1ff], mc)
    corrections = [int(v, 16) for line in lower.splitlines() if line.startswith("def delta")
                   for v in re.findall(r"0x[0-9a-f]+", line)]
    require(corrections and all(0x6ac0 ^ d in mc for d in corrections), "completions")
    for s in itertools.combinations(POINTS, 8):
        mask = sum(1 << i for i in s)
        require(any(not (mask & d) for d in corrections), "8-bit gap")
    cubes = [MASK ^ CHARS[m] for m in [1, 2, 4, 8, 15]]
    pairs = [sum(1 << x for x in (0, i, j, i+j))
             for i, j in itertools.combinations((1, 2, 4, 8), 2)]
    for f in range(65536):
        require(((f & 255).bit_count() % 2 ^ (f >> 8).bit_count() % 2) == f.bit_count() % 2,
                "two parity gates")
        a, b, c, d, e, g = [(f & p).bit_count() % 2 for p in pairs]
        accept = not (a*g ^ b*e ^ c*d) and all((f & m).bit_count() % 2 == 0 for m in cubes)
        require(accept == (f in mc), "depth two")
    require([math.ceil(Fraction(2, 3)*2**k) for k in (4, 6, 8, 9)] == [11, 43, 171, 342], "CAPP")
    print("MCSP 1152 positives, 12870 masks, depth one and two each 0/65536 errors, CAPP 11/43/171/342")


def source_check(files):
    names = re.findall(r"type_of% @([\w.]+)", files[""])
    proof = re.findall(r"@([\w.]+)", files[""].split(" :=\n  ⟨")[-1])
    require(names == proof and len(set(names)) == len(names) == 83, "capstone")
    order = []

    def visit(key):
        if key in order:
            return
        src = files[key]
        require(len(src.splitlines()) < 1500 and not FORBIDDEN.search(src), key + " hygiene")
        for imp in re.findall(r"^(?:public )?import (\S+)", src, re.M):
            if imp != "Std" and not imp.startswith("Mathlib."):
                require(imp.startswith(PREFIX), "import")
                visit(imp[len(PREFIX):])
        order.append(key)

    visit("")
    require(set(order) == set(files), "unreachable module")
    return order, names


def lean_audit(order, names):
    def run(*args):
        subprocess.run(WRAP + list(args), cwd=ROOT, check=True)

    (ROOT / ".lake/build/lib/lean/RhoFloor/Frontier").mkdir(parents=True, exist_ok=True)
    for key in order:
        src = Path("RhoFloor/Frontier/Track73" + key)
        run("lake", "env", "lean", "-DwarningAsError=true", "-DautoImplicit=false", "-o",
            str(Path(".lake/build/lib/lean") / src.with_suffix(".olean")), str(src.with_suffix(".lean")))
    run("lake", "env", "lean", "--run", "scripts/Axioms.lean", *(PREFIX + k for k in order))
    audit = """module
import Lean
import all RhoFloor.Frontier.Track73
open Lean Lean.Meta
run_meta do
  let names : Array Name := #[NAMES]
  let mut ty := (← getConstInfo ``RhoFloor.Track73.track73_master_capstone).type
  let mut count := 0
  for n in names do
    let last := count+1 == names.size
    if !last && !ty.isAppOfArity ``And 2 then throwError "truncated capstone"
    let t := if last then ty else ty.appFn!.appArg!
    unless ← isDefEq t (← getConstInfo n).type do throwError "type mismatch {n}"
    if !last then ty := ty.appArg!
    count := count+1
  logInfo m!"isDefEq passed {count} of {names.size}"
"""
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "Compare.lean"
        path.write_text(audit.replace("NAMES", ",\n    ".join("``RhoFloor.Track73." + n for n in names)))
        run("lake", "env", "lean", "-DwarningAsError=true", str(path))


def main():
    require(sys.argv[1:] in ([], ["--lean"]), "usage: verify_track73.py [--lean]")
    files = {p.stem[7:]: p.read_text() for p in FRONT.glob("Track73*.lean")}
    order, names = source_check(files)
    check_atlas(files["Tables"])
    check_cuts(files["CutData"])
    optimality(files["Optima"])
    for L in (1, 3, 5, 9, 19, 101):
        schedule(L, 54)
    check_dense()
    check_oracle(files["Cover"], files["Cliff"])
    rejects(schedule, 19, 53)
    rejects(check_cuts, files["CutData"].replace("(1,false)", "(1,true)", 1))
    rejects(source_check, {**files, "": files[""].replace("@sandwich", "@square_le", 1)})
    rejects(source_check, {**files, "Trace": files["Trace"] + "\n-- SoRrY"})
    digest = hashlib.sha256()
    for key in sorted(files):
        digest.update((key + "\0" + files[key] + "\0").encode())
    require(digest.hexdigest() == "f8b7cfe40e9eee7d45068e86e305244b5444f44b0829cc659503d3217e0b6894", "Lean sources differ from the audited revision")
    tree = ast.parse(Path(__file__).read_text())
    defs = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
    calls = {n.id for n in ast.walk(tree) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)}
    require(not defs - calls, "unused definitions")
    print(f"PASS {len(order)} modules, {len(names)} conjuncts, 7 mutations rejected, 0/{len(defs)} unused defs")
    if sys.argv[1:]:
        lean_audit(order, names)


if __name__ == "__main__":
    main()
