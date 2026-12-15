#!/usr/bin/env python3
"""Recompute finite witnesses and scalar inequalities independently of Lean."""

import ast
import hashlib
import math
import random
import re
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
STAGE = HERE.parents[1] / "blueprints" / "alien_hunter_6c"
HASHES = {
    "ALIEN_HUNT_6C.md": "57c59768f567cd4e747c650ec8bcc87733e256da9cbc826f20bc227627b401b5",
    "ALPOGE_PROOFS_6C.md": "fc80455cde643cd347efc961c6de359d987fd8f0bdf4f4dda14edc874e11e8b1",
    "probe_alien6c.py": "5c7679e177ac04ad295816e837bfa37d2048a2643f050f43a5eea36384c2a0f1",
}
ORDER = 0x01FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFA51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409
FACTORS = (
    5, 8000067766243453, 1173758523082355533, 41556388089068586871, 100158966103874728681,
    138298652747358842965743345485413771865912754372429546592626819314973080829589786121,
)
REJECTED = []


def require(ok, claim):
    if not ok:
        raise AssertionError(claim)


def reject(label, test):
    try:
        test()
    except AssertionError as exc:
        require(str(exc) == label, f"wrong failure for {label}: {exc}")
        REJECTED.append(label)
        return
    raise AssertionError(f"mutation survived: {label}")


def bareiss(rows):
    a = [r[:] for r in rows]
    n = len(a)
    sign = prev = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if k != pivot:
            sign = -sign
            a[k], a[pivot] = a[pivot], a[k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, r = divmod(a[k][k] * a[i][j] - a[i][k] * a[k][j], prev)
                require(r == 0, "inexact Bareiss step")
                a[i][j] = q
        prev = a[k][k]
    return sign * a[-1][-1]


def rank(rows, binary):
    pivots = {}
    for row in rows:
        v = [x % 2 if binary else Q(x) for x in row]
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = v if binary else [x / v[j] for x in v]
                break
            w = pivots[j]
            v = [x ^ y for x, y in zip(v, w)] if binary else [
                x - v[j] * y for x, y in zip(v, w)]
    return len(pivots)


def check_odd(b, z, k, perturb=1):
    m = [[x - 2*y for x, y in zip(r, s)] for r, s in zip(b, z)]
    require(bareiss(m) % 2 == 1, "even determinant")
    require(rank(b, True) == k, "binary rank")
    a = [[Q(x, 2) + Q(perturb * (-1)**(i+j), 16*k) for j, x in enumerate(row)]
         for i, row in enumerate(m)]
    for i, j in product(range(k), repeat=2):
        require(abs(Q(b[i][j], 2) - a[i][j] - z[i][j]) <= Q(1, 16*k), "precision")
        require(abs(a[i][j]) <= 2**4, "entry bound")
    require(2*k <= rank(a, False) * (4 + k.bit_length() - 1 + 5), "rank bound")


def determinants():
    rng = random.Random(7806)
    for k in (4, 6, 8):
        for _ in range(16):
            b = [[int(i == j) for j in range(k)] for i in range(k)]
            for _ in range(5*k):
                i, j = rng.sample(range(k), 2)
                b[i] = [x ^ y for x, y in zip(b[i], b[j])]
            z = [[rng.randint(-15, 15) for _ in range(k)] for _ in range(k)]
            check_odd(b, z, k)
    reject("even determinant", lambda: check_odd([b[1], *b[1:]], z, k))
    reject("precision", lambda: check_odd(b, z, k, 2))
    print("odd determinants and rational rank witnesses 48/48")


def crossing(n, flip=False, gates=None):
    size = 1 << n
    words = range(size)
    table = []
    for a, b, c, d in product(words, repeat=4):
        eq = int(a == c and b == d)
        table.append(eq ^ int(flip and a == b == c == d == 0))
        match = [(u >> j & 1) == (v >> j & 1)
                 for u, v in ((a, c), (b, d)) for j in range(n)]
        out = match[0]
        for bit in match[1:]:
            out &= bit
        require(table[-1] == out, "crossing circuit")
    # Boolean Möbius transform gives every ANF coefficient.
    for bit in range(4*n):
        for i in range(len(table)):
            if i & (1 << bit):
                table[i] ^= table[i ^ (1 << bit)]
    degree = max(i.bit_count() for i, c in enumerate(table) if c)
    require(degree == 2*n and table[(size**2-1)*size**2] == 1, "ANF degree")
    count = len(match) - 1 if gates is None else gates
    require(degree - 1 == count == 2*n - 1, "gate count")
    pairs = list(product(words, repeat=2))
    for order, target in (((0, 1, 2, 3), size**2), ((0, 3, 1, 2), size**2), ((0, 2, 1, 3), 1)):
        matrix = []
        for row in pairs:
            entries = []
            for col in pairs:
                x = dict(zip(order, row + col))
                entries.append(int(x[0] == x[2] and x[1] == x[3]))
            matrix.append(entries)
        for binary in (True, False):
            require(rank(matrix, binary) == target, "cut rank")


def check_p521(order, cutoff=27, exponent=254):
    p = 2**521 - 1
    d = 4*p - (p + 1 - order)**2
    require(d == math.prod(FACTORS), "discriminant")
    require(all(d % (q*q) for q in FACTORS), "factor multiplicities")
    require(d % 4 == 3 and (179*2**254)**2 < d < 2**523, "size and residue")
    # Check the scalar consequences of the conditional residue estimate.
    # The usual L(1, chi_{-D}) normalization is pi*h/sqrt(D).
    with localcontext() as ctx:
        ctx.prec = 90
        x = Decimal(d)
        u = x.ln().ln()
        height = 10 + Decimal("1.5") * x.ln()
        harmonic = sum((Q(1, i) for i in range(1, cutoff+1)), Q())
        h = Decimal(harmonic.numerator) / harmonic.denominator
        r = Decimal(100)/149
        tail = 2 * height * r**(cutoff+1) / (1-r)
        require(height < 562 and h + tail < 4, "Taylor cutoff")
        l_lower = (-(h + tail)).exp()
        require(l_lower > Decimal(-4).exp() > Decimal(1)/55, "L lower arithmetic")
        require(Decimal("5.7") <= u < Decimal("5.95"), "loglog range")
        require(x.sqrt() / (30*u) > 2**exponent, "class exponent")
        require(x.sqrt() / (55*Decimal("3.15")) > 2**exponent, "fixed cutoff exponent")
        return f"D bits {d.bit_length()}, H+tail {h+tail:.9f}, conditional L floor {l_lower:.9f}"


def subfield(p, corrupt=False):
    # F_p[t]/(t^2 - b*t - a) with no root in F_p.
    a, b = next((a, b) for a, b in product(range(p), repeat=2)
                if all((t*t - b*t - a) % p for t in range(p)))
    field = set(product(range(p), repeat=2))

    def plus(x, y):
        return ((x[0]+y[0]) % p, (x[1]+y[1]) % p)

    def times(x, y):
        s, t = x
        u, v = y
        return ((s*u + a*t*v) % p, (t*u + s*v + b*t*v) % p)

    require(all(len({times(x, y) for y in field}) == p*p
                for x in field if x != (0, 0)), "field multiplication")
    base = {(t, 0) for t in range(p)}
    if corrupt:
        base.add((0, 1))
    sums = products = base
    units = base - {(0, 0)}
    su = pu = units
    for _ in range(2, 9):
        sums = {plus(x, y) for x in sums for y in base}
        products = {times(x, y) for x in products for y in base}
        require(sums == products == base and len(base) == p, "subfield closure")
        su = {plus(x, y) for x in su for y in units}
        pu = {times(x, y) for x in pu for y in units}
        require(len(su) <= p and pu == units, "unit saturation")


def tower(index, arg=None):
    # log2(log2(tower 3 x)) = 2**x. Compare before constructing the tower.
    x = 12 * index + 90 if arg is None else arg
    require(index == 5 and Q(1, index + 1) == Q(1, 6), "tower index")
    require(2**x > 1044, "tower height")
    require(x == 150, "tower argument")


def calibration(denominator=133, gap=Q(1, 100000)):
    require((1-gap)**2 / 896 > Q(1, 32)**2, "gap budget")
    worst = (Q(0), 0)
    for bits in range(128, 4097):
        b = bits - 1
        k = b//3 - b//16 - 2
        require(13*bits <= 48*k+141, "floor estimate")
        ratio = Q(bits**2) / (Q(k*b, 32)-2)
        worst = max(worst, (ratio, bits))
    require(worst == (Q(1849, 14), 129), "sharp scale")
    require(worst[0] < denominator < 150, "scale denominator")
    # The lower envelope after substituting K >= (13B-141)/48.
    # Expand in y = B-129. All three coefficients are nonnegative.
    a = Q(1849, 14*48*32)
    coeff = (a*13-1, a*(26*129-154)-258, a*((13*129-141)*128-2*48*32)-129**2)
    require(min(coeff) >= 0, "quadratic envelope")


def check_sources():
    frontier = HERE.parents[2] / "RhoFloor" / "Frontier"
    modules = sorted(frontier.glob("Track78*.lean"))
    sources = [path.read_text(encoding="utf-8") for path in modules]
    require(len(modules) == 21 and all(len(s.splitlines()) < 1500 for s in sources), "module sizes")
    statements = 0
    for doc in ("BRIEF.md", "PROOF_DRAFT.md"):
        md = (HERE / doc).read_text(encoding="utf-8")
        for block in re.findall(r"```lean\n(.*?)\n```", md, re.S):
            for sig in re.findall(r"^theorem .*?(?=\n\n|\Z)", block, re.M | re.S):
                require(any("\n" + sig + " :=" in src for src in sources), sig.splitlines()[0])
                statements += 1
    require(statements == 51, "signature count")
    print(f"Lean modules {len(modules)}, verbatim theorem excerpts {statements}")


def unused_defs(source):
    tree = ast.parse(source)
    defs = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
    todo = [node for node in tree.body if not isinstance(node, ast.FunctionDef)]
    while todo:
        for n in ast.walk(todo.pop()):
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in defs:
                todo.append(defs.pop(n.func.id))
    require(not defs, "unused functions")


def main():
    source = Path(__file__).read_text(encoding="utf-8")
    unused_defs(source)
    reject("unused functions", lambda: unused_defs(source + "\ndef orphan(): pass\n"))
    for path, expected in HASHES.items():
        require(hashlib.sha256((STAGE / path).read_bytes()).hexdigest() == expected, path)
    print("Stage 1 hashes 3/3, AST unused functions 0")
    check_sources()
    determinants()
    for n in (1, 2, 3):
        crossing(n)
    reject("gate count", lambda: crossing(2, gates=2))
    reject("crossing circuit", lambda: crossing(1, flip=True))
    print("crossing 4368 truth rows, 3 ANF degrees and MC counts, 18 ranks")
    print(check_p521(ORDER))
    reject("discriminant", lambda: check_p521(ORDER+1))
    reject("Taylor cutoff", lambda: check_p521(ORDER, cutoff=15))
    reject("class exponent", lambda: check_p521(ORDER, exponent=255))
    for p in (2, 3, 5, 7, 11, 13):
        subfield(p)
    reject("subfield closure", lambda: subfield(3, corrupt=True))
    tower(5)
    reject("tower index", lambda: tower(0))
    reject("tower argument", lambda: tower(5, arg=145))
    reject("tower height", lambda: tower(5, arg=10))
    calibration()
    reject("gap budget", lambda: calibration(gap=Q(1, 10)))
    reject("scale denominator", lambda: calibration(132))
    print("42 subfield folds, tower log comparison, 3969 scale checks and quadratic envelope")
    require(len(REJECTED) == 14, "mutation count")
    print(f"PASS {len(REJECTED)}/14 mutations rejected")


if __name__ == "__main__":
    main()
