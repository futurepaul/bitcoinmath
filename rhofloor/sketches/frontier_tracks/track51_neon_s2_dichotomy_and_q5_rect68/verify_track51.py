#!/usr/bin/env python3
"""Independent finite checks for Track 51. Uses only the Python standard library."""

from collections import Counter
from functools import cache, reduce
from hashlib import sha256
from itertools import combinations, product
from math import comb, gcd
from operator import xor
from pathlib import Path
from random import Random
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BASE = ROOT / "RhoFloor" / "Frontier" / "Track51"
SOURCES = [*sorted(BASE.glob("*.lean")), BASE.with_suffix(".lean")]
RNG = Random(510036)
PROVENANCE = {
    "SKETCH.md": "9ad64e59a22ca6b703f4fecd156a369589089fd224365880f942615f26371005",
    "WISH_PROOFS.md": "d58dcfcb7191b6117c31bd7a599e9744da6849a36107b091d305d18607839931",
    "probe_track51.py": "083a5d3acd9e80c0292407959611c5548a63c735fb0770d4816616b46bb2b6af",
}


def bits(x):
    while x:
        a = x & -x
        yield a.bit_length() - 1
        x ^= a


def rank(rows):
    pivots = {}
    for r in rows:
        while r:
            p = r.bit_length()
            if p not in pivots:
                pivots[p] = r
                break
            r ^= pivots[p]
    return len(pivots)


def parity(x):
    return x.bit_count() & 1


def anf(values):
    a = list(values)
    for i in range(len(a).bit_length() - 1):
        z = 1 << i
        for j in range(len(a)):
            if j & z:
                a[j] ^= a[j ^ z]
    return {i for i, x in enumerate(a) if x}


def degree(f):
    return max(map(int.bit_count, f), default=0)


def multiply(f, g):
    out = set()
    for x, y in product(f, g):
        out.symmetric_difference_update((x | y,))
    return out


def change(f, mask, up):
    """Exterior multiplication or contraction by a vector."""
    out = set()
    for a in f:
        for i in bits(mask & (~a if up else a)):
            out.symmetric_difference_update((a ^ (1 << i),))
    return out


def encode(sets):
    labels = {}
    return [sum(1 << labels.setdefault(v, len(labels)) for v in vs) for vs in sets]


def dimension(f, n, up=False):
    return rank(encode(change(f, 1 << i, up) for i in range(n)))


def has_blade(f, n):
    """Check all independent pairs by Gray-code traversal of the first mask."""
    labels = {}
    tab = [[0] * n for _ in range(n)]
    for m in f:
        for i, j in combinations(bits(m), 2):
            v = m ^ (1 << i) ^ (1 << j)
            z = 1 << labels.setdefault(v, len(labels))
            tab[i][j] ^= z
            tab[j][i] ^= z
    rows = [0] * n
    for k in range(1, 1 << n):
        delta = tab[(k & -k).bit_length() - 1]
        rows = list(map(xor, rows, delta))
        if rank(rows) < n - 1:
            return True
    return False


def exterior_checks():
    checked = [0] * 4
    a2_hi = [0] * 4
    for s in range(1, 5):
        for d in range(2, 7):
            n = d + s + 3
            for _ in range(36):
                wires = [{1 << i} for i in range(n)]
                orig = [{1 << i} for i in range(n)]
                masks = []
                for j in range(d + s - 1):
                    def form(pool, cap=None):
                        if cap is not None:
                            cands = [i for i, w in enumerate(pool) if degree(w) <= cap]
                        else:
                            cands = list(range(len(pool)))
                        idx = RNG.sample(cands, RNG.randint(1, min(len(cands), 4)))
                        const = {0} if RNG.getrandbits(1) else set()
                        return (reduce(xor, (wires[i] for i in idx), set()) ^ const,
                                reduce(xor, (orig[i] for i in idx), set()) ^ const)

                    if j < s - 1:
                        f, of = form(orig, cap=1)
                        g, og = form(orig, cap=max(1, d - 1))
                        # Choose a homogeneous normal on the current restriction.
                        if degree(f) > 1:
                            raise AssertionError("previous wires must first be reduced")
                        mask = sum(f - {0})
                        if not mask:
                            mask = next(1 << i for i, w in enumerate(wires[:n]) if w == {1 << i})
                        pivot = mask & -mask
                        masks.append(mask)
                        subst = {1 << i for i in bits(mask ^ pivot)}
                        wires = [w ^ {pivot} ^ subst if pivot in w else w for w in wires]
                        if pivot in f:
                            f ^= {pivot} ^ subst
                        if pivot in g:
                            g ^= {pivot} ^ subst
                    else:
                        f, of = form(orig)
                        g, og = form(orig)
                    wires.append(multiply(f, g))
                    orig.append(multiply(of, og))
                assert rank(masks) == s - 1
                if degree(orig[-1]) > d:
                    continue
                assert degree(wires[-1]) <= d
                top = {v for v in wires[-1] if v.bit_count() == d}
                if dimension(top, n) > d + 2:
                    # Search in the free coordinates only.
                    free = [i for i, w in enumerate(wires[:n]) if w == {1 << i}]
                    assert len(free) == n - s + 1
                    assert rank(encode(change(top, 1 << i, True) for i in free)) < len(free)
                    a2_hi[s - 1] += 1
                checked[s - 1] += 1
        # Deterministic qualifying A2 witness with original unrestricted degree 4 and ess_dim 7 > 4+2.
        n_det = 7 + (s - 1)
        x = [{1 << i} for i in range(n_det)]
        orig_det = list(x)
        res_det = list(x)
        det_masks = []
        for j in range(s - 1):
            u = x[7 + j]
            det_masks.append(1 << (7 + j))
            orig_det.append(multiply(u, x[0]))
            res_det[7 + j] = set()
            res_det.append(set())
        a, b, c, dv, e, fv, g = x[:7]
        z = multiply(a, b)
        w = multiply(c ^ z, dv)
        vv = multiply(e ^ w, fv)
        h_det = multiply(a ^ c ^ e ^ z ^ w, g ^ w ^ vv)
        orig_det.extend([z, w, vv, h_det])
        res_det.extend([z, w, vv, h_det])
        assert len(orig_det) - n_det == 4 + s - 1 and rank(det_masks) == s - 1
        assert degree(orig_det[-1]) == 4 and degree(res_det[-1]) == 4
        top_det = {v for v in res_det[-1] if v.bit_count() == 4}
        assert dimension(top_det, n_det) == 7 > 4 + 2
        free_det = list(range(7))
        assert rank(encode(change(top_det, 1 << i, True) for i in free_det)) < len(free_det)
        a2_hi[s - 1] += 1
        checked[s - 1] += 1
    assert min(checked) > 50 and all(c > 0 for c in a2_hi)
    direct = 0
    a1_blade_hits = 0
    for d in range(2, 7):
        n = d + 5
        for _ in range(80):
            wires = [{1 << i} for i in range(n)]
            for _ in range(d + 1):
                pair = [reduce(xor, RNG.sample(wires, RNG.randint(1, 4)), set()) for _ in range(2)]
                wires.append(multiply(*pair))
            if degree(wires[-1]) <= d:
                top = {v for v in wires[-1] if v.bit_count() == d}
                if dimension(top, n) > d + 4:
                    assert has_blade({v ^ ((1 << n) - 1) for v in top}, n)
                    a1_blade_hits += 1
                direct += 1
    # Deterministic qualifying A1 witness: 9-AND (D+1 at D=8, N=14) h8 circuit (ess_dim 13 > 12).
    xh = [{1 << i} for i in range(14)]
    ga = multiply(xh[0] ^ xh[2], xh[4] ^ xh[6])
    gb = multiply(ga ^ xh[9], xh[8])
    gt = [multiply(xh[2 * j], xh[2 * j + 1]) ^ xh[10 + j] ^ gb ^ {0} for j in range(4)]
    gp0, gp1 = multiply(gt[0], gt[1]), multiply(gt[2], gt[3])
    h8_poly = multiply(gp0, gp1)
    assert degree(h8_poly) == 8
    top_h8 = {v for v in h8_poly if v.bit_count() == 8}
    assert dimension(top_h8, 14) == 13 > 8 + 4
    assert has_blade({v ^ ((1 << 14) - 1) for v in top_h8}, 14)
    a1_blade_hits += 1
    direct += 1
    assert a1_blade_hits > 0
    print(f"A1/A2  {direct} direct tests (blade hits={a1_blade_hits}) and {checked} orig-deg<=D restriction tests (hi-ess={a2_hi}) for s=1..4")


def symp(seq, pole):
    pairs = [(1 << i) | (1 << j) for i, j in zip(seq[::2], seq[1::2])]
    return {x | y | (1 << pole) for x, y in combinations(pairs, 2)}


def sparse():
    for n in range(8, 17):
        if n % 2:
            f = symp(list(range(n - 1)), n - 1)
            assert dimension(f, n, True) == n - 1
            f ^= {31}
            count = comb(n // 2, 2) + 1
        else:
            f = symp(list(range(n - 2)), n - 1)
            f ^= symp([*range(1, n - 2), n - 1], n - 2)
            f ^= {21 | (3 << (n - 2))}
            count = 2 * comb(n // 2 - 1, 2) + 1
        top = {((1 << n) - 1) ^ m for m in f}
        assert len(f) == count and degree(top) == n - 5
        assert dimension(top, n) == n and not has_blade(f, n)
        for copies in range(1, 5):
            for c in range(1, 1 << copies):
                full = {a << (n * i) for i in bits(c) for a in top}
                i = next(bits(c))
                block = ((1 << n) - 1) << (n * i)
                assert {a >> (n * i) for a in full if not a & ~block} == top
    # A product quintic has one input per part. Two coordinates of one part kill it.
    dual = {sum(1 << (2 * i + v) for i, v in enumerate(t)) for t in product(range(2), repeat=5)}
    assert has_blade(dual, 10) and not change(change(dual, 1, False), 2, False)
    print("A4c    N=8..16, all first masks, r=1..4, all output masks and partite control")


def fields():
    def rem(x, y):
        while x.bit_length() >= y.bit_length():
            x ^= y << (x.bit_length() - y.bit_length())
        return x

    for n in range(6, 13):
        q = 1 << n
        poly = next(p for p in range(q + 1, q * 2, 2)
                    if all(rem(p, y) for y in range(3, 2 << (n // 2), 2)))

        def mul(x, y):
            z = 0
            while y:
                if y & 1:
                    z ^= x
                x <<= 1
                if x >= q:
                    x ^= poly
                y >>= 1
            return z

        sq = [mul(x, x) for x in range(q)]
        assert len(set(sq)) == q

        def power(x, k):
            while k:
                x = sq[x]
                k -= 1
            return x

        def trace(x):
            z = 0
            for _ in range(n):
                z ^= x
                x = sq[x]
            return z

        tr = [trace(x) for x in range(q)]
        assert Counter(tr) == {0: q // 2, 1: q // 2}
        seventh = [mul(mul(x, sq[x]), sq[sq[x]]) for x in range(q)]
        if not n % 2:
            sub = [x for x in range(q) if power(x, n // 2) == x]
            assert len(sub) == 1 << (n // 2) and rank(sub) == n // 2
            assert not any(tr[seventh[x]] for x in sub)
        basis = [1 << i for i in range(n)]
        for a in range(1, q):
            assert rank(sq[x] ^ mul(a, x) for x in basis) == n - 1
        # Test every nonzero binary functional on the polar pairing.
        pairs = [[mul(x, sq[y]) ^ mul(sq[x], y) for x in basis] for y in basis]
        for mask in range(1, q):
            rows = [sum(parity(mask & v) << j for j, v in enumerate(row)) for row in pairs]
            assert n - rank(rows) <= 2
        if n < 7:
            continue

        @cache
        def det(t):
            # Laplace expansion on row zero. The minor is a Frobenius square.
            return 1 if not t else reduce(xor, (
                mul(x, sq[det(t[:i] + t[i+1:])]) for i, x in enumerate(t)), 0)

        cub = anf(tr[x] for x in seventh)
        assert degree(cub) == 3
        assert {v for v in cub if v.bit_count() == 3} == {
            sum(t) for t in combinations(basis, 3) if tr[det(t)]}
        assert (3*n-1)//2 == n + 3 + (n-7)//2
        assert 2 * (n - (n-7)//2 - 1) > n + 4
        if n >= 11:
            assert gcd(31, q - 1) == 1
            # Scaling all arguments multiplies a Moore determinant by a 31st power.
            five = {sum(t) for t in combinations(basis, 5) if tr[det(t)]}
            assert not has_blade(five, n) and dimension(five, n, True) == n
            assert det((1, 2, 3, 4, 8)) == 0
        det.cache_clear()
    print("A4a/b  n=6..12, all shears and pairing kernels, even subfields, cubic n>=7, Moore-5 n=11,12")


def walls():
    for s in range(1, 4):
        n = 2 * (s + 1)
        f = {3 << (2 * i) for i in range(s + 1)}
        assert dimension(f, n) == n
        # Every s-space once, in reduced echelon form.
        for piv in combinations(range(n), s):
            free = [(j, i) for j, p in enumerate(piv) for i in range(p + 1, n) if i not in piv]
            for mask in range(1 << len(free)):
                rows = [1 << p for p in piv]
                for a in bits(mask):
                    j, i = free[a]
                    rows[j] |= 1 << i
                assert reduce(lambda h, v: change(h, v, True), rows, f)
    truth = []
    for z in range(1 << 14):
        x = [(z >> j) & 1 for j in range(14)]
        a = (x[0] ^ x[2]) & (x[4] ^ x[6])
        b = (a ^ x[9]) & x[8]
        truth.append(int(all((x[2*j] & x[2*j+1]) ^ x[10+j] ^ b for j in range(4))))
    f = anf(truth)
    top = {x for x in f if x.bit_count() == 8}
    assert degree(f) == 8 and len(top) == 13
    lean = (BASE / "RimWalls.lean").read_text()
    literal = lean.split("private def top8 : List ℕ :=")[1].split("]")[0]
    assert top == {int(x, 16) for x in re.findall("0x[0-9a-f]+", literal)}
    constraints = re.findall(r"h8_constraint (true|false) x h (0x[0-9a-f]+) \[([0-9, ]+)\]", lean)
    assert len(constraints) == 27
    for direction, mask, row in constraints:
        actual = {i for i in range(14) if int(mask, 16) in change(top, 1 << i, direction == "false")}
        assert actual == {int(i) for i in row.split(",")}
    assert dimension(top, 14) == 13 and dimension(top, 14, True) == 14
    assert not change(top, 15 << 10, False)
    assert not change(change(top, 5, True), 256, True)
    assert change(change(top, 1024, True), 2048, True)
    for n, d, s in product(range(1, 65), range(2, 32), range(1, 32)):
        assert (n > d+s+1) == (d+s <= n-2)
        assert (n-1)-(d+s-1) == n-(d+s)
    print("51A-C  all s-spaces for s=1..3, h8 truth table (ess 13, div1 0), blade and ceiling controls")


def cover_control(b, extra=None):
    size = 1 << b
    all_pts = range(size * size)

    def quad(v):
        return parity((v % size) & (v >> b))

    def polar(u, v):
        return quad(u ^ v) ^ quad(u) ^ quad(v)

    zeros = {p for p in all_pts if not quad(p)}
    assert len(zeros) == (size + 1) * size // 2
    if b == 3:
        # Enumerate direction spaces, then recover the unique coset on the quadric.
        level = {frozenset({0})}
        for _ in range(b):
            level = {w | frozenset(x ^ v for x in w)
                     for w in level for v in all_pts if v not in w
                     and not any(polar(x, v) for x in w)}
        assert len(level) == 135
        pool = [next({z ^ v for v in w} for z in sorted(zeros)
                     if all(z ^ v in zeros for v in w)) for w in level]
        pool.sort(key=sorted)

        def search(todo, count):
            if not todo:
                return []
            if count * size < len(todo):
                return None
            for a in sorted((a for a in pool if min(todo) in a), key=lambda x: -len(x & todo)):
                tail = search(todo - a, count - 1)
                if tail is not None:
                    return [a] + tail
            return None

        cover = search(zeros, 6)
        assert cover and len(cover) == 6
        if all(0 in a for a in cover):
            cover = [{v ^ (1 if not polar(v, 1) else 0) for v in a} for a in cover]
    else:
        # A separate large positive control. Recenter a linear cover at a singular point.
        def move(v):
            return v ^ (1 if not polar(v, 1) else 0)

        cover = [{move(x + size*y) for x in [0, u] for y in range(size) if not parity(u & y)}
                 for u in range(1, size)]
    if extra is not None:
        assert extra not in cover and extra <= zeros
        cover = [extra] + cover
    s = len(cover) - size // 2
    assert set.union(*cover) == zeros
    assert set.union(*cover[:-1]) != zeros
    dirs = [{x ^ min(a) for x in a} for a in cover]
    assert all(rank(w) == b and len(w) == size for w in dirs)
    freq = Counter(x for w in dirs for x in w)
    sat = {0} | {v for v in all_pts if freq[v] == s}
    assert all(u ^ v in sat and not polar(u, v) for u, v in product(sat, repeat=2))
    coset_checks = 0
    for v in all_pts:
        if any(polar(v, u) for u in sat):
            assert freq[v] <= 1
        elif v not in sat:
            for u in sat:
                assert freq[v] == freq[v ^ u]
                if u:
                    coset_checks += 1
    if extra is not None:
        assert rank(sat) == 2 and coset_checks == 36
    origin = [a for a in cover if 0 in a]
    ell = Counter(x for a in origin for x in a)
    assert origin and len(origin) < len(cover)

    def side(w):
        return rank(w & set(range(size))) & 1

    for a, w in zip(cover, dirs):
        if 0 in a:
            continue
        h = {v for v in w if not quad(v)}
        halves = [{p for p in a if polar(min(a), p) == c} for c in (0, 1)]
        assert len(h) == len(halves[0]) == len(halves[1]) == size // 2
        shifted = []
        for half in halves:
            spaces = {frozenset(v ^ (polar(v, p) * p) for v in w) for p in half}
            assert len(spaces) == 1
            u = spaces.pop()
            assert u <= zeros and rank(u) == b
            shifted.append(u)
            for j in origin:
                if j & half and side(j) == side(u):
                    assert len(j & half) >= 2
        assert shifted[0] & shifted[1] == h and side(shifted[0]) != side(shifted[1])
        assert all(not j & halves[0] or not j & halves[1] for j in origin)
        for p, q in product(*halves):
            assert polar(p, q) == quad(p ^ q) == 1 and ell[p] + ell[q] <= s
    print(f"H1/H4  b={b}, verified {len(cover)} sheets on {len(zeros)} zeros, dim V_s={rank(sat)}, coset checks={coset_checks}")


def budgets():
    trials = 0
    for k in range(2, 17):
        t = 1 << (k - 1)
        for x in range(t):
            s = x + 2
            m = 4*t*t + s
            z = 4*t*t
            assert s*(z-1) + (s+1)*z + (4*z*z - 4*z)//2 == m*(2*z-1)
            lhs = 4*m + 6*x
            assert lhs > 8*t*(x+3) + 6*t*x
            assert lhs > 5*t*(2*x+4) + 4*t*x
            assert t*(4*x+3) < m + 3*x
            assert t*(3*x+3) < m + 2*x
            trials += 1
    print(f"H2/H3  exact partition and strict margins for {trials} pairs, k=2..16")


def window():
    # First eliminate by the two different counts on the saturated subspace.
    survivors = []
    boundary = []
    for k in range(9, 18):
        q = 19-k
        for l in range(k//2 + 1):
            g = k-l
            pairs = g*(g-1) + l*(l-1)
            for d in range(4):
                if pairs + q*(k+l) + 3*k <= 179 + 2*(1 << d):
                    (boundary if k == 9 else survivors).append((k, l, d, pairs))
    assert (9, 4, 3, 32) in boundary
    assert survivors == [(10, 3, 3, 48)]
    # Cost one would give at most four hits and one triple. All other costs are even.
    assert 2*4 + 1 < 13
    for r in (1, 2, 3):
        for h in range(33):
            for t in range(min(h, 1 << r) + 1):
                if 2*h + t >= 13:
                    assert 2*h + (1 << r) >= 14
    assert 48 + 9*14 + 30 > 179 - 1 + 3*8
    # Independent small search with the two ruling classes separated.
    pre_fano = set()
    for l in range(6):
        g = 10-l
        for d in range(4):
            v = (1 << d) - 1
            for t in range(v+1):
                budget = 3 * (v-t)
                slack = 71 - max(comb(g, 2) + comb(l, 2) - t, 2*t)
                for a in range(t+1):
                    b = t-a
                    if 3*a > comb(g, 2) or 3*b > comb(l, 2) or (l <= 4 and b >= 2):
                        continue
                    options = []
                    for r in range(d+1):
                        z = 1 << r
                        if z-1 > v-t:
                            continue
                        costs = [g+(l+1)//2, l+(g+1)//2]
                        for x, y in product(range(a+1), range(b+1)):
                            if x+y <= z:
                                for u, w in [(g, 2*l), (2*g, l)]:
                                    costs.append(max(x, (u-x+1)//2) +
                                                 max(y, (w-y+1)//2, 3 if l == 2 else 0))
                        options.append((z-1, min(costs)))
                    best = {0: 0}
                    for _ in range(9):
                        new = {}
                        for used, score in best.items():
                            for z, cost in options:
                                if used + z <= budget:
                                    new[used+z] = min(new.get(used+z, 999), score+cost)
                        best = new
                    if min(best.values()) <= slack:
                        pre_fano.add((g, d, a, b))
    assert pre_fano == {(6, 3, 4, 0), (6, 3, 3, 1), (7, 3, 6, 1), (7, 3, 7, 0)}
    planes = {frozenset((a, b, a ^ b)) for a, b in combinations(range(1, 8), 2)}
    assert len(planes) == 7
    for g, d, a, b in pre_fano:
        if a == 7:
            # Every nonzero saturated point is a majority triple, using all
            # same-ruling pairs in that class. At most one such point lies on
            # each remaining sheet. All other majority hits must be distinct.
            assert g*(g-1) == 6*a and a == (1 << d) - 1
            direction_slack = 3 * ((1 << d)-1-a)
            assert direction_slack == 0
            majority_hits = min(q + max(0, g-3*q) for q in range(2))
            minority_hits = 10-g
            allowance = 71 - max(comb(g, 2) + comb(10-g, 2) - a, 2*a)
            assert (majority_hits, minority_hits, allowance) == (5, 3, 54)
            assert 9 * (majority_hits + minority_hits) > allowance
            continue
        limit = max(sum(p <= set(s) for p in planes) for s in combinations(range(1, 8), a))
        assert 3*a > g + 2*limit
    print("H5     k_lin=10..17 closed, four Fano cases checked, k_lin=9 survives the first bound")


def mm(a, b, mod):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) % mod for col in cols] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def block(u, v, mod):
    n = len(u)
    i = eye(n)
    vu = mm(v, u, mod)
    return [a+b for a, b in zip(u, i)] + [
        [(x-y) % mod for x, y in zip(a, b)] + [(-x) % mod for x in row]
        for a, b, row in zip(i, vu, v)]


def matrices():
    for p in (2, 3, 4, 5, 8, 9, 11):
        for n in range(1, 7):
            for _ in range(12):
                u, v = [[[RNG.randrange(p) for _ in range(n)] for _ in range(n)] for _ in range(2)]
                a, b = block(u, v, p), block(v, u, p)
                assert mm(a, b, p) == mm(b, a, p) == eye(2*n)
                assert [r[:n] for r in a[:n]] == u and [r[:n] for r in b[:n]] == v
                bad = [row[:] for row in a]
                bad[-1][0] ^= 1
                assert mm(bad, b, p) != eye(2*n)
    for p in (2, 3, 5):
        for c in product(range(p), repeat=4):
            u = [[0, 0], [0, 0]]
            v = [[c[0], c[2]], [c[1], c[3]]]
            a, b = block(u, v, p), block(v, u, p)
            assert tuple((b[j][i] + (a[j][i] if i == j == 0 else 0)) % p
                         for i, j in product(range(2), repeat=2)) == c
        for r in range(5):
            diag = [[int(i == j < r) for j in range(4)] for i in range(4)]
            shift = [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, int(r >= 3), 0], [0, 1, 0, int(r == 4)]]
            for a in [shift, [[(x-y) % p for x, y in zip(d, s)] for d, s in zip(diag, shift)]]:
                assert len({tuple(r[0] for r in mm(a, [[x] for x in v], p))
                            for v in product(range(p), repeat=4)}) == p**4
    invertible = {x for x in range(65536) if rank((x >> (4*i)) & 15 for i in range(4)) == 4}
    assert len(invertible) == 20160
    pending = set(range(65536))
    for x in sorted(invertible):
        pending = {y for y in pending if x ^ y not in invertible}
        if not pending:
            break
    assert not pending
    for a in sorted(invertible)[::101]:
        rows = [(a >> (4*i)) & 15 for i in range(4)]
        inv = {sum(parity(r & x) << i for i, r in enumerate(rows)): x for x in range(16)}
        for x in range(16):
            out = [(parity(rows[0] & x) if i == j == 0 else 0) ^
                   (inv[1 << i] if x & (1 << j) else 0)
                   for i, j in product(range(2), repeat=2)]
            assert rank(out + [1, inv[1], inv[2]]) <= 3
    # Exhaust the m=3 square obstruction and realize the same equations at (6,8).
    for a, b, c in product(range(8), repeat=3):
        if b & 3 != 1 or not c & 2:
            continue
        cols = {v: (parity(a & v), parity(b & v), parity(c & v)) for v in range(8)}
        assert (1, 0, 0) not in cols.values() or all(cols[v] != (0, 0, 0) for v in range(4, 8))
    rows = eye(8)
    x = rows[3:7] + rows[:2]
    y = rows[3:7] + [rows[2], [0]*8]
    assert (x[4][0], x[4][1], x[5][1], y[4][2]) == (1, 0, 1, 1)
    assert mm(x, list(zip(*y)), 2) == [[int(i == j < 4) for j in range(6)] for i in range(6)]
    print("B1/B2  504 inverse pairs, both pencil orientations, all binary 4x4 shifts, square and (6,8) controls")


DECL = re.compile(r"^(?:@\[[^]]+\] )?(private )?(def|lemma|theorem|structure|abbrev) ([\w'.]+)")
ANCHOR = re.compile(r"([\w]+\.lean):(\d+) ([\w'.]+)")
PREFIX = "RhoFloor.Frontier.Track51."


def declarations(path):
    namespace = ""
    for i, line in enumerate(path.read_text().splitlines(), 1):
        if line.startswith("namespace ") and "." not in line:
            namespace = line.split()[1] + "."
        elif line.startswith("end "):
            namespace = ""
        if m := DECL.match(line):
            private, kind, name = m.groups()
            yield (path.name, i, namespace + name), kind, bool(private)


def audit():
    assert len(SOURCES) == 7
    for file, digest in PROVENANCE.items():
        assert sha256((HERE / file).read_bytes()).hexdigest() == digest
    banned = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by", "extern ",
              "maxheartbeats", "maxrecdepth", "linter.")
    status = (HERE / "TRACK51_LEAN_STATUS.md").read_text()
    public, all_names, theorems = set(), set(), set()
    for p in SOURCES:
        s = p.read_text()
        assert not any(word in s.lower() for word in banned), p
        size = len(s.splitlines())
        assert size < 4000 and s.endswith("\n") and not re.search(r"[ \t]+$", s, re.M)
        assert f"| {p.name} | {size} |" in status
        assert sha256(p.read_bytes()).hexdigest() in status
        for key, kind, hidden in declarations(p):
            all_names.add(key)
            if not hidden:
                public.add(key)
                if kind == "theorem":
                    theorems.add(key[2])
    for p in [*SOURCES, *HERE.rglob("*")]:
        if p.is_file() and p.suffix in {".lean", ".md", ".py"}:
            assert "file:" + "//" not in p.read_text().lower(), p
    master = BASE.with_suffix(".lean").read_text()
    expected = theorems - {"track51_master_capstone", "restrict_spare_gates", "prefix_lower_bound",
                           "moorePair_kernel_le_two", "cubic_mc_lower"}
    assert len(expected) == 32 and set(re.findall(r"@(\w+)", master)) == expected
    total = 0
    for doc in ("BRIEF.md", "PROOF_DRAFT.md", "TRACK51_LEAN_STATUS.md"):
        text = (HERE / doc).read_text()
        matches = ANCHOR.findall(text)
        assert len(matches) == len(re.findall(r"\w+\.lean:\d+", text)) and matches
        refs = {(p, int(i), nm) for p, i, nm in matches}
        assert refs <= all_names, (doc, refs - all_names)
        if doc == "TRACK51_LEAN_STATUS.md":
            assert refs == public
        if doc == "BRIEF.md":
            assert expected <= {nm for _, _, nm in refs}
        total += len(matches)
    transcript = status.split("<!-- dependencies -->")[1].split("<!-- end dependencies -->")[0]
    records = re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])",
                         transcript)
    assert len(records) == len(set(n for n, _ in records)) == 307
    assert "warning:" not in transcript and "error:" not in transcript
    assert {PREFIX + nm for _, _, nm in public} <= {n for n, _ in records}
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert Counter(len(raw.replace(",", " ").split()) for _, raw in records) == {
        0: 54, 1: 3, 2: 13, 3: 237}
    for name, raw in records:
        deps = set(raw.replace(",", " ").split())
        assert deps <= allowed, name
        if name.removeprefix(PREFIX) in expected | {"track51_master_capstone"}:
            assert deps == allowed, name
    print(f"Audit  {len(SOURCES)} Lean files, {len(public)} public source declarations, "
          f"{len(records)} names, 32 conjuncts, {total} exact anchors")
    print("Audit  three pristine Stage 1 digests, zero forbidden matches or local URLs")


def main():
    if not __debug__:
        sys.exit("Run without optimization so all checks are active.")
    exterior_checks()
    fields()
    sparse()
    walls()
    matrices()
    cover_control(3)
    cover_control(3, {0, 1, 16, 17, 32, 33, 48, 49})
    cover_control(5)
    budgets()
    window()
    audit()
    print("Track 51 verification passed.")


if __name__ == "__main__":
    main()
