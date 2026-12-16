#!/usr/bin/env python3
"""Finite falsification checks for Seam 22C. Standard library, no files written."""

import itertools as it
import math
import os
import random
import resource
from fractions import Fraction as F


RNG = random.Random(220326)
BITS = (0, 1)


def parity(x):
    return x.bit_count() & 1


def close(x, y):
    assert math.isclose(x, y, rel_tol=2e-10, abs_tol=2e-10), (x, y)


def dot(x, y):
    return sum(u * v for u, v in zip(x, y, strict=True))


def matvec(rows, x):
    return sum(parity(row & x) << i for i, row in enumerate(rows))


def transpose(rows, n):
    return [sum(((row >> i) & 1) << j for j, row in enumerate(rows)) for i in range(n)]


def gf_mul(a, b, poly):
    """Binary polynomial residue arithmetic, including the monic bit in poly."""
    z = 0
    flag = 1 << (poly.bit_length() - 1)
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
        if a & flag:
            a ^= poly
    return z


def plane():
    # Points and lines of PG(2,3). Two copies make groups of four possible.
    points = [p for p in it.product(range(3), repeat=3) if next((x for x in p if x), 0) == 1]
    assert len(points) == 13
    rows = [{j for j, y in enumerate(points) if dot(x, y) % 3 == 0} for x in points]
    assert all(len(row) == 4 for row in rows)
    assert all(len(x & y) == 1 for x, y in it.combinations(rows, 2))
    edges = [(off+i, off+13+j) for off in (0, 26) for i, row in enumerate(rows)
             for j in sorted(row)]
    assert all(sum(v in e for e in edges) == 4 for v in range(52))
    # Bipartite, no C4, one six-cycle from three noncollinear points.
    assert any(not (a & b & c) for a, b, c in it.combinations(rows, 3))
    return edges


def norm(x, a):
    return sum(abs(z)**a for z in x)**(1/a)


def norm_diff(x, y, a):
    return sum(abs(v-u)**a for u, v in zip(x, y, strict=True))**(1/a)


def split_columns(n, mode):
    if mode == "diffuse":
        return [[F(2, n)] * n for _ in range(n//2)]
    weights = {"whole": [F(1)], "overlap": [F(2, 3), F(1, 3)],
               "truncated": [F(3, 5), F(1, 4), F(3, 20)]}[mode]
    cols = [[F(0)] * n for _ in range(n//2)]
    for w in weights:
        perm = RNG.sample(range(n), n)
        for i, v in enumerate(perm):
            cols[i//2][v] += w
    assert all(sum(row) == 1 for row in zip(*cols))
    assert all(sum(col) == 2 for col in cols)
    return cols


def fractional():
    edges = plane()
    n = 52
    # Forest counts on every nonempty subset of a lane of size at most five.
    masks = [(1 << u) | (1 << v) for u, v in edges if u < 26]
    thin = 0
    for size in range(1, 6):
        for sub in it.combinations(range(26), size):
            s = sum(1 << i for i in sub)
            assert sum(s & e == e for e in masks) < size
            thin += 1
    total = 0
    for mode in ("whole", "overlap", "truncated", "diffuse"):
        data = [split_columns(n, mode) for _ in range(7)]
        for p in (1.25, 1.5, 2, 3, 4, 8):
            r = p / (p - 1)
            a = max(r, 2)
            b = a / (a-1)
            c = 4*(b-1)/b**2 * (1-2/4)**2/2
            M = 2 if mode == "whole" else 4
            pull = [[0.0]*n for _ in range(n)]
            eta = F()
            for cols in data:
                for col in cols:
                    t = sorted(col, reverse=True)[M]
                    u = [float(max(0, x-t)) for x in col]
                    assert sum(x > 0 for x in u) <= M
                    eta += sum(max(0, x-t) for x in col) / (len(data)*n)
                    if not any(u):
                        continue
                    den = norm(u, b)
                    f = [(x/den)**(b-1) for x in u]
                    close(norm(f, a), 1)
                    pairing = sum(float(col[i]-col[j])*(f[i]-f[j]) for i, j in edges) / 4
                    assert pairing + 1e-12 >= c * den
                    assert den + 1e-12 >= sum(u) * M**(-1/a)
                    for i, x in enumerate(col):
                        if x:
                            for j, y in enumerate(f):
                                pull[i][j] += float(x)*y / len(data)
            val = sum(norm_diff(pull[i], pull[j], a)**r for i, j in edges) / len(edges)
            bound = (c*float(eta)*M**(-1/a))**r * 2**(r/a)
            assert val + 1e-10 >= bound
            if mode == "whole":
                assert val + 1e-10 >= (1-1/2)**r * (2/M)**(r/a)
            if mode == "diffuse":
                assert eta == val == 0
                scalar = [RNG.randrange(-10, 11) for _ in data[0]]
                assert len({dot(row, scalar) for row in zip(*data[0])}) == 1
            else:
                assert eta > 0
            total += 1
    # Conditional block averages. The mean projection is scalar on mean-zero vectors.
    moments = 0
    for n, L in ((6, 2), (8, 4), (10, 5), (12, 3)):
        groups = list(it.combinations(range(n), L))
        for _ in range(18):
            y = [RNG.randrange(-8, 9) for i in range(n)]
            y = [n*v-sum(y) for v in y]
            sums = [sum(y[i] for i in g) for g in groups]
            lhs = F(dot(sums, sums), len(groups)*L*L)
            assert lhs == F(n-L, L*(n-1))*F(dot(y, y), n)
            # Uniform without replacement versus iid, by convolution.
            counts = {0: 1}
            for _ in range(L):
                acc = {}
                for u, count in counts.items():
                    for v in y:
                        acc[u+v] = acc.get(u+v, 0) + count
                counts = acc
            for p in (1.25, 2, 3, 4):
                actual = sum(abs(x)**p for x in sums) / len(groups)
                iid = sum(abs(x)**p*count for x, count in counts.items()) / n**L
                assert actual <= iid + 1e-8
                moments += 1
    # On the 52-vertex plane, uniform L=26 groups split to s=13 sites.
    # Complete child (independent uniform endpoint law), E2 <= 4 Var on input.
    theta = 2 * F(52-26, 26*(52-1))
    assert 2*theta < F(1, 4)
    # Incidences alone can all be colocated, losing a genuine equality.
    homes = {edge: i//4 for i, edge in enumerate(edges)}
    load = [F() for _ in range(26)]
    for e in edges:
        for _ in e:
            load[homes[e]] += F(1, 4)
    assert set(load) == {2}
    assert any(len({homes[e] for e in edges if v in e}) > 1 for v in range(52))
    print(f"fractional: {thin} thin sets, {total} pullbacks, {moments} sampling tests, "
          f"split theta <= {theta}, diffuse theta = 0")


def holder_and_tails():
    rng = RNG
    comparisons = caps = adversaries = 0
    for p in (1.2, 1.5, 2, 2.5, 3, 4, 6):
        r = p/(p-1)
        for _ in range(160):
            mass = [rng.randint(1, 17) for _ in range(7)]
            mass = [x/sum(mass) for x in mass]
            pi = [rng.randint(1, 20) for _ in range(7)]
            pi = [x/sum(pi) for x in pi]
            dist = [rng.randint(1, 10)/5 for _ in pi]
            scale = dot(mass, [x**r for x in dist])**(1/r)
            wid = [m*(x/scale)**(r-1) for m, x in zip(mass, dist)]
            close(sum(x**p/m**(p-1) for x, m in zip(wid, mass)), 1)
            close(dot(wid, dist), scale)
            cost = sum(t*(0.25/m)**(p-1) for t, m in zip(pi, mass))
            random_deltas = [rng.randrange(-12, 13) for _ in pi]
            for tight, delta in enumerate((random_deltas, [m**(1-p) for m in mass])):
                lhs = 0.25*abs(dot(pi, delta))**r
                rhs = cost**(1/(p-1))*sum(t*m*abs(x)**r for t, m, x in zip(pi, mass, delta))
                assert lhs <= rhs*(1+1e-10)
                if tight:
                    close(lhs, rhs)
                comparisons += 1
        for degree in (1.5, r, r+1):
            for ell in (3, 6, 9, 12):
                kappa, q = 2**degree, 2**ell
                R = kappa**(p-1) / 2**p
                series = sum(R**i for i in range(ell+1))
                G = (q**p * series)**(1/(p-1))
                close(sum(q**p*R**i/G**(p-1) for i in range(ell+1)), 1)
                if abs(degree-r) < 1e-8:
                    close(G, q**r * (ell+1)**(1/(p-1)))
                for i in range(ell+1):
                    f = q * (kappa/2)**i
                    close(f**p / kappa**i, q**p * R**i)
                close(f, q**degree)
                caps += 1
    for kappa, shrink in ((4, 2), (8, 2), (8, 4)):
        for ell in range(4, 16):
            q = shrink**ell
            G = q * (kappa//shrink)**(ell//2)
            i = ell//2+1
            f = q * (kappa//shrink)**i
            assert F(f-G, kappa**i) >= F(shrink**(ell-i), 2)
            adversaries += 1
    # A concrete subcritical layer envelope: B=q, kappa=8, shrink=4, C=4.
    # R=1/2 and delta=1/2. G=q^(5/3) clears it at cost <= 2, below q^2.
    for ell in range(3, 37, 3):
        q = 4**ell
        G = 4**(ell*5//3)
        tail = sum(F(q*q, G*2**i) for i in range(ell+1) if q*4**i > G)
        assert tail <= 2 and G < q*q
    print(f"powers: {comparisons} Holder, {caps} caps, {adversaries} excess loads, "
          "12 subcritical truncations")


def tree_parity():
    # Three nodes with edge bits x and y and a private bit at every node.
    # Expose any subset of nodes, counting the overlap of two exposures only once.
    bags = ((0, 2), (0, 1, 3), (1, 4))
    variables = set(range(5))
    checks = wrong = 0
    for _ in range(128):
        tables = [dict.fromkeys(it.product(BITS, repeat=len(bag))) for bag in bags]
        for tab in tables:
            for key in tab:
                tab[key] = RNG.randrange(2)

        def evaluate(node, work):
            return tables[node][tuple(work[i] for i in bags[node])]

        exact = sum(math.prod(evaluate(node, work) for node in range(3))
                    for work in it.product(BITS, repeat=5)) % 2
        naive = math.prod(sum(tab.values()) for tab in tables) % 2
        wrong += naive != exact
        for mask in range(8):
            public = set().union(*(bags[k] for k in range(3) if mask >> k & 1))
            assert public <= variables
            ans = 0
            for bits in it.product(BITS, repeat=len(public)):
                fixed = dict(zip(sorted(public), bits))
                subtotal = 0
                free = [i for i in bags[1] if i not in public]
                for central in it.product(BITS, repeat=len(free)):
                    work = fixed | dict(zip(free, central))
                    value = evaluate(1, work)
                    for leaf, private in ((0, 2), (2, 4)):
                        if private in fixed:
                            value *= evaluate(leaf, work)
                        else:
                            value *= sum(evaluate(leaf, work | {private: b}) for b in BITS)
                    subtotal += value
                ans += subtotal
            assert ans % 2 == exact
            checks += 1
    assert wrong > 0
    print(f"tree: {checks} conditioned sums, {wrong} invalid independent products")


def orientations():
    # Every cut below is of the half-indices. Enumerate every orientation of K4,4.
    edges = list(it.product(range(4), range(4, 8)))
    partitions = [(tuple(p), tuple(i for i in range(8) if i not in p))
                  for p in it.combinations(range(8), 4) if 0 in p]
    masks = []
    for left, right in partitions:
        forward = sum(1 << k for k, (u, v) in enumerate(edges) if u in left and v in right)
        backward = sum(1 << k for k, (u, v) in enumerate(edges) if v in left and u in right)
        h = (forward | backward).bit_count()
        assert h >= 8
        masks.append((forward, backward, h))
    totals = [0]*len(masks)
    best = 0
    # Include many distinct balanced partitions. Check if the full family has a common cut.
    for x in range(1 << len(edges)):
        lo = 100
        for i, (f, b, h) in enumerate(masks):
            delta = abs(2*((x & f).bit_count() + (~x & b).bit_count())-h)
            totals[i] += delta
            lo = min(lo, delta)
        best = max(best, lo)
    for val, (_, _, h) in zip(totals, masks):
        assert 3*val**2 >= h * (1 << 32)
    assert best > 0
    # Direct matrix-unit check for bundles on a small cycle, including orientation flips.
    cycle = [(0, 1), (1, 2), (2, 3), (3, 0)]
    for flip in range(16):
        left, right = [], []
        for i, e in enumerate(cycle):
            a, b = e[::(-1 if flip >> i & 1 else 1)]
            left.append((a, i))
            right.append((b, i))
        def coord(z, order):
            return sum(((z >> (2*i)) & 3) << (2*j) for j, (_, i) in enumerate(sorted(order)))
        pairs = {(coord(z, left), coord(z, right)) for z in range(256)}
        assert len({x for x, y in pairs}) == len({y for x, y in pairs}) == 256
        for S in ((0, 1), (0, 2), (0,)):
            counts = [sum(2 for v, _ in side if v in S) for side in (left, right)]
            log_bound = min(counts) + min(8-u for u in counts)
            assert log_bound == 8-abs(counts[0]-counts[1])
    print(f"rank: 65,536 orientations x {len(masks)} partitions, max-min |imbalance|={best}, "
          "16 rank-256 bundle permutations")


class Network:
    """Explicit wire contraction. Each internal name appears exactly twice."""

    def __init__(self):
        self.parts = []
        self.wire_count = 0

    def add(self, legs, fn):
        assert len(set(legs)) == len(legs) <= 3
        self.parts.append((tuple(legs), {x: fn(*x) for x in it.product(BITS, repeat=len(legs))}))

    def gate(self, x, y, z, fn):
        self.add((x, y, z), lambda a, b, c: int(c == fn(a, b)))

    def split(self, name, left, right):
        self.add((name, left, right), lambda a, b, c: int(a == b == c))

    def run(self, ext, mod=False):
        uses = [wire for legs, _ in self.parts for wire in legs]
        self.wire_count = len(set(uses))
        assert all(uses.count(v) == (1 if v in ext else 2) for v in set(uses))
        assert set(ext) <= set(uses)
        tensors = list(self.parts)
        while len(tensors) > 1:
            def price(pair):
                a, b = (set(tensors[i][0]) for i in pair)
                return (not bool(a & b), len(a ^ b), len(a | b))
            i, j = min(it.combinations(range(len(tensors)), 2), key=price)
            b, tb = tensors.pop(j)
            a, ta = tensors.pop(i)
            output = tuple(sorted(set(a) ^ set(b)))
            common = tuple(sorted(set(a) & set(b)))
            result = {}
            for x in it.product(BITS, repeat=len(output)):
                d = dict(zip(output, x))
                value = 0
                for y in it.product(BITS, repeat=len(common)):
                    d.update(zip(common, y))
                    value += ta[tuple(d[v] for v in a)] * tb[tuple(d[v] for v in b)]
                result[x] = value % 2 if mod else value
            tensors.append((output, result))
        legs, res = tensors[0]
        assert set(legs) == set(ext)
        return {tuple(x[legs.index(v)] for v in ext): a for x, a in res.items()}

    def volume(self):
        return self.wire_count + len(self.parts)


def intersection_net(mode):
    g = Network()
    for i in range(2):
        end = "u"+str(i)
        g.gate("x"+str(i), "y"+str(i), end, lambda a, b: a & b)
    if mode == "disjoint":
        g.add(("u0", "u1"), lambda a, b: (1-a)*(1-b))
    elif mode == "signed":
        # 1 - (1-a)(1-b), as a controlled product.
        g.add(("r",), lambda r: (-1)**r)
        g.split("r", "r0", "r1")
        for i in range(2):
            g.add(("r"+str(i), "u"+str(i)), lambda r, a: 1-r*a)
    else:
        for i in range(2):
            g.split("u"+str(i), "p"+str(i), "v"+str(i))
            g.add(("p"+str(i), "choose"+str(i)), lambda v, t, i=i: int(t != i or v))
        g.add(("choose0", "choose1"), lambda a, b: int(a == b))
        g.add(("v0", "v1"), lambda a, b: F(1, 2) if mode == "weighted" and a*b else 1)
    return g


def tensor_checks():
    ext = ["x0", "x1", "y0", "y1"]
    sizes = {}
    for mode in ("count", "weighted", "signed", "disjoint"):
        net = intersection_net(mode)
        vals = net.run(ext)
        for (a, b, c, d), z in vals.items():
            hits = a*c + b*d
            expected = {"count": hits, "weighted": int(hits > 0), "signed": int(hits > 0),
                        "disjoint": int(hits == 0)}
            assert z == expected[mode]
        sizes[mode] = net.volume()
        if mode == "signed":
            assert net.run(ext, mod=True) == vals
        if mode == "count":
            assert net.run(ext, mod=True)[(1, 1, 1, 1)] == 0
        if mode == "weighted":
            assert all(value >= 0 for _, table in net.parts for value in table.values())
    # Two hash counts a+b and a on an input with witnesses a and b, plus b.
    # OR of three branches with explicit pins on each inactive free selector.
    g = Network()
    g.add(("outer",), lambda r: (-1)**r)
    g.split("outer", "r0", "tail")
    g.split("tail", "r1", "r2")
    for i in range(3):
        g.add(("r"+str(i), "s"+str(i)), lambda r, s: (-1)**s * int(s <= r))
    g.split("a", "za", "a1")
    g.split("b", "zb", "b2")
    g.split("s0branch", "sa", "sb")
    g.split("t", "ta", "tb")
    g.add(("s0pin", "t"), lambda s, t: int(s or not t))
    # Split the s0 branch once more so its pin and both factors see the same bit.
    g.split("s0", "s0branch", "s0pin")
    g.add(("sa", "ta", "za"), lambda s, t, a: int(not s or t or a))
    g.add(("sb", "tb", "zb"), lambda s, t, b: int(not s or not t or b))
    g.add(("s1", "a1"), lambda s, a: int(not s or a))
    g.add(("s2", "b2"), lambda s, b: int(not s or b))
    for mod in (False, True):
        assert g.run(("a", "b"), mod) == {(a, b): a | b for a, b in it.product(BITS, repeat=2)}
    print(f"trivalent: 16 exterior assignments each, volumes {sizes}, "
          f"signed isolation volume {g.volume()}")


def code_for(j):
    # Tiny systematic subcase of the sparse constraint construction.
    rows = [1 << i for i in range(j)]
    while True:
        P = [RNG.randrange(1, 1 << j) for _ in range(j)]
        C = rows + P
        distance = min(matvec(C, x).bit_count() for x in range(1, 1 << j))
        if distance >= max(1, (2*j+3)//4):
            break
    A = rows + [(1 << (j+i)) | r for i, r in enumerate(P)]
    T = transpose(A, 2*j)
    # This lower unitriangular system is its own inverse.
    all_z = range(1 << (2*j))
    assert len({matvec(A, z) for z in all_z}) == 1 << (2*j)
    assert all(matvec(A, matvec(C, x)) == x for x in range(1 << j))
    Ct = transpose(C, j)
    for z in all_z:
        y = matvec(T, z)
        assert matvec(T, y) == z
        assert y % (1 << j) == matvec(Ct, z)
    return C


def isolation():
    codes = {j: code_for(j) for j in range(1, 6)}
    m = 3
    a = 24
    delta = F(1, 4)
    assert (1-delta)**(a//4) <= F(1, 2)
    C = codes[m]
    masks = []
    checks = 0
    reps = 16 * 9
    for k in range(2, m+3):
        out = codes[k]
        Ct = transpose(out, k)
        weights = [matvec(out, u).bit_count() for u in range(1 << k)]
        for diff in range(1, 1 << m):
            h = matvec(C, diff).bit_count()
            bias = (1-F(h, len(C)))**a
            prob = sum(bias**w for w in weights) / (1 << k)
            assert prob <= F(2, 1 << k)
            # Direct distribution of the independent preliminary coordinates.
            num = sum((1-bias)**z.bit_count() * (1+bias)**(len(out)-z.bit_count())
                      for z in range(1 << len(out)) if matvec(Ct, z) == 0)
            assert num / (1 << len(out)) == prob
            checks += 1
        for _ in range(reps):
            sample_rows = []
            for _ in out:
                col = 0
                for _ in range(a):
                    col ^= (C + [0]*len(C))[RNG.randrange(2*len(C))]
                sample_rows.append(col)
            offset = RNG.randrange(1 << k)
            mask = sum(1 << y for y in range(8) if matvec(Ct, matvec(sample_rows, y)) == offset)
            masks.append(mask)
    for S in range(256):
        counts = [(S & mask).bit_count() for mask in masks]
        assert (1 in counts) == bool(S)
        assert 1-math.prod(1-c for c in counts) == bool(S)
    # The characteristic-two test uses a multilinear fingerprint over GF(8).
    nonzero = [0]*256
    mask_hits = [0]*256
    fingerprint_tests = []
    powers = [1]
    for _ in range(6):
        powers.append(gf_mul(powers[-1], 2, 0b1011))
    assert set(powers) == set(range(1, 8)) and gf_mul(powers[-1], 2, 0b1011) == 1
    logs = {v: a for a, v in enumerate(powers)}
    for z in it.product(range(8), repeat=3):
        monomials = [1]
        for t in z:
            monomials += [gf_mul(y, t, 0b1011) for y in monomials]
        for witness, expected in enumerate(monomials):
            selected = [x for i, x in enumerate(z) if witness >> i & 1]
            idx = sum(logs[x] for x in selected if x) % 7
            assert (0 if 0 in selected else powers[idx]) == expected
        values = [0]
        for v in monomials:
            values += [y ^ v for y in values]
        for S, value in enumerate(values):
            nonzero[S] += int(bool(value))
        for u in range(8):
            mask = sum(parity(u & v) << i for i, v in enumerate(monomials))
            fingerprint_tests.append(mask)
            for S in range(256):
                hit = parity(mask & S)
                assert hit == parity(u & values[S])
                mask_hits[S] += hit
    assert nonzero[0] == mask_hits[0] == 0
    assert min(nonzero[1:]) >= 512*(1-3/8)
    assert all(4*v == h for v, h in zip(nonzero, mask_hits))
    sample = RNG.choices(fingerprint_tests, k=4*9)
    for S in range(256):
        prod = math.prod(1-parity(S & test) for test in sample)
        assert 1-prod == bool(S)
    print(f"isolation: {checks} exact collision laws, {len(masks)} fixed masks, "
          f"256 subsets x {len(fingerprint_tests)} fingerprints, min nonzero {min(nonzero[1:])}/512")


def positive_paths():
    # Rounding is applied to sums of signed logs. Huge reciprocal logs cancel exactly.
    for h in range(1, 17):
        L = 10**(100+h)
        exponent_pairs = [(L, -L-i) for i in range(1, h+1)] + [(L, -L-h)]
        assert sum(F(2)**(a+b) for a, b in exponent_pairs) == 1
        assert all(0 <= -(a+b) < h+13 for a, b in exponent_pairs)
        rounded = [F(2)**(a+b) for a, b in exponent_pairs]
        assert sum(rounded) == 1
    # k-wise sample polynomial on 4 tickets, all 2-wise evaluations independent.
    table = [[gf_mul(a, i, 0b111) ^ b for i in range(4)]
             for a, b in it.product(range(4), repeat=2)]
    for i, j in it.combinations(range(4), 2):
        assert len({(row[i], row[j]) for row in table}) == 16
    for mask in range(16):
        xs = [sum(x == 0 for i, x in enumerate(row) if mask >> i & 1) for row in table]
        k = mask.bit_count()
        assert F(sum(x*(x-1) for x in xs), len(xs)) == F(k*(k-1), 16)
    # Positive paths supported on one affirmative hit, with possible one negative.
    # Exhaustively stress partial weights 0,1/2,1 on every ordered two-cell transcript.
    n = 3
    rules = [(i, j) for i in range(n) for j in range(n) if i != j]
    tested = 0
    for weights in it.product((0, 1, 2), repeat=len(rules)):
        def total(S):
            return sum(w for w, (i, j) in zip(weights, rules) if i in S and j not in S)
        for x in range(n):
            for y in range(x+1, n):
                on_x = sum(w for w, (i, j) in zip(weights, rules) if i == x and j != y)
                on_y = sum(w for w, (i, j) in zip(weights, rules) if i == y and j != x)
                assert on_x + on_y == total({x, y})
                if total({x}) == total({y}) == 2 and on_x == on_y == 2:
                    assert total({x, y}) != 2
                tested += 1
    # Petal recombination: each chosen witness survives iff the new set keeps it.
    pairs = 0
    for t in range(2, 7):
        both = sum(0 in S and t in S for S in it.combinations(range(2*t), t))
        assert F(both, math.comb(2*t, t)) == F(t*(t-1), 2*t*(2*t-1)) >= F(1, 6)
        pairs += math.comb(2*t, t)
    print(f"positive paths: 16 extreme log scales, 16 factorial moments, "
          f"{tested} recombination checks, {pairs} petal subsets")


LEFT = [9, 12, 1, 8, 3, 5, 10]
RIGHT = [9, 1, 10, 5, 8, 3, 12]
DECODE = [1+8+16+64, 4+16, 2+8, 1+2+4+32]


def tensor_coords(x, level, first=True):
    """Order matrix entries by interleaved row/column bits, or undo this."""
    q = 1 << level
    y = 0
    for row, col in it.product(range(q), repeat=2):
        pos = sum((((row >> i & 1) << 1) | (col >> i & 1)) << (2*i)
                  for i in range(level))
        src, dst = row*q + col, pos
        if not first:
            src, dst = dst, src
        y |= ((x >> src) & 1) << dst
    return y


def kron_action(x, rows, src, level, reverse=False):
    # Each stage explicitly gathers and scatters fibers, tracking actual counts.
    dst = len(rows)
    dims = [src] * level
    counts = []
    for axis in (reversed(range(level)) if reverse else range(level)):
        stride = math.prod(dims[:axis])
        outer = math.prod(dims[axis+1:])
        counts.append(stride*outer)
        y = 0
        for lo, hi in it.product(range(stride), range(outer)):
            vec = sum(((x >> (lo+(hi*src+j)*stride)) & 1) << j for j in range(src))
            out = matvec(rows, vec)
            y |= sum(((out >> j) & 1) << (lo+(hi*dst+j)*stride) for j in range(dst))
        dims[axis] = dst
        x = y
    return x, counts


def schoolbook(x, y, q):
    return sum((sum((x >> (i*q+k) & 1)*(y >> (k*q+j) & 1)
                    for k in range(q)) % 2) << (i*q+j)
               for i, j in it.product(range(q), repeat=2))


def bill(factors):
    ratio = F(1)
    cost = F(0)
    for d, rank, work in factors:
        cost += ratio * F(work, d)
        ratio *= F(rank, d)
    return cost + ratio


def sparse_bills():
    assert all(row.bit_count() >= 2 for row in transpose(RIGHT, 4) + DECODE)
    assert all(matvec(DECODE, matvec(LEFT, x) & matvec(RIGHT, y)) == schoolbook(x, y, 2)
               for x, y in it.product(range(16), repeat=2))
    cost = sum(x.bit_count() for x in RIGHT + DECODE)
    assert cost == 24
    cases = 0
    for level in (1, 2, 3):
        q = 1 << level
        for _ in range(80):
            x, y = [RNG.getrandbits(q*q) for _ in range(2)]
            a, _ = kron_action(tensor_coords(x, level), LEFT, 4, level)
            b, counts = kron_action(tensor_coords(y, level), RIGHT, 4, level)
            output, back = kron_action(a & b, DECODE, 7, level, True)
            assert counts == back[::-1] == [7**i*4**(level-1-i) for i in range(level)]
            assert tensor_coords(output, level, False) == schoolbook(x, y, q)
            assert bill([(4, 7, cost)]*level) == F(7**level+cost*sum(counts), 4**level)
            cases += 1
    # Check the full-rank scalar multiplication subspace and all nonzero linear masks
    # on its b parameters. The first b=2 case also tests actual surviving rank terms.
    ranks = 0
    for b, poly in ((2, 7), (3, 11), (4, 19), (5, 37), (6, 67), (7, 131)):
        for x in range(1, 1 << b):
            assert len({gf_mul(x, y, poly) for y in range(1 << b)}) == 1 << b
            assert sum(parity(x & y) for y in range(1 << b)) == 1 << (b-1)
            if b == 2:
                matrix = sum(((gf_mul(x, 1 << j, poly) >> i) & 1) << (i*b+j)
                             for i, j in it.product(range(b), repeat=2))
                assert matvec(LEFT, matrix).bit_count() >= 4
            ranks += 1
    c = math.log2(1.5)
    mixed = 0
    for j in range(1, 7):
        for _ in range(20):
            fs, W, log_A, premium = [], 0, 0, 0
            for i in range(j):
                b, K = RNG.randint(2, 18), RNG.randint(1, 9)
                d = b**(K+1)
                r = RNG.randint((3*d+1)//2, b*d)
                fs.append((d, r, RNG.randint(b*d, 4*b*d)))
                W += math.log2(b)
                log_A += K*math.log2(b)
                premium += math.log2(b)/(4*K)
            assert premium+1e-12 >= W*W/(4*log_A)
            order = sorted(fs, key=lambda h: F(h[2], h[1]-h[0]), reverse=True)
            best = bill(order)
            assert best == min(map(bill, it.permutations(fs)))
            assert math.log2(best)+1e-10 >= math.sqrt(2*c*W)-c/2
            mixed += 1
    # Compare dense occurrence, sparse occurrence and hypothetical gate charges.
    examples = []
    for W in (8, 16, 32, 64, 128, 256):
        for j in (1, 2, 4, 8):
            b = 1 << (W//j)
            K = max(1, math.ceil(W/math.log2(W)))
            d = b**(K+1)
            rank = 2*d  # synthetic algebraic bill only
            rho = F(rank, d)
            for cost in (rank, b*d, rank*d):
                f = bill([(d, rank, cost)]*j)
                assert f == rho**j * (1+F(cost, rank)*(1-rho**(-j))/(1-1/rho))
                if j == 1 and cost == rank:
                    assert f == 4
            examples.append((W, j))
    print(f"matrix: 256 Strassen + {cases} powered products, {ranks} field scalars, "
          f"{mixed} optimal orders, {len(examples)} synthetic triples")


def representation(basis, v):
    for mask in range(1 << len(basis)):
        z = 0
        for i, b in enumerate(basis):
            if mask >> i & 1:
                z ^= b
        if z == v:
            return mask
    return None


def streamed(rows, x, q):
    # Emit each row as soon as its last input is available.
    cols = transpose(rows, q)
    basis = []
    state = out = width = 0
    for j in range(q):
        expansion = representation(basis, cols[j])
        if expansion is None:
            expansion = 1 << len(basis)
            basis.append(cols[j])
        if x >> j & 1:
            state ^= expansion
        width = max(width, len(basis))
        for i in range(q):
            if max(1, rows[i].bit_length()) != j+1:
                continue
            coeff = sum(((v >> i) & 1) << t for t, v in enumerate(basis))
            out |= parity(coeff & state) << i
            basis = [v & ~(1 << i) for v in basis]
            for t, v in enumerate(basis):
                rest = basis[:t] + basis[t+1:]
                expansion = representation(rest, v)
                if expansion is not None:
                    bit = state >> t & 1
                    state = (state & ((1 << t)-1)) | ((state >> (t+1)) << t)
                    if bit:
                        state ^= expansion
                    basis = rest
                    break
        future = sum(1 << i for i, row in enumerate(rows) if row.bit_length() > j+1)
        partials = {matvec(rows, prefix) & future for prefix in range(1 << (j+1))}
        assert 1 << len(basis) == len(partials)
    assert not basis and state == 0
    return out, width


def histories():
    tests = 0
    q = 3
    for rows in it.product(range(1 << q), repeat=q):
        for x in range(1 << q):
            bx = matvec(rows, x)
            y0, width = streamed(rows, x, q)
            assert y0 == bx and width <= q
            for y in range(1 << q):
                bits = (~(bx ^ y)) & 7
                sols = [p for p in range(4) if (p & 1) == ((bits & 3) == 3)
                        and (p >> 1) == ((p & 1) & (bits >> 2))]
                assert len(sols) == 1 and sols[0] >> 1 == int(y == bx)
                for z in range(1 << q):
                    h = [c ^ int(y == (bx ^ (x & z))) for c in BITS]
                    assert sum(h) == 1
                    if z == 0:
                        assert h[0] == int(y == bx)
                    tests += 1
    print(f"histories: 512 affine maps, 4,096 streaming evaluations, "
          f"32,768 feedback tests, {tests} balanced pairs")


def main():
    if not __debug__:
        raise RuntimeError("assertions are required")
    assert os.sched_getaffinity(0) == {6}
    soft, _ = resource.getrlimit(resource.RLIMIT_AS)
    assert 0 < soft <= 1 << 30
    fractional()
    holder_and_tails()
    orientations()
    tensor_checks()
    isolation()
    positive_paths()
    sparse_bills()
    histories()
    tree_parity()
    print("Seam 22C: PASS (seed 220326, CPU 6, virtual cap <= 1 GiB)")


if __name__ == "__main__":
    main()
