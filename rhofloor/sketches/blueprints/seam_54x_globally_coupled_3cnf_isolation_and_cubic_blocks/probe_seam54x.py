#!/usr/bin/env python3
"""Exact finite checks for Seam 54X. Run normally and with -O."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, product
from math import prod
from operator import xor


def check(condition, label):
    if not condition:
        raise RuntimeError(label)


def cube(m, q=2):
    return product(range(q), repeat=m)


def parity(x):
    return x.bit_count() % 2


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def dot(a, b, p):
    check(len(a) == len(b), "dot width")
    return sum(x * y for x, y in zip(a, b)) % p


def rank(matrix, p):
    pivots = {}
    for row in matrix:
        v = [x % p for x in row]
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                c = pow(v[j], -1, p)
                pivots[j] = [(c * x) % p for x in v]
                break
            v = [(x - v[j] * y) % p for x, y in zip(v, pivots[j])]
    return len(pivots)


def brank(rows):
    d = {}
    for r in rows:
        while r:
            j = r.bit_length()
            if j not in d:
                d[j] = r
                break
            r ^= d[j]
    return len(d)


def row_product(g, r):
    return sum(parity(a & r) << i for i, a in enumerate(g))


BASIS = (7, 11, 19, 35, 67, 131, 13, 14)
DATA = (21, 37, 69, 133, 25, 41, 73, 137)
G = BASIS + DATA


def sparse():
    check(brank(BASIS) == 8 and all(r.bit_count() == 3 for r in G), "(M) basis")
    law = [row_product(G, r) for r in range(256)]
    samples = 0
    for k in (1, 2, 3):
        for indices in combinations(range(16), k):
            mask = sum(1 << i for i in indices)
            hist = Counter(z & mask for z in law)
            check(len(hist) == 1 << k and set(hist.values()) == {256 >> k},
                  "(M) projected mask")
            # Every data shift just permutes this exact histogram.
            samples += 1
    dep = next(J for J in combinations(range(16), 4)
               if not reduce(xor, (G[i] for i in J)))
    check(any(i >= 8 for i in dep), "(M) dependent sample sees data")
    j = next(i for i in dep if i >= 8)
    mask = sum(1 << i for i in dep)
    check(all(parity(z & mask) == 0 and parity((z ^ (1 << j)) & mask) == 1
              for z in law), "(M) first leakage")
    # X uses t=2, m=2. Omit all but two data rows, expand each
    # four-variable equation with its own extra partial sum.
    for a in range(256):
        rows = []
        for i in range(2):
            for k in range(4):
                col = 2 + 4 * i + k
                prev = (1 << (col - 1)) if k else 0
                rows.append((1 << col) ^ prev ^ (((a >> (4*i+k)) & 1) << i))
        rows.extend(u << 10 for u in BASIS)
        for i in range(2):
            g = DATA[i] << 10
            lo = g & -g
            h = 1 << (18 + i)
            rows.extend((g ^ lo ^ h, h ^ lo ^ (1 << (5 + 4*i))))
        check(all(1 <= v.bit_count() <= 3 for v in rows), "(X) split widths")
        check(len(set(rows)) == len(rows) and all(x ^ y not in rows
              for x, y in combinations(rows, 2)), "(X) three-row independence")
        free = sum(not parity((a >> (4*i)) & 15) for i in range(2))
        check(brank(rows) == 20 - free, "(X) global nullity")
    print("(M) uniform samples", samples, "first leak", dep,
          "(X) split coefficient matrices", 256)


class CNF:
    """Literals are signed one-based indices. Repeated ports cost wires."""
    def __init__(self):
        self.x = [0]
        self.clauses = []
        self.wires = 0

    def new(self, bit):
        self.x.append(bit)
        return len(self.x) - 1

    def forbid(self, ids, word):
        check(1 <= len(ids) == len(word) <= 3, "clause layout")
        self.clauses.append(tuple(-i if b else i for i, b in zip(ids, word)))

    def equation(self, ids, rhs):
        for pattern in cube(len(ids)):
            if sum(pattern) % 2 != rhs:
                self.forbid(ids, pattern)

    def gate(self, a, b, fn):
        self.wires += 2
        c = self.new(fn(self.x[a], self.x[b]))
        for u, v in cube(2):
            self.forbid((a, b, c), (u, v, 1 ^ fn(u, v)))
        return c

    def passes(self, values):
        return all(any(values[abs(lit)] == (lit > 0) for lit in clause)
                   for clause in self.clauses)


def encode(raw, r, labels):
    z = bits(row_product(G, r) ^ (raw << 8), 16)
    f = CNF()
    tags = [f.new(b) for b in labels]
    masks = [f.new(b) for b in bits(r, 8)]
    for i, g in enumerate(BASIS):
        f.equation([masks[j] for j in range(8) if g >> j & 1], z[i])
    scratch = [[f.new((raw >> (4*i+2*labels[i]+k)) & 1)
                for k in range(2)] for i in range(2)]
    for i, g in enumerate(DATA):
        a, b, c = [masks[j] for j in range(8) if g >> j & 1]
        h = f.gate(f.gate(a, b, xor), c, xor)
        j, d = divmod(i, 4)
        for v in range(2):
            f.forbid((tags[j], h, scratch[j][d % 2]), (d//2, v, v ^ z[8+i] ^ 1))
    for pair in scratch:
        out = f.gate(*pair, xor)
        f.equation([out], 0)
    check((len(f.x)-1, len(f.clauses), f.wires) == (32, 122, 36),
          "core equation and literal multiplicities")
    # Systematic check matrix [A | I], with distinct odd triples for A.
    # Singletons have total weight 4, pairs at least 4, odd inputs
    # have odd check weight. Compute checks with private partial sums.
    cols = list(combinations(range(8), 3))[:32]
    for j in range(8):
        ids = [i + 1 for i, col in enumerate(cols) if j in col]
        while len(ids) > 2:
            ids.append(f.gate(ids.pop(0), ids.pop(0), xor))
        f.gate(*ids, xor)
    check((len(f.x)-1, len(f.clauses), f.wires) == (120, 474, 212),
          "extension gate multiplicities")
    return f


def face_game():
    # Two-bit even words are active. A word index is 2*position+label.
    words = [(0, 3), (1, 2)]
    levels = []
    for j in range(3):
        instances = {}
        for z in cube(2-j):
            status = [0]*(2*j) + [int(b != c) for c in z for b in range(2)]
            for a in product(*(words[h] for h in status)):
                raw = sum(v << (2*i) for i, v in enumerate(a))
                old = {x for x in cube(2) if x[j:] == z}
                instances[raw] = old
        levels.append(instances)
    cache = {}
    for level in levels:
        for raw, expected in level.items():
            for labels in cube(2):
                f = encode(raw, 149, labels)
                check(f.passes(f.x) == (labels in expected), "masked trace completeness")
                if labels in expected:
                    cache[raw, labels] = tuple(f.x)
                    for i in range(3, len(f.x)):
                        v = f.x.copy()
                        v[i] ^= 1
                        check(not f.passes(v), "detect single-bit auxiliary error")
            for x, y in combinations(sorted(expected), 2):
                check(sum(a != b for a, b in zip(cache[raw, x], cache[raw, y])) >= 4,
                      "global distance")
            if len(expected) == 4:
                check(all(not reduce(xor, col) for col in zip(*(cache[raw, x]
                      for x in sorted(expected)))), "affine full traces")
    # A dormant raw flip must change only the two guard signs.
    base = encode(0, 149, (0, 0))
    for i in range(8):
        changed = encode(1 << i, 149, (0, 0))
        signs = [(k, j) for k, (left, right) in enumerate(zip(base.clauses, changed.clauses))
                 for j, (a, b) in enumerate(zip(left, right)) if a != b]
        check(signs == [(40+10*i, 2), (41+10*i, 2)], "(M) projected guard signs")
        check((changed.x == base.x) == bool(i & 2), "(M) selected or dormant trace")
    # Equal weights per old instance and fresh word at each step.
    for j in range(2):
        hist = Counter()
        for raw, old in levels[j].items():
            xj = next(iter(old))[j]
            off = 4*j + 2*(1-xj)
            for w in words[0]:
                new = (raw & ~(3 << off)) | (w << off)
                hist[new, xj] += 1
                for x in old:
                    check(cache[raw, x] == cache[new, x], "(1) literal survival")
        check(set(hist) == set(product(levels[j+1], range(2)))
              and len(set(hist.values())) == 1, "(1) conditional child law")
    # Asymmetric candidate-dependent binary acceptance. Exercise signed loss.
    def keep(a, x):
        return ((a & 3) == 1) ^ ((a >> 4 & 3) == 2 and x[0] == 1) ^ (x == (0, 1))
    q, single, restricted = [], [], []
    for j, level in enumerate(levels):
        counts = [sum(keep(raw, x) for x in old) for raw, old in level.items()]
        q.append(Q(sum(c > 0 for c in counts), len(counts)))
        single.append(Q(counts.count(1), len(counts)))
        if j:
            hit = sum(any(keep(raw, x) for x in face if x[j-1] == b)
                      for raw, face in level.items() for b in range(2))
            restricted.append(Q(hit, 2*len(level)))
            check(single[j] <= 2*(q[j]-restricted[-1]), "(1) singleton")
    loss = [a-b for a, b in zip(q, restricted)]
    check(any(loss) and 2*single[0]+sum(single[1:]) <= 2+2*sum(loss), "(1) sum")
    for t in range(1, 15):
        for j in range(t+1):
            check(sum(Q(1+(k == t), (t+2)*2**(k-j)) for k in range(j, t+1))
                  == Q(2, t+2), "fixed-order lower bound")
    print("(1) witnesses", len(cache), "signed losses", *loss, "wires", f.wires)


def compression():
    for p in (2, 3, 5):
        for v in cube(3, p):
            nz = sum(bool(dot(v, a, p)) for a in cube(3, p))
            check(Q(p*nz, (p-1)*p**3) == int(any(v)), "(2) OR compression")
            miss = sum(not dot(v, a, p) for a in cube(3, p))
            check(Q(miss, p**3)**2 == (Q(1, p*p) if any(v) else 1),
                  "(D) two independent trials")
    # Conditional acceptance is deliberately unequal, including both labels.
    vals = Counter()
    for x in cube(12):
        z = [x[i] ^ x[i+1] for i in range(0, 12, 2)]
        status = (sum(z[:3]) >= 2) ^ (sum(z[3:]) >= 2)
        reader = z[0] and (z[3] or z[4])
        vals[status, int(reader)] += 1
    rates = [Q(vals[b, 1], 2048) for b in range(2)]
    signed = sum((-1)**(b+a)*c for (b, a), c in vals.items())
    check(len(vals) == 4 and rates[0] != rates[1] and
          Q(signed, 4096) == rates[1]-rates[0], "(C) signed gap")
    # A repeated raw bit at three ports is not one port.
    wires = (0, 1, 0, 2, 0, 2)
    for p in (2, 3, 5):
        check(any(sum(x[i] for i in wires) % p != sum(x) % p for x in cube(3)),
              "repeated wire residue")
        for x in cube(3):
            check(sum(x[i] for i in wires) % p == dot((3, 1, 2), x, p),
                  "MOD gate multiplicity")
    print("(2) OR and (D) trials, (C) binary rates", *rates, "ports", len(wires))


def restrictions():
    terms = (((0, 1), (1, 0), (2, 0), (3, 1)),
             ((0, 0), (2, 1), (4, 0)), ((1, 1), (4, 1), (5, 1)))
    first = lambda t, x: all(x[i] in (-1, b) for i, b in t)
    fail, mass, paths = Q(), Q(), 0
    for x in product((-1, 0, 1), repeat=6):
        wt = Q(1, 8)**x.count(-1)*Q(7, 16)**(6-x.count(-1))
        mass += wt
        removed = set()
        scans = 0
        while True:
            live = [[i for i, b in t if x[i] == -1 and i not in removed]
                    for t in terms if first(t, x)]
            scan = next((v for v in live if len(v) >= 2), None)
            if scan is None:
                break
            removed.update(scan[:2])
            scans += 1
            check(len(removed) == 2*scans, "(R) exact new-star count")
        if len(removed) >= 4:
            fail += wt
        for y in cube(len(removed)):
            values = list(x)
            for i, b in zip(sorted(removed), y):
                values[i] = b
            check(all(sum(values[i] == -1 for i, b in t) < 2
                      for t in terms if first(t, values)), "(R) simultaneous fixings")
        # Encode and replay every canonical path reaching L=2.
        def visit(state, batches, length):
            nonlocal paths
            if length >= 2:
                encoded = list(x)
                for t, indices, answers in batches:
                    for i in indices:
                        encoded[t[i][0]] = t[i][1]
                seen = []
                for t, indices, answers in batches:
                    recovered = next(u for u in terms if first(u, encoded))
                    check(t == recovered, "switching term recovery")
                    for i, b in zip(indices, answers):
                        encoded[recovered[i][0]] = b
                        seen.append(recovered[i][0])
                for i in seen:
                    encoded[i] = -1
                check(tuple(encoded) == x and 2 <= length < 6, "switching injection")
                paths += 1
                return
            t = next((u for u in terms if first(u, state)), None)
            if not t:
                return
            indices = [j for j, (i, b) in enumerate(t) if state[i] == -1]
            if not indices:
                return
            for answers in cube(len(indices)):
                y = list(state)
                for j, b in zip(indices, answers):
                    y[t[j][0]] = b
                visit(y, batches+[(t, indices, answers)], length+len(indices))
        visit(x, [], 0)
    ceiling = (len(terms)*Q(2, 9)**2)**2
    check(mass == 1 and 0 < fail <= ceiling < 1 and paths > 0, "(R) exact tail")
    # Dense residual plus two sparse corrections over an odd field.
    a = (1, 2, 1, 2, 1, 2)
    b = (1, 1, 2, 2, 1, 1)
    check(min(sum(bool((u*r+v*s) % 3) for r, s in zip(a, b))
              for u, v in cube(2, 3) if u or v) > 2, "modular separation")
    for x in cube(6):
        c = [(2*r+s+(j in (0, 5))) % 3 for j, (r, s) in enumerate(zip(a, b))]
        check(dot(c, x, 3) == (2*dot(a, x, 3)+dot(b, x, 3)+x[0]+x[5]) % 3,
              "modular sparse remainder")
    print("(R) tail", fail, "ceiling", ceiling, "canonical paths", paths)



def modular_walk():
    # One odd group with an intentionally visible wraparound tail.
    q, ell = 16, 9
    def trace(raw, selected):
        state = [selected]+[0]*(q-1)
        path = state.copy()
        wires = 0
        for i in range(ell):
            lo, hi = state, [0]*q
            path.extend(hi)
            for a in raw[2*i:2*i+2]:
                if a:
                    lo, hi = hi, lo
                else:
                    lo, hi = lo.copy(), hi.copy()
                path.extend(lo+hi)
                wires += 2*q
            state = [lo[(j+1) % q] ^ hi[(j-1) % q] for j in range(q)]
            check(sum(state) == selected, "(X) one-hot or zero")
            path.extend(state)
            wires += 2*q
        out = state[1]
        for slot in range(3, q//2, 2):
            out ^= state[slot]
            wires += 2
            path.append(out)
        check(len(path) == 883 and wires == 870, "(X) walk fresh pivots and wires")
        return out, path

    pairs = Counter()
    for votes in cube(ell):
        signed = 2*sum(votes)-ell
        for b in (0, 1):
            raw = [u for v in votes for u in (b, b ^ v)]
            status, path = trace(raw, 1)
            check(status == (0 < signed % q < q//2), "(X) centered residue")
            disabled, empty = trace(raw, 0)
            check(not disabled and not any(empty), "(X) unchanged dormant branch")
            pairs[int(signed > 0), status] += 1
    err = Q(pairs[1, 0]+pairs[0, 1], sum(pairs.values()))
    check(pairs[0, 0] == pairs[1, 1] and pairs[1, 0] == pairs[0, 1]
          and err == Q(1, 256), "(X) exact balance and nonempty wrap tail")
    # exp(u) >= 1+u+u^2/2 bounds the displayed analytic tail from above.
    u = Q(q*q, 8*ell)
    check(err < 2/(1+u+u*u/2) < 1, "(X) rational tail check")
    # Low-degree monomials restrict to a basis on parity fibers only
    # in the odd-field version of the imported correlation argument.
    for p in (2, 3, 5):
        for h in (0, 1):
            a = [[int(mask & x == mask) for mask in range(32) if mask.bit_count() <= 2]
                 for x in range(32) if parity(x) == h]
            check((rank(a, p) == 16) == (p != 2), "parity field exception")
    print("(X) centered walk error", err, "pivots", len(path), "wires", 870)


def sensitivity():
    # Communication matching, precondition bit 0, repeated light bits 2 and 4.
    pieces = ((lambda x: x[1] & (x[2] | x[0])),
              (lambda x: (1-x[2]) & (x[3] | x[4])),
              (lambda x: x[4] | (x[5] & (1-x[0]))))
    top = lambda a, b, c: (a & b) | c
    f = lambda x: top(*(g(x) for g in pieces))
    g = lambda x: (x[1] ^ 1) & (x[3] | x[5])
    union = lambda x: f(x) | g(x)
    def z(fn, x, start=0):
        return sum(fn(x) != fn(x[:i]+(1-x[i],)+x[i+1:])
                   for i in range(start, len(x)))
    for h in range(2):
        pts = [(h,)+y for y in cube(5)]
        for part in pieces:
            check(sum(z(part, x, 1) for x in pts)**2 <= 3*len(pts)**2,
                  "edge matching bound")
        rows = [[z(part, x, 1) for part in pieces] for x in pts]
        check(all(z(f, x) <= 1+sum(row) for x, row in zip(pts, rows)),
              "(F) heavy and piece charge")
        lhs = Q(sum(prod(2**u for u in row) for row in rows), len(rows))**2
        rhs = prod(Q(sum(4**row[i] for row in rows), len(rows)) for i in range(3))
        check(1 < lhs <= rhs, "(F) read-two Holder")
    positives = 0
    gap = 0
    for x in cube(6):
        gap += (-1)**sum(x)*union(x)
        if union(x):
            positives += z(union, x)
            check(z(union, x) <= min(z(a, x) for a in (f, g) if a(x)),
                  "(P) firing predicate")
    check(sum(z(union, x) for x in cube(6)) == 2*positives
          and 6*abs(gap) <= positives, "(P) parity boundary")
    print("(F) read-two pieces, (P) positive boundary", positives)


def tran(a):
    return list(map(list, zip(*a)))


def mm(a, b, p):
    return [[dot(x, y, p) for y in tran(b)] for x in a]


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def cut_rank(a, width, p):
    n = len(a)
    check(n % width == 0, "block partition")
    return max(rank(sub(a, [i for i in range(n) if mask >> (i//width) & 1],
                        [j for j in range(n) if not (mask >> (j//width) & 1)]), p)
               for mask in range(1 << (n//width)))


def skew():
    # Three blocks with 2 coordinates each. B=I_2 and the core
    # interpolation has exactly one nonzero skew block, also at p=2.
    for p in (2, 3, 5):
        a = [[0]*6 for _ in range(6)]
        for i, j in ((0, 2), (1, 3), (0, 4), (2, 5)):
            a[i][j] = a[j][i] = 1
        r = cut_rank(a, 2, p)
        d = mm(sub(a, (4, 5), (2, 3)), sub(a, (0, 1), (4, 5)), p)
        skewpart = [[(d[i][j]-d[j][i]) % p for j in range(2)] for i in range(2)]
        check(r == 2 and rank(d, p) == 1 and rank(skewpart, p) == 2,
              "nonzero skew pivot defect")
        check(rank(a, p) > r, "completion really needed")
        # A different, long rank-two mixed example. Group features as
        # (linear,quadratic) in each block. No quadratic-quadratic entries.
        n = 12
        v = [(1, 0) if i % 2 == 0 else (0, 1) for i in range(2*n)]
        s = [[(a*d+b*c) % p for c, d in v] for a, b in v]
        orig = [[u if i//2 != j//2 else 0 for j, u in enumerate(row)]
                for i, row in enumerate(s)]
        check(rank(orig, p) >= 2*n-2 and rank(s, p) == 2 < 2*n-2,
              "nonvacuous completion rank ceiling")
        check(all(s[i][j] == 0 for i in range(1, 2*n, 2) for j in range(1, 2*n, 2)),
              "isotropic quadratic subspace")
        check(mm(sub(orig, range(4, 2*n), (3, 2)),
                 sub(orig, (0, 1), range(4, 2*n)), p)
              == sub(s, range(4, 2*n), range(4, 2*n)), "border interpolation")
    print("(4) skew rank", rank(skewpart, 5), "completed rank", rank(s, 5),
          "raw rank", rank(orig, 5))


def tensor():
    for p in (2, 3, 5):
        n = 9
        # T(x,y,z) = diagonal + sum_i x_i * (y dot z).
        # All x-slices initially have high rank. Subtract slice 0
        # from each other first-slot coordinate to leave rank <= 2.
        T = [[[int(j == k)*(1+int(i == j)) % p for k in range(n)]
              for j in range(n)] for i in range(n)]
        check(min(rank(m, p) for m in T) >= n-1, "high slice trigger")
        U = [[[(m[j][k]-T[0][j][k]) % p for k in range(n)]
              for j in range(n)] for m in T]
        check(max(rank(m, p) for m in U) == 2, "low residual slices")
        flat = [sum(m, []) for m in U]
        check(rank(flat, p) == n-1 < n, "nontrivial flattening")
        check(rank([row[1:] for row in flat], p) == n-1,
              "separated column minor")
        # A three-slice representation with nontrivial second and third
        # slot projections. The flattening bound a_X+a_Y*r+a_Z*r=5
        # is attained, strictly below the dimension 9.
        def f(i, j, k):
            return int((i == 0 and j == k == 0)
                       or (j == 1 and i in (1, 2) and k == i+2)
                       or (k == 2 and i in (3, 4) and j == i+2))
        rows = [[f(i, j, k) for j, k in cube(2, n)] for i in range(n)]
        ry = max(rank([[f(i, j, k) for k in range(n)] for i in range(n)], p)
                 for j in range(n))
        rz = max(rank([[f(i, j, k) for j in range(n)] for i in range(n)], p)
                 for k in range(n))
        check(rank(rows, p) == 1+ry+rz == 5 < n, "sharp flattening restoration")
        # Three independent pivot bases. Recover a symmetric expression
        # from the same nonsymmetric slice decomposition in every slot.
        forms = [(1, 0), (0, 1), (1, 1)]*3
        def sym(i, j, k):
            a, b, c = forms[i], forms[j], forms[k]
            return (a[0]*b[0]*c[1]+a[0]*b[1]*c[0]+a[1]*b[0]*c[0]) % p
        for i, j, k in product(range(3), range(3, 6), range(6, 9)):
            check(sym(i, j, k) == dot(forms[i], (sym(0, j, k), sym(1, j, k)), p)
                  == sym(k, i, j) == sym(j, i, k), "three disjoint pivot bases")
    print("(5) slice reduction", n-1, "to", 2, "flattening restoration", 5, "of", n)


def local_phases():
    # Nonalternating symmetric form, last two coordinates isotropic.
    b = [[1, 1, 1, 0], [1, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]]
    def phase(v):
        return (v[0]+2*(v[0]*v[1]+v[0]*v[2]+v[1]*v[3])) % 4
    for v, w in product(cube(4), repeat=2):
        plus = tuple(a ^ c for a, c in zip(v, w))
        cross = dot(v, [dot(row, w, 2) for row in b], 2)
        check(phase(plus) == (phase(v)+phase(w)+2*cross) % 4, "quotient identity")
    feat = lambda x: (x[0]^x[1], x[1]^x[3], x[0]*x[2], x[2]*x[3])
    alt = lambda fn: sum((-1)**sum(x)*fn(x) for x in cube(4))
    check(alt(lambda x: phase(feat(x))) % 4 == 0, "isotropic degree")
    check(alt(lambda x: 2*x[0]*x[1]*x[2]*x[3]) % 4 == 2,
          "forbidden quadratic-quadratic block")
    for p in (2, 3, 5):
        points = [list(x)+[a*b for a, b in combinations(x, 2)]
                  for x in cube(4) if any(x)]
        check(rank([[a-b for a, b in zip(y, points[0])] for y in points], p) == 10,
              "(4) affine feature rank")
    carries = set()
    for a in cube(5, 4):
        s1, s2, s3 = (sum(v**j for v in a) for j in (1, 2, 3))
        val = sum(prod(triple) for triple in combinations(a, 3))
        num = (s1**3-3*s1*s2+2*s3) % 9
        check(num % 3 == 0 and (2*(num//3)) % 3 == val % 3, "mod-nine recovery")
        if not any(v % 3 for v in (s1, s2, s3)):
            carries.add(val % 3)
    check(len(carries) > 1, "mod-three summaries lose the carry")
    print("local phases, alternating defect", 2, "mod-three ambiguity", sorted(carries))



def localized_products():
    # Conditional degree-three coefficients must come from one common
    # list. Check that generators chosen from small supports cover every
    # such support over a non-field coefficient group.
    modulus = 12
    rows = [(1, 0, 0)]*8+[(0, 2, 0), (0, 0, 3), (0, 2, 3)]
    def support(g):
        return {i for i, row in enumerate(rows) if dot(row, g, modulus)}
    small = [g for g in cube(3, modulus) if len(support(g)) <= 2]
    span = {(0, 0, 0)}
    chosen = []
    for g in small:
        if g not in span:
            old = span
            span = {tuple((u+a*v) % modulus for u, v in zip(x, g))
                    for x in old for a in range(modulus)}
            check(len(span) >= 2*len(old), "subgroup doubling")
            chosen.append(g)
    covered = set().union(*(support(g) for g in chosen))
    check(covered == {8, 9, 10} and 1 < len(chosen) < len(small)
          and all(support(g) <= covered for g in small), "small support union")
    # Distinct triple polarization, including a cyclic L*B term,
    # repeated labels and a pure triple. Test the actual coefficients
    # via subset inversion, rather than assuming a symmetric completion.
    for p in (2, 3, 5):
        u, v, w = (1, 2, 3, 1, 4), (2, 1, 1, 3, 2), (1, 3, 0, 2, 1)
        pairs = {(i, j): (i+j+i*j+1) % p for i, j in combinations(range(5), 2)}
        def evaluate(indices):
            s = lambda a: sum(a[i] for i in indices)
            e2 = sum(v[i]*v[j] for i, j in combinations(indices, 2))
            e3 = sum(v[i]*v[j]*v[k] for i, j, k in combinations(indices, 3))
            mixed = sum(pairs[i, j] for i, j in combinations(indices, 2))
            return (s(u)*mixed+s(u)*s(v)*s(w)+s(w)*e2+e3) % p
        observed = []
        for triple in combinations(range(5), 3):
            target = prod(v[i] for i in triple)
            for i in triple:
                j, k = [a for a in triple if a != i]
                target += (u[i]*pairs[j, k]+u[i]*(v[j]*w[k]+v[k]*w[j])
                           +w[i]*v[j]*v[k])
            val = sum((-1)**(3-r)*evaluate(subset)
                      for r in range(4) for subset in combinations(triple, r))
            check(val % p == target % p, "polarization in small characteristic")
            observed.append(val % p)
        check(len(set(observed)) > 1, "polarization variation")
    print("common supports", sorted(covered), "generators", len(chosen),
          "small indices", len(small))


def puncture():
    def value(a, b, c):
        x, y, z = (bits(v, 4) for v in (a, b, c))
        return (x[0]*x[1]*x[2]+x[0]*y[1]*z[2]+x[3]*y[0]*y[1]+y[3]*z[1]
                +x[0]*z[2]+y[2]*z[3]+z[0]*z[1]*z[2]+x[3]+z[3])
    whole = list(product(range(1, 16), repeat=3))
    def hist(fn, i, p):
        return Counter(fn(*(x[:i]+(0,)+x[i+1:] if i < 3 else x)) % p
                       for x in whole)
    for p in (2, 3, 5):
        h = [hist(value, i, p) for i in range(4)]
        check(all(sum(row.values()) == 15**3 for row in h), "(3) common normalization")
        changes = [Q(h[j][0]-h[3][0], 15**3) for j in range(3)]
        check(all(changes) and 0 < sum(map(abs, changes)) < 1,
              "(3) nonconstant cubic replacements")
        quartic = lambda *x: sum(a == 0 for a in x)
        check(hist(quartic, 3, p) == {0: 15**3} and
              all(hist(quartic, i, p) == {1: 15**3} for i in range(3)),
              "(3) degree-four failure")
        print("(3) cubic zero gaps p", p, *changes)
    # A graded stress family: a common switch times a sum of pair
    # products. For p=2 the sign means are real, exactly rational.
    for s in (1, 3, 8, 30, 100):
        r = Q(7, 15)
        bias = Q(7, 15)+Q(8, 15)*r**s
        diffs = (1-bias)+s*Q(8, 15)*(r**(s-1)-r**s)
        check(0 < diffs < 2, "(3) shared-switch cubic")
    # Test (5) on the disjoint diagonal tensor with an extra slice.
    dist = Counter(a ^ b for a, b in product(range(1, 16), repeat=2))
    check(dist[0] == 15 and set(dist[j] for j in range(1, 16)) == {14},
          "(5) difference atoms")
    ranks = Counter()
    for w, weight in dist.items():
        v = bits(w, 4)
        mat = [[int(i == j)*(v[i] ^ parity(w)) for i in range(4)] for j in range(4)]
        ranks[rank(mat, 2)] += weight
    check(sum(ranks.values()) == 225 and min(ranks) == 0 and max(ranks) == 4,
          "(5) contraction rank range")
    print("(5) rank histogram", sorted(ranks.items()))


if __name__ == "__main__":
    sparse()
    face_game()
    compression()
    restrictions()
    modular_walk()
    sensitivity()
    skew()
    tensor()
    local_phases()
    localized_products()
    puncture()
    print("Seam 54X exact finite checks passed.")
