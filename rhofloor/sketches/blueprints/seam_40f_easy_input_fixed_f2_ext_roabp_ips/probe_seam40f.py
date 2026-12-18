#!/usr/bin/env python3
"""Exact finite checks for the paper arguments in Seam 40F."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from operator import xor
from functools import reduce


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def xsum(seq):
    return reduce(xor, seq, 0)


def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def subsets(word):
    s = word
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & word


def parity(word):
    return word.bit_count() & 1


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            j = row.bit_length() - 1
            if j not in basis:
                basis[j] = row
                break
            row ^= basis[j]
    return len(basis)


class GF:
    """Binary polynomial basis, with a full-period check for the chosen generator."""

    def __init__(self, modulus, generator=2):
        self.s = modulus.bit_length() - 1
        self.q = 1 << self.s
        self.log = [-1] * self.q
        self.exp = []
        x = 1
        for i in range(self.q - 1):
            check(self.log[x] == -1, "nonprimitive generator")
            self.exp.append(x)
            self.log[x] = i
            z, y = 0, x
            for j in range(generator.bit_length()):
                if (generator >> j) & 1:
                    z ^= y
                y <<= 1
                if y & self.q:
                    y ^= modulus
            x = z
        check(x == 1, "cycle did not close")
        self.exp *= 2
        self.tr = [xsum(self.pow(i, 1 << j) for j in range(self.s)) for i in range(self.q)]
        check(Counter(self.tr) == {0: self.q // 2, 1: self.q // 2}, "trace imbalance")

    def mul(self, x, y):
        return self.exp[self.log[x] + self.log[y]] if x and y else 0

    def prod(self, seq):
        return reduce(self.mul, seq, 1)

    def pow(self, x, n):
        if not x:
            check(n >= 0, "division by zero")
            return int(n == 0)
        return self.exp[(self.log[x] * n) % (self.q - 1)]

    def boolean(self, x):
        return self.mul(x, x) ^ x


def word_code():
    # L=8, d=2, rho=3. Two field checks in each bit column.
    field = GF(0b1011)
    good = [w for w in range(256) if not parity(w) and not xsum(bits(w))]
    check(len(good) == 16, "column code")
    spread = lambda w: sum(1 << (2 * i) for i in bits(w))
    code = [spread(a) | (spread(b) << 1) for a in good for b in good]
    for w in code[1:]:
        active = [j for j in range(8) if (w >> (2 * j)) & 3]
        check(len(active) >= 3, "bucket distance")
        for r in range(3):
            # The actual greedy prefixes must have a next choice.
            check(any(j not in active[:r] for j in active), "greedy selection")
    return code


def bucket_or(w, mask):
    z = w & mask
    return int(bool((z ^ (z >> 1)) & 0x5555))


def check_seeds(code):
    f = GF(0x83)  # inner Q=128
    counts = Counter()
    for a in range(f.q):
        powers = [f.pow(a, j) for j in range(16)]
        for b in range(f.q):
            mask = sum(f.tr[f.mul(b, u)] << j for j, u in enumerate(powers))
            counts[mask] += 1
    check(sum(counts.values()) == f.q**2, "seed count")
    cover = {}
    worst = 0
    for word in code:
        success = bytearray((len(counts) + 7) // 8)
        hits = 0
        for index, (mask, mult) in enumerate(counts.items()):
            ok = bucket_or(word, mask)
            if ok:
                hits += mult
                success[index // 8] |= 1 << (index % 8)
        if word:
            worst = max(worst, f.q**2 - hits)
        cover[word] = int.from_bytes(success, "little")
    check(cover[0] == 0 and 4 * worst <= f.q**2, "hash miss bound")
    universe = (1 << len(counts)) - 1
    for x, y in product(code, repeat=2):
        common = (cover[x] if x else universe) & (cover[y] if y else universe)
        check(common, "no simultaneous seed")
        # Repetition OR with the same seed cannot lose an old success.
        z = code[(x ^ y) & 255]
        check((cover[x] | cover[z]) & cover[x] == cover[x], "repetition")
    print("hash: code", len(code), "pairs", len(code)**2, "worst miss", Fraction(worst, f.q**2))


def check_general_proof(code):
    f = GF(0x805)  # outer Q=2048
    groups = [code[27], code[198]]
    polys = [[w & (3 << (2 * i)) for i in range(8) if w & (3 << (2 * i))][:3]
             for w in groups]
    support = [xsum(row[j] for j in bits(s)) for row in polys for s in range(1, 8)]
    check(all(support), "empty polynomial")
    # Independent convolution in F2[A] for P*.
    polynomial = 1
    for term in support:
        polynomial = xsum(polynomial << j for j in bits(term))
    deg = sum(term.bit_length() - 1 for term in support)
    check(deg < f.q and polynomial.bit_length() == deg + 1, "leading coefficient")
    good = []
    for a in range(f.q):
        powers = [f.pow(a, j) for j in range(16)]
        vals = [xsum(powers[j] for j in bits(t)) for t in support]
        lhs = f.prod(vals)
        check(lhs == xsum(f.pow(a, j) for j in bits(polynomial)), "first interpolation")
        if lhs:
            good.append((a, vals))
    check(len(good) >= f.q - deg, "first root count")
    a, vals = good[0]
    d0 = f.q // 8
    vectors = [vals[:7], vals[7:]]
    coefficients = []
    for vs in vectors:
        cs = [xsum(f.pow(v, (1 << j) - d0) for v in vs) for j in range(f.s)]
        check(cs[f.s-3:] == [1, 0, 0], "trace leading term")
        coefficients.append(cs)
    nonzero = 0
    for b in range(f.q):
        mask = sum(f.tr[f.mul(b, f.pow(a, j))] << j for j in range(16))
        values = []
        for w, vs, cs in zip(groups, vectors, coefficients):
            direct = xsum(f.mul(f.pow(v, -d0), f.tr[f.mul(v, b)]) for v in vs)
            linearized = xsum(f.mul(c, f.pow(b, 1 << j)) for j, c in enumerate(cs))
            check(direct == linearized, "trace cancellation")
            check(not direct or bucket_or(w, mask), "group OR absorption")
            values.append(direct)
        nonzero += int(bool(f.prod(values)))
    check(nonzero >= f.q - 2 * d0, "second root count")
    print("circuit proof: degree", deg, "good a", len(good), "nonzero products", nonzero)


def pairs(d, v):
    return [(i, i ^ v) for i in range(2*d) if i < (i ^ v)]


def check_routing():
    total = 0
    d = 4
    for v in range(1, 2*d):
        edges = pairs(d, v)
        check(sorted(sum(([a, b] for a, b in edges), [])) == list(range(2*d)), "pairing")
        for orientation in range(1 << d):
            left = [edge[(orientation >> j) & 1] for j, edge in enumerate(edges)]
            right = [edge[1 ^ ((orientation >> j) & 1)] for j, edge in enumerate(edges)]
            for word in range(1 << (2*d)):
                l = sum(((word >> u) & 1) << j for j, u in enumerate(left))
                r = sum(((word >> u) & 1) << j for j, u in enumerate(right))
                eq = all(((word >> a) ^ (word >> b)) & 1 == 0 for a, b in edges)
                check(eq == (l == r), "equality selector")
                for mask in (0, 3, 5, 13, 15):
                    lp = sum(1 << left[j] for j in bits(mask))
                    rp = sum(1 << right[j] for j in bits(mask))
                    check(parity(lp & word) == parity(mask & l), "side pin")
                    check(parity((lp | rp) & word) == parity(mask & (l ^ r)), "hash pin")
                total += 1
    print("routed bucket assignments", total)


def check_orders():
    # One order deliberately places the pairs of a specific group together.
    d, buckets, groups, block = 128, 16, 4, 64
    size = 2*d*buckets*groups
    shifts = [1, 91, 151, 245]
    signs = [0] * size
    state = 7643
    for start in range(0, size, 2*d):
        group = start // (2*d*buckets)
        for i, j in pairs(d, shifts[group]):
            state = (1664525*state + 1013904223) % (1 << 32)
            signs[start+i] = 1 if state >> 31 else -1
            signs[start+j] = -signs[start+i]
    losses = []
    for stride in (1, 13, 127):
        order = [(i*stride) % size for i in range(size)]
        for group_mask in range(1, 1 << groups):
            active = [signs[i] for i in order if group_mask >> (i // (2*d*buckets)) & 1]
            imbalance = sum(abs(sum(active[j:j+block])) for j in range(0, len(active), block))
            if stride == 1 and group_mask == 1:
                check(imbalance == 0, "paired-order attack")
            if group_mask.bit_count() >= 2:
                # Log rank saving after expanding all width-two block boundaries.
                losses.append(imbalance // 2 - len(active) // block + 1)
    check(min(losses) > 0, "combined private orders")
    print("order restrictions", len(losses), "minimum saving in bits", min(losses))


def check_matrices():
    # 4 outer groups, side alphabet 4. Nonlinear placeholder test with data dependence.
    m, size = 4, 4**4
    all_groups = (1 << m) - 1
    words = list(product(range(4), repeat=m))
    events = [sum(int(x == 0) << i for i, x in enumerate(w)) for w in words]
    union = [sum(bool(events[i ^ j]) << j for j in range(size)) for i in range(size)]
    check(rank(union) >= size - 1, "retained union rank")
    # A seed killing copies 0,1 leaves only placeholders 2,3.
    live = 0b1100
    weights = {s: sum(1 << j for j, e in enumerate(events) if e & s == s)
               for s in subsets(all_groups)}
    check(xsum(v for s, v in weights.items() if s) == union[0], "union expansion")
    matrices = []
    for live_mask in (live, 0b1010, 0b0101, 0b0011):
        rows = []
        for i in range(size):
            lp = (i >> 1) & 1
            row = 0
            for j in range(size):
                e = events[i ^ j]
                extra = lp & parity(j)
                # A data-dependent coefficient and two nontrivial placeholder powers.
                u, v = bits(live_mask)
                def evaluate(mask):
                    x, y = (mask >> u) & 1, (mask >> v) & 1
                    return x**9 ^ (extra & y**16) ^ (x * y**3)
                # C_b = P+1+evaluate(b). On the actual nonempty event it must be one.
                p = evaluate(e & live_mask) if e else 1
                c = {s: p ^ 1 ^ evaluate(s) for s in subsets(live_mask)}
                check(not e or c[e & live_mask] == 1, "placeholder substitution")
                rhs = xsum(xsum(c[t] for t in subsets(s)) for s in subsets(e & live_mask) if s)
                check(rhs == (bool(e) & p), "missing copies identity")
                row |= rhs << j
            rows.append(row)
        r = rank(rows)
        check(0 < r <= 4 + 4 + 16, "proper intersections")
        matrices.append(r)
    # Inner inclusion-exclusion, including arbitrary inactive indices.
    for active in range(1, all_groups + 1):
        inactive = all_groups ^ active
        pattern = xsum(weights[inactive | s] for s in subsets(active))
        check(pattern == sum(1 << j for j, e in enumerate(events) if e == inactive),
              "exact difference pattern")
        check(pattern ^ xsum(weights[inactive | s] for s in subsets(active) if s != active)
              == weights[all_groups], "diagonal extraction")
    print("outer union rank", rank(union), "masked ranks", matrices)


def finite_rank(f, rows):
    basis = {}
    for source in rows:
        z = list(source)
        for i in range(len(z)):
            if not z[i]:
                continue
            if i not in basis:
                inv = f.pow(z[i], -1)
                basis[i] = [f.mul(inv, x) for x in z]
                break
            z = [a ^ f.mul(z[i], b) for a, b in zip(z, basis[i])]
    return len(basis)


def check_two_levels(code):
    # Two inner groups over a 4-word subcode. Use a seed which misses each
    # of the three nonzero differences in turn. Every pair has a common hit.
    words = [code[j] for j in (0, 1, 2, 3)]
    check(all(x ^ y in words for x, y in product(words, repeat=2)), "subcode")
    inner = GF(0x83)
    masks = {}
    for a in range(inner.q):
        for b in range(inner.q):
            h = sum(inner.tr[inner.mul(b, inner.pow(a, j))] << j for j in range(16))
            missed = tuple(w for w in words[1:] if not bucket_or(w, h))
            if len(missed) == 1:
                masks[missed[0]] = h
        if len(masks) == 3:
            break
    check(len(masks) == 3, "three distinct individual misses")
    f = GF(0x11D)
    v = [f.exp[17], f.exp[34]]
    params = [1 ^ f.pow(x, -1) for x in v]
    # A tiny outer alphabet of two codewords in three groups, one per mask.
    # C0 is a Boolean-data slice of the literal-table proof. At a true
    # substitution its correction cancels the product on the equality union.
    all_words = list(product(words, repeat=2))
    raw_ranks = []
    for active in range(4):
        z = f.prod(v[j] for j in bits(active)) if active else 0
        matrix = [[0]*128 for _ in range(128)]
        for ix, x in enumerate(all_words):
            for iy, y in enumerate(all_words):
                delta = [a ^ b for a, b in zip(x, y)]
                pat = sum(int(bool(w)) << j for j, w in enumerate(delta))
                values = []
                for h in masks.values():
                    factors = [1 ^ f.mul(t, bucket_or(w, h)) for w, t in zip(delta, params)]
                    values.append(1 ^ f.mul(z, f.prod(factors)))
                if active and active == pat:
                    check(0 in values, "inner point killed no mask")
                block = []
                for l in range(8):
                    row = []
                    for r in range(8):
                        eq = 7 ^ l ^ r
                        union = int(bool(eq))
                        prod_y = f.prod(1 ^ values[j] for j in bits(eq))
                        c0 = (1 ^ union) ^ prod_y
                        check(z or not c0, "zero Boolean pivot")
                        # Outer (5) OR is exactly the complement on the code.
                        actual = c0 ^ 1 ^ prod_y ^ (1 ^ union)
                        check(actual == 1, "two-level slice identity")
                        wp = f.mul(union, 1 ^ c0)
                        row.append(wp)
                        if active == pat:
                            matrix[8*ix + l][8*iy + r] = wp
                    block.append(row)
                if active == pat:
                    bound = 4 if active else 8
                    check(finite_rank(f, block) <= bound, "outer rank after mask zero")
        raw_ranks.append(finite_rank(f, matrix))
    check(raw_ranks[0] >= 112 and max(raw_ranks[1:]) < raw_ranks[0], "pattern ranks")
    print("two-level pattern ranks", raw_ranks)


def check_root_space():
    # Formal monomials in v_0,...,v_3. Include high powers and cancellations
    # in a non-monomial basis over the binary field.
    basis = [(0,), (0, 1), (2, 8), (1, 65536)]
    points = sorted(product((0, 1), repeat=4))[1:]
    count = 0
    for xs in combinations(points, 4):
        det = set()
        for perm in permutations(xs):
            for deg in product(*basis):
                term = tuple(sum(d * x[j] for d, x in zip(deg, perm)) for j in range(4))
                det.symmetric_difference_update((term,))
        top = tuple(sum(max(ds) * x[j] for ds, x in zip(basis, xs)) for j in range(4))
        check(det and max(det) == top, "formal determinant")
        count += 1
    # 3 free T coordinates and 2 pivots from one quadratic definition.
    # The 15-order subgroup is in GF(16), so the chosen points split in GF(256).
    f = GF(0x11D)
    v = [f.exp[17 * e] for e in (1, 2, 4)]
    t = [1 ^ f.pow(a, -1) for a in v]
    t.extend([t[0] ^ t[1], t[1] ^ t[2]])
    check(t[0] ^ t[1] ^ t[3] == t[1] ^ t[2] ^ t[4] == 0, "nullspace")
    zs = [f.prod(v[j] for j in bits(s)) for s in range(1, 8)]
    check(len(set(zs)) == 7, "distinct points")
    alphas = []
    for s, z in enumerate(zs, 1):
        roots = [u for u in range(f.q) if f.boolean(u) == z]
        check(len(roots) == 2 and roots[0] ^ roots[1] == 1, "separable pivot")
        alphas.append(roots[0])
        for u in roots:
            check(f.mul(f.boolean(u), f.prod(1 ^ t[j] for j in bits(s))) == 1, "vanishing mask")
    weights = [f.prod(f.mul(y, f.pow(x ^ y, -1)) for y in zs if x != y) for x in zs]
    for entry in range(64):
        c = [f.exp[(entry*19 + j*j) % 255] for j in range(7)]
        def evaluate(u):
            z = f.boolean(u)
            even = xsum(f.mul(coef, f.pow(z, j)) for j, coef in enumerate(c))
            odd = f.pow(z ^ t[0], 65536) ^ entry
            return even ^ f.mul(u, odd)
        samples = [f.mul(u ^ 1, evaluate(u)) ^ f.mul(u, evaluate(u ^ 1)) for u in alphas]
        check(xsum(f.mul(w, y) for w, y in zip(weights, samples)) == evaluate(0), "two-root recovery")
    print("formal evaluation minors", count, "two-root matrix entries", 64)


def check_extension_records():
    f = GF(0x11D)
    data = list(range(32))
    records = list(product((0, 1), repeat=4))
    indicators = {}
    for a, b in product(data, repeat=2):
        indicators[a, b] = tuple(parity(a & p) ^ parity(b & q)
                                 for p, q in zip((17, 2, 4, 8), (3, 5, 7, 27)))
    record_ranks = []
    for rec in records:
        rows = [sum(int(indicators[x, y] == rec) << y for y in data) for x in data]
        record_ranks.append(rank(rows))
    check(set(record_ranks) == {16}, "indicator rank")
    for u in (0, 1, 17, 109):
        def chain(bits4):
            a, b, c, d = bits4
            gate = f.mul(a ^ u, b ^ 37)
            child = f.mul(c ^ gate ^ u, d ^ gate ^ 71)
            return f.pow(gate, 17) ^ f.pow(child, 65537) ^ f.pow(f.boolean(child), 11)
        lookup = {r: chain(r) for r in records}
        for x, y in product(data, repeat=2):
            gate = f.mul(parity(x & 17) ^ parity(y & 3) ^ u, parity(x & 2) ^ parity(y & 5) ^ 37)
            child = f.mul(parity(x & 4) ^ parity(y & 7) ^ gate ^ u,
                          parity(x & 8) ^ parity(y & 27) ^ gate ^ 71)
            want = f.pow(gate, 17) ^ f.pow(child, 65537) ^ f.pow(f.boolean(child), 11)
            check(want == lookup[indicators[x, y]], "extension elimination")
    print("chained extension specializations", 4*len(data)**2)


def check_formal_control():
    # Sparse sets of monomials over F2. Variables x,y,u,T in this order.
    one = {(0, 0, 0, 0)}
    x, y, u, t = [{tuple(int(i == j) for i in range(4))} for j in range(4)]
    def mul(*polys):
        out = one
        for poly in polys:
            nxt = set()
            for a, b in product(out, poly):
                nxt.symmetric_difference_update((tuple(i + j for i, j in zip(a, b)),))
            out = nxt
        return out
    def boolean(poly):
        return mul(poly, poly) ^ poly
    eq = one ^ x ^ y
    f = mul(eq, one ^ mul(boolean(u), t))
    g = x ^ y
    residual = mul(one ^ f, one ^ g)
    check(residual and residual == boolean(x) ^ boolean(y) ^ mul(boolean(u), eq, eq, t),
          "formal prefix residual")
    # Pairs of root samples in a model with one group are not by themselves
    # a lower bound. The following exact nonlinear correction is small.
    def certificate(a, b, z1, z2, z3):
        return one ^ mul(one ^ a, one ^ b) ^ z1 ^ z2 ^ mul(z3, eq, eq, t)
    check(not certificate(*[set() for _ in range(5)]), "zero placeholders")
    check(certificate(f, g, boolean(x), boolean(y), boolean(u)) == one, "formal correction")
    print("prefix residual monomials", len(residual), "corrected identity verified")


def check_scale():
    # Integer log inequalities for the actual powers in the asymptotic proof.
    # No huge truth tables are constructed in this check.
    for power in (20, 24, 32, 48):
        n = 1 << power
        k = n*n
        c_log = n >> 16
        r = n**12
        qi = 4*n**7
        mo = r*qi*qi
        di, do = n**38, n**34
        check(mo < 64*n**26 and 32*mo*mo*do < (1 << 18)*n**86, "field sizes")
        check(4*n*n*mo*n**3 <= 2*n**32-1, "bad shift union")
        for groups, length, minimum in ((k, di, 1), (mo, do, n)):
            rho = (4*groups-1).bit_length()
            relative_loss = Fraction((rho-1)*2*power, k)
            check(relative_loss + Fraction(2*c_log, k) +
                  Fraction(1+c_log+4*n**30, length*minimum) <= Fraction(1, 32*n),
                  "rank slack")
        check(2*mo + n**45//64 <= r*do//(32*n), "outer rank")
        check(k*di + n**36 + 1 <= n**45//64, "all inner blocks")
        check(n*do + k + mo + n**36 + 1 <= di//(32*n), "proper terms")
        check(1 + c_log + 2*n + (4+4*n)*c_log < k//2 < k-2*n, "label count")
    print("integer parameter checks", 4)


def main():
    code = word_code()
    check_seeds(code)
    check_routing()
    check_general_proof(code)
    check_orders()
    check_matrices()
    check_two_levels(code)
    check_root_space()
    check_extension_records()
    check_formal_control()
    check_scale()
    print("Seam 40F PASS")


if __name__ == "__main__":
    main()
