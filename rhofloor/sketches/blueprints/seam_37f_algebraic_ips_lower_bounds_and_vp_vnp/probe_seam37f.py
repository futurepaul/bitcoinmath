#!/usr/bin/env python3
"""Exact finite checks for Seam 37F. No sampling and no numerical rank tests."""
if not __debug__:
    raise RuntimeError("Seam 37F needs assertions enabled")

from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def bit(a, i):
    return (a >> i) & 1


def submasks(mask):
    a = mask
    while True:
        yield a
        if not a:
            break
        a = (a - 1) & mask


# Field modes 0 for Q, prime for F_p, -1 for F_64 = F_2[u]/(u^6+u^3+1).
def binary_mul(a, b):
    out = 0
    while b:
        if b & 1:
            out ^= a
        a <<= 1
        if a & 64:
            a ^= 73
        b >>= 1
    return out


XT = [[binary_mul(i, j) for j in range(64)] for i in range(64)]
XI = [0] + [row.index(1) for row in XT[1:]]


def add(a, b, p):
    if p == -1:
        return a ^ b
    return (a + b) % p if p else a + b


def mul(a, b, p):
    if p == -1:
        return XT[a][b]
    return a * b % p if p else a * b


def inv(a, p):
    assert a
    if p == -1:
        return XI[a]
    return pow(a, -1, p) if p else Q(1, a)


def rank(rows, p=0):
    basis = {}
    for row in rows:
        v = [x % p for x in row] if p > 0 else list(row)
        for j in range(len(v)):
            if v[j] == 0:
                continue
            if j not in basis:
                d = inv(v[j], p)
                basis[j] = [mul(x, d, p) for x in v]
                break
            d = v[j] if p == -1 else -v[j]
            v = [add(x, mul(d, y, p), p) for x, y in zip(v, basis[j])]
    return len(basis)


def table(fn, a, b):
    return [[fn(x | y) for y in submasks(b)] for x in submasks(a)]


def rank_tests():
    counts = []
    for n, p, c in [(6, 0, 1), (6, 67, 1), (5, -1, 32)]:
        full = (1 << n) - 1
        values = [add(c, i, p) for i in range(full + 1)]
        assert len(set(values)) == 1 << n and 0 not in values
        rec = [inv(x, p) for x in values]
        checked = 0
        for live in submasks(full):
            for fixed in submasks(full ^ live):
                for a in submasks(live):
                    b = live ^ a
                    matrix = table(lambda x: rec[x | fixed], a, b)
                    assert rank(matrix, p) == 1 << min(a.bit_count(), b.bit_count())
                    checked += 1
        assert checked == 4**n
        counts.append(checked)
    # Repeated weights collapse the row space. Every square minor of a
    # distinct-label rational Cauchy matrix survives arbitrary row/column deletions.
    assert rank(table(lambda x: Q(1, 1 + x.bit_count()), 15, 240)) == 5
    for size in range(1, 5):
        for rows in combinations(range(4), size):
            for cols in combinations(range(4), size):
                assert rank([[Q(1, 1 + a + 4*b) for b in cols] for a in rows]) == size
    print("Cauchy subcube cuts Q, F67, F64", *counts, "| repeated weights 5/16")


# Sparse formal polynomials over Q. Keys are exponent tuples.
def plus(*polys):
    out = Counter()
    for f in polys:
        out.update(f)
    return {e: a for e, a in out.items() if a}


def scale(f, c):
    return {e: c*a for e, a in f.items() if c*a}


def times(f, g):
    out = Counter()
    for e, a in f.items():
        for d, b in g.items():
            out[tuple(i+j for i, j in zip(e, d))] += a*b
    return {e: a for e, a in out.items() if a}


def evaluate(f, point):
    total = 0
    for e, a in f.items():
        for x, i in zip(point, e):
            a *= x**i
        total += a
    return total


def variables(n):
    return [{tuple(int(i == j) for j in range(n)): 1} for i in range(n)]


def boolean_division(f, n):
    # x^d = x + (x^2-x)(1+...+x^(d-2)), for d >= 2.
    rem, quot = f, []
    for i in range(n):
        red, q = Counter(), Counter()
        for e, a in rem.items():
            def replace(j):
                return e[:i] + (j,) + e[i+1:]
            red[replace(min(1, e[i]))] += a
            for j in range(e[i]-1):
                q[replace(j)] += a
        quot.append(plus(q))
        rem = plus(red)
    return rem, quot


def multilinear(values, n):
    coeff = values[:]
    for i in range(n):
        for a in range(1 << n):
            if bit(a, i):
                coeff[a] -= coeff[a ^ (1 << i)]
    return {tuple(bit(a, i) for i in range(n)): v for a, v in enumerate(coeff) if v}


def affine_certificates():
    n = 4
    xs = variables(n)
    one = {(0,)*n: 1}
    bs = [plus(times(x, x), scale(x, -1)) for x in xs]
    # Conflicting unit clauses, the nonlinear OR shortcut and its formal repair.
    x, nx = xs[0], plus(one, scale(xs[0], -1))
    gate = plus(x, nx, scale(times(x, nx), -1))
    assert gate != one and plus(gate, scale(bs[0], -1)) == one
    for weights in ([1]*n, [1 << i for i in range(n)]):
        f = plus(one, *(scale(x, a) for x, a in zip(xs, weights)))
        cube = list(product((0, 1), repeat=n))
        values = sorted({evaluate(f, point) for point in cube})
        assert values == list(range(1, 1 + (n+1 if weights[1] == 1 else 1 << n)))
        # The univariate interpolant passes every Boolean test and fails formally.
        residual = one
        for v in values:
            residual = times(residual, plus(one, scale(f, Q(-1, v))))
        assert residual and all(evaluate(residual, b) == 0 for b in cube)
        rem, hs = boolean_division(residual, n)
        assert not rem and residual == plus(*(times(h, b) for h, b in zip(hs, bs)))
        for power in (1, 2):
            g = multilinear([Q(1, evaluate(f, tuple(bit(a, i) for i in range(n)))**power)
                             for a in range(1 << n)], n)
            main = times(f if power == 1 else times(f, f), g)
            rem, hs = boolean_division(plus(one, scale(main, -1)), n)
            assert not rem and plus(main, *(times(h, b) for h, b in zip(hs, bs))) == one
            # Exact IPS C=y^power*g+sum z_i*h_i. Power 2 defeats [y]C.
            for b in cube:
                v = evaluate(f, b)
                assert evaluate(g, b) * v**(power-1) == Q(1, v)
                for i, ai in enumerate(weights):
                    if b[i]:
                        continue
                    t = Q(-v, ai)
                    point = b[:i] + (t,) + b[i+1:]
                    assert evaluate(f, point) == 0 and t not in (0, 1)
                    h = evaluate(hs[i], point)
                    assert (t*t-t)*h == 1 and (t-1)*h == Q(1, t)
    print("formal IPS over Q | linear, square, OR, interpolation, all pivot identities OK")


def finite_field_controls():
    # In the prime field, a low-range affine f has a genuine small formal proof.
    for p in (2, 3, 5, 7):
        n = p - 2
        xs = variables(n)
        one = {(0,)*n: 1}
        f = plus(one, *xs)
        h = one
        for _ in range(p-1):
            h = times(h, f)
        residual = plus(one, scale(h, -1))
        rem, qs = boolean_division(residual, n)
        assert all(a % p == 0 for a in rem.values())
        bs = [plus(times(x, x), scale(x, -1)) for x in xs]
        assert plus(rem, *(times(q, b) for q, b in zip(qs, bs))) == residual
    # Over F2 the affine example with a live coefficient has a Boolean root.
    assert all(any((c ^ (a & x).bit_count() % 2) == 0 for x in range(16))
               for c in range(2) for a in range(1, 16))

    # Formal additive annihilator and Frobenius repair, incl. the smallest pivots.
    for n in range(1, 6):
        c = 1 << n
        coeff = [1]
        for a in range(1 << n):
            new = [0]*(len(coeff)+1)
            for j, v in enumerate(coeff):
                new[j] ^= XT[v][a]
                new[j+1] ^= v
            coeff = new
        assert len(coeff) == (1 << n) + 1
        assert all(not v or j.bit_count() == 1 for j, v in enumerate(coeff))

        def linearized(a):
            arr = []
            for j in range(n+1):
                arr.append(XT[coeff[1 << j]][a])
                a = XT[a][a]
            return arr

        def value(a):
            out = 0
            for v in linearized(a):
                out ^= v
            return out

        assert all((value(a) == 0) == (a < c) for a in range(64))
        assert all(value(c ^ a) == value(c) for a in range(c))
        assert all(value(a ^ b) == (value(a) ^ value(b))
                   for a in range(64) for b in range(64))
        for i in range(n):
            v = linearized(1 << i)
            h = [0]*n
            for j in range(1, n+1):
                for ell in range(j):
                    h[ell] ^= v[j]
            # Coefficient check after h(x^2+x) substitution, all degrees.
            assert h[-1] and [a ^ b for a, b in zip([0]+h, h+[0])] == v
        assert XT[value(c)][XI[value(c)]] == 1
    print("finite fields | Fermat, F2 collapse, formal width-2 Frobenius D=2..32 OK")


def walks(n):
    for signs in product((-1, 1), repeat=n):
        w = [0]
        for z in signs:
            w.append(w[-1] + z)
        yield w


def greedy(w, targets, k):
    j = 0
    for a in targets:
        while j < len(w) and abs(w[j]-a) > k:
            j += 1
        if j == len(w):
            return False
    return True


def walk_checks():
    # Greedy ordered hits allow equal times. Compare to all possible schedules.
    for w in walks(5):
        for t in product(range(-3, 4), repeat=3):
            possible = {0}
            for a in t:
                possible = {j for j, x in enumerate(w)
                            if abs(x-a) <= 1 and any(i <= j for i in possible)}
            assert greedy(w, t, 1) == bool(possible)
    # Exact first-passage transform at exp(-theta)=1/2, so sech(theta)=4/5.
    # For a bounded time equality includes the unfinished paths.
    for a in range(1, 8):
        active = Counter({0: 1})
        paid = 0
        for step in range(1, 41):
            nxt = Counter()
            for x, count in active.items():
                for y in (x-1, x+1):
                    nxt[y] += count
            weight = Q(2, 5)**step
            paid += weight*nxt.pop(a, 0)
            active = nxt
            unpaid = weight*sum(count * Q(2)**(x-a) for x, count in active.items())
            assert paid + unpaid == Q(1, 2**a)
    # Exact success counts and moment checks. Check the entropy slack using
    # 6e < 32 and ln(2) < 1.
    for k in range(1, 6):
        d = 64*k*k
        counts = [(d-2*i, comb(d, i)) for i in range(d+1)]
        assert sum(c*x*x for x, c in counts) == d*(1 << d)
        assert sum(c*x**4 for x, c in counts) == (3*d*d-2*d)*(1 << d)
        assert 16*sum(c for x, c in counts if abs(x) >= 4*k) >= 3*(1 << d)
    assert Q(26+5, 2**26) < Q(1, 2**18)
    # Endpoint offset words of length b+1 encoded by signed unit changes.
    for b in range(1, 5):
        for r in range(4):
            words = sum(sum(map(abs, changes)) <= r
                        for changes in product(range(-r, r+1), repeat=b+1))
            assert words <= comb(b+1+r, r)*(1 << r)
    print("walk checks | greedy schedules, stopped martingale, block moments, offsets OK")


def orders(lo, hi):
    if lo == hi:
        yield (lo,)
    else:
        for order in orders(lo+1, hi):
            yield order + (lo,)
        for order in orders(lo, hi-1):
            yield order + (hi,)


def cuts(order, coloring, k):
    discrepancy = mask = 0
    out = []
    for i in order:
        mask |= 1 << i
        discrepancy += 2*bit(coloring, i)-1
        if abs(discrepancy) == k:
            out.append(mask)
            discrepancy = 0
    return tuple(out)


def two_walk_min(w, v, k):
    # Independent dynamic program over all interleavings and reset levels.
    best = {(0, 0): {0: 0}}
    for i in range(len(w)):
        for j in range(len(v)):
            if not i+j:
                continue
            opts = {}
            for src in ((i-1, j), (i, j-1)):
                for anchor, cost in best.get(src, {}).items():
                    gap = w[i]-v[j]
                    assert abs(gap-anchor) <= k
                    hit = int(abs(gap-anchor) == k)
                    nxt = gap if hit else anchor
                    opts[nxt] = min(opts.get(nxt, 10**6), cost+hit)
            best[i, j] = opts
    return min(best[len(w)-1, len(v)-1].values())


def minimum_resets(n, coloring, k):
    def path(indices, direction):
        w = [0]
        for i in indices:
            w.append(w[-1] + direction*(2*bit(coloring, i)-1))
        return w
    return min(two_walk_min(path(range(j-1, -1, -1), 1),
                            path(range(j, n), -1), k) for j in range(n+1))


def check_chains():
    dist = {}
    for n in (4, 6, 8, 10):
        paths = tuple(orders(0, n-1))
        assert len(set(paths)) == 2**(n-1)
        hist = Counter()
        for a in range(1 << n):
            if a.bit_count() != n//2:
                continue
            mins = []
            for k in (1, 2, 3):
                r = min(len(cuts(order, a, k)) for order in paths)
                assert r == minimum_resets(n, a, k)
                mins.append(r)
            hist[mins[1]] += 1
            assert mins[0] == n
        dist[n] = dict(sorted(hist.items()))
    print("minimum resets at k=2, all balanced colorings", dist)


def check_factorization():
    # One vertex per interval. Every path may choose either end. After a
    # parameter specialization each edge is univariate in its added variable.
    n, k, p = 8, 2, 257
    paths = list(orders(0, n-1))
    full = (1 << n)-1
    a = max((x for x in range(1 << n) if x.bit_count() == n//2),
            key=lambda x: minimum_resets(n, x, k))
    r = minimum_resets(n, a, k)
    assert r >= 2
    groups = defaultdict(list)
    for order in paths:
        groups[cuts(order, a, k)[:r]].append(order)

    # Degree 2 in t altogether, concentrated in the first and last edges.
    def path_value(order, x, t, begin=0, end=n):
        mask = sum(1 << i for i in order[:begin])
        v = 1
        for j in range(begin, end):
            i = order[j]
            u = bit(x, i)
            d = 3 + mask + i + (i+1)*u**3
            if j in (0, n-1):
                d += (1+i+u)*t
            v = v*d % p
            mask |= 1 << i
        return v

    total = [0]*(1 << n)
    for boundaries, group in groups.items():
        indices = (0,) + tuple(m.bit_count() for m in boundaries) + (n,)
        pieces = [(i, j, {o[i:j] for o in group}) for i, j in zip(indices, indices[1:])]
        choices = 1
        for _, _, options in pieces:
            choices *= len(options)
        assert choices == len(group)
        values = []
        for t in range(3):
            vals = []
            for x in range(1 << n):
                direct = sum(path_value(o, x, t) for o in group) % p
                by_parts = 1
                for i, j, options in pieces:
                    seg = sum(path_value(group[0][:i]+opt, x, t, i, j) for opt in options)
                    by_parts = by_parts*seg % p
                assert direct == by_parts
                vals.append(direct)
            assert rank(table(vals.__getitem__, a, full ^ a), p) <= 1 << ((n-r*k)//2)
            values.append(vals)
        interpolated = []
        for x in range(1 << n):
            f = 1+x
            d1 = values[1][x] - values[0][x]
            d2 = (values[2][x] - values[0][x])*inv(2, p)
            g = ((2-f)*d1 + (f-1)*d2) % p
            assert (values[0][x]+f*g) % p == sum(path_value(o, x, f) for o in group) % p
            interpolated.append(g)
            total[x] = (total[x]+g) % p
        assert rank(table(interpolated.__getitem__, a, full ^ a), p) <= 4 << ((n-r*k)//2)
    print("interval program F257 | paths, cuts, groups, divided rank", len(paths), r,
          len(groups), rank(table(total.__getitem__, a, full ^ a), p))


def prefix_matchings():
    # Enumerate all balanced sign words. Check the open pairs that a
    # width-2^k program needs, and full rank of each resulting product.
    n = 8
    for a in range(1 << n):
        if a.bit_count() != n//2:
            continue
        pairs, stack, k = [], [], 0
        for i in range(n):
            if stack and bit(a, stack[-1]) != bit(a, i):
                pairs.append((stack.pop(), i))
            else:
                stack.append(i)
            assert len(stack) == abs(2*(a & ((1 << (i+1))-1)).bit_count() - (i+1))
            k = max(k, len(stack))
        assert not stack

        def witness(x):
            return 1 << sum(bit(x, i)*bit(x, j) for i, j in pairs)

        assert rank(table(witness, a, a ^ ((1 << n)-1)), 2) == 1 << (n//2)
        for i in range(1, n):
            prefix = (1 << i)-1
            assert rank(table(witness, prefix, prefix ^ ((1 << n)-1)), 2) <= 1 << k
    # Count bridges that stay within [-k,k] by two different methods.
    for k in range(1, 5):
        counts = Counter({0: 1})
        for _ in range(n):
            nxt = Counter()
            for x, m in counts.items():
                for d in (-1, 1):
                    if abs(x+d) <= k:
                        nxt[x+d] += m
            counts = nxt
        assert counts[0] == sum(w[-1] == 0 and max(map(abs, w)) <= k for w in walks(n))
    print("prefix covers | all n=8 balanced words, F2 witness ranks and bridges OK")


def repeated_reads():
    # A repeated input couples different segments before conditioning.
    # After specialization the ordinary variables occur exactly once.
    p, n = 257, 8
    full = (1 << n)-1
    for exceptional in (1, 5, 96):
        rest = full ^ exceptional
        inds = [i for i in range(n) if bit(rest, i)]

        def term(x, t):
            out = 1
            for j, i in enumerate(inds):
                a = 1 + (x & exceptional)
                u = bit(x, i)
                out = out*(a**2 + (a+j)*u + (1+u)*t) % p
            return out

        # Interpolate the entire divided difference, not a coefficient.
        d = len(inds)
        for split in (0b01010101, 0b00001111, 0b10000111):
            answer = [0]*(1 << n)
            assert rank(table(lambda x: inv(x+1, p), split, full ^ split), p) == 16
            for t in range(1, d+1):
                def lagrange(x):
                    v = inv(t, p)
                    for j in range(1, d+1):
                        if t != j:
                            v = v*(x+1-j)*inv((t-j) % p, p) % p
                    return v

                assert rank(table(lagrange, split, full ^ split), p) <= d
                cols = [0]*(1 << n)
                for value in submasks(exceptional):
                    v = [term((x & rest) | value, t) if x & exceptional == value else 0
                         for x in range(1 << n)]
                    assert rank(table(v.__getitem__, split, full ^ split), p) <= 1
                    cols = [(u+w) % p for u, w in zip(cols, v)]
                assert cols == [term(x, t) for x in range(1 << n)]
                assert rank(table(cols.__getitem__, split, full ^ split), p) <= (
                    1 << exceptional.bit_count())
                for x, y in enumerate(cols):
                    answer[x] = (answer[x]+lagrange(x)*(y-term(x, 0))) % p
            for x, y in enumerate(answer):
                assert (y*(x+1) + term(x, 0)) % p == term(x, x+1)
    print("repeated reads | F257 assignment expansion and interpolated tables OK")


if __name__ == "__main__":
    rank_tests()
    affine_certificates()
    finite_field_controls()
    walk_checks()
    check_chains()
    check_factorization()
    prefix_matchings()
    repeated_reads()
    print("Seam 37F PASS")
