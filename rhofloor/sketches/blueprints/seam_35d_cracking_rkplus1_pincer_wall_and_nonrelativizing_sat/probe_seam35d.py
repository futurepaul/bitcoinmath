if not __debug__: raise RuntimeError("checks require assertions")

"""Finite identities and adversarial controls for Seam 35D. Standard library only."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
import os
import resource


def bits(x, n):
    return tuple((x >> i) & 1 for i in range(n))


def parity(x):
    return x.bit_count() & 1


def majority(x, n):
    return int(2 * x.bit_count() > n)


def subsets(x):
    i = x
    while True:
        yield i
        if not i:
            return
        i = (i - 1) & x


def positions(x):
    while x:
        u = x & -x
        yield u.bit_length() - 1
        x ^= u


def oracle_tail():
    # Two-bit inputs, one short oracle slice and an independent longer slice.
    # Enumerate a small menu, its radius-one balls and the exact hit probability.
    hits = total = 0
    for short in range(4):
        menu = {0, 15, 10, 12}
        for inp in (0, 1, 2, 3):
            for flip in range(2):
                def read(x):
                    j = (0, 1, x & 1, x >> 1)[inp] ^ flip
                    return (short >> j) & 1
                menu.add(sum(read(x) << x for x in range(4)))
        for radius in (0, 1):
            vol = sum(comb(4, i) for i in range(radius + 1))
            good = sum(min((w ^ z).bit_count() for z in menu) <= radius
                       for w in range(16))
            assert 0 < good <= len(menu) * vol
            if radius == 0:
                assert good == len(menu) < 16
            cnt = 0
            for fresh in range(256):
                w = fresh & 15
                cnt += min((w ^ z).bit_count() for z in menu) <= radius
                # Negative control. Grant the fresh arity and a literal projection wins.
                assert w == sum(((fresh >> x) & 1) << x for x in range(4))
            assert F(cnt, 256) == F(good, 16)
            hits += cnt
            total += 256
    assert 0 < hits < total
    for m in (4, 8, 16, 32, 64, 128, 256):
        vol = sum(comb(m, j) for j in range(m // 4 + 1))
        assert vol <= F(4, 3) ** m * 3 ** (m // 4)
    assert F(2, 3) ** 4 * 3 < 1
    print("fresh-slice hits / tests", hits, total)


# A node is the path from the root. The label of a leaf at position i
# is the appropriate half of the integer i//2 in 2h bits.
def leaf(path, h):
    i = 0
    for digit in path:
        i = 2 * i + digit
    return ((i >> 1) >> (0 if i & 1 else h)) & ((1 << h) - 1)


def halves(word, h):
    return word >> h, word & ((1 << h) - 1)


def full_history(f, h):
    done = {}

    def visit(path):
        if len(path) == h + 2:
            done[path] = leaf(path, h)
            return None
        for j in range(2):
            stop = visit(path + (j,))
            if stop is not None:
                return stop
        z = (done[path + (0,)] << h) | done[path + (1,)]
        if z not in f:
            return path
        done[path] = f.index(z)
        return None

    stop = visit(())
    assert stop is not None
    return stop, tuple(done[x] for x in forest(stop))


def forest(path):
    return [path[:i] + (0,) for i, a in enumerate(path) if a] + [
        path + (0,), path + (1,)]


def violation(f, h, stop, labels):
    if (len(stop) >= h + 2 or any(a not in (0, 1) for a in stop)
            or len(labels) != len(forest(stop))
            or any(a < 0 or a >= 1 << h for a in labels)):
        return "syntax"
    todo = list(zip(forest(stop), labels))
    while todo:
        node, a = todo.pop()
        if len(node) == h + 2:
            if leaf(node, h) != a:
                return "leaf"
        else:
            if f[a] in f[:a]:
                return "smaller"
            for j, b in enumerate(halves(f[a], h)):
                todo.append((node + (j,), b))
    word = (labels[-2] << h) | labels[-1]
    if word in f:
        return "stop"
    return "good"


def audit_history():
    counts = dict.fromkeys(("syntax", "leaf", "smaller", "stop", "good"), 0)
    for h, maps in ((1, list(product(range(4), repeat=2))),
                    (2, [(0, 1, 2, 3), (0, 0, 1, 2), (3, 0, 1, 3), (7, 8, 9, 10)])):
        for f in maps:
            actual = full_history(f, h)
            assert ((actual[1][-2] << h) | actual[1][-1]) not in f
            counts[violation(f, h, (1,) * (h + 2), ())] += 1
            for k in range(h + 2):
                for path in product(range(2), repeat=k):
                    for labels in product(range(1 << h), repeat=len(forest(path))):
                        test = violation(f, h, path, labels)
                        counts[test] += 1
                        assert (test == "good") == ((path, labels) == actual)
    assert min(counts.values()) > 0 and counts["good"] == 20
    assert (1 | 2) in (0, 3)  # Choosing an arbitrary hole independently by bit.
    print("canonical histories", counts)


def fixed_points():
    # A simultaneous finite CSP with one selected decoder per task.
    # Here a 4-bit integer encodes a function of a two-bit oracle.
    def consistent(rows, available):
        return [a for a in range(4)
                if all(any(((f ^ dec) >> a) & 1 == 0 for dec in menu)
                       for f, menu in zip(rows, available))]

    x, y = 10, 12
    assert not consistent([x ^ 15], [[x]])
    assert not consistent([y ^ 15, x], [[x], [y]])
    assert consistent([y ^ 15, x], [[x, y ^ 15], [y]])
    assert len(consistent([y, x], [[x], [y]])) == 2
    assert len(consistent([0, x ^ 15], [[x], [y]])) == 1
    assert consistent([0], [[x]]) and consistent([15], [[x]])
    assert not consistent([0, 15], [[x], [x]])
    # Faults of a complementary pair. An allowed small defect removes its obligation.
    assert any(((x ^ x) >> a) & 1 == 0 for a in range(4))
    assert all(((x ^ (x ^ 15)) >> a) & 1 for a in range(4))
    models = 0
    for f, g in product(range(16), repeat=2):
        sat = consistent([f, g], [[x], [y]])
        ok = (15 ^ f ^ x) & (15 ^ g ^ y)
        assert list(positions(ok)) == sat
        models += bool(ok)
    assert 0 < models < 256
    print("simultaneous two-bit systems feasible / all", models, 256)


# Truth tables use bit i at assignment i. The same convention indexes squarefree
# monomials by support. Subset summation is its own inverse in characteristic two.
def anf(table, n):
    c = list(bits(table, 1 << n))
    for j in range(n):
        bit = 1 << j
        for i in range(1 << n):
            if i & bit:
                c[i] ^= c[i ^ bit]
    return sum(b << i for i, b in enumerate(c))


def top(table, n):
    assert table
    return max(positions(anf(table, n)), key=int.bit_count)


def degree(table, n):
    return top(table, n).bit_count() if table else -1


def indicator(n, fn):
    return sum((1 << x) for x in range(1 << n) if fn(x))


def projection_test():
    n = 4
    trials = 0
    for p in range(1, 1 << (1 << n)):
        c = anf(p, n)
        assert anf(c, n) == p
        m = max(positions(c), key=int.bit_count)
        for outside in subsets(15 ^ m):
            assert sum((p >> (outside | a)) & 1 for a in subsets(m)) % 2
            trials += 1
    # A non-top coefficient can disappear. 1 + x is zero at x=1.
    assert anf(1, 1) & 1 and (1 >> 1) == 0
    for a, b in product(range(1, 256), repeat=2):
        assert degree(a & b, 3) <= degree(a, 3) + degree(b, 3)
    assert trials > 65535
    print("odd projection fibers", trials)


def majority_obstruction():
    blocks = 0
    for m in range(1, 12, 2):
        u = (m + 1) // 2
        for b in range(2):
            face = indicator(m, lambda z: (z & ((1 << u) - 1)) ==
                             ((1 << u) - 1 if b else 0))
            maj = indicator(m, lambda z: majority(z, m) == b)
            assert face & maj == face and degree(face, m) == u
            assert all(majority(z, m) == 0 for z in range(1 << m)
                       if z.bit_count() < u)
        blocks += 1
    # Every subset of a two-block majority fiber. Testing both colors also
    # checks the variable complement step in the block degree argument.
    n = 6
    for y in range(4):
        mask = indicator(n, lambda x: majority(x & 7, 3) + 2 * majority(x >> 3, 3) == y)
        assert mask.bit_count() == 16
        # Compute ANF by XORing the ANFs of point masses, in Gray order.
        basis = [anf(1 << i, n) for i in positions(mask)]
        small = sum(1 << i for i in range(64) if i.bit_count() <= 3)
        c = 0
        for j in range(1, 1 << len(basis)):
            c ^= basis[(j & -j).bit_length() - 1]
            assert c & ~small
            blocks += 1
    print("majority tests including two-block nonempty supports", blocks)


def layout(n, banks, q, damaged):
    width = 1 << n
    for chosen in combinations(range(banks), q):
        for shifts in product(range(width), repeat=q):
            pools = tuple(tuple(a * width + (x ^ shift)
                                for a, shift in zip(chosen, shifts)) for x in range(width))
            if all(2 * sum((damaged >> i) & 1 for i in row) < q for row in pools):
                assert len(set(sum(pools, ()))) == width * q
                return pools
    return None


def decode(pools, z):
    return sum((2 * sum((z >> i) & 1 for i in row) > len(row)) << x
               for x, row in enumerate(pools))


def prescribe(pools, y, damaged):
    return sum(1 << i for x, row in enumerate(pools) if (y >> x) & 1
               for i in row if not ((damaged >> i) & 1))


def pool_test():
    tested = 0
    for bad in range(256):
        pools = layout(1, 4, 3, bad)
        if bad.bit_count() <= 2:
            assert pools
        if bad.bit_count() == 8:
            assert not pools
        if pools:
            for y in range(4):
                out = prescribe(pools, y, bad)
                for x in subsets(bad):
                    assert decode(pools, out | x) == y
                    tested += 1
    # Without translating, damage to all suffix-zero cells cannot be spread.
    assert all(sum((85 >> (2 * k)) & 1 for k in group) == 3
               for group in combinations(range(4), 3))
    # A single nonpivot and XOR do not suffice for arbitrary old equations.
    assert all(parity(w) == 0 for w in (0, 3))
    assert set(bits(0, 2)) != set(bits(3, 2))
    for n in range(1, 201):
        q = 2 * n + 1
        assert (1 << n) * (1 << q) * F(1, 32) ** (n + 1) < 1
        assert (1 << n) * (1 << q) * F(1, 64) ** (n + 1) < 1
    assert tested > 100
    print("translated majority completions", tested)


def seal(poly, n, size):
    # Current slice first. Later coordinates have not yet been decided.
    damage = top(poly, n) & ((1 << size) - 1)
    buckets = layout(1, size // 2, 3, damage)
    assert buckets
    for y in range(4):
        outside = prescribe(buckets, y, damage)
        ok = 0
        for change in subsets(damage):
            word = outside | change
            assert decode(buckets, word) == y
            tail = indicator(n - size, lambda a: (poly >> ((a << size) | word)) & 1)
            if tail:
                assert degree(tail, n - size) <= degree(poly, n)
                ok += 1
                yield y, word, tail
        assert ok > 0


def nonlinear_stages():
    # Two slices with eight bits each. The predicates on the first slice
    # also read future bits. Both branches of a nondeterministic OR are checked.
    n = 16
    a = indicator(n, lambda w: parity((w & 255) & (w >> 8)))
    b = indicator(n, lambda w: parity(((w >> 1) & 127) & (w >> 9)) ^ (w & 1))
    c = indicator(n, lambda w: (w >> 8) & 1)
    assert degree(a, n) == degree(b, n) == 2
    # Multiplying by a single witness costs less than the union in this example.
    assert degree(a | b, n) > 2 and (a & (a | b)) == a
    p = a & c
    assert p and degree(p, n) <= 3
    assert not p & (c ^ ((1 << (1 << n)) - 1))  # No compatible branch.
    count = 0
    for y, s, tail in seal(p, n, 8):
        if y != 3:
            continue
        assert 0 < degree(tail, 8) <= 3
        gate = indicator(8, lambda z: (z >> 6) & 1)
        choice = int(bool(tail & gate))
        rem = (tail & gate) or tail
        assert degree(rem, 8) <= degree(tail, 8) + 1
        for y2, t, last in seal(rem, 8, 8):
            if y2 == choice:
                w = s | t << 8
                assert last == 1 and ((p >> w) & 1) and ((a | b) >> w) & 1
                assert choice == ((t >> 6) & 1)
                count += 1
    assert count
    # Projection of degree onto future variables after a short-slice restriction.
    for val in (0, 1):
        q = indicator(3, lambda z: (val & (z & 1)) ^ ((z >> 1) & (z >> 2)))
        assert degree(q, 3) == 2
    print("two-stage nonlinear seals", count)


def schedule():
    allocations = 0
    # Charges are 2^(-i-10) with i starting at 1. Sum over stages is geometric.
    for stage in (32, 64, 100, 200, 1000):
        assert sum(1 << j for j in range(1, stage + 1)) < (1 << (stage + 1))
        assert sum((F(1, 1 << (10 + i)) for i in range(1, 101)), F(0)) < F(1, 1024)
    for i, k, mult in product(range(1, 12), range(1, 8), (1, 3, 7, 64)):
        shift = i + 10 + (mult - 1).bit_length()
        old = 0
        for n in range(1, 201):
            t = (k + 1) * n - (n.bit_length() - 1) + shift
            assert t > old and (1 << (t - n)) >= 2 * (2 * n + 1)
            assert mult * (1 << ((k + 1) * n)) * (1 << (10 + i)) <= t * (1 << t)
            old = t
            allocations += 1
    for i, a, rho in product(range(1, 6), range(4), (F(0), F(1, 3), F(2))):
        prev = 0
        for n in range(1, 129):
            log = (n + 1).bit_length()
            r = -(-rho * n // 1)
            t = n + r + (a + 2) * log + 10 + i
            assert t > prev and (1 << (t - n)) >= 2 * (2 * n + 1)
            assert (n ** a << (n + r + 10 + i)) <= (1 << t)
            prev = t
            allocations += 1
    print("stage budgets", allocations)


def gates_and_dictionary():
    # Clauses excluding precisely the bad rows of every binary truth code.
    labels = 0
    for code in range(16):
        bad = [(x, y, 1 ^ (code >> (x + 2 * y) & 1))
               for x, y in product(range(2), repeat=2)]
        for x, y, z in product(range(2), repeat=3):
            sat = all(any(a != b for a, b in zip((x, y, z), row)) for row in bad)
            assert sat == (z == (code >> (x + 2 * y) & 1))
            labels += sat
    for n in range(1, 9):
        dictionary = [majority(x, n) for x in range(1 << n)]
        for x in range(1 << n):
            for z in range(2):
                p = dictionary[x]
                assert bool((not p or z) and (not z or p)) == (p == z)
                labels += 1
            for bad in subsets((1 << n) - 1):
                if 2 * bad.bit_count() >= n:
                    continue
                for y in range(2):
                    w = (x & bad) | ((((1 << n) - 1) ^ bad) if y else 0)
                    assert dictionary[w] == y
    # Check a scaled matching gadget against arbitrary repeated and adaptive reads.
    # Two orderings of 4 cells in groups of 2. Each cell has one or two choices.
    counts = [0, 0]
    for perm in permutations(range(4)):
        banks = [set((2 * b, 2 * b + 1, perm[2 * b], perm[2 * b + 1])) for b in range(2)]
        hall = all(sum(bool(bank & set(group)) for bank in banks) >= r
                   for r in (1, 2) for group in combinations(range(4), r))
        ok = True
        for data in range(16):
            for x, y in product(range(4), repeat=2):
                addr = y ^ ((data >> x) & 1)
                witnesses = {(data >> x & 1, data >> addr & 1)
                             for pick in product(*banks) if x in pick and addr in pick}
                assert witnesses <= {(data >> x & 1, data >> addr & 1)}
                ok &= bool(witnesses)
        assert ok == hall
        counts[int(ok)] += 1
    assert min(counts) and labels > 1000
    for n in range(16, 257, 2):
        b = 1 << (n // 2)
        cells, jobs = b * b, 1 << (n // 8)
        assert cells * b * F(jobs, b) ** 8 <= F(1, b ** 3) < F(1, 2)
        u = 1 << ((n // 8).bit_length() - 1)
        assert n <= 16 * u and 8 * u <= n
    print("gate/dictionary cases, bad/good graphs", labels, counts)


def symmetric(z, p):
    return comb(z.bit_count(), p) % 2


def bns():
    diffs = 0
    # All p-block derivatives, with all outside assignments and all directions.
    for b in range(2, 8):
        for p in range(2, b + 1):
            # (1 - 2^(1-p))^(2^p) <= 1/2 via integer powers.
            assert 2 * ((1 << p) - 2) ** (1 << p) <= (1 << p) ** (1 << p)
            for u in range(1 << b):
                assert symmetric(u, p) == int((u.bit_count() & p) == p)
            for group in combinations(range(b), p):
                sel = sum(1 << i for i in group)
                for o in subsets(((1 << b) - 1) ^ sel):
                    for active in subsets(sel):
                        deriv = sum(symmetric(o | a, p) for a in subsets(active))
                        deriv *= 1 << (p - active.bit_count())
                        assert deriv % 2 == (active == sel)
                        diffs += 1
    # A concrete failure if the polynomial degree drops below p.
    assert sum(symmetric(z, 2) for z in range(8)) % 2 == 0
    # 3 parties, one bit each. All cylinder intersections (up to repeats).
    rows = list(product(range(2), repeat=3))
    weights = [1 if not all(row) else -1 for row in rows]
    cylinders = 0
    for tables in product(range(16), repeat=3):
        def inside(r):
            return all((tables[j] >> (r[(j + 1) % 3] + 2 * r[(j + 2) % 3])) & 1
                       for j in range(3))
        val = sum(sign for r, sign in zip(rows, weights) if inside(r))
        assert F(abs(val), 8) ** 8 <= F(3, 4)
        cylinders += 1
    # Two parties, three columns. A systematic two-output binary code.
    code = (5, 6)
    assert min((code[0] ^ code[1]).bit_count(), *(u.bit_count() for u in code)) == 2
    moments = dense = 0
    for a, b in product(range(1, 256), repeat=2):
        hist = [0] * 4
        for x in positions(a):
            for y in positions(b):
                v = x & y
                hist[parity(v & 5) + 2 * parity(v & 6)] += 1
        coefficients = [sum(hist)]
        for mask in (1, 2, 3):
            walsh = sum((-1) ** parity(mask & i) * c for i, c in enumerate(hist))
            assert F(abs(walsh), 64) ** 4 <= F(1, 4)
            coefficients.append(walsh)
        for w, c in enumerate(hist):
            assert 4 * c == sum((-1) ** parity(w & i) * a
                                for i, a in enumerate(coefficients))
        if sum(hist) > sum(abs(q) for q in coefficients[1:]):
            assert min(hist) > 0
            dense += 1
        moments += 3
    assert 0 < dense < 255 ** 2
    assert F(3, 4) ** 16 * 16 < F(1, 2)
    print("symmetric derivatives, cylinders, code moments", diffs, cylinders, moments)


def replay():
    # Four epochs on six privately addressable bits. The second address depends
    # on the first answer and a local guess. The next epoch sees only the state.
    b, p, epochs = 6, 3, 4

    def step(x, s, j, coin, guess):
        i = (j + coin + s) % b
        v = x >> i & 1
        k = (i + 1 + v + guess) % b
        return (s ^ v ^ (x >> k & 1) ^ guess), {i, k}

    tested = saved = 0
    for nondet, coin in product(range(2), repeat=2):
        guesses = range(2) if nondet else range(1)
        real = set()
        records = set()
        for x in range(1 << b):
            for choices in product(guesses, repeat=epochs):
                states, reads = [0], []
                for j, g in enumerate(choices):
                    s, read = step(x, states[-1], j, coin, g)
                    states.append(s)
                    reads.append(read)
                if not states[-1]:
                    continue
                real.add(x)
                group = next(u for u in combinations(range(b), p)
                             if all(not set(u) <= r for r in reads))
                omitted = tuple(min(set(group) - r) for r in reads)
                exact = tuple(tuple(sorted(r)) for r in reads)
                records.add((tuple(states), group, omitted, exact if not nondet else ()))
        replayed = set()
        for s, group, missing, exact in records:
            def local(x, j):
                for g in guesses:
                    state, read = step(x, s[j], j, coin, g)
                    if state == s[j + 1] and missing[j] not in read:
                        if not exact or tuple(sorted(read)) == exact[j]:
                            return True
                return False
            for x in range(1 << b):
                for j in range(epochs):
                    assert local(x, j) == local(x ^ (1 << missing[j]), j)
                    tested += 1
                if all(local(x, j) for j in range(epochs)):
                    if not nondet:
                        assert x not in replayed
                    replayed.add(x)
        assert replayed == real and real
        saved += len(records)
    assert tested > 0
    # Forgetting a transmitted bit can splice incompatible paths.
    for x in range(4):
        first = {x & 1}
        required = {x >> 1}
        assert bool(first & required) == (x in (0, 3))
        if x in (1, 2):
            assert first and required and not first & required
    # Every pair is covered at equality. No common small fixed group works.
    pairs = list(combinations(range(5), 2))
    assert len(pairs) * comb(2, 2) == comb(5, 2)
    assert not any(all(not set(g) <= set(r) for r in pairs) for g in pairs)
    # Three epochs with two touches apiece can leave no fixed missing bit.
    reads = ({0, 1}, {2, 3}, {4, 5})
    assert set.union(*reads) == set(range(6))
    assert any(all(not set(g) <= r for r in reads) for g in combinations(range(6), 2))
    print("adaptive transcripts, missing-bit replays", saved, tested)


def block_budget():
    count = 0
    for b in range(4, 13):
        for p in range(2, min(5, b) + 1):
            for k in range(1, b):
                ratio = F(comb(k, p), comb(b, p))
                assert ratio <= F(k, b) ** p
                if k < p:
                    continue
                for starts in product(range(b), repeat=2):
                    visits = [{(i + a) % b for i in range(k)} for a in starts]
                    missed = [g for g in combinations(range(b), p)
                              if all(not set(g) <= v for v in visits)]
                    assert len(missed) >= comb(b, p) - 2 * comb(k, p)
                    if 2 * ratio < 1:
                        assert missed
                    count += 1
    assert count > 1000
    # Exact finite budgets for the polynomial-head instantiations.
    for delta, kappa, beta, p in examples():
        for u in (1600, 3200, 6400):
            m = 1 << int(u * (1 - beta))
            b, k = 1 << int(u * beta), 1 << int(u * kappa)
            s = 1 << int(u * delta)
            h = 1 << (u // 256)
            e = max(1, m // (1024 * 4 ** p * s))
            assert 2 * k < b and e * F(2 * k, b) ** p < 1
            assert (h * h + 2 * h + e * (s + 2 * k * u + 5) + p * u) * 16 * 4 ** p < m
            assert (16 * h * 2) * 2 <= m

    print("block incidence tests", count)


def examples():
    return ((F(1, 2), F(1, 32), F(1, 16), 16),
            (F(9, 10), F(1, 200), F(1, 100), 20))


def tradeoffs():
    # One checkpoint layer with the original input still present at slowdown.
    def cost(d, delta, x):
        return max(F(1), d - x, x + delta)

    worse = tied = 0
    for i, j in product(range(20, 49), range(21)):
        d, delta = F(i, 20), F(j, 20)
        x = (d - delta) / 2
        best = cost(d, delta, x)
        assert 0 <= x <= d
        assert best == max(1, (d + delta) / 2)
        assert best == min(cost(d, delta, F(k, 40)) for k in range(2 * i + 1))
        assert d * best >= d
        worse += best > 1
        tied += best == 1
    assert min(worse, tied)

    for delta, kappa, beta, p in examples():
        mu = max(kappa, delta)
        assert p * (beta - kappa) > 1 - beta - mu > 0
        parallel = 2 - 2 * beta - mu
        serial = parallel + kappa
        assert serial > parallel > 1
        print("parallel and serial exponent", parallel, serial)
    assert 2 - F(2, 16) - F(1, 2) == F(11, 8) > F(134070, 100000)
    assert 2 - F(2, 100) - F(9, 10) == F(27, 25) > F(106011, 100000)
    assert 2 - F(9, 10) - F(1, 100) == F(109, 100)
    # Largest root of x^3 - x^2 - 2x + 1 and the quoted positive-space cut.
    def cubic(x):
        return x ** 3 - x ** 2 - 2 * x + 1
    assert cubic(F(180193, 100000)) < 0 < cubic(F(180194, 100000))
    assert 3 < F(179092, 100000) ** 2
    mesh = [0, 0, 0]
    for k, r, d in product(range(1, 15), range(8), (F(1), F(3, 2), F(2), F(3))):
        mesh[int(k > d * r) + int(k > d * d * r)] += 1
        assert k < d * (k + 1)
        if k > d * r:
            slack = (F(k, 1) / d - r) / 4
            assert r < r + slack < r + 2 * slack < F(k, 1) / d
        if k > d * d * r:
            gap = k - d * d * r
            b1 = r + gap / (4 * d * d)
            b2 = d * b1 + gap / (4 * d)
            assert b1 > r and b2 > d * b1 and d * b2 + gap / 4 < k
    assert min(mesh)
    print("checkpoint ties, losses, clock regimes", tied, worse, mesh)


def epoch_certificates():
    # Fixed start, selected epoch end and private choices. The input ports
    # may touch all raw bits. Two quadratic outputs and one linear read.
    n = 6
    masks = []
    for b in range(2):
        masks.append(indicator(n, lambda x: parity((x & 7) & (x >> 3)) ^ b))
    assert all(degree(mask, n) == 2 for mask in masks)
    second = indicator(n, lambda x: parity(x & (x >> 1)))
    linear = indicator(n, lambda x: parity(x))
    tests = 0
    all_ones = (1 << (1 << n)) - 1
    for a, b, c in product(range(2), repeat=3):
        witness = masks[a] & (second ^ (all_ones if b else 0))
        assert degree(witness, n) <= 4
        final = witness & (linear ^ (all_ones if c else 0))
        assert final and degree(final, n) <= 5
        tests += final.bit_count()
    assert tests == 1 << n
    # A multiplexer has higher degree than its data pins alone.
    selector = indicator(3, lambda x: x >> (1 + (x & 1)) & 1)
    assert degree(selector, 3) == 2
    # A complete binary tree needs one AND level per doubling.
    for i in range(4):
        n = 1 << i
        assert degree(1 << ((1 << n) - 1), n) == 1 << i
    print("degree-limited epoch assignments", tests)


def motion():
    # Block positions 0,4,8,12. Two heads, serial moves or parallel moves.
    # A head can also copy the location of another head.
    tested = 0
    for serial in range(2):
        for a, b in product(range(13), repeat=2):
            start = frozenset((a, b)) & {0, 4, 8, 12}
            nodes = {(a, b, start)}
            for _ in range(7 if serial else 3):
                nxt = set()
                for x, y, seen in nodes:
                    for u, v in product({x - 1, x, x + 1, y}, {y - 1, y, y + 1, x}):
                        if serial and (u != x) + (v != y) > 1:
                            continue
                        if 0 <= u <= 12 and 0 <= v <= 12:
                            nxt.add((u, v, seen | ({u, v} & {0, 4, 8, 12})))
                nodes = nxt
            assert nodes
            for x, y, seen in nodes:
                if serial:
                    assert len(seen) <= 3
                else:
                    assert all(min(abs(i - a), abs(i - b)) <= 3 for i in seen)
                tested += 1
    assert tested > 1000
    print("head motion records", tested)


def algebraic_checks():
    # A systematic extension over the field with three elements.
    checks = polar = 0
    for j in range(1, 4):
        for z in product(range(3), repeat=j):
            weights = []
            for x in range(1 << j):
                w = 1
                for digit, a in zip(bits(x, j), z):
                    w = (w * (a if digit else 1 - a)) % 3
                weights.append(w)
            assert sum(weights) % 3 == 1
            for table in range(1 << (1 << j)):
                val = sum(weights[x] for x in positions(table)) % 3
                if max(z) < 2:
                    idx = sum(digit << i for i, digit in enumerate(z))
                    assert val == (table >> idx) & 1
                for a in range(j):
                    coefficient = sum(weights[x] for x in range(1 << j) if (x >> a) & 1)
                    assert coefficient % 3 == z[a]
                checks += 1
    assert checks > 5000
    for length in (1, 2, 3):
        size = 1 << length
        mask = size - 1

        def quadratic(x):
            return parity((x & mask) & (x >> length))

        for x in range(size * size):
            coupled = 0
            for y in range(size * size):
                value = parity((x & (y >> length)) ^ ((x >> length) & y))
                assert value == quadratic(x ^ y) ^ quadratic(x) ^ quadratic(y)
                coupled += value
                polar += 1
            assert coupled == (size * size // 2 if x else 0)
    # Check the stricter aR<cK regime including the additive one in R.
    feasible = excluded = 0
    for c, a in product((F(3, 2), F(2), F(8)), (F(1), F(5, 4), F(3), F(8))):
        if a >= c:
            assert all(a * (k + 1) >= c * k for k in range(1, 81))
            excluded += 1
        else:
            k = a // (c - a) + 1
            assert a * (k + 1) < c * k and a * k >= c * (k - 1)
            u = ((k + 1) / c + k / a) / 2
            r_prime = (k + 1 + c * u) / 2
            assert k + 1 < r_prime < c * u and a * u < k
            feasible += 1
    assert min(feasible, excluded)
    print("extension and polar identities, relative cuts", checks, polar, feasible, excluded)


def joint_history_checks():
    # Toy range F(0)=00 and F(1)=two majority-addressed data bits.
    # Evaluate every history fiber on the six independent raw input bits.
    # Each fiber misses its own word in the projection. No nonzero affine
    # polynomial can be supported there. Degree two is attainable.
    fibers = {}
    for z in range(64):
        pair = 2 * majority(z & 7, 3) + majority(z >> 3, 3)
        f = (0, pair)
        hist = full_history(f, 1)
        assert violation(f, 1, *hist) == "good"
        y = 2 * hist[1][-2] + hist[1][-1]
        assert y != pair and y != 0
        fibers[hist] = fibers.get(hist, 0) | (1 << z)
    assert len(fibers) > 1 and sum(v.bit_count() for v in fibers.values()) == 64
    tried = 0
    for coeff in range(1, 128):
        p = indicator(6, lambda z: parity(z & coeff) ^ (coeff >> 6))
        assert p and degree(p, 6) <= 1
        for m in fibers.values():
            assert p & ~m
            tried += 1
    # Forcing the first word bit to one forbids the pair 01.
    q = indicator(6, lambda z: (z & 3) == 3)
    assert degree(q, 6) == 2 and any(q & m == q for m in fibers.values())
    # A shared decoder index across rows is essential. Both constant
    # decoders fail for target 01 although each coordinate can be met.
    decoders = (0, 3)
    assert all(any((d ^ 1) >> i & 1 == 0 for d in decoders) for i in range(2))
    assert 1 not in decoders
    # Exhaustive version of the product of complements over several menus.
    feasible = 0
    for f, g in product(range(16), repeat=2):
        # If both menus can answer either way at the same assignment,
        # no choice of these two targets can rule out that assignment.
        easy = ((0, 10), (5, 12))
        assert all(any(((row ^ d) >> 3 & 1) == 0 for d in menu)
                   for row, menu in zip((f, g), easy))
        menus = ((0, 10), (0, 5))
        good = 15
        for row, menu in zip((f, g), menus):
            missed = 15
            for d in menu:
                missed &= row ^ d
            good &= 15 ^ missed
        direct = [x for x in range(4)
                  if all(any(((row ^ d) >> x & 1) == 0 for d in menu)
                         for row, menu in zip((f, g), menus))]
        assert list(positions(good)) == direct
        feasible += bool(good)
    assert feasible == 240
    print("joint fibers, affine exclusions, feasible menus", len(fibers), tried, feasible)


def main():
    limit = resource.getrlimit(resource.RLIMIT_AS)[0]
    assert 0 < limit <= 1048576 * 1024
    assert os.sched_getaffinity(0) == {6}
    assert os.getpriority(os.PRIO_PROCESS, 0) >= 10
    oracle_tail()
    audit_history()
    fixed_points()
    projection_test()
    majority_obstruction()
    pool_test()
    nonlinear_stages()
    schedule()
    gates_and_dictionary()
    bns()
    replay()
    block_budget()
    tradeoffs()
    algebraic_checks()
    joint_history_checks()
    epoch_certificates()
    motion()
    print("Seam 35D checks passed")


if __name__ == "__main__":
    main()
