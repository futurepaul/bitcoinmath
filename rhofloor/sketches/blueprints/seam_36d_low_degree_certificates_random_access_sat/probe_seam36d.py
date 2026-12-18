if not __debug__: raise RuntimeError("checks require assertions")

# Finite checks for Seam 36D. Only integer and rational arithmetic.
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb
import os
import resource


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() & 1


def cube(n):
    return range(1 << n)


def tt(n, f):
    return sum(int(f(x)) << x for x in cube(n))


def anz(t, n):
    # Boolean subset transform in either direction, packed truth tables.
    for i in range(n):
        t ^= (t & col(n, i, 0)) << (1 << i)
    return t


@lru_cache(None)
def col(n, i, value):
    return tt(n, lambda x: bit(x, i) == value)


def degree(t, n):
    a = anz(t, n)
    return max((x.bit_count() for x in cube(n) if bit(a, x)), default=-1)


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def submasks(t):
    u = t
    while True:
        yield u
        if not u:
            break
        u = (u - 1) & t


def words(n, t):
    return [x for x in cube(n) if bit(t, x)]


def ball(n, k):
    return sum(comb(n, i) for i in range(k + 1))


def toy_history():
    # The seeds output 00 and a two-bit dictionary slice. Stop at
    # the first missing pair. Include least preimages of earlier pairs.
    def vote(w):
        return int(2 * w.bit_count() > 3)

    def image(x):
        return vote(x & 7) + 2 * vote(x >> 3)

    def stop(x):
        menu = [0, image(x)]
        j = next(i for i in cube(2) if i not in menu)
        return j, tuple(menu.index(i) for i in range(j))

    histories = {stop(x) for x in cube(6)}
    assert len(histories) == 2
    masks = {h: tt(6, lambda x: stop(x) == h) for h in histories}
    assert sorted(t.bit_count() for t in masks.values()) == [16, 48]
    total = tagged = 0
    for h in histories:
        j, earlier = h
        for x in cube(6):
            menu = [0, image(x)]
            assert bit(masks[h], x) == (j not in menu and all(
                menu[a] == i and i not in menu[:a] for i, a in enumerate(earlier)))
            # Separate violation terms. Enumerate two independent masks.
            violations = [int(a == j) for a in menu]
            violations += [int(menu[a] != i or i in menu[:a])
                           for i, a in enumerate(earlier)]
            v = sum(b << i for i, b in enumerate(violations))
            m = len(violations)
            hits = sum(not (parity(a & v) or parity(b & v))
                       for a, b in product(cube(m), repeat=2))
            assert hits == (1 << (2 * m)) >> (0 if not v else 2)
            total += 1
            assert bool(hits == (1 << (2 * m))) == bool(bit(masks[h], x))
            tagged += int(not v and x.bit_count() % 3 == 0)
    assert tagged == 22
    # All nonempty supports in the small fiber must fix two 3-bit votes.
    support = min(masks.values(), key=int.bit_count)
    assert min(degree(t, 6) for t in submasks(support) if t) == 4
    print("histories, mask cases, tagged, small-fiber supports", len(histories),
          total, tagged, (1 << support.bit_count()) - 1)


def packed_names():
    # Fixed high prefixes select distinct public constant banks.
    count = 0
    for n in (2, 4):
        m = 1 << n
        table = {}
        for w in cube(n):
            table[w] = int(2 * w.bit_count() > n)
            table[m + w] = w.bit_count() % 3 & 1
            table[2 * m + w] = (w.bit_count() % 3) >> 1
        for x in cube(3 * n):
            residue = 0
            for i in range(3):
                w = (x >> (n * i)) & (m - 1)
                assert table[w] == int(w.bit_count() > n // 2)
                for a in range(3):
                    name = a * m + w
                    for z in (0, 1):
                        assert ((not z or table[name]) and (z or not table[name])) == (
                            z == table[name])
                    assert all(bit(name, j) == bit(x, n * i + j) for j in range(n))
                residue = (residue + table[m + w] + 2 * table[2 * m + w]) % 3
            assert residue == x.bit_count() % 3
            count += 1
    print("packed dictionary cases", count)


def pool_checks():
    # Four banks, two rows. Repetitions are disallowed. This scaled
    # test checks success on every damage set of size at most two.
    found = 0
    for damage in cube(8):
        if damage.bit_count() > 2:
            continue
        for banks in combinations(range(4), 3):
            ok = False
            for shifts in product((0, 1), repeat=3):
                groups = [[2 * b + (i ^ h) for b, h in zip(banks, shifts)]
                          for i in (0, 1)]
                if max(sum(bit(damage, j) for j in g) for g in groups) <= 1:
                    ok = True
                    break
            if ok:
                break
        assert ok
        for y in cube(2):
            for bad in submasks(damage):
                data = bad | sum((1 << j) for i, g in enumerate(groups) for j in g
                                 if bit(y, i) and not bit(damage, j))
                assert all(bit(y, i) == int(sum(bit(data, j) for j in g) >= 2)
                           for i, g in enumerate(groups))
                found += 1
    print("pool completions", found)


def deterministic_resets():
    # Each old state can ask a different signed literal, or a constant.
    literals = (0, 15, col(2, 0, 0), col(2, 0, 1), col(2, 1, 0), col(2, 1, 1))
    steps = list(product(literals, repeat=2))
    count = 0
    for stream in product(steps, repeat=3):
        for start in (0, 1):
            actual = start * 15
            for f0, f1 in stream:
                actual = f0 ^ (actual & (f0 ^ f1))
            live, suffix, answer = 15, 0, 0
            for f0, f1 in reversed(stream):
                perm = f0 ^ f1
                assert degree(perm, 2) <= 1
                suffix ^= f0
                answer |= live & (15 ^ perm) & suffix
                live &= perm
            answer |= live & (suffix ^ (15 * start))
            assert answer == actual
            count += 1
    # One bit suffices for the exact point obstruction.
    for m in range(1, 10):
        assert degree(1 << ((1 << m) - 1), m) == m
    print("adaptive binary streams with initial state", count)


def gap_check():
    # Nonempty rectangles with no perfect matching, plus the empty cut.
    def edge(t, a, b):
        return bit(t, 2 * a + b)

    def drift(t):
        for d in (0, 1):
            if all(edge(t, a, a ^ d) for a in (0, 1)):
                return d
        return -1

    def rect(t):
        left = [a for a in (0, 1) if any(edge(t, a, b) for b in (0, 1))]
        right = [b for b in (0, 1) if any(edge(t, a, b) for a in (0, 1))]
        assert t == sum(1 << (2 * a + b) for a in left for b in right)
        return left, right

    steps = list(cube(4))
    dr = list(map(drift, steps))
    cuts = {t: rect(t) for t in steps if dr[t] == -1}
    assert len(cuts) == 9
    checks = failed = 0
    for matrices in product(steps, repeat=4):
        for source in (0, 1):
            active = [source]
            for t in matrices:
                active = [b for b in (0, 1) if any(edge(t, a, b) for a in active)]
            for target in (0, 1):
                start, shift, spare, good = [source], 0, set(), True
                for t in matrices + (None,):
                    if t is None or t in cuts:
                        dest, after = ([target], []) if t is None else cuts[t]
                        good &= any((b ^ shift) == a or a in spare
                                    for a in start for b in dest)
                        start, shift, spare = after, 0, set()
                    else:
                        for a in (0, 1):
                            if edge(t, a ^ shift, 1 ^ a ^ shift ^ dr[t]):
                                spare.add(a)
                        shift ^= dr[t]
                assert good == (target in active)
                failed += int(not good)
                checks += 1
    print("two-state relational endpoints, failed", checks, failed)


def cnf_streams():
    # Width two with a missing continuation after a failed clause.
    # One clause forbids each zero of the target function.
    cases = 0
    for n in range(1, 4):
        for target in cube(1 << n):
            clauses = [w for w in cube(n) if not bit(target, w)]
            for x in cube(n):
                z = 0
                for w in clauses:
                    for i in range(n):
                        z |= bit(x ^ w, i)
                    if z == 0:
                        break
                    z = 0
                else:
                    z = 1
                assert z == bit(target, x)
                cases += 1
    print("width-two CNF evaluations", cases)


def affine_guards():
    # Truth table of survivors and independent-query count for zero hits.
    # A clause forbids the simultaneous vanishing of its affine tests.
    n = 5
    full = (1 << (1 << n)) - 1

    def split(domain, tests, charged):
        for t in tests:
            mismatch = domain & t
            if mismatch:
                yield mismatch, charged + int(mismatch != domain)
            if mismatch == domain:
                return
            charged += int(bool(mismatch))
            domain ^= mismatch

    affine = [tt(n, lambda x: parity(x & i) ^ c) for i in cube(n) for c in (0, 1)]
    clauses = [(affine[i], affine[j]) for i in range(0, 64, 5) for j in range(0, 64, 9)]
    leaf_count = 0
    for c, d in product(clauses, repeat=2):
        leaves = [(full, 0)]
        for test in (c, d):
            leaves = [part for mask, cost in leaves for part in split(mask, test, cost)]
        assert sum(m for m, _ in leaves) == (c[0] | c[1]) & (d[0] | d[1])
        for mask, cost in leaves:
            assert mask.bit_count() == 1 << (n - cost)
            assert degree(mask, n) == cost
            leaf_count += 1
    # A run of a successes inside a block forces at least one hit.
    for a in range(1, 10):
        ways = [1] + [0] * (a - 1)
        for _ in range(4 << a):
            ways = [sum(ways)] + ways[:-1]
        assert 2 * sum(ways) <= 1 << (4 << a)
    for a, blocks in ((1, 4), (2, 2), (3, 2)):
        b = a * blocks
        ok = tt(b, lambda x: all((x >> (a * i)) & ((1 << a) - 1)
                                 for i in range(blocks)))
        assert ok.bit_count() == ((1 << a) - 1) ** blocks
        # A supported polynomial has zero restriction on every forbidden block.
        ans = tt(b, lambda x: all(bit(x, i * a) for i in range(blocks)))
        assert not ans & ~ok and degree(ans, b) == blocks
        if b <= 4:
            assert min(degree(t, b) for t in submasks(ok) if t) == blocks
    print("affine guard leaves, run scales", leaf_count, 9)


def residue_rank():
    # For each support, multiply all degree-r monomials by its indicator.
    # Test the actual image rank, the lower bound by translates, and the
    # injectivity of restriction to errors. Binary ranks persist over F4.
    count = tight = nontrivial = 0
    for n in (1, 2, 3, 4, 5, 6, 7):
        monos = [tt(n, lambda y: (y & x) == x) for x in cube(n)]
        colors = [tt(n, lambda x: x.bit_count() % 3 == j) for j in range(3)]
        if n <= 4:
            tables = range(1, 1 << (1 << n))
        else:
            small = [1 << i for i in cube(n) if i.bit_count() <= 1]
            small.extend(1 << i for i in cube(n) if i.bit_count() == 2 and i < 10)
            tables = (anz(sum(u for j, u in enumerate(small) if bit(mask, j)), n)
                      for mask in range(1, 1 << len(small)))
        for t in tables:
            r = (n - 1) // 2 - degree(t, n)
            count += 1
            if r < 0:
                continue
            rows = [m & t for x, m in enumerate(monos) if x.bit_count() <= r]
            dim = rank(rows)
            assert dim * (1 << n) >= t.bit_count() * ball(n, r)
            for c in colors:
                err = t & ~c
                assert rank([m & err for m in rows]) == dim <= err.bit_count()
                tight += int(err.bit_count() == dim)
                nontrivial += 1
    print("rank tables, error restrictions, rank equalities", count, nontrivial, tight)


def other_fields():
    # All affine ternary polynomials on six bits. Check (5) for the
    # corresponding parity and for the subset given by each residue.
    n = 6
    tested = hashes = 0
    for a in product(range(3), repeat=n+1):
        coeff = a[1:]
        deg = int(any(coeff))
        r = (n-1)//2 - deg
        freq = [0]*6
        for x in cube(n):
            if (a[0] + sum(bit(x, i)*v for i, v in enumerate(coeff))) % 3:
                freq[x.bit_count() % 6] += 1
        mass = sum(freq)
        for j in range(6):
            outside = mass - sum(freq[j % 2::2])
            assert (mass - freq[j]) >= outside
            assert outside * (1 << n) >= mass * ball(n, r)
            tested += 1
    for vec in product(range(3), repeat=3):
        hits = 0
        for coeff in product(range(3), repeat=3):
            value = sum(a*b for a, b in zip(vec, coeff)) % 3
            hits += (1 - value**2) % 3
            hashes += 1
        assert hits == (9 if any(vec) else 27)
    for w in range(40):
        for j in range(6):
            assert (w % 6 == j) == (w % 2 == j % 2 and w % 3 == j % 3)
    print("ternary residue bounds, hashes", tested, hashes)


def phase_basis():
    # F4 elements 0, 1, z, 1+z. Addition is XOR.
    def mul(a, b):
        return (0, a, (0, 2, 3, 1)[a], (0, 3, 1, 2)[a])[b]

    root = (1, 2, 3)
    checks = 0
    for n in range(1, 8):
        for x, j in product(cube(n), repeat=2):
            v = w = 1
            for i in range(n):
                y = root[bit(x, i)]
                v = mul(v, y)
                if bit(j, i):
                    v = mul(v, mul(y, y))
                else:
                    w = mul(w, y)
            assert v == w == root[(x & ~j).bit_count() % 3]
            checks += 1
    # At constant true edges the two accepting paths cancel in F2.
    paths = [(0, 0, 1), (0, 1, 1)]
    assert len(paths) % 2 == 0
    labels = {tuple((i, u, v) for i, (u, v) in enumerate(zip(p, p[1:])))
              for p in paths}
    assert len(labels) == len(paths)
    print("complementary monomials, diamond labels", checks, len(labels))


def restrictions():
    count = pairs = 0
    for fix in product((-1, 0, 1), repeat=7):
        free = fix.count(-1)
        for x in cube(free):
            it = iter(bit(x, i) for i in range(free))
            state = 0
            for y in fix:
                state = (state + (next(it) if y == -1 else y)) % 3
            assert state == (fix.count(1) + x.bit_count()) % 3
            count += 1
    for n in range(1, 10):
        t = tt(n, lambda x: all(bit(x, i) != bit(x, i + 1) for i in range(0, n-1, 2))
               and (n % 2 == 0 or not bit(x, n-1)))
        assert degree(t, n) == (n + 1) // 2
        for x in words(n, t):
            assert x.bit_count() == n // 2
        # Two conditional transpositions implement a nontrivial three-cycle.
        for x in cube(n):
            state = 0
            for i in range(n):
                if bit(x, i):
                    state = (1, 0, 2)[state]
                    state = (0, 2, 1)[state]
            assert state == (-x.bit_count()) % 3
            pairs += 1
    # Check the adaptive diagonal for all inputs of length six.
    pointer = 0
    for x in cube(6):
        table = sum((7 * bit(x, i)) << (3 * i) for i in range(6))
        for initial in range(3):
            state = initial
            for i in range(6):
                state = (state + bit(table, 3*i + state)) % 3
            assert state == (initial + x.bit_count()) % 3
            pointer += 1
    print("restriction evaluations, transposition streams, pointers", count, pairs, pointer)


def padded_scans():
    # Every subset of boundaries, including a free choice after the input.
    # An interval is (a,b] in levels, with scan levels 1 through d.
    total = bad = 0
    for t in range(2, 8):
        d = t-1
        clear = d + t + 1
        for mask in cube(clear-1):
            boundaries = [0] + [i for i in range(1, clear) if bit(mask, i-1)] + [clear]
            parts = list(zip(boundaries, boundaries[1:]))
            scan = [(a, b) for a, b in parts if a < d]
            if max(b-a for a, b in parts) > t:
                bad += int(any(b >= clear for a, b in scan))
                continue
            assert all(b < clear for a, b in scan)
            lengths = [min(b, d)-a for a, b in scan]
            assert sum(lengths) == d
            assert 2 * sum((m+1)//2 for m in lengths) >= d
            total += 1
    assert bad
    print("bounded partitions, excessive partitions meeting clear", total, bad)


def correction():
    # With replacement. State is the probability distribution of
    # (reported residue - true residue) modulo three, at fixed weight.
    tails = bad = 0

    @lru_cache(None)
    def law(n, w, k):
        nonlocal tails, bad
        p = 1
        while p * p < 8 * n * (k + 2):
            p *= 2
        if n <= p:
            return F(1), F(0), F(0)
        assert n % 4 == 0
        h = n // 4
        errors = [F(0)] * 3
        tail = F(0)
        for z in range(h + 1):
            prob = F(comb(h, z) * w**z * (n - w)**(h - z), n**h)
            diff = w - 4*z
            lifted = (diff + p//2) % p - p//2
            if lifted != diff:
                tail += prob
            sub = law(h, z, k+1)
            for e in range(3):
                errors[(4*e + lifted - diff) % 3] += prob * sub[e]
        assert sum(errors) == 1
        assert tail <= F(1, 1 << (k+1))
        assert 1 - errors[0] <= F(1, 1 << k)
        tails += 1
        bad += int(errors[0] != 1)
        return tuple(errors)

    for k in range(2, 7):
        for w in range(257):
            law(256, w, k)
    for w in (0, 263, 512, 761, 1024):
        law(1024, w, 3)
    assert 0 < bad < tails
    for n in range(1, 10):
        for p in (2, 4, 8):
            for x in cube(n):
                w = x.bit_count()
                assert sum((comb(w, i) & 1)*i for i in (1, 2, 4) if i < p) == w % p
    print("exact correction laws, with nonzero error", tails, bad)


def varieties():
    n = 4
    # Every pair of degree-two ANFs in the menu, including dependent tests.
    menu = [0, 1, 2, 4, 8, 16, 6, 10, 12, 24, 34, 36, 64, 256, 512,
            1024, 4096, 4098, 4608]
    polys = [anz(a, n) for a in menu]
    assert degree(anz(128, n), n) == 3
    assert all(degree(t, n) <= 2 for t in polys)
    full = (1 << (1 << n)) - 1
    count = strict = 0
    for a, b in product(polys, repeat=2):
        guard = full ^ (a | b)
        boxes = [full ^ v for v in (0, a, b, a ^ b)]
        for u in submasks(15):
            v = anz(u, n)
            assert degree(v, n) <= 2
            # A terminal nonlinear factor times the random zero checks.
            masks = [v & g & h for g, h in product(boxes, repeat=2)]
            for x in cube(n):
                got = sum(bit(t, x) for t in masks)
                assert got == bit(v, x) * (16 if bit(guard, x) else 4)
                count += 1
            strict += int(bool(v & guard) and bool(v & ~guard))
    print("hashed conjunction evaluations, mixed supports", count, strict)


def correlations():
    # Represent a+b*w by the pair (a,b), w^2+w+1=0 over C.
    # Squared absolute value is a^2-ab+b^2, also for signed counts.
    count = moments = 0
    n = 4
    for d in (0, 1, 2):
        allowed = sum(1 << x for x in cube(n) if x.bit_count() <= d)
        k = d+1
        power = 1 << k
        for a in submasks(allowed):
            t = anz(a, n)
            vals = [0, 0, 0]
            for x in cube(n):
                vals[x.bit_count() % 3] += 1 - 2 * bit(t, x)
            u, v = vals[0]-vals[2], vals[1]-vals[2]
            square = F(u*u - u*v + v*v, 1 << (2*n))
            assert square ** (power//2) <= (1 - F(3, 2*power)) ** n
            count += 1
        hist = [0, 0, 0]
        for x in (0, 1):
            for steps in cube(k):
                residue = sum((1 if not parity(mask) else -1)
                              * (x ^ parity(mask & steps)) for mask in cube(k))
                hist[residue % 3] += 1
                moments += 1
        assert hist == [2*power-2, 1, 1]
    print("phase correlations, one-coordinate derivative tests", count, moments)


def main():
    assert 0 < resource.getrlimit(resource.RLIMIT_AS)[0] <= 1048576 * 1024
    assert os.sched_getaffinity(0) == {6}
    assert os.getpriority(os.PRIO_PROCESS, 0) >= 10
    toy_history()
    packed_names()
    pool_checks()
    deterministic_resets()
    gap_check()
    cnf_streams()
    affine_guards()
    residue_rank()
    other_fields()
    phase_basis()
    restrictions()
    padded_scans()
    correction()
    varieties()
    correlations()
    print("Seam 36D checks passed")


if __name__ == "__main__":
    main()
