"""Finite proof checks for Seam 27B.  No external data or third-party modules."""
import os
import resource
import sys
import warnings
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product, permutations
from math import comb
from random import Random


def check_run():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    assert sys.dont_write_bytecode and warnings.filters[0][0] == "error"
    assert os.nice(0) >= 10 and len(os.sched_getaffinity(0)) == 1
    assert resource.getrlimit(resource.RLIMIT_AS)[0] == 2**30


def bits(n):
    return product(range(2), repeat=n)


def bit(x, i):
    return (x >> i) & 1


def ceil_log(n):
    return (n - 1).bit_length()


def subsets(a):
    for j in range(len(a) + 1):
        yield from combinations(a, j)


def ntt(xs, root, modulus):
    if len(xs) == 1:
        return list(xs)
    a, b = (ntt(xs[j::2], root * root % modulus, modulus) for j in range(2))
    out = [0] * len(xs)
    z = 1
    for j, (x, y) in enumerate(zip(a, b)):
        out[j], out[j + len(a)] = (x + z*y) % modulus, (x - z*y) % modulus
        z = z * root % modulus
    return out


def params(r):
    length = 4
    while (2*length*ceil_log(r))**2 <= r:
        length *= 2
    assert r % length == 0
    a = r//length
    p = length*((2*a+ceil_log(length)+2+length-1)//length)
    return length, a, p


def negacyclic(x, y, r):
    mod = 2**r+1
    assert 0 <= x < mod and 0 <= y < mod
    if max(x, y) == mod-1:
        return (-min(x, y)) % mod
    if r <= 128:
        return x*y % mod
    length, a, p = params(r)
    ring = 2**p + 1
    assert length*a == r and p < r and p % length == 0
    assert (1 << (2*a+1)) * length < ring
    twist = 2**(p//length)
    w = twist*twist % ring
    assert pow(w, length//2, ring) == ring-1

    def encode(z):
        digits = [(z >> (i*a)) % 2**a for i in range(length)]
        return ntt([u*pow(twist, j, ring) % ring for j, u in enumerate(digits)], w, ring)

    vs = [negacyclic(u, v, p) for u, v in zip(encode(x), encode(y))]
    inv = pow(length, -1, ring)
    ds = ntt(vs, pow(w, -1, ring), ring)
    ds = [v*inv*pow(twist, -i, ring) % ring for i, v in enumerate(ds)]
    ds = [v if 2*v < ring else v-ring for v in ds]
    return sum(v << (a*i) for i, v in enumerate(ds)) % mod


def fast_product(x, y, b):
    assert 0 <= x < 1 << b and 0 <= y < 1 << b
    return negacyclic(x, y, 1 << ceil_log(2*b))


def phase_eval(size, actual, first, second):
    # Z[z]/(z^(size/2)+1), multiply by size before evaluation.
    coeff = [0] * (size//2)
    d = (second - first) % size
    for j in range(size):
        exponent = fast_product(j, d, ceil_log(size))
        for sign, shift in ((1, 0), (-1, actual-first)):
            e = (exponent + shift) % size
            coeff[e % (size//2)] += sign * (size-1-j) * (1 if e < size//2 else -1)
    assert not any(coeff[1:])
    return Q(coeff[0], size)


def table_probe():
    rng = Random(27001)
    for b in (129, 257, 511, 1024, 2059, 4096):
        for x, y in [(2**b-1, 2**b-1)] + [(rng.getrandbits(b), rng.getrandbits(b)) for _ in range(4)]:
            assert fast_product(x, y, b) == x*y
    for t in (8, 9, 10, 13, 16):
        r = 2**t
        for x, y in [(2**r-1, 2**r-3), (2**r, 2**r), (rng.getrandbits(r), rng.getrandbits(r))]:
            assert negacyclic(x, y, r) == x*y % (2**r+1)
    for j in range(8, 256):
        r = 2**j
        while r > 128:
            length, a, p = params(r)
            assert 4 <= length <= r and 4*p <= 3*r
            assert p >= 2*a + ceil_log(length) + 2 and p % length == 0
            r = p
    checks = 0
    for t in range(1, 7):
        m = 1 << t
        for u, v in permutations(range(m), 2):
            for expected, actual in enumerate((u, v)):
                assert phase_eval(m, actual, u, v) == expected
                checks += 1
    words = list(product(range(4), repeat=4))
    for w, z in combinations(words, 2):
        i = next(j for j in range(4) if w[j] != z[j])
        x = 1 << i
        for expect, a in enumerate((w, z)):
            picked = sum(bit(x, j)*a[j] for j in range(4)) % 4
            assert phase_eval(4, picked, w[i], z[i]) == expect
    for m in (2**20, 2**30, 2**40, 2**60):
        b = m // (ceil_log(m) * ceil_log(ceil_log(m)))
        s = m*b // (100*ceil_log(m*b))
        count_bits = s*(9 + 3*ceil_log(3*s+m+2*b+1))
        assert s > m+2*b and 2*count_bits < m*b
    print("phase pairs:", checks, "conflicting words:", comb(len(words), 2),
          "fast products and ring cases:", 45)


def compose2(a, b):
    return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2)) for i, j in bits(2))


def gate_probe():
    # All two-input gates, and all ternary relation tests via two cofactors.
    for table in range(16):
        for a, b in bits(2):
            val = bit(table, 2*a+b)
            if table in (6, 9):
                xor = (a and not b) or (not a and b)
                assert val == (xor ^ (table == 9))
            assert sum(int(out == val) for out in range(2)) == 1
    # No two U2 gates on x,y realize either excluded table.
    possible = {0, 3, 5, 10, 12, 15}
    def apply_table(t, x, y):
        return sum(bit(t, 2*bit(x, j)+bit(y, j)) << j for j in range(4))
    u2 = set(range(16)) - {6, 9}
    for g in u2:
        pool = possible | {g, 15-g}
        assert all(apply_table(t, x, y) in u2 for t, x, y in product(u2, pool, pool))
    for table in range(256):
        for i, j, k in bits(3):
            r = 2*j+k
            assert ((not i and bit(table, r)) or (i and bit(table, r+4))) == bit(table, 4*i+r)
    for s in range(2, 64):
        for n in range(2, s+2):
            for h in range(s+2-n):
                splits = s+1-n-h
                v = s+splits+h
                e = (3*v-2*h-1-n)//2
                assert v+e+n-2 == 5*s-2*n-h
                assert e == 3*s+1-2*n-h
    # Nonlinear gluing counts and complete multiway joins.
    left, right = (1, 1, 1, 1, 1, 0, 0, 0), (1, 0, 0, 0, 1, 1, 1, 1)
    cells = [sum(left[4*t+i]*right[4*t+j] for t in range(2)) for i, j in product(range(4), repeat=2)]
    assert sum(cells) == 8 and max(cells) == 2
    # Use disjoint small-side/large-side matching fibers by giving two exterior
    # bits to each side, cardinalities 3,1 and 1,3.
    a, b = (0, 0, 0, 1), (0, 1, 1, 1)
    assert sum(i == j for i in a for j in b) == 6 and len(a)*len(b) > 2*6
    # Enumerate all pairs of local tables on a shared bit, including ambiguity.
    ok = 0
    for u, v in product(range(256), repeat=2):
        contributions = [[(i, j) for i, j in product(range(4), repeat=2)
                          if bit(u, i+4*t) and bit(v, j+4*t)] for t in range(2)]
        ext = Counter(contributions[0]+contributions[1])
        assert (max(ext.values(), default=0) <= 1) == set(contributions[0]).isdisjoint(contributions[1])
        ok += (max(ext.values(), default=0) <= 1)
    print("two-site unit joins:", ok, "of", 256**2)


def join_probe():
    # Full pair-test version of the earlier intersecting trace construction.
    # A position is a linear form, copies are represented by equal wire names.
    n = 5
    forms = [1 << j for j in range(n)]
    vertices = []
    for a, b in combinations(forms, 2):
        vertices.extend([(a, b, a ^ b), (a ^ b,)])
    for a in forms:
        vertices.extend([(a, a, a)]*(n-2))
    wires = sorted(set(sum((list(v) for v in vertices), [])))
    trace = [frozenset(a for a in wires if (a & x).bit_count() % 2) for x in range(1 << n)]
    assert all(p & q for p, q in combinations(trace[1:], 2))
    for a, b in combinations(trace, 2):
        diff = a ^ b
        seen = {min(diff)}
        for _ in wires:
            for v in vertices:
                if seen.intersection(v):
                    seen.update(diff.intersection(v))
        assert diff == seen
    assert all(any(t.isdisjoint(v) for t in trace[1:]) for v in vertices)
    # Closure and counts of nonlinear cyclic joins on all vertex projections.
    # Each trivalent site reads an exterior bit and two consecutive edges.
    def tuples(z):
        return tuple(4*bit(z, i) + 2*bit(z, 3+i) + bit(z, 3+(i+1) % 3) for i in range(3))
    rows = [tuples(z) for z in range(64)]
    rng = Random(27002)
    good = bad = 0
    for _ in range(500):
        support = [rng.randrange(1, 256) for _ in range(3)]
        full = {z for z, row in enumerate(rows) if all(bit(m, a) for m, a in zip(support, row))}
        proj = [{rows[z][i] for z in full} for i in range(3)]
        assert full == {z for z, row in enumerate(rows) if all(a in p for p, a in zip(proj, row))}
        if len({z % 8 for z in full}) == len(full):
            good += 1
        if full:
            chosen = full - {min(full)}
            bad += all(rows[min(full)][i] in {rows[z][i] for z in chosen} for i in range(3))
    assert good and bad
    print("trace intersection:", len(trace)-1, "cyclic unambiguous:", good, "deletion failures:", bad)


def peel_probe():
    def rect(a):
        return a[0]*a[3] == a[1]*a[2]
    survivors = []
    for a, b in product(list(bits(4))[1:], repeat=2):
        if any(x*y for x, y in zip(a, b)):
            continue
        if not (rect(a) or rect(b)):
            survivors.append((a, b))
        for mat in (a, b):
            if rect(mat):
                i, j = divmod(mat.index(1), 2)
                assert all(mat[2*x+y] == mat[2*x+j]*mat[2*i+y] for x, y in bits(2))
    identity, swap = (1, 0, 0, 1), (0, 1, 1, 0)
    assert set(survivors) == {(identity, swap), (swap, identity)}
    for a, b in product((identity, swap), repeat=2):
        assert compose2(a, b) == compose2(a[::-1], b[::-1])
        assert compose2(a, b) == compose2(tuple(1-x for x in a), tuple(1-x for x in b))

    # Coordinate sections through zero, exhaustive for length seven.
    tested = 0
    for n, modulus in [(7, 11), (12, 19), (16, 19)]:
        t = modulus.bit_length()-1

        def mult(a, b):
            val = 0
            while b:
                val ^= a*(b & 1)
                a <<= 1
                if a >> t:
                    a ^= modulus
                b >>= 1
            return val

        assert all(len({mult(a, b) for b in range(1 << t)}) == 1 << t for a in range(1, 1 << t))
        d = 4 if n == 7 else 5
        cols = []
        for a in range(n):
            y, col = 1, 0
            for _ in range(d-1):
                col = (col << t) | y
                y = mult(y, a)
            cols.append(col)
        synd = [0]
        for col in cols:
            synd += [x ^ col for x in synd]
        code = [i for i, z in enumerate(synd) if not z]
        assert len(code) >= 2**(n-(1+t*(d-2)))
        assert min(x.bit_count() for x in code if x) >= d
        masks = range(1 << n) if n < 10 else range(0, 1 << n, 37)
        for mask in masks:
            flat = [x for x in code if not x & mask]
            live = {i for x in flat for i in range(n) if bit(x, i)}
            k = ceil_log(len(flat))
            assert len(flat) == 2**k and k <= len(live)
            for i in live:
                assert 2*sum(bit(x, i) for x in flat) == len(flat)
                for j in live - {i}:
                    if len({(bit(x, i), bit(x, j)) for x in flat}) <= 2:
                        assert len(live) > k
            for p in range(1, 1+2*len(live)//d):
                assert 3*len(live)-2*p >= 3*k-Q(4*n, d)
            tested += 1
    # A parity-only residual with two independent center components.
    # One is a 12-port repetition tree, the other transmits four copies
    # of each of a,b,a XOR b using one parity center and copy trees.
    c = {(x, y, z): (x ^ z,)*4 + (y ^ z,)*4 + (x ^ y ^ z,)*4 for x, y, z in bits(3)}
    assert len(set(c.values())) == 8 and min(sum(v) for v in c.values() if any(v)) == 4
    assert all({v[i] for v in c.values()} == {0, 1} for i in range(12))
    for n in range(4, 90):
        for k in range(1, n+1):
            for d in (4, 7, 23):
                shared = min(k, n-k)
                v_d = (2*shared+3*(k-shared))*d - 4*n
                assert 5*v_d + n*d >= 2*((8*n-10*(n-k))*d - 10*n)
    print("rank-one alternatives:", len(survivors), "affine restrictions:", tested)


def rank(rows):
    pivots = {}
    for r in rows:
        v = list(map(Q, r))
        for j, x in enumerate(v):
            if not x:
                continue
            if j not in pivots:
                pivots[j] = [u/x for u in v]
                break
            for i in range(j, len(v)):
                v[i] -= x*pivots[j][i]
    return len(pivots)


def calibration():
    # Independent evaluation matrix for degree-at-most-d in each variable.
    grid = list(product((Q(1, 4), Q(1, 2), Q(3, 4), Q(1)), repeat=2))
    k, d = 2, 8
    evals = {p: [p[0]**i*p[1]**j for i, j in product(range(d+1), repeat=k)] for p in grid}
    assert rank(evals.values()) == len(grid)
    weights = [(a, b, a*b, Q(1)) for a, b in grid]

    def zero_set(mult):
        return {i for i, row in enumerate(weights) if sum(x*y for x, y in zip(row, mult)) == 1}
    masks = {m: zero_set(m) for m in product(range(5), repeat=4)}
    trials = 0
    for i in range(len(grid)):
        exact = sorted((m for m, z in masks.items() if i in z), reverse=True)
        w = set(range(len(grid)))
        advice = []
        for m in exact:
            if 4*len(w & masks[m]) <= 3*len(w):
                advice.append(m)
                w &= masks[m]
        assert i in w and 4**len(advice) <= len(grid)*3**len(advice)
        assert rank(evals[grid[j]] for j in w) == len(w)
        for m in exact:
            for z in product(*(range(t+1) for t in m)):
                assert (4*len(w & masks[z]) > 3*len(w)) == (z == m)
                trials += 1
    # Every order ideal in the square grid, including non-Cartesian ones.
    for bounds in product(range(6), repeat=5):
        if list(bounds) != sorted(bounds, reverse=True):
            continue
        old = sum(min(x, 4) for x in bounds[:4])
        assert 25*old >= 16*sum(bounds)
    print("calibration sublists:", trials)


def trigger_probe():
    # FKG and conditional negative hazards on all families of one or two
    # nonempty triggers on four cells, with biased product law.
    p = Q(1, 5)
    laws = {x: p**x.bit_count()*(1-p)**(4-x.bit_count()) for x in range(16)}
    upward = []
    for a, b in combinations(range(1, 16), 2):
        event = {x for x in laws if x & a == a or x & b == b}
        upward.append((event, sum(laws[x] for x in event)))
        for order in ((a, b), (b, a)):
            for i, y in enumerate(order):
                chosen = {x for x in event if x & y == y and all(x & z != z for z in order[:i])}
                for j in range(4):
                    if not bit(y, j):
                        assert sum(laws[x] for x in chosen if bit(x, j)) <= p*sum(laws[x] for x in chosen)
    for (a, pa), (b, pb) in combinations(upward, 2):
        assert sum(laws[x] for x in a & b) >= pa*pb
    for n in (20, 40, 80, 100):
        m = 2**n
        k, u, delta = m**4, m**8, Q(1, 2**(3*n//2))
        p = (1-delta)*k/u
        err = 1/(delta**2*k)
        assert err+2*m*delta < Q(1, 100)
        assert 2*(m*p+Q(m*k, u-k))+err < Q(1, 100)
    # Verify cross-row sampling cost at all small subset sizes.
    counts = 0
    for r in range(2, 10):
        for b in range(1, r+1):
            sample = [set(v) for v in combinations(range(r), b)]
            for j in range(1, r):
                touched = set(range(1, j+1))
                a = sum(0 in v for v in sample)
                lost = sum(0 in v and bool(touched & v) for v in sample)
                assert lost*(r-1) <= a*j*(b-1)
                assert sum(bool(v & touched) for v in sample)*r <= len(sample)*j*b
                counts += 1
    print("trigger pairs:", comb(len(upward), 2), "batch losses:", counts)


def hash_probe():
    # Exact one-bucket isolation on all pairs in each universe.
    tests = 0
    for r in range(3, 8):
        sets = [set(z) for z in combinations(range(r), 2)]
        for h in bits(r):
            assert any(sum(h[i] for i in z) != 1 for z in sets)
            tests += 1
    # Global positive masses forced to 1/D by overlap.
    for r in range(3, 8):
        for k in range(2, r):
            a = [[int(i in z) for i in range(r)] for z in combinations(range(r), k)]
            assert rank(a) == r and all(sum(Q(x, k) for x in row) == 1 for row in a)
    # Ambiguity one keeps support exactly, arbitrary positive factors.
    for a, b, c in product((Q(1), Q(2), Q(1, 2), Q(1, 3), Q(3)), repeat=3):
        for x, y in bits(2):
            w = a*b*c*x*y
            if w in (0, 1):
                assert w == x*y
    print("failed common isolation masks:", tests)


def hostile_controls():
    # Construct genuine deterministic fan-out-two decompositions by gate lists.
    # Each relation is checked at its unique forward output.
    def check(n, spec, gates, output):
        uses = Counter(j for a, b, _ in gates for j in (a, b))
        for x in bits(n):
            data = list(x)
            for a, b, m in gates:
                val = bit(m, 2*data[a]+data[b])
                assert sum(int(z == val) for z in (0, 1)) == 1
                data.append(val)
            assert data[output] == spec(x)
        assert sum(max(0, d-1) for d in uses.values()) <= 2*len(gates)
        return len(gates)

    def gate(a, b, m=6):
        gates.append((a, b, m))
        return n+len(gates)-1

    def fold(xs, m=6):
        out, *tail = xs
        for j in tail:
            out = gate(out, j, m)
        return out

    sizes = []
    n = 8
    gates = []
    out = fold(range(n))
    sizes.append(check(n, lambda x: sum(x) % 2, gates, out))
    gates = []
    out = fold([gate(i, i+4, 8) for i in range(4)])
    sizes.append(check(n, lambda x: sum(x[i]*x[i+4] for i in range(4)) % 2, gates, out))
    gates = []
    zero = gate(0, 0, 0)
    state = [gate(0, 0, 15), zero, zero]
    for i in range(n):
        state = [gate(gate(state[j], i, 4), gate(state[j-1], i, 8), 14) for j in range(3)]
    sizes.append(check(n, lambda x: int(sum(x) % 3 == 0), gates, state[0]))
    gates = []
    layer = [[i] for i in range(n)]
    while len(layer) > 1:
        nxt = []
        for x, y in zip(layer[::2], layer[1::2]):
            u = []
            carry = gate(x[0], y[0], 0)
            for a, b in zip(x, y):
                w = gate(a, b)
                u.append(gate(w, carry))
                carry = gate(gate(a, b, 8), gate(w, carry, 8), 14)
            nxt.append(u+[carry])
        layer = nxt
    sizes.append(check(n, lambda x: int(sum(x) >= 4), gates, gate(*layer[0][2:], 14)))
    gates = []
    # Extended Hamming [8,4,4].
    checks = [[i for i in range(n) if bit(i, j)] for j in range(3)] + [list(range(n))]
    out = fold([fold(c) for c in checks], 14)
    out = gate(out, out, 1)

    def member(x):
        return int(all(sum(x[i] for i in c) % 2 == 0 for c in checks))
    assert min(sum(x) for x in bits(n) if any(x) and member(x)) == 4
    sizes.append(check(n, member, gates, out))
    # Following two pointers in a table of four two-bit destinations.
    gates = []

    def mux(i, a, b):
        return gate(gate(a, i, 4), gate(b, i, 8), 14)
    out = mux(1, mux(0, 0, 2), mux(0, 4, 6))
    sizes.append(check(n, lambda x: x[2*(x[0]+2*x[1])], gates, out))
    print("linear circuit control sizes:", sizes)


def topology():
    # Planar crossing by sequential XOR updates, output in swapped order.
    for x, y in bits(2):
        a, b = x, y
        a ^= b
        b ^= a
        a ^= b
        assert (a, b) == (y, x)
    # 3-cube, exhaust all balanced placements and induced cross matchings.
    edges = [(i, j) for i, j in combinations(range(8), 2) if (i ^ j).bit_count() == 1]
    graph = {i: {j for j in range(8) if (i ^ j).bit_count() == 1} for i in range(8)}
    success = 0
    for a in subsets(range(8)):
        if not 8 <= 3*len(a) <= 16:
            continue
        cross = [(i, j) for i, j in edges if (i in a) != (j in a)]
        assert len(cross) >= min(len(a), 8-len(a))
        matching, banned = [], set()
        for u, v in cross:
            if banned.isdisjoint((u, v)):
                matching.append((u, v) if u in a else (v, u))
                banned |= {u, v} | graph[u] | graph[v]
        assert 2*3*4*len(matching) >= len(cross)

        def independent(s, t):
            selected = {p[0] for p, b in zip(matching, s) if b}
            selected |= {p[1] for p, b in zip(matching, t) if not b}
            return all(not {i, j} <= selected for i, j in edges)
        strings = list(bits(len(matching)))
        assert all(independent(x, x) for x in strings)
        assert all(not independent(x, y) or not independent(y, x) for x, y in combinations(strings, 2))
        success += 1
    # Exact bridge count on equality under prescribed two-shore separation.
    for n in range(1, 8):
        for k in range(n+1):
            need = n-k
            assert (1 << (need+k)) == 2**n
            if need:
                assert 2**(need+k-1) < 2**n
    print("balanced induced-matching checks:", success)


def erasure_probe():
    # For one band, lower data and guesses are inlined. A term is a triple
    # (world mask, required earlier answers, signed band queries).
    rng = Random(27107)
    r, q = 4, 3
    worlds = tuple(range(1 << r))

    def evaluate(circuits, raw, w, erased):
        answers = []
        chosen = []
        for terms in circuits:
            for index, (mask, previous, cells) in enumerate(terms):
                if not bit(mask, w) or any(answers[i] != b for i, b in previous):
                    continue
                if all(bool(bit(w, i) and i not in erased and raw[i] == a) == b for i, a, b in cells):
                    chosen.append((index, cells))
                    answers.append(1)
                    break
            else:
                answers.append(0)
                chosen.append(None)
        return tuple(answers), chosen

    def candidates(circuits, raw, erased):
        # Same output for all fillings of the erased addresses.
        result = {}
        for w in worlds:
            _, paths = evaluate(circuits, raw, w, erased)
            for i, path in enumerate(paths):
                if path:
                    for pos, (j, a, sign) in enumerate(path[1]):
                        if not sign and j in erased:
                            result[w, i, pos] = j, a
        return result

    checks, flips, earlier, flags = 0, 0, 0, 0
    full = (1 << len(worlds))-1
    for test in range(10):
        circuits = []
        for g in range(4):
            terms = []
            for _ in range(7):
                mask = full if rng.randrange(2) else rng.randrange(full)
                prev = [] if not g or not rng.randrange(2) else [(rng.randrange(g), rng.randrange(2))]
                cells = [(rng.randrange(r), rng.randrange(q), int(not rng.randrange(3)))
                         for _ in range(rng.randrange(1, 4))]
                terms.append((mask, prev, cells))
            circuits.append(terms)
        # Includes false -> true upon erasure, and true paths depending on
        # these false answers. All four hits can be recovered in the first test.
        if test == 0:
            circuits = [[(full, [], [(i, i % q, 0)])] for i in range(r)]
        for raw in product(range(q), repeat=r):
            orig = {w: evaluate(circuits, raw, w, set()) for w in worlds}
            reps = {}
            for w, (_, paths) in orig.items():
                pos = {i for path in paths if path for i, _, s in path[1] if s}
                for path in paths:
                    if path:
                        for j, a, s in path[1]:
                            if not s and not bit(w, j) and a == raw[j]:
                                reps.setdefault(j, (w, pos))
            for erased in subsets(sorted(reps)):
                gone = set(erased)
                if not gone or any(gone & reps[j][1] for j in gone):
                    continue
                checks += 1
                for j in gone:
                    w = reps[j][0]
                    old, paths = orig[w]
                    new, rerun = evaluate(circuits, raw, w, gone)
                    if old != new:
                        first = next(i for i, z in enumerate(zip(old, new)) if z[0] != z[1])
                        assert old[first] == 0
                        flips += 1
                        flags += int(old[-1] != new[-1] and first < len(old)-1)
                    elif paths != rerun:
                        assert all(u is None or v[0] <= u[0] for u, v in zip(paths, rerun))
                        earlier += 1
                    assert any(path and any(h in gone and raw[h] == a and not s for h, a, s in path[1])
                               for path in rerun)
                advice = []
                rest = set(gone)
                while rest:
                    cands = candidates(circuits, raw, rest)
                    key = min(k for k, (j, a) in cands.items() if a == raw[j])
                    advice.append(key)
                    rest.remove(cands[key][0])
                recv = [None if j in gone else a for j, a in enumerate(raw)]
                for key in advice:
                    j, a = candidates(circuits, recv, gone)[key]
                    recv[j] = a
                    gone.remove(j)
                assert tuple(recv) == raw
    assert min(checks, flips, earlier, flags) > 0
    print("band decodings:", checks, "activity changes:", flips,
          "earlier proofs:", earlier, "downstream changes:", flags)


def recursive_probe():
    # A code row reads direct earlier cells. Stages from highest to lowest.
    # Literal (g, a, sign) addresses row g or uses free bit a when g < 0.
    rng = Random(27113)
    num = 0
    for trial in range(25):
        circuits = []
        for g in range(7):
            circuits.append([[(rng.randrange(-1, 2*(g//2)), rng.randrange(2), rng.randrange(2))
                              for _ in range(2)] for _ in range(3)])
        for raw in bits(6):
            worlds = tuple(bits(2))
            actual = {}
            for x in worlds:
                ans = []
                for terms in circuits:
                    ans.append(int(any(all((x[a] if i < 0 else int(ans[i] and raw[i] == a)) == b
                                           for i, a, b in term) for term in terms)))
                actual[x] = ans

            def first(g, x, lower, h, known):
                for term in circuits[g]:
                    hits = set()
                    for i, a, b in term:
                        if i < 0:
                            ok = x[a] == b
                        elif raw[i] != a:
                            ok = not b
                        elif i < lower:
                            ok = actual[x][i] == b
                            if ok and not b:
                                hits.add(i)
                        elif i in h:
                            ok = known[i] == b
                        elif b:
                            sub = first(i, x, lower, h, known)
                            ok = sub is not None
                            if ok:
                                hits |= sub
                        else:
                            ok = False
                        if not ok:
                            break
                    else:
                        return hits
                return None

            h = set()
            for lower in (6, 4, 2, 0):
                extra = set()
                for x in worlds:
                    known = {}
                    for g in sorted(h | {6}):
                        proof = first(g, x, lower, h, known)
                        assert (proof is not None) == actual[x][g]
                        known[g] = int(proof is not None)
                        if proof:
                            extra |= {j for j in proof if j >= lower-2}
                h |= extra
                num += 1
    print("recursive list updates:", num)


def switch_probe():
    # Addresses 0..w, empty=-1. Unanswered live rows are None. On decoding
    # use all changed rows as fixed until their own batch has been restored.
    w, rows = 2, 3
    rng = Random(27008)

    def possible(f, state):
        for ix, term in enumerate(f):
            choices = [set(range(w+1)) if a is None else {a} for a in state]
            for i, a, sign in term:
                choices[i] &= {a} if sign else set(range(-1, w+1)) - {a}
            if all(choices):
                return ix, choices
        return None, None

    def encode(f, raw, live, ans, threshold):
        state = [None if mark else a for mark, a in zip(live, raw)]
        fixed = list(zip(raw, live))
        record = []
        while True:
            ix, allowed = possible(f, state)
            if ix is None:
                return 0, None
            batch = []
            for j, (i, _, _) in enumerate(f[ix]):
                if state[i] is None and i not in [x for x, _ in batch]:
                    batch.append((i, j))
            if not batch:
                return 1, None
            for i, j in batch:
                fixed[i] = min(allowed[i]), 0
                record.append((j, raw[i], ans[i], int(i == batch[-1][0])))
                state[i] = raw[i] if ans[i] else -1
            if len(record) >= threshold:
                return None, (tuple(fixed), tuple(record))

    def decode(f, fixed, rec):
        state = [a if not b else None for a, b in fixed]
        restored = list(fixed)
        ix = None
        for j, a, y, end in rec:
            if ix is None:
                ix, _ = possible(f, state)
                assert ix is not None
            i = f[ix][j][0]
            restored[i] = a, 1
            state[i] = a if y else -1
            if end:
                ix = None
        return tuple(restored)

    checks = [0]*rows
    for _ in range(15):
        f = [[(rng.randrange(rows), rng.randrange(w+1), rng.randrange(2)) for _ in range(w)]
             for _ in range(4)]
        for raw, live in product(product(range(w+1), repeat=rows), bits(rows)):
            hits = [False]*rows
            for ans in bits(rows):
                final = [a if not b or y else -1 for a, b, y in zip(raw, live, ans)]
                truth = any(all((final[i] == a) == s for i, a, s in t) for t in f)
                assert encode(f, raw, live, ans, rows+1)[0] == truth
                for t in range(1, rows+1):
                    val, data = encode(f, raw, live, ans, t)
                    if data and not hits[t-1]:
                        assert decode(f, *data) == tuple(zip(raw, live))
                        assert t <= len(data[1]) < t+w
                        hits[t-1] = True
                        checks[t-1] += 1
    assert all(checks)
    # For a fixed CNF: a base rejection has a rejecting certificate of this
    # width, which survives insertion at every untested live address.
    for r in range(2, 9):
        for tested in subsets(range(r)):
            if len(tested) < r:
                z = next(i for i in range(r) if i not in tested)
                assert all(not bit(1 << z, j) for j in tested)
    print("switch inversions:", checks)


def final_adversary():
    # Universal verifiers are represented after switching by CNFs.
    # A false clause is a path certificate. Protect it even when another
    # advice string becomes correct only after the preceding deletion.
    rng = Random(27013)
    m, k, count, cap = 7, 13, 5, 2
    steps = 0
    for trial in range(120):
        advice = []
        for j in range(count):
            # Start with a predictor for arbitrary subsets of positive inputs.
            wanted = set(range(j))
            cnfs = []
            for i in range(m):
                formula = [[(rng.randrange(m), rng.randrange(k), bool(rng.randrange(2)))
                            for _ in range(cap)] for _ in range(3)]
                if i in wanted:
                    formula = []
                else:
                    formula.insert(0, [(i, rng.randrange(k), True) for _ in range(cap)])
                cnfs.append(formula)
            advice.append(cnfs)
        marked, protected, locked = {}, set(), set()

        def failed_clause(formula):
            return next((c for c in formula
                         if not any((marked.get(x) == z) == b for x, z, b in c)), None)

        def correct(cnfs):
            return all((failed_clause(f) is None) == (i in marked) for i, f in enumerate(cnfs))

        for _ in range(count):
            good = [j for j, tests in enumerate(advice) if correct(tests)]
            assert not locked.intersection(good)
            if not good:
                break
            j = good[0]
            x = min(set(range(m)) - set(marked))
            clause = failed_clause(advice[j][x])
            protected.update((i, z) for i, z, _ in clause)
            marked[x] = next(z for z in range(k) if (x, z) not in protected)
            locked.add(j)
            steps += 1
        assert not any(map(correct, advice))
    # Sparse-world count advice. Each choice of j other positive rows
    # corresponds to a forbidden j-fold conjunction of marks.
    examples = 0
    for world in product((-1, 0, 1), repeat=5):
        count = sum(a >= 0 for a in world)
        for i in range(5):
            clauses = combinations([(j, a) for j in range(5) if j != i for a in range(2)], count)
            answer = all(any(world[j] != a for j, a in clause) for clause in clauses)
            assert answer == (world[i] >= 0)
            examples += 1
    # Independence extraction on all directed graphs on four vertices.
    edges = list(permutations(range(4), 2))
    for chosen in subsets(edges):
        p = max(sum(i == j for i, _ in chosen) for j in range(4))
        remaining, independent = set(range(4)), set()
        while remaining:
            nbrs = {i: {j for j in remaining if (i, j) in chosen or (j, i) in chosen} for i in remaining}
            i = min(remaining, key=lambda j: len(nbrs[j]))
            assert len(nbrs[i]) <= 2*p
            independent.add(i)
            remaining -= nbrs[i] | {i}
        assert len(independent)*(2*p+1) >= 4
        assert not any({i, j} <= independent for i, j in chosen)
    print("locked strings:", steps, "count-advice cells:", examples, "dependency graphs:", 2**len(edges))


def numerical_scales():
    # Explicit exponents for the sampling and two conditioning estimates.
    for a in (1, 2, 4):
        for n in (2**16, 2**20, 2**24):
            s = n**a
            k, sample = s, s**5
            names = 4*k*ceil_log(8*(k+1)+1)
            assert names*sample*1000 < s**9
            assert (s+1+names*(n+1))*2000 < sample
            d = a+4
            length, b = 3*n+1, 2*n**a
            log_worlds = ceil_log(b+1)+2*n*b
            for c in (2, 20, 100):
                budget = n**c
                lower, bound = length, 0
                while lower < budget:
                    probes = 2*budget*(bound+1)
                    r = budget**3*(bound+1)
                    assert 2*(log_worlds+ceil_log(probes)+ceil_log(budget)+length) < length**d
                    assert 10*budget*(bound+1) < r*length**d
                    bound += (2*probes+1)*r
                    lower = lower**d
                too_large = ceil_log(b*(bound+1))+n//12+2 >= n-n//3
                assert too_large == (n == 2**16 and c == 100)
    print("sampling and address scale checks passed")


def main():
    check_run()
    table_probe()
    gate_probe()
    join_probe()
    peel_probe()
    hostile_controls()
    topology()
    hash_probe()
    calibration()
    trigger_probe()
    erasure_probe()
    recursive_probe()
    switch_probe()
    final_adversary()
    numerical_scales()
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
