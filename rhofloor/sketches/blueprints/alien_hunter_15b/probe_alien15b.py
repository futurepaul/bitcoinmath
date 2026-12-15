"""Finite checks for 15B. Run with assertions enabled, as in ALIEN_HUNT_15B.md."""

import ast
import itertools
import random
from fractions import Fraction
from functools import lru_cache, reduce
from math import comb
from operator import xor
from pathlib import Path


def bits(x):
    while x:
        yield x & -x
        x &= x - 1


# A polynomial is the symmetric difference of squarefree monomial masks.
ZERO = frozenset()
ONE = frozenset([0])


def multiply(a, b):
    return reduce(xor, (frozenset([i | j]) for i in a for j in b), ZERO)


def value(p, x):
    return sum(x & i == i for i in p) & 1


def substitute(p, variables):
    return reduce(xor, (reduce(multiply, (variables[t] for t in bits(i)), ONE)
                        for i in p), ZERO)


def quadratics(n):
    return [i for i in range(1 << n) if i.bit_count() <= 2]


def random_quad(rng, n):
    return frozenset(i for i in quadratics(n) if rng.getrandbits(1))


def bias(p, n):
    """Unnormalized sign sum. Eliminate a pair by summing uv+uA+vB+C."""
    scale = 1
    while True:
        edge = min((i for i in p if i.bit_count() == 2), default=0)
        if not edge:
            return 0 if p - ONE else (-scale if p else scale) << n
        u, v = bits(edge)
        a = frozenset(i ^ u for i in p if i & u and i != edge)
        b = frozenset(i ^ v for i in p if i & v and i != edge)
        p = frozenset(i for i in p if not i & edge) ^ multiply(a, b)
        n -= 2
        scale *= 2


def walsh(a):
    a = list(a)
    h = 1
    while h < len(a):
        for block in range(0, len(a), 2 * h):
            for i in range(block, block + h):
                a[i], a[i + h] = a[i] + a[i + h], a[i] - a[i + h]
        h *= 2
    return a


def mix(polys, mask):
    return reduce(xor, (p for i, p in enumerate(polys) if mask >> i & 1), ZERO)


def walsh_count(n, polys, top):
    spec = walsh(top(y) for y in range(1 << len(polys)))
    s = sum(c * bias(mix(polys, y), n) for y, c in enumerate(spec) if c)
    count, rem = divmod(s, len(spec))
    assert rem == 0
    return count, sum(bool(c) for c in spec)


def evaluate(polys, x):
    return sum(value(p, x) << i for i, p in enumerate(polys))


def gf_mult(x, y):
    result = 0
    while y:
        if y & 1:
            result ^= x
        y >>= 1
        x = (x << 1) ^ (0x11B if x & 128 else 0)
    return result


def masks256(m):
    """Powering masks with repetitions, using the low coordinate functional."""
    assert 1 <= m <= 256
    for a in range(256):
        powers = [1]
        for _ in range(m - 1):
            powers.append(gf_mult(powers[-1], a))
        row = [sum((gf_mult(b, p) & 1) << i for i, p in enumerate(powers))
               for b in bits(255)]
        masks = [0]
        for v in row:
            masks += [k ^ v for k in masks]
        yield from masks


def small_histogram(m):
    assert 1 <= m <= 10
    freq = [0] * (1 << m)
    for k in masks256(m):
        freq[k] += 1
    signs = walsh(freq)
    assert signs[0] == 65536 and all(0 <= s <= (m - 1) * 256 for s in signs[1:])
    return freq


def mq_estimate(n, equations):
    """Average a linear-character test over F_256^2, merging equal masks."""
    freq = small_histogram(len(equations))
    est = sum(c * bias(mix(equations, k), n) for k, c in enumerate(freq) if c)
    return Fraction(est, 65536 << n), sum(bool(c) for c in freq)


def check_mq():
    rng = random.Random(1501)
    for n in range(1, 9):
        for _ in range(15):
            p = random_quad(rng, n)
            assert bias(p, n) == sum((-1) ** value(p, x) for x in range(1 << n))
    for a in range(1, 256):
        p = 1
        for _ in range(255):
            p = gf_mult(p, a)
        assert p == 1
    n = 10
    equations = [ONE ^ frozenset([3 << j]) for j in range(0, n, 2)]
    print("1A 120 quadratic checks. Dense Walsh and MQ, n=10")
    dense = [random_quad(rng, n) for _ in range(6)]
    for name, top in [("AND", lambda y: int(y == 63)),
                      ("MAJ", lambda y: int(y.bit_count() >= 3)),
                      ("MOD3", lambda y: int(y.bit_count() % 3 == 0))]:
        count, terms = walsh_count(n, dense, top)
        assert count == sum(top(evaluate(dense, x)) for x in range(1 << n))
        print(name, "count", count, "terms", terms)
    # A three-answer signed OR, using joint all-zero events and inclusion-exclusion.
    groups = [equations, dense[:2], dense[2:5]]
    result = Fraction(0)
    for mask in range(1, 8):
        eqs = [p for i, group in enumerate(groups) if mask >> i & 1 for p in group]
        target = Fraction(sum(not evaluate(eqs, x) for x in range(1 << n)), 1 << n)
        est, calls = mq_estimate(n, eqs)
        assert 0 <= est - target <= Fraction(len(eqs) - 1, 256)
        if mask == 1:
            assert target == Fraction(1, 1024)
            print("AND_n", target, "estimate", est, "merged masks", calls)
        result += (-1) ** (mask.bit_count() + 1) * est
    target = Fraction(sum(any(not evaluate(g, x) for g in groups)
                          for x in range(1 << n)), 1 << n)
    assert abs(target - result) <= Fraction(7 * 9, 256)
    print("OR3", target, "estimate", result, "absolute error", abs(target - result))
    # Project AND_102 three times, keeping a different block of 34 inputs each
    # time and fixing the other positions to one. Join the surviving equations.
    # Each selected residual 1+xy has mean sign -1/2 on its own two variables.
    eqs = [ONE ^ frozenset([3 << i]) for i in range(0, 102, 2)]
    for k in (0, 1, 12345, (1 << 51) - 1):
        assert bias(mix(eqs, k), 102) == (-1)**k.bit_count() << (102-k.bit_count())
    numerator = sum((-1)**k.bit_count() << (102-k.bit_count()) for k in masks256(51))
    estimate = Fraction(numerator, 65536 << 102)
    assert 0 <= estimate - Fraction(1, 1 << 102) <= Fraction(50, 256)
    print("3 projections AND102, exact 1/2^102, 65536 signs, CAPP", estimate)
    for q in (1, 2, 3):
        assert max(m for m in range(n + 1) if q * m < n) == (n - 1) // q
    for m in range(2, 11):
        assert all(walsh(int(i == 0) for i in range(1 << m)))
        spec = walsh(int(i.bit_count() % 3 == 0) for i in range(1 << m))
        if m % 3:
            assert all(spec[1:])


def independent(n, groups):
    # Greedy minimum-degree independent set in the co-occurrence graph.
    adj = {i: set() for i in bits((1 << n) - 1)}
    for group in groups:
        for p, _, _ in group:
            support = set(bits(reduce(int.__or__, p, 0)))
            for u in support:
                adj[u].update(support - {u})
    free = []
    remaining = set(adj)
    while remaining:
        u = min(remaining, key=lambda i: (len(adj[i] & remaining), i))
        free.append(u)
        remaining -= adj[u] | {u}
    return free


def partition(p, h):
    left, right, cross = set(), set(), []
    for t in p:
        a, b = t % (1 << h), t >> h
        if not b:
            left.add(a)
        elif not a:
            right.add(b)
        else:
            cross.append((a, b))
    return left, right, cross


def score(groups, z, x):
    return tuple(sum(w * (value(p, x) ^ ((mask & z).bit_count() & 1))
                     for p, mask, w in group) for group in groups)


def split_sum(k, phase, weights, accept):
    """Sum a quadratic sign with a predicate of a constant number of small scores."""
    h = k // 2
    left, right, cross = partition(phase, h)
    origin = weights(0)
    table = {}
    for x in range(1 << h):
        w = weights(x)
        if w not in table:
            table[w] = [0] * (1 << h)
        table[w][x] = (-1) ** value(left, x)
    for w in table:
        table[w] = walsh(table[w])
    s = 0
    for y in range(1 << (k - h)):
        index = reduce(xor, (a for a, b in cross if b & y), 0)
        shift = tuple(v - u for v, u in zip(weights(y << h), origin))
        s += (-1) ** value(right, y) * sum(
            row[index] for w, row in table.items()
            if accept(tuple(a + b for a, b in zip(w, shift))))
    return s


def structured(n, dense, groups, accept):
    """Each score term is weight * (local bit XOR a parity of the dense bits)."""
    free = independent(n, groups)
    fixed = sorted(set(bits((1 << n) - 1)) - set(free))
    k, b = len(free), len(dense)
    total = 0
    for a in range(1 << len(fixed)):
        var = {u: frozenset([1 << i]) for i, u in enumerate(free)}
        var.update({u: ONE if a >> i & 1 else ZERO for i, u in enumerate(fixed)})
        polys = [substitute(p, var) for p in dense]
        local = [[(substitute(p, var), mask, w) for p, mask, w in group]
                 for group in groups]
        for z in range(1 << b):
            for f in range(1 << b):
                total += (-1) ** (z & f).bit_count() * split_sum(
                    k, mix(polys, f), lambda x: score(local, z, x),
                    lambda t: accept(z, t))
    count, rem = divmod(total, 1 << b)
    assert rem == 0
    return count, k, 1 << (len(fixed) + 2 * b)


def check_scores():
    rng = random.Random(1503)
    n = 12
    raw = [(frozenset([1 << i]), 0, 1) for i in range(n)]
    for name, pred in [("AND", lambda z, t: t[0] == n),
                       ("MAJ", lambda z, t: t[0] >= n // 2),
                       ("MOD3", lambda z, t: t[0] % 3 == 0)]:
        out = structured(n, [], [raw], pred)
        assert out[0] == sum(pred(0, (x.bit_count(),)) for x in range(1 << n))
        print("1B raw", name, "count/free/sign sums", out)
    # Three projected copies of one full-degree witness, each with a dense bit.
    q = random_quad(rng, n)
    dense, groups = [], []
    for j in range(3):
        var = {1 << i: frozenset([1 << ((i + j) % n)]) ^ (ONE if i < j else ZERO)
               for i in range(n)}
        dense.append(substitute(q, var))
        groups.append([(var[1 << i], 0, 1) for i in range(n)])
    witness = lambda z, w: (w == n) ^ z
    assert sum(witness(value(q, x), x.bit_count()) for x in range(1 << n)) % 2
    pred = lambda z, t: any(witness(z >> i & 1, w) for i, w in enumerate(t))
    c, k, terms = structured(n, dense, groups, pred)
    assert c % 2 and c == sum(pred(evaluate(dense, x), score(groups, 0, x)) for x in range(1 << n))
    print("3 projected copies OR", c, "degree", n if c % 2 else "<n", "free", k, "sums", terms)
    local = [(frozenset([3 << i]), i % 3 + 1, (-1) ** i * (i + 1))
             for i in range(0, n, 2)]
    pred = lambda z, t: (t[0] >= 6) ^ (t[1] % 3 == 0) ^ (z & 1)
    c, k, terms = structured(n, dense[:2], [local, raw], pred)
    assert c == sum(pred(z, score([local, raw], z, x))
                    for x in range(1 << n) for z in [evaluate(dense[:2], x)])
    print("mixed local+dense THR/MOD3", c, "free", k, "sums", terms)
    # A full-degree 20-bit example, with an independent Dickson/singleton check.
    n = 20
    q = frozenset(i | j for i, j in itertools.combinations(bits((1 << n) - 1), 2)
                  if rng.getrandbits(1))
    raw = [(frozenset([1 << i]), 0, 1) for i in range(n)]
    out = structured(n, [q], [raw], lambda z, t: (t[0] == n) ^ z)
    assert out[0] == ((1 << n) - bias(q, n)) // 2 + (-1) ** value(q, (1 << n) - 1)
    assert out[0] % 2
    print("AND20 XOR dense quadratic count/free/sign sums", out)


# Circuit masks put the constant in bit zero, then inputs and ordered gates.
def circuit(n, s, family):
    rng = random.Random(15000 + s)
    h = s - 1
    x = [2 << i for i in range(n)]
    g = [2 << (n + i) for i in range(h)]
    gates = []
    for i in range(h):
        if family == "layered":
            # A 3 by 7 rectangle, then products of sums across the same cut.
            a = x[3 + i % 7] if i < 21 else rng.randrange(1, 128) << 4
            b = x[i // 7] if i < 21 else rng.randrange(1, 8) << 1
        elif family == "shared":
            if i < 2:
                a, b = x[2*i:2*i+2]
            else:
                a, b = rng.randrange(1, 1 << (n + 1)), g[i % 2]
        elif family == "path":
            # Local pairs in two disjoint five-bit blocks. No edge crosses blocks.
            u = 5 * (i % 2)
            a, b = list(itertools.combinations(x[u:u+5], 2))[i // 2 % 10]
            if i >= 20:
                a ^= g[i - 20]
        elif family == "iterated":
            if i < n - 1:
                a, b = (g[i - 1] if i else x[0]), x[i + 1]
            else:
                a, b = g[i - 1] ^ x[i % n], x[(i + 3) % n] ^ 1
        else:
            assert family == "generic"
            a, b = (rng.randrange(2, 1 << (n + 1 + i)) for _ in range(2))
        gates.append((a, b))
    gates.append((sum(g), x[0] ^ x[-1]))
    return gates


def trace(n, gates, x):
    z = 2*x + 1
    for i, (l, r) in enumerate(gates):
        z |= (((z & l).bit_count() & (z & r).bit_count()) & 1) << (n + 1 + i)
    return z >> (n + 1)


def static_basis(n, helpers):
    """Maximize the dimension with all mixed differences zero on ALL cosets."""
    size = 1 << n
    best = []

    @lru_cache(None)
    def compatible(u):
        d = [a ^ helpers[x ^ u] for x, a in enumerate(helpers)]
        vs = 0
        for v in range(1, size):
            if d[v] == d[0] and all(d[x ^ v] == a for x, a in enumerate(d)):
                vs |= 1 << v
        return vs

    # Candidates are a subspace minus zero. Use strictly increasing low pivots.
    higher = {t: sum(1 << i for i in range(2*t, size, 2*t)) for t in bits(size - 1)}

    def visit(basis, candidates):
        nonlocal best
        if len(basis) > len(best):
            best = basis
        for u in bits(candidates):
            i = u.bit_length() - 1
            pivot = i & -i
            if len(basis) + n - (pivot.bit_length() - 1) <= len(best):
                continue
            new = candidates & higher[pivot]
            if len(basis) + 1 + new.bit_count().bit_length() <= len(best):
                continue
            new &= compatible(i)
            if len(basis) + 1 + new.bit_count().bit_length() > len(best):
                visit(basis + [i], new)

    visit([], (1 << size) - 2)
    return best


def form(mask, wires):
    return reduce(xor, (wires[t.bit_length() - 1] for t in bits(mask)), 0)


def affine_poly(mask):
    return frozenset(t >> 1 for t in bits(mask))


def branches(gates, wires, n, allow_split):
    """Last gate alone is terminal in all five families."""
    for i in range(len(wires) - 1 - n, len(gates) - 1):
        l, r = (form(m, wires) for m in gates[i])
        if l < 2 or r < 2:
            wires.append(l * r)
        elif l >> 1 == r >> 1:
            wires.append(l if l == r else 0)
        else:
            assert allow_split
            p = 1 << (l.bit_length() - 1)
            counts = leaves = 0
            for b in (0, 1):
                child = [a ^ l ^ b if a & p else a for a in wires]
                c, t = branches(gates, child, n, True)
                counts += c
                leaves += t
            return counts, leaves
    q = multiply(*(affine_poly(form(mask, wires)) for mask in gates[-1]))
    # Count distinct still-free coordinates, including isolated ones.
    k = (reduce(int.__or__, wires[1:n+1], 0) >> 1).bit_count()
    return ((1 << k) - bias(q, k)) // 2, 1


def cut_count(n, gates, basis):
    fixed = sorted(set(bits((1 << n) - 1)) - {u & -u for u in basis})
    assert len(basis) + len(fixed) == n
    count = 0
    for assignment in range(1 << len(fixed)):
        offset = sum(t for i, t in enumerate(fixed) if assignment >> i & 1)
        wires = [1] + [int(bool(offset & t)) |
                       sum(2 << i for i, u in enumerate(basis) if u & t)
                       for t in bits((1 << n) - 1)]
        count += branches(gates, wires, n, False)[0]
    return count


def path_count(n, gates):
    """Two five-input blocks and an XOR accumulator for each block."""
    tables = []
    for side in (0, 1):
        active = [i for i in range(len(gates) - 1) if i % 2 == side]
        mask = (31 << (5 * side + 1)) | 1
        table = [[0, 0], [0, 0]]
        for i in active:
            assert all(a & ~mask == 0 for a in gates[i])
            mask |= 2 << (n + i)
        for x in range(32):
            z, parity = 1 + (x << (1 + 5 * side)), 0
            for i in active:
                l, r = gates[i]
                bit = (z & l).bit_count() & (z & r).bit_count() & 1
                z |= bit << (n + 1 + i)
                parity ^= bit
            table[(x >> (4 * side)) & 1][parity] += 1
        tables.append(table)
    assert gates[-1] == (((1 << (len(gates) - 1)) - 1) << (n + 1), 2 ^ (1 << n))
    return sum(tables[0][x][p] * tables[1][1-x][1-p] for x in (0, 1) for p in (0, 1))


def sweep():
    n = 10
    print("2A n=10 family s h lin static-leaves left-leaves count")
    for family in ("layered", "shared", "path", "iterated", "generic"):
        for s in (15, 20, 30):
            gates = circuit(n, s, family)
            t = [trace(n, gates, x) for x in range(1 << n)]
            actual = sum(v >> (s - 1) for v in t)
            basis = static_basis(n, [v % (1 << (s - 1)) for v in t])
            lin = n - len(basis)
            naive, leaves = branches(gates, [1] + [2 << i for i in range(n)], n, True)
            assert actual == naive == cut_count(n, gates, basis)
            if family == "path":
                assert actual == path_count(n, gates)
            if family == "iterated":
                assert lin == n - 1
            print(family, s, s-1, lin, 1 << lin, leaves, actual)
    # A wire cut keeps consistency equations. On the first two branches the
    # products below are affine, even though y = x0*x1 is nonlinear globally.
    for y, a in itertools.product(range(2), repeat=2):
        xs = [x for x in range(16) if x & 1 == a and (a & (x >> 1)) == y]
        assert len(xs) == (4 if a else 8 * (1 - y))
    for d in range(1, 6):
        pairs = sum(not a or not b or a == b for a, b in itertools.product(range(1 << d), repeat=2))
        assert pairs == 3 * (1 << d) - 2


def compile_cnf(n, clauses, parity=False, share=False):
    """Literal masks specify false bits. Reuse ordered proper prefixes optionally."""
    gates, cache, outputs = [], {}, []

    def product(a, b):
        gates.append((a, b))
        return 1 << (n + len(gates))

    for clause in clauses:
        z = clause[0]
        for j, b in enumerate(clause[1:], 2):
            prefix = clause[:j]
            if not share or j == len(clause) or prefix not in cache:
                cache[prefix] = product(z, b)
            z = cache[prefix]
        outputs.append(1 ^ z)
    out = (1 ^ reduce(xor, (1 ^ x for x in outputs), 0) if parity
           else reduce(product, outputs))
    used = reduce(int.__or__, (l | r for l, r in gates), 0)
    return gates, out, (used >> (n + 1)).bit_count()


def degree(table):
    a = list(table)
    for t in bits(len(a) - 1):
        for i in range(len(a)):
            if t & i:
                a[i] ^= a[i ^ t]
    return max((i.bit_count() for i, v in enumerate(a) if v), default=0)


def check_cnf():
    print("2B disjoint k m s h parity-s parity-h")
    for k, m in [(2, 3), (3, 1), (3, 3), (4, 3), (5, 2)]:
        n = k * m
        clauses = [tuple((2 << i) ^ (i % 2) for i in range(j, j + k))
                   for j in range(0, n, k)]
        for parity in (False, True):
            gates, out, h = compile_cnf(n, clauses, parity)
            expected = (m*(k-1), m*(k-2)) if parity else (n-1, n-2)
            assert (len(gates), h) == expected
            table = []
            for x in range(1 << n):
                z = 2*x+1
                violations = sum(all((z & a).bit_count() & 1 for a in c) for c in clauses)
                result = ((z | (trace(n, gates, x) << (n+1))) & out).bit_count() & 1
                assert result == (1 - violations % 2 if parity else int(not violations))
                table.append(result)
            assert degree(table) == (k if parity else n)
        print(k, m, n-1, n-2, *expected)
    clauses = [(2, 4, 8), (2, 4, 16), (2, 4, 32)]
    for parity in (False, True):
        a, o, h = compile_cnf(5, clauses, parity, True)
        b, p, _ = compile_cnf(5, clauses, parity)
        assert (len(a), h) == ((4, 1) if parity else (6, 5))
        for x in range(32):
            t = 2*x + 1
            assert (((trace(5, a, x) << 6 | t) & o).bit_count() ^
                    ((trace(5, b, x) << 6 | t) & p).bit_count()) & 1 == 0
    # Every nonzero pattern occurs on these disjoint blocks. No short sketch works.
    for m in range(1, 5):
        for rows in itertools.product(range(1 << m), repeat=m-1):
            assert any(all((row & v).bit_count() % 2 == 0 for row in rows)
                       for v in range(1, 1 << m))
    clauses = list(itertools.islice(itertools.combinations([2 << i for i in range(100)], 3), 427))
    for parity in (False, True):
        gates, _, h = compile_cnf(100, clauses, parity)
        print("n=100 m=427 parity", parity, len(gates), h)
        assert (len(gates), h) == ((854, 427) if parity else (1280, 1279))
    for a in (8765, 8040, 6943):
        print("modeled rate", Fraction(a, 10000), "cutoff", Fraction(10000-a, a))


def check_transfer():
    print("3A pair penalty, projections and closure")
    for u, v, w, z in itertools.product(range(2), repeat=4):
        e = u*v - 2*u*z - 2*v*z + 3*z + z*w
        twice = -u-v+3*z+w-(u^v)+2*(u^z)+2*(v^z)-(z^w)
        assert twice == 2*e and e >= u*v*w and (z != u*v or e == u*v*w)
    # Every Boolean combination on <= 3 MQ answers via real Mobius inversion.
    # The l1 bound uses one constant and sum_{j>0} binom(q,j) 2^(j-1).
    worst = []
    for q in (1, 2, 3):
        norms = []
        for table in itertools.product(range(2), repeat=1 << q):
            c = list(table)
            for b in bits((1 << q) - 1):
                for i in range(1 << q):
                    if b & i:
                        c[i] -= c[i ^ b]
            for i in range(1 << q):
                assert table[i] == sum(v for j, v in enumerate(c) if j & i == j)
            norms.append(sum(map(abs, c[1:])))
        assert max(norms) == (3**q - 1)//2
        worst.append(max(norms))
    print("maximum nonconstant l1", worst)
    # On 3 variables no quadratic vanishes on 7 points without vanishing on 8.
    qs = [frozenset(t for j, t in enumerate(quadratics(3)) if mask >> j & 1)
          for mask in range(128)]
    assert all(sum(value(p, x) for x in range(8)) != 1 for p in qs)
    literals = [ZERO, ONE] + [frozenset([i]) ^ b for i in (1, 2, 4) for b in (ZERO, ONE)]
    for image in itertools.product(literals, repeat=3):
        var = dict(zip((1, 2, 4), image))
        for p in qs:
            r = substitute(p, var)
            assert all(i.bit_count() <= 2 for i in r)
        for x in range(8):
            assert value(substitute(qs[-1], var), x) == value(qs[-1], evaluate(image, x))
    assert degree([int(i != 0) for i in range(8)]) == 3
    assert degree([int(i.bit_count() % 3 == 0) for i in range(8)]) == 2
    # MOD3 on four bits has five accepts, ruling out an F2 degree-two collapse.
    assert degree([int(i.bit_count() % 3 == 0) for i in range(16)]) == 4
    for m in range(2, 8):
        for bad in range(1, 1 << m):
            assert sum(not (bad & a).bit_count() % 2 for a in range(1 << m)) == 1 << (m-1)
    print("128 quadratics x 512 projections; 16 penalty cases; 276 Boolean tops")
    for c in (Fraction(3), Fraction(11, 10)):
        print("target", c, "pair XOR rate", 2*c, "direct triple rate", 3*c)


def matmul(a, b):
    """Strassen on square matrices of the same power-of-two dimension."""
    if len(a) == 1:
        return [[a[0][0] * b[0][0]]]
    k = len(a)//2

    def split(t):
        return [[row[j:j+k] for row in t[i:i+k]] for i in (0, k) for j in (0, k)]

    def add(x, y, sign=1):
        return [[u + sign*v for u, v in zip(r, s)] for r, s in zip(x, y)]

    a, b0, c, d = split(a)
    e, f, g, h = split(b)
    p = matmul(add(a, d), add(e, h))
    q = matmul(add(c, d), e)
    r = matmul(a, add(f, h, -1))
    s = matmul(d, add(g, e, -1))
    t = matmul(add(a, b0), h)
    u = matmul(add(c, a, -1), add(e, f))
    v = matmul(add(b0, d, -1), add(g, h))
    return ([l + j for l, j in zip(add(add(add(p, s), t, -1), v), add(r, t))] +
            [l + j for l, j in zip(add(q, s), add(add(add(p, q, -1), r), u))])


def triangle(n, dense, group, pred, extra=ZERO):
    """Single nonnegative integral score, three equal blocks, packed signed counts."""
    assert n % 3 == 0
    h = n//3
    m = 1 << h
    blocks = [(m-1) << (h*i) for i in range(3)]
    scopes = [blocks[i] | blocks[(i+1) % 3] for i in range(3)]
    base = 1 << (n+2)
    total = 0
    for z in range(1 << len(dense)):
        for f in range(1 << len(dense)):
            edge = [[], [], []]
            phase = [set(), set(), set()]
            for term in group:
                support = reduce(int.__or__, term[0], 0)
                edge[next(i for i, s in enumerate(scopes) if not support & ~s)].append(term)
            for t in mix(dense, f) ^ extra:
                phase[next(i for i, s in enumerate(scopes) if not t & ~s)].add(t)
            matrices = []
            for i in range(3):
                def entry(x):
                    return (-1) ** value(phase[i], x) * base ** score([edge[i]], z, x)[0]
                matrices.append([[entry((u << (i*h)) | (v << (((i+1) % 3)*h)))
                                  for v in range(m)] for u in range(m)])
            ab = matmul(matrices[0], matrices[1])
            encoded = sum(ab[i][j]*matrices[2][j][i] for i in range(m) for j in range(m))
            for w in range(1 + sum(t[2] for t in group)):
                digit = (encoded + base//2) % base - base//2
                if pred(z, w):
                    total += (-1) ** (z & f).bit_count() * digit
                encoded = (encoded - digit)//base
            assert encoded == 0
    assert total % (1 << len(dense)) == 0
    return total >> len(dense)


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def check_triangle():
    n = 9
    rng = random.Random(1515)
    dense = [random_quad(rng, n) for _ in range(2)]
    group = [(frozenset([i | j]), rng.randrange(1, 4), rng.randrange(1, 4))
             for i, j in itertools.combinations(bits((1 << n)-1), 2)]
    pred = lambda z, w: (w % 3 == 0) ^ (z == 2)
    result = triangle(n, dense, group, pred)
    assert result == sum(pred(z, score([group], z, x)[0]) for x in range(1 << n)
                         for z in [evaluate(dense, x)])
    print("1C complete graph n=9 dense masks=2 terms=36 triangle count", result)
    eqs = [random_quad(rng, n) for _ in range(3)]
    target = Fraction(sum(not evaluate(eqs, x) and pred(z, score([group], z, x)[0])
                          for x in range(1 << n) for z in [evaluate(dense, x)]), 1 << n)
    estimate = Fraction(sum(c * triangle(n, dense, group, pred, mix(eqs, k))
                            for k, c in enumerate(small_histogram(3))), 65536 << n)
    assert 0 <= estimate - target <= Fraction(2, 256)
    print("triangle AND dense MQ exact", target, "estimate", estimate)
    for n in range(3, 9):
        low = [s for s in range(1 << n) if s.bit_count() < n / 2]
        mon = [sum(1 << x for x in range(1 << n) if x & s == s) for s in low]
        maj = sum(1 << x for x in range(1 << n) if x.bit_count() >= n / 2)
        assert rank(mon + [t & maj for t in mon]) == 2 * len(mon)
    print("majority augmented rank 2*dim for n=3..8")


def check_mod3():
    # Coordinates (a,b) mean a+b*omega in Q[omega], omega^2=-1-omega.
    def times(x, y):
        a, b = x
        c, d = y
        return a*c - b*d, a*d + b*c - b*d

    def plus(x, y):
        return x[0]+y[0], x[1]+y[1]

    k = 75
    central = comb(k-1, (k-1)//2)
    assert 48 * 2**(2*k-2) < (k * central)**2
    assert Fraction(15, 16) * Fraction(112, 81) - Fraction(5, 4) > Fraction(1, 24)
    assert Fraction(k, 1 << k) / (512*k) == Fraction(1, 1 << 84)
    print("MOD3 block 75 central", central, "saving >= 2^-84 times complete-block length")
    # Small analogue: three 3-bit blocks, retain at most one correction.
    # Check every Fourier coefficient by a second transform of the point values.
    k = 3
    roots = [(1, 0), (0, 1), (-1, -1)]
    for n in range(1, 13):
        m = (n+1)//2
        residue = next(a for a in range(3) if (m-2*a) % 3)
        masks = [(3 << j) & ((1 << n)-1) for j in range(0, n, 2)]
        assert sum(sum(x & t == t for t in masks) % 3 == residue
                   for x in range(1 << n)) % 2 == 1
    for a, b in itertools.product(range(3), repeat=2):
        product = times(roots[a], roots[-b])
        assert product == roots[(a + (3-b)) % 3]
        joint = reduce(plus, (roots[(a*i+b*j) % 3] for i, j in
                              itertools.product(range(3), repeat=2)))
        assert joint == (9 * (a == b == 0), 0)
    f = [roots[i.bit_count() % 3] for i in range(1 << k)]
    maj = [1 if i.bit_count() <= k//2 else -1 for i in range(1 << k)]

    def transform(a):
        return list(zip(walsh(x for x, _ in a), walsh(y for _, y in a)))

    coeff = transform(f)[1]
    tau = walsh(maj)[1]
    h = [times(coeff, (Fraction(sign, tau), 0)) for sign in maj]
    g = [plus(u, times((-1, 0), v)) for u, v in zip(f, h)]
    gh, hh = transform(g), transform(h)
    assert all(gh[1 << i] == (0, 0) for i in range(k))

    def truncated(gs, hs, mask):
        a, b = (1, 0), (0, 0)
        for j in range(3):
            i = (mask >> (k*j)) & 7
            a, b = times(a, gs[i]), plus(times(b, gs[i]), times(a, hs[i]))
        return plus(a, b)

    ts = [truncated(g, h, i) for i in range(512)]
    spec = transform(ts)
    assert spec == [truncated(gh, hh, i) for i in range(512)]
    for i in range(512):
        if sum(((i >> j) & 7).bit_count() == 1 for j in (0, 3, 6)) > 1:
            assert spec[i] == (0, 0)
    rng = random.Random(1575)
    qs = [random_quad(rng, 7) for _ in range(9)]
    for j in range(2):
        assert sum(spec[i][j] * bias(mix(qs, i), 7) for i in range(512)) == (
            512 * sum(ts[evaluate(qs, x)][j] for x in range(128)))
    print("toy truncation: 512 exact coefficient checks, support",
          sum(v != (0, 0) for v in spec), "budget", 5**3 + 3*3*5**2)


def main():
    check_mq()
    check_scores()
    check_mod3()
    check_triangle()
    sweep()
    check_cnf()
    check_transfer()
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    names = {f.name for f in tree.body if isinstance(f, ast.FunctionDef)}
    calls = {i.func.id for i in ast.walk(tree) if isinstance(i, ast.Call)
             and isinstance(i.func, ast.Name)}
    assert not names - calls, names - calls
    print("PASS; unused top-level defs 0 /", len(names))


if __name__ == "__main__":
    main()
