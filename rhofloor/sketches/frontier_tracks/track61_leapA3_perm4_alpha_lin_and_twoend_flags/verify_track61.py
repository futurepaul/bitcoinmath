#!/usr/bin/env python3
"""Independent finite checks for Track 61. Requires only Python's standard library."""
import ast
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path
from random import Random

P = 1009
RNG = Random(6103)


def eliminate(rows, modulus=P):
    """Return rank and signed pivot product. For square full rank, the latter is det."""
    a = [[v % modulus for v in row] for row in rows]
    r, det = 0, 1
    for j in range(len(a[0]) if a else 0):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        if r != i:
            a[r], a[i] = a[i], a[r]
            det = -det
        det = det * a[r][j] % modulus
        inv = pow(a[r][j], -1, modulus)
        for row in a[r + 1:]:
            k = row[j] * inv % modulus
            if k:
                row[j:] = [(x - k*y) % modulus for x, y in zip(row[j:], a[r][j:])]
        r += 1
    return r, det % modulus


def rank(a):
    return eliminate(a)[0]


def dot(u, v):
    return sum(x*y for x, y in zip(u, v, strict=True))


def mm(a, b):
    cols = list(zip(*b, strict=True))
    return [[dot(row, col) for col in cols] for row in a]


def jets(n, corner):
    """Differentiate each permutation term independently by deleting factors."""
    size = n*n
    a = [1]*(size-1) + [corner]
    g, h, value = [0]*size, [[0]*size for _ in a], 0
    for p in permutations(range(n)):
        cells = [i*n+j for i, j in enumerate(p)]
        value += prod(a[j] for j in cells)
        for i in cells:
            g[i] += prod(a[j] for j in cells if j != i)
            for k in cells:
                if i != k:
                    h[i][k] += prod(a[j] for j in cells if j not in (i, k))
    return value, g, h


def permanent_checks():
    bounds = []
    for n in range(2, 7):
        m = n-1
        f, g, h = jets(n, -m)
        assert f == 0 and jets(n, 1-m)[0] == factorial(m)
        cells = list(product(range(n), repeat=2))
        for a, (i, j) in enumerate(cells):
            assert g[a] == (factorial(m) if m in (i, j) else -factorial(m-1))
            for b, (k, l) in enumerate(cells):
                expected = 0
                if i != k and j != l:
                    expected = factorial(m-1) if m in (i, j, k, l) else -2*factorial(m-2)
                assert h[a][b] == expected
        diffs = [[int(i == j)-int(j == m-1) for j in range(m)] for i in range(m-1)]
        parts = []
        for u, v in product(diffs, repeat=2):
            parts.append(([u[i]*v[j] if max(i, j) < m else 0 for i, j in cells],
                          2*factorial(m-2)))
        for u in diffs:
            for order in (cells, [(j, i) for i, j in cells]):
                parts.append(([u[i]*(1+(j == m)) if i < m else 0 for i, j in order],
                              2*factorial(m)))
        parts.append(([(i == m)-(j == m) for i, j in cells], 2*m*factorial(m)))
        neg = [x for x, _ in parts]
        assert len(neg) == rank(neg) == m*m
        for x in neg:
            assert dot(g, x) == 0
        gram = mm(mm(neg, h), list(zip(*neg)))
        for i, (x, weight) in enumerate(parts):
            for j, (y, _) in enumerate(parts):
                if i == j == len(parts)-1:
                    expected = weight
                elif i < (m-1)**2 and j < (m-1)**2:
                    expected = weight*dot(x, y)
                elif (m-1)**2 <= i < len(parts)-1 and (m-1)**2 <= j < len(parts)-1:
                    expected = weight*sum(x[a]*y[a] for a in range(m*n, n*n))
                    expected += weight*sum(x[a]*y[a] for a in range(m, m*n, n))
                    expected = Fraction(expected, 4)
                else:
                    expected = 0
                assert -gram[i][j] == expected
        rows = [[int(i == r) for i, j in cells] for r in range(m)]
        rows += [[int(i == m)*((j == r)-(j == m)) for i, j in cells] for r in range(m)]
        assert rank(rows + neg) == n*n-1
        assert all(dot(x, g) == 0 for x in rows)
        assert all(not any(row) for row in mm(mm(rows, h), list(zip(*rows))))
        bounds.append(n*n-len(rows))
    print("A1  n=2..6 exact permutation jets, Gram identities, tangent bases", bounds)


def monomials(points, d, mixed=False):
    exps = [e for e in combinations_with_replacement(range(len(points[0])), d)
            if not mixed or e[0] != e[-1]]
    return [[prod(row[i] for i in e) % P for e in exps] for row in points]


def fermat_checks():
    checked = 0
    for m in range(2, 10):
        sparse = []
        for i in range(0, m-1, 2):
            for t in (1, 2):
                sparse.append([int(j == i)+t*int(j == i+1) for j in range(m)])
        if m % 2:
            sparse.append([int(j in (0, m-1)) for j in range(m)])
        assert rank(sparse) == m and rank(monomials(sparse, 2, True)) == (m+1)//2
        for _ in range(30):
            u = [[RNG.choice((0, 0, 1, 2, -1)) for _ in range(m)] for _ in range(m)]
            if rank(u) == m and all(sum(x != 0 for x in row) >= 2 for row in u):
                checked += 1
                assert m <= 2*rank(monomials(u, 2, True))
        ident = [[int(i == j) for j in range(m)] for i in range(m)]
        assert rank(ident) == m and rank(monomials(ident, 2, True)) == 0
    assert checked > 20
    for d in (3, 4, 6, 7, 8, 9):
        z = next(x for x in range(2, P) if pow(x, d, P) == 1 and
                 all(pow(x, i, P) != 1 for i in range(1, d)))
        mixed = [[1, pow(z, i, P)] for i in range(d)]
        all_points = mixed + [[1, 0], [0, 1]]
        weights = [1]*d + [-d, -d]
        assert all(dot(weights, col) % P == 0 for col in zip(*monomials(all_points, d)))
        assert any(dot(weights[:-1]+[1-d], col) % P for col in zip(*monomials(all_points, d)))
        h = [rank(monomials(mixed, s)) for s in range(d)]
        for s in range(1, d):
            assert h[s] == 2+rank(monomials(mixed, s, True)) == s+1
            assert h[s]+h[d-s] == d+2
            if s+2 < d:
                assert h[s+2] >= h[s]+2
    points = [[1, i]+[0]*6 for i in range(7)]
    points += [[0, 0]+[i**j for j in range(6)] for i in range(10)]
    assert rank(points) == 8 and rank(monomials(points, 3)) == 14 < min(17, 16)
    assert all(rank([points[i] for i in keep]) == 8 for keep in combinations(range(17), 13))
    assert rank(points[:12]) < 8
    for n in range(3, 100):
        for d in range(3, 40):
            assert n-max(1, 2*n//(d+2)) == min(n-1, (d*n+d+1)//(d+2))
    print("A2  diagonal ranks incl.", checked, "random GL cases, six root codes, [17,8,5] cube=14")


def char_at(a, t):
    r, det = eliminate([[int(i == j)*t-x for j, x in enumerate(row)]
                        for i, row in enumerate(a)])
    return det if r == len(a) else 0


def geometry_checks():
    for m in range(1, 6):
        a = [[RNG.randrange(P) for _ in range(m)] for _ in range(m)]
        b = [[i+j+1 for i in range(m)] for j in range(m)]
        h = [[int((i+m) % (2*m) == j) for j in range(2*m)] for i in range(2*m)]
        op = [x+y for x, y in zip(a, b)] + [[0]*m+list(col) for col in zip(*a)]
        assert rank(h) == 2*m and mm(h, op) == mm(list(zip(*op)), h)
        assert all(char_at(op, t) == char_at(a, t)**2 % P for t in range(2*m+1))
        op[-1][-1] += 1
        assert any(char_at(op, t) != char_at(a, t)**2 % P for t in range(2*m+1))
    assert char_at([[0, 1], [1, 0]], 0) != char_at([[0]], 0)**2
    for s in (2, 3, 4):
        # Both kernels are the first coordinate. Only one first-order minor survives.
        cells = list(product(range(s), repeat=2))
        maps = [[int((i, j) == (r, c)) for i, j in cells]
                for r, c in [(0, j) for j in range(s)]+[(i, 0) for i in range(s)]]
        assert rank(maps) == 2*s-1
        full_minor = False
        for _ in range(8):
            x = [[RNG.randrange(P) if i*j else 0 for j in range(s)] for i in range(s)]
            assert char_at(x, 0) == 0
            for i, j in cells:
                m = [row[:j]+row[j+1:] for row in x[:i]+x[i+1:]]
                if i or j:
                    assert rank(m) < s-1
                elif rank(m) == s-1:
                    full_minor = True
        assert full_minor
    print("A3/A4  square characteristic polynomials, broken hypotheses, dual-kernel minors")


def xor(items):
    value = 0
    for item in items:
        value ^= item
    return value


def basis(rows):
    """Canonical reduced binary row basis, highest bit first."""
    pivots = {}
    for x in rows:
        for bit in sorted(pivots, reverse=True):
            if x & bit:
                x ^= pivots[bit]
        if x:
            lead = 1 << (x.bit_length()-1)
            for bit, y in pivots.items():
                if y & lead:
                    pivots[bit] ^= x
            pivots[lead] = x
    return tuple(sorted(pivots.values(), reverse=True))


def member(rows, f):
    for x in rows:
        if f & (1 << (x.bit_length()-1)):
            f ^= x
    return not f


def span(rows):
    values = [0]
    for x in rows:
        values += [v ^ x for v in values]
    return values


@cache
def inputs(n):
    return [sum(1 << x for x in range(1 << n) if (x >> i) & 1) for i in range(n)]


def affine(n):
    return basis(inputs(n)+[(1 << (1 << n))-1])


@cache
def anf(f, n):
    """Subset Möbius inversion of a truth table packed in a Python integer."""
    for i, mask in enumerate(inputs(n)):
        f ^= (f << (1 << i)) & mask
    return f


@cache
def degree(f, n):
    coeffs = anf(f, n)
    return max((j.bit_count() for j in range(1 << n) if (coeffs >> j) & 1), default=0)


@cache
def high_mask(n, d):
    return sum(1 << j for j in range(1 << n) if j.bit_count() >= d)


def high_rank(rows, n, d):
    keep = high_mask(n, d)
    return len(basis(anf(x, n) & keep for x in rows))


def evaluate(n, gates, d=2):
    """Check all operand memberships before adjoining each AND output."""
    w, wild = affine(n), []
    for j, (a, b) in enumerate(gates, 1):
        if not member(w, a) or not member(w, b):
            raise ValueError("operand outside the preceding XOR span")
        g = a & b
        w = basis((*w, g))
        if any(degree(h, n) > d for h in (a, b, g)):
            wild.append(g)
        for k in range(2, n+1):
            assert high_rank(w, n, k) <= max(0, j+2-k)
    return w, len(wild), high_rank(wild, n, d+1)


def tensor_bias(f, n, d):
    """Directly average the polar form on all ordered direction tuples."""
    assert degree(f, n) <= d
    if d == 2 and n > 6:
        # Compute the radical from evaluations on coordinate vectors.
        polar = [[((f ^ (f >> a) ^ (f >> b) ^ (f >> (a ^ b))) & 1)
                  for b in (1 << j for j in range(n))] for a in (1 << i for i in range(n))]
        return Fraction(1, 1 << eliminate(polar, 2)[0])
    total = 0
    for directions in product(range(1 << n), repeat=d):
        bit = xor((f >> x) & 1 for x in span(directions))
        total += 1-2*bit
    return Fraction(total, 1 << (n*d))


def gap_check(n, gates, outputs, d, a):
    w, _, _ = evaluate(n, gates, d)
    assert all(member(w, f) for f in outputs)
    assert len(basis(outputs)) == len(outputs)
    for f in span(outputs)[1:]:
        assert degree(f, n) == d and tensor_bias(f, n, d) <= Fraction(1, 1 << a)
    r = len(outputs)
    original = r + (d-1).bit_length()-2 + (a+d-1)//d
    improved = r + d-3 + (a+d-1)//d
    assert r+d-2 <= improved and original <= improved <= len(gates)
    return original, improved


def field_product(a, b, m, poly):
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a <<= 1
        if a >> m:
            a ^= poly
    return result


def circuit_checks():
    field_bounds = []
    for m, poly in ((2, 7), (3, 11)):
        n = 2*m
        v = inputs(n)
        gates = list(product(v[:m], v[m:]))
        if m == 2:
            gates = [(v[0], v[2]), (v[1], v[3]), (v[0] ^ v[1], v[2] ^ v[3])]
        values = [field_product(x % (1 << m), x >> m, m, poly) for x in range(1 << n)]
        outputs = [sum(((y >> j) & 1) << x for x, y in enumerate(values)) for j in range(m)]
        field_bounds.append(gap_check(n, gates, outputs, 2, n)[0])
    assert field_bounds == [3, 5]
    x, y, z = inputs(3)
    assert tensor_bias(x & y & z, 3, 3) == Fraction(11, 32)
    assert gap_check(3, [(x, y), (x & y, z)], [x & y & z], 3, 1) == (2, 2)
    q0, q1, q2, q3 = inputs(4)
    q4 = q0 & q1 & q2 & q3
    assert tensor_bias(q4, 4, 4) == Fraction(197, 512)
    assert gap_check(4, [(q0, q1), (q0 & q1, q2), (q0 & q1 & q2, q3)], [q4], 4, 1) == (2, 3)
    for bad_gates in ([(x & y, z), (x, y)], [(x, x & y)]):
        try:
            evaluate(3, bad_gates)
        except ValueError:
            pass
        else:
            raise AssertionError("illegal operand passed legality")
    # A high-degree internal gate is allowed even if every output is cubic.
    v = inputs(5)
    a, b = v[0] & v[1], v[2] & v[3]
    gates = [(v[0], v[1]), (v[2], v[3]), (a, b), (a, v[4]), (b, v[4])]
    assert degree(a & b, 5) == 4
    assert gap_check(5, gates, [a & v[4], b & v[4]], 3, 1) == (3, 3)
    for d in range(2, 7):
        v = inputs(d)
        gates, w = [], v[0]
        for x in v[1:]:
            gates.append((w, x))
            w &= x
        assert degree(w, d) == d
        wires, _, _ = evaluate(d, gates)
        for k in range(2, d+1):
            assert high_rank(wires, d, k) == len(gates)+2-k
    # Several unrestricted circuits with two independent cubic outputs.
    # Select the outputs by their cubic coefficient vectors, then test all XORs.
    successes = 0
    for _ in range(60):
        n = 4
        wires = affine(n)
        gates = []
        for _ in range(6):
            a, b = RNG.sample(span(wires), 2)
            gates.append((a, b))
            wires = basis((*wires, a & b))
        assert evaluate(n, gates)[0] == wires
        candidates = [f for f in wires if degree(f, n) == 3]
        pair = next(((x, y) for x, y in combinations(candidates, 2)
                     if degree(x ^ y, n) == 3), None)
        if pair:
            assert gap_check(n, gates, pair, 3, 1)[1] <= len(gates)
            successes += 1
    assert successes >= 10
    print("B1  GF(4)/GF(8) floors", field_bounds, "cubic bias 11/32, quartic intermediate,",
          successes, "two-output tests in 60 legal DAGs")


def wild_checks():
    gaps = []
    for t in range(1, 9):
        m = 2*t
        j = [[int(x != y) for y in range(m)] for x in range(m)]
        assert all(v % 2 == (a == b) for a, row in enumerate(mm(j, j)) for b, v in enumerate(row))
        odd = [row[:-1] for row in j[:-1]]
        assert eliminate(odd, 2)[0] < m-1
        if t > 3:
            continue
        n = 2*m+2
        a, b, *v = inputs(n)
        y, z = v[:m], v[m:]
        g = a & b
        gates = [(a, b)] + [(g ^ u, w) for u, w in zip(y, z)] + [(g ^ xor(y), xor(z))]
        output = xor(u & w for u, w in gates)
        target = g ^ xor(y[i] & z[k] for i in range(m) for k in range(m) if i != k)
        assert target == output and degree(output, n) == 2
        assert all(degree(u & w, n) == 3 for u, w in gates[1:])
        broken = gates[:-1]+[(xor(y), xor(z))]
        assert degree(xor(u & w for u, w in broken), n) == 3
        w, h, rho = evaluate(n, gates)
        assert member(w, target) and (len(gates), h, rho, h-rho) == (m+2, m+1, m, 1)
        assert tensor_bias(target, n, 2) == Fraction(1, 1 << n)
        gaps.append(rho + (n+3)//4 - len(gates))
    assert gaps == [0, 1, 2]
    print("N61.B1  J-I involutions t=1..8, truth tables t=1..3, excess over witness circuit size", gaps)


def reachable_checks():
    # Exhaust every affine XOR choice at both gates on four inputs.
    start = affine(4)
    levels = [{start}]
    for _ in range(2):
        nxt = set()
        for w in levels[-1]:
            for u, v in combinations(span(w), 2):
                nxt.add(basis((*w, u & v)))
        levels.append(nxt)
    assert levels[0] < levels[1] < levels[2]
    assert [len(level) for level in levels] == [1, 36, 2521]
    all_bits = (1 << 16)-1
    p, q = 0, 1
    mask = all_bits ^ (1 << p) ^ (1 << q)
    assert degree(mask, 4) == 3
    assert not any(member(w, mask) for w in levels[1])
    assert any(member(w, mask) for w in levels[2])
    even_f = (1 << 2) ^ (1 << 3)
    state = even_f ^ (1 << p)
    assert degree(state, 4) == 4
    assert high_rank([mask, state], 4, 3) == 2
    assert not any(member(w, state) for w in levels[2])
    # Removing the parity guard genuinely changes reachability at k=1.
    odd_state = all_bits ^ inputs(4)[0]
    odd_f = odd_state ^ (1 << p)
    assert odd_f.bit_count() % 2 and not (odd_f & 3)
    assert odd_state & mask == odd_f
    assert any(member(w, odd_state) and member(w, mask) for w in levels[2])
    assert all(high_rank(w, 4, 3) <= 1 and high_rank(w, 4, 4) == 0 for w in levels[2])
    print("B2  exact four-bit reachable space counts", [len(s) for s in levels],
          "even excluded, odd control reachable")


def main():
    if not __debug__:
        raise RuntimeError("enable assertions for verification")
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    defined = {f.name for f in tree.body if isinstance(f, ast.FunctionDef)}
    called = {c.func.id for c in ast.walk(tree) if isinstance(c, ast.Call)
              and isinstance(c.func, ast.Name)}
    assert not defined-called, sorted(defined-called)
    permanent_checks()
    fermat_checks()
    geometry_checks()
    circuit_checks()
    wild_checks()
    reachable_checks()
    print("PASS  exact finite checks,", len(defined), "top-level functions, zero unused")


if __name__ == "__main__":
    main()
