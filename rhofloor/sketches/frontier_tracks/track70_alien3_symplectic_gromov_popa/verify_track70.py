"""Exact, independent Track 70 checks. Run with taskset -c 4 python3 -B -W error."""

import argparse
import ast
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import random


def check(ok, what):
    if not ok:
        raise AssertionError(what)


def parity(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2 * x


def walsh(bits):
    row = [sign(b) for b in bits]
    width = 1
    while width < len(row):
        for j in range(len(row)):
            if not (j & width):
                k = j | width
                row[j], row[k] = row[j] + row[k], row[j] - row[k]
        width *= 2
    return row


def omega(p, q):
    return parity((p[0] & q[1]) ^ (p[1] & q[0]))


def plus(p, q):
    return p[0] ^ q[0], p[1] ^ q[1]


def spectrum(f):
    n = len(f)
    return {(a, b): w*w for a in range(n)
            for b, w in enumerate(walsh([f[x] ^ f[x ^ a] for x in range(n)]))}


def capacity(f, raw=False, full=False):
    """Squared entries have denominator N^2. The sorted search has no cutoff."""
    n = len(f)
    m = spectrum(f)
    stab = {p for p in m if m[p] == n*n}
    check(sum(m.values()) == n**3, 'Parseval')
    check(all(not parity(a & b) for (a, b) in m if m[a, b]), 'Arf support')
    if raw:
        stab = {(0, 0)}
    if len(stab) == n:
        return Q(0)
    order = sorted((p for p in m if m[p] and p not in stab), key=m.get, reverse=True)
    best = 0
    for i, p in enumerate(order):
        if 2*m[p] <= best:
            break
        for j in range(i+1, len(order)):
            q = order[j]
            if m[p] + m[q] <= best:
                break
            if omega(p, q):
                best = m[p] + m[q]
                break
    if full:
        check(all(plus(p, q) in stab and not omega(p, q)
                  for p in stab for q in stab), 'isotropic subgroup')
        perp = [p for p in m if all(not omega(p, s) for s in stab)]
        check(all(m[plus(p, s)] == m[p] for p in perp for s in stab), 'coset mass')
        reps = sorted({min(plus(p, s) for s in stab) for p in perp} - {(0, 0)})
        direct = max((m[p] + m[q] + m[plus(p, q)] for p, q in combinations(reps, 2)
                      if omega(p, q)), default=0)
        if raw:
            return Q(n*n-direct, n*n)
        check(direct == best, 'quotient versus supported-pair search')
        check(all(sum(sign(omega(p, q))*m[q] for q in m) == n*m[p] for p in m),
              'symplectic self-duality')
        check(all(not omega(p, q) or not m[plus(p, q)]
                  for p in order for q in order), 'triangle')
    check(0 <= best <= n*n and (raw or best >= 4*n), 'single-cylinder ceiling')
    return Q(n*n - best, n*n)


def tensor(f, g):
    return [x ^ y for y in g for x in f]


def moment(f):
    return Q(sum(w*w for w in spectrum(f).values()), len(f)**5)


def gram_purity(rows):
    n = len(rows) * len(rows[0])
    return Q(sum(sum(a*b for a, b in zip(x, y))**2 for x in rows for y in rows), n*n)


def popa_test(f, mutant):
    n = len(f)
    table = spectrum(f)
    for cut in range(n):
        left = [x for x in range(n) if (x & cut) == x]
        right = [x for x in range(n) if not (x & cut)]
        k, l = len(left), len(right)
        rows = [[sign(f[x ^ z]) for z in right] for x in left]
        purity = gram_purity(rows)
        check(purity == gram_purity(list(zip(*rows))) and purity >= Q(1, min(k, l)),
              'complementary purity bound')
        pauli = Q(sum(table[a, b] for a in left for b in left), k*n*n)
        # Trace out the bath in each actual signed permutation matrix.
        hs = 0
        for a in range(n):
            for x in left:
                for y in left:
                    entry = sum(sign(f[x ^ z] ^ f[y ^ z]) for z in right
                                if x ^ z ^ a == y ^ z)
                    hs += entry**2
        energy = Q(hs, n*k*l*l)
        check((1 if mutant else l)*energy == purity == pauli, 'Popa normalization')


def four_bits():
    """All truth tables for the cubic bias and all 32 cosets modulo quadratics."""
    count, smallest = 0, 256
    for mask in range(65536):
        if parity(mask):
            continue
        if not any(parity(mask & h) for h in (0x5555, 0x3333, 0x0f0f, 0x00ff)):
            continue
        count += 1
        smallest = min(smallest, max(w*w for w in walsh([(mask >> x) & 1 for x in range(16)])))
    check((count, smallest) == (30720, 64), 'four-bit cubic Walsh bound')
    monomials = (7, 11, 13, 14, 15)
    for code in range(32):
        f = [sum((x & m) == m for j, m in enumerate(monomials) if code >> j & 1) % 2
             for x in range(16)]
        c = capacity(f, full=True)
        check(c <= Q(1, 2) and (c == 0) == (code == 0), 'four-bit wall')
    print(f'4 bits: 65536 tables, {count} cubic, minimum peak Walsh square {Q(smallest, 256)}')
    print('4 bits: 32 quadratic cosets, quotient / self-duality / triangle / wall OK')


def inversion(n):
    size = 1 << n
    poly = {6: 0b1000011, 7: 0b10000011}[n]
    result = [0]
    for x in range(1, size):
        v = 1
        while True:
            p, q, r = x, v, 0
            while q:
                if q & 1:
                    r ^= p
                p <<= 1
                if p & size:
                    p ^= poly
                q >>= 1
            if r == 1:
                result.append(v & 1)
                break
            v = r
    return result


def dag(n, pairs, mask):
    wires = [[1] * (1 << n)] + [[(x >> i) & 1 for x in range(1 << n)] for i in range(n)]
    for masks in pairs:
        operands = [[sum(row[j] for j in range(len(row)) if mask >> j & 1) & 1
                     for row in zip(*wires)] for mask in masks]
        wires.append([a & b for a, b in zip(*operands)])
    return [sum(row[j] for j in range(len(row)) if mask >> j & 1) & 1 for row in zip(*wires)]


def circuit_tests():
    rng = random.Random(703)
    cases = 0
    maximum = Q(0)
    for n in (5, 6, 7):
        for gates in (1, 2, 3):
            for _ in range(32):
                pairs = [(rng.randrange(2, 1 << j), rng.randrange(2, 1 << j))
                         for j in range(n+1, n+1+gates)]
                mask = rng.randrange(1 << (n+gates), 1 << (n+gates+1))
                c = capacity(dag(n, pairs, mask))
                maximum = max(maximum, c)
                cases += 1
    check(maximum <= Q(1, 2), 'fan-out wall')
    print(f'Fan-out: {cases} DAGs on 5/6/7 inputs, MC <= 3, maximum {maximum}')
    pairs = [(56, 87), (209, 3), (29, 26), (701, 861)]
    witness = dag(6, pairs, 1447)
    check(sum(b << j for j, b in enumerate(witness)) == 0x911cd599466e874c, 'DAG masks')
    check(capacity(witness) == Q(35, 64), 'four-gate witness')
    print('Four ANDs on 6 inputs: truth mask 0x911cd599466e874c, capacity 35/64')


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            key = row.bit_length()
            if key not in pivots:
                pivots[key] = row
                break
            row ^= pivots[key]
    return len(pivots)


def components(f, directions):
    blocks = list(range(len(f)))
    for i in range(len(f).bit_length()-1):
        if not (directions >> i & 1):
            continue
        for x in range(len(f)):
            y = x ^ (1 << i)
            if f[x] == f[y] and blocks[x] != blocks[y]:
                u, v = sorted((blocks[x], blocks[y]))
                blocks = [u if b == v else b for b in blocks]
    return blocks


def homology(f, linear):
    n = len(f).bit_length()-1
    comp = [components(f, s) for s in range(len(f))]
    if linear:
        check(all(comp[s] == comp[s | 1] for s in range(len(f))), 'linear merge')
    basis = {(s, x): i for i, (s, x) in enumerate(
        (s, x) for s in range(len(f)) for x in sorted(set(comp[s])))}
    columns = []
    for s, x in basis:
        targets = [s | (1 << i) for i in range(n) if not (s >> i & 1)]
        columns.append(sum(1 << basis[t, comp[t][x]] for t in targets))
    for row in columns:
        square = 0
        while row:
            low = row & -row
            square ^= columns[low.bit_length()-1]
            row ^= low
        check(square == 0, 'd squared')
    return len(columns) - 2*rank(columns)


def affine_flats():
    spaces = {frozenset([0])}
    for x in range(1, 16):
        spaces |= {s.union(y ^ x for y in s) for s in spaces}
    return {frozenset(y ^ x for y in s) for s in spaces for x in range(16)}


def flat_family(f, spaces):
    # In four dimensions nonzero third differences are detected on 3-flats.
    obstructions = [s for s in spaces if len(s) == 8 and sum(f[x] for x in s) % 2]
    return {s for s in spaces if not any(t <= s for t in obstructions)}


def topology_tests():
    spaces = affine_flats()
    transform = [(x ^ (2 if x & 1 else 0)) ^ 5 for x in range(16)]
    for mask in (0x8000, 0x8080, 0x6983, 0x0042):
        f = [(mask >> x) & 1 for x in range(16)]
        twisted = [f[transform[x]] ^ ((x & 3) == 3) ^ parity(x & 7) for x in range(16)]
        image = {frozenset(transform[x] for x in s) for s in flat_family(twisted, spaces)}
        check(image == flat_family(f, spaces), 'Clifford flats')
    check(flat_family([int(x & 3 == 3) for x in range(16)], spaces) == spaces, 'cone')
    for mask in range(256):
        f = [((mask >> (x >> 1)) ^ x) & 1 for x in range(16)]
        check(homology(f, True) == 0, 'linear variable homology')
    print(f'Topology: {len(spaces)} affine flats, AGL + quadratics OK, 256 contractions OK')


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(r, c)) for c in cols] for r in a]


def floquet_tests(mutant):
    count = involutions = 0
    edges = list(combinations(range(4), 2))
    for graph in range(64):
        active = [(i, j) for k, (i, j) in enumerate(edges) if graph >> k & 1]
        rows = [sum(1 << (i ^ j ^ k) for i, j in active if k in (i, j)) for k in range(4)]
        if rank(rows) < 4:
            continue
        involutive = all(parity(r & s) == (i == j) for i, r in enumerate(rows)
                         for j, s in enumerate(rows))
        for linear in range(16):
            f = [(sum((x >> i) & (x >> j) & 1 for i, j in active) + parity(linear & x)) & 1
                 for x in range(16)]
            w = walsh(f)
            check(all(abs(v) == 4 for v in w), 'bent Walsh amplitudes')
            # T = 4 U. Check the entire cube, with no tolerance or sign ambiguity.
            t = [[sign(f[x])*w[x ^ y]//4 for y in range(16)] for x in range(16)]
            cube = multiply(multiply(t, t), t)
            identity = [[64*int(x == y) for y in range(16)] for x in range(16)]
            if involutive or mutant:
                check(cube == identity, 'involutive polar hypothesis')
            else:
                check(any(cube[x][y] for x in range(16) for y in range(16) if x != y),
                      'non-involutive cube should be non-scalar')
            if active == [(0, 1), (1, 2), (2, 3)] and linear == 0:
                check(any(cube[x][y] for x in range(16) for y in range(16) if x != y),
                      'path must violate both signs')
                witness = max(abs(cube[x][y]) for x in range(16) for y in range(16) if x != y)
            involutions += int(involutive)
            count += 1
    print(f'Floquet: {count} bent quadratics modulo constants, {involutions} involutive cases OK')
    print(f'Path x0*x1 + x1*x2 + x2*x3: largest off-diagonal |U^3| = {Q(witness, 64)}')


def reachability():
    tree = ast.parse(Path(__file__).read_text(encoding='utf-8'))
    defs = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    todo = ['main']
    seen = set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        todo.extend(node.func.id for node in ast.walk(defs[name]) if isinstance(node, ast.Call)
                    and isinstance(node.func, ast.Name) and node.func.id in defs)
    check(seen == set(defs), 'unreachable helpers')
    print(f'AST: {len(defs)} top-level functions, 0 unreachable')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--mutate', choices=('popa', 'raw', 'product', 'bent'))
    mutation = parser.parse_args().mutate
    ccz = [0]*7 + [1]
    and4 = [0]*15 + [1]
    quad = [0, 0, 0, 1]
    popa_test(and4, mutation == 'popa')
    popa_test(ccz, False)
    print('Popa: all 24 cuts of CCZ and AND4, two Gram matrices / shifts / Paulis OK')
    c, d = capacity(ccz, full=True), capacity(and4, full=True)
    check((c, d) == (Q(1, 2), Q(3, 8)), 'sharp example')
    check(capacity(tensor(ccz, [0, 0]), raw=mutation == 'raw', full=True) == c, 'dummy wire')
    expected = min(c, capacity(quad)) if mutation == 'product' else c
    check(capacity(tensor(ccz, quad)) == expected, 'quadratic factor')
    for g in (ccz, and4):
        check(capacity(tensor(ccz, g)) == min(c, capacity(g)), 'minimum law')
        check(moment(tensor(ccz, g)) == moment(ccz)*moment(g), 'moment law')
    print(f'Products: CCZ {c}, AND4 {d}, minimum, moment, quadratic factor and dummy OK')
    if mutation == 'bent':
        floquet_tests(True)
        return
    four_bits()
    g = inversion(6)
    value = capacity(g)
    for f in ([v ^ parity(i & 41) for i, v in enumerate(g)],
              [g[x ^ (16 if x & 1 else 0) ^ 7] for x in range(64)],
              [v ^ int(i & 3 == 3) ^ int(i & 12 == 12) for i, v in enumerate(g)], g+g):
        check(capacity(f) == value, 'affine, shear and stabilization')
    high = capacity(inversion(7))
    check((value, high) == (Q(39, 64), Q(103, 128)), 'inversion benchmarks')
    print(f'Inversion LSB: n=6 {value}, n=7 {high}, invariance OK')
    circuit_tests()
    topology_tests()
    floquet_tests(False)
    reachability()
    print('PASS')


if __name__ == '__main__':
    main()
