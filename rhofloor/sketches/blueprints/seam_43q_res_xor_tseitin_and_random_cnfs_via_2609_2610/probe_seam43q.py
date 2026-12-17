#!/usr/bin/env python3
"""Exact finite audits for Seam 43Q. Run with Python 3, with or without -O."""

from itertools import combinations, permutations, product
from math import comb, factorial, isqrt


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def cube(n):
    return (1 << (1 << n)) - 1


def parity(mask, x):
    return (mask & x).bit_count() & 1


def test_bit(n, mask, value):
    return sum(1 << x for x in range(1 << n) if parity(mask, x) == value)


def sheet(n, clause):
    points = cube(n)
    for mask, rhs in clause:
        points &= test_bit(n, mask, rhs ^ 1)
    return points


def subset(a, b):
    return not (a & ~b)


def codim(n, flat):
    size = flat.bit_count()
    check(size > 0 and not size & (size - 1), "nonempty flat size")
    return n + 1 - size.bit_length()


def insert(basis, v):
    while v:
        p = v.bit_length() - 1
        if p not in basis:
            basis[p] = v
            return True
        v ^= basis[p]
    return False


def eval_rank(n, k, points):
    basis = {}
    for m in range(1 << n):
        if m.bit_count() <= k:
            insert(basis, sum(1 << x for x in indices(points) if x & m == m))
    return len(basis)


def affine_game():
    n = 3
    whole = cube(n)
    half = [test_bit(n, m, b) for m in range(1, 1 << n) for b in range(2)]
    flats = {whole}
    for h in half:
        flats.update([p & h for p in flats])
    check(len(flats) == 52 and 0 in flats, "flat lattice AG(3,2)")
    nonempty = sorted(flats - {0})
    ranks = {p: codim(n, p) for p in nonempty}
    for p in nonempty:
        for k in range(n + 1):
            check(eval_rank(n, k, p) == sum(comb(n - ranks[p], j) for j in range(k + 1)),
                  "affine Hilbert function")
    essential = 0
    crossings = set()
    for w, a, b in product(nonempty, repeat=3):
        if not subset(w, a | b) or subset(w, a) or subset(w, b):
            continue
        essential += 1
        check(not w & a & b and (w & a).bit_count() * 2 == w.bit_count(), "half partition")
        check(any(w & h == w & a and w & ~h == w & b for h in half), "separator")
        for parent in (a, b):
            check(ranks[parent] <= ranks[w] + 1, "game loses at most one rank")
            if ranks[parent] > ranks[w]:
                check(subset(parent, w), "crossing is the whole half")
                crossings.add(ranks[parent])
    check(crossings == {1, 2, 3}, "sharp rank losses")
    # From all point leaves, saturate by arbitrary binary sound steps and forgetting.
    won = {p for p in nonempty if ranks[p] == n}
    for _ in range(n):
        old = sorted(won)
        won.update(w for w in nonempty if any(subset(w, a | b) for a, b in product(old, repeat=2)))
    check(won == set(nonempty), "affine game saturation")
    # The exact crossing lemma can fail for a redundant premise or three useful parents.
    check(subset(whole, whole | 1) and ranks[1] == 3, "redundant premise")
    parts = [test_bit(n, 1, 0)] + [test_bit(n, 1, 1) & test_bit(n, 2, i) for i in range(2)]
    check(sum(parts) == whole and list(map(ranks.get, parts)) == [1, 2, 2],
          "three-way crossing")
    print("affine game:", len(nonempty), "nonempty flats,", essential, "essential ordered steps")


def linear_proofs():
    # Signed constraints of an inconsistent triangle over F2, each from local CNF.
    n = 3
    masks = (3, 6, 5)
    charges = (1, 0, 0)
    lines = []
    for mask, charge in zip(masks, charges):
        leaves = []
        for a in range(1 << n):
            if a & ~mask or parity(mask, a) == charge:
                continue
            leaves.append(tuple((1 << j, 1 ^ ((a >> j) & 1)) for j in indices(mask)))
        u = ((mask, charge),)
        check(len(leaves) == 2 and sheet(n, u) == sheet(n, leaves[0]) | sheet(n, leaves[1]),
              "local semantic derivation")
        lines.append(u)
    current = lines[0]
    for other in lines[1:]:
        combined = ((current[0][0] ^ other[0][0], current[0][1] ^ other[0][1]),)
        check(subset(sheet(n, combined), sheet(n, current) | sheet(n, other)), "linear combination")
        current = combined
    check(current == ((0, 1),) and sheet(n, current) == sheet(n, ()), "delete false constant")
    # Enumerate the syntactic linear-combination rule with disjuncts in both contexts.
    steps = 0
    for p in (2, 3):
        for a, b, alpha, beta, side_a, side_b in product(range(p), range(p), range(p),
                                                       range(p), range(2), range(2)):
            if (side_a or a == 0) and (side_b or b == 0):
                check(side_a or side_b or (alpha * a + beta * b) % p == 0, "syntactic step")
                steps += 1
    for edges in product(range(3), repeat=3):
        errors = [(edges[i] - edges[i - 1] - charges[i]) % 3 for i in range(3)]
        check(sum(errors) % 3 == 2, "mod-3 Gaussian elimination")
    check(sheet(1, ((1, 0),)) | sheet(1, ((1, 1),)) == cube(1), "Boolean pair")
    check(set(range(4)) - {0, 1} == {2, 3}, "extension-field pair misses two points")
    # Complementary resolution for every pair of one-literal contexts.
    literals = list(product(range(8), range(2)))
    for a, b, pivot in product(literals, literals, range(8)):
        check(subset(sheet(3, (a, b)), sheet(3, (a, (pivot, 0))) | sheet(3, (b, (pivot, 1)))),
              "complementary-parity resolution")
    print("linear proofs:", steps, "true syntactic premises, triangle DAG and parity resolution")


# Truth tables and algebraic normal form (ANF) use bit i for assignment / monomial i.
def mobius(n, table):
    for j in range(n):
        lo = test_bit(n, 1 << j, 0)
        table ^= (table & lo) << (1 << j)
    return table


def degree(poly):
    return max((i.bit_count() for i in indices(poly)), default=-1)


def mul(a, b):
    out = 0
    for i in indices(a):
        for j in indices(b):
            out ^= 1 << (i | j)
    return out


class PC:
    """Saturate the displayed-degree PC space by graded echelon elimination."""

    def __init__(self, n, d, axioms):
        self.basis = {}
        for a in axioms:
            check(degree(a) <= d, "input degree")
            self.add(a)
        while True:
            old = list(self.basis.values())
            for a in old:
                if degree(a) < d:
                    for i in range(n):
                        self.add(mul(a, 1 << (1 << i)))
            if len(old) == len(self.basis):
                break

    @staticmethod
    def lead(a):
        return max(indices(a), key=lambda i: (i.bit_count(), i))

    def reduce(self, a):
        while a:
            k = self.lead(a)
            if k not in self.basis:
                break
            a ^= self.basis[k]
        return a

    def add(self, a):
        r = self.reduce(a)
        if r:
            self.basis[self.lead(r)] = r

    def dim_through(self, k):
        return sum(i.bit_count() <= k for i in self.basis)


def crossing_dag():
    # Choose one signed clause per distinct triple. Greedy signs cover the cube.
    n = 8
    uncovered = cube(n)
    leaves = []
    for triple in combinations(range(n), 3):
        xs = []
        for signs in product(range(2), repeat=3):
            clause = tuple((1 << j, b) for j, b in zip(triple, signs))
            xs.append(sheet(n, clause))
        p = max(xs, key=lambda x: (x & uncovered).bit_count())
        leaves.append(p)
        uncovered &= ~p
        if not uncovered:
            break
    check(not uncovered, "deterministic UNSAT example")
    pc = PC(n, 3, [mobius(n, p) for p in leaves])
    check(len(pc.basis) == len(leaves) and pc.dim_through(2) == 0, "distinct leading triples")
    check(pc.reduce(1) == 1, "PC degree three survives")
    # Weaken to each singleton, then resolve on successive coordinates, recording crossings.
    layer = [1 << x for x in range(1 << n)]
    check(all(any(subset(p, a) for a in leaves) for p in layer), "weakening to leaves")
    for t in range(n, 0, -1):
        nxt = []
        boundary = 0
        for i in range(0, len(layer), 2):
            a, b = layer[i:i + 2]
            w = a | b
            check(a & b == 0 and codim(n, a) == codim(n, b) == t and codim(n, w) == t - 1,
                  "resolution crossing")
            check((w & test_bit(n, 1 << (n - t), 0)) == a, "literal pivot")
            nxt.append(w)
            boundary |= a | b
        for k in range(4):
            if k + max(3, 3 * (t - 1)) <= 3:
                h = sum(comb(n, j) for j in range(k + 1)) - pc.dim_through(k)
                check(eval_rank(n, k, boundary) >= h, "crossing Hilbert inequality")
        layer = nxt
    check(layer == [cube(n)], "DAG contradiction")
    print("crossing DAG:", len(leaves), "distinct triples, PC3 rank", len(pc.basis))


def gate_audit():
    n = 5
    all_bits = cube(n)
    x = [test_bit(n, 1 << i, 1) for i in range(n)]
    pc = PC(n, 4, [mobius(n, x[0]), mobius(n, x[1] & x[2])])
    check(pc.reduce(mobius(n, x[0])) == 0 and pc.reduce(1) == 1,
          "nonzero weight can be a consequence")
    outcomes = [0, 0]
    trials = 0
    for mask, bit in product(range(1 << n), range(2)):
        f0 = test_bit(n, mask, bit)
        if not pc.reduce(mobius(n, f0)):
            continue
        for first in ([x[0]], [x[1], x[2] ^ x[4]], [], x):
            f = f0
            certificates = []
            y = 0
            for i in range(2):
                tests = first if i == 0 else [x[0] ^ y, x[3] ^ x[4] ^ y]
                g = next((g for g in tests if pc.reduce(mobius(n, f & g))), None)
                y = all_bits if g is not None else 0
                if g is not None:
                    f &= g
                outcomes[int(g is not None)] += 1
                long_false = y
                for h in tests:
                    long_false &= ~h
                    certificates.append(h & ~y)
                certificates.append(long_false)
                check(subset(f, f0) and degree(mobius(n, f)) <= i + 2, "gate cost")
                check(pc.reduce(mobius(n, f)) != 0, "gate survival")
                for bad in certificates:
                    check(pc.reduce(mobius(n, f & bad)) == 0, "weighted gate axiom")
            trials += 1
    check(min(outcomes) > 0, "both branches required")
    check(degree(mobius(n, all_bits ^ 1)) == n, "OR degree")
    # Cancellation of different high-rank terms to a single common low-rank indicator.
    cells = [sum(1 << z for z in range(1 << n) if z & 15 == a << 1) for a in range(8)]
    acc = 0
    for p in cells:
        check(codim(n, p) == 4, "rank-four cell")
        acc ^= p
    check(acc == test_bit(n, 1, 0) and codim(n, acc) == 1, "parallel family cancellation")
    check(all((p ^ p) == 0 for p in cells), "duplicate cancellation")
    check(eval_rank(n, 2, acc) == 11, "shared cover capacity")
    proj = {z & 15 for z in indices(test_bit(n, 16, 0))}
    check(len(proj) == 16, "projection can lose rank")
    # All semantic inferences on two variables and all common Boolean supports.
    full = cube(2)
    for a, b, c in product(range(16), repeat=3):
        if not subset(c, a | b):
            continue
        for weight in range(16):
            pa, pb, pc_ = [p ^ (full ^ weight) for p in (a, b, c)]
            check(weight & pc_ == ((weight & pa & pc_) ^ (weight & pb & pc_ & ~pa)),
                  "exact semantic replay")
    check(not subset(full, 0 | 0), "replacing both complementary parents by zero fails")
    print("weighted gates:", trials, "chains, branch counts", outcomes, "and semantic replay")


# F4 entries have binary coefficients on 1,w with w^2 = w + 1.
POW = (1, 2, 3)


def f4mul(a, b):
    ab = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return ab ^ (7 if ab & 4 else 0)


def dot3(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def ternary(a, b, sign=1):
    return tuple((x + sign * y) % 3 for x, y in zip(a, b))


def weight3(u):
    return len(u) - u.count(0)


def sparse_words(n, limit):
    for k in range(limit + 1):
        for support in combinations(range(n), k):
            for z in product((1, 2), repeat=k):
                v = [0] * n
                for j, a in zip(support, z):
                    v[j] = a
                yield tuple(v)


def character_audit():
    for i, j in product(range(3), repeat=2):
        check(f4mul(POW[i], POW[j]) == POW[(i + j) % 3], "third roots")
    # K6 plus one vertex of degree three. Check local normalization directly
    # instead of assuming the asymptotic expansion bound at this finite size.
    edges = [(6, i) for i in range(3)] + list(combinations(range(6), 2))
    m = len(edges)
    charge = (0,) * 6 + (1,)
    d = 3
    diffs = {}
    for tail in product(range(3), repeat=6):
        s = (0,) + tail
        g = tuple((s[i] - s[j]) % 3 for i, j in edges)
        if weight3(g) > 2 * d:
            continue
        mode = max(range(3), key=s.count)
        check(s.count(mode) >= 6, "small gradients have singleton potentials here")
        norm = tuple((x - mode) % 3 for x in s)
        check(g not in diffs, "unique gradient modulo constants")
        diffs[g] = dot3(norm, charge)
    words = set(sparse_words(m, d))
    image = {}
    for u in sorted(words):
        if u in image:
            continue
        for g, phase in diffs.items():
            v = ternary(u, g)
            if v in words:
                check(v not in image, "quotient classes disjoint")
                image[v] = (u, phase)
    check(len(image) == len(words), "total quotient")
    shifted = 0
    shifts = list(sparse_words(m, 1))
    for u in words:
        key, phase = image[u]
        if key == u or max(weight3(key), weight3(u)) >= d:
            continue
        for z in shifts:
            ka, pa = image[ternary(u, z)]
            kb, pb = image[ternary(key, z)]
            check(ka == kb and (pa - pb) % 3 == phase, "translation of pair relation")
            shifted += 1
    check(shifted > 0, "nonvacuous multiplication test")
    # All star point indicators. 3^3 = 1 as a scalar in characteristic two.
    for values in product(range(3), repeat=3):
        reduced = {}
        for freq in product(range(3), repeat=3):
            key, phase = image[freq + (0,) * (m - 3)]
            c = POW[-dot3(values, freq) % 3]
            reduced[key] = reduced.get(key, 0) ^ f4mul(c, POW[phase])
        check(any(reduced.values()) == (sum(values) % 3 == charge[6]), "star quotient")
    products = [image[(0, 0, 0) + u][0] for u in sparse_words(m - 3, 2)]
    check(len(set(products)) == len(products), "independent restricted frequencies")
    # A size-two cut identifies two signed single-edge frequencies on a triangle.
    grad = (1, 2, 0)
    check(ternary((1, 0, 0), (0, 1, 0), -1) == grad, "two-edge cut collision")
    # Compression of one-hot input and affine extensions of the two characters.
    for a, b in product(range(2), repeat=2):
        bits = (1 ^ a ^ b, a, b)
        check((sum(bits) == 1) == (a * b == 0), "one-hot compression")
        if not a * b:
            for i in (1, 2):
                val = 1 ^ ((POW[i] ^ 1) * a) ^ ((POW[2 * i % 3] ^ 1) * b)
                check(val == POW[i * (a + 2 * b) % 3], "affine edge character")
    print("mod-3 quotient:", len(words), "frequencies,", shifted, "translations, 27 star tuples")


def matching_audit():
    # Four clauses on a loose path. For D=3,s=3 every three-clause set
    # has at least seven neighbors. The closures can be nonempty.
    n, d = 9, 3
    supports = [7 << (2 * j) for j in range(4)]
    clauses = [tuple((1 << i, (i + j) & 1) for i in indices(m)) for j, m in enumerate(supports)]
    bad = [sheet(n, c) for c in clauses]
    vars_of, models = {}, {}
    for a in range(16):
        pool, good = 0, cube(n)
        for j in indices(a):
            pool |= supports[j]
            good &= ~bad[j]
        check(pool.bit_count() * 2 >= 3 * a.bit_count(), "small-set expansion")
        vars_of[a], models[a] = pool, good
    mon = sorted((m for m in range(1 << n) if m.bit_count() <= d),
                 key=lambda m: (m.bit_count(), m))
    closures, fixed = {}, set()
    for t in mon:
        deficit = {a: a.bit_count() - (vars_of[a] & ~t).bit_count() for a in range(16)}
        best = max(deficit.values())
        union = 0
        for a in deficit:
            if deficit[a] == best:
                union |= a
        check(union.bit_count() < 3 and deficit[union] == best, "largest closure")
        closures[t] = union
        if best == 0:
            fixed.add(t)
    check(len(set(closures.values())) > 1, "nontrivial closures")
    for t, u in product(mon, repeat=2):
        if subset(u, t | vars_of[closures[t]]):
            check(subset(closures[u], closures[t]), "closure absorption")
    # Reduce using the evaluation matrix on all satisfying assignments of the
    # appropriate local subsystem. A dependence gives the canonical remainder.
    tables = {m: sum(1 << x for x in range(1 << n) if x & m == m) for m in mon}
    red = {}
    for a in set(closures.values()):
        pivots = {}
        for m in mon:
            v, rep = models[a] & tables[m], 0
            while v:
                p = v.bit_length() - 1
                if p not in pivots:
                    pivots[p] = (v, rep ^ (1 << m))
                    rep = 1 << m
                    break
                u, q = pivots[p]
                v ^= u
                rep ^= q
            if closures[m] == a:
                red[m] = rep

    def apply(poly):
        ans = 0
        for m in indices(poly):
            ans ^= red[m]
        return ans

    for p in bad:
        check(apply(mobius(n, p)) == 0, "matching reduction kills clause")
    for m in fixed:
        check(red[m] == 1 << m, "protected variable set")
    for m in mon:
        if m.bit_count() < d:
            for i in range(n):
                check(apply(mul(red[m], 1 << (1 << i))) == red[m | (1 << i)],
                      "local reduction commutes after reduction")
    print("matching reduction:", len(mon), "monomials,", len(fixed), "protected")


def trit_sum(seq):
    total = 0
    for x in seq:
        total = (total + x) % 3
    return total


def compare_orders(a, b, values, limit):
    check(sorted(a) == sorted(b), "same labelled entries")
    size = len(a)
    if size <= limit:
        left = trit_sum(values[i] for i in a)
        right = trit_sum(values[i] for i in b)
        check(left == right, "permutation leaf")
        return left
    r = min(limit, 1 + isqrt(size - 1))
    rows, cols = [[seq[i * size // r:(i + 1) * size // r] for i in range(r)] for seq in (a, b)]
    cells = [[sorted(set(row) & set(col)) for col in cols] for row in rows]
    z = [[trit_sum(values[h] for h in cell) for cell in line] for line in cells]
    parts = [0] * r
    running = 0
    for i, row in enumerate(rows):
        row_total = compare_orders(row, [h for cell in cells[i] for h in cell], values, limit)
        check(row_total == trit_sum(z[i]), "grouped row")
        running = (running + row_total) % 3
        parts = [(c + x) % 3 for c, x in zip(parts, z[i])]
        check(trit_sum(parts) == running, "grid frontier")
    for j, col in enumerate(cols):
        col_total = compare_orders(col, [h for line in cells for h in line[j]], values, limit)
        check(col_total == parts[j], "grouped column")
    check(running == trit_sum(values[i] for i in b), "permutation conclusion")
    return running


def upper_bound_audit():
    count = 0
    a = list(range(5))
    for vals in product(range(3), repeat=5):
        for b in permutations(a):
            compare_orders(a, b, vals, 2)
            count += 1
    for bits in product(range(3), repeat=9):
        columns = [0] * 3
        u = 0
        for i in range(3):
            row = bits[3 * i:3 * i + 3]
            columns = [(x + y) % 3 for x, y in zip(columns, row)]
            u = (u + trit_sum(row)) % 3
            check(trit_sum(columns) == u, "three-column update")
    print("extension upper bound:", count, "permuted lists and", 3 ** 9, "trit grids")


def count_audit():
    # Exhaust every symmetric conflict relation on five factors, diagonal included.
    n = 5
    pairs = list(combinations(range(n), 2))
    for pattern in range(1 << len(pairs)):
        edges = [(1 << pairs[j][0]) | (1 << pairs[j][1]) for j in indices(pattern)]
        ordered_conflicts = n + 2 * len(edges)
        ordered = [0] * (n + 2)
        for v in range(1 << n):
            if all(v & edge != edge for edge in edges):
                i = v.bit_count()
                ordered[i] += factorial(i)
        for i in range(1, n + 1):
            check(ordered[i + 1] >= n * ordered[i] - i * ordered_conflicts * ordered[i - 1],
                  "ordered compatible tuples")
    # One highly nonuniform relation: the star plus the diagonal.
    n = 4096
    c = 3
    for gap in range(8 * c, n // 16 + 1):
        k = gap // (4 * c)
        exact = comb(n - 1, k)
        lower = (n - 2 * c * k) ** k
        denom = sum(comb(n - gap, j) for j in range(k + 1))
        check(exact * factorial(k) >= lower, "sparse star packing")
        check(denom * factorial(k) <= 2 * (n - gap) ** k, "restriction capacity")
        check(2 * exact * (2 * (n - gap)) ** k >= denom * (2 * n - gap) ** k,
              "cover ratio by integer comparison")
    print("counting lemma:", 1 << len(pairs), "conflict relations and 233 star parameters")


def main():
    affine_game()
    linear_proofs()
    crossing_dag()
    gate_audit()
    character_audit()
    matching_audit()
    upper_bound_audit()
    count_audit()
    print("SEAM 43Q PASS")


if __name__ == "__main__":
    main()
