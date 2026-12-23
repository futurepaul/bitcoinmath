#!/usr/bin/env python3
"""Finite exact tests for the six 96W arguments."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod


def cuts():
    out = []
    for r, b in ((2, 9), (3, 12), (3, 13)):
        terms = [(s, (-1) ** len(s)) for d in range(1, r + 1)
                 for s in combinations(range(r), d)]
        width = sum(b * len(s) // 2 for s, _ in terms)
        values = Counter()
        for point in product(range(b + 1), repeat=r):
            total = sum(c * (sum(point[i] for i in s) // 2)
                        for s, c in terms)
            decoded = F(total, 2 ** (r - 2))
            target = prod(v % 2 for v in point)
            values[decoded, target] += 1
        out.append((width, tuple(sorted(values.items()))))
    return tuple(out)


def direction(p):
    size = 1 + 3 * (p - 1)
    def val(a):
        linear = sum((i + 1) * v for i, v in enumerate(a))
        mixed = sum((1 + i + j + i * j) * a[i] * a[j]
                    for i, j in combinations(range(size), 2))
        return linear + mixed

    def polar(a, b):
        return sum((3 + i + 2 * j + i * j) * x * y
                   for i, x in enumerate(a) for j, y in enumerate(b))

    base = [a for a in product((0, 1), repeat=size) if any(a) and val(a) % p == 0]
    first = base[0]
    later = [a for a in base if polar(first, a) % p == 0]
    other = later[0]
    table = []
    for x, y in product((0, 1), repeat=2):
        a = tuple(z * x for z in first)
        b = tuple(z * y for z in other)
        table.append((val(a) + val(b) + polar(a, b)) % p)
    return (size, len(base), first, len(later), other, polar(first, other), tuple(table))


def pencil():
    amount = 1
    sizes = []
    for p, count in ((3, 1), (2, 2)):
        amount *= 1 + (p - 1) * count * (2 * 3 * amount + 1)
        sizes.append(amount)
    return direction(2), direction(3), tuple(sizes)


def cauchy():
    xs = (1, 16, 256)
    ys = (4, 64, 1024)
    cs = tuple(F(prod(y - x for x in xs),
                 prod(y - t for t in ys if t != y)) for y in ys)
    gram = tuple(tuple(sum(F(c, (x - y) * (z - y)) for c, y in zip(cs, ys))
                       for z in xs) for x in xs)
    return cs, gram


def interpolation():
    points = (4, 16, 64, 256)
    weights = tuple(prod(F(1 - t, z - t) for t in points if t != z) for z in points)
    moments = tuple(sum(w * x ** j for x, w in zip(points, weights)) for j in range(4))
    return weights, moments, sum(map(abs, weights))


def matching():
    gates = ((6, 7, 0, 1, 2, 3), (6, 8, 1, 4), (7, 8, 2, 5),
             (4, 9, 5), (6, 9, 0, 2), (9, 10, 1, 3, 5))
    moments = tuple(sum(len(g) ** k for g in gates) for k in (1, 2, 3))
    chosen = set(range(6))
    reserve = set(range(6, 11))
    charges = Counter()
    edges = []
    for idx, gate in enumerate(gates):
        hits = [v for v in gate if v in chosen]
        for i, j in zip(hits[::2], hits[1::2]):
            edges.append((idx, i, j))
            chosen.difference_update((i, j))
            charges.update(v for v in gate[:2] if v in reserve)
    left = tuple(len(chosen.intersection(g)) for g in gates)
    return moments, tuple(edges), tuple(sorted(charges.items())), left


def disjoint():
    # Repeated witnesses count separately. Enumerate disjoint ordered pairs
    # of edges with gate tags, then test their exact sampling probability.
    gates = ((0, 1, 2, 3, 4), (0, 2, 3, 5), (1, 2, 4, 5))
    pairs = [set(pair) for g in gates if 0 in g for pair in combinations(g, 2)]
    lists = [(e, f) for e in pairs for f in pairs if e.isdisjoint(f)]
    counts = Counter()
    for x in product((0, 1), repeat=6):
        live = {i for i, v in enumerate(x) if v}
        counts[sum(e.union(f) <= live for e, f in lists)] += 1
    return len(lists), tuple(sorted(counts.items())), F(sum(k * n for k, n in counts.items()), 64)


def recurrence():
    a, b, c, d = 1, 1, 0, 0
    trace = []
    for exponent in (F(3, 2), 2, 2):
        a, b, c, d = a + b, exponent * a + b, c + d + 2, exponent * c + d + 4
        trace.append((a, b, c, d, 1 + F(1, a + b - 1)))
    return tuple(trace)


def cycle():
    coefficients = {0: F(1)}
    for length in (4, 5, 6):
        after = Counter()
        for j, weight in coefficients.items():
            after[j] += weight * F(1, 128)
            after[j + length] -= weight * F(1, 128)
        coefficients = after
    residues = []
    for order in range(1, 8):
        bins = Counter()
        for j, value in coefficients.items():
            bins[j % order] += value
        residues.append(sum(map(abs, bins.values())))
    return tuple(sorted(coefficients.items())), tuple(residues)


def predictor():
    normals = ((1, 2, 3, 4), (-1, 0, 1, 1), (1, 1, 1, 1), (2, 1, 0, -2),
               (-2, -1, -2, 3), (0, 2, -2, -1), (1, 1, -2, 1), (2, -1, 3, -2))
    thresholds = (5, 1, 2, 1, 0, 0, 1, 2)
    rows = [tuple(int(sum(u * v for u, v in zip(w, x)) >= t)
                  for w, t in zip(normals, thresholds))
            for x in product((0, 1), repeat=4)]

    def fibers(chosen):
        groups = defaultdict(list)
        for row in rows:
            groups[tuple(row[i] for i in chosen)].append(sum(row))
        return tuple(groups.values())

    def error(groups):
        return sum(sum(y * y for y in group) - F(sum(group) ** 2, len(group))
                   for group in groups)

    def entropy_key(groups):
        # Minimizing this product maximizes the entropy of the partition.
        return prod(len(g) ** len(g) for g in groups)

    chosen = ()
    history = []
    for objective in (entropy_key, entropy_key, error, error):
        value, index = min((objective(fibers(chosen + (i,))), i)
                           for i in range(len(normals)) if i not in chosen)
        chosen += (index,)
        history.append((index, value, error(fibers(chosen))))
    return tuple(history)


def interval():
    weights = (2, -2, 3, 5, -4)
    columns = tuple((y, y, -y, y, -y) for y in range(16))
    answers = []
    for x in range(8):
        upper = (x, x, x - 9, 2 * x - 1, 3 * x - 16)
        masks = tuple(tuple(int(col[j] <= upper[j]) for j in range(5))
                      for col in columns)
        raw = tuple(sum(c * v for c, v in zip(weights, votes)) for votes in masks)

        def solve(lo, hi):
            v = raw[lo]
            first = sum(w * sum(row[i] for row in masks[lo:hi])
                        for i, w in enumerate(weights))
            second = sum(a * b * sum(row[i] * row[j] for row in masks[lo:hi])
                         for i, a in enumerate(weights) for j, b in enumerate(weights))
            residual = second - 2 * v * first + (hi - lo) * v * v
            if residual != sum((s - v) ** 2 for s in raw[lo:hi]):
                raise ValueError("pair expansion")
            if residual == 0:
                return 1, (hi - lo) * int(v >= 2)
            mid = (lo + hi) // 2
            lsize, lcount = solve(lo, mid)
            rsize, rcount = solve(mid, hi)
            return lsize + rsize + 1, lcount + rcount

        nodes, accepted = solve(0, 16)
        changes = sum(a != b for a, b in zip(raw, raw[1:]))
        answers.append((nodes, 1 + changes, accepted, sum(raw), sum(v * v for v in raw)))
    return tuple(answers)


def projection():
    q = 32
    energies = []
    for x in range(q):
        energy = 0
        for i in range(0, q, 8):
            bias = sum((-1) ** ((x & ((3 * j) % q)).bit_count())
                       for j in range(i, i + 8))
            energy += bias * bias
        energies.append(energy)
    return tuple(energies), F(sum(energies), 8 * q)


def dial():
    # Work over Gaussian integers represented by pairs.
    def mul(z, w):
        x, y = z
        a, b = w
        return x * a - y * b, x * b + y * a

    def powers(z, u):
        seq = [(1, 0)]
        for _ in range(u):
            seq.append(mul(seq[-1], z))
        return seq

    def vector(a, b, u):
        up = powers((a, b), u)
        down = powers((a, -b), u)
        return tuple(mul(x, y) for x, y in zip(up, reversed(down)))

    def inner(x, y):
        return sum(a * c + b * d for (a, b), (c, d) in zip(x, y))

    results = []
    for a, b, d, u in ((0, 1, 1, 3), (1, 1, -1, 4), (0, 1, 1, 20)):
        p, q = vector(a, b, u), vector(a + d, b, u)
        cross = inner(p, q)
        results.append((inner(p, p), inner(q, q), cross,
                        F(cross ** 2, inner(p, p) * inner(q, q))))
    return tuple(results)


def records():
    return {
        "unions": ((17, (((0, 0), 75), ((1, 1), 25))),
                   (72, (((0, 0), 1981), ((1, 1), 216))),
                   (76, (((0, 0), 2401), ((1, 1), 343)))),
        "bundles": ((4, 3, (0, 0, 0, 1), 1, (0, 1, 0, 1), 32, (0, 0, 0, 0)),
                    (7, 43, (0, 0, 0, 0, 0, 1, 0), 10, (0, 0, 1, 1, 0, 1, 1),
                     144, (0, 0, 0, 0)), (15, 2745)),
        "orthogonality": ((F(63, 425), F(252, 25), F(343728, 425)),
                          ((F(425, 21483), 0, 0),
                           (0, F(25, 4032), 0),
                           (0, 0, F(425, 258048)))),
        "lagrange": ((F(85, 64), F(-357, 1024), F(85, 4096), F(-1, 4096)),
                     (1, 1, 1, 1), F(3477, 2048)),
        "matching": ((26, 118, 560), ((0, 0, 1), (0, 2, 3), (3, 4, 5)),
                     ((6, 2), (7, 2), (9, 1)), (0, 0, 0, 0, 0, 0)),
        "load": (90, ((0, 42), (2, 3), (4, 6), (8, 3), (12, 3),
                      (20, 3), (36, 2), (48, 1), (90, 1)), F(45, 8)),
        "exponents": ((2, F(5, 2), 2, 4, F(9, 7)),
                      (F(9, 2), F(13, 2), 8, 12, F(11, 10)),
                      (11, F(31, 2), 22, 32, F(53, 51))),
        "residues": (((0, F(1, 2097152)), (4, F(-1, 2097152)),
                      (5, F(-1, 2097152)), (6, F(-1, 2097152)),
                      (9, F(1, 2097152)), (10, F(1, 2097152)),
                      (11, F(1, 2097152)), (15, F(-1, 2097152))),
                     (0, 0, 0, 0, 0, 0, F(3, 1048576))),
        "prediction": ((1, 281474976710656, F(107, 4)),
                       (4, 5529600000, F(531, 20)),
                       (0, F(25, 3), F(25, 3)), (5, F(8, 3), F(8, 3))),
        "intervals": ((9, 2, 7, 21, 63), (13, 4, 7, 22, 98), (13, 4, 7, 23, 133),
                      (9, 3, 7, 24, 168), (9, 4, 7, 25, 157), (13, 4, 7, 26, 130),
                      (11, 3, 9, 35, 151), (11, 3, 12, 48, 196)),
        "projection": ((256, 0, 0, 0, 0, 0, 0, 0, 16, 16, 16, 16, 16, 16, 16, 144,
                        40, 8, 8, 40, 8, 40, 40, 72, 40, 8, 8, 40, 8, 40, 40, 72), 4),
        "dial": ((4, 32, 0, 0), (80, 5, -4, F(1, 25)), (21, 22020096, -1024, F(1, 441))),
    }


def replace_leaf(tree, path, value):
    if not path:
        return value
    children = list(tree)
    index, *rest = path
    children[index] = replace_leaf(children[index], rest, value)
    return tuple(children)


def data_checks():
    witness = records()
    calculators = {
        "unions": cuts, "bundles": pencil, "orthogonality": cauchy,
        "lagrange": interpolation, "matching": matching, "load": disjoint,
        "exponents": recurrence, "residues": cycle, "prediction": predictor,
        "intervals": interval, "projection": projection, "dial": dial,
    }

    def obligation(name, calculate):
        compute = cache(calculate)
        def check(candidate):
            return candidate[name] == compute()
        return check

    obligations = {key: obligation(key, fn) for key, fn in calculators.items()}
    cases = (
        ("retain-odd-cut", "unions", (2, 0), 77),
        ("nonzero-polar", "bundles", (1, 5), 145),
        ("ignore-later-bundles", "bundles", (2, 1), 225),
        ("row-leak", "orthogonality", (1, 1, 0), F(1, 425)),
        ("reverse-weight", "lagrange", (0, 1), F(357, 1024)),
        ("reuse-endpoint", "matching", (1, 1, 1), 1),
        ("omit-repeated-witness", "load", (0,), 60),
        ("old-depth-four", "exponents", (0, 4), F(5, 4)),
        ("lose-factor", "residues", (1, 5), F(1, 128)),
        ("wrong-exposure", "prediction", (1, 0), 2),
        ("reject-tie", "intervals", (6, 2), 8),
        ("projection-trace", "projection", (1,), 5),
        ("orthogonal-flip", "dial", (2, 3), 0),
    )
    mutations = {}
    for label, target, path, value in cases:
        damaged = witness.copy()
        damaged[target] = replace_leaf(witness[target], path, value)
        before, after = witness[target], damaged[target]
        for index in path:
            before, after = before[index], after[index]
        if after != value or before == value:
            raise ValueError("invalid edit at " + label)
        if replace_leaf(damaged[target], path, before) != witness[target]:
            raise ValueError("edit not reversible at " + label)
        mutations[label] = (target, damaged)
    return witness, obligations, mutations


def main():
    witness, obligations, mutations = data_checks()
    for name, predicate in obligations.items():
        if predicate(witness) is not True:
            raise SystemExit("failed obligation " + name)
        print("PASS", name)
    for label, (target, case) in mutations.items():
        for name, predicate in obligations.items():
            if predicate(case) is not (name != target):
                raise SystemExit("failed mutation " + label)
        print("PASS", label, target)
    print("PASS", len(obligations), "obligations", len(mutations), "isolated mutations")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
