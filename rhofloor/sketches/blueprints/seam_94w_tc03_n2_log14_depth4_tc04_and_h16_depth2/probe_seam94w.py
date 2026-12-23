#!/usr/bin/env python3
"""Exact small instances of the six arguments in 94W."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd, prod


def words(d):
    return product((0, 1), repeat=d)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def head_data():
    # Three left blocks and nine right coordinates. Head follows weight order.
    support = (0, 3, 6, 2, 5, 9, 11, 12)
    tally = Counter()
    for reps in product(range(3), range(3, 6), range(6, 9)):
        hits = len(set(reps).intersection(support))
        head = len(set(reps).intersection(support[:3]))
        tally[hits, head] += 1
    return dict(tally)


def check_heads(table):
    # Independent block generating function in hit and head counts.
    coeff = {(0, 0): 1}
    for unhit, tail in ((1, 1), (1, 1), (2, 0)):
        out = Counter()
        for (t, h), v in coeff.items():
            out[t, h] += v * unhit
            if tail:
                out[t + 1, h] += v * tail
            out[t + 1, h + 1] += v
        coeff = dict(out)
    cost = sum(t * (1 << h) * v for (t, h), v in table.items())
    return table == coeff and cost <= 27 * 6 * 8 // 3


def cuts(b):
    return [(i, j, (i ^ j) & 1)
            for i in range(b + 1) for j in range(b + 1)]


def block_checks(rows):
    for i, j, odd in rows:
        counts = [sum((-1) ** (a - 1) * int(q >= a) for a in range(1, 9))
                  for q in (i, j, i + j)]
        if counts[2] != odd or sum(counts[:2]) - odd != 2 * (i % 2) * (j % 2):
            return False
    for k in range(7):
        critical = [a for a in range(1, 8, 2) if k < a <= k + 2]
        if len(critical) != 1:
            return False
    return len(rows) == 25


def dial_cos(a, b, u):
    # Unnormalized inner product of the two many-hand vectors.
    z, w = (a, u), (b, u)
    real = dot(z, w)
    imag = u * (a - b)
    norm = real * real + imag * imag
    # Chebyshev recurrence after clearing length factors.
    prev, curr = 1, 2 * real
    for _ in range(2, u + 1):
        prev, curr = curr, 2 * real * curr - norm * prev
    return F(curr ** 2, (u + 1) ** 2 * norm ** u)


def angle_test(data):
    for a, b, u, val in data:
        # Gaussian-integer geometric sum, independent of the recurrence.
        r, s = a * b + u * u, u * (a - b)
        powers = [(1, 0)]
        for _ in range(u):
            x, y = powers[-1]
            powers.append((x * r - y * s, x * s + y * r))
        inner = sum(x * z + y * w for (x, y), (z, w)
                    in zip(powers, reversed(powers), strict=True))
        norm = (a * a + u * u) * (b * b + u * u)
        if val != F(inner ** 2, norm ** u * (u + 1) ** 2):
            return False
        if abs(a) > 2 * u or abs(a - b) < 20 or 4 * val > 1:
            return False
    return len(data) == 12


def restriction():
    # Free has mass 2, fixed values mass 3 each.
    weights = (1, 2, 4, 3, 2, 5)
    states = Counter()
    for row in product((-1, 0, 1), repeat=len(weights)):
        live = row.count(-1)
        lo = sum(w for w, x in zip(weights, row) if x == 1)
        hi = sum(w for w, x in zip(weights, row) if x != 0)
        if lo < 9 <= hi:
            states[live] += 2 ** live * 3 ** (6 - live)
    return dict(states)


def restrict_check(tab):
    weights = (1, 2, 4, 3, 2, 5)
    p = F(1, 4)
    z = F(1, 1 + 6 * p)

    def difference(q):
        return sum(a ** x.count(1) * (1 - a) ** x.count(0) * direction
                   for direction in (-1, 1) for a in (F(1 + direction * q, 2),)
                   for x in words(6) if dot(weights, x) >= 9)

    live_cost = sum(s * v for s, v in tab.items())
    tilted = sum((1 + z) ** s * v for s, v in tab.items())
    return (sum(tab.values()) == 8 ** 6 * difference(p)
            and tilted == (8 * (1 + p * z)) ** 6 * difference(p * (1 + z) * F(1, 1 + p * z))
            and z * live_cost <= tilted and difference(p) ** 2 <= 24 * p * p)


def scale_plan():
    # Small error constant, dyadic scales grouped eight at a time.
    length, t, g, w = 128, 32768, 65536, 256
    schedule = []
    for j in range(length):
        scale = 1 << (j // 8)
        delta = F(1, 128 * scale)
        b = min(t, 4096 * scale)
        gap = w * scale ** 4
        precision = 10 * g * 128 * scale
        degree = (precision + g + 4 + 2 * gap - 1) // (2 * gap)
        schedule.append((delta, b, gap, precision, degree))
    return schedule


def check_plan(plan):
    cost = sum(row[1] * row[4] for row in plan)
    if len(plan) != 128 or sum(r[0] for r in plan) > F(1, 4):
        return False
    if sum(F(1, r[1]) for r in plan) > F(1, 128):
        return False
    for loss, b, gap, prec, deg in plan:
        if prec * loss < 655360 or 32768 % b:
            return False
        if not 2 * gap * (deg - 1) < prec + 65540 <= 2 * gap * deg:
            return False
    return cost <= 128 * 32768 + 8 * 4096 * 641 * 256 * F(4, 3)


def inverse(f, z, b):
    return [[F(f, z) ** (i - j) * F(1, f) for j in range(b)] for i in range(b)]


def inv_check(matrix):
    for i, j in product(range(5), repeat=2):
        if matrix[i][j] * matrix[0][0] != matrix[i][0] * matrix[0][j]:
            return False
        corrected = matrix[i][j] - (F(7 ** (i - j - 1), 3 ** (i - j)) if i > j else 0)
        if corrected != (F(3, 7) ** (j - i) * F(1, 7) if i <= j else 0):
            return False
    return True


def projection(data):
    left, right, shift = data
    # Right constraints y0+y3+y5=0 and y1+y4=0.
    if len(left) != 3 or len(set(right)) != 3:
        return False
    for x, y in product(words(3), repeat=2):
        u, v = [0] * 8, [0] * 8
        for i, j, a, b in zip(left, right, x, y, strict=True):
            u[i], v[j] = a, b
        v[0], v[1] = v[3] ^ v[5], v[4]
        if v[0] ^ v[3] ^ v[5] or v[1] ^ v[4]:
            return False
        shifted = sum(u[i] * v[(i + shift) % 8] for i in range(8))
        if shifted % 2 != dot(x, y) % 2:
            return False
    return True


def arrangement():
    # Two common forms and local residuals on the opposite halves.
    table = []
    for x, y in product(words(3), repeat=2):
        a = x[0] - 2 * y[1]
        b = y[2] + x[2] - 1
        signs = tuple(int(t >= 0) for t in (a - 1, a, b, b + 1, a + b, b - a))
        local = (signs[x[1]], signs[2 + y[0]], signs[4], signs[5])
        table.append((signs, sum(local)))
    return table


def rank(rows):
    pivots = {}
    for entry in rows:
        vec = list(map(F, entry))
        for j in range(len(vec)):
            v = vec[j]
            if not v:
                continue
            if j not in pivots:
                pivots[j] = [F(x, v) for x in vec]
                break
            vec = [x - v * y for x, y in zip(vec, pivots[j], strict=True)]
    return len(pivots)


def arrangement_test(tab):
    pats = sorted(set(signs for signs, _ in tab))
    small = [tuple(prod(p[i] for i in indices)
                   for d in range(3) for indices in combinations(range(6), d)) for p in pats]
    actual = []
    for x, y in product(words(3), repeat=2):
        actual.append(sum((x[0] + x[1] >= 2 * y[1] + 1,
                           x[2] + y[0] + y[2] >= 1,
                           x[0] + x[2] + y[2] >= 1 + 2 * y[1],
                           x[2] + 2 * y[1] + y[2] >= x[0] + 1)))
    return (rank([[1, 1], [1, 1]]) == 1 and rank([[1, 1], [1, 0]]) == 2
            and rank(small) == len(pats) and [count for _, count in tab] == actual)


def orbit():
    # Projective line over five, with infinity encoded by 5.
    result = set()
    for a, b, c, d in product(range(5), repeat=4):
        if (a * d - b * c) % 5:
            col = []
            for v in range(6):
                p, q = (a, c) if v == 5 else (a * v + b, c * v + d)
                col.append(p * pow(q, -1, 5) % 5 if q % 5 else 5)
            result.add(tuple(col))
    return sorted(result)


def projective_test(perms):
    if len(perms) != 120 or any(sorted(p) != list(range(6)) for p in perms):
        return False
    if len({x[:3] for x in perms}) != 120:
        return False
    cols = [tuple(3 * int(i in perm[:2]) - 1 for i in range(6)) for perm in perms]
    cov = [[sum(c[i] * c[j] for c in cols) for i in range(6)] for j in range(6)]
    return all(cov[i][j] == (240 if i == j else -48) for i, j in product(range(6), repeat=2))


def root_test(value):
    n = 80
    pairs = sum(gcd(a, b) == 1 for a in range(1, n + 1) for b in range(1, n + 1))
    bound = sum(F(1, v) for v in (4, 9, 25, 49, 14))
    degree = 4 * value
    weighted = sum(1 for order in range(4) for a in range(1, n + 1)
                   for b in range(a, n + 1) if gcd(a, b) == 1)
    return (degree == weighted and bound < F(1, 2) and pairs >= n * n * (1 - bound)
            and value == (pairs + 1) // 2 and degree > (n + 1) ** 2)


def signs():
    return [tuple(1 if dot(x, t) > 0 else -1
                  for t in product((-1, 1), repeat=3) if prod(t) == 1)
            for x in product((-1, 1), repeat=3)]


def sign_test(tuples):
    return (len(tuples) == 8 and tuples[-1] == (-1, -1, -1, 1)
            and all(prod(t) == -1 for t in tuples)
            and all(len({tuple(t[i] for i in sub) for t in tuples}) == 8
                    for sub in combinations(range(4), 3)))


def vote_test(trade):
    nonzero = [a for a, s in enumerate(trade) if s]
    if len(nonzero) != 2 or sum(trade) or len(trade) != 8:
        return False
    # First band masked, second unused by masks. Exhaust all active cases
    # where the two laws differ. Signed numerators use denominator 16.
    signed = Counter()
    for addr in product(nonzero, repeat=4):
        for bits in words(4):
            factor = prod(trade[a] * (1 - 2 * b) for a, b in zip(addr, bits))
            counts = tuple(a + b for a, b in zip(addr, bits))
            signed[counts] -= factor
    marg = Counter()
    dist = Counter()
    for counts, coef in signed.items():
        total = sum(counts)
        dist[total] += coef
        for skip in range(4):
            other = counts[:skip] + counts[skip + 1:]
            for j in (1, 2, 3):
                marg[skip, other, total % j] += coef
    if any(marg.values()) or not any(dist.values()):
        return False
    # Independent fourth-power formula via convolution.
    polynomial = [1]
    one = [trade[0]] + [b - a for a, b in zip(trade, trade[1:])] + [-trade[-1]]
    for _ in range(4):
        tmp = [0] * (len(polynomial) + 8)
        for i, x in enumerate(polynomial):
            for j, y in enumerate(one):
                tmp[i + j] += x * y
        polynomial = tmp
    return all(dist[i] == -v for i, v in enumerate(polynomial))


def threshold_test(penalty):
    for a, u, match, s in product(range(8), range(8), (0, 1), (-3, -1, 1, 3)):
        score = 4 * (a - u) + s - penalty * (1 - match)
        expected = bool(match and (a > u or (a == u and s > 0)))
        if (score > 0) != expected or score == 0:
            return False
    return True


def allocations():
    # Two competing scores, with one slot of each size per score.
    items = ((), (0,), (1,), (2,))
    pairs = ((), (0, 1), (0, 2), (1, 2))
    for slots in product(items, pairs, items, pairs):
        bought = sum(slots, ())
        if len(set(bought)) == len(bought):
            yield slots


def masses(slots):
    power = 40
    weights = [(60, 20, -20), (20, -40, 60)]
    bases = [power * min((abs(weights[i // 2][j]) for j in group), default=0) // 20
             for i, group in enumerate(slots)]
    for v in words(3):
        values = (dot(weights[0], v) - 31, dot(weights[1], v) - 19)
        weight = prod((values[i // 2] ** 2 + b ** 2) ** power for i, b in enumerate(bases))
        yield values, bases, weight


def gain(slots):
    return F(sum(row[-1] for row in masses(slots)), 2 ** (40 * sum(map(bool, slots))))


def sale_test(slots):
    legal = list(allocations())
    if slots not in legal or not any(slots):
        return False
    if any(gain(other) > gain(slots) for other in legal):
        return False
    table = list(masses(slots))
    total = sum(w for _, _, w in table)
    for alternative in legal:
        indices = [j for j in range(4) if slots[j] != alternative[j]]
        if len(indices) != 1:
            continue
        i = indices[0]
        if slots[i] and alternative[i]:
            continue
        new = list(masses(alternative))
        ratio = F(sum(w for _, _, w in new), total)
        if slots[i]:
            deficit = sum(w for vals, bs, w in table if abs(vals[i // 2]) > 2 * bs[i])
            if ratio > F(1, 2 ** 40) or F(deficit, total) > F(5, 8) ** 40:
                return False
        else:
            b = new[0][1][i]
            deficit = sum(w for vals, _, w in table if 2 * abs(vals[i // 2]) <= b)
            if ratio > 2 ** 40 or F(deficit, total) > F(2, 5) ** 40:
                return False
    return True


def ledger(parts):
    discarded, boundary, inverse_cost, leaf = parts
    return (discarded + boundary + inverse_cost + leaf <= 1
            and discarded == boundary and inverse_cost >= F(1, 8) + F(1, 4)
            and leaf == F(1, 4) and discarded > 0)


def joint_check(data):
    # Direct enumeration of the four active ties and the reference law.
    trade, tuples = data
    law = Counter()
    for addr in product((0, 6), repeat=4):
        for ts in tuples:
            switched = tuple(a + int(trade[a] * t > 0) for a, t in zip(addr, ts))
            law[switched] += 2
        for bits in words(4):
            baseline = tuple(a + v for a, v in zip(addr, bits))
            law[baseline] -= 1
    for row, mass in law.items():
        expected = -prod(trade[q - (q % 2)] * (-1) ** (q % 2) for q in row)
        if mass != expected:
            return False
    return len(law) == 256 and sum(law.values()) == 0


def data_checks():
    angles = [(a, a + 20, u, dial_cos(a, a + 20, u))
              for u in (8, 12, 32) for a in (-2 * u, -u, 0, 2 * u)]
    witness = {
        "head": head_data(),
        "sale": max(allocations(), key=gain),
        "budget": (F(1, 8), F(1, 8), F(3, 8), F(1, 4)),
        "joint": ([1, 0, 0, 0, 0, 0, -1, 0], signs()),
        "cuts": cuts(4),
        "angles": angles,
        "live": restriction(),
        "scale": scale_plan(),
        "inverse": inverse(7, 3, 5),
        "linear": [[0, 2, 4], [2, 4, 6], 2],
        "cells": arrangement(),
        "orbit": orbit(),
        "roots": len({F(a, b) for b in range(1, 81) for a in range(1, b + 1)}),
        "majorities": signs(),
        "trade": [1, 0, 0, 0, 0, 0, -1, 0],
        "band": 64,
    }
    tests = dict(head=check_heads, cuts=block_checks, angles=angle_test,
                 live=restrict_check, scale=check_plan, inverse=inv_check,
                 linear=projection, cells=arrangement_test, orbit=projective_test,
                 roots=root_test, majorities=sign_test, trade=vote_test,
                 band=threshold_test, sale=sale_test, budget=ledger, joint=joint_check)
    obligations = {key: (lambda w, k=key, t=fn: t(w[k])) for key, fn in tests.items()}
    mutations = {}

    def damage(label, key, new_value):
        altered = witness.copy()
        altered[key] = new_value
        mutations[label] = key, altered

    altered = dict(witness["head"])
    altered[3, 3] += 1
    damage("extra head assignment", "head", altered)
    damage("wrong union parity", "cuts", [(0, 0, 1)] + witness["cuts"][1:])
    damage("angle normalization", "angles", [(*angles[0][:3], F(1))] + angles[1:])
    altered = dict(witness["live"])
    altered[1] += 1
    damage("one missing endpoint", "live", altered)
    plan = list(witness["scale"])
    loss, b, gap, prec, deg = plan[0]
    plan[0] = (loss, b, gap, prec, deg - 1)
    damage("short precision", "scale", plan)
    plan = list(witness["scale"])
    plan[0] = (loss, 32, gap, prec, deg)
    damage("excess error rank", "scale", plan)
    altered = deepcopy(witness["inverse"])
    altered[2][0] += 1
    damage("nonvanishing minor", "inverse", altered)
    damage("wrong shift", "linear", [[0, 2, 4], [2, 4, 6], 3])
    cells = list(witness["cells"])
    cells[0] = cells[0][0], cells[0][1] + 1
    damage("incorrect residual", "cells", cells)
    subcube_pats = [(a, b, c, 0, 0, 1) for a, b, c in words(3)]
    subcube_cells = [(subcube_pats[i % 8], count) for i, (_, count) in enumerate(witness["cells"])]
    damage("rank deficient subcube", "cells", subcube_cells)
    damage("duplicate projective map", "orbit", [witness["orbit"][1]] + witness["orbit"][1:])
    damage("extra common root", "roots", witness["roots"] + 1)
    damage("majority orientation", "majorities", [(1, 1, 1, 1)] + witness["majorities"][1:])
    damage("mismatched residue", "trade", [1, 0, 0, 0, 0, -1, 0, 0])
    damage("weak band penalty", "band", 16)
    damage("unprofitable allocation", "sale", ((), (), (), ()))
    damage("overdrawn rank budget", "budget", (F(1, 4), F(1, 4), F(3, 8), F(1, 4)))
    damage("lost tie tuple", "joint", (witness["trade"], signs()[:-1]))
    return witness, obligations, mutations


def main():
    witness, checks, mutations = data_checks()
    for name, test in checks.items():
        if test(witness) is not True:
            raise ValueError(name)
    for label, (key, altered) in mutations.items():
        if checks[key](altered) is not False:
            raise ValueError(label)
    print("94W exact checks", len(checks), "negative controls", len(mutations))
    print("degrees", sum(b * d for _, b, _, _, d in witness["scale"]),
          "orbits", len(witness["orbit"]), "roots", witness["roots"])
    print("PASS", *checks)


if __name__ == "__main__":
    main()

