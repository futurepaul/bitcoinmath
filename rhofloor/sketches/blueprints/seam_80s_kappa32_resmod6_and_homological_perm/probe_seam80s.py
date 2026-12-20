"""Exact witnesses for Seam 80S. All column vectors are written as rows."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod


def check(actual, expected):
    if actual != expected:
        raise RuntimeError((actual, expected))
    return actual


def pebble(parents):
    n = len(parents)
    needs = [sum(1 << p for p in row) for row in parents]
    costs = []
    for cap in range(1, n + 1):
        reached = 0
        queue = deque([0])
        seen = {0}
        while queue:
            state = queue.popleft()
            reached |= state
            for v, req in enumerate(needs):
                bit = 1 << v
                if state & bit or (state.bit_count() < cap and state & req == req):
                    nxt = state ^ bit
                    if nxt not in seen:
                        seen.add(nxt)
                        queue.append(nxt)
        costs.append(reached.bit_count())
        if reached.bit_count() == n:
            return tuple(costs)
    raise RuntimeError("unreachable")


def compressed(graph, terminals):
    earlier = []
    rows = []
    for i, row in enumerate(graph):
        boundary = set().union(*(earlier[x] for x in row))
        if i in terminals:
            rows.append(tuple(sorted(terminals.index(x) for x in boundary)))
            boundary = {i}
        earlier.append(boundary)
    return tuple(rows)


def crossing():
    # Recompute the shared left pair when processing the right fork.
    dag = ((), (), (0, 1), (), (2, 3), (1, 3), (4, 5), (2, 5), (6, 7))
    tc = compressed(dag, (0, 1, 3, 4, 5, 7, 8))
    check(tc, ((), (), (), (0, 1, 2), (1, 2), (0, 1, 4), (3, 4, 5)))
    # Check the entropy drop in both regimes without approximating logs.
    total = 0
    tight = []
    for a, c, o in product(range(1, 10), range(10), range(1, 10)):
        lhs = (2 + c + a) ** (2 * (c + o))
        rhs = (2 + c) ** (2 * (c + o)) * 2 ** min(a, o)
        if lhs < rhs:
            raise RuntimeError("crossing entropy")
        if lhs == rhs:
            tight.append((a, c, o))
        total += 1
    # Seven triples in the binary projective plane, covered twice by half weights.
    lines = [{i, (i + 1) % 7, (i + 3) % 7} for i in range(7)]
    check({len(u & v) for u, v in combinations(lines, 2)}, {1})
    rect = [(set(range(7)), set(range(7)), F(1, 2))]
    rect.extend((line, {j}, F(1, 2)) for j, line in enumerate(lines))
    weights = [sum(w for a, b, w in rect if i in a and j in b)
               for j, line in enumerate(lines) for i in line]
    check((len(weights), set(weights)), (21, {1}))
    return pebble(dag), pebble(tc), total, len(tight), sum(w * min(len(a), len(b)) for a, b, w in rect)


def charges():
    # Sets have two bands. A sampled loss in the middle makes a new terminal.
    labels = [set(range(i, i + 6 + 2 * (i // 4))) for i in range(8)]
    losses = [set()] + [x - y for x, y in zip(labels, labels[1:])]
    universe = sorted(set.union(*labels))
    markers = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9)
    check(universe, list(range(15)))
    count = pairs = receipts = joint = held = 0
    for bits in product(range(2), repeat=len(markers)):
        sample = {i for i, bit in zip(markers, bits) if bit}
        terminals = [i for i, loss in enumerate(losses) if sample & loss]
        for y in terminals:
            joint += len(sample & labels[y] & set(markers))
            receipt = labels[y].copy()
            for w in reversed(range(y)):
                if len(sample & labels[w]) >= 2:
                    pairs += 1
                    remaining = sample & labels[w] & labels[y]
                    held += len(remaining)
                    if not remaining:
                        raise RuntimeError("no retained marker")
                if w in terminals:
                    break
                receipt.update(losses[w])
            receipts += len(receipt - labels[y])
        count += len(terminals)
    check(F(joint, 2 ** len(markers)), sum(F(len(v & set(markers)), 4) for v in labels[1:]))
    return count, pairs, receipts, held, joint


def rank(rows):
    basis = {}
    for raw in rows:
        row = [x % 3 for x in raw]
        for j, r in basis.items():
            if row[j]:
                row = [(x - row[j] * y) % 3 for x, y in zip(row, r, strict=True)]
        if any(row):
            k = next(i for i, x in enumerate(row) if x)
            basis[k] = [x * row[k] % 3 for x in row]
    return len(basis)


def multiply(forms):
    coeff = {0: 1}
    for form in forms:
        acc = {}
        for mask, value in coeff.items():
            for j, x in enumerate(form):
                bit = 1 << j
                if x and not mask & bit:
                    key = mask + bit
                    acc[key] = (acc.get(key, 0) + x * value) % 3
        coeff = {k: v for k, v in acc.items() if v}
    return coeff


def profile(forms):
    d = len(forms)
    return tuple(rank([list(multiply(xs).get(k, 0) for k in cols)
                       for xs in combinations(forms, i)])
                 for i in range(d + 1)
                 for cols in [[sum(1 << j for j in J) for J in combinations(range(d), i)]])


def direct(blocks):
    d = sum(map(len, blocks))
    result = []
    for block in blocks:
        left = len(result)
        for col in block:
            result.append((0,) * left + tuple(col) + (0,) * (d - left - len(col)))
    return result


def mixed_rank(left, right, k):
    d = len(left)
    top = (1 << d) - 1
    a = [multiply(xs) for xs in combinations(left, k)]
    b = [multiply(xs) for xs in combinations(right, d - k)]
    return rank([[sum(v * y.get(top ^ mask, 0) for mask, v in x.items()) for y in b] for x in a])


def dense(d):
    rows = [[int(i == j) for j in range(d)] for i in range(d)]
    for _ in range(2):
        for i in range(d):
            for j in ((i + 1) % d, (i + 3) % d):
                rows[i] = [(x + y) % 3 for x, y in zip(rows[i], rows[j])]
    check(rank(rows), d)
    return rows


def plane_check():
    # A plane product with four independent planes and an extra linear multiplier.
    rows = dense(9)
    choices = list(product(*(rows[i:i + 2] for i in range(0, 8, 2))))
    columns = [sum(1 << i for i in I) for I in combinations(range(9), 5)]
    products = [multiply(xs + (rows[8],)) for xs in choices]
    r = rank([[v.get(k, 0) for k in columns] for v in products])
    # Dual complex of three pairs, internal degree -4 and -5.
    # Basis vectors: tied pairs, free choices, monomial on six variables.
    def basis(j, q):
        deg = 3 + j + q
        if deg < 0:
            return []
        return [(t, f, mono) for t in combinations(range(3), j)
                for f in product(range(2), repeat=3 - j)
                for mono in combinations_with_replacement(range(6), deg)]

    def differential(j, q):
        src, dst = basis(j, q), basis(j + 1, q)
        pos = {v: i for i, v in enumerate(dst)}
        mat = []
        for tied, free, mono in src:
            col = [0] * len(dst)
            for idx, i in enumerate(x for x in range(3) if x not in tied):
                t = tuple(sorted(tied + (i,)))
                f = free[:idx] + free[idx + 1:]
                v = 2 * i + 1 - free[idx]
                m = tuple(sorted(mono + (v,)))
                col[pos[t, f, m]] = (-1) ** (t.index(i) + 1 - free[idx])
            mat.append(col)
        return rank(mat)

    def cohomology(q):
        ranks = [0] + [differential(i, q) for i in range(3)] + [0]
        return tuple(len(basis(j, q)) - ranks[j] - ranks[j + 1] for j in range(4))
    return r, sum(map(len, products)), tuple(cohomology(q) for q in (-6, -5, -4, -3))


def blocks():
    pair = ((1, 1), (1, -1))
    tri = ((1, 1, 1), (1, 1, 0), (1, 0, 1))
    cyc = ((1, 1, 0), (0, 1, 1), (1, 0, 1))
    three = direct([pair] * 3)
    check(profile(pair), (1, 2, 0))
    check(profile(cyc), (1, 3, 1, 1))
    check(multiply(tri), {})
    check(rank(tri), 3)
    cols = direct([pair, tri, pair, ((1,),)])
    cols[-1] = (1,) * 8
    check(rank(cols), 8)
    squares = [multiply([u, u]) for u in cols]
    check(rank([[v.get(k, 0) for k in range(256)] for v in squares]), 6)
    rr = mixed_rank(cols, dense(8), 4)
    return profile(tri), tuple(mixed_rank(three, three, k) for k in range(7)), rr


def cycle(d):
    # Count binary circular words by number of ones, with a repair option.
    # Run state keeps all possible single-vertex deletions as local choices.
    states = {}
    for first in range(2):
        states[first, first, 0, first] = 1
    for i in range(1, d):
        new = {}
        for (first, prev, flag, k), count in states.items():
            for x in range(2):
                nxt = flag
                if prev and x:
                    if i <= 2 * d // 3 or flag == 2:
                        continue
                    nxt = 1 if flag == 0 else 2
                elif flag:
                    nxt = 2
                key = first, x, nxt, k + x
                new[key] = new.get(key, 0) + count
        states = new
    b = [0] * (d + 1)
    for (first, last, flag, k), count in states.items():
        if not (first and last and flag == 2):
            b[k] += count
    # All permitted sets of size at most four, even with two independent violations.
    for k in range(5):
        t = 2 * d // 3 + 1
        b[k] = sum(comb(t - j + 1, j) * comb(d - t, k - j) for j in range(k + 1))
    return b


def scalar(d):
    b = cycle(d)
    m = d // 3
    pure = [comb(m, k) * 2 ** k for k in range(d + 1)]
    check(b[2], comb(d, 2) - 2 * m)
    slack = []
    for n in range(d + 1):
        check(max(b[n], comb(m, n) * 3 ** n), b[n])
        check(max(b[n] + b[d - n], comb(d, n)), comb(d, n))
        size = sum(b[k] * comb(k, n - k) for k in range(n // 2 + 1, n + 1))
        if n % 2 == 0:
            size += pure[n // 2]
        slack.append(size - comb(d, n))
    if min(slack) < 0:
        raise RuntimeError("pure capacity")
    return sum(b), b[d // 2], min(slack[3:])


def chains():
    ts = [F(1, 3), F(1), F(5, 3)]
    ratios = []
    for t in ts:
        def geo(s):
            return sum(t ** i for i in range(s))
        vals = [geo(min(s, 2)) / geo(s) for s in range(1, 9)]
        if vals != sorted(vals, reverse=True):
            raise RuntimeError("chain order")
        ratios.append((vals[2], vals[3], vals[-1]))
    return tuple(ratios)


def results():
    return dict(crossing=crossing(), charges=charges(), planes=plane_check(), blocks=blocks(),
                scalar=tuple(scalar(d) for d in (48, 60, 96)), chains=chains())


EXPECTED = dict(
    crossing=((3, 3, 6, 9), (3, 3, 4, 6, 7), 810, 0, F(7)),
    charges=(3584, 5632, 2568, 12400, 9216),
    planes=(16, 1013, ((0, 0, 0, 1), (0, 0, 0, 0), (0, 0, 3, 0), (0, 0, 6, 0))),
    blocks=((1, 3, 3, 0), (0, 0, 0, 8, 0, 0, 0), 36),
    scalar=((57154495225, 4165, 751), (22230458032831, 8296, 1179),
            (1125455326029399843569, 35017, 3039)),
    chains=((F(12, 13), F(9, 10), F(729, 820)), (F(2, 3), F(1, 2), F(1, 4)),
            (F(24, 49), F(9, 34), F(729, 24004))))


def data_checks():
    witness = results()
    witness.update(
        arcs=((0, 3), (0, 4), (1, 4), (2, 5)),
        rectangles=(((0, 1), (3, 4), F(1, 2)), ((0, 1, 2), (3, 4, 5), F(1, 2)),
                    ((2,), (5,), F(1, 2))),
        start={0, 1, 2, 3}, finish={2, 3}, paid={0, 1, 2},
        basis=dense(5), quad=((1, 1, 1), (1, 1, 0), (1, 0, 1)),
        lengths=(2, 3, 4, 4), keep=11, chain_total=13,
        levels=(2, 2, 3, 4, 5), cut=(1, 3), sample={0, 2, 3}, lost={1, 4})
    obligations = {
        "cover": lambda w: all(sum(c for a, b, c in w["rectangles"] if i in a and j in b) >= 1
                               for i, j in w["arcs"]),
        "receipt": lambda w: w["start"] <= w["finish"] | w["paid"],
        "invertible": lambda w: rank(w["basis"]) == 5,
        "multiplier": lambda w: any(multiply(forms + (w["basis"][4],))
                                    for forms in product(w["basis"][:2], w["basis"][2:4])),
        "square-rank": lambda w: rank([[multiply((u, u)).get(j, 0) for j in (3, 5, 6)]
                                      for u in w["quad"]]) == 3,
        "chain-length": lambda w: sum(w["lengths"]) == w["chain_total"],
        "retained": lambda w: sum(min(3, s) for s in w["lengths"]) == w["keep"],
        "monotone": lambda w: sorted(w["levels"]) == list(w["levels"]),
        "threshold": lambda w: all(any(k <= i < l for i in w["cut"])
                                   for k, l in ((0, 2), (3, 4))),
        "sticky": lambda w: w["sample"].isdisjoint(w["lost"]),
    }
    for key in EXPECTED:
        obligations[key] = lambda w, k=key: w[k] == EXPECTED[k]
    edits = {}

    def damage(label, goal, **changes):
        edits[label] = goal, dict(witness, **changes)

    damage("drop-half", "cover", rectangles=witness["rectangles"][:-1] + (((2,), (4,), F(1, 2)),))
    damage("missing-loss", "receipt", paid={1})
    damage("collapse-row", "invertible", basis=witness["basis"][:1] + witness["basis"][:1] + witness["basis"][2:])
    damage("repeat-support", "square-rank", quad=[(1, 1, 1)] * 3)
    damage("chain-overcount", "chain-length", chain_total=14)
    damage("retain-too-many", "retained", keep=12)
    damage("backtrack", "monotone", levels=(1, 3, 2))
    damage("skip-layer", "threshold", cut=(1, 2))
    damage("drop-hit", "sticky", lost={2, 4})
    damage("illegal-placement", "crossing", crossing=((3, 6, 9),) + witness["crossing"][1:])
    damage("dependent-events", "charges", charges=witness["charges"][:-1] + (9217,))
    damage("spurious-cohomology", "planes", planes=(16, 1013, ((1, 0, 0, 1),)))
    damage("wrong-pair-rank", "blocks", blocks=(witness["blocks"][0], (0, 0, 0, 7, 0, 0, 0), 36))
    damage("truncate-cycle", "scalar", scalar=witness["scalar"][:-1])
    damage("reverse-weights", "chains", chains=witness["chains"][::-1])
    return witness, obligations, edits


if __name__ == "__main__":
    observed, predicates, edits = data_checks()
    for name, goal in predicates.items():
        if not goal(observed):
            raise RuntimeError(name)
    for label, (name, damaged) in edits.items():
        check(tuple(k for k, goal in predicates.items() if not goal(damaged)), (name,))
    observed = {k: observed[k] for k in EXPECTED}
    check(observed, EXPECTED)
    for label, values in observed.items():
        print(label, values)
