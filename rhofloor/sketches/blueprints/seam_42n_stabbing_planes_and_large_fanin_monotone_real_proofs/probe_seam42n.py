#!/usr/bin/env python3
"""Finite checks for Seam 42N. All conditions run under optimization too."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt


def check(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def subsets(items, cap=None):
    items = tuple(items)
    stop = len(items) if cap is None else min(cap, len(items))
    return tuple(frozenset(s) for j in range(stop + 1) for s in combinations(items, j))


def le(left, right):
    return all(a <= b for a, b in zip(left, right, strict=True))


def rainbow(colors, vertices):
    return len({colors[i] for i in vertices}) == len(vertices)


def verify_parameters():
    for ell in (*range(10, 1000), *(1 << j for j in range(10, 61))):
        h = 13 + ell.bit_length()
        v = 3 + (24 * ell * (h + h.bit_length() - 1) - 1).bit_length()
        q = 1 << v
        height = ell.bit_length() + 1
        check(2 * ell * v <= q <= 8192 * ell * height, ("alphabet", ell))
        roles = q * (1 + v**2 + v**3)
        space = 2 * q * (1 << ((v + 1) // 2)) + 4 * roles
        check(space**2 <= 2 * 8194**2 * q**3, ("projection", v))
    for a, b in product(range(2, 50), (1, 2, 3, 31, 1 << 32)):
        ell = (1 << 16) * (a + isqrt(b * a) + 1)
        check((1 << 15) * a * (ell + b) <= ell**2 <= (1 << 36) * a * (a + b),
              ("size substitution", a, b))
    # A genuine instance of (7), with arity equal to the padded vertex count.
    n, t = 1 << 120, 1 << 24
    d, b, k = (n - 1).bit_length(), 2 * n, 4 * t + 1
    scale, r = 256 * t * d, Fraction(n, 2 * k)
    check(r >= 4 * scale and r**2 * t >= 16 * scale**2 * b, "capacity")
    check(scale // 2 >= 4 * (k.bit_length() + 16 * t * d), "spread budget")
    check(4 * b * Fraction(scale, r)**2 <= Fraction(t, 4), "mark budget")
    check(1 + 2*d + 4*d*t - 16*d*t <= -t, "quantile budget")
    print("parameters: projection, table substitution and growing arity pass")


def verify_table_and_drop():
    # GF(4) = F_2[X] modulo X^2 + X + 1. Check the degree-two split at a=1.
    def mul(x, y):
        p = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
        return p ^ (7 if p & 4 else 0)

    field = range(4)
    words = set()
    for c, b, a in product(field, repeat=3):
        word = tuple(c ^ mul(b, x) ^ mul(a, mul(x, x)) for x in field)
        split = tuple(c ^ mul(a, mul(x, x ^ 1)) ^ mul(x, a ^ b) for x in field)
        check(word == split, ("split", word))
        words.add(word)
    for rows in combinations(field, 3):
        check(len({tuple(w[i] for i in rows) for w in words}) == 4**3, "uniform rows")

    # Repetition matters when the core is maximized by mass.
    family = (frozenset((0, 1)),) * 3 + (frozenset((2, 3)),)
    mass = {s: Fraction(sum(s <= w for w in family), len(family)) for s in subsets(range(4))}
    core = max(mass, key=lambda s: 2**len(s) * mass[s])
    check(core == family[0] and mass[core] == Fraction(3, 4), "weighted peak")

    # All 3-bit truth tables encoded by one reversal and an upper orthant union.
    for m in range(1, 8):
        for bits in product(range(2), repeat=m):
            sums = [0]
            for x in bits:
                sums.append(sums[-1] + x)
            z = 1 - sums[-1]
            for i in reversed(range(m)):
                check(z + sums[i] == 1 - bits[i], ("complement", bits, i))
                z += bits[i]
            check(z == 1, "decrease boundary")
    for truth in range(256):
        for c in range(8):
            accepted = any((truth >> a) & 1 and a <= c and 1-a <= 1-c for a in range(8))
            check(accepted == bool(truth & (1 << c)), ("orthants", truth, c))
    print("source: GF(4) split, multiplicities, complements and 256 truth tables pass")


def verify_colors():
    # Active partial assignments, including a singleton and overlapping marks.
    witnesses = (((0, 0), (1, 1)), ((0, 2), (1, 0)), ((1, 0), (2, 1)), ((2, 2),))
    q = 3

    def hit_probability(family, blocks):
        total = Fraction()
        for masks in product(range(1 << q), repeat=3):
            if any(masks[i].bit_count() != 1 for i in range(blocks)):
                continue
            if any(all(masks[i] & (1 << c) for i, c in w) for w in family):
                ones = sum(m.bit_count() for m in masks[blocks:])
                total += Fraction((q-1)**(q*(3-blocks)-ones), q**(blocks + q*(3-blocks)))
        return total

    strict = 0
    for family in subsets(witnesses):
        p = [hit_probability(family, i) for i in range(4)]
        check(p == sorted(p), ("one color per vertex", family, p))
        strict += p[0] < p[-1]
    check(strict > 0, "no strict block improvement")

    # q=8, a fixed one-vertex core colored 0, two marks, two unmarked.
    palette = range(1, 8)
    labels = tuple(c for c in product(palette, repeat=4) if c[0] != c[1])
    for positions in subsets(range(4)):
        counts = {}
        for c in labels:
            request = tuple(c[i] for i in sorted(positions))
            counts[request] = counts.get(request, 0) + 1
        check(Fraction(max(counts.values()), len(labels)) <= Fraction(2, 8)**len(positions),
              ("lifted spread", positions))
    check((1, 2, 1, 1) in labels, "singleton collisions must be legal")
    # With a fixed two-vertex rainbow core, compare two requests for the
    # same child and extra set. The upper level subsumes the smaller one.
    maps = tuple(c for c in product(range(4), repeat=5) if c[0] != c[1])
    scores = [int(c[2] != c[3]) + int(c[3] != c[4]) for c in maps]
    losses = []
    for extra in ((2,), (2, 3), (4,)):
        active = {i for i, c in enumerate(maps) if rainbow(c, (0, 1) + extra)}
        missed = [{i for i in active if scores[i] < level} for level in (1, 2)]
        check(missed[0] <= missed[1], "fixed request has nested failures")
        losses.append((missed[1], Fraction(len(missed[1]), len(active))))
    adaptive = set.union(*(a for a, _ in losses))
    check(max(len(a) for a, _ in losses) < len(adaptive), "adaptive choice must be charged")
    check(Fraction(len(adaptive), len(maps)) <= sum(prob for _, prob in losses),
          "conditional request union")
    print(f"colors: 16 block families ({strict} strict), {len(labels)} marked assignments pass")


def verify_lists():
    # Small relaxed parameters so both directional errors are actually visible.
    vertices = range(5)
    colors = tuple(product(range(3), repeat=5))
    cliques = tuple(frozenset(s) for s in combinations(vertices, 4))
    certs = subsets(vertices, 2)
    events = {s: tuple(i for i, c in enumerate(colors) if rainbow(c, s)) for s in certs}
    children = (
        {frozenset(): -1, frozenset((0, 1)): 5, frozenset((1, 2)): 5},
        {frozenset(): 1, frozenset((0, 2)): 4, frozenset((2, 3)): 2},
        {frozenset(): -3, frozenset((3, 4)): 7, frozenset((1, 3)): 0},
        {frozenset(): 0, frozenset((1, 4)): 3, frozenset((2, 3)): 4},
    )

    def gate(a, b, c, d):
        return Fraction(max(a, b) + 3 * min(b, c) + d, 7)

    positive = [gate(*(max(v for s, v in f.items() if s <= k) for f in children))
                for k in cliques]
    negative = [gate(*(max(v for s, v in f.items() if rainbow(color, s)) for f in children))
                for color in colors]
    levels = sorted(set(positive + negative))
    check(len(set(negative)) < len(negative), "ties")
    observed = []
    for budget in (Fraction(0), Fraction(1, 9), Fraction(1, 3), Fraction(2, 3)):
        weights = {}
        for s, indices in events.items():
            def lost(level):
                return Fraction(sum(negative[i] < level for i in indices), len(indices))

            value = max(y for y in levels if lost(y) <= budget)
            check(lost(value) <= budget and all(lost(y) > budget for y in levels if y > value),
                  ("quantile", s, budget))
            weights[s] = value
        under = sum(max(weights[s] for s in certs if s <= k) < y
                    for k, y in zip(cliques, positive, strict=True))
        over = sum(max(weights[s] for s in certs if rainbow(c, s)) > y
                   for c, y in zip(colors, negative, strict=True))
        check(Fraction(over, len(colors)) <= len(certs) * budget, ("union", over))
        observed.append((under, over))
    check(observed[0][0] > 0 and observed[-1][1] > 0, ("directional losses", observed))

    # Exact child witnesses and a nontrivial conditional cost tail, C empty.
    # Uniform 4-subsets of 5 are 5/4-spread. At error zero an edge needs both ends.
    lengths = []
    for k in cliques:
        goal = int({0, 1} <= k)
        lengths.append(min(len(s) for s in certs if s <= k and
                           all(int(colors[i][0] != colors[i][1]) >= goal for i in events[s])))
    check(lengths.count(2) == 3 and lengths.count(0) == 2, ("lengths", lengths))
    check(Fraction(3, 5) <= Fraction(4, 5)**2, "pair probability")
    print(f"lists: (positive losses / 5, negative losses / 243) = {observed}")


def verify_game():
    # Clique 3 versus two colors. Enumerate all inputs to the six-premise
    # triangle gate on its Boolean edge alphabet. Include every negative coloring.
    edges = tuple(combinations(range(4), 2))
    cliques = tuple(frozenset(s) for s in combinations(range(4), 3))
    rows = {k: tuple(int(i in k and j in k) for i, j in edges) for k in cliques}
    cols = [tuple(int(c[i] != c[j]) for i, j in edges) for c in product(range(2), repeat=4)]
    lower = {k: tuple(int(i in k) + int(j in k) for i, j in edges) for k in cliques}

    def signals(graph):
        return tuple(x + 1 for x in graph)

    def conclusion(graph):
        return max([-2] + [0 for a in lower.values() if le(a, signals(graph))])

    for k in cliques:
        check(le(lower[k], signals(rows[k])), "leaf lower label")
        check(conclusion(rows[k]) == 0, "positive game output")
        for g in cols:
            failures = [i for i, (p, q) in enumerate(zip(lower[k], signals(g), strict=True))
                        if p > q]
            check(failures and all(rows[k][i] > g[i] for i in failures), ("edge search", k, g))
            check(conclusion(g) <= -1, "negative game output")
    graphs = tuple(product(range(2), repeat=6))
    for g in graphs:
        for larger in graphs:
            if le(g, larger):
                check(conclusion(g) <= conclusion(larger), ("nonmonotone game", g, larger))
    # Separately verify the actual semantic contradiction with all axiom groups.
    for bits in product(range(2), repeat=4):
        if sum(bits) < 3:
            continue
        for choices in product((1, 2, 3), repeat=4):
            check(any(bits[i] and bits[j] and choices[i] & choices[j] for i, j in edges),
                  ("a Boolean assignment could satisfy every edge", bits, choices))
    print("game: 64 graph inputs, 64 crossed pairs and all feasible selector/color masks pass")


def verify_slabs():
    def branch(x, y):
        return int(x - y >= 1)

    check(branch(0, 0) < branch(1, 0) > branch(1, 1), "both orientations fail")
    # 2(x-y)=1 is feasible over the box. Both LP leaves admit exact certificates.
    check(2 * (Fraction(1, 2) - 0) == 1, "root feasibility")
    for row, cut in (((2, -2, 1), (-1, 1, 0)), ((-2, 2, -1), (1, -1, 1))):
        check(tuple(a + 2*b for a, b in zip(row, cut, strict=True)) == (0, 0, 1),
              ("leaf certificate", row, cut))
    # The promise gap survives padding to the half threshold.
    for h in range(3, 7):
        join = set(range(5, h + 2))

        def edge(i, j):
            return (i < h+2 and j < h+2 and
                    (i in join or j in join or (i-j) % 5 in (1, 4)))

        check(not any(all(edge(i, j) for i, j in combinations(s, 2))
                      for s in combinations(range(2*h), h)), ("padded odd cycle", h))
    check(not any(all(c[i] != c[(i+1) % 5] for i in range(5))
                  for c in product(range(2), repeat=5)), "odd cycle two-colorable")
    # Two comparisons intersect in equality. No two matching entries can
    # belong to a triangle contained in the intersection.
    codes = tuple(sum(1 << i for i in k) for k in combinations(range(8), 4))
    matrix = [[int(not (a-b >= 1 or b-a >= 1)) for b in codes] for a in codes]
    check(sum(map(sum, matrix)) == len(codes) == comb(8, 4), "diagonal size")
    for i, j in combinations(range(len(codes)), 2):
        check(matrix[i][i] and matrix[j][j] and not matrix[i][j] and not matrix[j][i],
              "two-by-two forbidden triangle")
        a, b = codes[i], codes[j]
        check(not le((a, -a), (b, -b)) and not le((b, -b), (a, -a)), "antichain")
    print(f"slabs: two LP leaves, odd-cycle gap, {len(codes)} necessary triangle pieces pass")


def search(values):
    # Negative first-success index, with indices 1,...,m and sentinel m+1.
    m = len(values)
    j = 0
    for power in reversed(range(m.bit_length())):
        e = 1 << power
        check(j % (2*e) == 0, "tag grid")
        if j + e <= m and values[m-j-e]:
            j += e
    return j - (m+1)


def verify_search():
    for m in range(1, 34):
        for cut in range(1, m+2):
            values = [i >= cut for i in range(1, m+1)]
            check(search(values) == -cut, ("binary search", m, cut))
    # Legal tagged tables. Payload can reset whenever a tag increases.
    for e in (1, 2, 4):
        domain = tuple(product(range(0, 16, 2*e), range(3), range(3)))
        for j, a, b in domain:
            for k, c, d in domain:
                if (j, a) <= (k, c) and (j, b) <= (k, d):
                    check((j, min(a, b)) <= (k, min(c, d)), "tagged child")
                    check(j + e * int(a+b >= 2) <= k + e * int(c+d >= 2), "decode")
    # Arbitrary sorted Boolean child truth tables including all-false.
    candidates = (-9, -2, 0, 1, 6)
    for u, v in product(range(1, 4), repeat=2):
        for first, cutoff in product(range(1, len(candidates)+2), range(-5, 6)):
            values = [i >= first for i in range(1, len(candidates)+1)]
            chosen = -search(values)
            outputs = []
            for lam in range(-10, 11):
                direct = any(ok and (lam-u*a)//v >= cutoff
                             for ok, a in zip(values, candidates, strict=True))
                fast = chosen <= len(candidates) and (lam-u*candidates[chosen-1])//v >= cutoff
                check(direct == fast, ("monotone query", u, v, lam, first, cutoff))
                outputs.append(fast)
            check(outputs == sorted(outputs), "combination parameter")
        for b1, b2 in product(range(-3, 4), repeat=2):
            upper = u*b1 + v*b2 + u + v - 1
            for a in candidates:
                check(a <= b1 or (upper-u*a)//v <= b2, ("combination", a, upper))
                check(a <= b1 or -a <= -1-b1, "complementary cut")
        for rhs, bob in product(range(-8, 9), repeat=2):
            check((-((-rhs)//u) - 1 - bob) == (rhs - 1 - u*bob)//u, "division")
    # Store once, query at all grid points. The recovered predicate need
    # only preserve the two bounds, so compare against the row-generated one.
    chains = (((-2, 2), (0, 2), (0, 4)), ((1, -3), (1, 0), (2, 1)))
    for bits in product(range(2), repeat=6):
        rows = [a for chain in chains for a in chain]

        def direct(lam):
            return any(x and le(a, lam) for x, a in zip(bits, rows, strict=True))

        stored = tuple(search([direct(a) for a in chain]) for chain in chains)
        for lam in product(range(-4, 6), repeat=2):
            replay = any(s + sum(le(a, lam) for a in chain) >= 0
                         for s, chain in zip(stored, chains, strict=True))
            check(replay == direct(lam), ("shared threshold", bits, lam))
    print("search: tagged tables, cuts, rounding and 6400 shared-line queries pass")


def main():
    verify_parameters()
    verify_table_and_drop()
    verify_colors()
    verify_lists()
    verify_game()
    verify_slabs()
    verify_search()
    print("PASS seam 42N")


if __name__ == "__main__":
    main()
