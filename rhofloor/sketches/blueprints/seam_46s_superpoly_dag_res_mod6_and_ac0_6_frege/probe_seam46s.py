"""Finite exact checks for Seam 46S. Run from the repository root."""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def crt(a, b):
    return (3 * a + 4 * b) % 6


def gates():
    for a, b in product(range(2), range(3)):
        value = crt(a, b)
        check((value % 2, value % 3) == (a, b), "CRT reconstruction")
    recurrences = wraps = 0
    for word in product(range(2), repeat=5):
        # Includes a negative literal, a repeated input, and an inner OR.
        items = (word[0], 1 - word[1], word[2] | word[3], word[4])
        for mult in product(range(7), repeat=len(items)):
            total = sum(x * m for x, m in zip(items, mult))
            bit = 0
            for x, m in zip(items, mult):
                if m % 2:
                    bit = (bit + x - 2 * bit * x) % 3
            check(crt(bit, total % 3) == total % 6, "odd-list evaluation")
            for p in (2, 3, 6):
                for j in range(p):
                    x = total % p == j
                    z = total % p == (j - 1) % p
                    b = word[1]
                    y = (total + b) % p == j
                    mux = (x and not b) or (z and b)
                    clauses = (b or x or not y, b or not x or y,
                               not b or not y or z, not b or y or not z)
                    check(y == mux and all(clauses), "recurrence or signed clause")
                    recurrences += 1
                    wraps += int(p == 6 and j == 0 and y and b and total >= 11)
    check(wraps > 0, "missing second wrap")
    for i, j, a, b, shift in product(range(6), repeat=5):
        out = a * i + b * j + shift
        check(crt(out % 2, out % 3) == out % 6, "combination")
        for mask in range(64):
            test = sum((mask >> q) % 2 * int(q % 2 == out % 2)
                       * ((1 - (out - q) ** 2) % 3) for q in range(6))
            check(test == (mask >> (out % 6)) % 2, "table indicator")
    for bits in product(range(2), repeat=5):
        group = any(bits[:3])
        delta = any(bits[2:])
        check((group or delta) == any(bits), "overlapping flat merge")
        left, right = any(bits[3:4]), any(bits[4:])
        check(not ((group or left) and (not group or right)) or left or right,
              "cut on grouped OR")
        check((sum(bits) % 6 == 0) == (not any(bits)), "semantic width five")
    check(sum([1] * 6) % 6 == 0, "semantic wrap at six")
    check(2 * 3 % 6 == 0 and all(i % 6 for i in (2, 3)), "zero divisors")
    check(all(any(i % p == 0 for i in (2, 3)) for p in (2, 3)), "split truths")
    print("recurrence instances", recurrences, "six wraps beyond one period", wraps)


def semantic_chain():
    # A directed one-edge graph with charges (1, 0) requires labels 1 and 0.
    inputs = [tuple((i, 1) for i in range(5))]
    inputs.extend(((i, 0), (j, 0)) for i, j in combinations(range(5), 2))
    inputs.extend(((i, 0),) for required in (1, 0) for i in range(5)
                  if i != required)
    full = (1 << 32) - 1
    equations = []
    for clause in inputs:
        truth = failure = 0
        for word in range(32):
            bits = [int((word >> i) % 2 == value) for i, value in clause]
            truth |= int(any(bits)) << word
            failure |= int(sum(bits) % 6 == 0) << word
        check(truth ^ failure == full, "failure equation")
        equations.append((truth, failure))
    prefixes = [0]
    for _, failure in equations:
        prefixes.append(prefixes[-1] | failure)
    check(prefixes[-1] == full, "initial semantic tautology")
    strict = 0
    for i in reversed(range(len(inputs))):
        premise = prefixes[i + 1] & equations[i][0]
        check(premise & ~prefixes[i] == 0, "semantic binary step")
        strict += int(prefixes[i + 1] != prefixes[i])
    check(strict > 1 and prefixes[0] == 0, "empty semantic line")
    print("semantic steps", len(inputs), "strict deletions", strict)


def path_charge():
    # All clauses forbidding one assignment each, resolved by last coordinate.
    n = 10
    dag = {}
    for k in range(n + 1):
        for word in product(range(2), repeat=k):
            dag[word] = frozenset(enumerate(word))
            if k:
                parent = dag[word[:-1]]
                check(len(dag[word] - parent) == 1, "pivot count")
                check(parent <= dag[word], "lost context")
    for word, line in dag.items():
        if len(word) < n:
            branches = [dag[word + (b,)] for b in (0, 1)]
            pivot = {(len(word), b) for b in (0, 1)}
            check(branches[0] ^ branches[1] == pivot and
                  branches[0] & branches[1] == line, "resolution inference")
    fixed = {}
    removed = set()
    costs = []
    for _ in range(5):
        live = {w: line for w, line in dag.items()
                if not any(i in fixed and fixed[i] != x for i, x in line)}
        path = [tuple(fixed.get(i, 0) for i in range(k))
                for k in range(n, n - 4, -1)]
        check(all(w in live for w in path), "nonlive path")
        common = set.intersection(*(set(live[w]) for w in path))
        common = {(i, x) for i, x in common if i not in fixed}
        check(bool(common), "no common predicate")
        i, x = max(common)
        fixed[i] = 1 - x
        charged = {w for w, line in live.items() if (i, x) in line}
        check(charged.isdisjoint(removed), "double charge")
        check(any(w in charged and len(w) == n for w in live), "no long line")
        removed.update(charged)
        costs.append(len(charged))
        check(set(path) <= charged, "segment not removed")
    check(len(costs) == 5 and min(costs) >= 4, "short segment")
    print("persistent path charges", costs)


def xor_closure(values):
    span = {0: ()}
    for i, x in enumerate(values):
        if x not in span:
            span.update({y ^ x: indices + (i,) for y, indices in list(span.items())})
    return span


def prism_circulations():
    # Two oriented triangles, then the three matching edges from left to right.
    for a, b, c, f in product(range(5), repeat=4):
        top = (a, b, c)
        bottom = tuple((f - j) % 5 for j in top)
        cross = tuple((top[i - 1] - top[i]) % 5 for i in range(3))
        yield top + bottom + cross


def correction():
    # H is a 13-rung circular ladder. G adds a triangle at every vertex.
    length = 13
    edges = []
    prisms = []
    for i in range(length):
        base = 6 * i
        prisms.append(tuple(range(len(edges), len(edges) + 9)))
        for offset in (0, 3):
            for j in range(3):
                edges.append((base + offset + j, base + offset + (j + 1) % 3))
        for j in range(3):
            edges.append((base + j, base + 3 + j))
    rail = []
    for i in range(length):
        rail.append(len(edges))
        for j in range(6):
            edges.append((6 * i + j, 6 * ((i + 1) % length) + j))
    vertices = range(6 * length)
    check(all(sum(v in edge for edge in edges) == 5 for v in vertices), "degree")
    circ = list(prism_circulations())
    check(len(set(circ)) == 625, "prism dimension")
    for z in circ:
        for i in range(3):
            check((z[i] - z[(i - 1) % 3] + z[6 + i]) % 5 == 0, "left triangle")
            check((z[3 + i] - z[3 + (i - 1) % 3] - z[6 + i]) % 5 == 0,
                  "right triangle")

    seed = 47
    rows = []
    for _ in edges:
        row = []
        for _ in range(5):
            seed = (1103515245 * seed + 12345) % (1 << 31)
            row.append((seed >> 21) % 8)
        rows.append(row)
    weights = [sum((x >> bit) & 1 for row in rows for x in row) for bit in range(3)]
    check(all(4 * w > 5 * len(edges) and 4 * w < 15 * len(edges)
              for w in weights), "row density")

    def change(indices, labels):
        out = 0
        for e, j in zip(indices, labels):
            out ^= rows[e][j] ^ rows[e][0]
        return out

    # For every prism verify the span implication of the mixed differences.
    changes = []
    for block in prisms:
        delta = [change(block, z) for z in circ]
        span = xor_closure(delta)
        check(all((x ^ rows[e][0]) in span for e in block for x in rows[e]),
              "individual changes outside circulation span")
        changes.append(delta)

    batches = []
    unused = iter(range(9))
    for _ in range(3):
        basis = []
        stored = []
        for _ in range(3):
            i = next(unused)
            span = xor_closure(basis)
            j = next(j for j, x in enumerate(changes[i]) if x not in span)
            basis.append(changes[i][j])
            stored.append(tuple(zip(prisms[i], circ[j])))
        recipes = xor_closure(basis)
        check(len(recipes) == 8, "rank deficient batch")
        batches.append((stored, recipes))

    hidden = list(combinations(range(4), 2))
    route = rail[9:12]
    fixed = [0] * len(edges)
    fixed[route[0]] = 4  # Unit path from placement 1 to placement 0.
    baseline = change(range(len(edges)), fixed)
    seen_before = set()
    seen_after = set()
    cancellations = mixed = defects = 0
    residuals = set()
    for y in product(range(5), repeat=len(hidden)):
        labels = fixed.copy()
        expected = [0] * len(vertices)
        expected[6 * 10] = 1
        expected[6 * 9] = -1
        totals = [4, 0, 0]
        for (a, b), value in zip(hidden, y):
            expected[6 * (9 + a)] += value
            expected[6 * (9 + b)] -= value
            for i in range(a, b):
                totals[i] += value
        mixed += int(max(totals) >= 10)
        for i, e in enumerate(route):
            labels[e] = totals[i] % 5
        seen_before.add(change(range(len(edges)), labels))
        for e, (stored, recipes) in zip(route, batches):
            target = rows[e][fixed[e]] ^ rows[e][labels[e]]
            chosen = recipes[target]
            cancellations += int(len(chosen) >= 2)
            for j in chosen:
                for index, value in stored[j]:
                    labels[index] = value
        actual = [0] * len(vertices)
        for (a, b), value in zip(edges, labels):
            actual[a] += value
            actual[b] -= value
        check(all((x - z) % 5 == 0 for x, z in zip(actual, expected)), "imbalance")
        defects += int(all((x - int(v == 60)) % 5 == 0
                           for v, x in enumerate(actual) if v != 54))
        after = change(range(len(edges)), labels)
        check(after == baseline, "parity cancellation")
        seen_after.add(after)
        residuals.add((after & 1) ^ (labels[route[1]] == 3))
    check(len(seen_before) == 8 and len(seen_after) == 1, "vacuous correction")
    check(residuals == {0, 1} and cancellations and mixed and defects == 125,
          "residual, overlap, or defect count")
    print("K4 assignments", 5 ** len(hidden), "row weights", weights,
          "syndromes", len(seen_before), "->", len(seen_after),
          "multi-circulation corrections", cancellations, "double wraps", mixed)


def restriction_obstruction():
    def parity(a, b):
        return (a & b).bit_count() % 2

    directions = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 64), 2)}
    check(len(directions) == 651, "binary planes")
    rows = [a for a in range(64) if 2 <= a.bit_count() <= 4]
    masks = []
    for a, b in combinations(rows, 2):
        values = tuple(parity(a, x) + 2 * parity(b, x) for x in range(64))
        mask = sum(1 << i for i, (u, v, _) in enumerate(sorted(directions))
                   if values[u] and values[v] and values[u] != values[v])
        masks.append((mask, values))
    remaining = (1 << len(directions)) - 1
    family = []
    while remaining:
        cover, val = max(masks, key=lambda item: (item[0] & remaining).bit_count())
        check(remaining & cover, "uncovered plane")
        remaining &= ~cover
        family.append(val)
    for plane in directions:
        indices = (0,) + plane
        val = next(q for q in family if len({q[i] for i in indices}) == 4)
        for offset in range(64):
            check({val[i ^ offset] for i in indices} == set(range(4)), "affine coset")
    # Intersection of a genuine binary and ternary condition.
    image = [x for x in range(64) if parity(x, 23) == 1 and x.bit_count() % 3 == 0]
    check(4 < len(image) < 32, "mixed image")
    check(any(len({val[x] for x in image}) == 4 for val in family), "mixed image hit")
    # The lifted clause excludes exactly those complete patterns failing downstairs.
    forbidden = {tuple(z for a in triple for z in (a, a))
                 for triple in product(range(2), repeat=3)}
    for raw in product(range(2), repeat=6):
        block = [a ^ b for a, b in zip(raw[::2], raw[1::2])]
        check((raw not in forbidden) == any(block), "XOR lift")
        if not any(raw[1::2]):
            check((raw not in forbidden) == any(raw[::2]), "lifted restriction")
    print("dense clause family", len(family), "planes", len(directions),
          "affine translations", 64, "mixed image", len(image))


def degree_obstruction():
    # Five inputs, each with five possible labels, embedded by 25 one-hot bits.
    # An additive character factors into unary signs. Its mixed differences
    # have top order exactly the number of nonconstant unary factors.
    t = 5
    low = sum(comb(t, i) * 30 ** i * 2 ** (t - i) for i in range(2))
    check(2 * low < 1 << (5 * t), "half-density obstruction")
    check(sum(comb(t, i) * 4 ** i for i in range(3)) < 5 ** t, "dimension gap")
    factors = (6, 11, 13, 21, 29)
    witness = [next(i for i in range(1, 5) if (row >> i ^ row) & 1)
               for row in factors]
    coeff = 0
    for bits in product(range(2), repeat=t):
        score = sum((row >> (bit * j)) & 1
                    for row, bit, j in zip(factors, bits, witness))
        coeff += (-1) ** (t - sum(bits) + score)
    check(coeff % 3 != 0, "mixed differences")
    q, m = 9, 100
    wrong = sum(comb(m, i) for i in range(m + 1)
                if (((2 * i - m + 4) % q - 4) - m) % 2)
    error = Fraction(wrong, 1 << m)
    check(Fraction(2, 5) < error < Fraction(3, 5), "signed decoder")
    check((4 + 1 + 4) % 9 - 4 == -4, "sign join")
    print("degree-five difference mod three", coeff % 3, "signed failure", error)


def ternary_rank(rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = tuple(a * v[j] % 3 for a in v)
                break
            v = [(a - v[j] * b) % 3 for a, b in zip(v, pivots[j])]
    return len(pivots)


def rank_reduction():
    # V has a coordinate per four-bit pattern, W is the sum-zero hyperplane.
    # Each pattern projection has rank one on W, total 16 > dim W = 15.
    patterns = list(product(range(2), repeat=4))
    def restrict_basis(vectors, support):
        return [[a if pat in support else 0 for pat, a in zip(patterns, vec)]
                for vec in vectors]

    # Columns for the basis of W are differences from the last unit.
    basis = [[int(i == j) for j in range(15)] + [2] for i in range(15)]
    check(ternary_rank(basis) == 15, "hyperplane")
    check(sum(ternary_rank(restrict_basis(basis, {p})) for p in patterns) == 16,
          "rank excess")
    half = {p for p in patterns if p[0]}
    check(ternary_rank(basis + restrict_basis(basis, half)) == 16,
          "the first projector must leave W")
    alive = {p for p in patterns if any(p)}
    ranks = [len(alive)]
    while alive:
        def detected(q):
            return {p for p in alive if sum(x * y for x, y in zip(q, p)) % 3}

        q = max(patterns, key=lambda v: len(detected(v)))
        hits = detected(q)
        old_rank = ternary_rank(restrict_basis(basis, alive))
        gain = ternary_rank(restrict_basis(basis, hits))
        check(old_rank == len(alive) and gain == len(hits), "projector image rank")
        check(2 * gain >= old_rank, "rank gain")
        for p in alive:
            score = sum(x * y for x, y in zip(q, p))
            check((1 - score * score) % 3 == int(p not in hits), "field factor")
        alive -= hits
        ranks.append(len(alive))
    check(len(ranks) > 2 and ranks[-1] == 0, "OR rank iterations")
    print("OR stack ranks", ranks)


def main():
    gates()
    semantic_chain()
    path_charge()
    correction()
    restriction_obstruction()
    degree_obstruction()
    rank_reduction()
    print("seam46s exact checks passed")


if __name__ == "__main__":
    main()
