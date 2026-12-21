"""Exact finite diagnostics. The dimension-free arguments are in SEAM_REPORT.md."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb


def check(got, expected):
    if got != expected:
        raise RuntimeError((got, expected))


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def defect():
    # Every marginal with a giant on K4, including a cut isolating one vertex.
    vertices = tuple(range(4))
    edges = tuple(combinations(vertices, 2))
    ids = tuple(range(len(edges)))
    assignments = tuple(product(range(2), repeat=len(edges)))
    laws = {}
    for closed in subsets(ids):
        parts = [{i} for i in vertices]
        for j, (u, v) in enumerate(edges):
            if j in closed:
                continue
            touched = [a for a in parts if u in a or v in a]
            parts = [a for a in parts if a not in touched]
            parts.append(set.union(*touched))
        giant = max(parts, key=len)
        if 2 * len(giant) <= len(vertices):
            continue
        for root in sorted(giant):
            counts = Counter()
            for bits in assignments:
                boundary = tuple(sum(x for e, x in zip(edges, bits)
                                     if i in e) % 2 for i in vertices)
                if boundary == tuple((i == 0) ^ (root == i) for i in vertices):
                    counts[tuple(bits[j] for j in closed)] += 1
            check(sum(counts.values()), 8)
            check(laws.setdefault(closed, counts), counts)
        for small in subsets(closed):
            projected = Counter()
            for pattern, mult in counts.items():
                projected[tuple(pattern[closed.index(j)] for j in small)] += mult
            check(projected, laws[small])
    cut = laws[0, 1, 2]
    return len(laws), len(cut), tuple(sorted(sum(k) for k in cut))


def rank(rows, prime):
    basis = {}
    for row in rows:
        v = tuple(x % prime for x in row)
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                basis[i] = tuple(y * pow(x, -1, prime) % prime for y in v)
                break
            v = tuple((a - x * b) % prime for a, b in zip(v, basis[i]))
    return len(basis)


# One fair bit per block. Q is ternary on a pair, P is binary on a pair.
SCORES = {'Q': (4, 4, 0, 0), 'P': (0, 0, 3, 3),
          'X': (1, 0, 0, 0), 'Y': (0, 0, 1, 0)}
IDS = tuple(range(4))
STATES = tuple(product(range(2), repeat=len(IDS)))


def open_ranks(keys, closed):
    return tuple(rank([tuple(SCORES[k][i] for i in IDS if i not in closed)
                      for k in keys], p) for p in (2, 3))


@lru_cache(None)
def closure(keys):
    total = sum(open_ranks(keys, ()))
    values = {a: total - sum(open_ranks(keys, a)) - len(a)
              for a in subsets(IDS)}
    top = max(values.values())
    union = tuple(sorted(set().union(*(a for a in values if values[a] == top))))
    check(values[union], top)
    return union


def score(key, bits):
    return sum(a * x for a, x in zip(SCORES[key], bits)) % 6


def decorate(keys, bits):
    return (tuple(score(k, bits) for k in keys),
            tuple(bits[i] for i in closure(keys)))


def walk(order):
    # Decorated leaves are indexed canonically, independently of replay order.
    leaves = Counter()

    def visit(keys, choices, probability, stages):
        if not stages:
            final = tuple(sorted(keys))
            check(len({decorate(final, x) for x in choices}), 1)
            leaves[final, decorate(final, choices[0])] += probability
            return
        key = stages[0]
        tail = stages[1:]
        if key == 'p' or key == 'y':
            first = 'Q' if key == 'p' else 'X'
            check(len({score(first, x) for x in choices}), 1)
            if not score(first, choices[0]):
                visit(keys, choices, probability, tail)
                return
            key = key.upper()
        new = keys + (key,)
        check(set(closure(keys)) <= set(closure(new)), True)
        groups = {}
        for x in choices:
            groups.setdefault(decorate(new, x), []).append(x)
        b, t = open_ranks(new, closure(new))
        mass = F(1, 2 ** (len(closure(new)) + b) * 3 ** t)
        denominator = sum(mass for group in groups)
        for group in groups.values():
            visit(new, group, probability * mass / denominator, tail)

    visit((), STATES, F(1), order)
    check(sum(leaves.values()), 1)
    return leaves


def replay():
    forward, reverse = walk('QpXy'), walk('XyQp')
    check(set(forward), set(reverse))
    ratios = [forward[i] / reverse[i] for i in forward]
    return len(forward), min(ratios), max(ratios), sum(
        abs(forward[i] - reverse[i]) for i in forward) / 2


def distribution(blocks):
    counts = Counter({0: 1})
    for row, output in blocks:
        support = (0,) + row
        if output:
            support = tuple(sum(row) - x for x in support)
        updated = Counter()
        for s, n in counts.items():
            for a in support:
                updated[(a + s) % 6] += n
        counts = updated
    return counts


def greedy(rows, bits):
    chosen = []
    rest = list(range(len(rows)))
    law = distribution([])
    while True:
        for i in rest:
            cand = distribution([(rows[j], bits[j]) for j in chosen + [i]])
            if len(cand) > len(law):
                chosen.append(i)
                rest.remove(i)
                law = cand
                break
        else:
            break
    if len(chosen) > 5:
        raise RuntimeError("support chain")
    floor = F(min(law.values()), sum(law.values()))
    for change in product(range(2), repeat=len(rest)):
        new = list(bits)
        for j, x in zip(rest, change):
            new[j] = x
        updated = distribution(zip(rows, new))
        check(set(updated), set(law))
        if F(min(updated.values()), sum(updated.values())) < floor:
            raise RuntimeError("convolution")
    return len(chosen), len(law), floor


def atoms():
    first = greedy([(1, 1, 1)] * 8, (0, 1) * 4)
    second = greedy([(2, 2, 2), (4, 0, 2), (2, 0, 0), (0, 2, 4)], (1, 0, 1, 1))
    third = greedy([(3, 0, 0)] * 5, (1,) * 5)
    return first, second, third


def checkpoint(bits):
    # Zero denotes a low right checkpoint. Evaluate all gap budgets in units n/16.
    low = [i for i, v in enumerate(bits) if not v]
    cuts = sorted(set([0, len(bits) - 1] + low))
    blocks = list(zip(cuts, cuts[1:]))
    prices = []
    for start, end in blocks:
        if end == start + 1:
            prices.append(1)
        else:
            high = [i for i in range(start, end + 1) if bits[i]]
            check(high, list(range(high[0], high[-1] + 1)))
            prices.append(2 + high[0] - start + end - high[-1])
    if not low:
        right = 1
    else:
        right = 2 + int(low[0] != 0) + int(low[-1] != len(bits) - 1)
    return max(prices), right


def pebble():
    catalogue = Counter(checkpoint(w) for w in product(range(2), repeat=9))
    # The connector constants and the expander union bound with e < 3.
    scale = F(2, 128) + F(1, 32)
    fail = 4 - 256 // 32
    ratio = F(16 * 3 ** 2, 2 ** 14)
    return (max(k[0] for k in catalogue), max(k[1] for k in catalogue),
            catalogue[4, 4], sum(catalogue.values()), scale, fail, ratio / (1 - ratio))


def product_poly(a, b):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            key = tuple(sorted(i + j))
            out[key] = (out[key] + x * y) % 3
    return {i: x for i, x in out.items() if x}


def lift(m):
    # One chosen active form in each of m planes. Compare first jets with lifts.
    f = {(): 1}
    for i in range(1, m + 1):
        f = product_poly(f, {(i,): 1, (0,): 1})
    levels = Counter(t.count(0) for t in f)
    check(tuple(levels[i] for i in range(m + 1)),
          tuple(comb(m, j) for j in range(m + 1)))
    return levels[0] + levels[1], levels[2], len(f)


def derivative(poly, vector):
    result = Counter()
    for term, coefficient in poly.items():
        for i, letter in enumerate(term):
            key = term[:i] + term[i + 1:]
            result[key] = (result[key] + coefficient * vector[letter]) % 3
    return {k: v for k, v in result.items() if v}


def flag(r):
    # Arbitrarily many terms in later row variables are annihilated.
    direction = (1, 1) + (0,) * r
    p = {(0,): 2, (1,): 2}
    g = {tuple(range(2, r + 2)): 1}
    h = product_poly({(0,): 1, (1,): 2}, g)
    f = product_poly(p, g)
    combined = {k: (f[k] + h[k]) % 3 for k in f}
    check(derivative(combined, direction), g)
    check(derivative(h, direction), {})
    check(derivative({(0, 0) + tuple(range(2, r + 1)): 1}, direction).get(
        tuple(range(2, r + 2)), 0), 0)
    return len(direction), sum(combined.values())


def planes():
    # Boundary sizes in the higher-cofactor criterion and Koszul degree margins.
    margins = []
    for sizes in ((2,), (2, 2, 2), (3, 4, 3), (4, 5, 7, 6)):
        e = min(sizes) - 1
        margins.append(min(2 * (1 + sum(s - 1 for s in selected))
                           - e - sum(selected)
                           for selected in subsets(sizes) if selected))
    needs = tuple(a * j + q * a ** (j - 1)
                  for a, j, q in ((2, 1, 0), (3, 2, 4), (4, 3, 5), (5, 4, 2)))
    return tuple(margins), needs, tuple(lift(m) for m in (2, 5, 9)), flag(17)


def residue(t):
    values = tuple(sum(comb(t, j) for j in range(i, t + 1, 6)) for i in range(6))
    check(sum(values), 2 ** t)
    # Sixth roots satisfy z^2 = z - 1. Compute squared norm by conjugation.
    u, v = 0, 0
    for value in reversed(values):
        u, v = value - v, u + v
    check(u * u + u * v + v * v, 3 ** t)
    excess = 6 * max(values) - 2 ** t
    if 4 * excess ** 2 < 3 ** t:
        raise RuntimeError("uniformity")
    return values, F(excess, 2 ** t)


def gadget():
    s = 10007
    n = s * (s ** 2 - 1)
    length = (n ** 3 - 1).bit_length()
    capacity = 2 ** length // n
    if capacity <= length or (s - 1) // 2 <= 48 ** 2:
        raise RuntimeError("group parameters")
    if (23 ** 24) * 2 >= 24 ** 24:
        raise RuntimeError("decay")
    check(4096 // 8 // 24, 21)
    return (length, (s - 1) // 2, residue(3), residue(5),
            tuple(residue(2 * q + 1)[1] for q in (4, 8, 16)))


def coset():
    # Condition a long CRT sum of first bits on residue r. The second query
    # shares most terms with that sum, leaving a short or mixed representative.
    m = 769
    diagnostics = []
    for kind in ('short', 'mixed', 'long'):
        counts = {(0, 0): 1}
        for i in range(m):
            out = i % 2
            if kind == 'short':
                coeff = int(i == 0)
            elif kind == 'mixed':
                coeff = 3 * int(i == 0) + 4 * (i % 2)
            else:
                coeff = i % 2
            newer = Counter()
            for (x, y), n in counts.items():
                for bit, mult in ((out, 3), (1 - out, 1)):
                    newer[(x + bit) % 6, (y + (1 + coeff) * bit) % 6] += mult * n
            counts = newer
        check(sum(counts.values()), 4 ** m)
        positive = 0
        for r in range(6):
            total = sum(counts.get((r, j), 0) for j in range(6))
            if abs(6 * total - 4 ** m) * 2 ** 50 > 4 ** m:
                raise RuntimeError("old score law")
            for z in range(6):
                n = counts.get((r, (r + z) % 6), 0)
                expected = {'short': (9, 3, 0, 0, 0, 0),
                            'mixed': (3, 1, 3, 1, 3, 1),
                            'long': (2, 2, 2, 2, 2, 2)}[kind][z]
                if abs(12 * n - expected * total) * 2 ** 30 > total:
                    raise RuntimeError("shifted atom")
                if n:
                    positive += 1
                    if n * 2 ** 21 < total:
                        raise RuntimeError("attained atom")
        diagnostics.append(positive)
    return tuple(diagnostics)


def witness():
    return dict(giant=defect(), replay=replay(), atoms=atoms(), price=pebble(),
                planes=planes(), group=gadget(), coset=coset())


EXPECTED = dict(
    giant=(54, 4, (1, 1, 1, 3)),
    replay=(11, F(2, 3), F(4, 3), F(1, 6)),
    atoms=((5, 6, F(9, 1024)), (2, 3, F(1, 4)), (1, 2, F(1, 4))),
    price=(4, 4, 99, 512, F(3, 64), -4, F(9, 1015)),
    planes=((1, 1, 1, 1), (2, 18, 92, 270),
            ((3, 1, 4), (6, 10, 32), (10, 36, 512)), (19, 1)),
    group=(120, 5003, ((1, 3, 3, 1, 0, 0), F(5, 4)),
           ((1, 5, 10, 10, 5, 1), F(7, 8)),
           (F(61, 128), F(4921, 32768), F(32285041, 2147483648))),
    coset=(12, 36, 36))


def data_checks():
    record = witness()
    checks = {
        "giant-laws": lambda d: d["giant"][:2] == (54, 4),
        "cut-charge": lambda d: d["giant"][2] == (1, 1, 1, 3),
        "replay-leaves": lambda d: d["replay"][0] == 11,
        "ratios": lambda d: d["replay"][1:3] == (F(2, 3), F(4, 3)),
        "variation": lambda d: d["replay"][3] == F(1, 6),
        "strict-growth": lambda d: all(n < s for n, s, mass in d["atoms"]),
        "support-mass": lambda d: all(4 ** n * mass >= 1 for n, s, mass in d["atoms"]),
        "intervals": lambda d: d["price"][:4] == (4, 4, 99, 512),
        "connector": lambda d: d["price"][4] <= F(1, 16) and d["price"][5] < 0,
        "expander": lambda d: d["price"][6] < 1,
        "degree": lambda d: min(d["planes"][0]) > 0,
        "codimension": lambda d: d["planes"][1] == (2, 18, 92, 270),
        "jet": lambda d: all(b == comb(a - 1, 2) and c == 2 ** (a - 1)
                             for a, b, c in d["planes"][2]),
        "derivative": lambda d: d["planes"][3] == (19, 1),
        "orbit": lambda d: d["group"][:2] == (120, 5003),
        "unit": lambda d: d["group"][2][0].count(0) == 2,
        "bias": lambda d: d["group"][4] == EXPECTED["group"][4],
        "cosets": lambda d: d["coset"] == (12, 36, 36),
    }
    cases = {}

    def damage(label, expected, field, path, replacement):
        def change(t, where):
            if not where:
                return replacement
            values = list(t)
            values[where[0]] = change(t[where[0]], where[1:])
            return tuple(values)
        altered = record.copy()
        altered[field] = change(record[field], path)
        cases[label] = expected, altered

    damage("drop-marginal", "giant-laws", "giant", (0,), 53)
    damage("even-cut", "cut-charge", "giant", (2, 0), 0)
    damage("merge-leaves", "replay-leaves", "replay", (0,), 10)
    damage("reverse-denominator", "ratios", "replay", (1,), F(3, 2))
    damage("assume-exact-order", "variation", "replay", (3,), 0)
    damage("redundant-summand", "strict-growth", "atoms", (0, 0), 6)
    damage("thin-atom", "support-mass", "atoms", (1, 2), F(1, 32))
    damage("third-fringe", "intervals", "price", (1,), 5)
    damage("loose-chain", "connector", "price", (4,), F(1, 8))
    damage("few-neighbors", "connector", "price", (5,), 0)
    damage("bad-union", "expander", "price", (6,), 1)
    damage("top-obstruction", "degree", "planes", (0, 1), 0)
    damage("lost-constraint", "codimension", "planes", (1, 2), 91)
    damage("omit-second-jet", "jet", "planes", (2, 1, 1), 0)
    damage("erase-pivot", "derivative", "planes", (3, 1), 0)
    damage("small-orbit", "orbit", "group", (1,), 2)
    damage("extra-residue", "unit", "group", (2, 0, 4), 1)
    damage("zero-bias", "bias", "group", (4, 1), 0)
    damage("uniform-short", "cosets", "coset", (0,), 36)
    # The fringe negative control represents exactly one additional gap.
    check(cases["third-fringe"][1]["price"][1] - record["price"][1], 1)
    return record, checks, cases


if __name__ == '__main__':
    # Keep error diagnostics short and stable under temporary working paths.
    import sys
    sys.tracebacklimit = 1
    values, tests, cases = data_checks()
    check(values, EXPECTED)
    for name, predicate in tests.items():
        check(predicate(values), True)
    for label, (name, candidate) in cases.items():
        check(next((k for k, pred in tests.items() if not pred(candidate)), None), name)
    for name, value in values.items():
        print(name, value)
    print("targeted", len(cases))
