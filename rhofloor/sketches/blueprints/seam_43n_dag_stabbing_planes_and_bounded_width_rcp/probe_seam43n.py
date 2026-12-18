"""Finite checks for Seam 43N. No optimization-sensitive checks or floating point."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from typing import NamedTuple


def check(test, message):
    if not test:
        raise ArithmeticError(message)


def subsets(items):
    items = tuple(items)
    for size in range(len(items) + 1):
        for group in combinations(items, size):
            yield frozenset(group)


class Atom(NamedTuple):
    weights: tuple
    rhs: int

    def holds(self, row):
        check(len(row) == len(self.weights), "arity")
        return sum(a * x for a, x in zip(self.weights, row)) >= self.rhs

    def scale(self, factor):
        check(factor > 0, "positive multiplier")
        return Atom(tuple(factor * a for a in self.weights), factor * self.rhs)

    def opposite(self):
        return Atom(tuple(-a for a in self.weights), 1 - self.rhs)

    def divide(self, d):
        check(d > 0 and all(a % d == 0 for a in self.weights), "division")
        return Atom(tuple(a // d for a in self.weights), -((-self.rhs) // d))


def combination(terms):
    terms = [(a.scale(c)) for c, a in terms]
    check(terms and len({len(a.weights) for a in terms}) == 1, "combination")
    return Atom(tuple(map(sum, zip(*(a.weights for a in terms)))), sum(a.rhs for a in terms))


def evaluate(line, bits):
    return any(a.holds(bits) for a in line)


def semantic(premises, result, cube):
    check(len(premises) <= 2, "semantic fan-in")
    for bits in cube:
        if all(evaluate(line, bits) for line in premises):
            check(evaluate(result, bits), ("unsound step", premises, result, bits))


def proof_checks():
    # SP on 2x=1. Verify each LP certificate and its contextual R(CP) replay.
    lo = Atom((2,), 1)
    hi = Atom((-2,), -1)
    pos = Atom((1,), 1)
    neg = pos.opposite()
    cube = ((0,), (1,))
    check(all(sum(a.holds(x) for a in (pos, neg)) == 1 for x in cube), "split")
    check(lo.holds((Fraction(1, 2),)) and hi.holds((Fraction(1, 2),)), "LP root")
    for axiom, split in ((lo, neg), (hi, pos)):
        bottom = combination(((1, axiom), (2, split)))
        check(bottom == Atom((0,), 1), "LP leaf combination")
        context = split.opposite()
        semantic((), (split, context), cube)
        semantic(((axiom,),), (axiom, context), cube)
        semantic(((axiom, context), (split, context)), (bottom, context), cube)
        semantic(((bottom, context),), (context,), cube)
        check(axiom.divide(2) == context, "signed division")
    semantic(((pos,), (neg,)), (), cube)

    # Materialize the two combinations for D with code difference x4-x5.
    cube = tuple(product((0, 1), repeat=6))
    units = [tuple(int(i == j) for j in range(6)) for i in range(6)]
    low = [Atom(u, 0) for u in units]
    high = [Atom(tuple(-a for a in u), -1) for u in units]
    axiom = Atom((1, 1, 1, 1, 0, 0), 1)
    one = Atom(units[3], 1)
    zero = one.opposite()
    p = (1 << 193) + 9
    left = combination(((p, axiom), (p, low[1]), (3 * p, low[2]),
                        (9 * p, zero), (1, low[4]), (1, high[5])))
    right = combination(((p, high[0]), (2 * p, high[1]), (4 * p, high[2]),
                         (8 * p, one), (1, high[4]), (1, low[5])))
    check(left.weights == (p, 2 * p, 4 * p, -8 * p, 1, -1), "D")
    check(right.weights == tuple(-a for a in left.weights), "-D")
    slack = combination(((p - 2, low[0]), (p - 2, high[0])))
    left, right = [combination(((1, a), (1, slack))) for a in (left, right)]
    check(left.rhs == right.rhs == 1, "relaxation")
    semantic(((axiom,),), (left, one), cube)
    semantic((), (right, zero), cube)
    semantic(((left, one), (right, zero)), (left, right), cube)
    for x in cube:
        check(evaluate((left, right), x) == (any(x[:4]) or x[4] != x[5]), "matching")
    paths = 1
    original = left
    for _ in range(24):
        a, b = left.scale(2), left.scale(3)
        semantic(((left, right),), (a, right), cube)
        semantic(((left, right),), (b, right), cube)
        left = combination(((1, a), (1, b)))
        semantic(((a, right), (b, right)), (left, right), cube)
        paths *= 2
    check(left == original.scale(5 ** 24), "diamond arithmetic")
    print("SP leaves=2 R(CP) width=2 paths=", paths)


def separator_checks():
    # Derive a target literal from A1 or ... or Aw and Ai -> target.
    # Replay the discharged branches with repeated surrounding contexts.
    cases = 0
    for w in range(2, 6):
        cube = tuple(product((0, 1), repeat=w + 1))
        atoms = [Atom(tuple(int(i == j) for i in range(w + 1)), 1)
                 for j in range(w + 1)]
        target = atoms[-1]
        for context in ((), (target,), (atoms[0], atoms[0])):
            pending = tuple(atoms[:-1]) + context
            for pivot in atoms[:-1]:
                branch = (target, pivot.opposite()) + context
                semantic(((pivot,), branch), (target,) + context, cube)
                trimmed = list(pending)
                trimmed.remove(pivot)
                result = tuple(trimmed) + (target,) + context
                semantic((pending, branch), result, cube)
                pending = tuple(dict.fromkeys(result)) if not context else result
                cases += 1
            semantic((pending,), (target,) + context, cube)
    # Undirected bags of a diamond chain. The endpoints are shared between bags.
    bags = []
    for stage in range(24):
        pair = {("a", stage), ("b", stage)}
        bags.extend((pair | {("end", stage)}, pair | {("end", stage + 1)}))
        for side in pair:
            for end in (("end", stage), ("end", stage + 1)):
                check(any({side, end} <= bag for bag in bags), "missing edge")
    for v in set.union(*bags):
        where = [j for j, bag in enumerate(bags) if v in bag]
        check(len(where) == max(where) - min(where) + 1, "bag connectivity")
    check(max(map(len, bags)) == 3, "treewidth witness")
    print("separator cuts=", cases, "diamond bags=", len(bags))


def exclusion(weights, lo, hi):
    return (Atom(tuple(-a for a in weights), 1 - lo), Atom(tuple(weights), hi + 1))


def tseitin():
    edges = list(combinations(range(4), 2))
    cube = tuple(product((0, 1), repeat=len(edges)))
    charges = (1, 0, 1, 1)
    total = (0,) * len(edges)
    prior = {}
    parity = 0
    count = 0

    def infer(premises, result):
        nonlocal count
        check(len(result) <= 2, "width two")
        semantic(premises, result, cube)
        count += 1
        return result

    def merge(weights, start, parts):
        ans = parts[0]
        for offset, part in enumerate(parts[1:], 1):
            ans = infer((ans, part), exclusion(weights, start, start + offset))
        return ans

    for i, charge in enumerate(charges):
        star = tuple(int(i in edge) for edge in edges)
        idx = [j for j, used in enumerate(star) if used]
        degree = len(idx)
        radix = 1 << degree
        encoding = tuple(radix * a + ((1 << idx.index(j)) if a else 0)
                         for j, a in enumerate(star))
        local = {}
        for v in range(degree + 1):
            if v % 2 == charge:
                continue
            parts = []
            for code in range(radix):
                coeff = [0] * len(edges)
                for r, j in enumerate(idx):
                    coeff[j] = 1 - 2 * ((code >> r) & 1)
                forbid = Atom(tuple(coeff), 1 - code.bit_count())
                z = radix * v + code
                premises = ((forbid,),) if code.bit_count() == v else ()
                parts.append(infer(premises, exclusion(encoding, z, z)))
            block = merge(encoding, radix * v, parts)
            local[v] = infer((block,), exclusion(star, v, v))
        prev = total
        total = tuple(a + b for a, b in zip(prev, star))
        radix = degree + 1
        encoding = tuple(radix * a + b for a, b in zip(total, star))
        parity ^= charge
        current = {}
        for u in range(sum(total) + 1):
            if u % 2 == parity:
                continue
            parts = []
            for j in range(radix):
                source = local.get(j, prior.get(u - j))
                if source is None:
                    check(u - j < 0 or u - j > sum(prev) or i == 0, "source")
                z = radix * u + j
                parts.append(infer((source,) if source else (), exclusion(encoding, z, z)))
            block = merge(encoding, radix * u, parts)
            current[u] = infer((block,), exclusion(total, u, u))
        prior = current
    check(parity == 1 and set(total) == {2}, "odd charge")
    parts = [prior[v] if v in prior else infer((), exclusion(total, v, v))
             for v in range(sum(total) + 1)]
    infer((merge(total, 0, parts),), ())
    print("Tseitin K4 Boolean-semantic steps=", count, "assignments=", len(cube))


def moment_and_lift():
    # A small exact ANOVA check. The asymptotic high-moment parameters are separate.
    colors = range(4)
    ground = range(5)
    indices = [(frozenset(pair), i) for pair in combinations(ground, 2) for i in pair]
    # Two types of request, sometimes permitting singleton collisions.
    def succeeds(y, pair, i):
        mark = pair if min(pair) == i else frozenset((i,))
        return all(y[j] != 0 for j in pair) and len({y[j] for j in mark}) == len(mark)

    rows = tuple(product(colors, repeat=5))
    pieces = {}
    for pair, i in indices:
        freq = Counter()
        for y in rows:
            if succeeds(y, pair, i):
                for part in subsets(pair):
                    freq[part, tuple(y[j] for j in sorted(part))] += 1
        good = freq[frozenset(), ()]
        check(good * 4 >= len(rows), "completion mass")
        for part in subsets(pair):
            for pattern in product(colors, repeat=len(part)):
                partial = dict(zip(sorted(part), pattern))
                conditional = Fraction(freq[part, pattern] * 4 ** len(part), good)
                check(0 <= conditional <= 2 ** len(part), "normalized marginal")
                val = sum((-1) ** (len(part) - len(sub)) * Fraction(
                    freq[sub, tuple(partial[j] for j in sorted(sub))] * 4 ** len(sub), good)
                          for sub in subsets(part))
                check(abs(val) <= 3 ** len(part), "component norm")
                pieces[pair, i, part, pattern] = val
    fourth = Fraction(0)
    for y in rows:
        score = Fraction(0)
        for pair, i in indices:
            normal = sum(pieces[pair, i, part, tuple(y[j] for j in sorted(part))]
                         for part in subsets(pair))
            check((normal > 0) == succeeds(y, pair, i), "expansion")
            score += normal
        fourth += (score / len(indices) - 1) ** 4
    for (pair, i, part, pattern), val in pieces.items():
        for j in range(len(pattern)):
            check(sum(pieces[pair, i, part, pattern[:j] + (c,) + pattern[j+1:]]
                      for c in colors) == 0, "singleton cancellation")

    # Conditional cores, including repeated sets and non-uniform multiplicities.
    sets = [p for p, _ in indices] + [indices[0][0]] * 7
    for r in range(2, 8):
        core = max(subsets(ground), key=lambda c: r ** len(c) * sum(c <= p for p in sets))
        residual = [p - core for p in sets if core <= p]
        for d in subsets(ground):
            check(sum(d <= p for p in residual) * r ** len(d) <= len(residual), "core")
    # Full small index game, including all crossing leaves.
    q, m = 2, 2
    k = q + 1
    pairs = 0
    for x in product(range(m), repeat=k):
        selected = tuple(i * m + v for i, v in enumerate(x))
        for y in product(range(q), repeat=k * m):
            failures = [(i, j, y[i]) for i, j in combinations(selected, 2) if y[i] == y[j]]
            check(failures, "collision required")
            for i, j, c in failures:
                check(i // m != j // m and y[i] == y[j] == c, "leaf witness")
            pairs += 1
    print("index pairs=", pairs, "fourth moment=", fourth / len(rows))



def greedy():
    # Row order is fixed. The first representative can be a hole.
    rows = [frozenset((j,)) for j in range(6) for _ in range(3)]
    columns = [frozenset(range(j)) for j in range(7)]
    lengths = (1, 3, 6, 9, 12, 15, 18)
    t, p = 3, 2
    # A private label makes the first row a hole.
    rows[0] = frozenset((6,))
    for y, cutoff in enumerate(lengths):
        check(sum(not rows[x] & columns[y] for x in range(cutoff)) <= 1, "one hole")
    failures = 0
    cases = 0
    # The singleton witnesses yield one branch, enumerate all random tapes exactly.
    for tape in product(range(p), repeat=t):
        reserved = set()
        prefix = []
        used = frozenset()
        for step in range(t):
            candidates = [x for x, labels in enumerate(rows) if not labels & used]
            block = candidates[:p]
            reserved.update(block)
            selected = block[tape[step]]
            prefix.append((block, selected))
            used |= rows[selected]
        for y, cutoff in enumerate(lengths):
            chosen = frozenset()
            outcome = "deep"
            for block, selected in prefix:
                if block[-1] >= cutoff:
                    outcome = "stop"
                    break
                if not rows[selected] & columns[y]:
                    outcome = "failure"
                    failures += 1
                    break
                chosen |= rows[selected]
            if outcome == "stop":
                check(chosen <= columns[y], "column witness")
                check(all(rows[x] & chosen for x in range(cutoff) if x not in reserved),
                      "prefix deletion did not repair")
            elif outcome == "deep":
                check(len(chosen) == t and chosen <= columns[y], "distinct trace")
            cases += 1
    check(failures > 0, "stress representative failure")
    print("greedy choices=", cases, "sample failures=", failures)


def transpose_checks():
    # Exhaust all assignments of labels to a three-by-three prefix triangle.
    choices = list(subsets(range(3)))
    traces = 0
    for a in product(choices[1:], repeat=3):
        for y0, y1, y2 in product(choices[1:], repeat=3):
            d = (y0, y1, y2)
            if any(not a[x] & d[y] for y in range(3) for x in range(y + 1)):
                continue
            for x in range(3):
                used = frozenset()
                for _ in range(3):
                    candidates = [y for y in (2, 1, 0) if not d[y] & used]
                    if not candidates or candidates[0] < x:
                        break
                    hit = a[x] & d[candidates[0]]
                    check(hit, "transpose hit")
                    used = used | {min(hit)}
                check(used <= a[x] and all(d[y] & used for y in range(x, 3)), "transpose")
            traces += 1
    check(traces > 100, "nontrivial transpose")
    print("transpose assignments=", traces)


def search(values):
    size = len(values)
    best = 0
    power = 1 << (size.bit_length() - 1)
    while power:
        check(best % (2 * power) == 0, "legal tag")
        trial = best + power
        index = size + 1 - trial
        if index >= 1 and values[index - 1]:
            best = trial
        power //= 2
    return best - size - 1


def storage():
    # The order of left vectors is not a coordinatewise chain. One diagonal of
    # the candidate rectangles is omitted and charged as a local error.
    alpha = [(x, -x) for x in range(7)]
    beta = [(hi, -lo) for lo in range(7) for hi in range(lo, 7)]
    le = lambda a, b: all(u <= v for u, v in zip(a, b))
    inside = {(x, y) for x, a in enumerate(alpha) for y, b in enumerate(beta) if le(a, b)}
    stored = set()
    for pivot in (1, 3, 5):
        order = [pivot, pivot - 1, pivot + 1] + [i for i in range(7) if abs(i - pivot) > 1]
        maxima = [tuple(map(max, zip(*(alpha[x] for x in order[:j])))) for j in range(1, 8)]
        for y, bound in enumerate(beta):
            cut = sum(le(v, bound) for v in maxima)
            right = search([not le(v, bound) for v in maxima])
            check(right == -cut - 1, "column index")
            for x in order:
                left = search([le(alpha[x], v) for v in maxima])
                if order.index(x) < cut:
                    check(left > right, "stored inside triangle")
                if left > right:
                    stored.add((x, y))
    residue = inside - stored
    check(stored <= inside and residue and stored, "proper approximate cover")
    queries = list(product(range(7), range(-6, 1)))
    pairs = [(u, v) for u in queries for v in queries if le(u, v)]
    for x, a in enumerate(alpha):
        for y, b in enumerate(beta):
            for u, v in pairs:
                if le(a, u) and le(v, b):
                    check((x, y) in stored or (x, y) in residue, "gate coverage")
    for size in range(1, 70):
        for first in range(1, size + 2):
            check(search([i >= first for i in range(1, size + 1)]) == -first, "search")
        for power in (1, 2, 4, 8, 16, 32, 64):
            answers = [j + power * success for j in range(0, size + 1, 2 * power)
                       for success in (0, 1)]
            check(answers == sorted(answers), "tag decoder")
    # Right endpoint algebra in the combination predicate for both signs.
    for u, v in product(range(1, 5), repeat=2):
        for a, b in product(range(-3, 4), repeat=2):
            bound = u * a + v * b + u + v - 1
            for first in range(-5, 6):
                check(first <= a or (bound - u * first) // v <= b, "floor bound")
            check((u * a + v * b - u * a) // v == b, "row equality")
    print("stored pairs=", len(stored), "uncovered=", len(residue), "ordered checks=",
          len(pairs) * len(alpha) * len(beta))


def slabs_and_rank():
    # Check nesting for all weak orders up to five codes.
    for size in range(2, 6):
        for a in product(range(size), repeat=size):
            neighborhoods = [{j for j in range(size) if a[i] > a[j]} for i in range(size)]
            check(all(u <= v or v <= u for u, v in product(neighborhoods, repeat=2)),
                  "nesting")
    for blocks in range(2, 9):
        labels = [i // 3 for i in range(3 * blocks)]
        for j in range(blocks):
            col = [i for i, v in enumerate(labels) if not (v - j >= 1 or j - v >= 1)]
            check(len(col) == 3 and Fraction(len(col), len(labels)) == Fraction(1, blocks),
                  "block residue")
        for x, y in combinations(range(blocks), 2):
            check(labels[3*x] != y and labels[3*y] != x, "cross pairs")
    # Actual enumeration of all row orders and contained prefixes.
    from itertools import permutations
    for order in permutations(range(4)):
        for ends in product(range(5), repeat=4):
            pairs = {(r, j) for j, end in enumerate(ends) for r in order[:end]}
            if all(x == y for x, y in pairs):
                check(len(pairs) <= 1, "exact diagonal obstruction")

    # Joint hyperplane cells with ties, independent orders and oversized integers.
    rows = range(193)
    cols = list(product(range(-9, 10), repeat=2))
    factors = ((1, 3), (-2, 1), (9, -4))
    huge = (1 << 163) - 1
    left = [[huge * (((i + 7) * (j + 3)) % 69 - 34) for i in rows]
            for j in range(len(factors))]
    right = [[huge * (a * u + b * v) for u, v in cols] for a, b in factors]
    step = max(1, len(rows) // (4 * len(factors)))
    cuts = [sorted(v)[step - 1::step] for v in left]
    groups = defaultdict(list)
    for j in range(len(cols)):
        signature = tuple(value <= y[j] for marks, y in zip(cuts, right) for value in marks)
        groups[signature].append(j)
    h = sum(map(len, cuts))
    check(len(groups) <= 1 + h + comb(h, 2), "rank two")
    for cell in groups.values():
        bad = set()
        for weights, col in zip(left, right):
            lo, hi = min(col[j] for j in cell), max(col[j] for j in cell)
            bad.update(x for x in rows if lo < weights[x] <= hi)
        check(len(bad) * 4 <= len(rows), "retained rows")
        for x in set(rows) - bad:
            for weights, col in zip(left, right):
                check(len({weights[x] <= col[j] for j in cell}) == 1, "fixed prefix")
    print("rank cells=", len(groups), "largest=", max(map(len, groups.values())))


def parameters():
    # Compare logarithms and rational bounds, without constructing huge universes.
    q = 1 << 20
    m = q ** 16
    k, t = q + 1, q // 4
    r = m // q
    for R in (q ** 7, m // q ** 2):
        p = R // ((1 << 16) * k ** 3)
        check(12 ** 2 * k ** 2 * 2 * p * k * 64 <= R, "moment sum")
        check(2 * q * 16 * R ** 2 <= t * r ** 2, "fan-in")
        check(4 * t * (k * m + 1).bit_length() < p // 2, "column deletions")
    check((m // q ** 8) * (2 * q + 5) <= p // 4, "rank budget")
    n = 1 << 64
    ell = (n - 1).bit_length()
    t = n // ((1 << 40) * 2 * ell)
    d = 2 * ell * t
    check(3 * 8 * d * (1 << 34) < n, "clause expansion")
    check(131 * d < 34 * 8 * d and t > 1, "mixed set union")
    print("large parameters checked")


def main():
    proof_checks()
    separator_checks()
    tseitin()
    moment_and_lift()
    greedy()
    transpose_checks()
    storage()
    slabs_and_rank()
    parameters()
    print("PASS seam 43N")


if __name__ == "__main__":
    main()
