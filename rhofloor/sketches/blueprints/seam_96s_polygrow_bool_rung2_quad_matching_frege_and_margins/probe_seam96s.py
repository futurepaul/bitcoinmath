"""Exact finite witnesses for six proofs. Run with Python 3. No files needed."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb


def rank(rows, p):
    """Prime field row space, sparse elimination."""
    pivots = {}
    for vector in rows:
        row = {j: x % p for j, x in enumerate(vector) if x % p}
        for i in range(len(vector)):
            if i not in row:
                continue
            if i not in pivots:
                factor = pow(row[i], -1, p)
                pivots[i] = {j: v * factor % p for j, v in row.items()}
                break
            factor = row[i]
            for j, v in pivots[i].items():
                x = (row.get(j, 0) - factor * v) % p
                if x:
                    row[j] = x
                else:
                    row.pop(j, None)
    return len(pivots)


def cube(n):
    return tuple(product(range(2), repeat=n))


def phase():
    # Evaluate lambda^weight times each squarefree monomial and transform
    # to the product basis (1, lambda^x). In F4 represent a+bX by a+2b.
    mult = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    n = 5
    out = []
    for p in (2, 3):
        def mul(a, b):
            return mult[a][b] if p == 2 else a * b % p

        def sub(a, b):
            return a ^ b if p == 2 else (a - b) % p

        spectrum = Counter()
        for monomial in range(1 << n):
            if monomial.bit_count() > 1:
                continue
            values = []
            for i in range(1 << n):
                v = int(i & monomial == monomial)
                for _ in range(i.bit_count()):
                    v = mul(v, 2)
                values.append(v)
            for k in range(n):
                bit = 1 << k
                for j in range(1 << n):
                    if j & bit:
                        a = values[j ^ bit]
                        # Inverse of lambda-1 is X in F4 or one in F3.
                        b = mul(sub(values[j], a), 2 if p == 2 else 1)
                        values[j ^ bit] = sub(a, b)
                        values[j] = b
            spectrum.update(i.bit_count() for i, x in enumerate(values) if x)
        out.append(tuple(spectrum[i] for i in range(n + 1)))
    return tuple(out)


def splitting():
    law = Counter()
    for x, y, z in product(cube(4), cube(4), range(2)):
        a, b = sum(x) % 2, sum(y) % 3
        if a == z and b == (z - 1) % 3:
            law[z, a, b] += 1
    u = [(law[0, a, b], law[1, a, b]) for a, b in product(range(2), range(3))]
    return (sum(min(x, y) for x, y in u), sum((x - y)**2 for x, y in u),
            sum((x + y)**2 for x, y in u), sum(law.values()))


def digits():
    # Check monomial lift by finite differences, including cross-prime zeros.
    n = 6
    rows = []
    profiles = []
    for p in (2, 3):
        modulus = next(p**e for e in range(1, n) if p**(2 * e) > n)
        active = []
        for distance in range(n + 1):
            term = 1
            for exponent in range(n):
                q = p**exponent
                if q == modulus:
                    break
                term = term * (1 - pow(comb(distance, q), p - 1, p)) % p
            active.append(term)
        differences = active[:]
        coeffs = []
        while differences:
            coeffs.append(differences[0])
            differences = [(b - a) % p for a, b in zip(differences, differences[1:])]
        profiles.append((modulus, tuple(coeffs)))
        rows.append([[active[(x ^ y).bit_count()] for y in range(1 << n)]
                     for x in range(1 << n)])
    overlap = [[a * b for a, b in zip(r, s)] for r, s in zip(*rows)]
    return (tuple(profiles), rank(overlap, 2), rank(overlap, 3),
            sum(map(sum, overlap)), sum(r[i] for i, r in enumerate(overlap)))


def reports():
    # Selected index, independent report coin, arbitrary nonempty pivot set.
    # Check the worst conditional survival and exact report probabilities.
    k = 7
    maxima = []
    chances = []
    for size in range(1, k):
        samples = Counter()
        for index, heads in product(range(k), range(2)):
            msg = index if index < size and heads else None
            samples[msg, index] += 1
        silent = sum(samples[None, j] for j in range(k))
        maxima.append(max(Fraction(samples[None, j], silent) for j in range(size, k)))
        chances.append(1 - Fraction(silent, 2 * k))
    return tuple(maxima), tuple(chances)


def local():
    # Entire three-bit classification, both shifts and all coefficients.
    result = []
    for p in (2, 3):
        counts = Counter()
        for a, b in product(product(range(p), repeat=3), product(range(3), repeat=3)):
            if not any(a) or not any(b) or any(x == y == 0 for x, y in zip(a, b)):
                continue
            hist = Counter((sum(i * j for i, j in zip(a, z)) % p,
                            sum(i * j for i, j in zip(b, z)) % 3) for z in cube(3))
            for x, y in product(range(p), range(3)):
                counts[sum(v for (r, s), v in hist.items() if r != x and s != y)] += 1
        result.append(tuple(counts[j] for j in range(9)))
    return tuple(result)


def board(n, m):
    edges = tuple(product(range(n), range(m)))
    pairs = [(e, f) for e, f in combinations(edges, 2) if e[0] != f[0] and e[1] != f[1]]
    return edges, pairs


def polar():
    # Homogeneous degree-two quotient. Rows of D are leading vacancy multiples.
    # Tests use four distinct rows and columns or a 3-by-3 alternating sum.
    n = 4
    edges, pairs = board(n, n)
    d = []
    for e, axis, index in product(edges, range(2), range(n)):
        d.append([int((e == a and b[axis] == index) or
                      (e == b and a[axis] == index)) for a, b in pairs])
    inv = [int(a[1] > b[1]) for a, b in pairs]

    def square(i, j):
        return {(x, y): (-1)**(u + v) for u, x in enumerate(i) for v, y in enumerate(j)}

    tests = []
    for i, j in product(combinations(range(n), 2), repeat=2):
        u = square(i, j)
        v = square(sorted(set(range(n)) - set(i)), sorted(set(range(n)) - set(j)))
        tests.append([u.get(a, 0) * v.get(b, 0) + u.get(b, 0) * v.get(a, 0)
                      for a, b in pairs])
    triples = []
    for i, j in product(combinations(range(n), 3), repeat=2):
        row = [0] * len(pairs)
        for pi in permutations(j):
            sign = (-1)**sum(a > b for a, b in combinations(pi, 2))
            cells = set(zip(i, pi))
            for k, (a, b) in enumerate(pairs):
                if a in cells and b in cells:
                    row[k] += sign
        triples.append(row)
    dots = [sum(a * b for a, b in zip(inv, row)) for row in tests + triples]
    defect = sum(abs(sum(a * b for a, b in zip(u, v)))
                 for u in d for v in tests + triples)
    return (len(pairs), tuple((rank(d, p), rank(tests, p), rank(tests + triples, p))
                              for p in (2, 3)), tuple(sorted(Counter(dots).items())), defect)


def tables():
    # Exact worst-case number of reachable residues after each independent
    # four-choice unit with arbitrary affine terms and polar equal to 1 mod 6.
    states = {frozenset({0})}
    sizes = []
    for _ in range(5):
        states = {frozenset((x + y) % 6 for x in s for y in (0, a, b, a + b + 1))
                  for s in states for a, b in product(range(6), repeat=2)}
        sizes.append((len(states), min(map(len, states))))
    return tuple(sizes)


def shift():
    # g=6, v=2. Work in matching-monomial coordinates, multiplying
    # vacancies by all matchings of size 0 or 1.
    n, m = 8, 2
    edges, pairs = board(n, m)
    basis = [()] + [(e,) for e in edges] + pairs
    pos = {a: j for j, a in enumerate(basis)}
    ideals = []
    for prefix in basis[:1 + len(edges)]:
        for axis, size in enumerate((n, m)):
            for index in range(size):
                vector = [0] * len(basis)
                vector[pos[prefix]] = 1
                for e in edges:
                    if e[axis] == index:
                        mon = tuple(sorted(set(prefix) | {e}))
                        if mon in pos:
                            vector[pos[mon]] -= 1
                ideals.append(vector)
    linear = [[int(i == j) for j in range(len(basis))] for i in range(1 + len(edges))]
    profile = []
    for p in (2, 3):
        r = rank(ideals, p)
        profile.append((len(linear) - rank(ideals[:n + m], p), len(basis) - r,
                        rank(ideals + linear, p) - r, rank(ideals + linear[:1], p) - r))
    return tuple(profile)


def margins():
    # Two signs on the same eight disjoint reservation switches. Residual
    # values are enumerated on all partial matchings of a 3 by 2 board.
    edges, pairs = board(3, 2)
    matchings = [()] + [(e,) for e in edges] + pairs
    changes = ((5, -4, 6, 4, -5, 7, 6, -4), (4, 7, -6, 5, -7, 4, -4, 6))
    cells = ((2, -2, -3, 1, 2, 2), (1, -3, 3, -1, 1, -3))
    weights = [dict(zip(edges, coeff)) for coeff in cells]
    offsets = [tuple(sum(row[e] for e in matching) for matching in matchings)
               for row in weights]
    patterns = Counter()
    for bits in cube(8):
        signs = []
        for coeff, bias, off in zip(changes, (-11, -9), offsets):
            score = bias + 2 * sum(x * y for x, y in zip(coeff, bits))
            values = {score + 2 * a > 0 for a in off}
            signs.append(int(next(iter(values))) if len(values) == 1 else 2)
        patterns[tuple(signs)] += 1
    return tuple(patterns[a] for a in product(range(3), repeat=2))


def row_trade():
    n, g = 7, 2
    labels = []
    for vacancies in combinations(range(n), g):
        labels.append(tuple(sum((v >> k) & 1 for v in vacancies) > j
                            for k, j in product(range(3), range(g))))
    hist = Counter()
    for i, j in combinations(range(n), 2):
        distances = []
        for z in set(range(n)) - {i, j}:
            a, b = (tuple(sorted((x, z))) for x in (i, j))
            idx = list(combinations(range(n), g))
            distances.append(sum(x != y for x, y in zip(labels[idx.index(a)], labels[idx.index(b)])))
        hist[min(distances)] += 1
    return tuple(sorted(hist.items()))


def cycles():
    profiles = []
    for q in (5, 7):
        mats = []
        for k in range(q):
            def entry(i, j):
                return int((i + j) % q == k)
            mats.append([entry(i, j) - entry(i, 0) - entry(0, j) + entry(0, 0)
                         for i, j in product(range(q), repeat=2)])
        profiles.append(tuple(rank(mats, p) for p in (2, 3)))
    return tuple(profiles)


def switches():
    # A common set of switches for an integral form mod 4, a ternary
    # form and inversion. For each partial matching seek a cancelling word.
    edges, pairs = board(3, 3)
    matchings = [()] + [(e,) for e in edges] + pairs
    matchings.extend(tuple(enumerate(pi)) for pi in permutations(range(3)))
    label = ((1, 1), (2, 1), (1, 2), (0, 1), (1, 0), (3, 0), (0, 0))
    changes = Counter()
    for word in cube(len(label)):
        x, y = (sum(bit * ab[j] for bit, ab in zip(word, label)) for j in (0, 1))
        changes[x % 4, y % 3, sum(word) % 2] += 1
    tallies = []
    for matching in matchings:
        x = sum((i + 1) * (j + 1) for i, j in matching)
        y = sum((i - j)**2 for i, j in matching)
        z = sum(a[1] > b[1] for a, b in combinations(matching, 2))
        tallies.append(changes[-x % 4, -y % 3, -z % 2])
    return (len(changes), len(matchings), min(tallies), max(tallies), sum(tallies))


def collision():
    # All differences on four switches satisfying two simultaneous tests.
    # Verify the projection ranks in both primes and an explicit polar.
    words = cube(4)
    hist = Counter()
    for word in words:
        x, y, z, t = word
        hist[(x + z + t) % 2, (y + z - t) % 3] += 1
    diffs = []
    for u, v in combinations(words, 2):
        x, y, z, t = (a - b for a, b in zip(u, v))
        if (x + z + t) % 2 == 0 and (y + z - t) % 3 == 0:
            diffs.append((x, y, z, t))
    dots = Counter(sum(a * b for a, b in zip(u, v)) % 6 for u, v in product(diffs, repeat=2))
    return (tuple(sorted(hist.values())), len(diffs), rank(diffs, 2), rank(diffs, 3),
            tuple(dots[i] for i in range(6)))


def witness_bases():
    # Triangular testing on disjoint column sets. Each new row has a
    # two-column certificate orthogonal to preceding rows.
    d = 6
    rows = [[(i + j + 1) % 3 + int(i == j and bit) for j in range(d) for bit in range(2)]
            for i in range(d)]
    profiles = []
    for p in (2, 3):
        dims = Counter()
        for mask in cube(d):
            names = [i for i, b in enumerate(mask) if b]
            sub = [[rows[i][2*j + b] for j in names for b in range(2)] for i in names]
            dims[rank(sub, p)] += 1
        profiles.append(tuple(dims[i] for i in range(d + 1)))
    return tuple(profiles)


def data_checks():
    spectrum = (0, 0, 0, 0, 5, 6)
    binary_ranks = (1, 6, 15, 20, 15, 6, 1)
    # Each record includes a path to one scalar and a replacement
    # counterfactual. These certificates contain no computed observations.
    records = (
        (phase, (spectrum, spectrum), "phase_leak", (0, 3), 1),
        (splitting, (0, 3904, 3904, 88), "positive_overlap", (0,), 1),
        (digits, (((4, (1, 1, 1, 1, 0, 0, 0)), (3, (1, 2, 1, 0, 0, 0, 0))),
                  64, 64, 64, 64), "lost_private_row", (1,), 63),
        (reports, ((Fraction(2, 13), Fraction(1, 6), Fraction(2, 11),
                    Fraction(1, 5), Fraction(2, 9), Fraction(1, 4)),
                   (Fraction(1, 14), Fraction(1, 7), Fraction(3, 14),
                    Fraction(2, 7), Fraction(5, 14), Fraction(3, 7))),
         "unconditional_survival", (0, 5), Fraction(1, 7)),
        (witness_bases, (binary_ranks, binary_ranks), "lost_pivot", (1, 6), 0),
        (local, ((0, 16, 264, 352, 64, 0, 0, 0, 0),
                 (0, 0, 800, 1408, 1440, 608, 208, 0, 0)),
         "identically_missing_pair", (0, 0), 1),
        (polar, (72, ((59, 12, 13), (59, 13, 13)),
                 ((-2, 2), (-1, 16), (0, 32), (2, 2)), 0),
         "omit_signed_triples", (1, 0, 2), 12),
        (collision, ((2, 2, 3, 3, 3, 3), 14, 3, 3, (64, 32, 32, 20, 0, 48)),
         "spurious_direction", (2,), 4),
        (switches, (24, 34, 4, 6, 192), "uncovered_correction", (2,), 0),
        (tables, ((14, 2), (13, 3), (10, 4), (6, 5), (1, 6)),
         "coset_hole", (4, 1), 5),
        (shift, ((8, 1, 1, 0), (8, 1, 1, 1)), "zero_shift_rank", (0, 2), 0),
        (margins, (18, 18, 17, 34, 33, 23, 39, 40, 34),
         "bad_joint_margin", (4,), 32),
        (row_trade, ((1, 9), (2, 9), (3, 3)), "invisible_swap", (0, 0), 0),
        (cycles, ((4, 4), (6, 6)), "unearned_rank_saving", (1, 1), 5),
    )

    def replace(data, path, value):
        if not path:
            return value
        seq = list(data)
        seq[path[0]] = replace(seq[path[0]], path[1:], value)
        return tuple(seq)

    witness = {f.__name__: value for f, value, *_ in records}
    obligations = {}
    mutations = {}
    for f, value, label, path, wrong in records:
        name = f.__name__
        measure = lru_cache(maxsize=1)(f)
        obligations[name] = lambda candidate, n=name, read=measure: read() == candidate[n]
        changed = dict(witness)
        changed[name] = replace(value, path, wrong)
        mutations[label] = (name, changed)
    return witness, obligations, mutations


def main():
    witness, obligations, mutations = data_checks()
    failures = []
    for name, check in obligations.items():
        if check(witness) is True:
            print("PASS", name, witness[name])
        else:
            failures.append(name)
    for label, (target, damaged) in mutations.items():
        results = [(name, check(damaged)) for name, check in obligations.items()]
        if all(value is (name != target) for name, value in results):
            print("PASS targeted", label, target)
        else:
            failures.append(label)
    if failures:
        print("FAIL", failures)
        return 1
    print("PASS", len(obligations), "witnesses and", len(mutations), "isolated mutations")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
