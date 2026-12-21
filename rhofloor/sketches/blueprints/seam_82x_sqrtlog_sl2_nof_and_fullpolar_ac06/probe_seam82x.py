"""Finite replays of the six arguments. All numerical certificates are exact."""
from fractions import Fraction as Q
from itertools import product
from math import comb
import sys


def require(ok, label):
    if not ok:
        raise RuntimeError(label)


def sign(n):
    return 1 - 2 * (n % 2)


def wal(x, y):
    return sign((x & y).bit_count())


def rank(rows, p):
    work = [list(row) for row in rows]
    pivots = 0
    for j in range(len(work[0])):
        i = next((i for i in range(pivots, len(work)) if work[i][j] % p), None)
        if i is None:
            continue
        work[i], work[pivots] = work[pivots], work[i]
        row = work[pivots]
        inv = pow(row[j], -1, p)
        for k in range(pivots + 1, len(work)):
            c = work[k][j] * inv
            work[k] = [(x - c * y) % p for x, y in zip(work[k], row)]
        pivots += 1
    return pivots


def bounds(out):
    count = 0
    peak_rounding = 0
    least_decay = None
    for length in (2, 3, 5, 8, 16):
        k = (1 << 24) * length
        p = 8 * length
        s = 2 * p + 1
        main = Q(4, 5) * comb(s, p) * Q(2, 5) ** p
        require(main > Q(33, 32) ** s, "odd moment")
        require(Q(33, 32) ** s > Q(1023, 1000) ** s + Q(1, 2), "tail gap")
        for j in range(1, 128 * length + 1):
            t = 2 * ((2048 * length + j - 1) // j)
            b = 128 * length * j + 1
            log_r = length + 1 + Q(b, 2)
            peak_rounding = max(peak_rounding, Q(t * j, length))
            require(2 * t * log_r <= k * length, "truncated moment")
            require(100 * b <= 4 * k * length, "partner size")
            require(Q(2 * b, k) + Q(length + 2, t) < Q(j, 128), "holder")
            decay = b - 1 - Q((j + 1) * s, 32) - j - 2
            least_decay = decay if least_decay is None else min(least_decay, decay)
            count += 1
    require(1023 ** 32 > 2 * 1000 ** 32, "root bound")
    require(peak_rounding < 4352 and least_decay > 0, "moment exponents")
    out["budgets"] = (count, comb(33, 16), peak_rounding, least_decay)


def spectral(out):
    # An XOR convolution has the Walsh basis on both sides. Keep large modes.
    side = range(8)
    seed = (3, 2, 1, 0, 1, 0, 0, 1)
    eig = [sum(seed[x] * wal(x, a) for x in side) for a in side]
    kept = [a for a in side if abs(eig[a]) >= 4]
    f = [[seed[x ^ v] for v in side] for x in side]
    big = [[Q(sum(eig[a] * wal(x ^ v, a) for a in kept), 8)
            for v in side] for x in side]
    for a, v in product(side, repeat=2):
        require(sum(wal(x, a) * f[x][v] for x in side) == eig[a] * wal(v, a),
                "singular mode")
    gram = []
    for v, w in product(side, repeat=2):
        inner = sum(big[x][v] * big[x][w] for x in side)
        require(inner == sum(f[x][v] * big[x][w] for x in side), "projection")
        gram.append(Q(inner, 8))
    centered = [a - 1 for a in gram]
    for t in range(1, 6):
        # Fourier coefficient convolution independently counts zero XORs.
        counts = [int(x == 0) for x in side]
        for _ in range(t):
            counts = [sum(counts[x ^ a] * eig[a] ** 2 for a in kept if a)
                      for x in side]
        require(sum(a ** t for a in centered) == Q(64 * counts[0], 64 ** t),
                "centered tensor")
    nu = [1 + Q(wal(i, 6), 4) for i in side]
    moments = []
    for t in (2, 3, 5):
        val = sum((nu[v ^ w] - 1) * gram[8 * v + w] ** t
                  for v, w in product(side, repeat=2))
        require(abs(val) <= 16 * gram[0] ** t, "tensor transfer")
        moments.append(val)
    out["modes"] = tuple(eig) + tuple(kept)
    out["gram"] = (min(gram), max(gram), sum(a ** 5 for a in centered))
    out["transfer"] = tuple(moments)


def group(p, out):
    def mul(x, y):
        a, b, c, d = x
        e, f, g, h = y
        return ((a * e + b * g) % p, (a * f + b * h) % p,
                (c * e + d * g) % p, (c * f + d * h) % p)

    unit = (1, 0, 0, 1)
    group_set = [x for x in product(range(p), repeat=4)
                 if (x[0] * x[3] - x[1] * x[2]) % p == 1]
    inv = {x: (x[3], -x[1] % p, -x[2] % p, x[0]) for x in group_set}
    table = {(x, y): mul(x, y) for x, y in product(group_set, repeat=2)}
    borel = [x for x in group_set if x[2] == 0]
    tiles = {}
    for x in group_set:
        if x not in tiles:
            for h in borel:
                tiles[table[x, h]] = h
    # Write h = diag(a) U(u), h' = U(v) diag(b). Use log(a)-log(b), u-v.
    index = {pow(2, i, p): i for i in range(p - 1)}
    allowable = set(range((p - 1) // 2))
    selected = set()
    for x, y in product(group_set, borel):
        h = tiles[x]
        if (index[h[0]] - index[y[0]]) % (p - 1) in allowable:
            if (h[1] * h[3] - y[1] * y[0]) % p in {0, 1}:
                selected.add((x, y))
    require(set(tiles) == set(group_set), "tile cover")
    right, reversed_step = 0, 0
    for x, y in selected:
        for g in group_set:
            if g != unit and (table[x, g], y) in selected:
                right += int((x, table[g, y]) in selected)
                reversed_step += int((x, table[inv[g], y]) in selected)
    require(right == 0, "Borel lift")
    out["tiles" + str(p)] = (len(group_set), len(borel), len(selected), reversed_step)
    if p == 3:
        cells = {(x, y) for x, y in table if (x[0] + y[1] + table[x, y][2]) % 3}
        match = {(x, table[x, y]) for x, y in cells}
        other = {(y, table[x, y]) for x, y in cells}
        total = wrong = 0
        for (x, y), g in product(sorted(cells), group_set):
            u = table[x, g]
            zinv = table[u, y]
            base = (x, y) in cells and (x, zinv) in match and (y, zinv) in other
            arms = (u, y) in cells and (x, table[g, y]) in cells
            require(base == arms, "false triangle")
            total += int(base and g != unit)
            wrong += int(base != ((u, y) in cells and (x, table[y, g]) in cells))
        out["orientation"] = (len(cells), total, wrong)


def slices(out):
    side = range(8)
    def value(x, y, z):
        pair = wal(x, y) * wal(x, z) * wal(y, z)
        cubic = (x & 1) * ((y >> 1) & 1) * ((z >> 2) & 1)
        return pair - 2 * pair * cubic
    ranks = []
    for axis, coord in product(range(3), side):
        def cell(a, b):
            args = [a, b]
            args.insert(axis, coord)
            return value(*args)
        rows = [[cell(x, y) for y in side] for x in side]
        for u, v in product(side, repeat=2):
            require(sum(a * b for a, b in zip(rows[u], rows[v]))
                    == 8 * int(u == v), "slice orthogonality")
        ranks.append(rank(rows, 3))
    parity = [1, 1]
    for x, y, z in product(range(2), repeat=3):
        parity[x ^ y ^ z] *= value(x, 2 * y, 4 * z)
    out["slices"] = (len(ranks), min(ranks), sum(ranks), *parity)


def norm(a, b):
    # Squared modulus in the basis 1, omega.
    return a * a - a * b + b * b


def fourier(out):
    rows = ((0, 0), (1, 0), (0, 1), (2, 1))
    cols = ((0, 0), (2, 1), (1, 2), (1, 1))
    def dot(a, b):
        return sum(x * y for x, y in zip(a, b)) % 3
    def energy(eta, weights):
        counts = [0, 0, 0]
        for a, weight in zip(rows, weights):
            counts[dot(a, eta)] += weight
        u, v, w = counts
        return norm(u - w, v - w)
    all_eta = list(product(range(3), repeat=2))
    errors = []
    for y, b in enumerate(cols):
        triple = []
        for x, a in enumerate(rows):
            r = dot(a, b)
            tau = wal(x, y)
            u = int(tau == 1 and r != 0)
            v = int(tau == -1 and r == 0)
            w = u * (3 - 2 * r)
            triple.append((u, v, w))
            # Check both residuals without complex approximations.
            for direction in (1, -1):
                aa, bb = ((1, 0), (0, 1), (-1, -1))[direction * r % 3]
                require((1 + tau) * (aa - 1) == -3 * u + direction * w,
                        "error real")
                require((1 + tau) * bb == 2 * direction * w, "error omega")
                require(2 * (2 * aa - bb) - (1 + 3 * tau) == 6 * (v - u),
                        "residue sum")
        errors.append(list(zip(*triple)))
    energies = [energy(e, [1] * 4) for e in all_eta]
    worst = max(sum(errors[y][0][x] + errors[y][1][x] for y in range(4))
                for x in range(4))
    replay = []
    for j in range(1, 5):
        denominator = sum(a ** j for a in energies)
        total = 0
        for eta, mass in zip(all_eta, energies):
            if mass:
                for u, v, w in errors:
                    total += mass ** (j - 1) * (3 * energy(eta, u)
                             + 4 * energy(eta, v) + energy(eta, w))
        ratio = Q(total, 16 * denominator)
        require(ratio <= Q(worst, 4), "tilted error")
        replay.append(ratio)
    out["tilted"] = tuple(replay)
    gap = Q(31, 32) - Q(1, 2048) - Q(2310, 2401)
    require(gap > 0, "joint error slack")
    out["slack"] = (gap, Q(1, 2) - Q(7, 1024) - Q(49, 100),
                    Q(21, 2000) - Q(1024, 101900))


def span(basis):
    space = {0}
    for v in basis:
        space.update({u ^ v for u in space})
    return space


def code(out):
    # Small repetition code. Enumerate every diagonal and build actual duals.
    u = (15, 240)
    parity = (3, 48)
    d = span(u + parity)
    annihilator = [a for a in range(256) if all(wal(a, b) == 1 for b in d)]
    good = 0
    bad_by_input = []
    for x in sorted(span(u) - {0}):
        bad_by_input.append(sum((z & x) in d for z in range(256)))
    for z in range(256):
        images = [z & x for x in u]
        vectors = {}
        for y in annihilator:
            label = tuple(wal(y, a) for a in images)
            vectors[label] = y
        injective = all((z & x) not in d for x in span(u) - {0})
        require(injective == (len(vectors) == 4), "dual test")
        if injective:
            good += 1
            v = [vectors[(-1, 1)], vectors[(1, -1)]]
            require(all(wal(y, a) == 1 for y, a in product(v, parity)), "parity")
            rows = [[wal(x & z, y) for y in span(v)] for x in span(u)]
            require(rank(rows, 3) == 4, "quotient Walsh")
    out["duals"] = (len(d), len(annihilator), good, *bad_by_input)
    full = [[wal(i, j) for j in range(4)] for i in range(4)]
    hist = [0] * 5
    for a, b in product(range(1, 16), repeat=2):
        rows = [[entry for j, entry in enumerate(row) if (b >> j) & 1]
                for i, row in enumerate(full) if (a >> i) & 1]
        r = rank(rows, 3)
        require(4 * r >= a.bit_count() * b.bit_count(), "ternary rectangle")
        hist[r] += 1
    out["rectangles"] = tuple(hist)


def circuit(out):
    # All affine guesses for the pairwise AND on two triples.
    guesses = []
    for a, b, c in product(range(16), range(16), range(4)):
        hits = 0
        for y, z in product(range(4), repeat=2):
            yz = y + 4 * z
            v = ((a & yz).bit_count() % 2) + 2 * ((b & yz).bit_count() % 2)
            hits += int((v ^ c) == (y & z))
        guesses.append(hits)
    out["coverage"] = (min(guesses), max(guesses), guesses.count(9))
    # Partition into two triples and enumerate one local phase and cross block.
    signs = []
    for a, b in product(range(8), repeat=2):
        signs.append([wal(x, a) * wal(b, (x & 1) * ((x >> 1) & 1)
                        + 2 * ((x >> 1) & 1) * ((x >> 2) & 1)
                        + 4 * ((x >> 2) & 1) * (x & 1)) * sign(int(x == 7))
                      for x in range(8)])
    transforms = [[sum(row[x] * wal(x, k) for x in range(8))
                   for k in range(8)] for row in signs]
    # Max over either local quadratic includes every odd pattern up to sign.
    # For each induced vector, flip the smallest magnitude if parity is wrong.
    best, count = 0, 0
    for first, second, third in product(range(8), repeat=3):
        cols = [0, first, second, first ^ second, third, first ^ third,
                second ^ third, first ^ second ^ third]
        for row in transforms:
            weights = [row[i] for i in cols]
            optimum = sum(map(abs, weights))
            if sum(x < 0 for x in weights) % 2 == 0:
                optimum -= 2 * min(map(abs, weights))
            if optimum > best:
                best, count = optimum, 1
            elif optimum == best:
                count += 1
    masks = {tuple(v * a for v in row) for row in signs for a in (-1, 1)}
    out["quadratics"] = (len(masks), best, count)


def equality(out):
    triples = list(product(range(2), repeat=3))
    pairs = list(product(range(2), repeat=2))
    products = set()
    for left, right, front in product(range(16), repeat=3):
        mask = 0
        for i, (x, y, z) in enumerate(triples):
            bit = (left >> (2 * x + y)) ^ (right >> (2 * x + z)) ^ (front >> (2 * y + z))
            mask += (bit & 1) << i
        products.add(mask)
    dist = [0] * 9
    score_sum = 0
    for bits in range(256):
        dist[min((bits ^ v).bit_count() for v in products)] += 1
        for i, (x, y, z) in enumerate(triples):
            score = 1
            for a, b in pairs:
                u = int(x != a)
                v = 2 * int(y != b)
                w = 1 - ((bits >> (4 * a + 2 * b + z)) & 1)
                score -= 2 * int(u == v) * int(v == w)
            require(score == sign(bits >> i), "OR embedding")
            score_sum += score * (bits + i)
    out["embedding"] = (len(products), *dist[:2], score_sum)
    # Exact integer bounds at a side with positive floor rank.
    n = 1024
    m = n ** 3
    r = n // (100 * 10)
    k = 3 * r * n ** 2
    exp_bound = (6 * m + 1).bit_length() * k
    require(4 * exp_bound < m, "polynomial patterns")
    require(16 * 17 ** 100 < 2 ** 25 * 16 ** 100, "Hamming ball")
    out["critical"] = (r, k, exp_bound)


def compute():
    result = {}
    bounds(result)
    spectral(result)
    group(3, result)
    group(5, result)
    slices(result)
    fourier(result)
    code(result)
    circuit(result)
    equality(result)
    return result


REFERENCE = {
    "budgets": (4352, 1166803110, Q(34799, 8), Q(4015, 16)),
    "modes": (8, 2, 4, 2, 4, 2, 4, -2, 0, 2, 4, 6),
    "gram": (Q(3, 4), Q(7, 4), Q(15, 4)),
    "transfer": (10, Q(79, 4), Q(4141, 64)),
    "tiles3": (24, 6, 48, 48),
    "orientation": (387, 3959, 1996),
    "tiles5": (120, 20, 480, 864),
    "slices": (24, 8, 192, 1, -1),
    "tilted": (Q(1, 8), Q(1, 18), Q(9, 242), Q(121, 3698)),
    "slack": (Q(4329, 702464), Q(81, 25600), Q(919, 2038000)),
    "duals": (16, 16, 144, 64, 64, 16),
    "rectangles": (0, 116, 84, 24, 1),
    "coverage": (1, 9, 16),
    "quadratics": (128, 36, 8),
    "embedding": (128, 128, 128, -32640),
    "critical": (1, 3145728, 103809024),
}


def data_checks():
    witness = compute()
    obligations = {}
    mutations = {}
    for label, expected in REFERENCE.items():
        obligations[label] = lambda data, key=label, target=expected: data[key] == target
        for i, val in enumerate(witness[label]):
            damaged = witness.copy()
            row = list(damaged[label])
            row[i] = -val if val else 1
            damaged[label] = tuple(row)
            mutations[f"{label}.{i}"] = (label, damaged)
    return witness, obligations, mutations


def main():
    witness, checks, edits = data_checks()
    require(witness.keys() == checks.keys(), "certificate keys")
    for key, predicate in checks.items():
        require(predicate(witness), key)
    print("82X |", len(checks), "certificates |", len(edits), "data edits")
    for key, values in witness.items():
        print(key, *values)


if __name__ == "__main__":
    # Show the failing formula and guard without the outer replay frames.
    sys.tracebacklimit = 2
    main()
