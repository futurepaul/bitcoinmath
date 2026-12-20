"""Exact finite checks for Seam 80F."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def parity(x):
    return x.bit_count() & 1


def xor_all(values):
    answer = 0
    for value in values:
        answer ^= value
    return answer


def rank(rows):
    pivots = {}
    for row in rows:
        for bit in sorted(pivots, reverse=True):
            if row >> bit & 1:
                row ^= pivots[bit]
        if row:
            pivots[row.bit_length() - 1] = row
    return len(pivots)


# A tree is a signed literal with a one-based index, a Boolean, or a triple.
def evaluate(tree, x):
    if type(tree) is bool:
        return int(tree)
    if type(tree) is int:
        return (x >> (abs(tree) - 1) & 1) ^ (tree < 0)
    gate, left, right = tree
    a, b = evaluate(left, x), evaluate(right, x)
    return a & b if gate else a ^ b


def neg(tree):
    if type(tree) is bool:
        return not tree
    if type(tree) is int:
        return -tree
    gate, left, right = tree
    return (0, True, tree) if gate else (0, neg(left), right)


def metrics(tree):
    if type(tree) is bool:
        return (0, 0, 0, 0)
    if type(tree) is int:
        return (1, 0, 0, 1 << (abs(tree) - 1))
    gate, left, right = tree
    a, m, h, u = metrics(left)
    b, n, k, v = metrics(right)
    return (a + b, m + n + gate, h + k + gate * (min(a, b) == 1), u | v)


def clean(tree, keep, values):
    if type(tree) is bool:
        return tree
    if type(tree) is int:
        return tree if metrics(tree)[3] & keep else bool(evaluate(tree, values))
    gate, left, right = tree
    a, b = clean(left, keep, values), clean(right, keep, values)
    if type(b) is bool or type(b) is int and type(a) is tuple:
        a, b = b, a
    if type(a) is bool:
        if gate:
            return b if a else False
        return neg(b) if a else b
    node = (gate, a, b)
    mask = metrics(node)[3]
    if mask.bit_count() == 1:
        lo, hi = evaluate(node, 0), evaluate(node, mask)
        return bool(lo) if lo == hi else mask.bit_length() * (hi - lo)
    if gate and type(a) is int and metrics(a)[3] & metrics(b)[3]:
        bit = metrics(a)[3]
        reduced = clean(b, mask ^ bit, bit if a > 0 else 0)
        return clean((gate, a, reduced), mask, 0)
    return node


def thinning():
    trees = set()
    for (x, y, z, u), (a, b, c) in product(product(range(1, 4), repeat=4),
                                            product(range(2), repeat=3)):
        for raw in ((a, (b, x, y), (c, z, u)), (a, -x, (b, -y, (c, z, u)))):
            t = clean(raw, 7, 0)
            require(all(evaluate(t, v) == evaluate(raw, v) for v in range(8)), "normal form")
            trees.add(t)
    cases = []
    for keep in range(8):
        for values in range(8):
            if not keep & values:
                cases.append((keep, values, 1 << keep.bit_count()))
    require(sum(w for _, _, w in cases) == 64, "law")
    totals = [0] * 6
    for t in sorted(trees, key=repr):
        size, gates, literals, _ = metrics(t)
        leaf = nonlinear = 0
        for keep, values, weight in cases:
            new = clean(t, keep, values)
            l, m, _, _ = metrics(new)
            require(all(evaluate(t, (v & keep) | values) == evaluate(new, v)
                        for v in range(8) if v & keep == v), "restricted table")
            leaf += weight * l
            nonlinear += weight * m
        saved = 32 * size - leaf
        require(saved >= 8 * literals, "assigned leaves")
        require(nonlinear + saved >= 36 * gates - 20 * literals, "provisional gates")
        slack = 32 * (7 * size - 2 * gates) - 8 * gates - (7 * leaf - 2 * nonlinear)
        require(slack >= 0, "potential")
        for i, num in enumerate((1, size, gates, literals, saved, slack)):
            totals[i] += num
    return tuple(totals)


def blocks(height):
    side = 1 << (height - 2)
    return [tuple(((1 << side) - 1) << (start + i * side) for i in range(4))
            for start in range(0, 16, 4 * side)]


def obstruction():
    family = blocks(2) + blocks(4)
    rows = [xor_all((a | b) if (c | d) >> i & 1 else
                    (c | d) if (a | b) >> i & 1 else 0 for a, b, c, d in family)
            for i in range(16)]
    hist = [0] * 17
    for mask in range(1 << 16):
        value = rank(rows[i] & mask for i in range(16) if mask >> i & 1)
        require(value % 2 == 0, "alternating rank")
        hist[mask.bit_count()] += value
    sums = []
    for j in range(3):
        den = 1 << j
        total = sum(num * (den - 1) ** (16 - i) for i, num in enumerate(hist))
        mean = F(total, den ** 16)
        require(mean >= F(16, 32 * den), "rank estimate")
        sums += [mean.numerator, mean.denominator]

    def cubic(v):
        return xor_all(parity(v & a) * parity(v & b) * parity(v & c)
                       for a, b, c, _ in family)

    counts = []
    for height in (2, 4):
        choices = [[1 << j for j in range(16) if m >> j & 1] for m in blocks(height)[0]]
        triples = 0
        for pos in product(*choices):
            dirs = ([p ^ pos[3] for p in pos[:3]] if height == 4 else
                    [((1 << i) ^ 8) << j for j in (0, 4, 8, 12) for i in range(3)])
            for i, j, k in combinations(range(len(dirs)), 3):
                coeff = xor_all(cubic(a ^ b ^ c) for a, b, c in
                                product((0, dirs[i]), (0, dirs[j]), (0, dirs[k])))
                require(coeff == (i // 3 == k // 3), "cubic contraction")
                triples += coeff
        counts.append(triples)
    return tuple(sums + counts)


def subfunctions():
    sets = [x for x in range(1, 16) if x.bit_count() <= 2]
    masks = [sum(1 << x for x in range(16) if x & u == u) for u in sets]
    tables = {xor_all(m for i, m in enumerate(masks) if z >> i & 1)
              for z in range(1 << len(masks))}
    return (len(sets), rank(masks), len(tables), sum(t.bit_count() for t in tables))


def moments(n, table):
    # Integer numerator with a common denominator 5**n and flip weights scaled by 5.
    biases = [(1, 3, 2, 4)[i % 4] for i in range(n)]
    total = [0] * 6
    directed = [0, 0]
    for x, bit in enumerate(table):
        prob = 1
        w = 0
        for i, p in enumerate(biases):
            factor = p if x >> i & 1 else 5 - p
            prob *= factor
            if table[x ^ (1 << i)] != bit:
                w += (i + 1) * (5 - factor)
        directed[bit] += prob * w
        for j in range(5):
            total[j] += prob * w ** j
        total[5] += prob * bit
    require(total[0] == 5 ** n, "product measure")
    require(directed[0] == directed[1], "directed moments")
    for j in range(1, 5):
        require(total[j] ** (4 * j - 1) <= total[1] ** (3 * j) *
                sum_for_moment(n, table, biases, 4 * j) ** (j - 1), "interpolation")
    return tuple(total)


def sum_for_moment(n, table, biases, order):
    total = 0
    for x in range(1 << n):
        weight, w = 1, 0
        for i, p in enumerate(biases):
            flip = 5 - p if x >> i & 1 else p
            weight *= 5 - flip
            w += (i + 1) * flip * (table[x] ^ table[x ^ (1 << i)])
        total += weight * w ** order
    return total


def read_tests():
    # One shared bit on each of six edges and a seventh bit in three blocks.
    edges = list(combinations(range(4), 2))
    tables = []
    for order in (2, 3):
        table = []
        for x in range(1 << (4 + order)):
            b = []
            for v in range(4):
                a, c, d = [(x >> i & 1) ^ (pair[1] == v)
                           for i, pair in enumerate(edges) if v in pair]
                bit = (a & c) | d
                if order == 3 and v < 3:
                    bit = (bit & (x >> 6)) if v != 1 else (bit | (x >> 6))
                b.append(bit)
            table.append((b[0] | b[1]) & (b[2] | b[3]))
        tables.append(moments(4 + order, table))
    return tuple(tables)


def transfer():
    # Private bits a,b,c and independent child on d,e, all biased.
    # Check the decomposition of the full pointwise flip weight through order six.
    probs = (1, 3, 2, 4, 1)

    def child(x):
        return ((x >> 3) ^ (x >> 4)) & 1

    def piece(x, y):
        a, b, c = (x >> i & 1 for i in range(3))
        return (a & (y | b)) | (c & (1 - b))

    def output(x):
        return piece(x, child(x))

    def flips(x, f):
        return sum((5 - p if x >> i & 1 else p) * (f(x) ^ f(x ^ (1 << i)))
                   for i, p in enumerate(probs))

    moments = [0] * 6
    mass = [0, 0, 0, 0]
    for x in range(32):
        prob = 1
        for i, p in enumerate(probs):
            prob *= p if x >> i & 1 else 5 - p
        y = child(x)
        private = flips(x, lambda v: piece(v, y))
        delta = piece(x, 1) - piece(x, 0)
        passed = delta * flips(x, child)
        require(flips(x, output) == private + passed, "transfer identity")
        for j in range(1, 7):
            expansion = sum(comb(j, i) * private ** i * passed ** (j - i)
                            for i in range(j + 1))
            require(expansion == flips(x, output) ** j, "mixed terms")
            moments[j - 1] += prob * expansion
        for i, val in enumerate((piece(x, 0), delta, y, output(x))):
            mass[i] += prob * val
    alpha, delta, p, z = (F(x, 5 ** 5) for x in mass)
    require(z == alpha + delta * p, "unary mean")
    require(z * (1 - z) >= delta * p * (1 - p), "mixture variance")
    return tuple(mass + moments)


def hierarchy():
    d = 8
    loads = {}
    for x, j in product(range(1 << d), range(d)):
        y = x ^ (1 << (d - j - 1))
        if x < y:
            depth = d - (x ^ y).bit_length()
            key = (depth, x >> (d - depth))
            loads[key] = loads.get(key, 0) + 1
    require(all(c << level == 1 << (d - 1) for (level, _), c in loads.items()),
            "antichain capacity")
    ans = [len(loads), sum(loads.values()), max(loads.values())]
    for k in range(1, 6):
        g = sum(comb(d, i) for i in range(k))
        rec = 1 + sum(comb(h, j) for h in range(d) for j in range(k - 1))
        require(rec == g, "depth recurrence")
        ans.append(g)
    for j in range(1, 33):
        require(factorial(4 * j) <= 4 ** (4 * j) * factorial(j) ** 4, "factorial")
    return tuple(ans)

def ball(n, r):
    return sum(comb(n, i) for i in range(r + 1))


def matrix_test():
    points = [x for x in range(256) if x.bit_count() <= 2 and parity(x & 85)]
    # One linear test, then a quadratic on four pairs.
    def q(x):
        return parity(x & (x >> 1) & 85) ^ parity(x & 73)
    rows = tuple(sum((1 ^ q(x ^ y)) << j for j, y in enumerate(points))
                 for x in points)
    require(ball(8, 2) > 4 * ball(8, 1), "ball inequality")
    bound = 2 * ball(8, 1)
    require(len(points) > bound >= rank(rows), "matrix rank")
    require(all(row >> i & 1 for i, row in enumerate(rows)), "matrix diagonal")
    pair = next((i, j) for i, j in combinations(range(len(points)), 2) if rows[i] >> j & 1)
    z = points[pair[0]] ^ points[pair[1]]
    require(
        z and z.bit_count() <= 4 and not parity(z & 85) and not q(z),
        "short sum",
    )
    return (len(points), rank(rows), sum(row.bit_count() for row in rows), z), rows


def disjoint_counts(degree):
    # All four-bit functions of the indicated degree, modulo constants.
    # Translation permutes this class modulo constants, so base zero suffices.
    basis = [sum(1 << x for x in range(16) if x & mon == mon)
             for mon in range(1, 16) if mon.bit_count() <= degree]
    bins = [0] * 5
    for code in range(1 << len(basis)):
        table = xor_all(t for i, t in enumerate(basis) if code >> i & 1)
        maximum = 0
        queue = [(0, 0, (0,))]
        for last, used, span in queue:
            maximum = max(maximum, len(span).bit_length() - 1)
            for h in range(last + 1, 16):
                if used & h or table >> h & 1:
                    continue
                new = tuple(x ^ h for x in span)
                if all(not (table >> x & 1) for x in new):
                    queue.append((h, used + h, span + new))
        bins[maximum] += 1
    return tuple(bins)


def cw_tests():
    old_new = []
    for n, s in ((100, 10), (100, 1), (20, 10), (21, 10), (23, 3)):
        old = max(0, (n + s) // (s + 1) - s)
        new = max(0, (n - s) // (s + 1))
        for j in range(new):
            require(n - (s + 1) * j > 2 * s, "extension")
        require(n - (s + 1) * new <= 2 * s, "stopping")
        old_new += [old, new]
    for s in range(1, 6):
        zeroes = sum(all((x >> (2 * j) & 3) == 0 for j in range(s))
                     for x in range(1 << (2 * s)))
        require(zeroes == 1, "OR threshold")
    return tuple(old_new)


def sizes():
    ans = []
    for n, d, s in ((1000, 2, 1), (1000, 3, 1), (1000, 3, 4), (2000, 2, 10)):
        remaining = n
        for j in range(n):
            linear = s * comb(j, d - 1)
            degree = s * sum((d - i) * comb(j, i) for i in range(d - 1))
            threshold = ball(remaining, min(remaining, degree // 2)) << (linear + 1)
            size = 1
            for w in range(1, remaining // 2 + 1):
                size += comb(remaining, w)
                if size > threshold:
                    require(ball(remaining, w - 1) <= threshold and
                            ball(remaining, w) > threshold, "cutoff")
                    remaining -= 2 * w
                    break
            else:
                ans.extend((j, remaining))
                break
    return tuple(ans)


def coefficients(columns):
    # Truth table of the first literal after the indicated linear substitution.
    return tuple(parity(x & sum((c & 1) << i for i, c in enumerate(columns)))
                 for x in range(1 << len(columns)))


def flip_counts(table, n):
    return tuple(sum(t ^ table[x ^ (1 << i)] for x, t in enumerate(table))
                 for i in range(n))


def collect():
    summary, rows = matrix_test()
    moment2, moment3 = read_tests()
    return dict(thin=thinning(), rank16=obstruction(), monomials=subfunctions(),
                moments2=moment2, moments3=moment3, transfer=transfer(), cuts=hierarchy(),
                matrix=summary, disjoint2=disjoint_counts(2), disjoint3=disjoint_counts(3),
                thresholds=cw_tests(), sizes=sizes(), rows=rows,
                dense=(1, 3, 5, 9, 17), sparse=(3, 12, 48, 192, 768))

EXPECTED = {
    "thin": (613, 2244, 702, 558, 23148, 133908),
    "rank16": (8, 1, 10737, 2048, 353362177, 134217728, 4, 256),
    "monomials": (10, 10, 1024, 7680),
    "moments2": (15625, 90480, 1555080, 35325480, 883749480, 13825),
    "moments3": (78125, 1396500, 36210210, 1060156950, 34308934710, 53240),
    "transfer": (875, 150, 2125, 977, 9576, 41988, 230964, 1506324, 11279796, 94428948),
    "cuts": (255, 1024, 128, 1, 9, 37, 93, 163),
    "matrix": (20, 8, 208, 2),
    "disjoint2": (0, 188, 730, 105, 1),
    "disjoint3": (0, 2443, 12890, 1050, 1),
    "thresholds": (0, 8, 49, 49, 0, 0, 0, 1, 3, 5),
    "sizes": (68, 64, 19, 74, 10, 202, 26, 26),
}


def matrix_valid(witness):
    rows = witness["rows"]
    return (len(rows) == 20 and rank(rows) <= 18 and
            all(row >> i & 1 for i, row in enumerate(rows)) and
            all((rows[i] >> j & 1) == (rows[j] >> i & 1)
                for i, j in combinations(range(len(rows)), 2)))


def dense_valid(witness):
    cols = witness["dense"]
    return rank(cols) == 5 and flip_counts(coefficients(cols), 5) == (32,) * 5


def sparse_valid(witness):
    cols = witness["sparse"]
    return (rank(cols) == 5 and all(not a & b for a, b in combinations(cols, 2))
            and flip_counts(coefficients(cols), 5) == (32, 0, 0, 0, 0))


def obligations():
    checks = {name: (lambda data, k=name: data[k] == EXPECTED[k]) for name in EXPECTED}
    checks.update(rows=matrix_valid, dense=dense_valid, sparse=sparse_valid)
    return checks


# MUTATE_DATA
def data_checks():
    witness = collect()
    edits = {}

    def change(label, name, i, replacement):
        edited = dict(witness)
        vals = list(edited[name])
        vals[i] = replacement
        edited[name] = tuple(vals)
        edits[label] = (name, edited)

    for key in EXPECTED:
        for j, val in enumerate(witness[key]):
            change(f"{key}.{j}", key, j, val + 1)
    for i, row in enumerate(witness["rows"]):
        change(f"diagonal.{i}", "rows", i, row ^ (1 << i))
        change(f"symmetry.{i}", "rows", i, row ^ (1 << ((i + 1) % 20)))
    change("lost-rank", "dense", 4, 3)
    change("lost-flip", "dense", 4, 16)
    change("overlap", "sparse", 3, 224)
    change("empty-support", "sparse", 1, 0)
    return witness, obligations(), edits


def main():
    data, checks, cases = data_checks()
    for label, (key, candidate) in cases.items():
        require(not checks[key](candidate), label)
    for name, check in checks.items():
        require(check(data), name)
        if name in EXPECTED:
            print(name, *data[name])
    print("basis flips", sum(flip_counts(coefficients(data["dense"]), 5)),
          sum(flip_counts(coefficients(data["sparse"]), 5)))


if __name__ == "__main__":
    main()
