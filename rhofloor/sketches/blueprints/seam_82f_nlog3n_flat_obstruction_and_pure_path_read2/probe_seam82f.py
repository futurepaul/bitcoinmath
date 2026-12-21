"""Finite checks of deletion, exterior rank, overlapping paths and rigidity."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import prod


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def table(op, a, b):
    return (op >> (2 * a + b)) & 1


@cache
def trees(lo, hi):
    if hi - lo == 1:
        return (lo,)
    return tuple((op, a, b) for mid in range(lo + 1, hi)
                 for a in trees(lo, mid) for b in trees(mid, hi)
                 for op in (6, 8, 14))


@cache
def invert(t):
    if type(t) is bool:
        return not t
    if type(t) is int:
        return -t
    g, a, b = t
    return 15 ^ g, a, b


def unary(t, zero, one):
    if zero == one:
        return bool(zero)
    return invert(t) if zero else t


@cache
def fix(t, x, value):
    if type(t) is int:
        if abs(t) == x:
            return bool(value ^ (t < 0))
        return t
    g, a, b = t
    u, v = fix(a, x, value), fix(b, x, value)
    if type(u) is bool:
        return unary(v, table(g, u, 0), table(g, u, 1))
    if type(v) is bool:
        return unary(u, table(g, 0, v), table(g, 1, v))
    return g, u, v


@cache
def stats(t):
    if type(t) is bool:
        return 0, 0, 0, 0
    if type(t) is int:
        return 1, 0, 0, 0
    g, a, b = t
    l, m, h, c = (x + y for x, y in zip(stats(a), stats(b)))
    nl = g.bit_count() % 2
    degree = int(type(a) is int) + int(type(b) is int)
    return l, m + nl, h + nl * (degree == 1), c + nl * (degree == 2)


def potential(t):
    l, m, h, _ = stats(t)
    return 158 * l - 53 * m - 8 * h


def drift(t, n):
    loss = sum(potential(t) - potential(fix(t, i, v))
               for i in range(1, n + 1) for v in (0, 1))
    return loss - 2 * (potential(t) + 53 * stats(t)[1] - 1)


def deletion():
    require((invert(True), invert(False)) == (False, True), "constant flips")
    result = []
    for n in range(2, 7):
        margins = [drift(t, n) for t in trees(1, n + 1)]
        require(min(margins) >= 0, "negative loss")
        result.append((len(margins), min(margins), sum(margins)))
    # The repeated pair below is complemented in both positions.
    # The outer cherry has no propagating deletion leaving two sibling leaves.
    sample = (14, (8, 1, 2), (6, (8, -1, -2), 3))
    require(stats(sample) == (5, 3, 0, 2), "pair counts")
    require(all(stats(fix(sample[2], x, 1))[0] == 1 for x in (1, 2)), "packing")
    result.append(tuple(drift((g, sample[1], sample[2]), 3) for g in (8, 14)))
    return tuple(result)


def basis(rows):
    pivots = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in pivots:
                pivots[k] = x
                break
            x ^= pivots[k]
    return tuple(pivots.values())


def span(rows):
    values = [0]
    for x in rows:
        values.extend([x ^ y for y in values])
    return values


def wedge(rows):
    terms = {0}
    for x in rows:
        out = set()
        for m in terms:
            for i in range(4):
                b = 1 << i
                if x & b and not m & b:
                    out.symmetric_difference_update((m ^ b,))
        terms = out
    return sum(1 << i for i, m in enumerate(monomials[len(rows)]) if m in terms)


monomials = tuple(tuple(i for i in range(16) if i.bit_count() == j) for j in range(5))


def cubic():
    profile = [0] * 16
    evaluations = tuple(tuple((x & v).bit_count() % 2 for x in range(16)) for v in range(16))
    for a, b, c in product(range(16), repeat=3):
        form = wedge((a, b, c))
        profile[form] += 1
        require(bool(form) == (len(basis((a, b, c))) == 3), "wedge rank")
        shift = (a % 2, b % 2, c % 2)
        truth = [(x ^ shift[0]) * (y ^ shift[1]) * (z ^ shift[2])
                 for x, y, z in zip(evaluations[a], evaluations[b], evaluations[c])]
        top = sum((sum(truth[x] for x in range(16) if x & m == x) % 2) << i
                  for i, m in enumerate(monomials[3]))
        require(top == form, "translation")
    return tuple(profile)


def space_mask(rows):
    return sum(1 << x for x in span(basis(rows)))


def planes():
    # Every 3-dimensional space of quadratic coefficients on four bits.
    spaces = {space_mask(rows) for rows in combinations(range(1, 64), 3)}
    divisors = {v: space_mask(wedge((v, 1 << i)) for i in range(4)) for v in range(1, 16)}
    hist = {}
    for w in spaces:
        if w.bit_count() != 8:
            continue
        dims = {v: (w & mask).bit_count().bit_length() - 1 for v, mask in divisors.items()}
        order = sorted(dims, key=dims.get, reverse=True)
        chosen = []
        for v in order:
            if len(basis(chosen + [v])) > len(chosen):
                chosen.append(v)
        best = sum(dims[v] for v in chosen)
        heavy = len(basis(v for v in dims if dims[v] >= 2))
        escape = sum(16 - 2 ** (dims[v] + 1) for v in dims)
        require(best <= 6, "pivot sum")
        require(heavy <= 4, "exceptional span")
        key = best, heavy, escape
        hist[key] = hist.get(key, 0) + 1
    return tuple(sorted(hist.items()))


def scale_bounds():
    cert = []
    for exponent in (16, 24, 40, 96):
        n = 1 << exponent
        d = 4 * exponent
        k = 8 * d
        b = 4 * k
        batches = (32 * d - 1).bit_length()
        require(4 * d + batches < k, "sampling rank")
        require(2 * F(1, 2 ** batches) <= F(1, 8 * d), "quotient miss")
        require(8 * n * b < n * n, "rank cap")
        contraction = F(1, 2) + F(1, 8 * d)
        scaled = (2 * contraction) ** d
        require(F(128, 100) < scaled < F(129, 100), "contraction calibration")
        require(n * n * contraction ** d + F(1, 8) < F(1, 2), "escape")
        # (3/4)^4 < 1/2, so rank tail is at most 2^(r-M/4).
        require(F(3, 4) ** 4 < F(1, 2), "tail base")
        slack = []
        leaves = 0
        for level in range(exponent + 1):
            s = 1 << level
            trials, rank = 128 * s * b, 8 * s * b
            log_count = (2 * s).bit_length() + 2 * s * (exponent + b)
            slack.append(min(trials // 4 - rank, rank) - log_count)
            leaves += trials * d * 4 * batches * (64 * n // s)
        require(len(slack) == exponent + 1, "dyadic endpoints")
        require(2 * len(slack) < 1 << min(slack), "union")
        cert.append((min(slack), leaves // n))
    return tuple(cert)


def path_check():
    # Each edge position belongs to two consecutive cyclic tests.
    probabilities = (F(1, 3), F(1, 2), F(3, 5), F(2, 7), F(3, 4))
    n = len(probabilities)
    domain = tuple(range(1 << n))
    coins = tuple(1 << i for i in range(n))
    weights = (1, 4, 3, 2, 5)
    law = {x: prod(p if x & bit else 1 - p for p, bit in zip(probabilities, coins))
           for x in domain}
    require(sum(law.values()) == 1, "mass")
    move = {x: tuple(w * (1 - p if x & bit else p)
                     for w, p, bit in zip(weights, probabilities, coins)) for x in domain}

    def sensitivity(row, x):
        return sum((cost for cost, bit in zip(move[x], coins) if row[x] != row[x ^ bit]), F(0))

    tests = [tuple(table(g, int(bool(x & coins[i])), int(bool(x & coins[(i + 1) % n])))
                   for x in domain) for i, g in enumerate((8, 14, 2, 11, 4))]
    local = [tuple(sensitivity(row, x) for x in domain) for row in tests]
    totals = []
    for gates in product((8, 14), repeat=n - 1):
        output = list(tests[-1])
        for i in reversed(range(n - 1)):
            output = [table(gates[i], a, b) for a, b in zip(tests[i], output)]
        reaches = set(domain)
        cap = [F(0)] * len(domain)
        independent = F(1)
        for i, row in enumerate(tests):
            reach = sum((law[x] for x in reaches), F(0))
            require(reach * reach <= independent, "survival")
            for x in reaches:
                cap[x] += local[i][x]
            if i != n - 1:
                active = {x for x in domain if row[x] == (gates[i] == 8)}
                reaches.intersection_update(active)
                independent *= sum(law[x] for x in active)
        side = [F(0), F(0)]
        for x in domain:
            w = sensitivity(output, x)
            require(w <= cap[x], "first blocker")
            side[output[x]] += law[x] * w
        require(side[0] == side[1], "directed influence")
        totals.append(side[1])
    # Non-indicator factors in the same two-read inequality.
    cross = sum(law[x] * prod(1 + row[x] for row in local) for x in domain)
    bound = prod(sum(law[x] * (1 + row[x]) ** 2 for x in domain) for row in local)
    require(cross * cross <= bound, "product moments")
    return min(totals), max(totals), sum(totals), cross, bound


def ternary_rank(matrix):
    rows = [list(row) for row in matrix]
    count = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(count, len(rows)) if rows[i][j] % 3), None)
        if pivot is None:
            continue
        rows[pivot], rows[count] = rows[count], rows[pivot]
        a = rows[count]
        for i in range(count + 1, len(rows)):
            b = rows[i]
            rows[i] = [(v * a[j] - u * b[j]) % 3 for u, v in zip(a, b)]
        count += 1
    return count


def ranks():
    summary = []
    for n in range(1, 6):
        m = 1 << n
        bits = [[(x & y).bit_count() % 2 for x in range(m)] for y in range(m)]
        signs = [[1 - 2 * z for z in row] for row in bits]
        require(ternary_rank(signs) == m, "Walsh basis")
        require(ternary_rank(bits) == m - 1, "bit rank")
        # Top XOR interaction with one distinguished coordinate.
        overlap = [[(x & y & 1) * (((x & y) >> 1).bit_count() % 2)
                    for x in range(m)] for y in range(m)]
        summary.append(ternary_rank(overlap))
    for n in range(16, 129):
        t = (n - 4) // 6
        require(50 * (t * (n - 7) - 3 * t * t) > n * n, "rounded rigidity")
    union = F(1, 16) + F(3, 50) * (F(16, 5) ** 2 + F(8, 5) ** 2)
    require(union < F(7, 8), "error ratio")
    return tuple(summary), union


def replay():
    return dict(loss=deletion(), wedge=cubic(), divisors=planes(), sampling=scale_bounds(),
                path=path_check(), rank=ranks())


REFERENCE = {
    "loss": ((3, 2, 214), (18, 2, 3412), (135, 2, 51182),
             (1134, 2, 689548), (10206, 2, 8911964), (736, 104)),
    "wedge": (1576,) + (168,) * 15,
    "divisors": (((2, 0, 204), 70), ((4, 0, 192), 560), ((4, 1, 192), 105),
                 ((6, 1, 168), 15), ((6, 2, 180), 630), ((6, 3, 168), 15)),
    "sampling": ((12254, 803158884352), (18382, 2899102924800),
                 (30638, 14307609804800), (73534, 209972361166848)),
    "path": (F(0), F(57419, 44100), F(345539, 44100), F(5371, 120), F(1409771529, 245000)),
    "rank": ((0, 1, 3, 7, 15), F(1661, 2000)),
}


def data_checks():
    witness = replay()
    obligations = {
        "trees": lambda w: w["loss"][:-1] == REFERENCE["loss"][:-1],
        "shared": lambda w: w["loss"][-1] == REFERENCE["loss"][-1],
        "top": lambda w: w["wedge"] == REFERENCE["wedge"],
        "pivots": lambda w: w["divisors"] == REFERENCE["divisors"],
        "budgets": lambda w: w["sampling"] == REFERENCE["sampling"],
        "influence": lambda w: w["path"][:3] == REFERENCE["path"][:3],
        "overlap": lambda w: w["path"][3:] == REFERENCE["path"][3:],
        "interaction": lambda w: w["rank"][0] == REFERENCE["rank"][0],
        "errors": lambda w: w["rank"][1] == REFERENCE["rank"][1],
    }
    mutations = {}
    for label, obligation, key, pos, replacement in (
        ("lost_tree", "trees", "loss", 1, (17, 2, 3412)),
        ("zero_slack", "trees", "loss", 0, (3, 0, 214)),
        ("missed_pair", "shared", "loss", -1, (736, 103)),
        ("wrong_dependence", "top", "wedge", 0, 1575),
        ("lost_cubic", "top", "wedge", 3, 167),
        ("large_span", "pivots", "divisors", -1, ((6, 4, 168), 15)),
        ("escape_count", "pivots", "divisors", 0, ((2, 0, 205), 70)),
        ("scale_rank", "budgets", "sampling", 0, (12255, 803158884352)),
        ("leaf_cost", "budgets", "sampling", 1, (18382, 2899102924801)),
        ("wrong_blocker", "influence", "path", 2, F(345538, 44100)),
        ("missing_factor", "overlap", "path", 3, F(5370, 120)),
        ("wrong_rank", "interaction", "rank", 0, (0, 1, 3, 7, 14)),
        ("loose_markov", "errors", "rank", 1, F(7, 8)),
    ):
        changed = list(witness[key])
        changed[pos] = replacement
        mutations[label] = obligation, dict(witness, **{key: tuple(changed)})
    return witness, obligations, mutations


def main():
    w, obligations, mutations = data_checks()
    for label, predicate in obligations.items():
        require(predicate(w), label)
    for label, (expected, damaged) in mutations.items():
        failed = [name for name, predicate in obligations.items() if not predicate(damaged)]
        require(failed == [expected], label)
    for name, expected in REFERENCE.items():
        require(w[name] == expected, (name, w[name]))
    print("deletion trees", sum(row[0] for row in w["loss"][:-1]), "shared margins", *w["loss"][-1])
    print("cubic products", sum(w["wedge"]), "dependent", w["wedge"][0])
    print("coefficient spaces", sum(count for key, count in w["divisors"]), "scale slacks",
          *(row[0] for row in w["sampling"]))
    print("path influence", *w["path"][:3], "overlap", *w["path"][3:])
    print("XOR intersection ranks", *w["rank"][0], "union", w["rank"][1])


if __name__ == "__main__":
    main()

