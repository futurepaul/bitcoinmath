"""Six finite falsification tests for the claims in SEAM_REPORT.md."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def clog(x):
    return (x - 1).bit_length()


def parity(x):
    return x.bit_count() & 1


def bit(x, j):
    return (x >> j) & 1


def table(n, fn):
    return tuple(int(fn(x)) for x in range(1 << n))


def examples(n):
    def tree(x, i, j, op):
        if j - i == 1:
            return bit(x, i)
        k = (i + j) // 2
        a, b = tree(x, i, k, 1 - op), tree(x, k, j, 1 - op)
        return a & b if op else a | b

    return [
        table(n, parity),
        table(n, lambda x: 2 * x.bit_count() > n),
        table(n, lambda x: tree(x, 0, n, 1)),
        table(n, lambda x: x.bit_count() == n),
        table(n, lambda x: x.bit_count() % 3 == 0),
        table(n, lambda x: parity((x >> (n // 2)) & x & ((1 << (n // 2)) - 1))),
    ]


def small(n):
    if n <= 3:
        return product((0, 1), repeat=1 << n)
    return examples(n)


def fiber(f, b):
    return [i for i, v in enumerate(f) if v == b]


def edges(n, f):
    return {j: next((x for x in range(1 << n) if f[x] != f[x ^ (1 << j)]), None)
            for j in range(n)}


def psd_rank(matrix):
    """Exact symmetric elimination. A zero pivot must have zero remaining row."""
    a = [list(map(Fraction, row)) for row in matrix]
    rank = 0
    for i, row in enumerate(a):
        if row[i] < 0:
            return -1
        if not row[i]:
            if any(row[i + 1:]):
                return -1
            continue
        rank += 1
        for j in range(i + 1, len(a)):
            if a[j][i]:
                t = a[j][i] / row[i]
                for k in range(i + 1, len(a)):
                    a[j][k] -= t * row[k]
    return rank


def gram_slack(m, cap):
    return [[cap * (i == j) - sum(a * b for a, b in zip(x, y))
             for j, y in enumerate(m)] for i, x in enumerate(m)]


def spectral():
    cases = tight = 0
    for n in range(2, 7):
        k = n // 2 + 1
        expected = [n * n, k * (n - k + 1), n, n]
        for i, f in enumerate(examples(n)):
            u, v = sorted([fiber(f, b) for b in range(2)], key=len)
            for signed in (False, True):
                m = [[(-1 if signed and parity(x & (y >> 1)) else 1)
                      * ((x ^ y).bit_count() == 1) for y in v] for x in u]
                cap = expected[i] if i < len(expected) else n * n
                rank = psd_rank(gram_slack(m, cap))
                check(rank >= 0 and any(map(any, m)), "spectral cap")
                if not signed and i < len(expected):
                    check(rank < len(u) and psd_rank(gram_slack(m, cap - 1)) == -1,
                          "wrong exact spectral radius")
                    tight += 1
                cases += 1
            # Non-edge signed matrix, first-difference decomposition.
            weights = {(x, y): 1 - 2 * parity(x & y) for x in u for y in v}
            parts = [sum(abs(w) for (x, y), w in weights.items()
                         if ((x ^ y) & -(x ^ y)) == 1 << j) for j in range(n)]
            masks = [sum(abs(w) for (x, y), w in weights.items() if bit(x ^ y, j))
                     for j in range(n)]
            check(sum(parts) == len(weights) and all(a <= b for a, b in zip(parts, masks)),
                  "sign-invariant entry norm")
    for op in (min, max):
        f = table(2, lambda x: op(bit(x, 0), bit(x, 1)))
        a, b = sorted([fiber(f, i) for i in (0, 1)], key=len)
        check(sum((a[0] ^ y).bit_count() == 1 for y in b) == 2, "submodularity witness")
    check(psd_rank([[0, 1], [1, 0]]) == -1, "zero pivot rejection")
    print(f"1 spectral: {cases} PSD caps, {tight} exact radii; submodularity 4 > 2")


def distance(f, words):
    return min((words[x] ^ words[y]).bit_count()
               for x in fiber(f, 0) for y in fiber(f, 1))


def projection():
    count = dual = 0
    for n in range(2, 7):
        for f in small(n):
            sensitive = [(j, x) for j, x in edges(n, f).items() if x is not None]
            if not sensitive:
                continue
            active = sum(1 << j for j, _ in sensitive)
            raw = [x & active for x in range(1 << n)]
            check(distance(f, raw) == 1, "raw signature")
            # All possible one-bit features up to three variables, then a named bank.
            for h in small(n):
                separated = sum(h[x] != h[x ^ (1 << j)] for j, x in sensitive)
                cost_floor = sum(v is not None for v in edges(n, h).values())
                check(separated <= cost_floor, "essential-edge dual")
                dual += 1
            count += 1
    weak = mixed = 0
    for n in range(2, 7):
        # Alice sends x[0], Bob sends y[0]. If equal, solve the other row.
        g = examples(n)[0]
        pairs = Counter((g[x], g[x] ^ bit(x, 0), bit(x, 0)) for x in range(1 << n))
        check(len(pairs) == 4 and set(pairs.values()) == {1 << (n - 2)}, "masked bit")
        mixed += 1
        for x in fiber(g, 1):
            for y in fiber(g, 1):
                # Outer AND: Alice (1,1), Bob (1,0). Row 1 is fixed here.
                a, b = (x, 1), (y, 0)
                i = int(bit(x ^ y, 0) == 0)
                check(bit(a[i] ^ b[i], 0) == 1, "illegal weak answer")
                weak += g[a[i]] == g[b[i]]
    check(weak == sum(1 << (2 * n - 3) for n in range(2, 7)), "weak leakage count")
    print(f"2 unrestricted distance: {count} tables, {dual} feature dual tests;"
          f" {mixed} masked bits, {weak} weak-only answers")


def binom_tail(n, p, cutoff, upper):
    a, b = p.numerator, p.denominator
    indices = range(cutoff + 1, n + 1) if upper else range(cutoff + 1)
    return Fraction(sum(comb(n, j) * a**j * (b - a)**(n - j) for j in indices), b**n)


def decode(f, words, masks, centers, d, sample):
    """Construct the two-list ambiguity table using full distances, then thin."""
    labels = {}
    for x, w in enumerate(words):
        near = [[j for j, c in enumerate(cs) if 4 * ((w ^ words[c]) & m).bit_count() < d]
                for cs, m in zip(centers, masks)]
        for pair in product(*near):
            check(labels.setdefault(pair, f[x]) == f[x], "ambiguous pair")
    p = min(Fraction(1), Fraction(32 * clog(256 * sum(map(len, centers))), d))
    errors = 0
    for x, w in enumerate(words):
        hits = [next((j for j, c in enumerate(cs)
                      if 16 * ((w ^ words[c]) & m & sample).bit_count() <= p * d), None)
                for cs, m in zip(centers, masks)]
        if None in hits:
            guess = 0 if hits[0] is not None else 1
        else:
            guess = labels.get(tuple(hits), 0)
        errors += guess != f[x]
    return errors


def compression():
    tested = 0
    for n in range(2, 7):
        for f in small(n):
            if len(set(f)) < 2:
                continue
            # One private minterm per word, plus a leaky raw bit.
            words = [(1 << (x + 1)) | bit(x, 0) for x in range(len(f))]
            m0 = sum(1 << (x + 1) for x in fiber(f, 1))
            masks = (m0 | 1, ((1 << (len(f) + 1)) - 1) ^ (m0 | 1))
            centers = ([next(x for x in fiber(f, 0) if bit(x, 0) == b)
                        for b in sorted({bit(x, 0) for x in fiber(f, 0)})], [fiber(f, 1)[0]])
            d = distance(f, words)
            check(decode(f, words, masks, centers, d, masks[0] | masks[1]) == 0,
                  "two-list decoder")
            tested += 1

        # Both lists have one entry. A single noisy coordinate is within radius.
        f = examples(n)[0]
        block = (1 << 256) - 1
        words = [(block << (256 * x + 1)) | bit(x, 0) for x in range(len(f))]
        masks = [sum(block << (256 * x + 1) for x in fiber(f, 1 - b)) | (1 - b)
                 for b in range(2)]
        centers = [[0], [1]]
        sample = sum(((1 << 144) - 1) << (256 * x + 1) for x in range(len(f)))
        d = distance(f, words)
        check(d == 512 and decode(f, words, masks, centers, d, sample) == 0, "thinning")
        check(decode(f, words, masks, centers, d, 0) > 0, "empty sample should fail")
    p = Fraction(9, 16)
    check(0 < binom_tail(128, p, 18, False) <= Fraction(1, 512), "far tail")
    check(0 < binom_tail(32, Fraction(9, 64), 18, True) <= Fraction(1, 256), "near tail")
    check(17**8 < 2 * 16**8, "error volume base")
    for r in (8, 9, 10):
        size = 1 << r
        ball = sum(comb(size, j) for j in range(size // 32 + 1))
        check(ball < 1 << (size // 4), "Hamming ball")
        check(size**2 * (1 << (size // 2)) < comb(size, size // 2), "balanced union")
    print(f"3 compression: {tested} exact decodes, 5 noisy thinnings, 5 rejected empty"
          " samples, 2 rational tails, 3 Hamming balls")


def field_times(a, b, k):
    modulus = (0, 3, 7, 11)[k]
    x = 0
    while b:
        if b & 1:
            x ^= a
        b >>= 1
        a <<= 1
        if bit(a, k):
            a ^= modulus
    return x


def menu(n, k):
    # Preimages of the one-dimensional subspaces over GF(2^k).
    mask = (1 << k) - 1
    killed = [set() for _ in range((1 << k) + 1)]
    for u in range(1 << n):
        x, y = u & mask, (u >> k) & mask
        for a in range(1 << k):
            if y == field_times(a, x, k):
                killed[a].add(u)
        if not x:
            killed[-1].add(u)
    check(set.union(*killed) == set(range(1 << n)), "menu coverage")
    for part in killed:
        check(len(part) == 1 << (n - k) and all(a ^ b in part for a in part for b in part),
              "bad kernel")
    check((len(killed) - 1) * ((1 << (n - k)) - 1) < (1 << n) - 1, "menu lower bound")


def affine():
    total = optimal = extra = menus = 0
    for n in range(2, 7):
        for k in range(1, min(n, 3) + 1):
            if n >= 2 * k:
                menu(n, k)
                menus += 1
            valid = coordinate = one_more = 0
            for cols in combinations(range(1, 1 << n), k):
                span = {0}
                for c in cols:
                    span |= {x ^ c for x in span}
                if len(span) != 1 << k:
                    continue
                valid += 1
                mass = sum(c.bit_count() for c in cols)
                active = 0
                for c in cols:
                    active |= c
                # Average over input permutations, indexed by parity weight.
                sums = [0] * (n + 1)
                spectrum = [0] * (k + 1)
                for u in range(1, 1 << n):
                    w = sum(parity(u & c) for c in cols)
                    sums[u.bit_count()] += w
                    spectrum[w] += 1
                    check(w <= sum((u & c).bit_count() for c in cols), "pushforward")
                check(spectrum == [(comb(k, t) << (n - k)) - int(t == 0)
                                   for t in range(k + 1)], "advice spectrum")
                check(sums[1] == mass and active.bit_count() >= k, "affine unit bound")
                check(all(n * sums[j] <= j * comb(n, j) * mass for j in range(1, n + 1)),
                      "symmetrized extremizer")
                if mass == k:
                    check(all(c.bit_count() == 1 for c in cols), "noncoordinate minimizer")
                    coordinate += 1
                elif mass == k + 1:
                    one_more += 1
            check(valid > 0 and coordinate == comb(n, k), "minimizer counts")
            if n > 2 or k > 1:
                check(one_more > 0, "one extra bit example")
            total += valid
            optimal += coordinate
            extra += one_more
    print(f"4 affine: {total} full-rank column sets, {optimal} coordinate,"
          f" {extra} one extra entry, {menus} optimal menus")


# Formulas use signed 1-based literals and gate tuples. Keep all occurrences.
def negate(a):
    if type(a) is bool:
        return not a
    if type(a) is int:
        return -a
    gate, b, c = a
    if gate == "^":
        return (gate, negate(b), c)
    return ("|" if gate == "&" else "&", negate(b), negate(c))


def mux(args, f):
    if not args:
        return bool(f[0])
    x, *rest = args
    return ("|", ("&", x, mux(rest, f[1::2])), ("&", negate(x), mux(rest, f[::2])))


def flatten(a):
    """A hostile distributivity rewrite across a row boundary."""
    if type(a) is not tuple:
        return a
    gate, b, c = a
    if gate == "&" and type(b) is tuple and b[0] == "|":
        return ("|", ("&", b[1], c), ("&", b[2], c))
    return (gate, flatten(b), flatten(c))


def analyze(expr, n):
    """Return (syntactic support, truth table, leaf count, children)."""
    if type(expr) is bool:
        return (0, ((1 << (1 << n)) - 1) * expr, 0, ())
    if type(expr) is int:
        j = abs(expr) - 1
        col = sum((bit(x, j) ^ (expr < 0)) << x for x in range(1 << n))
        return (1 << j, col, 1, ())
    op, left, right = expr
    a, b = analyze(left, n), analyze(right, n)
    u, v = a[1], b[1]
    val = {"&": u & v, "|": u | v, "^": u ^ v}[op]
    return (a[0] | b[0], val, a[2] + b[2], (a, b))


def cut(info, mask):
    support, values, cost, kids = info
    if not support & mask:
        return []
    if not support & ~mask:
        return [(values, cost)]
    return [pair for kid in kids for pair in cut(kid, mask)]


def audit_cut(info, start, size, target):
    gates = cut(info, ((1 << size) - 1) << start)
    words = [sum(bit(v, x << start) << j for j, (v, _) in enumerate(gates))
             for x in range(1 << size)]
    pairs = [(x, y) for x in fiber(target, 0) for y in fiber(target, 1)]
    x, y = min(pairs, key=lambda pair: (words[pair[0]] ^ words[pair[1]]).bit_count())
    d = (words[x] ^ words[y]).bit_count()
    check(d > 0 and d <= sum(cost for _, cost in gates), "separation in cut")
    return d, (x, y), len(set(words)), sum(cost for _, cost in gates)


def iteration():
    count = altered = 0
    for n in range(2, 7):
        for f in examples(n):
            if any(x is None for x in edges(n, f).values()):
                continue
            for op in ("|", "^"):
                args = [(op, 2*j + 1, 2*j + 2) for j in range(n)]
                g = (0, 1, 1, int(op == "|"))
                canonical = mux(args, f)
                for expr in (canonical, flatten(canonical)) if op == "|" else (canonical,):
                    # Fix the table but keep its constant branches.
                    info = analyze(expr, 2 * n)
                    cuts = [audit_cut(info, 2*j, 2, g) for j in range(n)]
                    check(sum(c[3] for c in cuts) == info[2], "leaf partition")
                    changed = sum(c[0] for c in cuts)
                    check(n <= changed <= info[2], "outer projection budget")
                    if expr == canonical:
                        last = sum(x != y for x, y in zip(f, f[1 << (n - 1):]))
                        check([c[0] for c in cuts] == [2 << j for j in range(n - 1)] + [last]
                              and all(c[2] == 2 for c in cuts),
                              "canonical cut growth")
                    else:
                        altered += any(c[2] > 2 for c in cuts)
                    for x in range(1 << (2*n)):
                        a = sum(g[(x >> (2*j)) & 3] << j for j in range(n))
                        check(bit(info[1], x) == f[a], "composition table")
                    for a in range(1 << n):
                        x = sum(c[1][bit(a, j)] << (2*j) for j, c in enumerate(cuts))
                        check(bit(info[1], x) == f[a], "minimum-distance representatives")
                    count += 1
    check(altered > 0, "rewrite did not split any row")
    # Three levels with a shared nonlinear 2-bit table.
    g = (1, 1, 1, 0)
    circuits = list(range(1, 9))
    target = (0, 1)
    width = 1
    targets = [target]
    while len(circuits) > 1:
        circuits = [mux(circuits[i:i + 2], g) for i in range(0, len(circuits), 2)]
        mask = (1 << width) - 1
        target = table(2 * width, lambda x: g[target[x & mask] + 2 * target[x >> width]])
        targets.append(target)
        width *= 2
    info = analyze(circuits[0], 8)
    ds = [[audit_cut(info, j, 1 << h, targets[h])[0] for j in range(0, 8, 1 << h)]
          for h in range(4)]
    check(ds[-1] == [1] and sum(ds[0]) == 108 and info[2] == 6**3, "three-level mass")
    check(ds[2] == [2, 1] and ds[1] == [4, 2, 8, 4], "merged constant branches")
    for h in range(3):
        for j, d in enumerate(ds[h + 1]):
            check(min(ds[h][2*j:2*j+2]) >= d, "edge recurrence")
    # Nonvacuous compression factors and all-restriction union bound.
    for r in (1024, 4096, 16384):
        q = 2 << ((r.bit_length() - 1) // 2)
        a = clog(512 * r**2)
        b = clog(2*r + 20)
        loss = 4096 * r**2 * a * b
        check(2*q*r**2 + r**4 <= (1 << (q - 3)), "list budget")
        check((1 << (q - 1)) > 2*r + 2, "subcube union bound")
        gain = sum(max(0, t - clog(loss)) for t in range(q, r + 1))
        check(3*gain > r*r, "nontrivial geometric gain")
    print(f"5 iteration: {count} formulas, {altered} split cuts;"
          f" three-level masses {list(map(sum, reversed(ds)))}, 3 large regimes")


def first_diff(x, y):
    diff = x ^ y
    return (diff & -diff).bit_length() - 1


def mix(groups):
    total = groups[0] ^ groups[1] ^ groups[2] ^ groups[3]
    return tuple(total ^ x for x in groups)


def vector_tests():
    tuples = avoided = 0
    for r in range(2, 7):
        v = r // 2
        m, labels = 1 << r, 1 << v
        h = tuple((x ^ (x >> v)) & (labels - 1) for x in range(m))
        # A single collapsed fiber. Every other label exposes all raw bits.
        words = [a | ((x if a else 0) << v) for x, a in enumerate(h)]
        costs = [max(min(((w ^ words[y]).bit_count(), y) for y in fiber(h, a))[0]
                     for a in range(labels)) for w in words]
        q = min(costs)
        ref = costs.index(q)
        base = words[ref]
        reps = [min(fiber(h, a), key=lambda y: (base ^ words[y]).bit_count())
                for a in range(labels)]
        check(q > 0 and len(set(words)) == m - m // labels + 1, "vector leakage")
        check(sum(w == 0 for w in words) == m // labels, "one dense fiber")
        for w, far in zip(words, costs):
            ball = [x for x in range(m) if 64 * (words[x] ^ w).bit_count() <= q]
            check(far >= q and len({h[x] for x in ball}) < labels, "missing label")
            avoided += 1
        dnfs = [[a for a, y in enumerate(reps) if bit(words[y] ^ base, j)]
                for j in range(r + v)]
        check(sum(map(len, dnfs)) <= labels * q, "literal replacement budget")
        rebuilt = [base ^ sum((a in terms) << j for j, terms in enumerate(dnfs))
                   for a in range(labels)]
        check(rebuilt == [words[y] for y in reps], "DNF decoding")
        for parts in product(range(labels), repeat=4):
            xs = [reps[a] for a in mix(parts)]
            check(mix([h[x] for x in xs]) == parts, "four-tag XOR recovery")
            tuples += 1
    for k in (512, 1024, 2048):
        v, r = k // 4, k - 2
        c, b = r + 5, clog(2*r + 20)
        check((1 << (r - 3*v)) > (1 << (k // 8)) * 10 * 16384 * c * b * v,
              "vector multiplier")
    return tuples, avoided


def padding(n, g):
    # Keep tautologies syntactically mixed with a separate outer variable.
    y = n + 1
    expr = ("&", mux(list(range(1, n + 1)), g), y)
    for j in range(1, n + 1):
        expr = ("&", expr, ("|", ("|", j, y), ("|", -j, -y)))
    info = analyze(expr, n + 1)
    d, _, distinct, _ = audit_cut(info, 0, n, g)
    pieces = cut(info, (1 << n) - 1)
    check(len(pieces) == 2*n + 1 and d == 3 and distinct == 1 << n, "padding")
    check(all(bit(pieces[0][0], x) == g[x] for x in range(1 << n)), "sublist recovery")
    check(all(bit(info[1], x) == (g[x % len(g)] & bit(x, n))
              for x in range(2 * len(g))), "padding changed the target")


def hostile():
    strong = cuts = collapses = 0
    for n in range(2, 7):
        g = examples(n)[0]
        padding(n, g)
        a, b = fiber(g, 1), fiber(g, 0)
        row = Counter()
        row1 = Counter()
        # Expand both independent row games. Bob's final choice in the
        # double-negative branch uses the low bit of his second row.
        for u, v in product(a, b):
            j = first_diff(u, v)
            check(g[u] != g[v] and bit(u ^ v, j), "bad strong answer")
            row[u, j] += 1
            row1[bit(v, 0)] += 1
        check(len(row) == len(a) * n and set(row1) == {0, 1}, "missing switch")
        check(set(row1.values()) == {len(a) * len(b) // 2}, "unbalanced switch")
        # One negative row: either ordinary row game times a free equal-output row.
        single = 2 * sum(row.values()) * len(a)**2
        # Two negative rows: check every prefix has both continuations.
        double = sum(count * row1[choice] for count in row.values() for choice in (0, 1))
        check(single + double == len(a)**2 * (len(g)**2 - len(a)**2), "protocol coverage")
        strong += single + double
        # Full row-0 list contains g once and one literal for every (u,j).
        words = [g[x] | sum((1 ^ bit(x ^ u, j)) << (i + 1)
                            for i, (u, j) in enumerate(row)) for x in range(len(g))]
        check(distance(g, words) == len(a) + 1, "raw cut distance")
        for mask in range(1 << n):
            k0 = len({x & mask for x in b})
            k1 = len({x & ~mask for x in a})
            check(k0 * k1 >= len(a), "heavy coordinate partition")
            cuts += 1
        # Parity towers, including uneven last groups.
        for groups in range(2, n):
            for x in range(1 << n):
                folded = [sum(bit(x, j) for j in range(t, n, groups)) & 1
                          for t in range(groups)]
                check(sum(folded) % 2 == g[x], "parity tower")
                collapses += 1
    check(collapses > 100 and strong > 1000000, "hostile family coverage")
    tuples, balls = vector_tests()
    print(f"6 hostile: {strong} strong input pairs by products, {cuts} mask splits,"
          f" {collapses} tower identities, {tuples} XOR tuples, {balls} balls, 5 padded formulas")


if __name__ == "__main__":
    spectral()
    projection()
    compression()
    affine()
    iteration()
    hostile()
