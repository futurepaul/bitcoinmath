"""Finite witnesses for the six loops. Bit positions start at zero."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb, prod
from functools import reduce
from operator import xor


def check(condition, label):
    if not condition:
        raise RuntimeError(label)


def parity(x):
    return x.bit_count() & 1


def total(xs):
    return reduce(xor, xs, 0)


def rank(rows):
    pivots = {}
    for v in rows:
        for _ in range(v.bit_length()):
            if v == 0:
                break
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def directions(vs, x):
    return total(v for i, v in enumerate(vs) if x >> i & 1)


def diff(f, vs, base=0):
    return total(f(base ^ directions(vs, x)) for x in range(1 << len(vs)))


def quartic(x):
    # Two diagonal blocks, plus a mixed term meeting the first block.
    return (int(x & 15 == 15) ^ int(x & 225 == 225)
            ^ (int(x & 240 == 240) << 1) ^ (parity(x) << 2))


def extraction():
    diagonal = [0, 0]
    ranks = Counter()
    mixed = 0
    for bits in product(range(4), repeat=3):
        prefix = [((v & 1) | ((v >> 1) << 4)) << i
                  for i, v in enumerate(bits)]
        pairs = [diff(quartic, prefix + [e]) for e in (8, 128)]
        a, b = pairs
        check(a & 2 == 0, 'triangular lower entry')
        diagonal[0] += a & 1
        diagonal[1] += b >> 1
        mixed += b & 1
        r = rank(pairs)
        check(r >= (a & 1) + (b >> 1), 'diagonal minor')
        ranks[r] += 1
        for base in (7, 199):
            for e, z in zip((8, 128), pairs):
                check(diff(quartic, prefix + [e], base) == z, 'constant polar')
        check(diff(quartic, prefix + prefix[:1]) == 0, 'alternation')
    check((diagonal, mixed) == ([8, 8], 8), 'diagonal probability')
    # High last-slot rank on a plane with vanishing fourth difference.
    vs = [17, 34, 68]
    plane = [0, 8, 128, 136]
    values = [diff(quartic, vs, x) for x in plane]
    check(len(set(values)) == 4, 'restricted difference rank')
    images = [len({quartic(x ^ directions(vs, i)) for x in plane})
              for i in range(8)]
    check(prod(images) >= len(values), 'image product')
    check(max(images) == 4, 'translate escape')
    # Density iteration on all subsets of the three-cube.
    n = 8
    steps = 0
    for mask in range(1 << n):
        prev = [mask]
        for _ in range(3):
            following = []
            for found in prev:
                for v in range(n):
                    following.append(sum(1 << i for i in range(n)
                                         if found >> i & found >> (i ^ v) & 1))
            old = Q(sum(x.bit_count() for x in prev), n * len(prev))
            new = Q(sum(x.bit_count() for x in following), n * len(following))
            check(new >= old ** 2, 'cube density')
            steps += 1
            prev = following
    check(steps == 768, 'cube cases')
    print('extraction', diagonal, mixed, sorted(ranks.items()), values, images, steps)


def wedge(x, y):
    return total(1 << (i | j) for i in range(x.bit_length()) if x >> i & 1
                 for j in range(y.bit_length()) if y >> j & 1 and i & j == 0)


def form_value(f, x):
    return parity(f & sum(1 << j for j in range(f.bit_length()) if j & x == j))


def compression():
    vs = [19, 37, 76, 145]
    offsets = [49, 83, 110, 21]
    # Sum three coefficients after a five-slot substitution.
    def test(draw):
        full = draw + [177]
        return total(diff(quartic, [full[i] for i in t])
                     for t in ((0, 1, 2, 3), (1, 2, 3, 4), (0, 2, 3, 4)))

    grid = [test([z ^ (v if x >> i & 1 else 0)
                  for i, (z, v) in enumerate(zip(offsets, vs))]) for x in range(16)]
    check(total(grid) == diff(quartic, vs) != 0, 'grid isolation')
    basis = [1 << x for x in range(32) if x.bit_count() == 2]
    stats = Counter()
    for u in range(1 << len(basis)):
        f = directions(basis, u)
        rows = [wedge(f, a) for a in basis]
        r = rank(rows)
        check(wedge(f, f) == 0, 'square zero')
        check(not f or r >= comb(3, 2), 'leading products')
        check(r + rank(wedge(f ^ basis[0], a) for a in basis) >= 3,
              'translation rank')
        stats[r] += 1
        if u % 31 == 0:
            g = directions(basis, 1023 ^ u)
            h = wedge(f, g)
            for s in range(32):
                if s.bit_count() == 4:
                    ds = [1 << i for i in range(5) if s >> i & 1]
                    top = diff(lambda x: form_value(f, x) & form_value(g, x), ds)
                    check(top == (h >> s & 1), 'Boolean product top')
    check(stats == {0: 1, 3: 155, 5: 868}, 'wedge ranks')
    check(2 ** 16 * 3 ** 256 < 4 ** 256 // 2 ** 16, 'sampling slack')
    print('compression', grid, sorted(stats.items()))


def augmented(x):
    return rank([3, x & 3, x >> 2])


def communication():
    count = 0
    for x, y in product(range(16), repeat=2):
        a, b = augmented(x), augmented(y)
        check(augmented(x ^ 15) == a, 'complement')
        check(augmented(x ^ y) <= a + b - 1, 'sum')
        check(augmented(x & y) <= a * b, 'product')
        if y in (0, 3, 5, 10, 12, 15):
            check(augmented(x & y) <= a + 1, 'one local factor')
        count += 1
    hist = Counter()
    for left in combinations(range(8), 4):
        right = [i for i in range(8) if i not in left]
        x = [directions([1 << i for i in left], k) for k in range(16)]
        y = [directions([1 << i for i in right], k) for k in range(16)]
        scores = []
        for shift in range(4):
            edges = [(i, 4 + (i + shift) % 4) for i in range(4)]
            cross = sum((i in left) != (j in left) for i, j in edges)
            ok = [all((w >> i ^ w >> j) & 1 == 0 for i, j in edges)
                  for w in range(256)]
            rows = [sum(ok[s ^ t] << j for j, t in enumerate(y)) for s in x]
            check(rank(rows) == 1 << cross, 'shifted rank')
            scores.append(cross)
        a = sum(i < 4 for i in left)
        check(sum(scores) == a ** 2 + (4 - a) ** 2, 'average crossing')
        hist[max(scores)] += 1
    check(count == 256, 'gate pairs')
    check(hist == {2: 16, 4: 54}, 'all balanced cuts')
    print('communication', count, sorted(hist.items()))


# Formula leaves have integer labels. Constants in holes have string labels.
def value(t, x):
    if type(t) is int:
        return x >> t & 1
    if type(t) is str:
        return int(t)
    op, l, r = t
    a, b = value(l, x), value(r, x)
    return {'&': a & b, '|': a | b, '^': a ^ b}[op]


def costs(t, base=16, path=''):
    if type(t) is int:
        return {path: (t, 1)}
    if type(t) is str:
        return {}
    op, l, r = t
    a = costs(l, base, path + '0')
    b = costs(r, base, path + '1')
    shared = {i for i, _ in a.values()} & {i for i, _ in b.values()}
    return {addr: (i, z * (base if op == '^' or i in shared else 1))
            for addr, (i, z) in (a | b).items()}


def subtree(t, path):
    for s in path:
        t = t[int(s) + 1]
    return t


def replace(t, path, hole):
    if not path:
        return hole
    op, l, r = t
    if path[0] == '0':
        return op, replace(l, path[1:], hole), r
    return op, l, replace(r, path[1:], hole)


def paths(t):
    yield ''
    if type(t) is tuple:
        for i in (0, 1):
            for p in paths(t[i + 1]):
                yield str(i) + p


TREE = ('&', ('|', ('&', 0, 1), ('^', 0, 2)),
        ('^', ('|', 1, 3), ('&', 0, ('|', 2, 3))))


def changes(tree, x):
    return {i for i in range(4) if value(tree, x) != value(tree, x ^ (1 << i))}


def fragments():
    leaves = costs(TREE)
    cases = old = new = 0
    ratios = Counter()
    for path in paths(TREE):
        top = subtree(TREE, path)
        outside = {i for p, (i, _) in leaves.items() if not p.startswith(path)}
        for hole in paths(top):
            if not hole:
                continue
            child = subtree(top, hole)
            plugs = [replace(top, hole, str(e)) for e in range(2)]
            for p, (i, weight) in costs(plugs[0]).items():
                var, parent = leaves[path + p]
                check(i == var, 'fragment variable')
                check(parent % weight == 0, 'fragment cost')
                ratios[parent // weight] += 1
                if i in outside:
                    check(parent >= 16 * weight, 'old exposure loss')
                    old += 1
                else:
                    new += 1
            for x in range(16):
                stay = changes(top, x) - changes(child, x)
                check(stay <= changes(plugs[value(child, x)], x), 'hole descent')
                cases += 1
    check((old, new, cases) == (48, 126, 672), 'old and new cases')
    # Prefix parities have conditional means one and eighth moments 128 after scaling.
    law = Counter()
    for x in range(256):
        y = [2 * parity(x & ((1 << i) - 1)) for i in range(1, 9)]
        law[sum(y)] += 1
        for i in range(8):
            past, now = sum(y[:i]), y[i]
            check((past + now) ** 8 <= past ** 8 + 256 * (past ** 7 * now + now ** 8),
                  'telescope')
    check(law == {2 * i: comb(8, i) for i in range(9)}, 'prefix signs')
    print('fragments', cases, old, new, sorted(ratios.items()))


def upper_cube(r):
    lo, hi = 0, 1 << 24
    for _ in range(25):
        if lo == hi:
            break
        mid = (lo + hi) // 2
        if mid ** 3 * r.denominator >= r.numerator << 72:
            hi = mid
        else:
            lo = mid + 1
    return Q(lo, 1 << 24)


def influence_tree(tree, means):
    V = Counter()
    for i, c in costs(tree).values():
        V[i] += c
    n = len(means)
    weights = [prod(p if x >> i & 1 else 1 - p for i, p in enumerate(means))
               for x in range(1 << n)]
    table = [value(tree, x) for x in range(1 << n)]
    z = sum(u * v for u, v in zip(weights, table))
    charges = []
    for i, p in enumerate(means):
        directed = [Q(0), Q(0)]
        d = Q(0)
        for x, w in enumerate(weights):
            if table[x] != table[x ^ (1 << i)]:
                directed[table[x]] += w * (1 - p if x >> i & 1 else p)
                d += w * p * (1 - p)
        check(directed == [d, d], 'directed charge')
        if i in V:
            charges.append(upper_cube(d ** 4 / V[i]))
    # l_(4/3), exponent 1/4 on V and 3/4 on variance give a stronger test.
    budget = z * (1 - z)
    check(budget == z - z ** 2, 'variance budget')
    check(sum(charges) <= budget, 'discounted finite norm')
    return sum(charges)


def influence():
    cases = 0
    checksum = Q(0)
    for ops in product('&|^', repeat=3):
        for label in range(4):
            t = (ops[0], (ops[1], 0, 1), (ops[2], label, 2))
            for nums in ((2, 2, 2, 2), (1, 3, 1, 3), (3, 2, 3, 1), (0, 2, 1, 4)):
                checksum += influence_tree(t, [Q(i, 4) for i in nums])
                cases += 1
    check(cases == 432, 'joins')
    checksum += influence_tree(TREE, [Q(2, 5)] * 4)
    balanced = ('|', ('&', 0, 0), ('&', 0, 0))
    comb_tree = ('|', 0, ('|', 0, ('|', 0, 0)))
    check(sum(c for _, c in costs(balanced).values()) == 4 * 16 ** 2,
          'balanced price')
    check(sum(c for _, c in costs(comb_tree).values()) == 16 + 16 ** 2 + 2 * 16 ** 3,
          'comb price')
    # Each fair parity edge changes, and the balanced expansion reads four.
    par = [parity(i) for i in range(16)]
    check(sum(par[x] != par[x ^ (1 << i)] for x in range(16) for i in range(4)) == 64,
          'parity edges')
    print('influence', cases, checksum)


def column(pair, prev):
    return (pair ^ (prev == 3)) | ((pair == 3) << 2)


def packed():
    hist = Counter()
    for prev in range(4):
        check(total(column(i, prev) for i in range(4)) == 4, 'option sum')
    for pairs in product(range(4), repeat=6):
        cols = [column(v, pairs[i - 1] if i else 0) for i, v in enumerate(pairs)]
        sums = [0]
        for c in cols:
            sums += [v ^ c for v in sums]
        hits = [i for i, v in enumerate(sums) if v == 4]
        shortest = min((s.bit_count() for s in hits), default=0)
        hist[shortest, any((s & t) == 0 for s in hits for t in hits)] += 1
    check(hist == {(0, False): 1549, (2, False): 1090, (3, False): 972,
                   (2, True): 467, (3, True): 18}, 'packing histogram')
    # A local (nontriangular dependence unnecessary) two-block instance.
    vs = [7, 56, 448, 3584]
    cols = [1, 2, 7] * 4
    trials = 0
    for base in range(4096):
        addr = lambda w: parity(w & 36) | (parity(w & (36 << 6)) << 1)
        for i in (0, 1):
            for j in (2, 3):
                live = (vs[i], vs[j])
                check([addr(base ^ directions(live, s)) for s in range(4)]
                      == [addr(base) ^ s for s in range(4)], 'address permutation')
                trials += 1
        check(directions(cols, base) & 3 == directions(cols, base ^ vs[base % 4]) & 3,
              'free common bits')
    check(trials == 16384, 'address cases')
    # Exact oriented endpoint density with two blocks of length three.
    for high in (0, 1):
        freq = Counter()
        for i in range(3):
            for j in range(3, 6):
                mask = (1 << i) | (1 << j)
                for x in range(64):
                    freq[(x & ~mask) | (mask if high else 0)] += 1
        variance = Q(0)
        for x in range(64):
            signs = [2 * ((x >> j) & 1) - 1 for j in range(6)]
            density = prod(1 + Q((2 * high - 1) * sum(block), 3)
                           for block in (signs[:3], signs[3:]))
            check(Q(freq[x], 9) == density, 'endpoint density')
            variance += (density - 1) ** 2 / 64
        check(variance == Q(7, 9), 'product variance')
    # An OR of two ANDs has opposite slopes after complementary substitution.
    arr = [(s & v) | ((1 - s) & (1 - v)) for s, v in product(range(2), repeat=2)]
    check(arr == [1, 0, 0, 1], 'unate obstruction')
    print('packing', sorted(hist.items()), trials, variance, arr)


def data_checks():
    witness = dict(
        slots=[17, 34, 68], plane=[8, 128], mixed=[1, 32, 64, 128],
        root=15, other=240, mask=85, shift=1,
        price=[16, 256, 4096, 4096], charge=Q(1, 4),
        cols=[1, 2, 7, 1, 2, 7], pack=[7, 56],
        target=36, density=Q(7, 9))
    def rank_test(w):
        return rank(diff(quartic, w['slots'] + [v]) for v in w['plane']) == 2

    def cut_test(w):
        mask, s = w['mask'], w['shift']
        return sum(((mask >> i) ^ (mask >> (4 + (i + s) % 4))) & 1
                   for i in range(4)) == 4

    def price_test(w):
        tree = ('|', 0, ('|', 0, ('|', 0, 0)))
        return w['price'] == [v for _, v in costs(tree).values()]

    def edge_test(w):
        return sum(parity(i) != parity(i ^ 1) for i in range(16)) == 64 * w['charge']

    checks = {
        'contraction': rank_test,
        'mixed': lambda w: diff(quartic, w['mixed']) == 1,
        'top': lambda w: wedge(1 << w['root'], 1 << w['other']) == 1 << 255,
        'cut': cut_test,
        'branch': price_test,
        'edge': edge_test,
        'disjoint': lambda w: w['pack'][0] & w['pack'][1] == 0,
        'kernel': lambda w: all(directions(w['cols'], v) & 3 == 0 for v in w['pack']),
        'detected': lambda w: all(parity(w['target'] & v) == 1 for v in w['pack']),
        'variance': lambda w: (1 + Q(1, 3)) ** 2 == 1 + w['density']}
    changeset = {
        'repeated slot': ('contraction', dict(slots=[17, 17, 68])),
        'collapse plane': ('contraction', dict(plane=[8, 8])),
        'lost mixed value': ('mixed', dict(mixed=[2, 32, 64, 128])),
        'overlap': ('top', dict(root=31)),
        'wrong shift': ('cut', dict(shift=2)),
        'omitted ancestor': ('branch', dict(price=[16, 256, 256, 4096])),
        'double edge': ('edge', dict(charge=Q(1, 2))),
        'reuse column': ('disjoint', dict(pack=[7, 7])),
        'broken cancellation': ('kernel', dict(cols=[1, 2, 6, 1, 2, 7])),
        'miss target': ('detected', dict(target=4)),
        'add variances': ('variance', dict(density=Q(2, 3)))}
    return witness, checks, {label: (name, witness | change)
                             for label, (name, change) in changeset.items()}


def main():
    extraction()
    compression()
    communication()
    fragments()
    influence()
    packed()
    data, tests, damage = data_checks()
    check(all(test(data) for test in tests.values()), 'witness')
    for label, (expected, candidate) in damage.items():
        observed = next((name for name, test in tests.items() if not test(candidate)), None)
        check(observed == expected, label)
    print('obligations', len(tests), 'negative controls', len(damage))


if __name__ == '__main__':
    main()
