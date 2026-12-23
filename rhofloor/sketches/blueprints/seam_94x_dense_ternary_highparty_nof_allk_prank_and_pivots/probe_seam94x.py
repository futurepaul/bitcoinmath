#!/usr/bin/env python3
"""Small exact checks for the six loops. No external data."""
from collections import Counter, defaultdict
from fractions import Fraction as Rat
from itertools import product
from math import comb, prod


def require(ok, where):
    if not ok:
        raise ValueError(where)


def submasks(mask):
    a = mask
    for _ in range((1 << mask.bit_count()) - 1):
        yield a
        a = (a - 1) & mask
    yield 0


def rank2(rows):
    basis = {}
    for x in rows:
        for _ in range(x.bit_length() + 1):
            if not x:
                break
            j = x.bit_length()
            if j not in basis:
                basis[j] = x
                break
            x ^= basis[j]
            require(x.bit_length() < j, "pivot clearance")
    return len(basis)


def rankp(rows, p):
    basis = {}
    for row in rows:
        a = list(row)
        for i in range(len(a)):
            x = a[i]
            if x % p:
                if i not in basis:
                    inv = pow(x, -1, p)
                    basis[i] = [v * inv % p for v in a]
                    break
                a = [(v - x * w) % p for v, w in zip(a, basis[i])]
    return len(basis)


def graph():
    # All bipartite edit graphs on 3+3 bits. Maximize over full cuts.
    phases = [0]
    for shift in range(3):
        a = 0
        for i in range(3):
            a |= 1 << (3 * i + (i + shift) % 3)
            phases.append(a)
    distances = []
    signs = []
    for a in range(512):
        rows = [(a >> (3 * i)) & 7 for i in range(3)]
        cols = [sum(((v >> j) & 1) << i for i, v in enumerate(rows))
                for j in range(3)]
        polar = [v << 3 for v in rows] + cols
        distances.append(max(rank2(v & ~s for i, v in enumerate(polar)
                                   if s >> i & 1) for s in range(32)))
        if a in phases:
            signs.append([(-1) ** sum((v & y).bit_count()
                                      for i, v in enumerate(rows) if x >> i & 1)
                          for x, y in product(range(8), repeat=2)])
    # Dynamic minimization over all corrections on each graph.
    minima = [distances]
    profile = Counter()
    for g in range(512):
        if g:
            e = g & -g
            prev = minima[g ^ e]
            minima.append([min(v, prev[i ^ e]) for i, v in enumerate(prev)])
        d = minima[g]
        for a in phases:
            radii = {d[a ^ b] for b in phases}
            require(radii == set(range(1 + max(radii))), 'skipped radius')
            require(max(radii) >= (g != 511), 'lost center')
            profile[max(radii)] += 1
    return rankp(signs, 5), tuple(profile[j] for j in range(4))


def linear(a, x):
    return sum(a[i] for i in range(len(a)) if x >> i & 1) % 3


def split(rows, legal):
    cells = defaultdict(list)
    for x in range(64):
        cells[tuple(linear(row, x) for row in rows)].append(x)
    pairs, rest = [], []
    for group in cells.values():
        while group:
            a = group.pop()
            for i, b in enumerate(group):
                if legal(a ^ b):
                    pairs.append((a, group.pop(i)))
                    break
            else:
                rest.append(a)
    require(sorted([x for pair in pairs for x in pair] + rest)
            == list(range(64)), 'partition')
    return pairs, rest


def twist(x, y):
    # Dense mixed matrix with two earlier parameters as linear observations.
    u = [i for i in range(6) if x >> i & 1]
    v = [j for j in range(6) if y >> j & 1]
    return sum(1 + ((i * j + i + j) % 5 < 2) for i in u for j in v) % 3


def pairing():
    rows = ((1, 1, 1, 1, 1, 1), (1, 2, 0, 2, 1, 1))
    xs, rest = split(rows, lambda z: z.bit_count() >= 3)
    hit, miss, coeff = 0, 64 * len(rest), Counter()
    for a, b in xs:
        cross = tuple((twist(b, 1 << j) - twist(a, 1 << j)) % 3
                      for j in range(6))
        ys, singles = split((rows[0], cross),
                            lambda z: ((a ^ b) & z).bit_count() % 2)
        miss += 2 * len(singles)
        for c, d in ys:
            require((twist(a, c) - twist(b, c) + twist(b, d)
                     - twist(a, d)) % 3 == 0, 'twist')
            require(sum((x & y).bit_count() for x in (a, b)
                        for y in (c, d)) % 2 == 1, 'polar')
            require(all(linear(row, a) == linear(row, b) for row in rows)
                    and linear(rows[0], c) == linear(rows[0], d), 'fiber')
            coeff[(twist(b, c) - twist(a, c)) % 3] += 1
            hit += 4
    # The small-cut case on a complete graph decomposes as I + ones.
    vectors = [7 << (3 * i) for i in range(6)]
    induced = [sum((((x & y).bit_count() + x.bit_count() * y.bit_count()) % 2)
                   << j for j, y in enumerate(vectors)) for x in vectors]
    return hit, miss, tuple(coeff[i] for i in range(3)), rank2(induced)


def matmul(a, b):
    columns = list(zip(*b))
    return [[sum(u * v for u, v in zip(r, c)) for c in columns] for r in a]


def plus(a, b, scale=1):
    return [[x + scale * y for x, y in zip(r, s)] for r, s in zip(a, b)]


def lattice():
    # Evaluation in the enlarged basis e0,e1,1+X,1+Y for one pair, v=0.
    ev = [[1, 0, 2, 2], [1, 0, 2, 0], [1, 0, 0, 2], [0, 1, 0, 0]]
    inv = [[-1, 1, 1, 0], [0, 0, 0, 1],
           [Rat(1, 2), 0, Rat(-1, 2), 0], [Rat(1, 2), Rat(-1, 2), 0, 0]]
    ident = [[int(i == j) for j in range(4)] for i in range(4)]
    require(matmul(inv, ev) == ident, 'evaluation')
    diff = [[int(i == 1 and j == 0) for j in range(4)] for i in range(4)]
    g = plus(ident, diff, Rat(1, 2))
    gi = plus(ident, diff, Rat(-1, 2))
    require(matmul(g, gi) == ident, 'inverse')
    weights = []
    for mask in range(4):
        p = [(-1) ** (mask & i).bit_count() for i in range(4)]
        m = matmul(inv, [[x * v for v in row] for x, row in zip(p, ev)])
        comm = plus(matmul(diff, m), matmul(m, diff), -1)
        require(all(x % 4 == 0 for r in comm for x in r), 'commutator')
        err = matmul(inv, [[2 * ((i == 3) - p[i]) * v for v in row]
                           for i, row in enumerate(ev)])
        res = matmul(matmul(g, err), gi)
        require([[x % 2 for x in r] for r in res] == diff, 'conjugation')
        weights.append(sum(x * x for r in res for x in r))
    for k in range(1, 7):
        boundary = [sum(1 << (s | 1 << i) for i in range(k) if not s >> i & 1)
                    for s in range(1 << k)]
        require(2 * rank2(boundary) == 1 << k, 'contractible pairs')
    return tuple(weights)


def multiply(a, b):
    # F_3[t] modulo t^4 + t + 2.
    x, y = [[(s // 3 ** j) % 3 for j in range(4)] for s in (a, b)]
    z = [0] * 7
    for i, j in product(range(4), repeat=2):
        z[i + j] += x[i] * y[j]
    for i in range(6, 3, -1):
        z[i - 4] -= 2 * z[i]
        z[i - 3] -= z[i]
    return sum((z[i] % 3) * 3 ** i for i in range(4))


def nof():
    table = [[multiply(i, j) for j in range(81)] for i in range(81)]
    require(all(len(set(row)) == 81 for row in table[1:]), 'field')
    words = list(product(range(2), repeat=4))
    def encode(x):
        return sum((d % 3) * 3 ** i for i, d in enumerate(x))
    single = Counter(encode(x) for x in words)
    delta = Counter(encode([a - b for a, b in zip(x, y)])
                    for x in words for y in words)
    law = single
    for _ in range(2):
        nxt = Counter()
        for x, y in product(law, delta):
            nxt[table[x][y]] += law[x] * delta[y]
        law = nxt
    counts = [0] * 5
    for a, weight in law.items():
        active = sum(table[a][3 ** i] % 3 != 0 for i in range(4))
        require(bool(active) == bool(a), 'functional')
        counts[active] += weight
    return tuple(counts)


def jets():
    # Top extraction on four singleton vectors is the binary determinant.
    def times(z, y):
        out = 0
        for _ in range(z.bit_count()):
            m = (z & -z).bit_length() - 1
            z &= z - 1
            for j in range(4):
                if (y & ~m) >> j & 1:
                    out ^= 1 << (m | (1 << j))
        return out
    nonzero = 0
    for a, b, c in product(range(16), repeat=3):
        triple = times(times(times(1, a), b), c)
        for d in range(16):
            top = times(triple, d) >> 15
            require(top == (rank2((a, b, c, d)) == 4), 'extraction')
            nonzero += top
    constants = []
    for d in range(2, 13):
        n = 1 << d
        w = 1 + 16 * d * d * n
        eta = Rat(1, 4 * d * n)
        require(Rat(w, w - 2) ** d <= 1 + eta, 'kernel loss')
        require((1 + eta) ** (d - 1) <= 2, 'entropy')
        e = (2 * w ** (d - 1) - 1).bit_length()
        constants.append(4 * d * n * e ** d)
    return nonzero, constants[2], len(constants)


def coded():
    # Two output coordinates, three disjoint scalar forms across five players.
    masks = (1, 2, 3)
    totals = []
    for b in range(1, 4):
        use = sum(1 << i for i, a in enumerate(masks) if (a & b).bit_count() % 2)
        count = sum((x & y & z & w & use) == 0
                    for x, y, z, w in product(range(8), repeat=4))
        totals.append(count)
    return tuple(totals)


def digits():
    ranks = []
    for n in range(1, 11):
        layers = [[j for j in range(1 << n) if j.bit_count() == i]
                  for i in range(n + 1)]
        for d in (2, 4, 8):
            m = (n - d) // 2
            total = 0
            for j in range(n - d + 1):
                total += rank2(sum(1 << k for k, u in enumerate(layers[j])
                                   if u & v == u) for v in layers[j + d])
            stripe = sum(comb(n, i) for i in range(n + 1)
                         if (i - m - 1) % (2 * d) >= d)
            require(total == stripe, 'stripes')
            ranks.append(total)
    return sum(ranks), tuple(ranks[-3:])


def hilbert():
    ranks = []
    for n in (5, 6, 7):
        accepted = [x for x in range(1 << n) if x.bit_count() % 6]
        monomials = [s for s in range(1 << n) if 2 * s.bit_count() < n]
        a = [[int(x & s == s) for s in monomials] for x in accepted]
        ranks.extend(rankp(a, p) for p in (2, 3))
        require(ranks[-2:] == [len(monomials)] * 2, 'Hilbert')
    return tuple(ranks)


def wave():
    # Squared Eisenstein modulus for affine binary signs and all trit waves.
    seen = tight = 0
    for a in product(range(3), repeat=4):
        active = sum(bool(v) for v in a)
        for mask in range(16):
            counts = [0] * 3
            for x in range(16):
                counts[linear(a, x)] += (-1) ** (x & mask).bit_count()
            u, v, w = counts
            norm = Rat((u - w) ** 2 + (v - w) ** 2 - (u - w) * (v - w), 256)
            cap = Rat(3, 4) ** active
            require(norm <= cap, 'wave')
            seen += 1
            tight += int(norm == cap)
    return seen, tight


def rigidity():
    # Check every one-entry edit and every subset of independent columns.
    m = [[1, 1, 1], [1, 2, 4], [1, 3, 4]]
    edits = [m]
    for i, j in product(range(3), repeat=2):
        for v in range(5):
            if v != m[i][j]:
                a = [r[:] for r in m]
                a[i][j] = v
                edits.append(a)
    ranks = Counter()
    tight = 0
    for a in edits:
        r = rankp(a, 5)
        ranks[r] += 1
        z = []
        for x, y in product(range(8), repeat=2):
            v = [((x >> j) & 1) - ((y >> j) & 1) for j in range(3)]
            z.append(sum(1 << i for i in range(3)
                         if sum(v[j] * a[j][i] for j in range(3)) % 5 == 0))
        for cols in submasks(7):
            h = cols.bit_count()
            minor = [[row[j] for j in range(3) if cols >> j & 1] for row in a]
            if rankp(minor, 5) == h:
                hit = sum((v & cols) == cols for v in z)
                require(hit << h <= 64, 'independent zeros')
                tight += int(hit << h == 64)
    return min(ranks), ranks[2], ranks[3], tight


def grid():
    p = 5
    line = range(1, p)
    weights = [prod(-j * pow(i - j, -1, p) for j in line if j != i) % p
               for i in line]
    pts = list(product(line, repeat=2))
    w = [weights[x - 1] * weights[y - 1] % p for x, y in pts]
    rows = [[pow(x, i) * pow(y, j) % p for x, y in pts]
            for i, j in product(range(p - 1), repeat=2)]
    moments = [sum(a * v for a, v in zip(r, w)) % p for r in rows]
    require(moments == [1] + [0] * (len(pts) - 1), 'interpolation')
    return rankp(rows, p), sum(v != 0 for v in w), sum(w)


def parameters():
    # Conservative bounds at k=1. The failure estimates scale geometrically.
    require(8 * 9 * 2 ** 128 * 3 ** 1024 < 4 ** 1024, 'row ball')
    require(64 * 81 * 3 ** 128 < 4 ** 128, 'column parity')
    require(64 * 9 * 3 ** 64 < 4 ** 64, 'odd parity')
    m = 4 * (4096 + 1)
    require(64 * m ** 2 + 5 * 4096 < 10 ** 11, 'diagonal supply')
    require(31 ** 64 * 2 < 32 ** 64, 'triple tail')
    gaps = []
    for d in (4, 8, 16, 32):
        g = min((3 * c + 2 * a * d) % 6 for c in range(1, 2 * d, 2)
                for a in range(3))
        r = min(((3 * b + 5 * a) * d) % 15 for b in range(1, 5)
                for a in range(3))
        require(min(g, r) >= 1, 'frequency gap')
        gaps.extend([g, r])
    return 64 * m ** 2, tuple(gaps)


def data_checks():
    # Independent reference records. Every predicate uses the live computations.
    specs = [
        ('graph', graph, (10, (10, 612, 3186, 1312)),
         'erase a radius', (10, (10, 613, 3185, 1312))),
        ('pairing', pairing, (2304, 1792, (190, 187, 199), 6),
         'reverse a cell', (2304, 1792, (190, 188, 198), 6)),
        ('lattice', lattice, (13, 129, 129, 253),
         'wrong scale', (13, 129, 129, 252)),
        ('field', nof, (184576, 91380, 264332, 339308, 168980),
         'drop a multiplier', (184577, 91379, 264332, 339308, 168980)),
        ('jets', jets, (20160, 533794816, 11),
         'lose a basis', (20159, 533794816, 11)),
        ('coding', coded, (3600, 3600, 3600),
         'duplicate column', (3600, 3840, 3600)),
        ('digits', digits, (1373, (496, 232, 12)),
         'shift a stripe', (1373, (496, 233, 11))),
        ('Hilbert', hilbert, (16, 16, 22, 22, 64, 64),
         'spurious kernel', (16, 16, 22, 21, 64, 64)),
        ('wave', wave, (1296, 81), 'extra tight mask', (1296, 82)),
        ('rigidity', rigidity, (2, 8, 29, 66),
         'miss a rank drop', (2, 7, 30, 66)),
        ('grid', grid, (16, 16, 16), 'zero a weight', (16, 15, 16)),
        ('constants', parameters, (17188258816, (1, 1, 1, 1, 1, 1, 1, 1)),
         'allow resonance', (17188258816, (1, 1, 0, 1, 1, 1, 1, 1)))
    ]
    witness = {key: value for key, _, value, _, _ in specs}
    obligations = {}
    mutations = {}
    for key, compute, _, label, damaged in specs:
        observed = compute()
        obligations[key] = lambda record, name=key, result=observed: record[name] == result
        changed = witness.copy()
        changed[key] = damaged
        mutations[label] = (key, changed)
    return witness, obligations, mutations


def main():
    witness, obligations, mutations = data_checks()
    for name, predicate in obligations.items():
        require(predicate(witness), name)
        print(name, witness[name])
    for label, (name, record) in mutations.items():
        rejected = [k for k, predicate in obligations.items() if not predicate(record)]
        require(rejected == [name], label)
    print('OK', len(obligations), 'checks and', len(mutations), 'negative controls')


if __name__ == '__main__':
    main()
