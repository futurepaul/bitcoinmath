"""Exact finite checks for Seam 54W. All trials and fault names are deterministic."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


class Failure(RuntimeError):
    pass


def check(condition, label):
    if not condition:
        raise Failure(label)


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2 * parity(x)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def fwht(values):
    out = list(values)
    step = 1
    while step < len(out):
        for block in range(0, len(out), 2*step):
            for i in range(block, block+step):
                a, b = out[i], out[i+step]
                out[i], out[i+step] = a+b, a-b
        step *= 2
    return out


def signed_digits(bug=""):
    coeff = (-93, 37, 8, -41, 16, -1, 19, 112)
    aliases = 0
    for l in range(1, 6):
        m = 1 << l
        for x in range(256):
            z = -11 + sum(w*bit(x, i) for i, w in enumerate(coeff))
            poly = 1
            for w in [-11]+[w for i, w in enumerate(coeff) if bit(x, i)]:
                power = (abs(w) if bug == "unsigned" else w) % m
                for _ in range(power):
                    poly = (poly ^ (poly << 1)) & ((1 << m)-1)
            oracle = sum((comb(z % m, j) % 2) << j for j in range(m))
            check(poly == oracle, "truncated-product")
            residue = sum(bit(poly, (1 << j) + int(bug == "coefficient")) << j
                          for j in range(l))
            check(residue == z % m, "lucas-bits")
            centered = residue - m*int(residue >= m//2 + int(bug == "midpoint"))
            check(centered == (z+m//2) % m-m//2, "signed-midpoint")
            aliases += int(centered != z)
    check(aliases > 0, "wrap-cases")

    # Two shifted threshold copies and a deliberately carried high bit.
    rows = []
    for x in range(64):
        a, b = int(x.bit_count() >= 3), int((x ^ 23).bit_count() >= 3)
        local = 9*(x & 3)-5*(x >> 3)
        actual = local+3*a-2*b
        low = (3*a-2*b+2) % 4-2
        high = (3*a-2*b-low)//4
        predicted = local+low+(2 if bug == "carry" else 4)*high
        check(predicted == actual, "carry-word")
        rows.append((a, b, low, high))
    for offset in [0, 1]:
        weights = [3, -2, -1, -4+4*offset]
        total = 0
        for i, j in product(range(4), repeat=2):
            mixed = sum(row[i]*row[j] for row in rows)
            total += weights[i]*weights[j]*mixed*int(i == j or bug != "diagonal")
        check(total == sum(dot(weights, row)**2 for row in rows), "gram-expansion")
        check((total == 0) == (offset == 0), "reject-alias")
    pairs = {(min(1, a), min(1, b)) for a, b in [(4, 3), (3, 4)]}
    check(pairs == {(1, 1)}, "separate-clips")
    return 1280, aliases, total



def paths(bug=""):
    vertices = [sum(1 << i for i in c) for c in combinations(range(10), 3)]
    chain, unions = [vertices[0]], set()
    while True:
        u = chain[-1]
        v = next((t for t in vertices if t not in chain and not (u & t)
                  and (u | t) not in unions), None)
        if v is None:
            break
        unions.add(u | v)
        chain.append(v)
    check(len(chain) == len(unions)+1 == 101, "greedy-length")
    links = list(zip(chain[:-1], chain[1:], strict=True))
    basis = {}
    for u, v in links:
        for top in (u, v):
            row = {top: 1, u | v: -1}
            while row:
                j = max(row)
                if j not in basis:
                    basis[j] = {i: F(z, row[j]) for i, z in row.items()}
                    break
                c = row[j]
                for i, z in basis[j].items():
                    row[i] = row.get(i, 0)-c*z
                    if not row[i]:
                        row.pop(i)
    check(len(basis) == 200, "gate-independence")
    mass = [0, 0]
    for x in range(1024):
        pop = [0, 0]
        for u, v in links:
            for side, (a, b) in enumerate(((u, v), (v, u))):
                lhs = 4*(x & a).bit_count()-(x & b).bit_count()
                h = int(lhs >= (11 if bug == "path-cut" else 10))
                check(h == int(x & a == a and x & b != b), "path-literal")
                pop[side] += h
        net = pop[0]+(1 if bug == "path-sign" else -1)*pop[1]
        endpoint = int(x & chain[0] == chain[0])-int(x & chain[-1] == chain[-1])
        check(net == endpoint, "path-telescope")
        check((net+2) % 4-2 == endpoint, "path-centered")
        for side in (0, 1):
            mass[side] += pop[side]
    check(mass == [11200, 11200], "path-mass")
    return len(links), len(basis), tuple(mass)

def lift(v, t):
    return sum(comb(2*t-1, i)*v**i*(1-v)**(2*t-1-i) for i in range(t, 2*t))


def printer(bug=""):
    # A literal rectangular product. First expand the three-bit comparison
    # via binary truth-table differences, then lift each separable list.
    t = 8
    mod = 1 << t
    for p in (2, 3, 5):
        for v in range(-9, 18):
            if v % p in (0, 1):
                check(lift(v, 4) % (p**4) == v % p, "lift-congruence")
    check(lift(2, 3) % 27 == 5, "odd-fault")
    mat = [[0]*4 for _ in range(4)]
    direct = [[0]*4 for _ in range(4)]
    for y in range(4):
        for u, v in product(range(4), repeat=2):
            direct[u][v] += int(u+v >= y+1) ^ parity(u ^ v ^ y)
        for left, right in product(range(2), repeat=2):
            guess = left ^ right ^ parity(y)
            truth = [int((x & 3)+(x >> 2) >= y+1) ^ guess for x in range(16)]
            coeff = truth[:]
            for j in range(4):
                for i in range(16):
                    if bit(i, j):
                        coeff[i] ^= coeff[i ^ (1 << j)]
            for u, v in product(range(4), repeat=2):
                raw = sum(c for i, c in enumerate(coeff)
                          if (i & 3) & ~u == 0 and (i >> 2) & ~v == 0)
                check(raw % 2 == truth[u+4*v], "mobius-polynomial")
                # 16 seeds, a single faulty evaluation in each column.
                for seed in range(16):
                    z = raw + int(seed == 3 and y == 1)
                    value = lift(z, t) % mod
                    if bug == "parity-lift":
                        value = z
                    check(value == z % 2, "lift-bit")
                    select = parity(u) == left and (bug == "selector" or parity(v) == right)
                    mat[u][v] = (mat[u][v]+int(select)*value) % mod
    for u, v in product(range(4), repeat=2):
        err = abs(mat[u][v]-16*direct[u][v])
        check(err == 1, "branch-selection")
        if bug == "precision":
            mat[u][v] %= 8
        check((mat[u][v]+8)//16 == direct[u][v], "rounded-column")
    return tuple(map(tuple, direct))


def mul(a, b):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a = (a << 1) ^ (19 if a & 8 else 0)
        b >>= 1
    return value


def quadratic(x):
    return bit(x.bit_count(), 1)


def polar(x):
    return x ^ (4095 if parity(x) else 0)


def quadratic_bank(bug=""):
    for a, b in product(range(16), repeat=2):
        z = 0
        for i in range(4):
            z ^= (a << i)*bit(b, i)
        while z >= 16:
            z ^= 19 << (z.bit_length()-5)
        check(mul(a, b) == z, "binary-field")
    families, tables, weights = [], [], []
    masks = []
    for b in range(16):
        shifts = []
        for z in range(32):
            a, c = z & 15, z >> 4
            u = a+16*b+256*c
            power = b
            for j in range(9, 12):
                u |= bit(mul(a, power), 0) << j
                power = mul(power, b) ^ int(bug == "power")
            expected = sum(bit(mul(a, w), 0) << j for j, w in
                           enumerate((b, mul(b, b), mul(b, mul(b, b)))))
            check(u == a+16*b+256*c+512*expected, "field-tail")
            shifts.append(u)
        base = shifts[0]
        cols = [shifts[1 << i] ^ (0 if bug == "affine" else base) for i in range(5)]
        for z, shift in enumerate(shifts):
            val = base
            for i, col in enumerate(cols):
                if bit(z, i):
                    val ^= col
            check(val == shift, "affine-shifts")
        masks.append((polar(base), [polar(col) for col in cols]))
        families.append(shifts)
        w = [[(-1)**(i+b)*((i+7*b)**2+3) for i in range(32)],
             [((31*i+7*b+1) % 53-26)*(1 << ((i+b) % 17)) for i in range(32)]]
        weights.append(w)
        table = []
        for bank in w:
            spectrum = fwht([v*(-1)**(quadratic(u) ^ int(bug == "phase"))
                             for u, v in zip(shifts, bank, strict=True)])
            entries = []
            for e, y in product(range(2), range(32)):
                expected = sum(v*(e ^ quadratic(u) ^ parity(i & y))
                               for i, (u, v) in enumerate(zip(shifts, bank, strict=True)))
                num = sum(bank)-(-1)**e*spectrum[y]
                check(num == 2*expected, "walsh-phase")
                decoded = num//(1 if bug == "half" else 2)
                check(decoded == expected, "walsh-scale")
                entries.append(decoded)
            table.append(entries)
        tables.append(table)
    shifts = sum(families, [])
    check(len(set(shifts)) == 512, "distinct-shifts")
    counts = []
    for v in range(1, 4096):
        test = polar(v)
        c = sum(parity(u & test) for u in shifts)
        counts.append(min(c, 512-c))
    check(min(counts) == 208 and min(counts)*8 >= 3*512, "bias-count")
    joint = Counter()
    raw = []
    for x in range(4096):
        scores, ref = [0, 0], [0, 0]
        vector = 0
        for b, family in enumerate(families):
            base, cols = masks[b]
            y = sum(parity(x & col) << j for j, col in enumerate(cols))
            e = quadratic(x) ^ parity(x & base)
            if bug == "polar":
                e ^= parity(x)
            local = 0
            for z, u in enumerate(family):
                q = comb((x ^ u).bit_count(), 2) % 2
                check(e ^ quadratic(u) ^ parity(z & y) == q, "quadratic-entry")
                if q:
                    local |= 1 << z
                    for j in (0, 1):
                        ref[j] += weights[b][j][z]
            vector |= local << (32*b)
            for j in (0, 1):
                scores[j] += tables[b][j][y+32*e] * (-1 if j and bug == "second" else 1)
        raw.append(vector)
        check(scores == ref, "independent-scores")
        actual = (scores[0] >= -111, scores[1] >= 999, parity(x & 3053))
        expect = (ref[0] >= -111, ref[1] >= 999, parity(x & 3053))
        for mask in range(16):
            got = bit(mask, 2*actual[0]+actual[1]) & actual[2]
            want = bit(mask, 2*expect[0]+expect[1]) & expect[2]
            check(got == want, "pair-filters")
        joint[actual] += 1
    for x, y in combinations(range(4096), 2):
        diff = (raw[x] ^ raw[y]).bit_count()
        check(min(diff, 512-diff) == counts[(x ^ y)-1], "all-move-pairs")
    check(sum(joint.values()) == 4096 and len(joint) == 8, "joint-support")
    return len(shifts), min(counts), comb(4096, 2), tuple(joint[t] for t in sorted(joint))


def majority(x, u, n=8):
    return int((x ^ u).bit_count() <= n//2)


def bundles(bug=""):
    # Two unrelated tile orders on the same 256 orientations.
    result = []
    for bank, tiles in enumerate((((0, 1), (2, 3), (4, 5), (6, 7)),
                                  ((0, 7), (2, 5), (4, 3), (6, 1)))):
        seen = set()
        scores = [0]*256
        weights = [(-1)**(parity(i & 39)+bank)*((13*i+bank*91) % 107+1) for i in range(256)]
        for c in range(16):
            center = sum(bit(c, j) << a for j, (a, _) in enumerate(tiles))
            members = [center ^ sum(bit(s, j)*((1 << a)+(1 << b))
                                    for j, (a, b) in enumerate(tiles)) for s in range(16)]
            seen.update(members)
            table = {}
            for addr in product((-2, 0, 2), repeat=4):
                table[addr] = sum(weights[u]*int(sum(sign(s & (1 << j))*v
                                                      for j, v in enumerate(addr)) >= 0)
                                  for s, u in enumerate(members))
            for x in range(256):
                addr = tuple(sign((x ^ center) & (1 << a)) + sign(x & (1 << b))
                             for a, b in tiles)
                for s, u in enumerate(members):
                    val = sum((1 if bug == "tile" else (-1)**bit(s, j))*v
                              for j, v in enumerate(addr))
                    check(val == 8-2*(x ^ u).bit_count(), "tile-address")
                    check(int(val >= int(bug == "tie")) == majority(x, u), "majority-tie")
                expected = sum(weights[u]*majority(x, u) for u in members)
                check(table[addr] == expected, "bundle-word")
                scores[x] += table[addr]*(-1 if bank and bug == "orientation" else 1)
        check(seen == set(range(256)), "tile-cover")
        for x in range(256):
            check(scores[x] == sum(weights[u]*majority(x, u) for u in range(256)),
                  "bundle-total")
        result.append(scores)
    mins = []
    raw = [sum(majority(x, u) << u for u in range(256)) for x in range(256)]
    for x, y in combinations(range(256), 2):
        d = (raw[x] ^ raw[y]).bit_count()
        check(d == (0, 70, 70, 110, 110, 146, 146, 186, 186)[(x ^ y).bit_count()],
              "majority-distance")
        mins.append(d)
    return min(mins), tuple(sum(t) for t in result)


def corner_test(bug=""):
    # All orientations. Translation of the base just permutes their indices.
    truth = [[majority(x, u) for u in range(256)] for x in range(256)]
    total = 0
    energies = []
    for a, b in product(range(1, 256), repeat=2):
        if a & b or max(a.bit_count(), b.bit_count()) > 3:
            continue
        v = [truth[0][u]-truth[a][u]-truth[b][u]+truth[a ^ b][u] for u in range(256)]
        energy = dot(v, v)
        check(energy > 0, "corner-nonzero")
        energies.append(energy)
        total += 1
        if a <= 3 and b < 16:
            transform = fwht(v)
            for j in range(256):
                plane = sum(x for i, x in enumerate(v) if parity(j & i) == 0)
                check(2*plane + (1 if bug == "offset" else -1)*sum(v) == transform[j]
                      and plane == (sum(v)+transform[j])//2, "binary-planes")
            check(sum(x*x for x in transform) == (255 if bug == "norm" else 256)*energy,
                  "walsh-energy")
        hi = max(i for i, x in enumerate(v) if x)
        check(abs(sum(x*5**j for j, x in enumerate(v[:hi]))) < 5**hi, "radix-dominance")
    # The complete Walsh family above has constant unweighted sum.
    # Use a proper column subset to test the offset term independently.
    v = [truth[0][i]-truth[1][i]-truth[2][i]+truth[3][i] for i in range(53)]
    check(sum(v) != 0, "nonconstant-subset")
    for j in range(64):
        val = sum(x for i, x in enumerate(v) if not parity(i & j))
        check(2*val-(0 if bug == "offset" else sum(v)) ==
              sum(sign(i & j)*x for i, x in enumerate(v)), "binary-planes")
    # Count labeled rectangles directly and compare with the second moment.
    colors = [[((i*j) ^ i ^ (j >> 1)) & 1 for j in range(8)] for i in range(8)]
    edges = sum(map(sum, colors))
    rect = sum(colors[i][j]*colors[i][l]*colors[k][j]*colors[k][l]
               for i, j, k, l in product(range(8), repeat=4))
    squares = sum(dot(u, v)**(1 if bug == "rectangle" else 2)
                  for u in colors for v in colors)
    check(rect == squares and F(rect, 4096) >= F(edges, 64)**4, "rectangle-count")
    return total, min(energies), rect


def rank(matrix):
    basis = {}
    for row in matrix:
        r = list(map(F, row))
        for j in range(len(r)):
            if not r[j]:
                continue
            if j not in basis:
                basis[j] = [v/r[j] for v in r]
                break
            c = r[j]
            r = [v-c*z for v, z in zip(r, basis[j], strict=True)]
    return len(basis)


def fourier(bug=""):
    for n in range(4, 15, 2):
        spectrum = fwht([majority(x, 0, n) for x in range(1 << n)])
        c = [spectrum[(1 << j)-1] for j in range(n+1)]
        moments = [F(1)]
        for j in range(1, n//2+1):
            moments.append(moments[-1]*F(2*j-1, n-2*j+1+int(bug == "ratio")))
            check(moments[-1] == F(comb(n//2, j), comb(n, 2*j)), "moment-ratio")
        for mask, v in enumerate(spectrum):
            l = mask.bit_count()
            check(v == c[l], "level-constant")
            if l:
                j = (l+int(bug == "odd"))//2
                check(2*v == comb(n, n//2)*(-1)**j*moments[j], "level-formula")
        levels = range(1, n//2+1)
        hankel = [[c[i+j] for j in levels] for i in levels]
        check(rank(hankel) == len(levels), "hankel-rank")
        for i, j in product(levels, repeat=2):
            if (i+j) % 2 == 0:
                z = (-1)**(i//2+j//2)*c[i+j]
                check(z*(1 if bug == "schur" else (-1)**i) > 0, "gram-sign")
    rows = [(0, 0, 5), (1, 4, -2), (2, 1, 1), (4, 2, -7)]
    table = [[sum(w*majority(x | (y << 6), a | (b << 6), 12) for a, b, w in rows)
              for y in range(64)] for x in range(64)]
    transformed = list(zip(*(fwht(row) for row in table)))
    transformed = list(zip(*(fwht(row) for row in transformed)))
    coeff = fwht([majority(x, 0, 12) for x in range(4096)])
    for i, j in product(range(64), repeat=2):
        y = sum(w*sign(a & i)*(1 if bug == "factor" else sign(b & j)) for a, b, w in rows)
        check(transformed[i][j] == coeff[i+64*j]*y, "rank-factorization")
    masks = [x for x in range(64) if 2 <= x.bit_count() <= 4]
    keep = [[transformed[i][j] for j in masks] for i in masks]
    for l, side in product((2, 3, 4), (0, 1)):
        z = [[sign(m & u[side]) for u in rows] for m in masks if m.bit_count() == l]
        check(rank(z) == 4, "orientation-rank")
    check(rank(keep) == len(rows)*(2 if bug == "levels" else 3), "block-rank")
    check(sum(v*v for r in transformed for v in r) ==
          4096*sum(v*v for r in table for v in r), "matrix-parseval")
    return sum(1 << i for i in range(4, 15, 2)), len(masks), rank(keep)


PRIMES = (3, 5, 7, 11, 13)
BOX = list(product(range(-7, 8), repeat=2))
MOD = 65537


def labels(z):
    return [(p, z[0] % p, z[1] % p) for p in PRIMES]


def tomography(bug=""):
    # A modular left inverse suffices for these finite populations (< MOD).
    pivots = {}
    for p in PRIMES:
        for a, b in product(range(p), repeat=2):
            row = {j: 1 for j, (x, y) in enumerate(BOX)
                   if (x-a) % p == (y-b) % p == 0}
            rhs = {(p, a, b): 1}
            while row:
                j = min(row)
                if j not in pivots:
                    inv = pow(row[j], -1, MOD)
                    pivots[j] = ({i: z*inv % MOD for i, z in row.items()},
                                 {i: z*inv % MOD for i, z in rhs.items()})
                    break
                w = row[j]
                for u, v in zip((row, rhs), pivots[j], strict=True):
                    for i, z in v.items():
                        val = (u.get(i, 0)-w*z) % MOD
                        if val:
                            u[i] = val
                        else:
                            u.pop(i, None)
    check(len(pivots) == len(BOX) == 225, "full-residue-rank")

    def decode(hist):
        out = [0]*len(BOX)
        for j in reversed(range(len(BOX))):
            row, rhs = pivots[j]
            value = sum(c*hist.get(key, 0) for key, c in rhs.items())
            delta = sum(c*out[i] for i, c in row.items() if i > j)
            out[j] = (value+delta if bug == "elimination" else value-delta) % MOD
        return out

    for j, point in enumerate(BOX):
        data = labels(point)
        bins = Counter(data)
        for p in PRIMES:
            for u, v in product(range(p), repeat=2):
                check(bins[p, u, v] == int((point[0]-u) % p == 0 and (point[1]-v) % p == 0),
                      "residue-labels")
        check(decode(bins) == [int(i == j) for i in range(225)], "inverse-columns")
    counts = [((j+7)**3+23*j+51) % 101 for j in range(225)]
    hist = Counter()
    for point, count in zip(BOX, counts, strict=True):
        for key in labels(point if bug != "permutation" else point[::-1]):
            hist[key] += count
    check(decode(hist) == counts, "box-entries")
    return decode


def sparse(bug="", decode=None):
    # Two distinct four-address banks with overlapping inputs.
    weights = ((-5, 9, -13, 21), (11, -4, 31, -8))
    raw = {}
    for x in range(128):
        for c in (0, 1):
            addr = (x >> c) & 3
            entries = []
            for j in range(4):
                for i in range(3):
                    margin = bit(x, 3+i)+bit(x, 6)+bit(x, (2+i+c) % 7)-1-(i+j+c) % 2
                    yes = int(5*(addr-j)+margin >= 0)
                    no = int(addr >= j) if bug == "gate" else int(addr > j)
                    check(yes-no == int(j == addr and margin >= 0), "address-ltf")
                    entries.extend((yes, no))
            raw[x, c] = entries

    def coef(j, i):
        return (-1)**(j+i//2)*(1 if i % 2 == 0 or bug == "pair-sign" else -1)*int(i//6 == j)

    def values(x, c):
        return [sum(coef(j, i)*v for i, v in enumerate(raw[x, c])) for j in range(4)]

    for c in range(2):
        for x in range(128):
            a = values(x, c)
            check(sum(v != 0 for v in a) <= 1, "cancel-support")
        for j, k in combinations(range(4), 2):
            polys = [[(i, coef(label, i)) for i in range(24) if coef(label, i)]
                     for label in (j, j, k, k)]
            vectors = [sum(raw[x, c][i] << x for x in range(128)) for i in range(24)]
            for corrupt in (False, True):
                if corrupt:
                    vectors[6*k] = (1 << 128)-1
                total = 0
                for terms in product(*polys):
                    mask = (1 << 128)-1
                    for i, _ in terms:
                        mask &= vectors[i]
                    total += mask.bit_count()*prod(w for _, w in terms)
                direct = sum(prod(sum(w*bit(vectors[i], x) for i, w in p)**2
                                  for p in (polys[0], polys[2])) for x in range(128))
                check(total == direct and (total == 0) == (not corrupt), "support-energy")
                accepted = (total >= 0 if bug == "support-test" else total == 0)
                check(accepted == (not corrupt), "invalid-candidate")

    def test(x, y, c):
        return int(2*bit(x, 4+c)-3*bit(x, 1+c)+y >= c)

    data = {}
    for x in range(128):
        anchor = (x & ~7) | 3
        pop = sample = 0
        for c in (0, 1):
            delta = [u-v for u, v in zip(raw[x, c], raw[anchor, c], strict=True)]
            y = values(x, c)
            old = values(anchor, c)
            pop += sum(map(abs, delta))
            sample += sum(abs(v) for i, v in enumerate(delta) if i % 6 < 2)
            for j in range(-1, 4):
                if j == -1:
                    data[x, c, j] = (0, 0, 0, 0, 0)
                    continue
                diff = sum(coef(j, i)*v for i, v in enumerate(delta))
                small = sum(coef(j, i)*v for i, v in enumerate(delta) if i % 6 < 2)
                check(diff == y[j] + (1 if bug == "anchor" else -1)*old[j],
                      "anchor-difference")
                check(abs(diff-2*small) <= 7, "sample-window")
                data[x, c, j] = (y[j], old[j], diff, small, weights[c][j])
        data[x] = (pop, sample)
    cap = 6
    mass = sum(sample <= cap for _, sample in (data[x] for x in range(128)))
    check(0 < mass < 128, "nonempty-mask")
    direct, recovered = [], [0]*256
    slices = 0
    for column in range(16):
        rows = range(column*8, column*8+8)
        actual = [0]*16
        combined = [0]*16
        for x in rows:
            bits = [test(x, dot(weights[c], values(x, c)), c) for c in (0, 1)]
            if data[x][1] <= cap:
                for mask in range(16):
                    actual[mask] += bit(mask, 2*bits[0]+bits[1]) & parity(x & 89)
        for j, k in product(range(-1, 4), repeat=2):
            coefficient = prod(((-2 if bug == "inversion" else -3) if i == -1 else 1)
                               for i in (j, k))
            groups = defaultdict(Counter)
            retained = []
            for x in rows:
                if data[x][1] > cap - int(bug == "mask" and j == 0):
                    continue
                retained.append(x)
                states = [data[x, c, i] for c, i in enumerate((j, k))]
                y, old, diff, sampled, mult = map(tuple, zip(*states, strict=True))
                out = [test(x, a*w, c) for c, (a, w) in enumerate(zip(y, mult, strict=True))]
                idx = 2*out[0]+out[1]
                for mask in range(16):
                    combined[mask] += coefficient*(bit(mask, idx) & parity(x & 89))
                point = tuple(d-2*z for d, z in zip(diff, sampled, strict=True))
                check(point in BOX, "localized-box")
                # Bucket by sampled tuple and shallow filter bits, then try all
                # actual totals in the small toy range after reconstruction.
                key = sampled, old, mult, (2*bit(x, 4)-3*bit(x, 1),
                                         2*bit(x, 5)-3*bit(x, 2)), parity(x & 89)
                groups[key][point] += 1
            check(retained == [x for x in rows if data[x][1] <= cap], "common-mask")
            for (sampled, old, mult, free, allowed), points in groups.items():
                hist = Counter()
                for z, multiplicity in points.items():
                    for entry in labels(z):
                        hist[entry] += multiplicity
                exact = [points[z] for z in BOX]
                if decode is not None:
                    check(decode(hist) == exact, "conditional-bins")
                for guesses in product(range(-3, 4), repeat=2):
                    want = sum(n for z, n in points.items()
                               if tuple(z[i]+2*sampled[i]+old[i] for i in range(2)) == guesses)
                    z = tuple(guesses[i]-old[i]-(1 if bug == "scale" else 2)*sampled[i]
                              for i in range(2))
                    got = points[z]
                    check(got == want, "selected-entry")
                    if got:
                        out = [int(free[c]+guesses[c]*mult[c] >= c) for c in range(2)]
                        for c in (0, 1):
                            check(out[c] == int(free[c] >= c-guesses[c]*mult[c]), "bias-shift")
                        if decode is not None:
                            for mask in range(16):
                                recovered[column*16+mask] += coefficient*got*(
                                    bit(mask, 2*out[0]+out[1]) & allowed)
                slices += 1
        direct.extend(actual)
        check(combined == actual, "support-inversion")
    if decode is not None:
        check(direct == recovered, "tomography-pair")
    return mass, slices, sum(direct)


def moments(bug=""):
    # Enumerate full-independence seeds as an exact small special case.
    trials = 0
    for m in range(1, 9):
        for r in (1, 2):
            for j in range(m+1):
                v = [-1]*j+[1]*(m-j)
                stats = []
                for seed in range(1 << m):
                    z = seed.bit_count()
                    sample = sum(w*bit(seed, i) for i, w in enumerate(v))
                    t = (1 if bug == "density" else 2)*sample-sum(v)
                    check(t == sum(w*(2*bit(seed, i)-1) for i, w in enumerate(v)),
                          "centered-moment")
                    stats.append((z, t))
                for k in (2*r, 4*r):
                    full = sum(t**k for _, t in stats)
                    check(full == sum(comb(m, i)*(2*i-m)**k for i in range(m+1)),
                          "sign-moment")
                for u in (1, 2, 3):
                    cap = u
                    masked = sum(t**(2*r) for z, t in stats if z <= cap)
                    expected = sum(comb(j, a)*comb(m-j, b)*(2*(b-a)-(m-2*j))**(2*r)
                                   for a in range(j+1) for b in range(m-j+1)
                                   if a+b <= cap-int(bug == "accept"))
                    check(masked == expected, "mask-boundary")
                    if m > 4*u:
                        left = masked**2*m**(4*r)
                        right = 2**(4*r)*sum((2*z-m)**(4*r) for z, _ in stats)*sum(
                            t**(4*r) for _, t in stats)
                        check(left <= right, "tail-cauchy")
                    trials += 1
    # Finite version of the seed minimization. Check expanded conjunctions
    # for each signed list and each mask, including the empty row population.
    ys = [((1, -1, 0, 1, 1), (1, 0, -1, 0, 1)),
          ((0, 1, -1, -1, 0), (0, 1, 1, -1, 0))]
    scores = []
    for seed in range(32):
        numer = 0
        for x in range(32):
            active = [bit(x, i) for i in range(5)]
            z = (x & seed).bit_count()
            if z > 2:
                numer += 81
                continue
            for pair in ys:
                for row in pair:
                    terms = [(2*bit(seed, i)-1)*v for i, v in enumerate(row)]
                    e = dot(terms, active)
                    expanded = sum(terms[i]*terms[j]*(active[i] & active[j])
                                   for i, j in product(range(5), repeat=2))
                    check(expanded == e**2, "mask-conjunction")
                    numer += 16*expanded
        scores.append(F(numer, 32*81))
    chosen = max(scores) if bug == "minimum" else min(scores)
    check(chosen <= sum(scores)/len(scores) and chosen == min(scores), "seed-choice")
    return trials, str(chosen), scores.index(chosen)


def budget(bug=""):
    for k in range(1, 7):
        d = 2*k
        rows = [(2, -1, -2, 1), (0, 1, 0, 2), (0, 0, d, d+1)]
        vertex = (F(5, 2)+F(1, d), F(2), 1+F(1, d))
        dual = (F(1, 2), F(1, 2), F(1, d+int(bug == "dual")))
        check(all(dot(r[:3], vertex) == r[3] for r in rows), "lp-primal")
        check(all(x >= 0 for x in dual) and
              tuple(dot(dual, col) for col in zip(*rows)) == (1, 0, 0, vertex[0]), "lp-dual")
        for eps in (F(1, 100), F(1, 20), F(9, 100)):
            a = eps/10**8
            u = 2+F(1, d)-eps/2
            cap = 2-eps/4
            window = u-cap/2+3*a
            check(window == 1+F(1, d)-3*eps/8+3*a, "window-exponent")
            check(window < (1-(1 if bug == "prime" else F(1, 10))*eps)*(1+F(1, d)),
                  "strict-prime-slack")
    return 18


def transfer(bug=""):
    honest = []
    for a in product(range(2), repeat=3):
        best = []
        for t in range(2):
            clauses = [(x,) for x in a]+[(t,)]
            clauses += [(1-x, 1-y) for x, y in combinations(a, 2)]
            clauses += [(x, t if bug == "negation" else 1-t) for x in a]
            check(len(clauses) == 10 and sum(map(len, clauses)) ==
                  (15 if bug == "slots" else 16), "slot-number")
            sat = sum(any(term) for term in clauses)
            s = sum(a)
            check(sat == s+t+3-comb(s, 2)+3*(1-t)+s*t, "literal-polarity")
            best.append(sat)
        check(max(best) == 6+int(any(a)), "predicate-gap")
        choice = int(best[1] >= best[0]) if bug == "maximizer" else int(best[1] > best[0])
        check(choice == best.index(max(best)), "least-maximizer")
        honest.append(choice)
    code = []
    for word in range(16):
        out = word
        for v in range(16):
            y = 0
            for i in reversed(range(4)):
                y = mul(y, v) ^ bit(word, i)
            for h in range(16):
                out |= parity(y & h) << (4+16*v+h)
        code.append(out)
    for x, y in product(range(16), repeat=2):
        check(code[x] ^ code[y] == code[x ^ y], "systematic-linearity")
    distance = min((x ^ y).bit_count() for x, y in combinations(code, 2))
    check(distance >= 65, "code-distance")

    # Line through a grid value. Try every quadratic polynomial over F16
    # with a fixed corruption pattern and all three error locations.
    cases = 0
    for a, b, c in product(range(16), repeat=3):
        vals = [a ^ mul(z, b ^ mul(c, z)) for z in range(16)]
        roots = (1, 7, 13)
        for t in range(16):
            e = prod_field([t ^ j for j in roots])
            received = vals[t] ^ (3 if t in roots else 0)
            check(mul(e, received) == mul(e, vals[t]), "locator-identity")
        numerator = mul(prod_field(list(roots)), vals[0])
        recovered = numerator if bug == "divide" else mul(numerator, inverse(prod_field(list(roots))))
        check(recovered == a, "line-quotient")
        cases += 1
    return tuple(honest), distance, cases


def prod_field(seq):
    acc = 1
    for x in seq:
        acc = mul(acc, x)
    return acc


def inverse(x):
    return next(y for y in range(1, 16) if mul(x, y) == 1)


MANIFEST = (
    (paths, "path-cut", "path-literal"),
    (paths, "path-sign", "path-telescope"),
    (signed_digits, "unsigned", "truncated-product"),
    (signed_digits, "coefficient", "lucas-bits"),
    (signed_digits, "midpoint", "signed-midpoint"),
    (signed_digits, "carry", "carry-word"),
    (signed_digits, "diagonal", "gram-expansion"),
    (printer, "parity-lift", "lift-bit"),
    (printer, "selector", "branch-selection"),
    (printer, "precision", "rounded-column"),
    (quadratic_bank, "power", "field-tail"),
    (quadratic_bank, "affine", "affine-shifts"),
    (quadratic_bank, "phase", "walsh-phase"),
    (quadratic_bank, "half", "walsh-scale"),
    (quadratic_bank, "polar", "quadratic-entry"),
    (quadratic_bank, "second", "independent-scores"),
    (bundles, "tile", "tile-address"),
    (bundles, "tie", "majority-tie"),
    (bundles, "orientation", "bundle-total"),
    (corner_test, "offset", "binary-planes"),
    (corner_test, "norm", "walsh-energy"),
    (corner_test, "rectangle", "rectangle-count"),
    (fourier, "ratio", "moment-ratio"),
    (fourier, "odd", "level-formula"),
    (fourier, "schur", "gram-sign"),
    (fourier, "factor", "rank-factorization"),
    (fourier, "levels", "block-rank"),
    (tomography, "elimination", "inverse-columns"),
    (tomography, "permutation", "box-entries"),
    (sparse, "gate", "address-ltf"),
    (sparse, "pair-sign", "cancel-support"),
    (sparse, "support-test", "invalid-candidate"),
    (sparse, "anchor", "anchor-difference"),
    (sparse, "inversion", "support-inversion"),
    (sparse, "mask", "common-mask"),
    (sparse, "scale", "selected-entry"),
    (moments, "density", "centered-moment"),
    (moments, "accept", "mask-boundary"),
    (moments, "minimum", "seed-choice"),
    (budget, "dual", "lp-dual"),
    (budget, "prime", "strict-prime-slack"),
    (transfer, "negation", "literal-polarity"),
    (transfer, "slots", "slot-number"),
    (transfer, "maximizer", "least-maximizer"),
    (transfer, "divide", "line-quotient"),
)


def mutations():
    check(len(MANIFEST) == len({n for _, n, _ in MANIFEST}) ==
          len({lab for _, _, lab in MANIFEST}) == 45, "manifest-unique")
    for run, name, label in MANIFEST:
        try:
            run(name)
        except Failure as ex:
            check(str(ex) == label, "wrong-label/"+name+"/"+str(ex))
        else:
            raise Failure("undetected/"+name)
    return len(MANIFEST)


def main():
    for test in (signed_digits, paths, printer, quadratic_bank, bundles, corner_test, fourier):
        print(test.__name__, test())
    print("sparse", sparse(decode=tomography()))
    for test in (moments, budget, transfer, mutations):
        print(test.__name__, test())


if __name__ == "__main__":
    main()
