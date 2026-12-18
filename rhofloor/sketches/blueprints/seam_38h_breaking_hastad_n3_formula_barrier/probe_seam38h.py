#!/usr/bin/env python3
"""Finite falsification tests for Seam 38H. Only integers and rationals."""
if not __debug__:
    raise RuntimeError("assertions must be enabled")

from fractions import Fraction as Q
from itertools import product
from math import comb, isqrt, lcm


def negate(f):
    if isinstance(f, int):
        return -f
    op, a, b = f
    return (1 - op, negate(a), negate(b))


def xor(a, b):
    # 0 is AND, 1 is OR. A signed leaf names a variable, starting at one.
    return (1, (0, a, negate(b)), (0, negate(a), b))


def leaves(f):
    return 1 if isinstance(f, int) else leaves(f[1]) + leaves(f[2])


def value(f, x):
    if isinstance(f, int):
        return ((x >> (abs(f) - 1)) & 1) ^ (f < 0)
    op, a, b = f
    u, v = value(a, x), value(b, x)
    return (u | v) if op else (u & v)


def parity_tree(indices):
    if len(indices) == 1:
        return indices[0]
    m = len(indices) // 2
    return xor(parity_tree(indices[:m]), parity_tree(indices[m:]))


def wire(label, y):
    # 0 and 1 are constants. Labels 2,3 name y1 and its complement, etc.
    return label if label < 2 else ((y >> (label // 2 - 1)) ^ label) & 1


def projections():
    n = 4
    f = parity_tree((1, 2, 3, 4))
    assert leaves(f) == n*n
    assert all(value(f, x) == x.bit_count() % 2 for x in range(16))
    maps = 0
    for rho in product(range(6), repeat=n):
        xs = [sum(wire(label, y) << i for i, label in enumerate(rho)) for y in range(4)]
        k = len({label // 2 for label in rho if label >= 2})
        sizes = []
        for mask in range(16):
            truth = [(x & mask).bit_count() % 2 for x in xs]
            d = sum(truth[0] ^ truth[1 << i] for i in range(2))
            sizes.append(d)
        assert Q(sum(sizes), 16) == Q(k, 2)
        assert Q(sum(d*d for d in sizes), 16) == Q(k*k + k, 4)
        maps += 1
    # Identifying each pair kills full parity even when both projected bits occur.
    assert all(value(f, sum(wire(z, y) << i for i, z in enumerate((2, 2, 4, 4)))) == 0
               for y in range(4))
    # Keeping just one from each pair never does. Check all choices and fillings.
    for a, b, c, d in product(range(2), repeat=4):
        rho = [(2, c)[a], (c, 2)[a], (4, d)[b], (d, 4)[b]]
        assert all(value(f, sum(wire(z, y) << i for i, z in enumerate(rho))) ==
                   (y.bit_count() ^ c ^ d) & 1 for y in range(4))
    assert Q(2**2, leaves(f)) == Q(1, 2)**2
    # One-bit selector, two one-bit addresses and a two-bit truth table.
    address = (1, 2)
    mux = (1, (0, -1, (1, (0, -2, 4), (0, 2, 5))),
           (0, 1, (1, (0, -3, 4), (0, 3, 5))))
    for i in address:
        tables = {tuple(value(mux, (x & ~(1 << i)) | (v << i)) for v in (0, 1))
                  for x in range(32)}
        assert len(tables) == 4
    # Scaled-down selector in Section 1. Four selector bits and three
    # blocks of four bits each. The other two blocks are the chosen table.
    for chosen in range(3):
        tables = set()
        for rest in range(256):
            blocks = [rest % 16, rest // 16]
            blocks.insert(chosen, 0)
            truth = 0
            for addr in range(16):
                blocks[chosen] = addr
                outside = [z for i, z in enumerate(blocks) if i != chosen]
                bit = ((outside[0] + 16*outside[1]) >> blocks[chosen]) & 1
                truth |= bit << addr
            tables.add(truth)
        assert len(tables) == 1 << (16-2*4)
    for n in range(2, 129):
        rate = max(Q(min(1 << k, n - k), k) for k in range(1, n + 1))
        assert rate * (n.bit_length() - 1) <= 2*n
    print("1  signed maps", maps, "subparities", 16*maps, "B2 rates through n=128")


def kw(f, x, y):
    # Alice is at zero. Bob is at one. Ties go left.
    assert (value(f, x), value(f, y)) == (0, 1)
    if isinstance(f, int):
        return abs(f) - 1
    op, a, b = f
    return kw(a if value(a, y if op else x) == op else b, x, y)


def games():
    a = xor(xor(1, 2), xor(3, 4))
    b = xor(xor(1, 3), xor(2, 4))
    assert leaves(a) == leaves(b) == 16
    bad = [0, 0]
    pairs = 0
    for x, y in product(range(16), repeat=2):
        if x.bit_count() % 2 or not y.bit_count() % 2:
            continue
        pairs += 1
        for t, f in enumerate((a, b)):
            i = kw(f, x, y)
            assert (x ^ y) >> i & 1
            row = ((x ^ y) >> (2*(i // 2))) & 3
            bad[t] += row.bit_count() % 2 == 0
    assert pairs == 64 and not bad[0] and bad[1]
    # Test the direct table-count budget on a grid without logarithm rounding.
    for n in range(4, 257):
        for k in range(1, n + 1):
            alphabet = 16*k
            enc = 2**min(n, 1 << k)
            s = 0
            while alphabet**(s+1) < enc:
                s += 1
            assert alphabet**s < enc <= alphabet**(s+1)
            assert (s * (n.bit_length()-1)**2 * max(1, (n.bit_length()-1).bit_length()-1)
                    <= 8*n*k*k)
    print("2  KW pairs", pairs, "row violations aligned/interleaved", bad)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def transpose(a):
    return list(zip(*a, strict=True))


def mul(a, b):
    bt = transpose(b)
    return [[dot(row, col) for col in bt] for row in a]


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    b = [list(r) + e for r, e in zip(a, identity(n), strict=True)]
    for i in range(n):
        # The matrices inverted below are positive definite.
        p = b[i][i]
        assert p > 0
        b[i] = [Q(v, p) for v in b[i]]
        for j in range(n):
            if i != j and b[j][i]:
                b[j] = [v - b[j][i]*u for v, u in zip(b[j], b[i], strict=True)]
    assert [r[:n] for r in b] == identity(n)
    return [r[n:] for r in b]


def psd(a):
    assert [tuple(r) for r in a] == transpose(a)
    b = [list(r) for r in a]
    for i, r in enumerate(b):
        p = r[i]
        if p == 0:
            assert not any(r[i:])
        else:
            assert p > 0
            for j in range(i + 1, len(b)):
                u = Q(b[j][i], p)
                for k in range(i + 1, len(b)):
                    b[j][k] -= u*r[k]


def check_norm(a, w, bound):
    # Weighted coordinates. Test both signs of the symmetric absolute matrix.
    for sign in (-1, 1):
        psd([[w[i]*(bound*(i == j) + sign*abs(v)) for j, v in enumerate(r)]
             for i, r in enumerate(a)])


def comb_projection(ops, w):
    # Raw variables t. Constraints A t=0. Orthogonal in metric W=diag(w).
    n = len(w)
    assert len(ops) == n - 2
    eye = identity(n)
    residual = eye[0]
    rows = []
    for i, op in enumerate(ops, 1):
        diff = [r - b for r, b in zip(residual, eye[i], strict=True)]
        if op:
            residual = diff
        else:
            rows.append(diff)
    rows.append([r - b for r, b in zip(residual, eye[-1], strict=True)])
    dual = [[Q(v, w[i]) for v in col] for i, col in enumerate(transpose(rows))]
    r = mul(dual, mul(inverse(mul(rows, dual)), rows))
    assert mul(r, r) == r and mul(rows, r) == rows
    check_norm(r, w, 5)
    # In t coordinates the common right factor is w_j times the raw minimal flow.
    b = [w[-1]]
    energy = w[-1]
    for j in range(n - 2, 0, -1):
        if ops[j-1]:
            u = Q(energy, energy + w[j])
            b = [u*w[j]] + [(1-u)*v for v in b]
            energy = u*w[j]
        else:
            b = [w[j]] + b
            energy += w[j]
    assert all(v > 0 for v in b)
    for i in range(n-1):
        assert all(r[i][j]*b[i] == r[i][i+1]*b[j-1] for j in range(i+1, n))
        # Exact squared norm across this prefix cut equals the squared Frobenius norm.
        assert sum(w[k]*r[k][j]**2 / w[j]
                   for k in range(i+1) for j in range(i+1, n)) <= 1
    return r


def failed_shortcuts():
    # Leaf block of the uncut flow projector on a complete alternating tree.
    # Haar splits at OR gates, plus the vector with terminal flow 1.
    rows = []
    for h in range(2, 13):
        s = 1 << h
        beta = Q(1, 1 << (h//2))
        alpha = s*beta**2 / (1 + s*beta**2)
        total = Q(0)
        prefix = alpha
        for d in range(h):
            bit = d % 2
            val = (prefix - bit*(1 << d)) / s
            mass = abs(val)*(s >> (d+1))
            if d:
                assert mass >= Q(1, 4)
            total += mass
            prefix += bit*(1 << d)
        assert total >= Q(h-1, 4)
        rows.append(total)
    assert rows[-1] > 3
    # Keeping every gate of an all-AND chain makes the proposed positive budget fail.
    n = 1 << 18
    spend = sum(Q(sum(range(1 << h, 1 << (h+1))), 64*n*(1 << (h//2)))
                for h in range(18))
    assert spend > 1
    print("3  global off-diagonal row mass h=12", rows[-1], "all-gates chain spend", spend)


def trees(n, first=1):
    if n == 1:
        yield first
        return
    for k in range(1, n):
        for a in trees(k, first):
            for b in trees(n-k, first+k):
                for op in (0, 1):
                    yield (op, a, b)


def layout(f):
    data = {}

    def walk(g, v, p, q):
        n = leaves(g)
        assert p*q == Q(n, leaves(f))
        rank = n.bit_length()-1
        data[v] = (g, p, q, rank)
        if n > 1:
            for bit, child in zip("01", g[1:], strict=True):
                share = Q(leaves(child), n)
                walk(child, v+bit, p if g[0] else p*share, q*share if g[0] else q)

    walk(f, "", Q(1), Q(1))
    ports = [v for v in data if not v or data[v][3] != data[v[:-1]][3]]
    w = [data[v][1] / (64 << (data[v][3]//2)) if v else Q(1) for v in ports]
    n = len(ports)
    groups = []
    z = [[Q(0)]*n for _ in range(n)]
    for i, v in enumerate(ports):
        if not data[v][3]:
            continue
        indices, ops = [i], []
        while True:
            ops.append(data[v][0][0])
            a, b = v+"0", v+"1"
            if a not in ports:
                a, b = b, a
            indices.append(ports.index(a))
            if b in ports:
                indices.append(ports.index(b))
                break
            v = b
        r = comb_projection(ops, [w[j] for j in indices])
        for k, u in enumerate(indices):
            for l, t in enumerate(indices):
                z[u][t] += r[k][l] / 2
        groups.append((indices, r))
    assert all(1 <= sum(i in ids for ids, _ in groups) <= 2 for i in range(n))
    check_norm(z, w, 5)
    for sign in (1, -1):
        psd([[w[i]*(sign*a + (sign == -1)*(i == j)) for j, a in enumerate(r)]
             for i, r in enumerate(z)])
    return data, ports, w, z, groups


def certificates(f, x, data, ports, w, groups):
    bit = value(f, x)
    marked = {""}
    for v, (g, _, _, _) in data.items():
        if v not in marked or isinstance(g, int):
            continue
        assert value(g, x) == bit
        if g[0] == bit:
            marked.add(v + ("0" if value(g[1], x) == bit else "1"))
        else:
            marked.update((v+"0", v+"1"))
    for rank in range(leaves(f).bit_length()):
        assert sum(data[v][2-bit] for v in ports
                   if data[v][3] == rank and v in marked) <= 1
    d = [int(data[v][3] > 0 or value(data[v][0], x)) for v in ports]
    h = [int(v in marked) for v in ports]
    if bit:
        assert sum(a*b for a, b in zip(w, h, strict=True)) <= Q(17, 16)
        assert all(a <= b for a, b in zip(h, d, strict=True))
        for ids, r in groups:
            assert all(not dot(row, [h[j] for j in ids]) for row in r)
    else:
        total = [Q(0)] * len(w)
        cost = Q(0)
        for ids, r in groups:
            # Dual z_C in raw coordinates has entries +/- 1 / w_i.
            u = [Q(h[i] if k == 0 else -h[i], w[i]) for k, i in enumerate(ids)]
            assert [dot(row, u) for row in r] == u
            for i, v in zip(ids, u, strict=True):
                total[i] += v*d[i]
                cost += v*v*w[i]
        assert total == [1] + [0]*(len(w)-1)
        assert cost <= 2*(1 + 192*leaves(f))
    return d


def filter_score(z, w, d, t):
    # M = I - D Z D. Integer recurrence for U_(2t)(sqrt(M)) e_0.
    # Return the squared norm divided by (2t+1)^2 in the W metric.
    n = len(w)
    den = lcm(*(v.denominator for row in z for v in row))
    mult = [[int(den*(2*(i == j) - 4*d[i]*z[i][j]*d[j])) for j in range(n)]
            for i in range(n)]
    prev = [1] + [0]*(n-1)
    cur = [row[0] + den*(i == 0) for i, row in enumerate(mult)]
    for _ in range(1, t):
        prev, cur = cur, [dot(r, cur) - den*den*a for r, a in zip(mult, prev, strict=True)]
    return sum(v*v*b for v, b in zip(cur, w, strict=True)) / ((2*t+1)*den**t)**2


def mobius(values):
    a = list(values)
    for j in range((len(a)-1).bit_length()):
        for i in range(len(a)):
            if i >> j & 1:
                a[i] -= a[i ^ (1 << j)]
    return a


def filter_test(f, bits):
    data, ports, w, z, groups = layout(f)
    t = 64*(isqrt(leaves(f)-1)+1)
    table = []
    for x in range(1 << bits):
        d = certificates(f, x, data, ports, w, groups)
        y = filter_score(z, w, d, t)
        assert 0 <= y <= 1
        assert y >= Q(16, 17) if value(f, x) else y <= Q(1, 16)
        table.append(y)
    coef = mobius(table)
    # Here the input bits are independent positive leaves unless a test
    # deliberately substitutes a signed variable. Use the expansion cost 2^degree.
    cost = 1 if bits == leaves(f) else 2
    assert sum(abs(v) for v in coef) <= (42*cost)**(2*t)
    for x, y in enumerate(table):
        assert y == sum(v for i, v in enumerate(coef) if i & x == i)
    return len(table)


def paths():
    count = 0
    for k in range(1, 7):
        for ops in product(range(2), repeat=k):
            w = [Q((i+2)**2, i+3) if i % 2 else Q(1, (i+3)**2) for i in range(k+2)]
            comb_projection(ops, w)
            count += 1
    cases = 0
    rows = 0
    for n in range(2, 5):
        for f in trees(n):
            rows += filter_test(f, n)
            cases += 1
    # Go beyond independent occurrence variables. Include a cross-row XOR
    # protocol and a long chain with repeated and negated variables.
    chain = 1
    for i in range(2, 13):
        chain = (i % 2, chain, (1 + i % 3) * (-1 if i % 4 == 1 else 1))
    rows += filter_test(chain, 3)
    rows += filter_test(xor(xor(1, 3), xor(2, 4)), 4)
    assert count == 126 and cases == 50 and rows == 736
    print("4  weighted combs", count, "formula trees", cases+2, "Chebyshev scores", rows)


def pieces(f, limit):
    # Return a top formula on freshly named inputs. Evaluate side contexts
    # twice, with a Boolean constant at the hole. None denotes no gate here.
    atoms = []

    def atom(g):
        atoms.append(g)
        return len(atoms)

    def split(g):
        if leaves(g) <= limit:
            return atom(g)
        side, size = [], 0
        while True:
            op, a, b = g
            if leaves(a) < leaves(b):
                a, b = b, a
            if leaves(b) > limit:
                top = (op, split(a), split(b))
                break
            if leaves(a) <= limit:
                top = (op, atom(a), atom(b))
                break
            side.append((op, b))
            size += leaves(b)
            g = a
            if size >= limit:
                top = split(g)
                break
        if not side:
            return top

        def fill(bit):
            y = None
            for op, b in reversed(side):
                if y is not None:
                    y = (op, b, y)
                elif bit != op:
                    y = b
            return atom(y) if y is not None else None

        lo, hi = fill(0), fill(1)
        if hi is not None:
            top = (0, top, hi)
        return (1, lo, top) if lo is not None else top

    return split(f), atoms


def spectrum(truth):
    a = list(truth)
    j = 1
    while j < len(a):
        for i in range(len(a)):
            if not i & j:
                a[i], a[i+j] = a[i]+a[i+j], a[i]-a[i+j]
        j *= 2
    assert sum(c*c for c in a) == len(a)**2
    return a


def transfer():
    cases = 0
    for f in (parity_tree((1, 2, 3, 4)), xor(xor(1, 3), xor(2, 4)),
              xor((0, 1, -2), (1, 3, 4)), (0, 1, (1, 2, (0, 3, 4)))):
        for b in range(1, leaves(f)+1):
            top, atoms = pieces(f, b)
            assert len(atoms) == leaves(top) <= 8*Q(leaves(f), b)
            assert max(map(leaves, atoms)) <= 2*b
            for x in range(16):
                y = sum(value(g, x) << i for i, g in enumerate(atoms))
                assert value(top, y) == value(f, x)
            cases += 1

    # Every 3-bit function, then 4-bit samples and parity; variable survival
    # events are mutually exclusive within each block.
    count = 0
    for n, stars, masks in [
        (3, (1, 2, 4), range(256)),
        (4, (5, 6, 9, 10), [0x6996, 0x1276, 0x33CA, 0x4334, 0xFFFE, 0xAA55]),
    ]:
        length = 1 << n
        for mask in masks:
            truth = [1-2*((mask >> x) & 1) for x in range(length)]
            a = spectrum(truth)
            degree = max(i.bit_count() for i, c in enumerate(a) if c)
            assert all(c*(1 << degree) % length == 0 for c in a)
            for star in stars:
                actual = [0]*(n+1)
                expected = [0]*(n+1)
                for x in range(length):
                    restricted = [truth[(x & ~star) | (y & star)] for y in range(length)]
                    for i, c in enumerate(spectrum(restricted)):
                        actual[i.bit_count()] += c*c
                for i, c in enumerate(a):
                    expected[(star & i).bit_count()] += length*c*c
                assert actual == expected
            for d in range(1, n+1):
                left = sum(c*c for star in stars for i, c in enumerate(a)
                           if (i & star).bit_count() == d)
                right = sum(c*c*comb(i.bit_count(), d) for i, c in enumerate(a))
                assert left*(n if n == 3 else 2)**d <= right*len(stars)
            count += 1
    # Constants in the amplifier and in the polynomial tail estimate.
    for k in range(1, 65):
        assert 16*(1 + 2*42**(384*k)) < 7*(1 << (2400*k))
        assert 4*(1 + 192*k*k)*16 <= (128*k+1)**2
        for t in range(16):
            assert (t+1)**k <= product_int(t+1, t+k)
    print("5  formula cuts", cases, "Fourier transfer tables", count)


def product_int(a, b):
    acc = 1
    for i in range(a, b+1):
        acc *= i
    return acc


def ip_lift():
    # t=1 plus a local mask on each side. Two-block XOR dual, then a
    # singleton dual for OR. Test orthogonality and the resulting norm cap.
    g = [[(-1)**(((x & y) & 1) ^ (x >> 1) ^ (y >> 1)) for y in range(4)]
         for x in range(4)]
    assert all(sum(row) == 0 for row in g + transpose(g))
    matrices = []
    for mask in range(4):
        matrices.append([[(g[x % 4][y % 4] if mask & 1 else 1) *
                          (g[x // 4][y // 4] if mask & 2 else 1)
                          for y in range(16)] for x in range(16)])
    for i, a in enumerate(matrices):
        for j, b in enumerate(matrices):
            if i != j:
                assert not any(map(any, mul(a, transpose(b))))
                assert not any(map(any, mul(transpose(a), b)))
    for degree, psi, f in [(2, [1, -1, -1, 1], [1, -1, -1, 1]),
                           (1, [2, -1, -1, 0], [1, -1, -1, -1])]:
        assert sum(map(abs, psi)) == dot(psi, f) == 4
        a = [[psi[(matrices[1][x][y] == -1) + 2*(matrices[2][x][y] == -1)]
              for y in range(16)] for x in range(16)]
        assert sum(abs(v) for row in a for v in row) == 256
        gram = mul(a, transpose(a))
        psd([[(256 >> degree)*(i == j) - v for j, v in enumerate(r)]
             for i, r in enumerate(gram)])
    # Exhaust all 4-by-4 rectangles for the two-bit unmasked IP.
    h = [[(-1)**((x & y).bit_count()) for y in range(4)] for x in range(4)]
    disc = max(abs(sum(h[x][y] for x in range(4) for y in range(4)
                       if u >> x & 1 and v >> y & 1)) for u, v in product(range(16), repeat=2))
    assert disc <= 8
    print("6  tensor masks", len(matrices), "dual degrees 1,2  IP2 rectangle bias", Q(disc, 16))


def gf_product(a, b):
    # A polynomial basis for the field of 256 elements.
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a = (a << 1) ^ (0x11B if a & 128 else 0)
    return c


def code_eval(word, u):
    r = 0
    for i in reversed(range(4)):
        r = gf_product(r, u) ^ ((word >> i) & 1)
    return r


def code():
    assert all(len({gf_product(i, j) for j in range(256)}) == 256 for i in range(1, 256))
    rows = [sum(((u & v).bit_count() % 2) << v for v in range(256)) for u in range(256)]
    table = [sum(rows[code_eval(word, u)] << (256*u) for u in range(256))
             for word in range(16)]
    n = 1 << 16
    eps = Q(1, 4)
    for i in range(16):
        for j in range(i):
            corr = 1 - Q(2*(table[i] ^ table[j]).bit_count(), n)
            roots = sum(code_eval(i ^ j, u) == 0 for u in range(256))
            assert corr == Q(roots, 256) <= Q(3, 256) < eps**2 / 2
    one = (1 << n) - 1
    pos = [one // ((1 << (1 << i))+1) << (1 << i) for i in range(16)]
    literals = pos + [one ^ col for col in pos]
    candidates = {a & b for a in literals for b in literals}
    candidates |= {one ^ c for c in candidates}
    seen = set()
    biggest = 0
    for c in candidates:
        hit = {i for i, z in enumerate(table) if n - 2*(c ^ z).bit_count() >= n // 4}
        assert len(hit)*eps**2 <= 1 + max(0, len(hit)-1)*Q(3, 256)
        biggest = max(biggest, len(hit))
        seen.update(hit)
    assert set(range(16)) - seen
    for m in [2**k + j for k in range(10, 129) for j in (-1, 0, 1)]:
        h = (m-1).bit_length()
        r = 8*h
        s = m // (4*(32*r-1).bit_length())
        assert (m-1) * 2**(2*h+1) <= 2**(4*h)
        assert 4*s*(32*r-1).bit_length() <= m
        assert m + 4*(1+2*h) < 4*m
        assert 2*r*(m//r) >= m and 4*h <= 4*(m.bit_length())
    print("7  coded truth tables", len(table), "two-leaf functions", len(candidates),
          "max list", biggest, "avoiding words", len(table)-len(seen))


def majority(j, x):
    return sum(comb(2*j+1, i)*x**i*(1-x)**(2*j+1-i) for i in range(j+1, 2*j+2))


def weighted():
    # A direct noisy substitution in OR fails despite tiny individual errors.
    assert 1 - Q(255, 256)**256 > Q(1, 2)
    widths = (1, 2, 3)
    blocks = [1, 6, 56]
    tests = 0
    for mon in range(64):
        deg = sum(r for r, block in zip(widths, blocks, strict=True) if mon & block == block)
        assert deg <= mon.bit_count()
        truth = []
        for y in range(8):
            points = [x for x in range(64) if all((x & m).bit_count() % 2 == (y >> j & 1)
                                                   for j, m in enumerate(blocks))]
            val = Q(sum((x & mon) == mon for x in points), len(points))
            pred = Q(1)
            for j, (r, m) in enumerate(zip(widths, blocks, strict=True)):
                if mon & m == m:
                    pred *= Q(int((y >> j & 1) == r % 2), 1 << (r-1))
                else:
                    pred *= Q(1, 1 << (mon & m).bit_count())
            assert val == pred
            truth.append(val)
            tests += 1
        assert sum(map(abs, mobius(truth))) <= 1
    # Truncate the tensor of majority differences at an intentionally small cost.
    limit = 5
    for y in range(8):
        terms = {0: Q(1)}
        for i, r in enumerate(widths):
            bit = (y >> i) & 1
            delta = Q(1, 1 << (8*r))
            x = 1-delta if bit else delta
            new = {}
            last = Q(0)
            for j in range(limit//r + 1):
                now = majority(j, x)
                diff = now-last
                assert abs(diff) <= Q(1, 1 << (6*r*j))
                for cost, v in terms.items():
                    if cost + r*j <= limit:
                        k = cost + r*j
                        new[k] = new.get(k, Q(0)) + v*diff
                last = now
            terms = new
        assert abs(sum(terms.values()) - int(y == 7)) <= Q(1, 1 << (5*limit-len(widths)))
    # Two different block widths, each with both local masks. A single matrix
    # for their product has normalized squared norm 2^(-1-2).
    def sign(i, j, t):
        return (-1)**(((i & j) & ((1 << t)-1)).bit_count() ^ ((i ^ j) >> t))

    mat = [[sign(i % 4, j % 4, 1)*sign(i//4, j//4, 2) for j in range(32)]
           for i in range(32)]
    gram = mul(mat, transpose(mat))
    bound = 32**2 // 8
    psd([[bound*(i == j) - v for j, v in enumerate(row)] for i, row in enumerate(gram)])
    assert mul(gram, gram) == [[bound*v for v in row] for row in gram]
    # Exact accuracy factors at the extreme permitted entries.
    assert Q(9, 4097) < Q(1, 256)
    assert Q(1, 2)*(1-Q(16, 19)*Q(13, 16)) == Q(3, 19)
    for e in range(1, 17):
        m = 4*(e+1)+1
        assert 4*Q(12, 19)**m < Q(1, 4**e)
        assert 2*majority(m//2, Q(3, 19)) <= Q(1, 2**e)
    assert 1 + 2*84**256 <= 1 << 1794
    assert 1794 + 256 - 5*512 <= -4
    assert 1794 + 512 + 256 + 4*(256 + 2*512) < 7800
    print("8  conditioned monomial values", tests, "noisy products 8  squared norm", Q(bound, 32**2))


if __name__ == "__main__":
    projections()
    games()
    failed_shortcuts()
    paths()
    transfer()
    ip_lift()
    code()
    weighted()
