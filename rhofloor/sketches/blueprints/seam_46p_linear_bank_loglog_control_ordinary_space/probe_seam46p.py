"""Finite checks for Seam 46P. All large snapshots and truth vectors are test fixtures."""

from itertools import combinations, product
from math import comb, gcd, prod
from random import Random


def check(cond, detail):
    if not cond:
        raise AssertionError(detail)


def clog(n):
    return (n - 1).bit_length()


def submasks(x):
    a = x
    while True:
        yield a
        if not a:
            return
        a = (a - 1) & x


def stages(r):
    while r:
        yield r
        r -= max(1, r // 8)


def chunks(j, a):
    # Bottom first. After paying for a, grow by at most half the height covered.
    done = 0
    while done < j:
        d = min(j - done, a if not done else max(1, done // 2))
        yield d
        done += d


def costs(j, a):
    c, k, done = 2, 2, 0
    for d in chunks(j, a):
        r = 1 << d
        length = len(list(stages(r)))
        done += d
        c += (1 << (j - done)) * (2 * r + length * (1 + r + comb(r, 2)))
        k *= 8 * length
    check(done == j, "cut coverage")
    return c, k


def schedules():
    cases = extended = 0
    for lg in (16, 23, 32, 61, 128, 257, 1024):
        n = 1 << lg
        ell = clog(n + 2)
        h = n // ell
        u = n * n // ell
        check(n <= u and h >= 2, "unbounded gate cap")
        for exponent in (1, 2, 5, 11):
            vertices = n**exponent
            depth = n // (exponent * ell)
            check(2 <= depth < vertices and vertices - depth + 1 >= 1, "threshold shape")
            check(vertices - depth >= 1 and depth * clog(vertices + 1) <= n, "bag schedule")
        for machine in (1, 2, 5, 11):
            b = n // machine
            t = n * n // (machine * machine * ell)
            check(clog(t + 2) <= b <= t and t >= n, "clock")
        for j in sorted({1, 2, 3, 4, 5, 6, 9, 12, 17, 31, 62, 125, lg // 3, lg - 2 * clog(ell + 1) - 2}):
            for a in sorted({1, max(1, j // 4), max(1, j // 2), j}):
                if not 1 <= a <= j or j + a + 2 * clog(ell + 1) > ell:
                    continue
                c, k = costs(j, a)
                J = clog(j + 2) * (1 + clog((j + a - 1) // a))
                s = n * n >> (j + a)
                d = n * j // J
                m = (n + c - 1) // c
                R = (d + j - 1) // j
                check(n <= s and clog(s + 1) <= d <= s and 1 <= m <= s, "binary caps")
                check(m * c < n + c and c <= 128 * (a + 1) * (1 << (j + a)), "bank")
                check(clog(k) <= 32 * J, "control")
                charge = m * c + R * (clog(k) + clog(2 + (s + m * R - 1) // (m * R)))
                check(charge <= 100 * n, ("charge", lg, j, a))
                for p in (1, 2, 4):
                    check(h**p * d <= h**p * s and h**p > 1, "pieces")
                cases += 1
                scale = (a + 1) << (j + a)
                check(scale <= n, "extended storage range")
                for cap in {n, s, s * j**2, n**4}:
                    top = 2*n*n + cap * scale * J
                    jp = J + clog((top + n*n - 1) // (n*n))
                    depth = min(cap, n*j // jp)
                    check(clog(cap + 1) <= depth <= cap and cap >= n, "extended tree cap")
                    rp = (n*j // jp + j - 1) // j
                    billed = m*c + rp * (clog(k) + clog(2 + (cap + m*rp - 1) // (m*rp)))
                    check(billed <= 100*n, "extended budget")
                    extended += 1
    check(cases > 100, "few schedules")
    check(extended > cases, 'few extended caps')
    return cases, extended


def seed16():
    # h=2, two centre columns, m=14. z' has only one bit.
    for s in range(1 << 18):
        if all(2 <= (((s if v & 1 else 0) ^ (s >> 1 if v & 2 else 0)) & 16383).bit_count() <= 12
               for v in (1, 2, 3)):
            for v, z in product((1, 2, 3), repeat=2):
                weight = 0
                for i in range(14):
                    row = ((v & (s >> i)).bit_count() & 1)
                    weight += (z & 1) ^ (row & ((z & 1) ^ (z >> 1)))
                check(weight >= 2, "Toeplitz test")
            return s
    raise AssertionError("seed")


def columns(r):
    allones = (1 << (1 << r)) - 1
    return [allones // ((1 << (1 << i)) + 1) << (1 << i) for i in range(r)]


def mobius(table, xs):
    for i, col in enumerate(xs):
        table ^= (table << (1 << i)) & col
    return table


def large_reduction():
    seed = seed16()
    tested = 0
    for r in (8, 16):
        h = r // 8
        xs = columns(r)
        ones = (1 << (1 << r)) - 1
        top = 1 << ((1 << r) - 1)
        check(all(((col >> x) & 1) == ((x >> i) & 1)
                  for i, col in enumerate(xs) for x in range(1 << r)), "bit slices")
        for mask in [0, (1 << comb(r, 2)) - 1] + [rng.getrandbits(comb(r, 2)) for _ in range(5)]:
            y = {(i, j): (mask >> k) & 1 for k, (i, j) in enumerate(combinations(range(r), 2))}
            ans = 0
            for w in [()] + ([(p,) for p in range(1, r)] if h == 2 else []):
                for extra in ([(), w] if w else [()]):
                    outside = [q for q in range(1, r) if q not in extra]
                    partial = 0
                    for v in range(1, 1 << h):
                        term = ones
                        for i, q in enumerate(outside):
                            p = extra[0] if extra and (v & (seed >> i)).bit_count() % 2 else 0
                            term &= (xs[q] & xs[p]) ^ (ones if y[min(p, q), max(p, q)] else 0)
                        partial ^= term
                    ans ^= partial
                    # Direct small-erasure expansion for this centre, before inclusion-exclusion.
                    expected = 0
                    for u in range(h):
                        for missing in combinations(outside, u):
                            if all(y[0, q] for q in missing):
                                x = (1 << r) - 1 - sum(1 << q for q in missing)
                                expected ^= 1 << x
                    high = sum(1 << x for x in range(1 << r) if x.bit_count() > r - h)
                    check(mobius(partial, xs) & high == expected, "centre")
            error = mobius(ans ^ top, xs)
            check(error & high == 0 and mobius(error, xs) ^ ans == top, "degree and all values")
            tested += 1 << r
    return seed, tested


def dictionary(x):
    return [1] + x + [a & b for a, b in combinations(x, 2)]


def value(anf, x):
    return sum((anf >> u) & 1 for u in submasks(x)) & 1


def read(anf, t, table):
    # t <= 4 in the recursive tests. Padding uses the dirty constant.
    parity = 0
    while anf:
        s = (anf & -anf).bit_length() - 1
        anf &= anf - 1
        check(s.bit_count() <= t, "stage cap")
        bit = int(s.bit_count() == t or table[0] == 1)
        for i in range(s.bit_length()):
            if (s >> i) & 1:
                bit &= table[i + 1]
        parity ^= bit
    return parity


def reduce_anf(anf, t, mask, r):
    truth = 0
    for x in range(1 << r):
        shifted = [a ^ b for a, b in zip(mask, dictionary([(x >> i) & 1 for i in range(r)]), strict=True)]
        truth |= (value(anf, x) ^ read(anf, t, shifted)) << x
    result = mobius(truth, columns(r))
    check(all(i.bit_count() < t for i in range(1 << r) if (result >> i) & 1), "small degree")
    check(all(value(result, x) == ((truth >> x) & 1) for x in range(1 << r)), "all coefficients")
    return result


def toggle(bank, inc):
    check(len(bank) == len(inc), "width")
    for i, bit in enumerate(inc):
        bank[i] ^= bit


def snapshot(banks):
    return {key: bits.copy() for key, bits in banks.items()}


def verify(banks, before, target, delta, where):
    check(set(before) == set(banks) and len(delta) == len(before[target]), where)
    for key in before:
        want = before[key]
        if key == target:
            want = [a ^ b for a, b in zip(want, delta, strict=True)]
        check(banks[key] == want, (where, key, banks[key], want))
    counts[where] = counts.get(where, 0) + 1


def quadratic(banks, pos, stage, rows, r, arg, true):
    before = snapshot(banks)
    check(r * rows == len(true), 'quadratic argument shape')
    v, w = banks[pos, "v"], banks[pos, "w"]
    table = banks[pos, stage]
    for corner, name in enumerate(("v", "w", "v", "w")):
        for row in range(rows):
            off = row * r
            base = row * (1 + r + comb(r, 2))
            table[base] ^= int(corner == 0)
            if corner < 2:
                for i in range(r):
                    table[base + 1 + i] ^= v[off + i]
            for k, (i, j) in enumerate(combinations(range(r), 2)):
                table[base + 1 + r + k] ^= v[off + i] & w[off + j]
        arg((pos, name))
    delta = [b for start in range(0, rows * r, r) for b in dictionary(true[start:start + r])]
    verify(banks, before, (pos, stage), delta, "quadratic")


def batching(cuts, flip):
    # Two lanes, with a partial final batch. Two batches in group 1, then one each.
    lanes = 2
    size = 1 << sum(cuts)
    width = lanes * size
    banks = {0: [0, 0], 1: [0, 0]}
    dims = []
    rows = width
    for i, d in enumerate(cuts):
        r = 1 << d
        rows //= r
        dims.append((rows, r))
        for name in ("v", "w"):
            banks[i, name] = [0] * (rows * r)
        for t in stages(r):
            banks[i, t] = [0] * (rows * (1 + r + comb(r, 2)))
    for bits in banks.values():
        bits[:] = [rng.randrange(2) for _ in bits]
    truth, desc = {}, {}
    for b in range(4):
        parents = ((), (), (0, 1), (0, 2))[b]
        if size >= 8 and b == 2:
            parents = ()
        source = [(flip + i + b + i // 3) % 2 for i in range(width)]
        edges = {p: [(i, (i + b) % 2) for i in range(k, width, 3)] for k, p in enumerate(parents)}
        pins = [c ^ (sum(truth[p][u] for p in parents for q, u in edges[p] if q == i) & 1)
                for i, c in enumerate(source)]
        refs = [pins]
        local = []
        for i, (rows, r) in enumerate(dims):
            # Explicit depth-one/two binary formulas with a product at the top.
            def formula(x, row):
                a = (x[0] & x[1]) ^ ((b + row + i) & 1)
                return ((a & (x[2] ^ x[3])) if r == 4 else a) ^ (flip if i == len(cuts) - 1 else 0)

            def live(row):
                return not (b in (1, 3) and row >= rows // 2)

            args = refs[-1]
            refs.append([formula(args[q*r:q*r+r], q) if live(q) else 0 for q in range(rows)])
            local.append([mobius(sum(formula([(x >> k) & 1 for k in range(r)], q) << x
                                     for x in range(1 << r)), columns(r)) if live(q) else 0
                          for q in range(rows)])
        truth[b] = refs[-1]
        desc[b] = source, edges, refs, local

    def batch(b, dest):
        before = snapshot(banks)
        source, edges, refs, local = desc[b]
        other = 1 - dest

        def layer(pos, target):
            initial = snapshot(banks)
            if pos < 0:
                toggle(banks[target], source)
                for p, wiring in edges.items():
                    for _ in range(2):
                        for q, u in wiring:
                            banks[target][q] ^= banks[other][u]
                        immediate[p] += 1
                        batch(p, other)
                verify(banks, initial, target, refs[0], "argument")
                return
            rows, r = dims[pos]
            nr = 1 + r + comb(r, 2)
            anfs = local[pos].copy()
            for t in stages(r):
                original = banks[pos, t].copy()
                for step in (0, 1):
                    quadratic(banks, pos, t, rows, r, lambda into: layer(pos - 1, into), refs[pos])
                    if not step:
                        for q in range(rows):
                            banks[target][q] ^= read(anfs[q], t, banks[pos, t][q*nr:q*nr+nr])
                for q in range(rows):
                    anfs[q] = reduce_anf(anfs[q], t, original[q*nr:q*nr+nr], r)
            toggle(banks[target], anfs)
            verify(banks, initial, target, refs[pos + 1], "layer")

        if edges:
            expected_calls = 2 * prod(8 * len(list(stages(r))) for _, r in dims)
            immediate = {p: 0 for p in edges}
            layer(len(cuts) - 1, dest)
            check(all(actual == expected_calls for actual in immediate.values()), "mixed radix phases")
        else:
            toggle(banks[dest], truth[b])
        verify(banks, before, dest, truth[b], "batch")

    start = snapshot(banks)
    batch(3, flip)
    batch(3, flip)
    check(banks == start, "inverse calls")
    return tuple(map(tuple, truth.values()))


def crt(u, v, p):
    residue = v + p * ((u - v) % 2)
    check(0 <= residue < 2*p and residue % 2 == u and residue % p == v, "CRT multiplier")
    return residue


def odd_term(c, z, p, h):
    z %= p
    if h == 1:
        return int(z == 0) if c else -int(z == p - 1)
    return (-int(z == p - 2), int(z in (0, p - 1)), -int(z == 1))[c]


def decoded(offsets, scores, p):
    # Binary part multiplies the single-coordinate integer difference readouts.
    # The odd part first sums the h shifted offsets.
    h = len(offsets)
    answer = 0
    for b in product(range(2), repeat=h):
        for c in range(h + 1):
            z = [(off + crt(e, c, p) * a) % (2 * p)
                 for off, e, a in zip(offsets, b, scores, strict=True)]
            parity = prod(int(y % 2 == 0) if e else -int(y % 2 == 1)
                          for e, y in zip(b, z, strict=True))
            answer += parity * odd_term(c, sum(z), p, h)
    expected = 0
    if not any(scores):
        expected = prod((-1)**(y % 2) for y in offsets) * sum(
            odd_term(c, sum(offsets), p, h) for c in range(h + 1))
    check(answer == expected, ("decoder", offsets, scores, p))
    if not any(offsets):
        check(answer == int(not any(scores)), "normalization")
    return answer


def ring_tests():
    tested = 0
    for p in (3, 5, 7):
        for h in (1, 2):
            for a, w in product(range(h + 1), range(p)):
                raw = sum(odd_term(c, w + c*a, p, h) for c in range(h+1))
                if a or not w:
                    check(raw == int(a == 0), "odd score readout")
            letters = [crt(b, c, p) for b, c in product(range(2), repeat=2)]
            for scores in product(letters, repeat=h):
                for offsets in product(range(2*p), repeat=h):
                    decoded(offsets, scores, p)
                    tested += 1
    # Nested responses over Z/6, with a nonzero dirty target and separately adjusted offsets.
    # Read u and v via the same recursive output contract.
    m = 6
    # Two components, on labels 0=(0,0), 1=(1,0), 2=(0,1).
    pairs = [(0, 0), (1, 0), (0, 1)]
    codes = [[int(x == i) for x in pair for i in range(2)] for pair in pairs]
    dual = [[(1 - e) * scale for e, scale in zip(row, (3, 3, 4, 4), strict=True)]
            for row in codes]
    regs = [[rng.randrange(m) for _ in range(4)] for _ in range(3)]
    labels = [1, 2, 0]
    children = {3: (0, 1), 4: (3, 2)}

    def fun(x, y):
        return (x * y + x + 2 * y + 1) % 3

    for pair in children.values():
        labels.append(fun(*(labels[i] for i in pair)))

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y, strict=True)) % m

    def score(x, y):
        return crt(int(pairs[x][0] != pairs[y][0]), int(pairs[x][1] != pairs[y][1]), 3)

    for i, j in product(range(3), repeat=2):
        check(dot(codes[i], dual[j]) == score(i, j), "score representation")
    check({score(i, j) for i, j in product(range(3), repeat=2)} == {0, 1, 3, 4}, "full score set")

    def add(x, y, scale):
        for i, e in enumerate(y):
            x[i] = (x[i] + scale * e) % m

    def call(node, dest, scale, output):
        snap = list(map(list, regs))
        if node not in children:
            add(regs[dest], output[labels[node]], scale)
        else:
            slots = [i for i in range(3) if i != dest]
            g = []
            for src, slot in zip(children[node], slots, strict=True):
                init = dot(regs[slot], regs[dest])
                call(src, dest, 1, dual)
                g.append((dot(regs[slot], regs[dest]) - init) % m)
                call(src, dest, -1, dual)
                check(g[-1] == dot(regs[slot], dual[labels[src]]) and regs == snap, "offset recovery")
            sums = {(i, j): 0 for i, j in product(range(3), repeat=2)}
            for b in product(range(2), repeat=2):
                for c in range(3):
                    for src, slot, e in zip(children[node], slots, b, strict=True):
                        call(src, slot, crt(e, c, 3), codes)
                    for pair in sums:
                        z = [(dot(regs[s], dual[y]) - u) % m
                             for s, y, u in zip(slots, pair, g, strict=True)]
                        coeff = prod(int(v % 2 == 0) if e else -int(v % 2 == 1)
                                     for e, v in zip(b, z, strict=True)) * odd_term(c, sum(z), 3, 2)
                        sums[pair] += coeff
                        add(regs[dest], output[fun(*pair)], scale * coeff)
                    for src, slot, e in zip(children[node], slots, b, strict=True):
                        call(src, slot, -crt(e, c, 3), codes)
                        check(regs[slot] == snap[slot], "ring undo")
            for pair, actual in sums.items():
                off = [(dot(snap[s], dual[y]) - u) % m
                       for s, y, u in zip(slots, pair, g, strict=True)]
                scores = [score(labels[src], y) for src, y in zip(children[node], pair, strict=True)]
                check(actual == decoded(off, scores, 3) == int(not any(scores)), "exact selection")
        want = list(map(list, snap))
        add(want[dest], output[labels[node]], scale)
        check(regs == want, "recursive ring translation")
        counts["ring"] = counts.get("ring", 0) + 1

    for target in range(3):
        call(4, target, 5, codes)
        call(4, target, 1, dual)
    return tested


def short_classes():
    # Every pair of 2 by 2 linear shifts over F3 in one Fourier class.
    # Build a dual inconsistency certificate, with a separate column for each readout input.
    vectors = list(product(range(3), repeat=2))
    maps = list(product(vectors, repeat=2))
    tested = 0
    for a, b in product(maps, repeat=2):
        dual = [[0] * 9 for _ in range(2)]
        for i, j in product(range(2), repeat=2):
            for term, c in enumerate((a, b)):
                z = [(i*(c[0][l]-a[0][l]) + j*(c[1][l]-b[1][l])) % 3 for l in range(2)]
                dual[term][3*z[0]+z[1]] += (-1)**(i+j)
        check(all(x == 0 for row in dual for x in row), "annihilation of both arbitrary tables")
        # The only nonzero right hand side is at (0,0), with unit weight.
        tested += 1
    return tested


def rank_p(matrix, p):
    basis = {}
    for row in matrix:
        v = [x % p for x in row]
        for i in range(len(row)):
            if v[i]:
                if i not in basis:
                    basis[i] = [(x * pow(v[i], -1, p)) % p for x in v]
                    break
                v = [(x - v[i]*z) % p for x, z in zip(v, basis[i], strict=True)]
    return len(basis)


def distances():
    tested = 0
    for p, w in product((2, 3), (1, 2, 3)):
        labels = list(product(range(4), repeat=w))
        distances = [[sum(a != b for a, b in zip(x, y, strict=True)) for y in labels] for x in labels]
        for values in product(range(p), repeat=w):
            f = (0,) + values
            c = [sum((-1)**(r-i) * comb(r, i) * f[i] for i in range(r+1)) % p for r in range(w+1)]
            check(all(sum(comb(i, k) * c[k] for k in range(i+1)) % p == f[i]
                      for i in range(w+1)), "Newton")
            if any(values):
                r = max(i for i, a in enumerate(c) if a)
                matrix = [[f[d] for d in row] for row in distances]
                check(rank_p(matrix, p) >= comb(w, r) * 2**r, "contrast rank")
                period = p
                while period <= r:
                    period *= p
                check(all(f[d] == f[d % period] for d in range(w+1)), "period")
                tested += 1
    for w in (4, 8, 17, 31, 100, 1023):
        scores = []
        for p in (2, 3):
            period = p
            while period**2 <= w:
                period *= p
            scores.append([int(d % period != 0) for d in range(w+1)])
            for d in range(w+1):
                check((1 - (-1)**(period-1)*comb(d-1, period-1)) % p == scores[-1][d]
                      if d else scores[-1][d] == 0, "indicator polynomial")
        check(all((x or y) == int(d != 0) for d, (x, y) in enumerate(zip(*scores, strict=True))), "CRT")
    return tested


def prime_powers():
    # Directly contract over rings, with both unit and zero-divisor top coefficients.
    tested = nonunits = 0
    for p, exponent in ((2, 2), (2, 3), (3, 2)):
        modulus = p**exponent
        w = 2
        labels = list(product(range(4), repeat=w))
        for lower, top in product(range(modulus), repeat=2):
            if not (lower or top):
                continue
            r = 2 if top else 1
            order = modulus // gcd(modulus, top or lower)
            a = max(modulus // gcd(modulus, c) for c in (lower, top))
            period = a * (p if r >= p else 1)

            def score(d):
                return (lower * d + top * comb(d, 2)) % modulus

            check(all(score(i) == score(i + period) for i in range(2*period)), "prime-power period")
            mat = [[score(sum(i != j for i, j in zip(x, y, strict=True))) for y in labels] for x in labels]
            specs = list(product(combinations(range(w), r), product(range(2), repeat=r)))

            def contrast(spec, subtract):
                support, colors = spec
                rows = []
                for i, x in enumerate(labels):
                    term = 1
                    for j in range(w):
                        if j in support:
                            term *= int(x[j] == colors[support.index(j)]) - int(x[j] == subtract)
                        else:
                            term *= int(x[j] == 3)
                    if term:
                        rows.append((i, term))
                return rows

            for left, right in product(specs, repeat=2):
                x = sum(u*v*mat[i][j] for i, u in contrast(left, 2) for j, v in contrast(right, 3))
                check(x % modulus == ((-1)**r * (top or lower) * int(left == right)) % modulus,
                      "contracted diagonal")
                if left == right:
                    check(len({k*x % modulus for k in range(modulus)}) == order, "additive order")
            tested += 1
            nonunits += order < modulus
        power = exponent * (modulus // p) * (p-1)
        for z in range(modulus):
            check(pow(z, power, modulus) == int(z % p != 0), "canonical lift")
    check(nonunits > 0 and tested > nonunits, "nonunit coverage")
    return tested, nonunits


def shared_masks():
    # Differences of degree up to four on top of common dense terms.
    # Each readout can depend on every mask bit.
    n, k = 64, 4
    allsets = list(range(1, 16))
    check(n*n > 8*k*(n + 2*6), "nonvacuous interaction bound")
    tested = 0
    for _ in range(60):
        hard = [rng.getrandbits(n) for _ in range(30)]
        polynomials = []
        for i in range(k):
            polynomials.append([set(hard) ^ {1 << i, rng.choice(allsets)},
                                set(hard) ^ {(1 << (i + 1)) - 1},
                                {1 << (i + 2), 32, 64, 128, 256}])
        for f, g in combinations(polynomials, 2):
            differing = set().union(*(x ^ y for x, y in zip(f, g, strict=True)))
            interactions = {pair for m in differing for pair in combinations(
                [i for i in range(n) if (m >> i) & 1], 2)}
            check(len(interactions) <= 6, "difference interactions")
        axes = rng.sample(range(4, n), k)
        # No difference term meets two of these axes.
        mask_coeffs = {}
        for i, shift in enumerate(polynomials):
            for j, support in enumerate(shift):
                for mon in support:
                    if mon & (1 << axes[i]):
                        mask_coeffs[mon] = mask_coeffs.get(mon, 0) | (1 << j)
        lookup = [[rng.randrange(2) for _ in range(8)] for _ in range(k)]
        for base in range(8):
            vals = []
            for a in range(1 << k):
                x = ((1 << n) - 1) ^ sum(1 << axes[i] for i in range(k) if not (a >> i) & 1)
                y = base
                for mon, coeff in mask_coeffs.items():
                    if x & mon == mon:
                        y ^= coeff
                vals.append([y ^ sum((sum(x & m == m for m in part) % 2) << bit
                                     for bit, part in enumerate(shift)) for shift in polynomials])
            for a, item in enumerate(vals):
                for i in range(k):
                    check(item[i] == vals[a ^ (1 << i)][i], "paired offsets")
            check(sum(lookup[i][v] for row in vals for i, v in enumerate(row)) % 2 == 0, "cancellation")
            tested += len(vals)
    return tested


def selection():
    # GF(8), x^3+x+1, two independent coordinates per pair of distinct arguments.
    def mul(a, b):
        z = 0
        for _ in range(3):
            if b & 1:
                z ^= a
            b >>= 1
            a = (a << 1) ^ (11 if a & 4 else 0)
        return z

    candidates = [[(mul(a, x) ^ b) & 1 for x in range(8)] for a, b in product(range(8), repeat=2)]
    for x, y in combinations(range(8), 2):
        check(all(sum((f[x], f[y]) == a for f in candidates) == 16
                  for a in product(range(2), repeat=2)), "pairwise bits")
    predictors = [[0]*8, [1, 1, 1, 0, 0, 0, 0, 0]]
    good = set(range(len(candidates)))
    for g in predictors:
        z = [8 - 2*sum(a != b for a, b in zip(f, g, strict=True)) for f in candidates]
        check(sum(a*a for a in z) == 8*len(z), "moment")
        good &= {i for i, a in enumerate(z) if abs(a) <= 5}
    check(len(predictors)*8 < 25 and 0 < len(good) < len(candidates), "union")
    return len(good)


if __name__ == "__main__":
    rng = Random(460046)
    counts = {}
    print("16-pin seed and large reduction evaluations", *large_reduction())
    examples = {batching(cuts, b) for cuts in ((1, 1), (1, 2), (2, 1)) for b in range(2)}
    check(len(examples) >= 2 and {z[-1][0] for z in examples} == {0, 1}, ("batch diversity", examples))
    names = ("argument", "quadratic", "layer", "batch")
    print("recursive argument, quadratic, layer and batch checks", *(counts[k] for k in names))
    print("CRT full offset tests and recursive calls", ring_tests(), counts["ring"])
    print("short Fourier classes, distance ranks and shared-mask points", short_classes(), distances(), shared_masks())
    print("prime-power contractions and nonunit cases", *prime_powers())
    print("integer schedules, extended caps and passing seeds", *schedules(), selection())
    print("46P exact checks passed")
