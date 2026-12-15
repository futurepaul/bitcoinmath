"""Finite checks for seam 18B. Run under the command in SEAM_REPORT.md."""

from collections import Counter, deque
from itertools import combinations
from random import Random


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            pivot = x.bit_length()
            if pivot not in basis:
                basis[pivot] = x
                break
            x ^= basis[pivot]
    return len(basis)


def span(basis):
    space = [0]
    for x in basis:
        space += [y ^ x for y in space]
    return space


def spaces(n, k):
    # Each linear space appears exactly once, in reduced echelon form.
    for pivots in combinations(range(n), k):
        slots = [(i, j) for i, p in enumerate(pivots)
                 for j in range(p) if j not in pivots]
        for mask in range(1 << len(slots)):
            basis = [1 << p for p in pivots]
            for r, (i, j) in enumerate(slots):
                basis[i] |= (mask >> r & 1) << j
            points = span(basis)
            yield points, sum(1 << x for x in points)


def random_mc_table(n, products, outputs, rng):
    gates = [(rng.getrandbits(i), rng.getrandbits(i))
             for i in range(n + 1, n + 1 + products)]
    masks = [rng.getrandbits(n + 1 + products) for _ in range(outputs)]
    result = []
    for x in range(1 << n):
        z = x | (1 << n)
        for i, (l, r) in enumerate(gates, n + 1):
            z |= ((l & z).bit_count() & (r & z).bit_count() & 1) << i
        result.append(sum(((h & z).bit_count() & 1) << j for j, h in enumerate(masks)))
    return result


def rank_distance():
    # Multi-source shortest paths in the 16-cube. The sources have rank <= cap.
    ranks = [rank((i >> j) & 15 for j in (0, 4, 8, 12)) for i in range(65536)]
    result = [ranks]
    for cap in (1, 2):
        dist = [0 if r <= cap else -1 for r in ranks]
        queue = deque(i for i, d in enumerate(dist) if not d)
        while queue:
            i = queue.popleft()
            for j in range(16):
                p = i ^ (1 << j)
                if dist[p] < 0:
                    dist[p] = dist[i] + 1
                    queue.append(p)
        assert all(d >= max(0, r - cap) for d, r in zip(dist, ranks))
        result.append(dist)
    return result


def all_splits():
    rng = Random(180201)
    bills = (3, 6, 9, 12, 18)
    tables = [random_mc_table(6, s, 1, rng) for s in bills]
    # Include the elementary 3-product heap of 17B.
    tables.append([((x ^ ((x >> 2) & (x >> 3))) &
                    ((x >> 1) ^ ((x >> 4) & (x >> 5)))) & 1 for x in range(64)])
    ranks, d1, d2 = rank_distance()
    for k in (2, 3):
        subs = list(spaces(6, k))
        assert len(subs) == (651 if k == 2 else 1395)
        stats = [[100, 100, 100] for _ in tables]
        total = 0
        for j, (v, mask_v) in enumerate(subs):
            rows = [[sum(tab[x ^ b] << t for t, b in enumerate(v))
                     for x in range(64)] for tab in tables]
            for u, mask_u in subs[:j]:
                if mask_u & mask_v != 1:
                    continue
                total += 1
                if k == 3:
                    for row, minima in zip(rows, stats):
                        minima[0] = min(minima[0], rank(row[a] for a in u))
                else:
                    uv = [a ^ b for a in u for b in v]
                    rest = (1 << 64) - 1
                    reps = []
                    while rest:
                        t = (rest & -rest).bit_length() - 1
                        reps.append(t)
                        rest ^= sum(1 << (x ^ t) for x in uv)
                    assert len(reps) == 4
                    _, a, b, c = u
                    for row, minima in zip(rows, stats):
                        matrices = [(row[x] | row[x ^ a] << 4 | row[x ^ b] << 8 |
                                     row[x ^ c] << 12) for x in reps]
                        minima[0] = min(minima[0], max(ranks[i] for i in matrices))
                        minima[1] = min(minima[1], sum(d1[i] for i in matrices))
                        minima[2] = min(minima[2], sum(d2[i] for i in matrices))
        assert total == (182280 if k == 2 else 357120)
        assert stats[-1][0] <= 1
        print("splits k", k, total, [v if k == 2 else v[0] for v in stats], flush=True)


def full_agreements(table):
    # A maximal agreement spans the domain. Enumerate its greedy affine basis.
    n = len(table)
    width = n.bit_length() - 1
    offset = n - 1
    values = [(x | n) | (y << (width + 1)) for x, y in enumerate(table)]

    def extend(graph, start, hit):
        if len(graph) == 2 * n:
            yield hit
            return
        used = 0
        for z in graph:
            if z & n:
                used |= 1 << (z & offset)
        for x in range(start, n):
            if used >> x & 1:
                continue
            # The greedy basis of the new agreement must still have prefix x.
            extra = [z ^ values[x] for z in graph]
            matched = 0
            for word in extra:
                i = word & offset
                if word == values[i]:
                    matched |= 1 << i
            if not matched & ((1 << x) - 1):
                yield from extend(graph + extra, x + 1, hit | matched)

    yield from extend([0], 0, 0)


def cover_number(table):
    n = len(table)
    buckets = [[] for _ in range(n + 1)]
    for group in full_agreements(table):
        buckets[group.bit_count()].append(group)
    largest = max(i for i, groups in enumerate(buckets) if groups)
    whole = (1 << n) - 1

    def search(remaining, left, max_size):
        need = remaining.bit_count()
        if not need:
            return []
        if left * max_size < need:
            return None
        # In a sorted cover, the next group has at least ceil(need/left)
        # elements before removal of overlaps.
        for size in range(max_size, (need - 1) // left, -1):
            for group in buckets[size]:
                rest = remaining & ~group
                if rest == remaining or rest.bit_count() > (left - 1) * size:
                    continue
                path = search(rest, left - 1, size)
                if path is not None:
                    return [group] + path
        return None

    for count in range((n + largest - 1) // largest, n + 1):
        cover = search(whole, count, largest)
        if cover:
            assert count == len(cover)
            for group in cover:
                xs = [x for x in range(n) if group >> x & 1]
                assert rank(x | n for x in xs) == rank((x | n) + 2*n*table[x] for x in xs)
            print("groups", n, "max/opt", largest, count, "basis counts",
                  [(i, len(b)) for i, b in enumerate(buckets) if b],
                  "cover", [hex(g) for g in cover], flush=True)
            return largest, count
    raise AssertionError("missing cover")


def groups():
    # Cross-check the full enumeration on 3-bit inputs independently.
    rng = Random(180203)
    tab = random_mc_table(3, 8, 3, rng)
    explicit = set()
    for digits in range(4096):
        offset = digits & 7
        vals = span([(digits >> j) & 7 for j in (3, 6, 9)])
        hit = [x for x in range(8) if vals[x] ^ offset == tab[x]]
        if rank(x | 8 for x in hit) == 4:
            explicit.add(sum(1 << x for x in hit))
    greedy = list(full_agreements(tab))
    assert len(greedy) == len(explicit) and set(greedy) == explicit
    for s in (0, 5, 10, 15, 25):
        print("vector products", s, flush=True)
        cover_number(random_mc_table(5, s, 5, rng))


def parity(x):
    return x.bit_count() & 1


def apply_rows(rows, x):
    return sum(parity(r & x) << i for i, r in enumerate(rows))


def pair_products(z):
    value = 0
    i = 0
    while z:
        value |= ((z & 3) == 3) << i
        i += 1
        z >>= 2
    return value


def derivative_rows(b, direction):
    # Linear part of Q(z+d)+Q(z).
    rows = []
    for mask in b:
        row = 0
        while mask:
            lsb = mask & -mask
            i = 2 * (lsb.bit_length() - 1)
            row |= ((direction >> i & 1) << (i + 1)) | ((direction >> (i + 1) & 1) << i)
            mask ^= lsb
        rows.append(row)
    return rows


def audit_quadratics():
    rng = Random(180204)
    m = 6
    b = [0b111111, 0b010101, 0b101001]
    n = 2*m - 2
    g = [1 << i for i in range(n)] + [0b0101010101, 0b1010101010]
    q = [apply_rows(b, pair_products(z)) for z in range(1 << (2*m))]
    gt = [sum(parity(z & (1 << i)) * (1 << i) for i in range(n)) ^
          (g[n] if z >> n & 1 else 0) ^ (g[n+1] if z >> (n+1) & 1 else 0)
          for z in range(len(q))]
    losses = Counter()
    for v in range(len(q)):
        rows = derivative_rows(b, v)
        assert all(q[v] ^ q[v ^ (1 << i)] == apply_rows(rows, 1 << i) for i in range(2*m))
        losses[rank(rows) - rank(gt[z] for z in rows)] += 1
    assert losses == {0: 4093, 1: 3}
    for _ in range(60):
        # Random direction space, affine offset and shift. Compare both
        # sides of the character identity averaging the derivative rank.
        u = span([rng.randrange(1 << n) for _ in range(5)])
        v0 = rng.randrange(1 << (2*m))
        vs = [v0 ^ apply_rows(g, u0) for u0 in u]
        lhs = sum(1 << (len(b) - rank(derivative_rows(b, v))) for v in vs)
        rhs = 0
        for mask in span(b):
            active = sum(3 << (2*i) for i in range(m) if mask >> i & 1)
            rhs += sum(not (active & v) for v in vs)
        assert lhs == rhs
    print("derivative rank loss counts", sorted(losses.items()), "coset identities", 60)


def polar_rows(fun, n):
    first = [fun(1 << i) for i in range(n)]
    c = fun(0)
    return [sum((fun((1 << i) ^ (1 << j)) ^ first[i] ^ first[j] ^ c) << j
                for j in range(n)) for i in range(n)]


def cubic_selector():
    rng = Random(180205)
    h = 10
    monomials = [sum(1 << i for i in triple) for triple in combinations(range(h), 3)]
    coeffs = [rng.randrange(4) for _ in monomials]
    values = []
    for x in range(1 << h):
        z = 0
        for mask, c in zip(monomials, coeffs):
            if x & mask == mask:
                z ^= c
        values.append(z)
    counts = Counter()
    # Every output character and every nonzero translation.
    for a in range(1, 4):
        seq = [parity(a & z) for z in values]
        for v in range(1, 1 << h):
            rows = polar_rows(lambda x: seq[x] ^ seq[x ^ v], h)
            assert not apply_rows(rows, v)
            r = rank(rows)
            assert r % 2 == 0
            counts[r] += 1
    print("all nonzero derivative polar ranks", sorted(counts.items()))
    assert min(counts) >= 4
    return values


def gauss_sum(fun, n):
    # Extract the quadratic in a basis, then use the hyperbolic-pair recurrence.
    rows = polar_rows(fun, n)
    c = fun(0)
    linear = sum((c ^ fun(1 << i)) << i for i in range(n))
    live = (1 << n) - 1
    scale = 1
    while live:
        u = live & -live
        i = u.bit_length() - 1
        live ^= u
        tail = rows[i] & live
        if not tail:
            if linear & u:
                return 0
            scale *= 2
            continue
        v = tail & -tail
        j = v.bit_length() - 1
        live ^= v
        p = rows[i] & live
        q = rows[j] & live
        alpha, beta = int(bool(linear & u)), int(bool(linear & v))
        c ^= alpha & beta
        linear ^= (p & q) ^ (q * alpha) ^ (p * beta)
        for k in range(n):
            if p >> k & 1:
                rows[k] ^= q
            if q >> k & 1:
                rows[k] ^= p
        scale *= 2
    return -scale if c else scale


def conditional_sign(data, eqs, baseline):
    # data is affine in the residual variables. Expand every zero test,
    # including both tests in the product term, over the common variables.
    n = len(data).bit_length() - 1
    k = len(eqs)
    total = 0
    for subset in range(1 << k):
        selected = [eqs[j] for j in range(k) if subset >> j & 1]
        width = sum(len(t) for t in selected)
        assert width <= 6
        masks = span([x for block in selected for x in block])
        base = (-2) ** len(selected)
        subtotal = sum(gauss_sum(lambda i: baseline(i) ^ parity(mask & data[i]), n)
                       for mask in masks)
        assert subtotal % (1 << width) == 0
        total += base * (subtotal >> width)
    return total


def audit_influence(tags):
    rng = Random(180206)
    circuits = [[], [0x3f], [0x25, 0x19], [0x2d, 0x17, 0x3b]]
    encoded = [i << 1 ^ (i >> 6) for i in range(1 << 10)]
    # Use a systematic injection with two redundant coordinates.
    encoded = [i | ((v & 3) << 10) for i, v in enumerate(encoded)]
    pairs = [pair_products(z) for z in encoded]
    for _ in range(128):
        tag0 = rng.randrange(len(tags))
        tag1 = rng.randrange(len(tags))
        d = rng.randrange(len(pairs))
        offset = rng.randrange(len(pairs))
        raw = [offset ^ x for x in span([rng.randrange(len(pairs)) for _ in range(6)])]
        t, t1 = tags[tag0], tags[tag1]
        b, b1 = circuits[t], circuits[t1]
        data = [pairs[x] | (pairs[x ^ d] << 6) for x in raw]
        eq = ([b] if b else []) + ([[row << 6 for row in b1]] if b1 else [])

        def baseline(i):
            return (t ^ t1 ^ parity(data[i] & 0x7df)) & 1

        predicted = conditional_sign(data, eq, baseline)
        true = sum((-1) ** (baseline(i) ^ int(bool(b) and apply_rows(b, z) == 0)
                            ^ int(bool(b1) and apply_rows(b1, z >> 6) == 0))
                   for i, z in enumerate(data))
        assert predicted == true
    print("conditioned exact shifted sign counts", 128)


def summary_checks():
    # Common quotient, unrelated linear summaries at different endpoints.
    # Generate an affine query inside a quotient fiber, including rank loss.
    rng = Random(180208)
    total = 0
    for _ in range(100):
        shift = rng.randrange(256)
        a, b = [[rng.randrange(256) for _ in range(rng.randrange(1, 5))]
                for _ in range(2)]
        f = [rng.randrange(2) for _ in range(1 << len(a))]
        g = [rng.randrange(2) for _ in range(1 << len(b))]
        off = rng.randrange(256)
        basis = [rng.randrange(256) for _ in range(7)]
        full = sum(f[apply_rows(a, off ^ v)] ^ g[apply_rows(b, off ^ shift ^ v)]
                   for v in span(basis))
        pivots = []
        for v in basis:
            col = apply_rows(a + b, v)
            if rank(pivots + [col]) > len(pivots):
                pivots.append(col)
        base = apply_rows(a, off) | (apply_rows(b, off ^ shift) << len(a))
        count = 0
        for delta in span(pivots):
            joint = base ^ delta
            count += f[joint & (len(f)-1)] ^ g[joint >> len(a)]
            total += 1
        assert full == count << (len(basis)-len(pivots))
        # Quotient by all periods. Compare the resulting joint rank with
        # the exact translation kernel on the two full tables.
        left = [f[apply_rows(a, x)] for x in range(256)]
        right = [g[apply_rows(b, x ^ shift)] for x in range(256)]
        forms = []
        for tab in (left, right):
            periods = [v for v in range(256)
                       if all(tab[x] == tab[x ^ v] for x in range(256))]
            annihilator = [r for r in range(256) if all(not parity(r & v) for v in periods)]
            assert len(periods) * len(annihilator) == 256
            forms.extend(annihilator)
        projected = rank(apply_rows(forms, v) for v in basis)
        assert projected <= len(pivots)
        same = sum(all((left[x], right[x]) == (left[x ^ v], right[x ^ v])
                       for x in range(256)) for v in span(basis))
        assert same << projected == 1 << len(basis)
    print("joint summary images", 100, "entries", total)


def rank_witnesses():
    # Probe the isolation proof on translated rectangles after adversarial
    # one-bit edits, including the XOR of two zero-set indicators.
    rng = Random(180207)
    m, r, side = 64, 8, 32
    b = [rng.getrandbits(m) for _ in range(r)]
    cols = [apply_rows(b, 1 << i) for i in range(m)]
    d = 3
    assert cols[0] != 0

    def layer(x):
        t = x & (x >> 1) & ((1 << (2*m)) - 1) // 3
        v = 0
        while t:
            low = t & -t
            v ^= cols[(low.bit_length() - 1) // 2]
            t ^= low
        return int(not v)

    for derivative in (False, True):
        total = isolated = 0
        for _ in range(128):
            a = [rng.getrandbits(m) for _ in range(side)]
            y = [rng.getrandbits(m) << m for _ in range(side)]
            mat = [sum((layer(x ^ z) ^ (derivative and layer(x ^ z ^ d))) << i
                       for i, x in enumerate(a)) for z in y]
            columns = [sum((row >> i) & 1 for row in mat) for i in range(side)]
            iso = sum(row.bit_count() == 1 and columns[row.bit_length()-1] == 1
                      for row in mat)
            total += sum(row.bit_count() for row in mat)
            isolated += iso
            assert iso <= rank(mat)
            for index in range(1, 4):
                mat[rng.randrange(side)] ^= 1 << rng.randrange(side)
                assert iso - index <= rank(mat)
        assert isolated >= 200
        print("minors derivative", derivative, "ones/isolated", total, isolated)


def check_constants():
    # Finite integer sanity checks. No feasibility claim for tiny N.
    for w in (64, 128, 512, 1024):
        n = 1 << w
        first = (w**3).bit_length() - 1
        charge = sum((128*(w-j+1))*((1 << j) >> 16)
                     for j in range(first, w))
        assert charge * 100 < n
        for j in range(first, w):
            t = 1 << (j-2)
            length = 1 << (j-16)
            h = 128*(w-j+1)
            assert t*(w-j+3)+h+(h//4)*(length-t//8) < 0
    print("dyadic code, union and gate budgets checked")


def residue(x, mod):
    while x.bit_length() >= mod.bit_length():
        x ^= mod << (x.bit_length() - mod.bit_length())
    return x


def binary_irreducibles(degree):
    for p in range(1 << degree, 2 << degree):
        if all(residue(p, q) for q in range(2, 2 << (degree//2))):
            yield p


def polynomial_product(x, y):
    z = 0
    while x:
        if x & 1:
            z ^= y
        x >>= 1
        y <<= 1
    return z


def kara(x, y, width):
    if width in (3, 5):
        diag = [(x >> i) & (y >> i) & 1 for i in range(width)]
        out = sum(bit << (2*i) for i, bit in enumerate(diag))
        for i, j in combinations(range(width), 2):
            q = ((x >> i) ^ (x >> j)) & ((y >> i) ^ (y >> j)) & 1
            out ^= (q ^ diag[i] ^ diag[j]) << (i+j)
        return out, width*(width+1)//2
    if width == 1:
        return x & y, 1
    low = (width + 1)//2
    mask = (1 << low) - 1
    a, b, c, d = x & mask, x >> low, y & mask, y >> low
    lo, w1 = kara(a, c, low)
    hi, w2 = kara(b, d, width-low)
    mixed, w3 = kara(a ^ b, c ^ d, low)
    return lo ^ ((mixed ^ lo ^ hi) << low) ^ (hi << (2*low)), w1+w2+w3


def cube_certificate():
    degree = 14
    mod = next(binary_irreducibles(degree))
    polys = [p for d in range(1, 5) for p in binary_irreducibles(d)]
    polys.append(next(binary_irreducibles(5)))
    assert len(polys) == 9 and sum(p.bit_length()-1 for p in polys) == 27

    def crt(x):
        answer, pos = 0, 0
        for p in polys:
            answer |= residue(x, p) << pos
            pos += p.bit_length()-1
        return answer

    assert rank(crt(1 << i) for i in range(27)) == 27
    for i in range(degree):
        for j in range(degree):
            bill = 0
            for p in polys:
                z, cost = kara(residue(1 << i, p), residue(1 << j, p), p.bit_length()-1)
                bill += cost
                assert residue(z ^ (1 << (i+j)), p) == 0
            assert bill == 59
    square = [residue(1 << (2*i), mod) for i in range(degree)]
    # x -> d*x^2+d^2*x. Every nonzero direction has nullity exactly one.
    for d in range(1, 1 << degree):
        d2 = residue(polynomial_product(d, d), mod)
        assert rank(residue(polynomial_product(x2, d) ^ (d2 << i), mod)
                    for i, x2 in enumerate(square)) == degree-1
    assert 181*180//2 <= (1 << degree)-1 < 182*181//2
    print("m=14 cube: modulus", hex(mod), "CRT", [hex(p) for p in polys],
          "products", bill, "+ 14. All 16383 derivatives checked.", flush=True)


if __name__ == "__main__":
    check_constants()
    audit_quadratics()
    audit_influence(cubic_selector())
    summary_checks()
    rank_witnesses()
    cube_certificate()
    groups()
    all_splits()
