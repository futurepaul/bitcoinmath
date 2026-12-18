"""Finite checks for Seam 44P. Snapshots and reference tables are test data."""
from itertools import combinations, product
from math import isqrt, prod


def check(cond, why):
    if not cond:
        raise AssertionError(why)


def ceildiv(a, b):
    return (a + b - 1) // b


def clog(x):
    return (x - 1).bit_length()


def parity(x):
    return x.bit_count() & 1


def bit(x, i):
    return (x >> i) & 1


def rotate(rows, moves, sign):
    for row, move in zip(rows, moves, strict=True):
        z = sign * move % len(row)
        row[:] = row[-z:] + row[:-z]


def convert(bank, write, rows, modulus, read, sign):
    """Add sign * read(markers of true increments). All other arrays are dirty."""
    def turn(sigma):
        rotate(rows, bank, -sigma)
        write(1)
        rotate(rows, bank, sigma)
        write(-1)

    def mark(eta):
        turn(-1)
        for row in rows:
            row[0] = (row[0] + eta) % modulus
        turn(1)

    read(-sign)
    mark(1)
    read(sign)
    mark(-1)


def test_lift():
    tests = 0
    for m in (2, 3, 4, 5, 6):
        for z, x, sign in product(range(m), range(m), (-1, 1)):
            v = [z, (3 * z + 1) % m]
            rows = [[(j + z * i + 1) % 7 for j in range(m)] for i in range(2)]
            old = (v[:], [a[:] for a in rows])
            t = [6]
            calls = [0]
            delta = (x, (x * x + 1) % m)

            def shift(s):
                calls[0] += 1
                for i in range(2):
                    v[i] = (v[i] + s * delta[i]) % m

            def observe(s):
                t[0] = (t[0] + s * sum((i + 1) * (a + 2) ** 2 * y
                                       for i, row in enumerate(rows)
                                       for a, y in enumerate(row))) % 7

            convert(v, shift, rows, 7, observe, sign)
            check((v, rows) == old and calls == [8], "dirty lift restoration")
            check(t == [(6 + sign * sum((i + 1) * (d + 2) ** 2
                                         for i, d in enumerate(delta))) % 7], "lift")
            tests += 1
    return tests


# Each gate has two forms (previous-product bit mask, primary bit mask, constant).
GATES = [
    ((0, 1, 0), (0, 2, 0)), ((0, 3, 1), (0, 4, 0)),
    ((0, 4, 0), (0, 1, 1)), ((3, 0, 0), (4, 1, 1)),
    ((8, 3, 1), (5, 0, 0)), ((16, 4, 0), (8, 3, 0)),
    ((32, 2, 0), (16, 0, 1)), ((64, 0, 1), (33, 3, 0)),
]


def affine(form, y, x):
    a, b, c = form
    return parity(a & y) ^ parity(b & x) ^ c


def make_batches(gates, j, size):
    rank = []
    for i, (left, right) in enumerate(gates):
        deps = left[0] | right[0]
        check(deps < (1 << i), "topological order")
        rank.append(1 + max((r for t, r in enumerate(rank) if bit(deps, t)),
                            default=0))
    slabs = [(r - 1) // j for r in rank]
    batches = []
    for level in range(max(slabs) + 1):
        items = [i for i, z in enumerate(slabs) if level == z]
        batches.extend(items[a:a + size] for a in range(0, len(items), size))
    tables = []
    for items in batches:
        forms, data = [], []
        for lane, i in enumerate(items):
            start = len(forms)

            def expand(g):
                sides = []
                for a, b, c in gates[g]:
                    now = [t for t in range(g) if bit(a, t) and slabs[t] == slabs[i]]
                    offset = len(forms)
                    forms.append((a ^ sum(1 << t for t in now), b, c))
                    sides.append((offset - start, [expand(t) for t in now]))
                return sides

            tree = expand(i)
            length = len(forms) - start

            def evaluate(node, z):
                ans = 1
                for h, children in node:
                    val = bit(z, h)
                    for child in children:
                        val ^= evaluate(child, z)
                    ans &= val
                return ans

            for z in range(1 << length):
                if evaluate(tree, z):
                    data.append((lane, start, length, z))
        sources = [p for p, group in enumerate(batches)
                   if any(bit(a, t) for a, _, _ in forms for t in group)]
        check(all(p < len(tables) for p in sources), "strict slab descent")
        tables.append((forms, data, sources))
    return rank, batches, tables


def test_slabs():
    rank, batches, tables = make_batches(GATES, 2, 2)
    check(rank == [1, 1, 1, 2, 3, 4, 5, 6], "ranks")
    check(batches == [[0, 1], [2, 3], [4, 5], [6, 7]], "batch partition")
    check(tables[2][2] == [0, 1] and tables[3][2] == [0, 2], "skips")
    # The extra skip straight to site zero is through the form at gate 7.
    r = 6
    m = r + 1
    a = max(len(t[0]) for t in tables)
    b = max(len(t[1]) for t in tables)
    check(a <= 2 * r and b <= 2 * 2**r and b >= 8, "nontrivial rows")
    count = [0] * len(tables)
    seen = set()
    for x in range(8):
        truth = 0
        for i, (left, right) in enumerate(GATES):
            truth |= (affine(left, truth, x) & affine(right, truth, x)) << i
        raw = [[bit(x + t + 1, i) for i in range(2)] for t in range(2)]
        v = [parity(i + x) for i in range(a)]
        q = [[(3 * i + j + x) % m for j in range(2)] for i in range(a)]
        w = [(i + x + 2) % m for i in range(b)]
        marks = [[parity(3 * i + j + x) for j in range(m)] for i in range(b)]

        def snapshot():
            return repr((raw, v, q, w, marks))

        def run(k, target):
            count[k] += 1
            forms, rows, sources = tables[k]
            old = snapshot() if sources else tuple(map(tuple, raw))
            expected = [bit(truth, t) for t in batches[k]]

            def fill(_sign):
                for i, form in enumerate(forms):
                    v[i] ^= affine(form, 0, x)
                for p in sources:
                    for _ in range(2):
                        mask = sum(u << s for u, s in
                                   zip(raw[1 - target], batches[p], strict=True))
                        for i, (deps, _, _) in enumerate(forms):
                            v[i] ^= parity(mask & deps)
                        run(p, 1 - target)

            def mismatch(sign):
                def consume(eta):
                    for j, (_, start, length, z) in enumerate(rows):
                        val = sum(q[start + i][1] * (1 - 2 * bit(z, i))
                                  for i in range(length))
                        w[j] = (w[j] + eta * val) % m

                for j, (_, _, _, z) in enumerate(rows):
                    w[j] = (w[j] + sign * z.bit_count()) % m
                convert(v, fill, q, m, consume, sign)

            def project(_sign):
                for j, (lane, _, _, _) in enumerate(rows):
                    raw[target][lane] ^= marks[j][0]

            if sources:
                convert(w, mismatch, marks, 2, project, 1)
            else:
                # Base case uses no oracle. Evaluate directly from the frontier.
                for lane, start, length, z in rows:
                    raw[target][lane] ^= int(all(
                        affine(forms[start + i], 0, x) == bit(z, i)
                        for i in range(length)))
            for i, y in enumerate(expected):
                raw[target][i] ^= y
            check(old == (snapshot() if sources else tuple(map(tuple, raw))),
                  "every dirty call")
            for i, y in enumerate(expected):
                raw[target][i] ^= y

        old = snapshot()
        before = raw[0][:]
        run(3, 0)
        seen.add(tuple(u ^ y for u, y in zip(before, raw[0], strict=True)))
        run(3, 0)
        check(old == snapshot(), "root inverse")
    check(len(seen) > 1 and count == [16 * (128**2 + 128), 16 * 128**2,
                                      16 * 128, 16], "slab call tree")
    return count, b

# Packed interpolation in GF(16) with modulus X^4 + X + 1.
def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1) ^ (19 if x & 8 else 0)
        y >>= 1
    return z


def inv(x):
    return next(y for y in range(1, 16) if mul(x, y) == 1)


def lagrange(points, x, t):
    a = 1
    for y in points:
        if y != t:
            a = mul(a, mul(x ^ y, inv(t ^ y)))
    return a


def extend(table, x):
    ans = 0
    for u, value in enumerate(table):
        ans ^= mul(lagrange(range(len(table)), x, u), value)
    return ans


def basis_rows(rows):
    span = {0: 0}
    picked = []
    for i, row in enumerate(rows):
        if row not in span:
            high = 1 << len(picked)
            span.update({r ^ row: a | high for r, a in list(span.items())})
            picked.append(i)
    return picked, [span[r] for r in rows]


def minor_parity(rows, cols):
    if not rows:
        return 1
    return sum(bit(rows[0], j) * minor_parity(rows[1:], cols[:i] + cols[i+1:])
               for i, j in enumerate(cols)) % 2


def mm(a, b):
    return [[dot(row, col) for col in zip(*b)] for row in a]


def dot(row, col):
    z = 0
    for x, y in zip(row, col, strict=True):
        z ^= mul(x, y)
    return z


def border_det(matrix):
    # Product of truncated scalar series from the trailing principal submatrices.
    n = len(matrix)
    coeff = [1] + [0] * n
    for i in range(n):
        row = matrix[i][i+1:]
        col = [r[i] for r in matrix[i+1:]]
        rest = [r[i+1:] for r in matrix[i+1:]]
        factor = [1, matrix[i][i]]
        for _ in range(2, n + 1):
            factor.append(dot(row, col))
            col = [dot(r, col) for r in rest]
        coeff = [dot(coeff[:j+1], factor[j::-1]) for j in range(n + 1)]
    return coeff


def test_rank():
    cases = 0
    for rows in product(range(8), repeat=3):
        index, _ = basis_rows(rows)
        rank = len(index)
        pairs = [(a, b) for a in combinations(range(3), rank)
                 for b in combinations(range(3), rank)
                 if minor_parity(tuple(rows[i] for i in a), b)]
        weights = [sum(i + 1 for i in a + b) for a, b in pairs]
        check(weights.count(min(weights)) == 1, "unique minimum minor")
        # degree <=12, evaluated at all sixteen elements
        any_top = False
        for t in range(16):
            powers = [1]
            for _ in range(12):
                powers.append(mul(t, powers[-1]))
            a = [[bit(row, j) for j in range(3)] for row in rows]
            scaled = [[mul(value, powers[i + j + 2]) for j, value in enumerate(row)]
                      for i, row in enumerate(a)]
            co = border_det(mm(scaled, list(zip(*a))))
            want = 0
            for w in weights:
                want ^= powers[w]
            check(co[rank] == want and not any(co[rank+1:]), "bordering rank test")
            any_top |= bool(co[rank])
        check(any_top, "rank detected")
        cases += 1
    return cases


def test_blocks():
    # Each block exposes five bits. Later affine rows have rank <=2 across a cut.
    cuts = [[0] * 5, [3, 28, 31, 3, 28], [99, 669, 99 ^ 669, 99, 669]]
    specs = []
    for rows in cuts:
        ix, decoder = basis_rows(rows)
        check(len(ix) <= 2, "block input rank")
        specs.append(([rows[i] for i in ix] + [0] * (2 - len(ix)), decoder))

    def respond(j, a, request, seed):
        vals = [parity(row & a) for row in specs[j][1]]
        y = 0
        for i, val in enumerate(vals):
            left = bit(seed, i) ^ val ^ bit(y, max(0, i - 1))
            right = 1 ^ bit(y, max(0, i - 2)) ^ bit(seed, (i + 1) % 5)
            y |= (left & right) << i
        return y, sum(parity(y & row) << i for i, row in enumerate(request))

    count = [0, 0, 0]
    results = set()
    for seed in range(32):
        direct = []
        for j in range(3):
            past = sum(word << (5 * i) for i, word in enumerate(direct))
            a = sum(parity(row & past) << i for i, row in enumerate(specs[j][0]))
            check([parity(row & past) for row in cuts[j]] ==
                  [parity(row & a) for row in specs[j][1]], "reconstruction")
            direct.append(respond(j, a, (0, 0), seed)[0])
        banks = [seed & 15, (seed + 3) & 15]

        def run(j, request, target):
            count[j] += 1
            before = banks[:]
            mask = 1 - target
            table = [respond(j, a, request, seed)[1] for a in range(4)]
            if j == 0:
                banks[target] ^= table[0]
            else:
                for z in range(1, 5):
                    banks[mask] = mul(banks[mask], z)
                    for phase in range(2):
                        for i in range(j):
                            req = [(row >> (5 * i)) & 31 for row in specs[j][0]]
                            run(i, req, mask)
                        if phase == 0:
                            term = mul(lagrange(range(1, 5), 0, z),
                                       extend(table, banks[mask]))
                            banks[target] ^= term & 3
                    banks[mask] = mul(banks[mask], inv(z))
            before[target] ^= sum(parity(row & direct[j]) << i
                                  for i, row in enumerate(request))
            check(banks == before, "nested interpolation, projection and inverse")

        old = banks[:]
        run(2, (16, 31), 0)
        results.add(banks[0] ^ old[0])
        run(2, (16, 31), 0)
        check(banks == old, "root restore")
    check(len(results) >= 3 and count == [64 * 72, 64 * 8, 64], "block coverage")
    return count

def windows(starts, limit, cap):
    past = set()
    result = []
    lo = 0
    while lo < len(starts):
        cur = set()
        hi = lo
        while hi < min(len(starts), lo + cap):
            next_set = cur | {starts[hi] + d for d in (-1, 0, 1)}
            if len(next_set & past) > limit:
                break
            cur = next_set
            hi += 1
        check(hi > lo, "a single triple fits")
        result.append((lo, hi, cur, sorted(past & cur)))
        past.update(cur)
        lo = hi
    return result


def test_windows():
    # One tape, two cells per microblock. The state flips a bit of the motion rule.
    b = 2
    micros = 9
    limit = 3

    def step(t, state, val):
        d = 1 if t < 8 else -1
        if t in (3, 12) and val ^ state:
            d = 0
        return val ^ 1, state ^ val ^ (t & 1), d

    def get_cells(j, seed):
        return [bit(seed, (2 * j + t) % 5) if 0 <= j < 5 else 0 for t in range(2)]

    def window_at(i, layout, starts, seed):
        lo, hi, touched, need = layout[i]
        data = {j: get_cells(j, seed) for j in touched}
        if i == 0:
            pos, state = 0, 0
        else:
            prev = window_at(i - 1, layout, starts, seed)
            if prev is None:
                return None
            pos, state = prev[:2]
        for j in need:
            parent = max(t for t in range(i) if j in layout[t][2])
            record = window_at(parent, layout, starts, seed)
            if record is None:
                return None
            data[j] = record[2][j][:]
        for u in range(lo, hi):
            if pos // b != starts[u]:
                return None
            for t in range(u * b, (u + 1) * b):
                j, k = divmod(pos, b)
                check(j in data, "microblock coverage")
                data[j][k], state, delta = step(t, state, data[j][k])
                pos += delta
        return pos, state, data

    trials = 0
    good = set()
    for seed in (0, 3, 5, 19):
        cells = {j: get_cells(j, seed) for j in range(-10, 11)}
        pos, state = 0, 0
        real = []
        for t in range(micros * b):
            if t % b == 0:
                real.append(pos // b)
            j, k = divmod(pos, b)
            cells[j][k], state, delta = step(t, state, cells[j][k])
            pos += delta
        survived = 0
        for changes in product((-1, 0, 1), repeat=micros - 1):
            starts = [0]
            for d in changes:
                starts.append(starts[-1] + d)
            layout = windows(starts, limit, 5)
            ans = window_at(len(layout) - 1, layout, starts, seed)
            trials += 1
            if ans is not None:
                survived += 1
                check(starts == real and ans[:2] == (pos, state), "genuine schedule")
                check(all(cells[j] == row for j, row in ans[2].items()), "last writer")
                good.add(len(layout))
        check(survived == 1, "transcript uniqueness")
    # For the adverse pattern first go right, then retrace the sweep.
    order = list(range(129)) + list(range(127, -1, -1))
    check(len(windows(order, limit, 129)) == 129, "many greedy windows")
    check(len(windows(list(range(257)), limit, 129)) == 2, "one forward sweep")
    check(max(good) >= 3, "nontrivial dependence")
    return trials, sorted(good)


def primes_to(n):
    return [p for p in range(3, n + 1, 2) if all(p % d for d in range(2, isqrt(p) + 1))]


def crt(res, primes):
    m = prod(primes)
    return sum(a * (m // p) * pow(m // p, -1, p)
               for a, p in zip(res, primes, strict=True)) % m


def phi(j, z, p):
    return (-int(z == p - 2), int(z in (0, p - 1)), -int(z == 1))[j]


def test_directional():
    primes = primes_to(14)[:4]
    m = prod(primes)
    u, v = [], []
    for x in range(4):
        u.append(crt([int(bit(x, i) == h) for i in range(2) for h in range(2)], primes))
        v.append(crt([int(bit(x, i) != h) for i in range(2) for h in range(2)], primes))
    scores = {(x, y): u[x] * v[y] % m for x, y in product(range(4), repeat=2)}
    for (x, y), z in scores.items():
        check((x == y) == (z == 0), "directional matching")
        check(all(z % p in (0, 1) for p in primes), "CRT alphabet")
    check(scores[1, 0] != scores[0, 1], "asymmetry")
    slopes = {(a + b) % m for a, b in product(scores.values(), repeat=2)}
    for p in primes:
        for a, z in product(range(3), range(p)):
            value = sum(phi(j, (z + j * a) % p, p) for j in range(3))
            if a or z == 0:
                check(value == int(a == 0), "integer annihilation and normalization")
    shifts = [(j, crt(j, primes)) for j in product(range(3), repeat=4)]
    for slope in slopes:
        for z in (0, 1, 13, m - 1):
            val = sum(prod(phi(h, (z + t * slope) % p, p)
                           for h, p in zip(j, primes, strict=True)) for j, t in shifts)
            if slope or z == 0:
                check(val == int(slope == 0), "full decoder")
    # Entire two-mask readout, with a dirty cyclic correction array.
    cases = 0
    for a, b in product(range(4), repeat=2):
        masks = [31, 73]
        scratch = [41]
        marker = [(j * j + 7) % m for j in range(m)]
        target = [13]
        before = (masks[:], scratch[:], marker[:])
        g = (masks[0] * v[a] + masks[1] * v[b]) % m

        def turn(sign):
            old = marker[:]
            for i, x in enumerate((a, b)):
                rotate([marker], [masks[i] * scratch[0]], -sign)
                scratch[0] = (scratch[0] + v[x]) % m
                rotate([marker], [masks[i] * scratch[0]], sign)
                scratch[0] = (scratch[0] - v[x]) % m
            check(all(marker[(j + sign * g) % m] == y for j, y in enumerate(old)),
                  "bilinear rotation")

        def mark(sign):
            turn(-1)
            marker[0] = (marker[0] + sign) % m
            turn(1)

        def sweep(sign):
            for j, t in shifts:
                for i, x in enumerate((a, b)):
                    masks[i] = (masks[i] + t * u[x]) % m
                for x, y in product(range(4), repeat=2):
                    z = masks[0] * v[x] + masks[1] * v[y]
                    for offset, weight in sparse[j]:
                        target[0] += sign * weight * marker[(z - offset) % m] * (x * y + x)
                for i, x in enumerate((a, b)):
                    masks[i] = (masks[i] - t * u[x]) % m
            target[0] %= m

        if not cases:
            sparse = {j: [(z, prod(phi(h, z % p, p)
                                   for h, p in zip(j, primes, strict=True)))
                           for z in range(m) if all(phi(h, z % p, p)
                                                   for h, p in zip(j, primes, strict=True))]
                      for j, _ in shifts}
        sweep(-1)
        mark(1)
        sweep(1)
        mark(-1)
        check(before == (masks, scratch, marker) and target[0] == (13 + a * b + a) % m,
              "directional readout")
        cases += 1
    return m, len(slopes), cases

def linear_rank(rows):
    basis = {}
    for v in rows:
        while v:
            pivot = v.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = v
                break
            v ^= basis[pivot]
    return len(basis)


def test_cube():
    # Arbitrary shifts of three axes in a cyclic mask group, binary readout.
    # Inconsistent iff adjoining the desired column increases the row rank.
    systems = 0
    for m, k in ((2, 1), (2, 2), (2, 3), (3, 2), (4, 2)):
        for weights in product(range(m), repeat=k * k):
            lhs, rhs = [], []
            for x in range(1 << k):
                for z in range(m):
                    row = 0
                    for j in range(k):
                        val = (z + sum(bit(x, i) * weights[j*k+i] for i in range(k))) % m
                        row |= 1 << (j * m + val)
                    lhs.append(row)
                    rhs.append(row | (int(x == 0) << (k*m)))
            check(linear_rank(rhs) == linear_rank(lhs) + 1, "cube impossibility")
            systems += 1
    # Tightness for all degree-three Boolean truth tables at four points.
    cases = 0
    for truth in range(256):
        for mask in ((0, 0, 0), (1, 2, 3), (14, 8, 9), (12, 4, 7)):
            for x in range(8):
                result = 0
                for z in range(1, 5):
                    y = [bit(x, i) ^ mul(z, mask[i]) for i in range(3)]
                    val = 0
                    for choice in range(8):
                        term = bit(truth, choice)
                        for i in range(3):
                            term = mul(term, y[i] ^ 1 ^ bit(choice, i))
                        val ^= term
                    result ^= mul(lagrange(range(1, 5), 0, z), val)
                check(result == bit(truth, x), "four shifts suffice")
                cases += 1
    return systems, cases


def test_adaptive():
    ell, depth, size = 24, 3, 8
    for base in (0, 17321, 3259183, (1 << ell) - 1):
        def path(a, x):
            pos = (3 * a + 1) % ell
            visited = []
            value = 0
            for t in range(depth):
                visited.append(pos)
                value = 2 * value + bit(x, pos)
                pos = (pos + 5 + 3 * value + 7 * t) % ell
            return visited, value

        edges = set()
        for a in range(size):
            for i in path(a, base)[0]:
                for j in path(a, base ^ (1 << i))[0]:
                    if i != j:
                        edges.add(tuple(sorted((i, j))))
        check(len(edges) <= size * depth**2, "adaptive conflicts")
        unused = set(range(ell))
        free = []
        while unused:
            def neighbors(i):
                return {j for j in unused if tuple(sorted((i, j))) in edges}
            best = min(unused, key=lambda i: (len(neighbors(i)), i))
            free.append(best)
            unused -= neighbors(best) | {best}
        check(len(free) * (ell + 2 * size * depth**2) >= ell**2, "cube dimension")
        for a in range(size):
            root = path(a, base)[1]
            moves = [path(a, base ^ (1 << i))[1] - root for i in free]
            check(sum(x != 0 for x in moves) <= 1, "one effective free variable")
            for y in range(1 << len(free)):
                mask = sum(bit(y, j) << i for j, i in enumerate(free))
                want = root + sum(bit(y, j) * u for j, u in enumerate(moves))
                check(path(a, base ^ mask)[1] == want, "additive restriction")
    return len(edges), len(free)



def test_nesting():
    # All two-level cuts, including singleton and unsplit intervals.
    m = 5
    cases = 0
    best = None
    for types in product(range(3), repeat=2*m - 1):
        parents = [(0, 2*m)]
        accounted = set()
        capacity = 0
        for level in (2, 1):
            children = []
            h = b = 1
            charging = 0
            for lo, hi in parents:
                cuts = [lo] + [x for x in range(lo+1, hi) if types[x-1] == level] + [hi]
                h = max(h, len(cuts) - 1)
                active = False
                for x, y in zip(cuts, cuts[1:]):
                    children.append((x, y))
                    rows = []
                    newly = set()
                    for i in range(x, y):
                        for j in (i-1, i-m):
                            if lo <= j < x:
                                rows.append(1 << j)
                        if lo <= i-m < x:
                            newly.add(i-m)
                    rank = linear_rank(rows)
                    check(len(newly) <= rank and not (newly & accounted), "unit rows")
                    accounted.update(newly)
                    b = max(b, rank)
                    active |= bool(newly)
                charging += int(active)
            check(charging <= 1, "unique central parent")
            capacity += h * b
            parents = children
        if max(y - x for x, y in parents) <= m:
            check(accounted == set(range(m)) and capacity >= m, "nested rank charge")
            best = capacity if best is None else min(best, capacity)
            cases += 1
    check(best is not None and cases > 1000, "nested examples")
    return cases, best


def test_inner_windows():
    # Reblock a thirteen-step local table on cells of widths 3 and 5.
    # The starting head is deliberately offset from the outer grid.
    n, b, c = 13, 3, 5
    origin = 2
    accepted = set()
    trials = 0
    for seed in range(8):
        def initial(j):
            return parity((j + 31) * (seed + 3))

        def step(t, val, state):
            direction = 1 if t < 7 else -1
            if state and val and t % 3 == 1:
                direction = 0
            return val ^ (1 - state), val ^ (t & 1), direction

        pos, state = origin, 0
        actual = {j: initial(j) for j in range(-40, 41)}
        outer, inner = [], []
        for t in range(n):
            if t % b == 0:
                outer.append(pos // b)
            if t % c == 0:
                inner.append((pos - origin) // c)
            actual[pos], state, delta = step(t, actual[pos], state)
            pos += delta
        for corrupted in range(len(outer) + 1):
            proposed = outer[:]
            if corrupted < len(outer):
                proposed[corrupted] += 1
            covered = {k+d for k in proposed for d in (-1, 0, 1)}
            good = 0
            for diffs in product((-1, 0, 1), repeat=len(inner)-1):
                trials += 1
                starts = [0]
                for delta in diffs:
                    starts.append(starts[-1] + delta)
                records = []
                h, st = origin, 0

                def read(j):
                    for rec in reversed(records):
                        if j in rec:
                            return rec[j]
                    return initial(j) if j // b in covered else 0

                valid = True
                for u, s in enumerate(starts):
                    if (h-origin) // c != s:
                        valid = False
                        break
                    data = {j: read(j) for j in range(origin + (s-1)*c, origin + (s+2)*c)}
                    for t in range(u*c, min(n, (u+1)*c)):
                        if t % b == 0 and h // b != proposed[t//b]:
                            valid = False
                            break
                        data[h], st, delta = step(t, data[h], st)
                        h += delta
                    if not valid:
                        break
                    records.append(data)
                if valid:
                    good += 1
                    accepted.add(tuple(starts))
                    check(starts == inner and (h, st) == (pos, state), "inner control")
                    check(all(read(j) == actual[j] for k in covered
                              for j in range(k*b, (k+1)*b)), "outer block extraction")
            check(good == int(corrupted == len(outer)), "outer check inside reblocking")
    check(len(accepted) >= 2, "multiple inner trajectories")
    return trials, len(accepted)


def test_parameters():
    # L=log s, q=log log log s; work with factors of sqrt(s) for huge L.
    # At D=sqrt(s L), grouping j=q-3 levels costs at most sqrt(s L)/j
    # in the square-root term. The first finite q used here is already >=6.
    qs = []
    for q in (6, 7, 8, 9, 10, 12):
        log_l = 1 << q
        l = 1 << log_l
        j = q - 3
        r = 2 * ((1 << j) - 1)
        m = r + 1
        cost = 1 + r + 2*r*clog(m) + (m + clog(m)) * (1 << r)
        check(cost * j**2 <= l, "depth gain")
        check(r <= log_l // 4 and l % isqrt(l) == 0, "exact nested logs")
        qs.append((q, j, clog(cost)))
    # Test finite small slabs and uneven batch numbers with a large skip.
    for d in (4, 8, 23, 64, 257):
        for j in (1, 2, 3):
            s = 1000 * d
            r = 2 * ((1 << j) - 1)
            m = r + 1
            c = 1 + r + 2*r*clog(m) + (m + clog(m)) * (1 << r)
            lanes = 1 + isqrt((s - 1) // c)
            check((lanes - 1)**2 * c < s <= lanes**2 * c, "ceil site capacity")
            levels = ceildiv(d, j)
            nums = [s // levels] * levels
            nums[0] += s - sum(nums)
            groups = [ceildiv(v, lanes) for v in nums]
            check(sum(groups) * lanes <= s + levels * lanes, "batch count")
            check(sum(map(clog, groups)) <= sum(groups), "stack")
    for t in (2**20, 2**40, 2**80):
        for j in range(1, t.bit_length()):
            b = 1 << j
            for a in range(1, 9):
                budget = b * 2**a + ceildiv(t, b*a) * j
                check(4 * budget**2 >= t * clog(t), "blocking charge")
    # A finite simultaneous separation regime, with n^3/log^2 n large gates.
    n = 1 << 32
    l = clog(n + 2)
    block = n*n // l
    count = n // l
    check(n**3 // (2*l*l) < block * count <= n**3 // (l*l), "rank hierarchy size")
    check(count*l <= n < (count+1)*l and block * clog(block) <= 2*n*n, "inner and outer CM")
    check(isqrt(n*n*l) > 5*n and n*n // l < n*n, "non-vacuous baseline gap")
    return qs


def test_selection():
    # GF(16): exact fourth moment on four distinct evaluation points.
    total = 0
    counts = [0] * 16
    for co in product(range(16), repeat=4):
        mask = 0
        for x in range(4):
            z = 0
            for y in co:
                z = mul(z, x) ^ y
            mask |= (z & 1) << x
        counts[mask] += 1
        total += (4 - 2 * (mask ^ 9).bit_count()) ** 4
    check(counts == [4096] * 16 and total == 40 * 65536, "fourth moment")
    # c=1, epsilon=1/8, k=16, 2k epsilon=4>3, n=512.
    check(32**32 * 2**(3*512) < 2**(4*512), "union bound")
    return sum(counts)


def main():
    print("parallel conversions", test_lift())
    calls, rows = test_slabs()
    print("slab calls", calls, "total", sum(calls), "peak true rows", rows)
    print("rank matrices", test_rank(), "packed calls", test_blocks())
    print("two-level layouts, least charge", test_nesting())
    print("inner strings and true trajectories", test_inner_windows())
    print("motion strings, surviving window counts", test_windows())
    print("directed modulus, slopes, full sweeps", test_directional())
    print("impossible systems, sharp interpolations", test_cube())
    print("adaptive sample edges and free bits", test_adaptive())
    print("parameters (q, grouping, ceil-log lane bits)", test_parameters())
    print("four-wise polynomial seeds", test_selection())
    print("Seam 44P checks passed")


if __name__ == "__main__":
    main()
