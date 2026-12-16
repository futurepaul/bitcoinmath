"""Finite checks for Seam 19A, using only the Python standard library."""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random
import os
import resource


def parity(x):
    return x.bit_count() & 1


def mask(n):
    return (1 << n) - 1


def span(rows):
    out = [0]
    for x in rows:
        out += [x ^ y for y in out]
    return out


def pivots(rows):
    echelon = {}
    for row in rows:
        while row:
            i = row.bit_length() - 1
            if i not in echelon:
                echelon[i] = row
                break
            row ^= echelon[i]
    return echelon


def rank(rows):
    return len(pivots(rows))


def subspaces(n, d):
    for lead in combinations(range(n), d):
        holes = [(j, i) for j, p in enumerate(lead)
                 for i in range(p) if i not in lead]
        for pattern in range(1 << len(holes)):
            basis = [1 << p for p in lead]
            for k, (j, i) in enumerate(holes):
                if pattern >> k & 1:
                    basis[j] ^= 1 << i
            yield basis


def gaussian_binomial(n, d):
    num = den = 1
    for j in range(d):
        num *= (1 << n) - (1 << j)
        den *= (1 << d) - (1 << j)
    return num // den


def truth_bits(f, n):
    return sum(f(x) << x for x in range(1 << n))


def coordinates(n):
    return [truth_bits(lambda x: x >> i & 1, n) for i in range(n)]


def anf(t, n):
    for i in range(n):
        for j in range(1 << n):
            if j >> i & 1:
                t ^= ((t >> (j ^ (1 << i))) & 1) << j
    return t


def degree(t, n):
    return max((a.bit_count() for a in range(1 << n) if t >> a & 1), default=-1)


def lead_system(n):
    order = sorted(range(1 << n), key=lambda i: (i.bit_count(), i))
    index = {u: i for i, u in enumerate(order)}

    def encode(t):
        a = anf(t, n)
        return sum(1 << index[u] for u in order if a >> u & 1)

    def decode(a):
        return anf(sum(1 << u for u in order if a >> index[u] & 1), n)

    def basis(tables):
        return {order[i]: decode(a) for i, a in
                pivots(encode(t) for t in tables).items()}

    return basis


def xor_selected(vec, m):
    out = 0
    while m:
        bit = m & -m
        out ^= vec[bit.bit_length() - 1]
        m ^= bit
    return out


def random_word(rng, n, s):
    bits = [mask(1 << n)] + coordinates(n)
    for _ in range(s):
        a, b = (xor_selected(bits, rng.getrandbits(len(bits))) for _ in range(2))
        bits.append(a & b)
    return xor_selected(bits, rng.getrandbits(len(bits))) ^ bits[-1]


def difference(t, d, n):
    return t ^ truth_bits(lambda x: t >> (x ^ d) & 1, n)


def cosets(n, basis):
    remaining = set(range(1 << n))
    points = span(basis)
    while remaining:
        x = min(remaining)
        block = [x ^ v for v in points]
        remaining.difference_update(block)
        yield block


def distance(t, d, affine):
    """Least changed word bits for a derivative zero, or affine."""
    best = 1 << d
    for v in range(1, 1 << d):
        dt = difference(t, v, d)
        for target in affine[v]:
            best = min(best, (dt ^ target).bit_count() // 2)
        if not best:
            break
    return best


def affine_targets(n):
    return {v: [truth_bits(lambda x: parity(a & x) ^ b, n)
                for a in range(1 << n) if not parity(a & v) for b in (0, 1)]
            for v in range(1, 1 << n)}


def check_periods(rng):
    n = 6
    # Pick a high-degree table for the edit test. The seed is diagnostic.
    trials = [random_word(rng, n, 18) for _ in range(80)]
    t = max(trials, key=lambda f: (degree(anf(f, n), n),
                                   min(difference(f, v, n).bit_count()
                                       for v in range(1, 1 << n))))
    stats = []
    total = 0
    for d in range(1, n + 1):
        affine = affine_targets(d)
        trivial = {v: [0] for v in affine}
        count = 0
        w = 1 << (n - d)
        minima = [w, w, w]
        cache = {}
        for basis in subspaces(n, d):
            count += 1
            q = a = one = 0
            for block in cosets(n, basis):
                table = sum((t >> x & 1) << i for i, x in enumerate(block))
                if table not in cache:
                    h = distance(table, d, trivial)
                    ha = distance(table, d, affine)
                    assert 0 <= ha <= h
                    cache[table] = h, ha
                h, ha = cache[table]
                q += int(h > 0)
                a += int(ha > 0)
                one |= int(h == 1)
                total += 1
            minima = [min(u, z) for u, z in zip(minima, (q, q - one, a))]
        assert count == gaussian_binomial(n, d)
        stats.append((d, count, w, *minima))
    print("periods 6-bit word", hex(t), "fibers", total)
    print("d, directions, cosets, min full, min after one edit, min no affine derivative")
    print(stats)
    # On 3 bits compare both pairwise edit formulas to brute force.
    d = 3
    targets = affine_targets(d)
    for test in (targets, {v: [0] for v in targets}):
        good = [f for f in range(256)
                if any(difference(f, v, d) in test[v] for v in test)]
        for t in range(256):
            assert distance(t, d, test) == min((t ^ h).bit_count() for h in good)
    print("distance exhaustive", 512)


def wedge(a, b, n):
    return sum((parity((a >> i & 1) * (b >> j & 1) ^
                       (a >> j & 1) * (b >> i & 1))) << k
               for k, (i, j) in enumerate(combinations(range(n), 2)))


def check_pivots(rng):
    n = 4
    pairs = Counter(wedge(a, b, n) for a in range(16) for b in range(16))
    assert pairs[0] == 46
    assert set(pairs.values()) == {46, 6}
    print("wedge counts", sorted(Counter(pairs.values()).items()))
    n = 7
    x = coordinates(n)
    ones = mask(1 << n)
    base = [ones] + x
    basis = lead_system(n)
    verified = 0
    low = 0
    for _ in range(36):
        def draw():
            return xor_selected(base, rng.getrandbits(len(base)))

        seed = [draw() & draw() for _ in range(19)]
        q = {m: row for m, row in basis(seed).items() if m.bit_count() == 2}
        space = seed + [xor_selected(seed, rng.getrandbits(len(seed))) &
                        xor_selected(seed, rng.getrandbits(len(seed))) for _ in range(9)]
        u = basis(space)
        size = rank(space)
        deficient = [p for p in q if sum(not (p & v) and (p | v) not in u
                                         for v in q) >= 4]
        if len(deficient) >= 4:
            rows = [q[m] for m in deficient[:4]]
            offset = xor_selected(seed, rng.getrandbits(len(seed)))
            coset_low = 0
            for l in span(rows):
                def lift(a):
                    return rank(space + [a & b for b in seed]) - size

                if l:
                    assert lift(l) >= 4
                coset_low += lift(l ^ offset) < 2
                verified += 1
            assert coset_low <= 1
            low += coset_low
        selector = draw() & draw()
        if not selector:
            continue
        lead = next(iter(basis([selector])))
        distinct = {p | v | lead for p in q for v in q
                    if not p & v and not (p | v) & lead}
        assert rank(a & b & selector for a in seed for b in seed) >= len(distinct)
        for p, v in combinations(q, 2):
            if not p & v:
                assert next(iter(basis([q[p] & q[v]]))) == p | v
    assert verified > 0
    print("pivot rank tests", verified, "low in sampled cosets", low)


def check_triples(rng):
    # Two restrictions, with all 2^h masks on a small shared list.
    n = 3
    h = 5
    left = [255] + [rng.getrandbits(8) for _ in range(h - 1)]
    right = [255] + [rng.getrandbits(8) for _ in range(h - 1)]
    joint = list(zip(span(left), span(right)))
    hist = Counter((a & b & c) ^ (x & y & z)
                   for a, x in joint for b, y in joint for c, z in joint)
    denominator = len(joint) ** 3
    dual = []
    for xi in range(1 << (1 << n)):
        weight = 0
        for a, x in joint:
            rows = [sum(parity(xi & ((a & b & c) ^ (x & y & z))) << j
                        for j, (c, z) in enumerate(zip(left, right)))
                    for b, y in zip(left, right)]
            weight += 1 << (2 * h - rank(rows))
        assert weight == sum(count * (-1) ** parity(xi & key)
                             for key, count in hist.items())
        dual.append(weight)
    conv = Counter()
    for x, a in hist.items():
        for y, b in hist.items():
            conv[x ^ y] += a * b
    for z in range(256):
        assert 256 * conv[z] == sum(w * w * (-1) ** parity(z & xi)
                                    for xi, w in enumerate(dual))
    print("triple Fourier", len(dual), "masks", len(joint), "samples", denominator)


def check_history(rng):
    n = 8
    c = [rng.getrandbits(i) for i in range(n // 2) for _ in range(2)]
    check = [rng.getrandbits(n + n // 2) for _ in range(8)]

    def evaluate(x):
        y = p = 0
        for j in range(n // 2):
            a, b = ((x >> (2 * j + t) & 1) ^ parity(c[2 * j + t] & p)
                    for t in range(2))
            y |= (a + 2 * b) << (2 * j)
            p |= (a & b) << j
        yp = y | (p << n)
        h = sum(parity(yp & check[j]) << j for j in range(8))
        z = sum(((h >> (2 * j) & 3) == 3) << j for j in range(4))
        return y, p, h, z

    values = [evaluate(x) for x in range(1 << n)]
    assert len({y for y, *_ in values}) == 1 << n
    tested = 0
    peak = 0
    for v in range(1, 1 << n):
        freq = Counter()
        atoms = Counter()
        for x in range(1 << n):
            u, q, a, z = (s ^ t for s, t in zip(values[x], values[x ^ v]))
            assert u == v ^ sum(parity(c[j] & q) << j for j in range(n))
            assert a == sum(parity(row & (u | q << n)) << j
                            for j, row in enumerate(check))
            freq[u, q] += 1
            atoms[q, z] += 1
        for (u, q), times in freq.items():
            active = sum((u >> (2 * j) & 3) != 0 for j in range(4))
            assert times == 1 << (n - active)
            tested += 1
        peak = max(peak, max(atoms.values()))
    print("triangular shift patterns", tested, "peak joint atom out of 256", peak)
    # Direct-sum top tensor test on every small column set.
    successes = 0
    for k in range(1, 5):
        for columns in combinations(range(1, 8), k):
            for a in columns:
                clauses = [[f for f in range(8) if parity(f & a) and not parity(f & b)]
                           for b in columns if b != a]
                clauses.append([f for f in range(8) if parity(f & a)])
                masks = [row[0] for row in clauses]
                assert sum(all(parity(f & b) for f in masks) for b in columns) == 1
                successes += 1
    print("top tensor contractions", successes)



def restrict_form(a, pin, value):
    """Set the highest variable in a nonconstant affine equation."""
    pivot = pin.bit_length() - 1
    assert pivot >= 1
    if a >> pivot & 1:
        a ^= pin ^ value
    return (a & mask(pivot)) | ((a >> (pivot + 1)) << pivot)


def affine_product(a, b):
    if a < 2:
        return a * b
    if b < 2:
        return b * a
    if a >> 1 == b >> 1:
        return a if a == b else 0
    raise AssertionError("gate did not linearize")


def gauss(n, lin, terms):
    # Polynomial encoded by (i,j), with index 0 representing constant one.
    polynomial = set()

    def toggle(i, j):
        polynomial.symmetric_difference_update({(0, j) if i == j else
                                                (min(i, j), max(i, j))})

    def add(a, b):
        for i in range(n + 1):
            if a >> i & 1:
                for j in range(n + 1):
                    if b >> j & 1:
                        toggle(i, j)

    add(1, lin)
    for pair in terms:
        add(*pair)
    used = 0
    while any(i for i, _ in polynomial):
        a, b = min(edge for edge in polynomial if edge[0])
        polynomial.remove((a, b))
        u = v = 0
        for i, j in tuple(polynomial):
            if a in (i, j):
                u ^= 1 << (i ^ j ^ a)
                polynomial.remove((i, j))
            elif b in (i, j):
                v ^= 1 << (i ^ j ^ b)
                polynomial.remove((i, j))
        add(u, v)
        used += 1
    if any(j for _, j in polynomial):
        return 0
    return (-1 if (0, 0) in polynomial else 1) * (1 << (n - used))


def solve(n, gates, terminal, output, paired):
    """Input t is fixed to zero for the single, compared to one for the pair."""
    init = [1, 0] + [2 << i for i in range(n)]
    other = init.copy()
    other[1] = int(paired)
    leaves = 0

    def recurse(k, live, left, right):
        nonlocal leaves
        assert all(a ^ b < 2 for a, b in zip(left, right))
        if k == len(gates):
            leaves += 1
            local = [left, right] if paired else [left]
            affine = 0
            terms = []
            for row in local:
                affine ^= xor_selected(row, output)
                terms += [(xor_selected(row, a), xor_selected(row, b))
                          for a, b in terminal]
            return gauss(live, affine, terms)
        x, y = gates[k]
        a, b = xor_selected(left, x), xor_selected(left, y)
        u, v = xor_selected(right, x), xor_selected(right, y)
        alpha, beta = a ^ u, b ^ v
        if alpha or beta:
            pin = (beta * a) ^ (alpha * b)
        else:
            pin = a if a >= 2 and b >= 2 and a >> 1 != b >> 1 else 0
        result = 0
        for bit in (0, 1) if pin >= 2 else (0,):
            def sub(f):
                return restrict_form(f, pin, bit) if pin >= 2 else f

            ll = [sub(t) for t in left] + [affine_product(sub(a), sub(b))]
            rr = [sub(t) for t in right] + [affine_product(sub(u), sub(v))]
            result += recurse(k + 1, live - int(pin >= 2), ll, rr)
        return result

    ans = recurse(0, n, init, other)
    assert leaves <= 1 << min(n, len(gates))
    return ans, leaves


def check_solver(rng):
    n = 8
    for _ in range(60):
        lin = rng.getrandbits(n + 1)
        terms = [(rng.getrandbits(n + 1), rng.getrandbits(n + 1)) for _ in range(12)]
        total = 0
        for z in range(1 << n):
            row = (z << 1) | 1
            total += (-1) ** (parity(lin & row) +
                              sum(parity(a & row) * parity(b & row) for a, b in terms))
        assert gauss(n, lin, terms) == total
    solved = 0
    for s in (4, 8, 12, 16, 24):
        bills = [0, 0]
        for _ in range(12):
            h = s - 2
            gates = [tuple(rng.getrandbits(n + 2 + i) for _ in range(2))
                     for i in range(h)]
            terminal = [tuple(rng.getrandbits(n + 2 + h) for _ in range(2))
                        for _ in range(2)]
            output = rng.getrandbits(n + 2 + h)

            def evaluation(z, t):
                row = 1 | t << 1 | z << 2
                for i, (a, b) in enumerate(gates):
                    row |= (parity(a & row) & parity(b & row)) << (n + 2 + i)
                return parity(output & row) ^ (sum(parity(a & row) & parity(b & row)
                                                   for a, b in terminal) & 1)

            values = [(evaluation(z, 0), evaluation(z, 1)) for z in range(1 << n)]
            for paired in (0, 1):
                target = sum((-1) ** (a ^ (paired * b)) for a, b in values)
                got, leaves = solve(n, gates, terminal, output, bool(paired))
                assert target == got
                bills[paired] += leaves
                solved += 1
        print("products", s, "total leaves in 12 draws single/paired", bills)
    print("exact DAG counts", solved, "Gauss controls", 60)


def greedy_vector(m):
    """Finite conditional expectation by explicit enumeration of all triples."""
    h = 1 << m
    pairs = [(z, d) for z in range(1, h) for d in range(1, h)]
    current = [0] * len(pairs)
    table = [0] * h
    updates = {}
    for a in range(h):
        for b in range(h):
            polar = [(a * parity(b & d)) ^ (b * parity(a & d)) for d in range(h)]
            for c in range(h):
                effect = tuple(polar[d] * parity(c & z) for z, d in pairs)
                updates.setdefault(effect, (a, b, c))
    ledger = []
    for _ in range((3 * m + 1) // 2):
        old = current.count(0)
        choice = min(updates, key=lambda ds: sum(d == u for d, u in zip(current, ds)))
        a, b, c = updates[choice]
        current = [d ^ u for d, u in zip(current, choice)]
        new = current.count(0)
        assert 8 * h * new <= 5 * h * old + 6 * len(pairs)
        table = [y ^ (c * parity(a & x) * parity(b & x)) for x, y in enumerate(table)]
        ledger.append(new)
    direct = 0
    for z, d in pairs:
        direct += all(parity(z & (table[x] ^ table[x ^ d] ^ table[0] ^ table[d])) == 0
                      for x in range(h))
    assert direct == ledger[-1]
    return table, ledger


def agreement(m, table):
    best = []
    h = 1 << m
    for columns in product(range(h), repeat=m):
        offset = [0] * h
        for i, p in enumerate(span(columns)):
            offset[p ^ table[i]] |= 1 << i
        group = max(offset, key=int.bit_count)
        if not best or group.bit_count() > best[0].bit_count():
            best = [group, columns, offset.index(group)]
    group, columns, v = best
    for delta in range(h):
        translated = [table[x] ^ table[x ^ delta] for x in range(h)]
        assert span([translated[1 << i] ^ translated[0] for i in range(m)]) == [
            y ^ translated[0] for y in translated]
        predicted = span(columns)
        assert all(table[x ^ delta] == predicted[x] ^ v ^ translated[x]
                   for x in range(h) if group >> x & 1)
    return group


def check_grouping():
    for m in (3, 4):
        table, ledger = greedy_vector(m)
        group = agreement(m, table)
        h = 1 << m
        size = group.bit_count()
        assert h * (size - 1) ** 2 <= (h - 1) * (ledger[-1] + h - 1)
        if m == 3:
            translates = [sum(1 << (x ^ d) for x in range(h) if group >> x & 1)
                          for d in range(h)]
            for s in range(1, 1 << h):
                assert sum((s & t).bit_count() for t in translates) == s.bit_count() * size
        print("vector", m, "D trajectory", ledger, "alpha", size, "agreement", hex(group))
    for m in range(1, 12):
        r = (m + 1).bit_length() - 1
        h = (1 << r) - 1
        syndrome = span([i + 1 if i < h else 0 for i in range(m)])
        groups = Counter()
        for x, syn in enumerate(syndrome):
            center = x ^ (1 << (syn - 1) if syn else 0)
            assert not syndrome[center]
            groups[center] += 1
        assert len(groups) == 1 << (m - r)
        assert set(groups.values()) == {1 << r}
    print("covering code rows", sum(1 << m for m in range(1, 12)))


def main():
    assert os.sched_getaffinity(0) == {6}
    assert os.nice(0) >= 10
    limit = resource.getrlimit(resource.RLIMIT_AS)[0]
    assert 0 < limit <= 1 << 30
    rng = Random(190601)
    check_periods(rng)
    check_pivots(rng)
    check_triples(rng)
    check_history(rng)
    check_solver(rng)
    check_grouping()
    stats = resource.getrusage(resource.RUSAGE_SELF)
    print("PASS core 6, address cap", limit, "peak RSS KiB", stats.ru_maxrss,
          "user seconds", round(stats.ru_utime, 3))


if __name__ == "__main__":
    main()
