"""Exact finite checks for Seam 43P. Reference snapshots are outside the space model."""

from itertools import product
from math import comb, isqrt, prod


def check(condition, *why):
    if not condition:
        raise AssertionError(why)


def ceildiv(a, b):
    return (a + b - 1) // b


def clog(n):
    check(n >= 1, n)
    return (n - 1).bit_length()


def crt(residues, primes):
    m = prod(primes)
    return sum(v * (m // p) * pow(m // p, -1, p)
               for v, p in zip(residues, primes, strict=True)) % m


def dot(first, second):
    return sum(x * y for x, y in zip(first, second, strict=True))


def add(target, word, scale, m):
    for i, x in enumerate(word):
        target[i] = (target[i] + scale * x) % m


def rotate(row, shift):
    shift %= len(row)
    row[:] = row[-shift:] + row[:-shift]


def dimension(ell, q):
    term, total = 1, 0
    for j in range(1, min(ell + 1, q)):
        term = (term * (2 * (ell - j + 1))) // j
        total += term
    return total


def vectors(ell, primes, powers):
    check(prod(powers) > ell)
    for p, q in zip(primes, powers, strict=True):
        while q % p == 0:
            q //= p
        check(q == 1, "prime power")
    coords = [(s, a) for s in range(1, 1 << ell) if s.bit_count() < max(powers)
              for a in range(1 << ell) if a & s == a]
    check(len(coords) == dimension(ell, max(powers)))
    c = [crt([(-1) ** (i + 1) * (i < q) for q in powers], primes)
         for i in range(ell + 1)]
    u = [[c[s.bit_count()] * (x & s == a) for s, a in coords]
         for x in range(1 << ell)]
    v = [[int(y & s == s ^ a) for s, a in coords] for y in range(1 << ell)]
    for x, y in product(range(1 << ell), repeat=2):
        score = dot(u[x], v[y]) % prod(primes)
        check((score == 0) == (x == y))
        for p, q in zip(primes, powers, strict=True):
            check(score % p == int((x ^ y).bit_count() % q != 0))
    return u, v


def terms_for(primes):
    m = prod(primes)

    def phi(z, p, j):
        z %= p
        return (-int(z == p - 2), int(z in (0, p - 1)), -int(z == 1))[j]

    terms = []
    for j in product(range(3), repeat=len(primes)):
        row = [prod(phi(z, p, i) for p, i in zip(primes, j, strict=True))
               for z in range(m)]
        terms.append((crt(j, primes), row))
    for slope, _ in terms:
        f = [sum(row[(z + slope * b) % m] for b, row in terms) for z in range(m)]
        if slope == 0:
            check(f[0] == 1)
            if m == 5:
                check(f[2] == 0, "missing correction must fail")
        else:
            check(not any(f), "integer cancellation", slope, primes)
    return terms


def tree(ell, primes, powers, h, wanted, seed):
    """Re-enter the same four banks and one marker with no clean residue assumed."""
    u, v = vectors(ell, primes, powers)
    m, labels, d = prod(primes), 1 << ell, len(u[0])
    length = 1
    while m ** length < labels:
        length += 1
    check(1 < length <= d)
    digits = [[(x // m ** j) % m for j in range(length)] + [0] * (d - length)
              for x in range(labels)]
    terms = terms_for(primes)
    cells = 4 * d + m
    width = 1 + clog(cells * m)
    mod = 1 << width
    cutoff = mod // m * m
    raw = [mod - 1] + [(seed * 73 + 31 * i * i + 11 * i) % mod
                       for i in range(1, cells)]
    delta = next(i for i in range(mod) if all((x + i) % mod < cutoff for x in raw))
    check(delta != 0, "exercise forbidden code")
    shifted = [(x + delta) % mod for x in raw]
    frozen = [x // m for x in shifted]
    residues = [x % m for x in shifted]
    banks = [residues[i * d:(i + 1) * d] for i in range(4)]
    marker = residues[4 * d:]
    counts = [0] * (h + 1)
    change = 0

    def table(node, x, y):
        return (3 * x + 7 * y + x * y + node + seed + change * (node == 1)) % labels

    def value(node):
        if node >= 1 << h:
            return (node * seed + 3 * node + node // 3 + 1) % labels
        return table(node, value(node * 2), value(node * 2 + 1))

    change = (wanted - value(1)) % labels
    check(value(1) == wanted)

    def snapshot():
        return [a for bank in banks for a in bank] + marker

    def update(node, dest, scalar, encoding):
        level = node.bit_length() - 1
        counts[level] += 1
        if level == h:
            add(banks[dest], encoding[value(node)], scalar, m)
            return
        left, right, tmp = (i for i in range(4) if i != dest)
        before = snapshot()

        def spin(sign):
            for branch, ix in enumerate((left, right)):
                child = 2 * node + branch
                rotate(marker, -sign * dot(banks[ix], banks[tmp]))
                update(child, tmp, 1, v)
                rotate(marker, sign * dot(banks[ix], banks[tmp]))
                update(child, tmp, -1, v)

        def mark(sign):
            spin(-1)
            marker[0] = (marker[0] + sign) % m
            spin(1)

        def sweep(sign):
            for shift, phi in terms:
                update(2 * node, left, shift, u)
                update(2 * node + 1, right, shift, u)
                a = [dot(banks[left], row) % m for row in v]
                b = [dot(banks[right], row) % m for row in v]
                weights = [sum(marker[i] * phi[(z - i) % m] for i in range(m))
                           for z in range(m)]
                for x, y in product(range(labels), repeat=2):
                    w = sign * scalar * weights[(a[x] + b[y]) % m]
                    if w % m:
                        add(banks[dest], encoding[table(node, x, y)], w, m)
                update(2 * node, left, -shift, u)
                update(2 * node + 1, right, -shift, u)

        sweep(-1)
        mark(1)
        sweep(1)
        mark(-1)
        expected = before[dest * d:(dest + 1) * d]
        add(expected, encoding[value(node)], scalar, m)
        before[dest * d:(dest + 1) * d] = expected
        check(snapshot() == before, "translation/borrowed banks", node, scalar)

    old = banks[3][:length]
    update(1, 3, 1, digits)
    got = [(banks[3][i] - old[i]) % m for i in range(length)]
    check(got == digits[wanted][:length])
    check(sum(x * m ** j for j, x in enumerate(got)) == wanted, "full root")
    if wanted >= m:
        check(got[0] != wanted and any(got[1:]))
    update(1, 3, -1, digits)
    check(snapshot() == residues, "all residues restored")
    restored = [(q * m + r - delta) % mod for q, r in zip(frozen, snapshot(), strict=True)]
    check(restored == raw, "physical words including quotients")
    check(counts == [2 * (8 * len(terms) + 16) ** j for j in range(h + 1)])
    return sum(counts)


def rank_mod(matrix, p):
    a = [row[:] for row in matrix]
    rank = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(rank, len(a)) if a[i][j] % p), None)
        if pivot is None:
            continue
        a[pivot], a[rank] = a[rank], a[pivot]
        scale = pow(a[rank][j], -1, p)
        a[rank] = [z * scale % p for z in a[rank]]
        for i in range(rank + 1, len(a)):
            mult = a[i][j]
            a[i] = [(x - mult * y) % p for x, y in zip(a[i], a[rank], strict=True)]
        rank += 1
    return rank


def symmetric_scores():
    # All binary functions of distance with f(0)=0 in this cube.
    ell, k, count = 5, 2, 0
    cube = range(1 << ell)
    for p in (3, 5, 7):
        for tail in product(range(2), repeat=ell):
            f = (0,) + tail
            matrix = [[f[(x ^ y).bit_count()] for y in cube] for x in cube]
            vals = [sum(matrix[0][z] * (-1) ** ((z & mask).bit_count())
                        for z in cube) % p for mask in cube]
            rank = rank_mod(matrix, p)
            check(rank == sum(v != 0 for v in vals))
            for j in range(ell + 1):
                check(len({vals[m] for m in cube if m.bit_count() == j}) == 1)
            if rank < comb(ell, k):
                check(all(not vals[x] for x in cube if k <= x.bit_count() <= ell - k))
                # Weight zero and one terms, their complements folded into them.
                coef0 = (vals[0] + vals[-1]) % p
                coef1 = (vals[1] + vals[-2]) % p
                for z in range(0, ell + 1, 2):
                    check((coef0 + (ell - 2 * z) * coef1 - (1 << ell) * f[z]) % p == 0)
            count += 1
    return count


def recover_masks():
    t, width = 3, 3
    ell = t + 1 + width
    # Formula (5) tested separately. Here we query only the modulo-three scores.
    seen = set()
    for payload in range(1 << (width * t)):
        rows = [(1 << j) | (((payload >> (j * width)) % (1 << width)) << (t + 1))
                for j in range(t)]

        def g(y):
            return sum((x ^ y).bit_count() ** 2 for x in rows) % 3

        def mixed(i, k):
            return g((1 << i) | (1 << k)) - g(1 << i) - g(1 << k) + g(0)

        signature = tuple((mixed(j, k) - mixed(t, k)) % 3
                          for j in range(t) for k in range(t + 1, ell))
        check(all(x in (1, 2) for x in signature))
        decoded = sum((x == 1) << i for i, x in enumerate(signature))
        check(decoded == payload and signature not in seen)
        seen.add(signature)
    return len(seen)


def gf_mul(x, y, polynomial):
    """Binary polynomial basis. The leading bit of polynomial is included."""
    high = 1 << (polynomial.bit_length() - 1)
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & high:
            x ^= polynomial
    return z


def wide_batch(bits, seed):
    """One dirty batch with signed sums, split source chunks and two residue conversions."""
    primes = (3, 5)
    m = prod(primes)
    weights = ((1, -1, 1), (-1, -1, 1))
    lanes, chunk = len(weights), 2
    lengths = [clog(p) for p in primes]
    ell = sum(lengths)
    check(ell == 5)
    true = [dot(row, bits) for row in weights]
    check(all(-4 < x < 4 for x in true))
    check((1 ^ 1) - 1 != 1 and ((1 ^ 1) - 1) % 3 != 1)
    source = [(seed + j) % 2 for j in range(len(bits))]
    bit_marks = [[(seed + i * 7 + j * 4) % m for j in range(2)] for i in range(chunk)]
    # One residue in Z/15 represents the full product of two fields.
    sums = [(seed * 5 + i * 11 + 2) % m for i in range(lanes)]
    marks = [[[(seed + i * 13 + j * j + j // 2) % 2 for j in range(p)]
              for p in primes] for i in range(lanes)]
    mask = [[(seed * 3 + i + 5 * j + j * j) % 8 for j in range(ell)]
            for i in range(lanes)]
    dest = [(seed + i + 1) % 2 for i in range(lanes)]
    calls = 0

    def state():
        return (tuple(source), tuple(map(tuple, bit_marks)), tuple(sums),
                tuple(tuple(map(tuple, bank)) for bank in marks), tuple(map(tuple, mask)))

    def previous():
        nonlocal calls
        calls += 1
        add(source, bits, 1, 2)

    def translate_sums(sign):
        old = state()
        for start in range(0, len(bits), chunk):
            indices = range(start, min(start + chunk, len(bits)))

            def spin_bits():
                for t, j in enumerate(indices):
                    rotate(bit_marks[t], -source[j])
                previous()
                for t, j in enumerate(indices):
                    rotate(bit_marks[t], source[j])
                previous()

            def mark_bits(sigma):
                spin_bits()
                for t in range(len(indices)):
                    bit_marks[t][0] = (bit_marks[t][0] + sigma) % m
                spin_bits()

            def read(sigma):
                for lane in range(lanes):
                    v = sum(weights[lane][j] * bit_marks[t][1] for t, j in enumerate(indices))
                    sums[lane] = (sums[lane] + sigma * v) % m

            read(-sign)
            mark_bits(1)
            read(sign)
            mark_bits(-1)
        new = state()
        check(old[:2] == new[:2] and old[3:] == new[3:])
        check(all(sums[i] == (old[2][i] + sign * true[i]) % m for i in range(lanes)))

    def spin(sigma):
        for i, bank in enumerate(marks):
            for row in bank:
                rotate(row, -sigma * sums[i])
        translate_sums(1)
        for i, bank in enumerate(marks):
            for row in bank:
                rotate(row, sigma * sums[i])
        translate_sums(-1)

    def mark():
        spin(-1)
        for bank in marks:
            for row in bank:
                row[0] ^= 1
        spin(1)

    def read_bits():
        for i, bank in enumerate(marks):
            bit = 0
            for row, width in zip(bank, lengths, strict=True):
                for j in range(width):
                    mask[i][bit] ^= sum(v for r, v in enumerate(row) if r >> j & 1) & 1
                    bit += 1

    def translate_bits():
        old = state()
        read_bits()
        mark()
        read_bits()
        mark()
        check(old[:-1] == state()[:-1], "residue markers")
        for i, x in enumerate(true):
            binary = [(x % p >> j) & 1 for p, w in zip(primes, lengths, strict=True)
                      for j in range(w)]
            check(mask[i] == [a ^ b for a, b in zip(old[-1][i], binary, strict=True)])

    def test(i, x):
        return int(x >= 1) if i == 0 else int(x in (-3, -1, 2))

    def decode(i, index):
        residues = []
        for w, p in zip(lengths, primes, strict=True):
            r = index % (1 << w)
            if r >= p:
                return 0
            residues.append(r)
            index >>= w
        x = crt(residues, primes)
        if 2 * x > m:
            x -= m
        return test(i, x) if -4 < x < 4 else 0

    def mul(x, y):
        return gf_mul(x, y, 0b1011)

    inv = [0] + [next(y for y in range(1, 8) if mul(x, y) == 1) for x in range(1, 8)]
    points = range(1, ell + 2)

    def run():
        for z in points:
            coefficient = 1
            for y in points:
                if y != z:
                    coefficient = mul(coefficient, mul(y, inv[y ^ z]))
            for row in mask:
                row[:] = [mul(z, a) for a in row]
            translate_bits()
            for i, row in enumerate(mask):
                value = 0
                for word in range(1 << ell):
                    term = decode(i, word)
                    for j, a in enumerate(row):
                        term = mul(term, a ^ (1 - (word >> j & 1)))
                    value ^= term
                dest[i] ^= mul(value, coefficient) & 1
            translate_bits()
            for row in mask:
                row[:] = [mul(inv[z], a) for a in row]

    before, initial = state(), dest[:]
    run()
    check(state() == before and dest == [initial[i] ^ test(i, x) for i, x in enumerate(true)])
    run()
    check(state() == before and dest == initial)
    check(calls == 2 * 128 * (ell + 1) * ceildiv(len(bits), chunk))
    return calls


def power_above(p, ell):
    q = p
    while q ** 2 <= ell:
        q *= p
    return q


def prime_sequence(ell):
    m, ps, i = 1, [], 3
    while m <= ell:
        if all(i % j for j in range(3, isqrt(i) + 1, 2)):
            m *= i
            ps.append(i)
        i += 2
    return ps


def budget(ell, ps, q):
    d = dimension(ell, q)
    m = prod(ps)
    cells = 4 * d + m
    return (cells * clog(m), cells * (1 + clog(cells * m)), clog(3 ** len(ps) + 2))


def parameters():
    for ell in range(2, 70):
        ps = prime_sequence(ell)
        p = ps[-1]
        check(prod(ps[:-1]) <= ell < prod(ps) <= ell * p)
        check(dimension(ell, p) <= (2 * ell + 1) ** p)
        for z in range(ell + 1):
            for prime in ps:
                score = sum((-1) ** (j + 1) * comb(z, j) for j in range(1, prime))
                check(score % prime == int(z % prime != 0))
    # Optimize the actual array + explicit stack model, including the head path.
    optima = []
    for log_t in (8, 10, 12):
        time = 1 << log_t
        costs = []
        for b in range(clog(time + 2), time + 1):
            ps = prime_sequence(b)
            plain, cat, frame = budget(b, ps, ps[-1])
            h = ceildiv(time, b)
            check(plain >= 4 * b * b and cat > plain)
            check(b * h >= time and (b * b + h) ** 3 >= time ** 2)
            costs.append((plain + b + h * frame, b))
        best, block = min(costs)
        check(best * best > time * log_t)
        optima.append((log_t, best, block))
    rows = []
    for log_t in (128, 512, 1024, 2048):
        time = 1 << log_t
        b = 1 << (log_t // 2)
        word = log_t // 2
        ps = prime_sequence(b)
        plain, cat, frame = budget(b, ps, ps[-1])
        q = max(power_above(p, word) for p in (3, 5))
        small, small_cat, _ = budget(word, (3, 5), q)
        check(plain > time and cat > plain)
        check(ceildiv(time, word) ** 2 > time * log_t)
        if log_t >= 2048:
            check(small < small_cat < b and frame < log_t // 2)
        rows.append((log_t, clog(plain), clog(small_cat), frame))
    # Integer balancing at b = ceil(sqrt(T*lambda)), and inversion at T = n^2/lambda.
    for n in (64, 257, 65537, 1 << 48, 1 << 128):
        log = (n + 2).bit_length()
        lam = ceildiv(log, log.bit_length())
        time = n * n // lam
        b = isqrt(time * lam - 1) + 1
        h = ceildiv(time, b)
        check((b - 1) ** 2 < time * lam <= b ** 2 and b <= n)
        check(h * lam < b + lam and (n * n // lam) * lam <= n * n)
        ps = prime_sequence(n)
        check(clog(3 ** len(ps) + 2) <= 6 * lam)
    return optima, rows


def rank_budgets():
    # Test the worst phase charge implied just by the weighted rank gaps.
    count = 0
    for s in (15, 65535, 1 << 32, 1 << 128):
        for d in (1, 2, isqrt(s), s):
            d0 = 1 + d
            tau = clog(2 + ceildiv(s, d0 ** 2))
            check((1 << (tau - 1)) * d0 ** 2 < 2 * d0 ** 2 + s <= (1 << tau) * d0 ** 2)
            for heavy in (0, d // 2, d):
                for gamma in (1, 5, 19, 113):
                    u = ceildiv(gamma, tau)
                    rank = d0 + heavy + heavy * u
                    max_wide_visits = rank // u
                    check(max_wide_visits * gamma <= rank * tau <= 3 * d0 * tau + heavy * gamma)
                    scale = 1 << (gamma - 1)
                    capacity = max(scale, d0)
                    chunk = capacity // scale
                    check(ceildiv(capacity, chunk) <= 2 * scale)
                    check(2 * capacity * rank + s <= (1 << tau) * capacity * rank)
                    count += 1
    return count


def segment_checks():
    count = 0
    for length in range(1, 7):
        for data, resets in product(range(1 << length), repeat=2):
            sweep = 1
            for end in range(1, length + 1):
                i = end - 1
                sweep = (sweep | (resets >> i & 1)) & (data >> i & 1)
                pieces = []
                left = 0
                for j in reversed(range(end.bit_length())):
                    if not end >> j & 1:
                        continue
                    right = left + (1 << j)
                    killed = any(not (data >> u & 1)
                                 and not any(resets >> v & 1 for v in range(u + 1, right))
                                 for u in range(left, right))
                    marker = any(resets >> v & 1 for v in range(left, right))
                    pieces.append((killed, marker))
                    left = right
                result = not any(killed and not any(r for _, r in pieces[t + 1:])
                                 for t, (killed, _) in enumerate(pieces))
                check(left == end and result == sweep, "segmented AND")
                count += 1
    return count


def moment_check():
    # k=2, n=2. Check every predictor, including the constant functions.
    tables = []
    for coeffs in product(range(4), repeat=4):
        table = 0
        for x in range(4):
            y = 0
            for a in reversed(coeffs):
                y = gf_mul(y, x, 0b111) ^ a
            table |= (y & 1) << x
        tables.append(table)
    check(all(tables.count(f) == 16 for f in range(16)))
    for f in range(16):
        moment = sum((4 - 2 * (g ^ f).bit_count()) ** 4 for g in tables)
        check(moment == len(tables) * (4 + 6 * comb(4, 2)))
    return len(tables)


def main():
    terms_for((5,))
    count = sum(tree(4, (3,), (9,), 1, root, 17 + root) for root in range(16))
    count += tree(2, (3,), (3,), 3, 3, 21)
    count += tree(4, (3, 5), (3, 5), 2, 15, 9)
    count += tree(4, (3, 5), (3, 5), 1, 0, 71)
    print("Tree calls including inverses", count)
    print("Symmetric rank tests", symmetric_scores(), "score signatures", recover_masks())
    calls = sum(wide_batch(bits, s) for bits in product(range(2), repeat=3) for s in (0, 1, 9))
    print("Wide batch source calls", calls)
    print("Rank budgets", rank_budgets(), "segment prefixes", segment_checks(),
          "polynomial seeds", moment_check())
    optima, rows = parameters()
    print("Full-register minima (log T, cost, b)", optima)
    print("log T, log full ordinary arrays, log short-word catalyst, index bits", rows)
    print("PASS")


if __name__ == "__main__":
    main()
