"""Finite, deterministic checks for Seam 42P. Uses integers throughout."""

from itertools import combinations, product
from math import comb, isqrt, prod


def check(condition, *context):
    if not condition:
        raise AssertionError(context)


def crt(values, primes):
    m = prod(primes)
    return sum(a * (m // p) * pow(m // p, -1, p)
               for a, p in zip(values, primes, strict=True)) % m


def family(ell, primes, powers):
    """Eq. (8), with an integer mask for the subset and its pattern."""
    m = prod(primes)
    check(prod(powers) > ell)
    coords = [(subset, a)
              for subset in range(1, 1 << ell)
              if subset.bit_count() < max(powers)
              for a in range(1 << ell) if a & subset == a]
    size = sum((1 << j) * comb(ell, j) for j in range(1, min(ell + 1, max(powers))))
    check(len(coords) == size)
    coeff = [crt([(-1) ** (j + 1) * (j < q) for q in powers], primes)
             for j in range(ell + 1)]
    u = [[coeff[s.bit_count()] * ((x & s) == a) for s, a in coords]
         for x in range(1 << ell)]
    v = [[int((y & s) == (s ^ a)) for s, a in coords] for y in range(1 << ell)]
    scores = set()
    for x, y in product(range(1 << ell), repeat=2):
        score = dot(u[x], v[y]) % m
        z = (x ^ y).bit_count()
        check((score == 0) == (x == y))
        check(all(score % p == int(z % q != 0)
                  for p, q in zip(primes, powers, strict=True)))
        scores.add(score)
    check(scores.intersection({-a % m for a in scores}) == {0})
    return u, v


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def phi(i, z, p):
    return (-int(z == p - 2), int(z in (0, p - 1)), -int(z == 1))[i]


def decoder(primes):
    m = prod(primes)
    terms = []
    for digits in product(range(3), repeat=len(primes)):
        shift = crt(digits, primes)
        row = [prod(phi(c, z % p, p) for c, p in zip(digits, primes, strict=True))
               for z in range(m)]
        terms.append((shift, row))
    # All coefficients X^{-z} of the group-ring specializations, before reduction.
    for slope, _ in terms:
        poly = [sum(row[(z + slope * b) % m] for b, row in terms) for z in range(m)]
        if slope:
            check(not any(poly), primes, slope)
        else:
            check(poly[0] == 1 and any(poly[1:]))
            if m == 5:
                check(poly[2] == 0, "uncorrected true pair")
    return terms


def tape_decode(words, m):
    width = (len(words) * m - 1).bit_length() + 1
    size = 1 << width
    cutoff = size // m * m
    delta = next(j for j in range(size) if all((z + j) % size < cutoff for z in words))
    shifted = [(z + delta) % size for z in words]
    frozen = [z // m for z in shifted]

    def encode(residues):
        return [(q * m + r - delta) % size
                for q, r in zip(frozen, residues, strict=True)]

    return [z % m for z in shifted], encode, delta


def rotation_tree(ell, primes, height, lanes, seed):
    """Two sweeps and actual recursive translates into four reused physical banks.

    Each lane checks an independent word tree. Also mark a control bit using
    dirty bit work and accumulate the published output bit over F_2. The
    test keeps slow reference values outside the simulated registers.
    """
    m = prod(primes)
    terms = decoder(primes)
    u, v = family(ell, primes, primes)
    n, d = len(u), len(u[0])
    cells = lanes * (4 * d + 2 * m)
    size = 1 << ((cells * m - 1).bit_length() + 1)
    raw = [size - 1] + [(seed * 67 + i * i * 23 + i * 19) % size for i in range(1, cells)]
    start, encode, delta = tape_decode(raw, m)
    check(delta > 0 and encode(start) == raw)
    packed = iter(start)

    def rows(length):
        return [[next(packed) for _ in range(length)] for _ in range(lanes)]

    banks = [rows(d) for _ in range(4)]
    marks = rows(2 * m)
    controls = [(seed + i) % 2 for i in range(lanes)]
    bitmarks = [[(seed + j * j + i * j + j // 3) % 2 for j in range(2 * m)]
                for i in range(lanes)]
    published = [(i + seed) % 2 for i in range(lanes)]

    def snapshot():
        ring = [r for bank in banks + [marks] for row in bank for r in row]
        bits = controls + published + [r for row in bitmarks for r in row]
        return ring, bits

    def control(node, lane):
        return (seed + node + lane + node // 2) % 2

    def table(node, lane, x, y, c):
        return (x * y + 3 * x + y * (lane + 1) + c + node + seed) % n

    def reference(node):
        if node >= 1 << height:
            return [(node * (i + 1) + seed + node // 3) % n for i in range(lanes)]
        x, y = reference(2 * node), reference(2 * node + 1)
        return [table(node, i, x[i], y[i], control(node, i)) for i in range(lanes)]

    def rotated(lane, offset, flip):
        # Push old basis vector (a,e) to (a+offset,e xor flip).
        for row in (marks[lane], bitmarks[lane]):
            old = row[:]
            for a in range(m):
                for e in range(2):
                    row[2 * ((a + offset) % m) + (e ^ flip)] = old[2 * a + e]

    counts = [0] * (height + 1)

    def update(node, z, alpha, kind):
        level = node.bit_length() - 1
        counts[level] += 1
        if level == height:
            for i, x in enumerate(reference(node)):
                add(banks[z][i], kind[x], alpha, m)
            return

        a0, a1, scratch = (i for i in range(4) if i != z)
        masks = (a0, a1)

        def rotate(sign):
            for j, a in enumerate(masks):
                for i in range(lanes):
                    rotated(i, -sign * dot(banks[a][i], banks[scratch][i]), 0)
                update(2 * node + j, scratch, 1, v)
                for i in range(lanes):
                    rotated(i, sign * dot(banks[a][i], banks[scratch][i]), 0)
                update(2 * node + j, scratch, -1, v)
            for i in range(lanes):
                rotated(i, 0, controls[i])
                controls[i] ^= control(node, i)
            for i in range(lanes):
                rotated(i, 0, controls[i])
                controls[i] ^= control(node, i)

        def mark(sign):
            rotate(-1)
            for i in range(lanes):
                marks[i][0] = (marks[i][0] + sign) % m
                bitmarks[i][0] ^= 1
            rotate(1)

        def sweep(sign):
            for b, phi_row in terms:
                for j, a in enumerate(masks):
                    update(2 * node + j, a, b, u)
                for i in range(lanes):
                    left = [dot(banks[a0][i], row) for row in v]
                    right = [dot(banks[a1][i], row) for row in v]
                    for x, y, c in product(range(n), range(n), range(2)):
                        t = left[x] + right[y]
                        label = table(node, i, x, y, c)
                        coeff = sum(marks[i][2 * a + c] * phi_row[(t - a) % m]
                                    for a in range(m))
                        add(banks[z][i], kind[label], sign * alpha * coeff, m)
                        if node == 1 and label & 1:
                            published[i] ^= sum(bitmarks[i][2 * a + c] * phi_row[(t - a) % m]
                                                for a in range(m)) & 1
                for j, a in enumerate(masks):
                    update(2 * node + j, a, -b, u)

        sweep(-1)
        mark(1)
        sweep(1)
        mark(-1)

    original = snapshot()
    target = [[x] + [0] * (d - 1) for x in range(n)]
    expected_ring, expected_bits = snapshot()
    for i, label in enumerate(reference(1)):
        pos = i * d
        expected_ring[pos] = (expected_ring[pos] + label) % m
        expected_bits[lanes + i] ^= label & 1
    update(1, 0, 1, target)
    check(snapshot() == (expected_ring, expected_bits), "root or scratch", seed)
    update(1, 0, -1, target)
    check(snapshot() == original and encode(snapshot()[0]) == raw, "binary tape", seed)
    check(counts == [2 * (8 * len(terms) + 16) ** j for j in range(height + 1)])
    return sum(counts)


def add(target, values, scalar, m):
    for j, a in enumerate(values):
        target[j] = (target[j] + scalar * a) % m


def consistent(matrix, p):
    """Gaussian elimination on an augmented matrix over F_p."""
    rank = 0
    width = len(matrix[0]) - 1
    for j in range(width):
        pivot = next((i for i in range(rank, len(matrix)) if matrix[i][j]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        scale = pow(matrix[rank][j], -1, p)
        row = [(a * scale) % p for a in matrix[rank]]
        matrix[rank] = row
        for i in range(rank + 1, len(matrix)):
            c = matrix[i][j]
            if c:
                matrix[i] = [(x - c * y) % p for x, y in zip(matrix[i], row, strict=True)]
        rank += 1
    return all(any(row[:-1]) or not row[-1] for row in matrix)


def prime_barrier():
    count = 0
    for p in (3, 5, 7):
        for a, z in product(range(p), repeat=2):
            value = sum(int((z + a * j) % p != 0) + int(j == 0) for j in range(p))
            check(value % p == int(a == 0))
        for r in range(1, p):
            # Every smaller support can be zero-padded to size r.
            for slopes in combinations(range(1, p), r):
                for shifts in combinations(range(p), r):
                    equations = []
                    for a, z in product(slopes, range(p)):
                        row = [0] * (r * p + 1)
                        for i, b in enumerate(shifts):
                            row[i * p + (z + a * b) % p] = 1
                        equations.append(row)
                    equations.append([int(j % p == 0) for j in range(r * p)] + [1])
                    check(not consistent(equations, p), p, slopes, shifts)
                    count += 1
    return count


def parity(z):
    return z.bit_count() & 1


def affine_batches():
    """All input assignments in a small ranked instance of (11) with skips."""
    b = 3
    ranks = [1, 1, 2, 3]
    # Each form is (input mask including a constant, masks on preceding batches).
    gates = []
    for i, rank in enumerate(ranks):
        forms = []
        for pin, j in product(range(2), range(b)):
            row = (7 * i + 9 * j + 13 * pin + 5) % 32
            taps = tuple((3 * i + 5 * j + 6 * k + pin + 3) % 8
                         if earlier < rank else 0 for k, earlier in enumerate(ranks))
            forms.append((row, taps))
        gates.append(forms)

    def project(rows, word):
        return sum(parity(word & a) << j for j, a in enumerate(rows))

    for raw in range(16, 32):
        known = []
        for forms in gates:
            pins = []
            for a, taps in forms:
                bit = parity(a & raw)
                for j, old in enumerate(known):
                    bit ^= parity(old & taps[j])
                pins.append(bit)
            known.append(sum((pins[j] & pins[b + j]) << j for j in range(b)))

        registers = [(raw * (i + 1) + 3 * i) % 8 for i in range(4)]

        def run(i, z):
            h, k, temp = (j for j in range(4) if j != z)

            def fill(destination, pin):
                forms = gates[i][pin * b:(pin + 1) * b]
                registers[destination] ^= project([a for a, _ in forms], raw)
                for j in range(i):
                    taps = [row[j] for _, row in forms]
                    if any(taps):
                        check(ranks[j] < ranks[i])
                        registers[destination] ^= project(taps, registers[temp])
                        run(j, temp)
                        registers[destination] ^= project(taps, registers[temp])
                        run(j, temp)

            for destination, pin in ((h, 0), (k, 1), (h, 0), (k, 1)):
                registers[z] ^= registers[h] & registers[k]
                fill(destination, pin)

        for i in range(len(gates)):
            before = registers[:]
            run(i, 0)
            check(registers == [before[0] ^ known[i]] + before[1:], raw, i)
            run(i, 0)
            check(registers == before)
    for h, k, left, right in product(range(8), repeat=4):
        check((h & k) ^ ((h ^ left) & k) ^ ((h ^ left) & (k ^ right))
              ^ (h & (k ^ right)) == (left & right))


def field_change():
    """Binary gates over F4, then a packed table on F4 evaluated over F16."""
    def mul(a, b, bits):
        if bits == 1:
            return a & b
        # X^2 = X + c. Use c = 1 in F2, c = 2 in F4.
        half = bits // 2
        x, y = a >> half, b >> half
        u, v = a % (1 << half), b % (1 << half)
        high = mul(x, y, half)
        low = mul(u, v, half) ^ mul(high, half, half)
        return ((high ^ mul(x, v, half) ^ mul(y, u, half)) << half) | low

    times = [[mul(a, b, 4) for b in range(16)] for a in range(16)]
    check(all(sorted(row) == list(range(16)) for row in times[1:]))
    inverse = [0] + [row.index(1) for row in times[1:]]
    check(all(times[a][b] == mul(a, b, 2) for a, b in product(range(4), repeat=2)))

    def basis(x, i, nodes):
        value = 1
        for j in nodes:
            if j != i:
                value = times[value][times[x ^ j][inverse[i ^ j]]]
        return value

    # The three nonzero F4 weights at zero all equal one.
    for x, y, a, b in product(range(2), range(2), range(4), range(4)):
        result = 0
        for z in range(1, 4):
            left, right = times[z][a] ^ x, times[z][b] ^ y
            result ^= (times[left][right] & 1) | (((left ^ right) & 1) << 1)
        check(result == ((x & y) | ((x ^ y) << 1)))

    points = (2, 4, 7, 13)
    weights = [basis(0, i, points) for i in points]
    for table in product(range(4), repeat=4):
        extension = []
        for x in range(16):
            out = 0
            for i, a in enumerate(table):
                out ^= times[a][basis(x, i, range(4))]
            extension.append(out)
        check(tuple(extension[:4]) == table)
        for word, mask in product(range(4), range(16)):
            result = 0
            for z, weight in zip(points, weights, strict=True):
                dirty = times[z][mask]
                shifted = dirty ^ word
                result ^= times[weight][extension[shifted]] & 3
                check(times[inverse[z]][shifted ^ word] == mask)
            check(result == table[word])


def schedules():
    """Independently check the last-visit reduction and guard verification."""
    b = 3
    mask = (1 << b) - 1

    def test(old, step):
        return 1 if old == mask else (-1 if (old ^ step) & 1 else 0)

    def update(old, move):
        return (old ^ ((old << 1) & (old >> 1)) ^ (move + 1)) & mask

    for data in range(1 << (2 * b)):
        initial = {0: data & mask, 1: data >> b}
        tape = dict(initial)
        true = []
        pos = 0
        for i in range(4):
            old = tape.get(pos, 0)
            move = test(old, i)
            true.append(move)
            tape[pos] = update(old, move)
            pos += move
        accepted = []
        for moves in product((-1, 0, 1), repeat=4):
            locations = [sum(moves[:i]) for i in range(4)]

            def incoming(i):
                for j in reversed(range(i)):
                    if locations[i] == locations[j]:
                        return update(incoming(j), moves[j])
                return initial.get(locations[i], 0)

            if all(test(incoming(i), i) == move for i, move in enumerate(moves)):
                accepted.append(moves)
                check(update(incoming(3), moves[3]) == tape[locations[3]])
        check(accepted == [tuple(true)])

    # A 2-map affine menu cannot cover two disjoint 2-bit products.
    # Test every possible choice for the two relevant coordinates.
    monomials = (0b0011, 0b1100)
    differences = []
    for pair in monomials:
        differences.append([sum((int(x & pair == pair) ^ parity((x | 16) & form)) << x
                                for x in range(16)) for form in range(32)])
    for first, second in product(*differences):
        check(parity(first & second) == 1, "full monomial survives")


def ceil_div(a, b):
    return (a + b - 1) // b


def ceil_log(n):
    return (n - 1).bit_length()


def parameters():
    # Integer versions of the merge and rank-path budgets.
    for cap in range(2, 161):
        for b in range(1, cap + 1):
            blocks = ceil_div(cap, b)
            for j in range(1, cap.bit_length() + 2):
                left = (1 << j) * b
                right = ceil_div(blocks, j) * ceil_log(b + 2)
                check(j * (left + right) ** 2 >= 4 * (1 << j) * cap * ceil_log(b + 2))
            depths = []
            for i in range(1, blocks + 1):
                partial = 0
                for source in depths:
                    partial = 1 + max(partial, source)
                depths.append(partial + 1)
                check(depths[-1] == 2 * i - 1)
    for d in range(1, 6):
        for widths in product(range(1, 7), repeat=d):
            batches = [ceil_div(x, d) for x in widths]
            n = sum(widths)
            check(sum(batches) <= d + n // d)
            check(prod(1 + m for m in batches) * (d * d) ** d <= (2 * d * d + n) ** d)
            check(sum(ceil_log(m) for m in batches) <= d * (1 + ceil_log(2 + ceil_div(n, d*d))))
    for exponent in range(4, 129):
        t = 1 << exponent
        for r in (isqrt(exponent - 1) + 1, ceil_div(exponent, ceil_log(exponent + 2))):
            b = isqrt(t * r - 1) + 1
            check((b - 1) ** 2 < t * r <= b * b)
            check(b + ceil_div(t, b) * r <= 2 * b + r)
    primes = [p for p in range(3, 128, 2) if all(p % a for a in range(2, isqrt(p) + 1))]
    for ell in (2, 3, 4, 15, 63, 256, 1024, 65536, 1 << 24):
        r = next(i for i in range(1, len(primes) + 1) if prod(primes[:i]) > ell)
        m, q = prod(primes[:r]), primes[r - 1]
        d = sum((1 << j) * comb(ell, j) for j in range(1, min(ell + 1, q)))
        check(ell < m <= ell * q and (3 ** r) <= m)
        check(2 * ell * ell <= d < (2 * ell + 1) ** q)
        slots = 4 * d + m
        width = ceil_log(slots * m) + 1
        check(slots * ((1 << width) % m) < 1 << width)
        check(ceil_log(3 ** r) <= 2 * r and ceil_log(m) >= ceil_log(ell + 1))


def main():
    for primes in ((3,), (5,), (3, 5), (3, 5, 7)):
        decoder(primes)
    for ell, primes, powers in ((5, (3,), (9,)), (5, (3, 5), (3, 5)), (3, (3, 5), (9, 5))):
        family(ell, primes, powers)
    for raw in product(range(16), repeat=2):
        tape, encode, _ = tape_decode(list(raw), 3)
        check(encode(tape) == list(raw))
    calls = sum(rotation_tree(2, (3, 5), 2, 2, seed) for seed in (1, 4, 13))
    calls += rotation_tree(1, (3,), 3, 3, 7)
    check(calls == 178280)
    print("PASS  matching vectors, integer weak decoders, rotated correction and tape restoration")
    print("PASS  recursive calls checked", calls)
    systems = prime_barrier()
    check(systems == 1849)
    print("PASS  prime decoder inconsistent systems", systems)
    affine_batches()
    field_change()
    schedules()
    parameters()
    print("PASS  affine batches, field changes, adaptive sweeps, menu obstruction and budgets")


if __name__ == "__main__":
    main()
