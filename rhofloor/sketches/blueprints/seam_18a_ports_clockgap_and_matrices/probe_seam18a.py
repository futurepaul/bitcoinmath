"""Finite controls for seam 18A. No imports outside the standard library."""

from fractions import Fraction as F
from itertools import product
from math import isqrt, prod


def multiply(a, b, size):
    modulus = {4: 0b111, 16: 0b10011}[size]
    v = 0
    while b:
        if b & 1:
            v ^= a
        a <<= 1
        if a & size:
            a ^= modulus
        b >>= 1
    return v


def odd_zero(xs, size):
    # Keep the full nominal degree, including the highest index for odd lengths.
    row = [1]
    for x in xs:
        row = [u ^ multiply(x, v, size)
               for u, v in zip(row + [0], [0] + row, strict=True)]
    return not any(row[1::2])


def selectors():
    checked = bad_unpinned = odd_failures = 0
    for size, n in [(4, i) for i in range(6)] + [(16, 4)]:
        zeros = {}
        for xs in product(range(size), repeat=n):
            residue = 0
            for x in xs:
                residue ^= 1 << x
            zeros[xs] = odd_zero(xs, size)
            assert zeros[xs] == (residue == (n & 1))
        for xs in zeros:
            selected = unpinned = even_test = 0
            for mask in range(1 << n):
                ys = tuple(x if (mask >> i) & 1 else 0 for i, x in enumerate(xs))
                test = zeros[ys]
                unpinned += test
                if not mask.bit_count() & 1:
                    selected += test
                    even_test += test and n % 2 == 0
            distinct = len(set(xs)) == n
            assert selected == 1 << (n - len(set(xs)))
            assert selected % 2 == distinct
            assert (unpinned % 2 == 1) == (distinct and 0 not in xs)
            if n % 2:
                odd_failures += (even_test % 2 != distinct)
            else:
                assert even_test == selected
            checked += 1
            bad_unpinned += (unpinned % 2 != distinct)
    assert odd_zero((0, 1, 1), 4) and not odd_zero((1, 2, 3), 4)
    assert odd_failures and bad_unpinned
    print(f"Selectors, {checked} lists, {bad_unpinned} unpinned failures,"
          f" {odd_failures} literal odd-length failures")


def stream_checks():
    n = 4096
    cap, width, chunk = isqrt(n), n.bit_length(), n // 8
    limit = 1 + width + cap
    assert limit * 2 < chunk

    def pack(jobs):
        data = [""]
        for job in jobs:
            assert len(job) <= cap
            if len(data[-1]) + limit > chunk:
                assert len(data[-1]) > chunk // 2
                data.append("")
            data[-1] += "1" + format(len(job), f"0{width}b") + job
        return [word.ljust(chunk, "0") for word in data]

    def parse(word):
        i, jobs = 0, []
        while i < chunk and word[i] == "1":
            i += 1
            if i + width > chunk:
                return None
            length = int(word[i:i + width], 2)
            i += width
            if length > cap or i + length > chunk:
                return None
            jobs.append(word[i:i + length])
            i += length
        return None if "1" in word[i:] else jobs

    # Five records of 78 bits, one of 44 and one of 78 fill a chunk.
    jobs = ["1" * cap] * 5 + ["0" * 30, "0" * cap]
    assert len(pack(jobs)) == 1 and len(pack(jobs + [""])) == 2
    for count in range(80):
        seq = ["01" * ((13 * i) % 33) for i in range(count)]
        chunks = pack(seq)
        assert [j for word in chunks for j in parse(word)] == seq
        assert len(chunks) <= 1 + 2 * sum(1 + width + len(j) for j in seq) // chunk
    assert parse("0" * chunk) == []
    assert parse(("1" + format(cap + 1, f"0{width}b")).ljust(chunk, "0")) is None
    assert parse("0" * (chunk - 1) + "1") is None
    assert parse(pack(jobs)[0]) == jobs
    # A nonzero bit after the end marker, a truncated length and a
    # complete length followed by truncated data must each fail.
    assert parse(pack(jobs[:-1])[0][:-limit] + "1" + "0" * (limit - 2) + "1") is None
    assert parse(("1" + "0" * width) * 36 + "1" + "0" * 7) is None
    assert parse(("1" + "0" * width) * 35 + "1" + format(9, "013b") + "0" * 8) is None

    # Prefixes 0 and 11 accept. Check one prefix alone for a parity flip.
    tapes = list(product(range(2), repeat=3))
    accepts = [bits for bits in tapes if not bits[0] or bits[1]]
    forced = [bits for bits in accepts if not any(bits[1 + bits[0]:])]
    assert (len(accepts), len(forced)) == (6, 2)
    assert sum(not bits[0] for bits in accepts) % 2 == 0
    assert sum(not bits[0] for bits in forced) % 2 == 1
    print("Streams, empty, full, rollover, malformed and forced suffixes checked")


def public_and_private():
    # Each job has shared arc z, hidden field u and local trace bit v.
    # A zero table entry models a failed assignment. Each surviving assignment
    # contributes alpha**e[0] * beta**e[1], with 0**0 interpreted as one.
    def counts(table, z, flip):
        hist = [0] * 4
        for u, v in product(range(2), repeat=2):
            if (table >> (4 * z + 2 * u + v)) & 1:
                hist[2 * (u ^ flip) + (u & (v ^ z))] += 1
        return hist

    assert counts(255, 0, 0) == [2, 0, 1, 1]  # Two paths with the same claim.
    pairs = list(product(range(2), repeat=2))
    trials = 0
    for alpha, beta in pairs:
        weight = [alpha ** i * beta ** j for i, j in pairs]
        joint = [[alpha ** (i + k) * beta ** (j + l) for k, l in pairs]
                 for i, j in pairs]
        rows = [[counts(table, z, flip) for z, flip in pairs] for table in range(256)]
        for left, right in product(rows, repeat=2):
            direct = claimed = local = 0
            for a, b in zip(left, right, strict=True):
                direct += sum(x * y * joint[i][j] for i, x in enumerate(a)
                              for j, y in enumerate(b) if x and y)
                claimed += sum((x & 1) * (y & 1) * joint[i][j] for i, x in enumerate(a)
                               for j, y in enumerate(b) if x and y)
                local += prod(sum(x * weight[i] for i, x in enumerate(row))
                              for row in (a, b))
                assert direct == local and (claimed - local) % 2 == 0
            trials += 1
    # Marginalizing shared z separately can reverse the answer.
    f = g = [1, 0]
    assert sum(f[z] * g[z] for z in range(2)) == 1
    g = [0, 1]
    assert sum(f[z] * g[z] for z in range(2)) == 0 != (sum(f) * sum(g)) % 2
    assert all((z ^ 1) != z for z in range(2))
    print(f"Private jobs, {trials} table/weight cases, shared-bit negative control")


def dense_image(matrix, rows):
    # Every entry of rows can itself be a bit set of independent tests.
    result = []
    for mask in matrix:
        value = 0
        for j, row in enumerate(rows):
            if mask >> j & 1:
                value ^= row
        result.append(value)
    return tuple(result)


def rectangular_power():
    # Two copies of Strassen's rank-seven identity, sharing the same left
    # matrix, give a base <2,2,4>. Use the *tensor square* for <4,4,16>.
    # This is a wiring test only. The asymptotic theorem uses a different base.
    left = (9, 12, 1, 8, 3, 5, 10)
    right = (9, 1, 10, 5, 8, 3, 12)
    decode = (89, 20, 10, 39)
    # Cell order in each 2x4 array is row-major. Move the 2x2 masks into
    # their two column blocks. Four output masks consume seven products each.
    enc = tuple(((m & 3) | ((m & 12) << 2)) << b for b in (0, 2) for m in right)
    dec = tuple(decode[2 * i + (j % 2)] << (7 * (j // 2))
                for i in range(2) for j in range(4))
    small = 0
    for b in range(16):
        weights = dense_image(left * 2, [(b >> i) & 1 for i in range(4)])
        for x in range(256):
            terms = [w & (m & x).bit_count() for w, m in zip(weights, enc, strict=True)]
            out = dense_image(dec, terms)
            packed = sum(v << j for j, v in enumerate(out))
            a, c = dense_image((b & 3, b >> 2), (x & 15, x >> 4))
            assert packed == a | (c << 4)
            small += 1

    def tensor_rows(rows, width):
        return tuple(sum(y << (width * i) for i in range(width) if x >> i & 1)
                     for x in rows for y in rows)

    def position(i, j, base):
        return (i // 2 * base + j // base) * (2 * base) + (i % 2 * base + j % base)

    # Each input bit is a separate formal basis vector. Each product has
    # a constant left coefficient. Evaluate all 2^64 words by linearity.
    a_rows = tensor_rows(left * 2, 4)
    x_rows = tensor_rows(enc, 8)
    y_rows = tensor_rows(dec, 14)
    targets = [position(i, j, 4) for i in range(4) for j in range(16)]
    assert sorted(targets) == list(range(64))
    assert len(y_rows) == 64 and len(a_rows) == len(x_rows) == 196
    # Axis-by-axis paid XOR count before specializing B.
    gates = 196
    for masks, src, dst in ((left * 2, 4, 14), (enc, 8, 14), (dec, 14, 8)):
        gates += (src + dst) * sum(m.bit_count() - 1 for m in masks)
    # For a fixed formal output wire, collect the coefficient of each
    # of 16 possible B variables. Check the 16 basis matrices first.
    columns = []
    for b in range(16):
        vals = [x if a >> b & 1 else 0 for a, x in zip(a_rows, x_rows, strict=True)]
        outs = dense_image(y_rows, vals)
        columns.append(sum(outs[t] << (64 * i) for i, t in enumerate(targets)))
    inputs = [sum(1 << (position(i, j, 4) + 64 * j) for j in range(16)) for i in range(4)]
    basis = [position(i, j, 2) for i in range(4) for j in range(4)]
    expected = [inputs[j] << (1024 * i) for i in range(4) for j in range(4)]
    actual = [columns[i] for i in basis]
    val = target = 0
    for m in range(1 << 16):
        if m:
            # Consecutive binary reflected Gray words flip bit v2(m).
            bit = (m & -m).bit_length() - 1
            val ^= actual[bit]
            target ^= expected[bit]
        assert val == target
    print(f"Rectangles, {small} direct cases, 65536 matrices x 64 basis bits,"
          f" {gates} paid arithmetic gates before fixing B")


def feedback():
    # Two gates, one input. Verify every triangular program with all
    # offsets, including all output and product masks.
    tested = 0
    for l, r, u, v, out in product(range(4), range(4), range(8), range(8), range(16)):
        for x in range(2):
            hits = []
            for p, q in product(range(2), repeat=2):
                data = 1 | x << 1 | p << 2 | q << 3
                a, b, c, d, y = [(data & m).bit_count() % 2 for m in (l, r, u, v, out)]
                if p == a * b and q == c * d:
                    hits.append(y)
            row = 1 | x << 1
            row |= (((row & l).bit_count() & (row & r).bit_count()) & 1) << 2
            row |= (((row & u).bit_count() & (row & v).bit_count()) & 1) << 3
            assert hits == [(row & out).bit_count() % 2]
            tested += 1
    # If the product reads itself, even constant acceptance can cancel.
    assert sum(p == p * 1 for p in range(2)) % 2 == 0
    print(f"Feedback, {tested} program/input pairs, nontriangular cancellation")


def coupled_graph():
    # Four columns with two bits each. Test the graph by cyclic constraints
    # on the eight residual bits plus one pin. All functions use binary gates.
    # Two hidden bits create cancellations on *every* exterior assignment.
    trace_counts = []
    for residual in range(256):
        rotor = (residual >> 1) | ((residual & 1) << 7)
        valid = (rotor == residual) and not (residual & 1)
        traces = sum((1 ^ u) | (v & valid) for u, v in product(range(2), repeat=2))
        trace_counts.append(traces)
    assert trace_counts == [3] + [2] * 255
    cases = 0
    for b in range(16):
        matrix = (b & 3, b >> 2)
        for x in range(256):
            # Independent column reference versus bit-parallel affine rows.
            expected = sum(((m & (x >> (2 * j))).bit_count() % 2) << (2 * j + i)
                           for i, m in enumerate(matrix) for j in range(4))
            top, bottom = dense_image(matrix, (x & 85, (x >> 1) & 85))
            for y in range(256):
                assert trace_counts[y ^ top ^ (bottom << 1)] % 2 == (y == expected)
                cases += 1
    print(f"Coupled graphs, {cases} exterior assignments with cancelling paths")


def exponent_checks():
    # Rational slack, including a gap much smaller than a square-MM saving.
    for delta in (F(1, 20), F(1, 2**10), F(1, 10**9)):
        for batch_power in (0, 1, 100):
            lam = delta / 2
            eps = (delta - lam) / (2 * (batch_power + 1 + lam))
            k = 1 + int(1 / (4 * eps))
            assert F(1, 4 * k) < eps
            assert (batch_power + 1 + lam) * (1 + eps) < batch_power + 1 + delta
    assert all(F(1, 4 * k) == F((2 * k + 1)**2, 4 * k) - k - 1
               for k in range(1, 100))
    assert all(2 * w * 2**w <= w**2 * 2**w for w in range(2, 129))
    # A symbolic test of the clock parameter window, not estimates of C.
    for c in (1, 11, 4096, 10**9):
        for gamma in (F(1, 2), F(1, 200)):
            a = min(F(1, 20), gamma / 2)
            z = a / (8 * c)
            b = z / 8
            delta = b / 4
            loss = b / 8
            assert c * z < a / 4
            assert a + 2 * c * z + loss < min(F(1, 4), gamma)
            assert delta + loss < b and 2 * b + loss < min(a - c * z, z)
            assert 2 * a + 5 * c * z + loss < 2
    print("Budgets, exact rational rectangular, packed batch and clock slack checked")


def wide_terms():
    # Supply masses divided by their group total are (6,3,10,12)/31.
    # Use floor(sqrt(31/32) * (x+y) * weight) without floating point.
    weights = (6, 3, 10, 12)
    assert sum(weights) == 31
    seen = 0
    for x, y in product([*range(96), 10**7, 2**100], repeat=2):
        v = [isqrt((x + y)**2 * w * w // (32 * 31)) for w in weights]
        norm_sq = 2 * sum(F(b * b * 3 * 31, 4 * w)
                          for b, w in zip(v, weights, strict=True))
        assert norm_sq <= F(31, 16) * (3 * x**2 + y**2)
        assert 32 * (sum(v) + 4)**2 >= 31 * (x + y)**2
        seen += 1
    # Each shrink reduces the number of sites by at least 2^11. The
    # additive rounding losses, divided by the retained fraction, sum
    # geometrically. Here use a rational lower bound for that fraction.
    mu = F(49, 50)
    assert mu**2 < F(31, 32)
    assert 2**11 * mu > 2
    print(f"Wide terms, {seen} balanced payload pairs, both layout choices")


def main():
    selectors()
    stream_checks()
    public_and_private()
    rectangular_power()
    coupled_graph()
    feedback()
    exponent_checks()
    wide_terms()


if __name__ == "__main__":
    main()
