"""Finite checks for Seam 20A. All vectors, polynomials and tables use bit masks."""

from collections import Counter
from itertools import combinations, product
import os
from random import Random
import resource
import sys


def bit(x, i):
    return (x >> i) & 1


def dot(a, b):
    return (a & b).bit_count() & 1


def span_basis(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return list(pivots.values())


def rank(rows):
    return len(span_basis(rows))


def sums(rows):
    v = [0]
    for a in rows:
        v += [x ^ a for x in v]
    return v


def encode(values):
    return sum((v & 1) << i for i, v in enumerate(values))


def variables(n):
    return [encode(bit(x, i) for x in range(1 << n)) for i in range(n)]


def eval_rows(rows, point):
    return encode(bit(a, point) for a in rows)


def vector_map(rows, n):
    return [eval_rows(rows, x) for x in range(1 << n)]


def anf(f, n):
    a = [bit(f, x) for x in range(1 << n)]
    for i in range(n):
        for x in range(1 << n):
            if bit(x, i):
                a[x] ^= a[x ^ (1 << i)]
    return [i for i, e in enumerate(a) if e]


def degree(f, n):
    return max((i.bit_count() for i in anf(f, n)), default=0)


def quadratics(n):
    vs = variables(n)
    return vs + [x & y for x, y in combinations(vs, 2)]


def fast_walsh(a):
    a = list(a)
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2 * step):
            for j in range(i, i + step):
                a[j], a[j + step] = a[j] + a[j + step], a[j] - a[j + step]
        step *= 2
    return a


def gauss(poly, live):
    """Input is a set of squarefree monomials, each an integer mask."""
    poly = set(poly)
    while True:
        edge = next((m for m in poly if m.bit_count() == 2), 0)
        if not edge:
            return 0 if any(poly) else (-1 if 0 in poly else 1) << live
        a = edge & -edge
        b = a ^ edge
        first = [m ^ a for m in poly if m != edge and m & a]
        second = [m ^ b for m in poly if m != edge and m & b]
        poly = {m for m in poly if not m & edge}
        for j in first:
            for k in second:
                poly.symmetric_difference_update({j | k})
        # Removing two variables and gaining one factor 2 leaves this exponent.
        live -= 1


def check_distribution(rng):
    n = 7
    full = (1 << (1 << n)) - 1
    basis = quadratics(n) + [full]
    calls = 0
    for k in range(1, 9):
        for _ in range(8):
            rows = [random_mask(basis, rng) for _ in range(k)]
            if k > 2:
                rows[-1] = rows[0] ^ rows[1]
            counts = Counter(vector_map(rows, n))
            signed = []
            for f in sums(rows):
                p = anf(f, n)
                assert all(i.bit_count() <= 2 for i in p)
                g = gauss(p, n)
                assert g == (1 << n) - 2 * f.bit_count()
                calls += 1
                signed.append(g)
            recovered = fast_walsh(signed)
            assert recovered == [counts[i] << k for i in range(1 << k)]
    print("Gauss/Walsh: 64 joint laws,", calls, "character evaluations")


def check_cost_two():
    n = 5
    a, b, c, d, t = variables(n)
    p = (a & b) ^ c
    f = (p & d) ^ t
    mask = (1 << (1 << n)) - 1
    assert len({(bit(p, x), bit(d, x), bit(t, x)) for x in range(32)}) == 8
    assert all(any(bit(f, x) != bit(f, x ^ v) for x in range(32))
               for v in range(1, 32))
    q = sums(quadratics(n) + [mask])
    for color in (f, f ^ mask):
        # For an arbitrary two-bit lookup, each factor must be one on
        # one whole output color unless the lookup is affine.
        ones = [g for g in q if g & color == color]
        common = mask
        for g in ones:
            common &= g
        assert common & ~color
        assert (common & d) == d
        assert rank(g ^ mask for g in ones) == 1
    assert degree(f, n) == 3
    print("two ANDs, five live bits: minimum 3 indices, 65536 quadratics checked")


def check_collisions():
    n = 4
    qs = sorted(sums(quadratics(n)))[1:]
    assert len(qs) == 1023
    counts = Counter()
    pairs = 0
    patterns = [encode(bit(q, x) for x in range(16)) for q in qs]
    for i, a in enumerate(patterns):
        for b in patterns[i + 1:]:
            if b >= a ^ b:
                continue
            pairs += 1
            # Check every shift using precomputed equality masks for each index.
            by_shift = [left & right for left, right in zip(eq[a], eq[b])]
            size = sum(m.bit_count() for m in by_shift)
            assert size >= 16 * 4
            for m in by_shift[1:]:
                assert m in affine_masks and (not m or m.bit_count() >= 4)
            counts[max(m.bit_count() for m in by_shift[1:])] += 1
            if pairs % 431 == 0:
                images = vector_map([a, b], n)
                assert size == sum(t * t for t in Counter(images).values())
    assert pairs == len(qs) * (len(qs) - 1) // 6
    print("all 4-bit, 2-index spans:", pairs, "max nonzero-shift sizes", sorted(counts.items()))


def affine_subspaces(n):
    spaces = {frozenset({0})}
    for _ in range(n):
        frontier = set()
        for space in spaces:
            for v in range(1, 1 << n):
                if v not in space:
                    frontier.add(space | frozenset(x ^ v for x in space))
        yield from frontier
        spaces = frontier


def setup_masks():
    global affine_masks, eq
    affine_masks = {0}
    for w in affine_subspaces(4):
        for x in range(16):
            affine_masks.add(sum(1 << (x ^ y) for y in w))
    eq = {q: [encode(bit(q, x) == bit(q, x ^ v) for x in range(16))
              for v in range(16)] for q in sums(quadratics(4))}


def random_mask(basis, rng):
    sel = rng.getrandbits(len(basis))
    value = 0
    for i, f in enumerate(basis):
        if bit(sel, i):
            value ^= f
    return value


def translate(f, v, n):
    return encode(bit(f, x ^ v) for x in range(1 << n))


def check_projection():
    # Choose an overcomplete quadratic space and project it to four dimensions.
    n = 4
    const = (1 << 16) - 1
    x = variables(n)
    p = quadratics(n)[n:]
    compressed = [p[0] ^ p[4], p[1] ^ p[3], p[2] ^ p[5], p[0] ^ p[2]]
    base = [const] + x + compressed
    rng = Random(20304)
    # Systematic distance code with a parity bit for each half plus two checks.
    forms = x + compressed + [x[0] ^ x[1] ^ x[2] ^ x[3],
                              compressed[0] ^ compressed[1] ^ compressed[2] ^ compressed[3]]
    forms += [random_mask(base, rng) for _ in range(2)]
    diffs = [vector_map(forms, n)[i] ^ vector_map(forms, n)[j]
             for i, j in combinations(range(16), 2)]
    assert min(u.bit_count() for u in diffs) >= 2
    # Given the two full differences on a fixed flat, all fibers of the
    # second mask are translates of the kernel. Enumerate the entire fiber.
    flat = [0, 1, 2, 3, 4, 5, 6, 7]
    fspace = sums(base)
    checked = 0
    for v in (1, 2, 3, 4, 7, 8, 13, 15):
        def restrict(f):
            return encode(bit(f, i) for i in flat)

        def delta(f):
            return restrict(f ^ translate(f, v, n))

        kernel = [g for g in fspace if delta(g) == 0]
        fibers = Counter(delta(g) for g in fspace)
        assert all(cnt == len(kernel) for cnt in fibers.values())
        assert len(fibers) == 1 << rank(delta(g) for g in base)
        for _ in range(24):
            a = rng.choice([z for z in fspace if delta(z) & 1])
            b = rng.choice(fspace)
            observed = Counter(delta(a & (b ^ g)) ^ delta(a & b) for g in kernel)
            predicted = Counter(restrict(g) & delta(a) for g in kernel)
            assert predicted == observed
            assert len(observed) == 1 << rank(observed)
            assert len(set(observed.values())) == 1
            checked += len(kernel)
    print("compressed bank: 120 pairs, minimum changed bits", min(u.bit_count() for u in diffs),
          "conditional product variations", checked)


def check_selector():
    n = 4
    x = variables(n)
    full = (1 << 16) - 1
    basis = [full] + quadratics(n)
    rng = Random(202056)
    tests = 0
    for v in range(1, 16):
        for _ in range(20):
            g = random_mask(basis, rng)
            g1 = translate(g, v, n)
            s = g & ~g1
            if not s:
                continue
            bank = basis + [random_mask(basis, rng) & random_mask(basis, rng)
                            for _ in range(3)]
            cols = vector_map(bank, n)
            restricted = [a & b & s for a in bank for b in bank]
            rows = []
            for i, c in enumerate(cols):
                if not bit(s, i):
                    continue
                # Selector kills the second endpoint of the bilinear form.
                assert (bit(g, i), bit(g, i ^ v)) == (1, 0)
                rows.append(sum((c << (j * len(bank))) for j in range(len(bank))
                                if bit(c, j)))
            assert rank(restricted) == rank(rows)
            tests += 1
    print("selector image ranks:", tests)


def check_bilinear_dual():
    rng = Random(200062)
    n = 3
    full = (1 << 8) - 1
    base = [full] + variables(n) + [variables(n)[0] & variables(n)[1]]
    masks = sums(base)
    v = 3
    trials = 0
    for _ in range(6):
        u = rng.choice(masks)
        delta = lambda g: g ^ translate(g, v, n)
        table = Counter(delta(u & a & b) for a, b in product(masks, repeat=2))
        biases = fast_walsh([table[x] for x in range(256)])
        for xi, b in enumerate(biases):
            matrix = [encode(dot(xi, delta(u & p & q)) for q in base) for p in base]
            assert b * (1 << rank(matrix)) == len(masks) ** 2
            trials += 1
    print("triple difference dual ranks:", trials)


def check_small_bias_and_gowers():
    # Condition on a full-rank quadratic being zero, then compute all biases.
    for n in (2, 4, 6, 8, 10):
        xs = variables(n)
        q = 0
        for i in range(0, n, 2):
            q ^= xs[i] & xs[i + 1]
        fourier = fast_walsh(1 - 2 * bit(q, x) for x in range(1 << n))
        assert set(map(abs, fourier)) == {1 << (n // 2)}
        biased = fast_walsh(1 - bit(q, x) for x in range(1 << n))
        assert all(abs(a) * (1 + (1 << (n // 2))) == biased[0] for a in biased[1:])
        assert sum(bit(q, x) for x in range(1 << n) if not bit(q, x)) == 0
    f = 1 << 7  # xyz
    bias_sum = 0
    for u, v, w in product(range(8), repeat=3):
        d = f
        for h in (u, v, w):
            d ^= translate(d, h, 3)
        assert d == (255 if rank([u, v, w]) == 3 else 0)
        bias_sum += 8 - 2 * d.bit_count()
    assert bias_sum * 32 == 11 * 8 ** 4
    print("bent spectra and biased supports: 5 widths, cubic U3^8 = 11/32")


def check_prg_ranks():
    n = 6
    gates = [(0, 1), (4, 5), (1, 0), (1, 2), (2, 3), (2, 4), (3, 4), (0, 4)]
    vs = variables(n)
    outputs = []
    for i, j in gates:
        other = [k for k in range(n) if k not in (i, j)]
        a, b, c = other[:3] if i < j else other[1:]
        outputs.append(vs[a] ^ vs[b] ^ vs[c] ^ (vs[i] & vs[j]))
    aff = vs + [(1 << (1 << n)) - 1]
    assert rank(aff + outputs) - rank(aff) == len({tuple(sorted(pair)) for pair in gates})
    # Evaluate support via all candidate transcripts and linear equations.
    pairs = sorted({tuple(sorted(pair)) for pair in gates})
    lin = []
    for i, j in gates:
        other = [k for k in range(n) if k not in (i, j)]
        a, b, c = other[:3] if i < j else other[1:]
        lin.append((1 << a) ^ (1 << b) ^ (1 << c) ^
                   (1 << (n + pairs.index(tuple(sorted((i, j)))))))
    possible = Counter()
    actual = Counter()
    for z in range(1 << (n + len(pairs))):
        y = encode(dot(r, z) for r in lin)
        possible[y] += 1
        if all(bit(z, n + k) == (bit(z, i) & bit(z, j))
               for k, (i, j) in enumerate(pairs)):
            actual[y] += 1
    assert len(possible) == 1 << rank(lin)
    assert set(possible.values()) == {1 << (n + len(pairs) - rank(lin))}
    assert actual == Counter(vector_map(outputs, n))
    print("P5: rank mod affine", len(pairs), "linear image", len(possible),
          "true image", len(actual))


def check_canonical():
    # Positive/negative terms encode a unary equality (C xor D) with D public.
    # The individual terms contain the statistic although the honest sum is 0.
    n = 3
    table_size = 1 << n
    passes = 0
    for truth in range(1 << table_size):
        for word in range(1 << table_size):
            wrong = (truth ^ word).bit_count()
            signed_sum = truth.bit_count() + word.bit_count() - 2 * (truth & word).bit_count()
            assert wrong == signed_sum
            if signed_sum == 0:
                assert truth == word
                passes += 1
                tagged = word << table_size
                influence = sum(bit(tagged, x) ^ bit(tagged, x + table_size)
                                for x in range(table_size))
                assert influence == truth.bit_count()
    assert passes == 256
    # A repeated projection can put all mass of an edge on a tiny exceptional set.
    flat = [i & 3 for i in range(256)]
    assert sum(i < 4 for i in flat) == 256
    assert sum(i < 4 for i in range(256)) == 4
    print("canonical public comparator: 65536 pairs,", passes, "unique perfect fillings")


def check_chart():
    # This triangular quadratic chart makes each conjugated
    # translation affine and each pulled-back equation quadratic.
    n = 6
    phi = [z ^ ((bit(z, 0) & bit(z, 1)) << 5) ^ ((bit(z, 1) & bit(z, 2)) << 4)
           for z in range(64)]
    assert all(phi[phi[z]] == z for z in range(64))
    maps = [[phi[phi[z] ^ v] for z in range(64)] for v in range(64)]
    assert all(all(degree(g, n) <= 1 for g in
                   [encode(bit(x, j) for x in row) for j in range(n)]) for row in maps)
    assert degree(encode(bit(z, 5) for z in phi), n) == 2
    rng = Random(20444)
    xs = variables(n)
    base = xs + [(1 << 64) - 1]
    qs = []
    for _ in range(12):
        qs.append(random_mask(base, rng) & random_mask(base, rng))
    trials = 0
    for q in qs:
        f = encode(bit(q, phi[y]) for y in range(64))
        for v, trans in enumerate(maps):
            for mask in (0, 1, 9, 32, 58):
                for rhs in range(1 if not mask else 2):
                    unweighted = f ^ translate(f, v, n)
                    goal = sum(1 - 2 * bit(unweighted, y) for y in range(64)
                               if dot(y, mask) == rhs)
                    newphase = encode(bit(q, z) ^ bit(q, trans[z]) for z in range(64))
                    pulled = encode(dot(mask, phi[z]) ^ rhs for z in range(64))
                    assert degree(pulled, n) <= 2 and degree(newphase, n) <= 2
                    g = gauss(anf(newphase, n), n) + gauss(anf(pulled ^ newphase, n), n)
                    assert 2 * goal == g
                    trials += 1
    print("quadratic permutation, affine conjugated shifts: flat sign sums", trials)


def check_paired_pin(rng):
    n = 5
    x = variables(n)
    full = (1 << (1 << n)) - 1
    bank = x + [full]
    tests = 0
    for _ in range(512):
        s = rng.randrange(1, 6)
        wires = list(bank)
        for _ in range(s):
            wires.append(random_mask(wires, rng) & random_mask(wires, rng))
        f = random_mask(wires, rng)
        v = rng.randrange(1, 1 << n)
        for a in range(1 << n):
            points = list(range(1 << n))
            for gate in wires[len(bank):]:
                # First surviving parity making this product affine while
                # keeping a and a+v. Existence is tested without using syntax.
                for l in range(1 << n):
                    if dot(l, v):
                        continue
                    keep = [p for p in points if dot(l, a ^ p) == 0]
                    if len(keep) * 2 < len(points):
                        continue
                    columns = [encode(bit(g, p) for p in keep) for g in bank + [gate]]
                    if rank(columns) == rank(columns[:-1]):
                        points = keep
                        break
                else:
                    raise AssertionError("no pin")
            assert a in points and (a ^ v) in points
            assert len(points) >= 1 << (n - s)
            assert len({bit(f, z) ^ bit(f, z ^ v) for z in points}) == 1
            tests += 1
    print("pair-preserving affine restriction checks:", tests)


def check_adaptive_cell(rng):
    """At D=(q+1)r, reserve the invariant direction before polar extension."""
    tests = 0
    for q, r in ((0, 5), (1, 2), (1, 4), (2, 2), (2, 3), (3, 2)):
        dim = (q + 1) * r
        v = 1 << (dim - 1)
        base = quadratics(dim - 1)
        for _ in range(32):
            # These are the restricted prefix forms in the complement.
            forms = [random_mask(base, rng) for _ in range(q)]
            labels = vector_map(forms, dim - 1)
            x = rng.randrange(v)
            sub = [0]
            for j in range(r - 1):
                polar_space = [
                    u for u in range(v)
                    if all(labels[x] ^ labels[x ^ u] ^ labels[x ^ w] ^ labels[x ^ u ^ w] == 0
                           for w in sub)
                ]
                assert len(polar_space) >= 1 << (dim - 1 - q * j)
                basis = span_basis(sub)
                complement = []
                for a in polar_space:
                    if rank(basis + [a]) > len(basis):
                        basis.append(a)
                        complement.append(a)
                assert len(complement) >= 2 * q + 1
                solutions = [u for u in sums(complement) if labels[x ^ u] == labels[x]]
                assert len(solutions) >= 2 and len(solutions) % 2 == 0
                sub += [w ^ solutions[1] for w in sub]
                assert all(labels[x ^ u] == labels[x] for u in sub)
            sub += [w ^ v for w in sub]
            assert len(set(sub)) == 1 << r and rank(sub) == r
            assert all(labels[(x ^ w) % v] == labels[x] for w in sub)
            tests += 1
    print("adaptive cells at D=(q+1)r:", tests)


def main():
    assert "error" in sys.warnoptions
    assert sys.dont_write_bytecode and __debug__
    cap = resource.getrlimit(resource.RLIMIT_AS)[0]
    assert 0 < cap <= 1048576 * 1024
    assert os.sched_getaffinity(0) == {6}
    assert os.getpriority(os.PRIO_PROCESS, 0) >= 10
    print("CPU 6, nice", os.getpriority(os.PRIO_PROCESS, 0), "address cap", cap)
    rng = Random(200601)
    check_distribution(rng)
    check_cost_two()
    setup_masks()
    check_collisions()
    check_projection()
    check_selector()
    check_bilinear_dual()
    check_small_bias_and_gowers()
    check_prg_ranks()
    check_canonical()
    check_chart()
    check_paired_pin(rng)
    check_adaptive_cell(rng)
    usage = resource.getrusage(resource.RUSAGE_SELF)
    print("PASS peak RSS", usage.ru_maxrss, "KiB, user", round(usage.ru_utime, 3), "s")


if __name__ == "__main__":
    main()
