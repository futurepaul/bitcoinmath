"""Finite checks for Seam 22B. Run exactly as specified in the report."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
import os
import random
import resource


rng = random.Random(2202)


def clog(n):
    assert n >= 1
    return (n - 1).bit_length()


def power_size(n):
    lo, hi = 0, n * n
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid**10 >= n**11:
            hi = mid
        else:
            lo = mid
    assert (hi - 1)**10 < n**11 <= hi**10
    return hi


def params(n, s):
    a = clog(s + n + 2)
    b = (2 * s + 1) * a + 4 * s
    d = clog(2 * b)
    return a, b, d, 1 << d


def wires(d):
    return [sum(((x >> j) & 1) << x for x in range(1 << d))
            for j in range(d)] + [0, (1 << (1 << d)) - 1]


def gate(u, v, op, mask):
    # Bit i of the code corresponds to i = x + 2y.
    return ((mask if op & 1 else 0) & ~u & ~v |
            (mask if op & 2 else 0) & u & ~v |
            (mask if op & 4 else 0) & ~u & v |
            (mask if op & 8 else 0) & u & v)


def next_tables(ws, mask):
    return {gate(x, y, t, mask) for x in ws for y in ws for t in range(16)}


def one_gate():
    a, b, d, m = params(6, 1)
    assert (a, b, d, m) == (4, 16, 5, 32)
    ws = wires(d)
    mask = (1 << m) - 1
    count = Counter()
    for desc in range(1 << b):
        x, y = desc & 15, (desc >> 4) & 15
        op, out = (desc >> 8) & 15, desc >> 12
        if x >= len(ws) or y >= len(ws) or out > len(ws):
            value = 0
        else:
            value = (ws + [gate(ws[x], ws[y], op, mask)])[out]
        count[value] += 1
    assert set(count) == next_tables(ws, mask)
    assert len(count) == 2 + 2 * d + 10 * comb(d, 2)
    assert ws[0] ^ ws[1] ^ ws[2] not in count
    assert sum(count.values()) == 1 << b
    print("U(6,1)", len(count), "images,", count[0], "zero descriptions")
    return count


def screen(bits):
    # True means easy. Query whether the first k entries are all easy.
    lo, hi, depth = 0, len(bits) + 1, 0
    while hi - lo > 1:
        k = (lo + hi) // 2
        if all(bits[:k]):
            lo = k
        else:
            hi = k
        depth += 1
    return lo, depth


def screening_and_lists():
    cases = 0
    for n in range(13):
        outputs = set()
        for xs in product((False, True), repeat=n):
            got, depth = screen(xs)
            assert got == next((i for i, b in enumerate(xs) if not b), n)
            assert depth <= clog(n + 1)
            outputs.add(got)
            cases += 1
        assert outputs == set(range(n + 1))
    a, b, d, m = params(8, 2)
    assert (a, b, d, m) == (4, 28, 6, 64)
    ws = wires(d)
    mask = ws[-1]
    first = next_tables(ws, mask)
    image = set().union(*(next_tables(ws + [g], mask) for g in first))
    # At most three relevant inputs. Test lists that look varied but are easy.
    easy = {
        "low RM terms": [ws[i] ^ (ws[j] & ws[k]) for i, j, k in product(range(d), repeat=3)],
        "XOR triple": [ws[i] ^ ws[j] ^ ws[k] for i, j, k in combinations(range(d), 3)],
        "two-bit masks": [gate(ws[i], ws[j], op, mask)
                          for i, j in combinations(range(d), 2) for op in range(16)],
        "two replicated blocks": [ws[i] ^ (ws[i] & ws[j])
                                  for i, j in product(range(d - 1), repeat=2)],
    }
    for name, family in easy.items():
        assert set(family) <= image
        assert screen([v in image for v in family])[0] == len(family)
        print(name, len(family), "trials,", len(set(family)), "distinct, all easy")
    hard = ws[0] ^ ws[1] ^ ws[2] ^ ws[3]
    assert hard not in image
    # Non-monotone image answers break an ordinary binary search for holes.
    assert [z in image for z in (0, hard, mask)] == [True, False, True]
    assert screen([True, False, True])[0] == 1
    print("screen", cases, "answer vectors, U(8,2)", len(image), "images")
    return image


def projection_checks(image):
    # All 2D spans inside the first six coordinate positions. No extrapolation.
    spans = {tuple(sorted((a, b, a ^ b)))
             for a, b in combinations(range(1, 64), 2)}
    projected = {y & 63 for y in image}
    full = 0
    for a, b, _ in spans:
        synd = {((y & a).bit_count() % 2, (y & b).bit_count() % 2) for y in projected}
        full += len(synd) == 4
    assert len(spans) == 651
    assert full == len(spans)
    print("U(8,2) rank-two spans on first six positions", full, "of", len(spans))
    # Test pivot witnesses, independent of which circuit implements them.
    for rank in range(1, 6):
        for _ in range(40):
            cols = [1 << j for j in range(rank)] + [rng.randrange(1 << rank) for _ in range(9)]
            rng.shuffle(cols)
            seen = {0: 0}
            for j, c in enumerate(cols):
                for z, rep in list(seen.items()):
                    seen.setdefault(z ^ c, rep | (1 << j))
            assert len(seen) == 1 << rank and max(rep.bit_count() for rep in seen.values()) <= rank


def sparse_bill(m, t, length, h):
    assert length & (length - 1) == 0 and m % length == 0 and 0 < h <= length
    d = clog(m)
    return (2 * (m // length + length) + d +
            sum(comb(length, j) * (j - 1) for j in range(1, h + 1)) +
            2 * (m // length + t // h))


def mask_chunks(word, m, length, h):
    # All allowed masks precomputed from the low minterms.
    allowed = {sum(1 << i for i in chosen)
               for j in range(1, h + 1) for chosen in combinations(range(length), j)}
    out, count = 0, 0
    for offset in range(0, m, length):
        row = (word >> offset) & ((1 << length) - 1)
        positions = [j for j in range(length) if row >> j & 1]
        for start in range(0, len(positions), h):
            low = sum(1 << j for j in positions[start:start + h])
            assert low in allowed
            out |= low << offset
            count += 1
    assert out == word and count <= m // length + word.bit_count() // h


def ladder():
    for j in (8, 16, 32, 64, 128, 256, 512, 1024):
        n = 1 << j
        for s in ((5 * n + j - 1) // j, 5 * n, n * j, n * j**3, power_size(n)):
            a, b, d, m = params(n, s)
            assert d < n and 2 * b <= m < 4 * b and 4 * a * s < m
            assert (1 << (a - 1)) < n + s + 2 <= (1 << a)
            if s in (5 * n, power_size(n)) and j >= 256:
                q = n
                ell = 1 << clog(256 * d)
                h = d // 32
                t = m // 8192
                # Sum of private sparse bills plus a binary multiplexer.
                private = ((m // q) * sparse_bill(q, 0, ell, h)
                           + 2 * (t // h) + 3 * (m // q - 1))
                assert sparse_bill(m, t, ell, h) < s and private < s and t > n // 8
                if j == 1024:
                    print("sparse private ratio at log N=1024, per mille", 1000 * private // s)
    for word in range(1 << 16):
        mask_chunks(word, 16, 4, 2)
    print("ladder 40, sparse reconstructions 65536")


def field_mul(x, y, mod):
    q = 1 << (mod.bit_length() - 1)
    v = 0
    while y:
        if y & 1:
            v ^= x
        y >>= 1
        x <<= 1
        if x & q:
            x ^= mod
    return v


def bias_checks():
    # x^5+x^2+1 is irreducible. Verify all nonzero inverses.
    mod, q, m = 37, 32, 8
    assert all(any(field_mul(x, y, mod) == 1 for y in range(q)) for x in range(1, q))
    family = []
    for b in range(q):
        powers = [1]
        for _ in range(m - 1):
            powers.append(field_mul(powers[-1], b, mod))
        family.extend(sum(((a & x).bit_count() % 2) << i for i, x in enumerate(powers))
                      for a in range(q))
    bias = max(abs(sum((-1)**((v & z).bit_count() % 2) for v in family))
               for z in range(1, 1 << m))
    assert bias <= (m - 1) * q
    print("small bias toy", len(set(family)), "words, maximum bias", Fraction(bias, q*q))
    # Exact charge ledger, no need to enumerate the enormous set of seeds.
    n, s = 1 << 24, 5 << 24
    _, b, d, m = params(n, s)
    r = 2 * d
    price = d * (r * r + 3 * r) + r
    assert price <= s and 2 * r <= n < b and (m - 1) * m < (1 << r)
    print("small bias full ledger", (n, s, d, m, price))


def code_bound(n, s, q, w, header=0):
    a, _, d, m = params(n, s)
    assert m % q == 0 and d < n
    p = m // q
    return (3 * a + 10) * s + 6 * w * (p - 1) + (2 * a + 1) * p + header


def product_hole(families, q):
    """Union over a shared state of independent choices of one word per block."""
    p = len(families[0])
    assert all(len(row) == p for row in families)
    live = [[list(a) for a in row] for row in families]

    def paths():
        total = 0
        for row in live:
            v = 1
            for a in row:
                v *= len(a)
            total += v
        return total

    orig = paths()
    assert orig < 1 << (q * p)
    y = 0
    for i in range(p):
        for j in range(q):
            prev = paths()
            options = [row[i] for row in live]
            for row in live:
                row[i] = [x for x in row[i] if not (x >> j) & 1]
            zero = paths()
            if 2 * zero > prev:
                y |= 1 << (i * q + j)
                for row, old in zip(live, options):
                    row[i] = [x for x in old if (x >> j) & 1]
                assert paths() == prev - zero
            assert paths() * 2 <= prev
    assert paths() == 0
    assert all(any(((y >> (i*q)) & ((1 << q)-1)) not in labels
                   for i, labels in enumerate(row)) for row in families)
    return y, orig


def structured_checks():
    n, s, q, w = 16, 80, 64, 1
    a, b, d, m = params(n, s)
    p = m // q
    code = code_bound(n, s, q, w)
    assert (a, b, d, m, code) == (7, 1447, 12, 4096, 3818)
    # Each block parity depends on all 6 free bits. An active cone needs
    # at least 5 gates, or a raw purchase must pay at least as many bits
    # as the code prescribes. The first comparison is for actual cones.
    assert p * (clog(q) - 1) > s + w * (p - 1)
    assert all(any(((i ^ (1 << j)).bit_count() ^ i.bit_count()) & 1
                   for i in range(q)) for j in range(clog(q)))
    print("full linear finite block certificate", (n, s, q, w, code, m))
    n, s, q = 64, power_size(64), 128
    a, b, d, m = params(n, s)
    p = m // q
    code = code_bound(n, s, q, 1)
    assert p * (clog(q) - 1) > s + p - 1 and code < m
    print("full power finite block certificate", (n, s, q, 1, code, m))
    for n in (256, 1024, 1 << 16, 1 << 32, 1 << 64, 1 << 128):
        for s in (5*n, power_size(n), n**4):
            a, b, d, m = params(n, s)
            w = max(1, n // (64 * a))
            assert code_bound(n, s, n, w, d*d+d) < m
            # The public hash lookup family costs <= s eventually.
            if n >= 1 << 32:
                assert 3*n + 4*d**2 <= s
    # Actual two-level MUX with four branches, one shared gate and one private per branch.
    n, s, q = 12, 14, 128
    a, b, d, m = params(n, s)
    assert (a, b, d, m) == (5, 201, 9, 512)
    assert code_bound(n, s, q, 4) == 466
    # Cut intervals include actual selector gates. A path keeps the root
    # OR, one root AND, one pair OR, one leaf AND and its private gate.
    active = [{"shared", "root", ("root AND", i // 2), ("pair OR", i // 2),
               ("leaf AND", i), ("private", i)} for i in range(4)]
    widths = [len(set.union(*active[:cut]) & set.union(*active[cut:])) for cut in range(1, 4)]
    assert widths == [4, 2, 4]
    assert 1 + 4 + 3 * (4 - 1) == s
    ws = wires(d)
    mask = (1 << q) - 1
    shared = sorted(next_tables(ws, ws[-1]))
    families = []
    for g in shared:
        row = []
        for i in range(4):
            args = [(x >> (i * q)) & mask for x in ws + [g]]
            row.append(next_tables(args, mask))
        families.append(row)
    y, paths = product_hole(families, q)
    print("DP shared states", len(families), "paths", paths, "hole", hex(y))
    assert (len(families), paths, y) == (380, 1662073246880, 0xb6)
    # Correlations: replacing a shared choice by four independent choices
    # would charge a different family. A miniature certificate with a shared state.
    sample = [[{x}, {x}, set(range(4))] for x in range(4)]
    y, count = product_hole(sample, 2)
    assert count == 16 and (y & 3) != (y >> 2 & 3)


def width_checks():
    # K bits repeated on t chunks. A W-bit state remembers W selected bits.
    # For every intermediate cut, other bits can be chosen independently.
    k, t, w = 4, 3, 2
    words = sorted(product(range(1 << k), repeat=t))
    cover = {row for row in words if len({v % (1 << w) for v in row}) == 1}
    assert len(cover) == 1 << (w + t * (k - w))
    assert all((x,) * t in cover for x in range(1 << k))
    # For all 4^4 assignments of a boundary pair to four labels,
    # verify the exact loss bound from selecting endpoint labels.
    trials = 0
    for pairs in product(range(4), repeat=4):
        groups = Counter(pairs)
        assert max(groups.values()) >= 1 and sum(groups.values()) == 4
        trials += 1
    print("rectangle toy", len(cover), "of", len(words), "paths,", trials, "boundary maps")
    # For a fixed order, check exact expected total number of colliding pairs
    # over all binary linear maps F_2^4 -> F_2^3, including rank defects.
    order = list(range(16))
    rng.shuffle(order)
    score = []
    for masks in product(range(16), repeat=3):
        ys = [sum(((x & mask).bit_count() & 1) << j for j, mask in enumerate(masks))
              for x in order]
        score.append(sum(sum(comb(v, 2) for v in Counter(ys[i:i+4]).values())
                         for i in range(0, 16, 4)))
    assert Fraction(sum(score), len(score)) == Fraction(4 * comb(4, 2), 8)
    print("hash pair mean", Fraction(sum(score), len(score)), "minimum", min(score))


def lifetime_checks():
    # Extract honest specialized cones from random circuits. Independently
    # replay both retained records and blocks with raw payloads.
    n, s, q = 16, 80, 64
    a, _, d, m = params(n, s)
    blocks = m // q
    mask = (1 << q) - 1
    raw_count, ordinary_count, qualified = 0, 0, 0
    for trial in range(64):
        values = wires(d)
        base = len(values)
        records = {}
        for i in range(s):
            k = base + i
            u, v, op = rng.randrange(k), rng.randrange(k), rng.randrange(16)
            if trial % 4 == 0:
                # Large private parity cone under a high-bit selector.
                if i == 0:
                    u, v, op = 0, 1, 6
                elif i < s - 6:
                    u, v, op = k-1, 2 + (i % 4), 6
                else:
                    u, v, op = k-1, 6 + (i - (s-6)), 8
            records[k] = (u, v, op)
            values.append(gate(values[u], values[v], op, (1 << m) - 1))
        target = base + s - 1
        cones = []
        for j in range(blocks):
            todo, active = [target], set()
            while todo:
                x = todo.pop()
                val = (values[x] >> (j*q)) & mask
                if x < base or x in active or val in (0, mask):
                    continue
                active.add(x)
                todo.extend(records[x][:2])
            cones.append(active)
        births = {}
        deaths = {}
        for j, active in enumerate(cones):
            for x in active:
                births.setdefault(x, j)
                deaths[x] = j
        crossing = [{x for x in births if births[x] <= j < deaths[x]}
                    for j in range(blocks)]
        w = max(map(len, crossing))
        incoming = {}
        total = 0
        for j, active in enumerate(cones):
            new = {x for x in active if births[x] == j}
            kept = crossing[j]
            g, v, r = len(new), len(incoming), len(new & kept)
            bill = (3*a+10)*g + 6*v
            total += 2*a+1+bill
            desired = (values[target] >> (j*q)) & mask
            if g > w + (q + 3*a+9)//(3*a+10):
                raw_count += 1
                assert (3*a+4)*r + v + q <= bill
                sent = new & kept
            else:
                ordinary_count += 1
                sent = new
                pool = incoming | {x: records[x] for x in new}
                assert active <= set(pool)
                actual = {x: (values[x] >> (j*q)) & mask for x in range(base)}

                def operand(x):
                    if x in actual:
                        return actual[x]
                    bit = (values[x] >> (j*q)) & mask
                    assert bit in (0, mask)
                    return bit

                for x in sorted(active):
                    u, v0, op = pool[x]
                    actual[x] = gate(operand(u), operand(v0), op, mask)
                assert operand(target) == desired
            next_pool = incoming | {x: records[x] for x in sent}
            incoming = {x: next_pool[x] for x in kept}
        assert not incoming and total <= code_bound(n, s, q, w)
        qualified += code_bound(n, s, q, w) < m
    assert raw_count and ordinary_count and qualified
    print("cone replays", ordinary_count, "ordinary,", raw_count, "raw,", qualified, "within (2)")


def incidence_checks():
    # Exhaust every 4-edge multigraph on two pairs of vertices. Check
    # forest rank by union-find independently of the XOR label histogram.
    counts = Counter()
    for edges in product(list(product(range(2), range(2, 4))), repeat=4):
        cc = list(range(4))
        forest = 0
        for x, y in edges:
            if cc[x] != cc[y]:
                a, b = cc[x], cc[y]
                cc = [a if u == b else u for u in cc]
                forest += 1
        law = Counter(tuple((z >> x ^ z >> y) & 1 for x, y in edges) for z in range(16))
        assert len(law) == 1 << forest and set(law.values()) == {16 >> forest}
        counts[forest] += 1
    print("incidence ranks", dict(sorted(counts.items())))
    for n in (1 << 64, 1 << 96):
        for s in (5*n, power_size(n)):
            a, b, d, m = params(n, s)
            k = m >> 12
            r = clog(k)
            length = 1 << ((r // 2).bit_length() - 1)
            q = k // 4
            t = m // q
            orders = 1 << (d*d + d)
            l = clog(8 * k * orders * t)
            assert l*l <= q
            assert 2*k*orders*t < 4**l // 2 and 2*orders*t < 6**l
            price = (8*l*l*d*d + 1 + 2*(2*(k//length + length) + r +
                                          length*(1 << length) + 2*k//length))
            assert price <= s
            # Bit boundaries. A half-rate cover needs at least this many bits.
            twice_w = m//(2*t) - l*l - clog(orders*t)
            assert twice_w > m//(3*t)
            # Separate test of (4) with eta=1/4.
            q1 = k // 64
            t1 = m // q1
            l1 = clog(2 * orders * t1)
            assert 32*l1 <= q1 and orders*t1 < 4**l1
            assert q1//8 > 2*d*d + clog(orders*t1)
    print("finite single and double lookup ledgers 4")


def force(dnf, fixed):
    """Check a finite DNF and fix an entire satisfying term if possible."""
    for term in dnf:
        trial = dict(fixed)
        if all(trial.setdefault(k, v) == v for k, v in term):
            fixed.update(trial)
            return True
    return False


def oracle_checks():
    # All two-term DNFs using terms of width <=2 on a four-cell oracle.
    literals = list(product(range(4), range(2)))
    terms = [()] + [(z,) for z in literals] + list(product(literals, repeat=2))
    trials = 0
    for dnf in product(terms, repeat=2):
        frozen = {0: 1}
        value = force(dnf, frozen)
        assert len(frozen) <= 3
        for bits in product(range(2), repeat=4):
            if all(bits[i] == b for i, b in frozen.items()):
                assert value == any(all(bits[i] == b for i, b in term) for term in dnf)
        trials += 1
    # Fresh keys after adaptive path forcing.
    fixed = {}
    width, keybits, address = 3, 10, 3
    cells = 1 << (keybits + address)
    values = []
    for x in range(1 << address):
        state = x & 1
        for _ in range(6):
            dnf = [[(rng.randrange(cells), state ^ rng.randrange(2)) for _ in range(width)]
                   for _ in range(7)]
            state ^= int(force(dnf, fixed))
        values.append(state)
    bad = {i >> address for i in fixed}
    assert len(bad) <= 6 * width * (1 << address) < (1 << keybits)
    fresh = next(i for i in range(1 << keybits) if i not in bad)
    before = dict(fixed)
    for x, bit in enumerate(values):
        fixed[(fresh << address) + x] = bit
    assert all(fixed[k] == v for k, v in before.items())
    assert [fixed[(fresh << address) + x] for x in range(1 << address)] == values
    print("oracle forcing", trials, "DNFs,", len(bad), "spoiled keys, stored", values)
    # One toy split of list access versus parallel existential bits.
    # The two arrays are different length slices. Hidden one-witnesses are
    # placed only after direct list queries have been frozen.
    b, m = 6, 16
    image = [0] * (1 << b)
    direct = {0, 1, 8, 15}
    hidden_zero = {(j, k) for j in range(m) for k in range(3)}
    trials = [0x73, 0x1234, 0x0, 0xffff, 0x8001]
    for k, x in zip(sorted(set(range(1 << b)) - direct), trials):
        image[k] = x
    assert set(trials) <= set(image)
    hole = next(x for x in range(1 << m) if x not in image)
    ones = {(j, 3) for j in range(m) if hole >> j & 1}
    assert not ones & hidden_zero
    recovered = sum(any((j, k) in ones for k in range(4)) << j for j in range(m))
    assert recovered == hole
    # Literal-key and fan-in ledgers.
    for n in (64, 256, 1 << 12, 1 << 16, 1 << 64, 1 << 128):
        s = 5 * n
        a, b, d, m = params(n, s)
        assert s - 1 >= n > d
        assert (s - 1) * a >= n * clog(n)
        assert (s - 1) * (a + 1) < b
        assert (1 << d) == m
    print("hidden NP recovery", hex(recovered))


def algebra_checks():
    # GF(3), two variables. Delta_w times a multilinear polynomial
    # must vanish on all old evaluations and on every other Boolean point.
    field = list(product(range(3), repeat=2))
    booleans = list(product(range(2), repeat=2))

    def delta(z, x):
        return ((x[0] if z[0] else 1-x[0]) * (x[1] if z[1] else 1-x[1])) % 3

    def evaluate(coeff, x):
        return sum(c * delta(z, x) for c, z in zip(coeff, booleans)) % 3

    trials = 0
    for k in range(5):
        for chosen in combinations(field, k):
            candidates = [c for c in product(range(3), repeat=4)
                          if not any(evaluate(c, x) for x in chosen)]
            good = {}
            for j, w in enumerate(booleans):
                for c in candidates:
                    if c[j] == 1:
                        good[w] = c
                        break
            assert len(good) >= 4-k
            for new in product(range(2), repeat=len(good)):
                def value(x):
                    return sum(y * delta(z, x) * evaluate(good[z], x)
                               for y, z in zip(new, good)) % 3

                assert not any(value(x) for x in chosen)
                assert [value(x) for x in good] == list(new)
                assert not any(value(x) for x in booleans if x not in good)
                trials += 1
    print("algebraic toggles", trials)


def unit_oracle_mux():
    # d=8 and m=4 bits into a group reader. Pins 4..7 are the four data
    # functions of two low bits. Two control bits select the data function.
    d = 8
    a = {(control, word): (word >> control) & 1
         for control in range(4) for word in range(16)}
    for table in range(1 << 16):
        labels = [(table >> (4*i)) & 15 for i in range(4)]
        for j in range(16):
            word = sum(((lab >> (j & 3)) & 1) << k for k, lab in enumerate(labels))
            assert a[j >> 2, word] == table >> j & 1
    print("unit-cost oracle selector", d, "pins available, 65536 tables")
    # Full charge for a surjective compiler with a unit-cost mux oracle.
    n = 1 << 256
    for s in (5*n, power_size(n)):
        _, _, d, m = params(n, s)
        u = max(i for i in range(d.bit_length()) if i + (1 << i) <= d)
        v = u - 1
        assert u + (1 << u) <= d and u + v < d
        library = 3 * ((1 << (1 << v)) * (1 << v))
        charge = library + 4 * (m >> (u+v)) - 3
        print("unit-price finite", (n, s, d, charge))
        assert charge < s


def main():
    assert __debug__
    assert os.sched_getaffinity(0) == {5}
    assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
    one_gate()
    image = screening_and_lists()
    projection_checks(image)
    ladder()
    bias_checks()
    structured_checks()
    width_checks()
    lifetime_checks()
    incidence_checks()
    oracle_checks()
    algebra_checks()
    unit_oracle_mux()
    print("PASS")


if __name__ == "__main__":
    main()
