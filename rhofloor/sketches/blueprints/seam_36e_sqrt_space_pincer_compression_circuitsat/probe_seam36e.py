if not __debug__: raise RuntimeError("Seam 36E needs active assertions")

# Exact finite checks, independent of the asymptotic existence claims.
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
import os
import resource


def bit(x, j):
    return (x >> j) & 1


def translate(x, a, size):
    return sum(bit(x, j ^ a) << j for j in range(size))


def postorder(h):
    def visit(path):
        if len(path) == h + 2:
            return
        yield from visit(path + "0")
        yield from visit(path + "1")
        yield path
    return tuple(visit(""))


def split(word, h):
    return word >> h, word % (1 << h)


def reference(table, h):
    values = {format(i, "0%db" % (h + 2)): split(i // 2, h)[i % 2]
              for i in range(1 << (h + 2))}
    for p in postorder(h):
        y = (values[p + "0"] << h) | values[p + "1"]
        if y not in table:
            return p, y
        values[p] = table.index(y)
    raise AssertionError("a stop must exist")


def check_guess(table, h, p, y, left):
    if y in table:
        return "preimage"
    roots = [(p + str(i), v) for i, v in enumerate(split(y, h))]
    names = [p[:j] + "0" for j, c in enumerate(p) if c == "1"]
    roots.extend(zip(names, left, strict=True))
    while roots:
        path, label = roots.pop()
        if len(path) == h + 2:
            expected = split(int(path[:-1], 2), h)[int(path[-1])]
            if expected != label:
                return "leaf"
        else:
            pair = table[label]
            if pair in table[:label]:
                return "nonminimal"
            roots.extend((path + str(i), v)
                         for i, v in enumerate(split(pair, h)))
    return "valid"


def history_tests():
    cases = Counter()
    for h in (1, 2):
        size = 1 << h
        tables = product(range(4), repeat=2) if h == 1 else (
            (0, 1, 2, 3), (0, 0, 1, 1), (0, 1, 4, 0), (3, 2, 1, 0),
            (0, 1, 9, 2), (15, 15, 15, 15))
        for table in tables:
            valid = []
            for p in postorder(h):
                for y in range(size * size):
                    for labels in product(range(size), repeat=p.count("1")):
                        status = check_guess(table, h, p, y, labels)
                        cases[status] += 1
                        if status == "valid":
                            valid.append((p, y))
            assert valid == [reference(table, h)]
            # A multivalued unary selector is allowed to keep any one hole.
            assert any(y not in table for y in range(size * size))
    assert all(cases[k] for k in ("preimage", "leaf", "nonminimal", "valid"))
    holes = set(range(4)) - {0, 3}
    assert holes == {1, 2} and (1 | 2) not in holes
    print("histories", dict(sorted(cases.items())))


def arity_test():
    # All three-variable, one-gate circuits over constants, input pins,
    # binary truth codes and ordered oracle calls with arity through three.
    signals = (0, 255, 170, 204, 240)
    masks = {}
    for r in range(1, 4):
        pins = [tuple(sum(bit(pin, row) << j for j, pin in enumerate(order))
                      for row in range(8))
                for order in product(signals, repeat=r)]
        for table in range(1 << (1 << r)):
            words = {sum(bit(table, addr) << row for row, addr in enumerate(index))
                     for index in pins}
            masks[r, table] = sum(1 << word for word in words)
    binary = 0
    for code in range(16):
        binary |= masks[2, code]
    assert binary.bit_count() == 38
    tested = largest = 0
    for a, b, c in product(range(4), range(16), range(256)):
        image = binary | masks[1, a] | masks[2, b] | masks[3, c]
        largest = max(largest, image.bit_count())
        unused = ((1 << 256) - 1) ^ image
        assert unused
        first_hole = (unused & -unused).bit_length() - 1
        assert not bit(image, first_hole)
        # The extra slice does not change the old calculation.
        longer = first_hole << 8
        assert sum(bit(longer, 8 + row) << row for row in range(8)) == first_hole
        tested += 1
    print("all short oracles and largest one-gate menu", tested, largest)


def lookup_test():
    # Two buckets, four slots each. Independently chosen name references and
    # copies. A defect must be visible even when the wrong slot is never read.
    layouts = good = bad_flags = error_cases = requests = 0
    for a, b, c, d in product(range(4), repeat=4):
        refs = (0, 1, a, b, 2, 3, c, d)
        layouts += 1
        incident = [{z // 4 for z, ref in enumerate(refs) if ref == x}
                    for x in range(4)]
        hall_fail = any(
            1 <= cells.bit_count() <= 2 and
            buckets.bit_count() < cells.bit_count() and
            all(not bit(cells, x) or bit(buckets, z // 4)
                for z, x in enumerate(refs))
            for cells in range(16) for buckets in range(4))
        independent = all(any(a != b for a in incident[x] for b in incident[y])
                          for x, y in combinations(range(4), 2))
        assert hall_fail == (not independent)
        good += independent
        bad_flags += hall_fail
        for data in range(16):
            truth = tuple((x << 1) | bit(data, x) for x in refs)
            for position, replacement in product(range(8), repeat=2):
                copy = list(truth)
                copy[position] = replacement
                witness = any(
                    bit(1 << x, refs[z]) and copy[z] != (x << 1 | bit(data, x))
                    for x in range(4) for z in range(8))
                assert witness == (tuple(copy) != truth)
                error_cases += 1
            if hall_fail:
                continue
            # Second address determined by the first guessed bit.
            obtainable = {frozenset((truth[i], truth[j]))
                          for i in range(4) for j in range(4, 8)}
            for x, a, b in product(range(4), range(2), range(2)):
                y = (x + 2 * a) % 4
                query = {2 * x + a, 2 * y + b}
                success = any(query <= pair for pair in obtainable)
                assert success == (a == bit(data, x) and b == bit(data, y))
                requests += 1
    assert (layouts, good, bad_flags) == (256, 144, 112)
    print("layout, matchable, failed, copies, adaptive",
          layouts, good, bad_flags, error_cases, requests)


def lookup_scale():
    # At full capacity four slots for four cells cannot handle every pair
    # with only two buckets. Add a second complete permutation.
    good = bad = decoded = 0
    for p in permutations(range(4)):
        slots = (0, 1, p[0], p[1], 2, 3, p[2], p[3])
        valid = all((x in slots[:4] and y in slots[4:]) or
                    (x in slots[4:] and y in slots[:4])
                    for x, y in combinations(range(4), 2))
        good += valid
        bad += not valid
        for data in range(16):
            values = [2 * x + bit(data, x) for x in slots]
            for start in (0, 4):
                # Generate one low truth-function index per high part and digit.
                names = [[sum(bit(values[start + 2 * hi + lo], d) << lo
                              for lo in range(2)) for hi in range(2)]
                         for d in range(3)]
                for z in range(4):
                    ans = sum(bit(names[d][z // 2], z % 2) << d
                              for d in range(3))
                    assert ans == values[start + z]
                    decoded += 1
            if valid:
                obtainable = {frozenset((i, j)) for i in values[:4] for j in values[4:]}
                for x, a, b in product(range(4), range(2), range(2)):
                    y = (x + 2 * a) % 4
                    can = any({2 * x + a, 2 * y + b} <= pair for pair in obtainable)
                    assert can == (a == bit(data, x) and b == bit(data, y))
    assert (good, bad) == (20, 4)
    print("doubled layouts, matchable, failed, decoded", good + bad, good, bad, decoded)


# GF(4) in the basis 1,w with w^2 = w+1. All encodings integral.
def multiply(x, y):
    ans = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return ans ^ (7 if ans & 4 else 0)


def interpolate(table, weights):
    ans = 0
    for i, weight in enumerate(weights):
        if bit(table, i):
            ans ^= weight
    return ans


def interpolation():
    checks = flips = 0
    for m in range(1, 4):
        for point in product(range(4), repeat=m):
            weights = []
            for a in range(1 << m):
                w = 1
                for i, z in enumerate(point):
                    w = multiply(w, z ^ (1 - bit(a, i)))
                weights.append(w)
            assert sum(bool(w) for w in weights) == 1 << sum(z > 1 for z in point)
            for table in range(1 << (1 << m)):
                result = interpolate(table, weights)
                if all(z < 2 for z in point):
                    assert result == bit(table, sum(z << i for i, z in enumerate(point)))
                for i, w in enumerate(weights):
                    assert (interpolate(table ^ (1 << i), weights) ^ result) == w
                    flips += 1
                checks += 1
            if m > 1:
                for i in range(1 << (m - 1)):
                    expect = 1
                    for j, z in enumerate(point[:-1]):
                        expect = multiply(expect, z ^ (1 - bit(i, j)))
                    assert weights[i] ^ weights[i + (1 << (m - 1))] == expect
    print("GF(4) table evaluations and bit flips", checks, flips)


def kernels(labels, width):
    counts = [Counter(x % (1 << j) for x in labels) for j in range(width + 1)]
    return [{x: F(counts[j + 1][x + (1 << j)], count)
             for x, count in counts[j].items()} for j in range(width)]


def couple(left, right, target, width):
    # Grow both strings in physical bank order, with the prescribed XOR.
    lp = kernels(left, width)
    rp = kernels(right, width)
    law = {(0, 0): F(1)}
    for j in range(width):
        nxt = defaultdict(F)
        for (x, y), weight in law.items():
            p, q = lp[j][x], rp[j][y]
            apart = bit(target, j)
            joint = max(F(0), p + q - 1) if apart else min(p, q)
            pairs = ((0, 0, 1 - p - q + joint), (1, 0, p - joint),
                     (0, 1, q - joint), (1, 1, joint))
            error = sum(mass for a, b, mass in pairs if a ^ b != apart)
            assert error == (abs(p + q - 1) if apart else abs(p - q))
            assert error <= abs(p - F(1, 2)) + abs(q - F(1, 2))
            for a, b, mass in pairs:
                assert mass >= 0
                if mass:
                    nxt[x + (a << j), y + (b << j)] += weight * mass
        law = nxt
    row = Counter()
    col = Counter()
    for (x, y), w in law.items():
        row[x] += w
        col[y] += w
    assert row == {x: F(1, len(left)) for x in left}
    assert col == {y: F(1, len(right)) for y in right}
    return law


def biases(labels, width):
    return [sum((abs(kernel[x % (1 << j)] - F(1, 2))
                 for x in labels), F(0)) / len(labels)
            for j, kernel in enumerate(kernels(labels, width))]


def coupling_tests():
    count = checked = 0
    width = 4
    full = set(range(16))
    choices = (full, full - {0}, full - {3, 4}, full - {1, 4, 6, 8},
               set(range(8)), {0, 15})
    for left, right in product(choices, repeat=2):
        bound = sum(biases(left, width) + biases(right, width), F(0)) / width
        laws = {t: couple(left, right, t, width) for t in range(16)}
        count += len(laws)
        for target in range(16):
            errors = [F(0)] * width
            for a in range(width):
                shifted = translate(target, a, width)
                for (x, y), mass in laws[shifted].items():
                    wrong = translate(x ^ y, a, width) ^ target
                    for j in range(width):
                        if bit(wrong, j):
                            errors[j] += mass / width
            assert max(errors) <= bound
            checked += width
    # Dropping the translation is unsound for a pointwise guarantee.
    half = set(range(8))
    law = couple(half, half, 8, width)
    assert all(bit(x ^ y ^ 8, 3) for x, y in law)
    assert sum(biases(half, width), F(0)) * 2 / width == F(1, 4)
    print("coupling laws and averaged row bounds", count, checked)


def projection(side, width, banks):
    tags = [Counter((x >> (j * width)) % (1 << width) for x in side)
            for j in range(banks)]
    common = [{v for v, cnt in tab.items() if (cnt << (2 * width)) >= len(side)}
              for tab in tags]
    keep = [x for x in side if all((x >> (j * width)) % (1 << width) in labels
                                   for j, labels in enumerate(common))]
    assert (len(side) - len(keep)) << width <= banks * len(side)
    # The unused high bit is a constrained future coordinate.
    projections = [{(x >> (j * width)) % (1 << width) for x in keep}
                   for j in range(banks)]
    capacity = 2
    for proj in projections:
        capacity *= len(proj)
    assert capacity >= len(keep)
    j = max(range(banks), key=lambda i: len(projections[i]))
    assert len(projections[j]) ** banks * 2 >= len(keep)
    return j, projections[j], len(side) - len(keep)


def nested_products():
    width, banks = 4, 3
    def make(side):
        # A future parity depends on multiple banks. Insert a rare label.
        base = {x | (((x & (0x5a5 if side else 0x369)).bit_count() % 2) << 12)
                for x in range(4096) if (x & 15) != side}
        return base | {side}
    trials = trimmed = 0
    for target in range(16):
        left, right = make(0), make(1)
        layouts = []
        for a in (0, 1, 3):
            i, lx, dl = projection(left, width, banks)
            j, ry, dr = projection(right, width, banks)
            trimmed += dl + dr
            assert len(lx) >= 15 and len(ry) >= 15
            t = translate(target, a, width)
            law = couple(lx, ry, t, width)
            # At this small scale a single rare point can pass the fraction
            # cutoff in round two. Prefer the largest fibers among ties.
            lc = Counter((v >> (4 * i)) & 15 for v in left)
            rc = Counter((v >> (4 * j)) & 15 for v in right)
            x, y = min(law, key=lambda xy: ((xy[0] ^ xy[1] ^ t).bit_count(),
                                            -lc[xy[0]] * rc[xy[1]]))
            new_left = {v for v in left if (v >> (i * width)) % 16 == x}
            new_right = {v for v in right if (v >> (j * width)) % 16 == y}
            assert len(new_left) * 256 >= len(left)
            assert len(new_right) * 256 >= len(right)
            left, right = new_left, new_right
            layouts.append((i, j, a))
        for l, r in product(left, right):
            masks = [translate(((l >> (4 * i)) ^ (r >> (4 * j))) & 15, a, 4)
                     for i, j, a in layouts]
            z, w, v = masks
            assert ((z & w) | (z & v) | (w & v)) == target
            trials += 1
    assert trimmed and trials
    print("nested-product completions and rare points pruned", trials, trimmed)


def product_obstruction():
    # One pair of two-bit banks. A target is missing for 3/4 of joint
    # assignments. Any product avoiding that target has at most four points.
    total = maximum = 0
    for target in range(4):
        avoid = {(x, y) for x, y in product(range(4), repeat=2) if x ^ y != target}
        assert len(avoid) == 12
        for a, b in product(range(1, 16), repeat=2):
            rectangle = {(x, y) for x, y in product(range(4), repeat=2)
                         if bit(a, x) and bit(b, y)}
            if rectangle <= avoid:
                maximum = max(maximum, len(rectangle))
                assert a.bit_count() + b.bit_count() <= 4
                total += 1
    assert maximum == 4
    print("tiny avoiding rectangles and maximum area", total, maximum)


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            pivot = v.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = v
                break
            v ^= basis[pivot]
    return len(basis)


def support_cost():
    # Four seeds read the two banks, with a translation of 0 or 1.
    # Each image has length 4. The eight oracle bits are the free variables.
    images = [{translate(x >> off, a, 4) for off in (0, 4) for a in (0, 1)}
              for x in range(256)]
    blocked = [{x for x, out in enumerate(images) if y in out} for y in range(16)]
    assert sum(map(len, blocked)) <= 4 * 256
    assert min(map(len, blocked)) <= 64
    mono = [[sum(1 << x for x in range(256) if x & m == m)
             for m in range(256) if m.bit_count() <= d] for d in range(5)]
    costs = Counter()
    for hits in blocked:
        z = sum(1 << x for x in hits)
        for d, terms in enumerate(mono):
            assert len(terms) == sum(comb(8, i) for i in range(d + 1))
            if rank(t & z for t in terms) < len(terms):
                costs[d] += 1
                break
    assert sum(costs.values()) == 16 and min(costs) >= 2
    # A nonzero top monomial has odd parity on every fiber.
    top_checks = 0
    for polynomial in range(1, 1 << 16):
        top = max((j for j in range(16) if bit(polynomial, j)), key=int.bit_count)
        truth = polynomial
        for shift, mask in ((1, 0x5555), (2, 0x3333), (4, 0x0f0f), (8, 0x00ff)):
            truth ^= (truth & mask) << shift
        for b in range(16):
            if top & b:
                continue
            assert sum(bit(truth, a | b) for a in range(16) if a & top == a) % 2 == 1
            top_checks += 1
    print("support minima by degree and top-monomial fibers", dict(costs), top_checks)


def adaptive_probes():
    # Proof and random seed together fix a decision tree of depth two.
    # Compare it on a raw table and each modified table. This checks that
    # even the transition into the second probe is charged to the right bank.
    def run(x, first, zero, one, accept):
        a = bit(x, first)
        second = (zero, one)[a]
        return bit(accept, 2 * a + bit(x, second)), {first // 2, second // 2}
    trees = list(product(range(4), range(4), range(4), range(16)))
    comparisons = 0
    for x in range(16):
        for target in range(4):
            if target in (x % 4, x // 4):
                continue
            for tree in trees:
                ok, touched = run(x, *tree)
                losses = 0
                for bank in range(2):
                    modified = (x & ~(3 << (2 * bank))) | (target << (2 * bank))
                    other, _ = run(modified, *tree)
                    assert ok == other or bank in touched
                    losses += ok - other
                    comparisons += 1
                assert losses <= len(touched)
    # A sharp one-bank-vs-none example for the coupling inequality alone.
    # Uniformly choose a bank and reject precisely if it carries the target.
    for b in range(2, 11):
        assert b * (1 - F(b - 1, b)) == 1
    print("coupled adaptive probe comparisons", comparisons)


def scale_tests():
    assert F(4, 2048) < F(1, 16) ** 2
    literal = comm = endpoint = 0
    for i in range(1, 10):
        for k in (1, 2, 4, 7):
            multiplier = i + 1
            offset = i + 14 + multiplier.bit_length()
            for n in range(2, 162):
                floor_log = n.bit_length() - 1
                t = k * n - floor_log + offset
                assert multiplier * (1 << (k * n + i + 12)) <= t * (1 << t)
                literal += 1
                if n >= 64:
                    for c in (-3, 0, 7):
                        r = k * n - floor_log + c
                        raw = sum(j * (1 << j) for j in range(1, r + 1))
                        assert raw == (r - 1) * (1 << (r + 1)) + 2
                        ratio = F(r * (1 << r), (1 << (k * n + c)))
                        assert F(k, 2) <= ratio <= 4 * k
                        endpoint += 1
                assert (1 << n) * (1 << (2 * n + 1)) < 16 ** (n + 1)
            for a in range(4):
                for n in range(16, 161):
                    b = 1 << (n // 8)
                    t = k * n + a * (n + 1).bit_length() + offset + 8
                    cost = multiplier * (n + 2) ** a * (1 << (k * n))
                    assert (cost + 2 * (2 * n + 1) * b) << (i + 18) <= (1 << t)
                    comm += 1
    # Test the conditional binomial tail and the exponent boundary.
    moments = 0
    for q in range(3, 38, 2):
        for p in (F(1, 4), F(2, 5), F(7, 16)):
            tail = sum(comb(q, j) * p ** j * (1 - p) ** (q - j)
                       for j in range((q + 1) // 2, q + 1))
            assert tail ** 2 <= (4 * p * (1 - p)) ** q
            moments += 1
    for d in (F(1), F(5, 4), F(3, 2), F(7, 4), F(199, 100)):
        # K=4, R=2, choose intermediate a,b with bd/2 < a.
        a = (2 + 4 / d) / 2
        b = (a + 4 / d) / 2
        assert 2 < a < b < 4 / d and b * d / 2 < a
    for z in range(12, 37):
        d = F(z, 12)
        assert (2 - d / 2 > d) == (d < F(4, 3))
        assert (4 > d * 2) == (d < 2)
    print("path, communication, endpoint, tail checks", literal, comm, endpoint, moments)


def main():
    assert 0 < resource.getrlimit(resource.RLIMIT_AS)[0] <= 1048576 * 1024
    assert os.sched_getaffinity(0) == {7}
    assert os.getpriority(os.PRIO_PROCESS, 0) >= 10
    history_tests()
    arity_test()
    lookup_test()
    lookup_scale()
    interpolation()
    coupling_tests()
    nested_products()
    product_obstruction()
    support_cost()
    adaptive_probes()
    scale_tests()
    print("Seam 36E checks passed")


if __name__ == "__main__":
    main()
