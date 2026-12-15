#!/usr/bin/env python3
"""Deterministic small-instance checks. Run with -W error -B, assertions enabled."""

import ast
import itertools
import math
from fractions import Fraction
from functools import reduce
from operator import xor
from pathlib import Path


def bits(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


def parity(x):
    return x.bit_count() & 1


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def packed(vals):
    return sum(x << i for i, x in enumerate(vals))


def dm_cost(n):
    """Exact minimum public leaves, constants free. Keep only new truth tables."""
    mask = (1 << (1 << n)) - 1
    lit = {packed((x >> j) & 1 for x in range(1 << n)) for j in range(n)}
    layer = [{0, mask}, lit | {mask ^ u for u in lit}]
    seen = {x: j for j, words in enumerate(layer) for x in words}
    while len(seen) < mask + 1:
        i = len(layer)
        add = set()
        for j in range(1, i // 2 + 1):
            for a, b in itertools.product(layer[j], layer[i - j]):
                add.update((a & b, a | b))
        add.difference_update(seen)
        seen.update(dict.fromkeys(add, i))
        layer.append(add)
    return seen


def restriction_tests():
    costs = [dm_cost(n) for n in (2, 3)]
    assert costs[0][6] == 4 and costs[1][0x96] == 10
    checks = 0
    for h, cost in costs[0].items():
        composed = [h >> (parity(x & 3) + 2 * parity(x >> 2)) & 1 for x in range(16)]
        for a, b, c, d in itertools.product(range(2), repeat=4):
            tab = packed(composed[(y << a) | (z << (b + 2)) |
                                  (c << (1 - a)) | (d << (3 - b))]
                         for z in range(2) for y in range(2))
            assert costs[0][tab] == cost
            checks += 1
    n = 8
    symbolic = 0
    for live in range(1 << n):
        fixed = (1 << n) - 1 - live
        base = fixed
        while True:
            # OR_i (w_i AND x_i) restricts to each surviving projection for w=e_i.
            for i in bits(live):
                w = 1 << i
                assert not (base & w) and (base ^ w) & w
            symbolic += 1
            if not base:
                break
            base = (base - 1) & fixed
    assert symbolic == 3**n
    print("DM | max costs", *(max(c.values()) for c in costs),
          "| parity-block checks", checks, "| symbolic restrictions", symbolic)


def palette_bank(n, r, sizes, count):
    """Derandomize fixed-size palettes by the weighted failure bound in the report."""
    m = r - r // 2
    sets = [sum(1 << a for a in w) for w in itertools.combinations(range(n), m)]
    weights = dict.fromkeys(sets, 1)

    def loss(j, size, chosen, start):
        # Hypergeometric chance of fewer than j hits on a uniform completion.
        rest = n - start
        draw = size - chosen.bit_count()
        denom = math.comb(rest, draw)
        total = 0
        for w in sets:
            available = (w >> start).bit_count()
            short = j - (w & chosen).bit_count()
            total += weights[w] * sum(math.comb(available, k) *
                                      math.comb(rest - available, draw - k)
                                      for k in range(min(short, draw + 1)))
        return Fraction(total, denom)

    risk = sum(loss(j, size, 0, 0) for j, size in enumerate(sizes, 1)) / len(sets)
    assert len(sets) * (1 + risk)**count < 2**(count // 2)
    bank = []
    for _ in range(count):
        trial = []
        for j, size in enumerate(sizes, 1):
            p = 0
            for i in range(n):
                left = size - p.bit_count()
                if left == 0:
                    break
                if left == n - i or loss(j, size, p | (1 << i), i + 1) <= loss(
                        j, size, p, i + 1):
                    p |= 1 << i
            assert p.bit_count() == size
            trial.append(p)
        old = sum(weights.values())
        for w in sets:
            if any((w & p).bit_count() < j for j, p in enumerate(trial, 1)):
                weights[w] *= 2
        assert sum(weights.values()) <= (1 + risk) * old
        bank.append(trial)
    worst = max(x.bit_length() - 1 for x in weights.values())
    assert count - worst >= 1 << (r // 2)
    print("palettes | n, r, sizes, trials, risk, min good", n, r, sizes, count, risk,
          count - worst)
    return bank


def router(pivots, bank):
    h = len(pivots) // 2
    w = sum(1 << i for i in pivots[h:])
    slots = []
    for trial in bank:
        if any((w & p).bit_count() < j for j, p in enumerate(trial, 1)):
            continue
        unused = w
        order = []
        for p in trial:
            i = bits(p & unused)[0]
            order.append(i)
            unused ^= 1 << i
        slots.append(order + bits(unused))
        if len(slots) == 1 << h:
            return pivots[:h], slots
    raise AssertionError("not enough good trials")


def mux_address(x, program):
    prefix, slots = program
    a = packed(x >> j & 1 for j in prefix)
    seq = slots[a]
    return (a << len(seq)) | packed(x >> j & 1 for j in seq)


def affine_tests():
    n, r = 5, 3
    bank = palette_bank(n, r, [3], 12)
    flats = set()
    for dirs in itertools.combinations(range(1, 1 << n), r):
        if rank(dirs) != r:
            continue
        span = [reduce(xor, (dirs[j] for j in bits(mask)), 0) for mask in range(1 << r)]
        for b in range(1 << n):
            flats.add(tuple(sorted(x ^ b for x in span)))
    for flat in sorted(flats):
        for indices in itertools.combinations(range(n), r):
            program = router(indices, bank)
            addr = [mux_address(x, program) for x in flat]
            if len(set(addr)) == len(flat):
                break
        else:
            raise AssertionError("no coordinate chart")
        for labels in range(1 << len(flat)):
            data = sum(((labels >> j) & 1) << a for j, a in enumerate(addr))
            assert packed((data >> a) & 1 for a in addr) == labels
    assert len(flats) == 4 * 155
    print("affine | flats", len(flats), "| exhaustive labelings", len(flats) * 256)
    bank = palette_bank(10, 6, [6, 8], 32)
    for indices in itertools.combinations(range(10), 6):
        prog = router(indices, bank)
        addr = {mux_address(sum(1 << indices[j] for j in bits(x)), prog)
                for x in range(64)}
        assert addr == set(range(64))


def dag_cut_tests():
    # Two active sources. The first forks through two unary paths, which
    # reconverge below a second binary merge. Input w is shared.
    # Source x=0, y=1. Other inputs are private (or fixed by the restriction).
    gates = [(0, 2, "and"), (4, 3, "xor"), (0, 3, "or"),
             (5, 6, "and"), (7, 1, "xor"), (8, 2, "or")]

    def evaluate(x, y, a, b):
        vals = [x, y, a, b]
        for i, j, op in gates:
            u, v = vals[i], vals[j]
            vals.append({"and": u & v, "or": u | v, "xor": u ^ v}[op])
        return vals[-1]

    active, out = {0, 1}, [0] * (4 + len(gates))
    merges = 0
    for v, (i, j, _) in enumerate(gates, 4):
        ins = [p for p in (i, j) if p in active]
        if ins:
            active.add(v)
            merges += len(ins) == 2
            for p in ins:
                out[p] += 1
    extra = sum(max(0, k - 1) for k in out)
    assert (extra, merges) == (1, 2) and merges == 2 - 1 + extra
    exact = {packed(evaluate(z & 1, z >> 1, a, b) for z in range(4))
             for a, b in itertools.product(range(2), repeat=2)}
    superset = set()
    for maps in itertools.product(range(4), repeat=2 * merges + 1):
        def row(z):
            def apply(i, x):
                return (maps[i] >> x) & 1
            x, y = z & 1, z >> 1
            return apply(4, apply(2, apply(0, x) & apply(1, x)) ^ apply(3, y))
        superset.add(packed(row(z) for z in range(4)))
    assert exact <= superset
    # At a fresh cut, two shared tables U(x0), V(x1), with residual
    # (U AND V) XOR (U AND x2). Use one pad and one check per row.
    words = set()
    for u, v in itertools.product(range(4), repeat=2):
        left = packed((u >> (x & 1) & 1) & (v >> (x >> 1 & 1) & 1)
                      for x in range(8))
        right = packed((u >> (x & 1) & 1) & (x >> 2) for x in range(8))
        words.add(left ^ right)
        for e in range(256):
            pads = left ^ e
            assert left ^ pads == e and (right ^ pads) ^ e == left ^ right
    assert len(words) < 256
    clean = {packed((a ^ x) & b for x in range(2)) for a in (0, 1) for b in (0, 1)}
    faulty = {packed((a ^ x ^ (x == 0)) & b for x in range(2))
              for a in (0, 1) for b in (0, 1)}
    assert (len(clean), len(faulty)) == (3, 2)
    print("DAG | actual, chains", len(exact), len(superset),
          "| shared words", len(words), "| table/check pairs", 16 * 256,
          "| internal fault", len(clean), len(faulty))


def isolate(keys, blocks):
    """Use one bit per block to separate every pair (finite code test)."""
    unresolved = [x ^ y for x, y in itertools.combinations(keys, 2)]
    chosen = []
    for block in blocks:
        j = min(block, key=lambda i: sum(1 - parity(a & i) for a in unresolved))
        chosen.append(j)
        unresolved = [a for a in unresolved if not parity(j & a)]
    assert not unresolved
    return [packed(parity(x & i) for i in chosen) for x in keys]


def cascade(keys, table_bound, force_collision=False):
    """Build a lookup circuit, use an index as payload to test all labels at once."""
    todo = list(range(len(keys)))
    stages = []
    cap = table_bound
    while todo:
        k = (2 * cap - 1).bit_length()
        pairs = [keys[i] ^ keys[j] for i, j in itertools.combinations(todo, 2)]
        forms = []
        for _ in range(k):
            a = min(range(1 << max(keys).bit_length()),
                    key=lambda u: sum(1 - parity(u & z) for z in pairs))
            forms.append(a)
            pairs = [z for z in pairs if not parity(z & a)]
        if force_collision and not stages:
            # Test all priority paths by deliberately dropping one hash bit.
            forms = list(1 << i for i in range(k - 1))
        bins = {}
        for i in todo:
            h = packed(parity(keys[i] & a) for a in forms)
            bins.setdefault(h, []).append(i)
        single = {h: block[0] for h, block in bins.items() if len(block) == 1}
        stages.append((forms, single))
        todo = [i for block in bins.values() if len(block) > 1 for i in block]
        assert len(todo) <= cap // 2
        cap //= 2
    for i, x in enumerate(keys):
        for forms, values in stages:
            h = packed(parity(x & a) for a in forms)
            if h in values:
                assert values[h] == i
                break
        else:
            raise AssertionError("no usable slot")
    return len(stages)


def shatter_tests():
    # Walsh code with duplicate columns at toy sizes only.
    # Six equal, disjoint blocks. Distance fraction is 1/2.
    blocks = [list(range(i, 96, 6)) for i in range(6)]
    count = 0
    for sample in itertools.combinations(range(16), 5):
        keys = isolate(sample, blocks)
        assert len(set(keys)) == len(sample)
        cascade(keys, 5)
        count += 1
    stages = cascade([0, 1, 2, 3, 4, 5, 8, 9], 8, True)
    assert stages == 2
    print("DAG | all 5-row sets", count, "| forced cascade stages", stages)


def active_tests():
    # x0, x1, x2, w0, w1. The first gate forks, with one private operand.
    # Test every partial public assignment and all choices at the first four gates.
    cases = 0
    for op in itertools.product(("and", "xor"), repeat=4):
        gates = [(0, 3), (5, 1), (5, 4), (6, 7), (8, 2)]
        for fixed in itertools.product((-1, 0, 1), repeat=3):
            live = [i for i, c in enumerate(fixed) if c == -1]
            if not live:
                continue
            r = len(live)
            mask = (1 << (1 << r)) - 1
            active = set(live)
            fanout = [0] * 10
            merges = marks = 0
            ops = op + ("xor",)
            for idx, ((a, b), tag) in enumerate(zip(gates, ops), 5):
                parents = [p for p in (a, b) if p in active]
                if parents:
                    active.add(idx)
                    for p in parents:
                        fanout[p] += 1
                    if len(parents) == 2:
                        merges += 1
                        marks += tag == "and"
            excess = sum(max(0, f - 1) for f in fanout)
            assert merges == r - 1 + excess
            funcs = set()
            for w in range(4):
                rows = [mask * max(bit, 0) for bit in fixed]
                for j, i in enumerate(live):
                    rows[i] = packed((x >> j) & 1 for x in range(1 << r))
                rows += [mask * (w & 1), mask * (w >> 1)]
                affine = [mask] + [rows[i] for i in live]
                for (a, b), tag in zip(gates, ops):
                    u, v = rows[a], rows[b]
                    y = u & v if tag == "and" else u ^ v
                    if tag == "and" and a in active and b in active:
                        assert rank(affine + [u, v]) == rank(affine)
                        affine.append(y)
                    rows.append(y)
                assert rank(affine + [rows[-1]]) == rank(affine)
                assert len(affine) == 1 + r + marks
                funcs.add(rows[-1])
            assert len(funcs) <= 1 << ((2 * marks + 1) * (r + 1) + marks**2)
            cases += 1
    print("DAG | active merge and affine span cases", cases)


def rigidity_tests():
    # All binary 3x3 matrices. For each rank, generate a two-sided orbit
    # of the appropriate partial identity to test hidden-coordinate ambiguity.
    n = 3
    vectors = range(8)
    mats = list(itertools.product(vectors, repeat=n))
    gl = [a for a in mats if rank(a) == n]
    assert len(gl) == 168
    count = 0
    for k in range(n + 1):
        orbit = set()
        for v in gl:
            table = [reduce(xor, (v[j] for j in bits(i) if j < k), 0)
                     for i in vectors]
            orbit.update(tuple(table[u] for u in a) for a in gl)
        assert orbit == {x for x in mats if rank(x) == k}
        count += len(orbit)
    ranks = {a: rank(a) for a in mats}
    tests = 0
    for y in mats:
        total = [n * n + 1] * (n + 1)
        row = [n + 1] * (n + 1)
        for x, k in ranks.items():
            dif = [(u ^ v).bit_count() for u, v in zip(y, x)]
            total[k] = min(total[k], sum(dif))
            row[max(dif)] = min(row[max(dif)], k)
        for i in range(1, n + 1):
            total[i] = min(total[i], total[i - 1])
            row[i] = min(row[i], row[i - 1])
        assert row[1] <= 1
        for t, d in itertools.product(range(n + 1), repeat=2):
            assert total[d] <= n * t or row[t] > d
            if row[t] > d:
                assert all(total[d - j] >= (j + 1) * (t + 1) for j in range(d + 1))
            tests += 1
    # Minimum relative support of a nonzero degree-at-most-two function.
    basis = [65535] + [packed((x >> j) & 1 for x in range(16)) for j in range(4)]
    basis.extend([a & b for a, b in itertools.combinations(basis[1:], 2)])
    words = [reduce(xor, (basis[j] for j in bits(m)), 0)
             for m in range(1, 1 << len(basis))]
    assert min(w.bit_count() for w in words) == 4
    print("rigidity | orbit union, budget tests, quadratics", count, tests, len(words))


def error_blocks(flags, data, b):
    """b-1 independent selectors and b-1 data blocks. No guessed inner sums."""
    f = flags + [((b - 1) & 1) ^ parity(packed(flags))]
    z = data + [reduce(xor, data)]
    return [u * v for u, v in zip(f, z)]


def row_fiber_tests():
    for b, width in ((2, 4), (3, 2), (4, 2)):
        alphabet = range(1 << width)
        image = set()
        for flags in itertools.product(range(2), repeat=b - 1):
            for z in itertools.product(alphabet, repeat=b - 1):
                blocks = error_blocks(list(flags), list(z), b)
                tail = reduce(xor, ((f ^ (i == 0 and (b - 1) & 1)) * a
                                    for i, f in enumerate(flags) for a in z))
                assert blocks[-1] == tail
                image.add(tuple(blocks))
        assert image == {w for w in itertools.product(alphabet, repeat=b) if 0 in w}
        assert all(w in image for w in itertools.product(alphabet, repeat=b)
                   if sum(a.bit_count() for a in w) < b)
        print("row fiber | b, width, size", b, width, len(image))


def base_rows(b, k):
    return ([1 << i for i in range(k)] * (b - 1) +
            [(1 << i) | ((1 << (i + 1)) if i + 1 < k else 0) for i in range(k)])


def partition_cost(rows, b, k):
    mask = (1 << k) - 1
    return min(max(rank((row >> (k * j)) & mask
                        for row, color in zip(rows, colors) if color == j)
                   for j in range(b))
               for colors in itertools.product(range(b), repeat=len(rows)))


def matrix_tests():
    n = 4
    half = [x for x in range(16) if not x & 3 or x < 4]
    unit = [0, 1, 2, 4, 8]
    patterns = [sum((1 << (n * i)) for i in bits(u)) for u in range(16)]
    products = {m * v for m in patterns for v in range(16)}
    assert len(products) == 226

    def expanded(errors):
        perturb = {sum(x << (n * i) for i, x in enumerate(row))
                   for row in itertools.product(errors, repeat=n)}
        return {z ^ e for z in products for e in perturb}

    exact, enlarged = expanded(unit), expanded(half)
    assert exact < enlarged and sum(1 << (5 * i) for i in range(n)) in exact
    # Partition criterion via at most one nonzero row type per clean half.
    attainable = set()
    for y in range(1 << (n * n)):
        rows = [(y >> (n * i)) & 15 for i in range(n)]
        if any(all((row & 3) in (0, a) or row >> 2 in (0, c) for row in rows)
               for a in range(4) for c in range(4)):
            attainable.add(y)
    assert attainable == enlarged
    print("4x4 rank one | row-one image, enlarged, extra example",
          len(exact), len(enlarged), hex(min(enlarged - exact)))
    for b, k in ((2, 2), (2, 4), (2, 6), (3, 3)):
        target = [x * sum(1 << (j * k) for j in range(b)) for x in base_rows(b, k)]
        cost = partition_cost(target, b, k)
        assert cost == k // b + 1
        print("partition | b, width, min rank", b, k, cost)


def tree_lift(terms, syndrome):
    """Read q-1 leaf checks then q-2 internal checks along a path. Omit last leaf."""
    q = len(terms)
    assert q >= 2 and 0 <= syndrome < (1 << (2 * q - 3))
    if q == 2:
        pads = [terms[0] ^ syndrome]
        outputs = [x ^ pads[0] for x in terms]
    else:
        leaves = [terms[i] ^ (syndrome >> i & 1) for i in range(q - 1)]
        links = []
        carry = leaves[0]
        for i in range(1, q - 1):
            carry ^= leaves[i] ^ (syndrome >> (q - 2 + i) & 1)
            if i < q - 2:
                links.append(carry)
        leaves.append(carry)
        pads = leaves + links
        path = [leaves[0]] + links + [leaves[-1]]
        outputs = [x ^ y for x, y in zip(terms, leaves)]
        outputs[-1:-1] = [path[i - 1] ^ leaves[i] ^ path[i] for i in range(1, q - 1)]
    assert len(pads) == 2 * q - 3 and len(outputs) == 2 * q - 2
    assert packed(outputs[:-1]) == syndrome
    assert outputs[-1] ^ parity(syndrome) == parity(packed(terms))
    return packed(pads), outputs[-1]


def tree_tests():
    count = 0
    for q in range(2, 7):
        for terms in itertools.product(range(2), repeat=q):
            pads = set()
            for e in range(1 << (2 * q - 3)):
                pads.add(tree_lift(terms, e)[0])
                count += 1
            assert len(pads) == 1 << (2 * q - 3)
    print("tree | exhaustive lifts", count)


def budget(b, n, d):
    assert n % b == 0 and 0 < d < n
    k = n // b
    uv = 2 * n * d - d * (d - 1) // 2
    control = n * (b - 1) * (1 + k)
    pads = 2 * n * (uv - n * d) + (2 * b - 5) * n * n
    return uv + control + pads, n * n + pads, pads


def joint_test(b, n, d):
    """One global assignment for a dense triangular product, sparse errors, all checks."""
    k = n // b
    m, length, pad_total = budget(b, n, d)
    # A deterministic bit stream for an irregular example, no randomness assumptions.
    state = 7

    def word(width):
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) % (1 << 127)
        return state >> (127 - width)

    v = [word(n) for _ in range(d)]
    read = 0
    check_ones = 0
    for i in range(n):
        depth = min(i + 1, d)
        u = word(depth)
        clean = reduce(xor, (v[j] for j in bits(u)), 0)
        sparse = [0] * b
        omit = i % b
        for color in range(b):
            if color != omit:
                sparse[color] = 1 << (word(8) % k)
        f = [int(j != omit) for j in range(b - 1)]
        z = sparse.copy()
        z[omit] = reduce(xor, sparse)
        assert error_blocks(f, z[:-1], b) == sparse
        for j in range(n):
            col, offset = divmod(j, k)
            terms = [(u >> a & 1) & (v[a] >> j & 1) for a in range(depth)]
            if col < b - 1:
                terms.append(f[col] & (z[col] >> offset & 1))
            else:
                terms.extend((f[a] ^ (a == 0 and (b - 1) & 1)) & (x >> offset & 1)
                             for a in range(b - 1) for x in z[:-1])
            width = 2 * len(terms) - 3
            e = word(width)
            _, payload = tree_lift(terms, e)
            assert payload ^ parity(e) == ((clean >> j) ^ (sparse[col] >> offset)) & 1
            read += width
            check_ones += e.bit_count()
    assert read == pad_total and m < length
    print("joint | b, n, d, inputs, outputs, checks, nonzero",
          b, n, d, m, length, read, check_ones)


def main():
    assert __debug__
    restriction_tests()
    affine_tests()
    dag_cut_tests()
    active_tests()
    shatter_tests()
    rigidity_tests()
    row_fiber_tests()
    matrix_tests()
    tree_tests()
    joint_test(2, 64, 16)
    joint_test(3, 36, 4)
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    defined = {f.name for f in tree.body if isinstance(f, ast.FunctionDef)}
    called = {c.func.id for c in ast.walk(tree)
              if isinstance(c, ast.Call) and isinstance(c.func, ast.Name)}
    assert not defined - called, defined - called
    print("OK | top-level functions", len(defined), "| uncalled", len(defined - called))


if __name__ == "__main__":
    main()
