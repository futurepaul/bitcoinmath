"""Finite exact witnesses for Seam 83N. Run standalone with Python 3."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod
from collections import Counter
from copy import deepcopy


def equal(x, y):
    if x != y:
        raise ValueError((x, y))


def nodes(s, h):
    return tuple(F((2 * j + 1) ** 2, 4)
                 for j in (0, h, *(s * i for i in range(1, s + 1))))


def weights(grid):
    return tuple(prod(v / (v - u) for v in grid if u != v) for u in grid)


def moments(grid, lam):
    v = list(lam)
    ans = []
    for _ in grid:
        ans.append(sum(v))
        v = [x * u for x, u in zip(v, grid)]
    return tuple(ans)


def signed(grid, lam, c):
    terms = [l * (1 + c * (y - F(1, 4))) for y, l in zip(grid, lam)]
    return sum(terms), sum(map(abs, terms)), sum(map(abs, lam))


def falling(x, k):
    return prod(x - j for j in range(k))


def psd_pivots(mat):
    a = [row[:] for row in mat]
    count = 0
    for i, row in enumerate(a):
        if row[i] < 0:
            raise ValueError("negative diagonal")
        if not row[i]:
            equal(any(row[i:]), False)
            continue
        count += 1
        for j in range(i + 1, len(a)):
            q = F(a[j][i], row[i])
            for k in range(i, len(a)):
                a[j][k] -= q * row[k]
    return count


def slice_gram():
    grid = nodes(2, 1)
    lam = weights(grid)
    m = 9
    a = F(m, 2)
    basis = [frozenset(I) for k in range(3)
             for I in combinations(range(m), k)]
    mass = {}
    for y, l in zip(grid, lam):
        for i in range(m + 1):
            if (i - a) ** 2 == y:
                mass[i] = l / 2
    mu = [sum(t * F(comb(i, k), comb(m, k)) for i, t in mass.items())
          for k in range(5)]
    equal(mu, [F(falling(a, k), falling(m, k)) for k in range(5)])
    gram = [[mu[len(u | v)] for v in basis] for u in basis]
    return psd_pivots(gram)


def interpolation():
    for h, c, eps in ((1, 32768, F(387, 512)), (4, 8, F(3, 10))):
        grid = nodes(64, h)
        lam = weights(grid)
        equal(moments(grid, lam), (1,) + (0,) * 65)
        val, variation, l1 = signed(grid, lam, c)
        equal(val, 1 - c // 4)
        equal(val + eps * variation < 0, True)
        if c == 8:
            equal(l1 * F(9, 10) < 1, True)
        for y in grid:
            f = 1 + c * (y - F(1, 4))
            err = F(c - 4, c + 4)
            equal(abs((1 - err) * c * y - f) <= err * f, True)
    equal(slice_gram(), 36)


def overlap():
    # Direct Fourier-term overlap law and factorial-moment upper bound.
    n, d, m = 17, 5, 6
    active = set(range(d))
    counts = Counter(len(active.intersection(S))
                     for S in combinations(range(n), m))
    table = tuple(counts[i] for i in range(d + 1))
    equal(table, tuple(comb(d, i) * comb(n - d, m - i)
                       for i in range(d + 1)))
    moment = sum(comb(i, 3) * a for i, a in enumerate(table))
    equal(moment, comb(d, 3) * comb(n - 3, m - 3))
    equal(sum(table[3:]) <= moment, True)
    # Worst good/bad eigenvalue ratio in the power argument.
    h, l, r = 2, 2, 3
    hl = h * l
    z = 32 * r * hl
    power = 128 * hl * (z - 1).bit_length()
    ratio = F(8 * hl + 1, 8 * hl + 2)
    equal(4 * r * hl * ratio ** (2 * power) < F(1, 32 * hl), True)
    return table


def fold(i, j, n):
    x, y = i, j + F(1, 2)
    delta = []
    for level in reversed(range(n.bit_length())):
        t = 1 << level
        a, b = x - t, y - t
        x, y = abs(a), abs(b)
        delta.append(4 * (max(a, 0) * max(-b, 0) + max(-a, 0) * max(b, 0)))
    equal((x - y) ** 2, F(1, 4))
    return tuple(delta)


def slabs():
    n = 31
    table = [[1 + 8 * (i - j) * (i - j - 1)
              for j in range(1, n + 1)] for i in range(1, n + 1)]
    for i, row in enumerate(table, 1):
        for j, a in enumerate(row, 1):
            equal(1 + 8 * sum(fold(i, j, n)), a)
    a, b, c = (row[:3] for row in table[:3])
    det = sum(a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3]
                      - b[(i + 2) % 3] * c[(i + 1) % 3]) for i in range(3))
    equal(det, 4096)
    return det


# Two overlapping ordered trees. Each gate is XOR, with its support
# chosen by the comparison number, depth and earlier branch bits.
def support(bank, depth, prefix):
    base = (bank + depth + prefix) % 5
    return (base, (base + bank + 1) % 5)


def step(prefix, bit):
    return 2 * prefix + bit


def decision(prefix, depth, cutoff):
    length = 1 << (3 - depth)
    if prefix * length >= cutoff:
        return True
    if (prefix + 1) * length <= cutoff:
        return False
    return None


def gate(bits, indices):
    a, b = indices
    return bits[a] ^ bits[b]


def execute(mask, colors, cuts):
    known = {i: colors[i] for i in range(5) if i not in mask}
    trace = []
    passed = []
    for bank, cutoff in enumerate(cuts):
        depth = prefix = 0
        while decision(prefix, depth, cutoff) is None:
            ids = support(bank, depth, prefix)
            fresh = tuple(j for j, index in enumerate(ids) if index not in known)
            if fresh:
                trace.append((bank, depth, prefix, fresh))
                for j in fresh:
                    known[ids[j]] = colors[ids[j]]
            prefix = step(prefix, gate(known, ids))
            depth += 1
        passed.append(decision(prefix, depth, cutoff))
    return trace, tuple(passed)


def encode(mask, colors, cuts, trace):
    active = set(mask)
    changed = list(colors)
    payload = []
    for bank, depth, prefix, fresh in trace:
        ids = support(bank, depth, prefix)
        payload.append((bank, fresh, tuple(colors[ids[j]] for j in fresh)))
        branch = next(bit for bit in (0, 1)
                      if decision(step(prefix, bit), depth + 1, cuts[bank]) is not None)
        for j in fresh:
            active.remove(ids[j])
            changed[ids[j]] = 0
        chosen = ids[fresh[0]]
        # Earlier readings are held at their original values here.
        changed[chosen] = branch ^ (colors[ids[1 - fresh[0]]] if len(fresh) == 1 else 0)
    return frozenset(active), tuple(changed), tuple(payload)


def decode(encoded, cuts):
    remaining, edited, payload = encoded
    values = list(edited)
    restored = set(remaining)
    prev = None
    for bank, fresh, answers in payload:
        if prev != bank:
            depth = prefix = 0
        prev = bank
        while True:
            ids = support(bank, depth, prefix)
            equal(remaining.isdisjoint(ids), True)
            child = step(prefix, gate(values, ids))
            if decision(child, depth + 1, cuts[bank]) is not None:
                break
            depth += 1
            prefix = child
        for j, value in zip(fresh, answers):
            index = ids[j]
            equal(index in restored, False)
            restored.add(index)
            values[index] = value
        prefix = step(prefix, gate(values, ids))
        depth += 1
    return frozenset(restored), tuple(values)


def replay(mask, colors, trace):
    # No cutoff information used in reconstructing the partial assignment.
    known = {i: colors[i] for i in range(5) if i not in mask}
    items = iter(colors[support(b, d, a)[j]]
                 for b, d, a, fresh in trace for j in fresh)
    for bank in (0, 1):
        n = sum(b == bank for b, d, a, fresh in trace)
        prefix = depth = 0
        while n:
            ids = support(bank, depth, prefix)
            if any(i not in known for i in ids):
                n -= 1
                for i in ids:
                    if i not in known:
                        known[i] = next(items)
            prefix = step(prefix, gate(known, ids))
            depth += 1
    return known


def restrictions():
    hist = Counter()
    for cuts in ((3, 5), (1, 7), (4, 3)):
        for flags in product(range(2), repeat=5):
            mask = frozenset(i for i, bit in enumerate(flags) if bit)
            for colors in product(range(2), repeat=5):
                trace, passed = execute(mask, colors, cuts)
                equal(execute(frozenset(), colors, cuts)[1], passed)
                for stop in range(1, len(trace) + 1):
                    image = encode(mask, colors, cuts, trace[:stop])
                    equal(decode(image, cuts), (mask, colors))
                known = replay(mask, colors, trace)
                hist[len(mask) + len(known) - 5] += 1
                if all(passed):
                    for tail in product(range(2), repeat=5 - len(known)):
                        it = iter(tail)
                        full = [known[i] if i in known else next(it) for i in range(5)]
                        equal(execute(frozenset(), full, cuts)[1], passed)
    return tuple(hist[i] for i in range(6))


def cube_outputs():
    edges = [(i, i ^ (1 << j)) for i in range(8) for j in range(3)
             if i < (i ^ (1 << j))]
    four = edges[:4]
    equal(four, [(0, 1), (0, 2), (0, 4), (1, 3)])
    marginals = {d: Counter() for d in (6, 7)}
    for bits in product(range(2), repeat=len(edges)):
        odd = 0
        for bit, (u, v) in zip(bits, edges):
            if bit:
                odd ^= (1 << u) ^ (1 << v)
        for d, counts in marginals.items():
            if odd == (1 ^ (1 << d)):
                counts[bits[:4]] += 1
    equal(marginals[6], marginals[7])
    equal(sum(marginals[6].values()), 32)
    law = {}
    for outputs, count in marginals[6].items():
        equal(sum(outputs[:3]) % 2, 1)
        for masks in product(range(2), repeat=4):
            words = tuple((b, b ^ o) for b, o in zip(masks, outputs))
            law[words] = F(count, 32 * 16)
    equal(sum(law.values()), 1)
    return law


def restart():
    law = cube_outputs()

    def query(state, index):
        masses = Counter()
        for words, mass in law.items():
            if all(words[i] == a for i, a in state.items()):
                masses[words[index]] += mass
        total = sum(masses.values())
        if index not in state:
            for bit in (0, 1):
                equal(sum(v for word, v in masses.items() if word[bit]) / total, F(1, 2))
        return {answer: m / total for answer, m in masses.items()}

    def run(order):
        out = Counter()

        def visit(state, paths, mass, todo):
            if not todo:
                out[paths] += mass
                return
            bank = todo[0]
            own = paths[bank]
            if len(own) == 2:
                visit(state, paths, mass, todo[1:])
                return
            index = bank if not own else 2 + own[0][bank]
            for a, p in query(state, index).items():
                new = list(paths)
                new[bank] = own + (a,)
                visit({**state, index: a}, tuple(new), mass * p, todo)

        visit({}, ((), ()), F(1), order)
        return out

    forward = run((0, 1))
    equal(forward, run((1, 0)))
    equal(sum(forward.values()), 1)
    hist = Counter(forward.values())
    return tuple(sorted(hist.items()))


def rainbow():
    # Exact containment and injection probabilities for one toy core.
    q = 4
    colors = range(q)
    addresses = range(3)
    injections = [z for z in product(colors, repeat=2) if 0 not in z and z[0] != z[1]]
    counts = Counter()
    for row in product(addresses, repeat=3):
        for a, b in injections:
            for free in colors:
                literals = tuple(zip(range(3), row, (a, b, free)))
                for i in range(1, 4):
                    counts.update(combinations(literals, i))
    total = 3 ** 3 * len(injections) * q
    return tuple(F(max(x for key, x in counts.items() if len(key) == i), total)
                 for i in range(1, 4))


def margins(beta, gamma, t):
    return (4 - (F(1, 2) + 1 + beta + t),
            (4 - gamma) * t - F(19, 2))


def data_checks():
    grid = nodes(4, 1)
    lam = weights(grid)
    cuts = (3, 5)
    mask = frozenset((0, 1, 3, 4))
    cols = (0, 1, 0, 0, 1)
    trace = execute(mask, cols, cuts)[0]
    image = encode(mask, cols, cuts, trace)
    witness = dict(
        lam=lam,
        robust=signed(grid, lam, 8),
        fourier=overlap(),
        fold=fold(4, 12, 17),
        injection=rainbow(),
        image=image,
        transcript=tuple(sorted(replay(mask, cols, trace).items())),
        margins=margins(F(1, 32), F(1, 32), F(39, 16)),
        masses=restart(),
    )

    def interpolation_ok(w):
        return moments(grid, w["lam"]) == (1, 0, 0, 0, 0, 0)

    def variation_ok(w):
        a, b, c = w["robust"]
        return (a == -1 and b == sum(abs(t) * (8 * y - 1) for t, y in zip(lam, grid))
                and c == sum(abs(t) for t in w["lam"]))

    def overlap_ok(w):
        return w["fourier"] == (924, 3960, 4950, 2200, 330, 12)

    def fold_ok(w):
        return sum(w["fold"]) == (4 - 12) * (4 - 12 - 1)

    def inject_ok(w):
        return w["injection"] == (F(1, 9), F(1, 54), F(1, 648))

    def decoding_ok(w):
        return decode(w["image"], cuts) == (mask, cols)

    def replay_ok(w):
        reads = {support(b, d, p)[j] for b, d, p, fresh in trace for j in fresh}
        return w["transcript"] == tuple((i, x) for i, x in enumerate(cols)
                                        if i not in mask or i in reads)

    def budget_ok(w):
        return w["margins"] == (F(1, 32), F(89, 512))

    def restart_ok(w):
        return sum(m * k for m, k in w["masses"]) == 1

    checks = dict(interpolation=interpolation_ok, variation=variation_ok,
                  overlap=overlap_ok, folding=fold_ok, injection=inject_ok,
                  decode=decoding_ok, replay=replay_ok,
                  budget=budget_ok, interchange=restart_ok)
    edits = {}

    def damage(name, field, value, test):
        damaged = deepcopy(witness)
        damaged[field] = value
        edits[name] = (test, damaged)

    damage("inner sign", "lam", (-lam[0],) + lam[1:], "interpolation")
    damage("tail omitted", "lam", lam[:-1], "interpolation")
    damage("signed for absolute", "robust", (-1, 1, 1), "variation")
    damage("drop overlap", "fourier", witness["fourier"][:-1], "overlap")
    damage("miss fold", "fold", (0,), "folding")
    damage("with replacement", "injection", (F(1, 9), F(1, 81), F(1, 972)), "injection")
    remaining, changed, payload = image
    b, ids, ans = payload[-1]
    altered = payload[:-1] + ((b, ids, (1 - ans[0],) + ans[1:]),)
    damage("last answer", "image", (remaining, changed, altered), "decode")
    damage("lost cache", "transcript", (), "replay")
    damage("more readings", "margins", margins(F(1, 32), F(1, 32), F(5, 2)), "budget")
    damage("missing leaves", "masses", witness["masses"][1:], "interchange")
    return witness, checks, edits


def main():
    interpolation()
    witness, checks, edits = data_checks()
    for label, test in checks.items():
        if test(witness) is not True:
            raise ValueError(label)
    for target, damaged in edits.values():
        equal(checks[target](damaged), False)
    hist = restrictions()
    equal(hist, (248, 856, 1104, 656, 184, 24))
    print("SOS pivots", slice_gram(), "rank-three minor", slabs())
    print("overlap", witness["fourier"], "activation histogram", hist)
    print("budget slacks", *witness["margins"])
    print("restart masses", witness["masses"])
    print("obligations", len(checks), "negative witnesses", len(edits))


if __name__ == "__main__":
    main()
