#!/usr/bin/env python3
"""Finite checks for Seam 41M. No probabilistic tests or optimizer-dependent assertions."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def bits(width):
    return product((0, 1), repeat=width)


def ceildiv(a, b):
    return (a + b - 1) // b


def arithmetic():
    for v in range(1, 13):
        require(2**v * F(3, 4) ** (3 * v) == F(27, 32) ** v < 1, "greedy")
        require(2**v % (2**v) == 0, "missing greedy bit")
        require(2**v % (2 ** (v + 1)) == 2**v, "greedy precision")
    for p in range(1, 19):
        require(1 - F(p - 1, p) ** p > F(1, 2), "hit")
    for n in range(1, 8):
        for values in bits(n):
            selector = sum((-1) ** z * prod(1 - z * x for x in values) for z in (0, 1))
            require(selector == int(any(values)), "signed selector")
            parity_zero = 1
            for k in range(1, n + 1):
                parity_zero += (-1) ** k * 2 ** (k - 1) * sum(
                    prod(subset) for subset in combinations(values, k)
                )
            require(parity_zero == 1 - sum(values) % 2, "parity expansion")
            for r in range(4):
                p = n + r + 1
                scaled = sum(values) * 2**r
                require((scaled % (2**p)) // 2**r == sum(values), "scaled count")
    # Two different tests of one shared integer and a pinned parity.
    # Interpolate the weighted histogram on 0,...,4 over the rationals.
    hist = [0] * 5
    evaluations = [0] * 5
    for a, b, c in bits(3):
        degree = 2 * a + (1 - b) + c
        hist[degree] += a ^ c
        for z in range(5):
            evaluations[z] += (1 + (-1) ** (a + c + 1)) * z ** (2 * a) * z ** (1 - b) * z**c
    recovered = [F(0)] * 5
    for i in range(5):
        coeff = [F(evaluations[i], 2)]
        for j in range(5):
            if j == i:
                continue
            acc = [F(0)] * (len(coeff) + 1)
            for k, value in enumerate(coeff):
                acc[k + 1] += value / (i - j)
                acc[k] -= value * j / (i - j)
            coeff = acc
        recovered = [x + y for x, y in zip(recovered, coeff)]
    require(recovered == hist, "interpolation")
    for mask in range(32):
        test = lambda i: ((mask >> i) & 1) ^ int(i >= 3)
        exact = sum((a ^ c) * test(2 * a + 1 - b + c) for a, b, c in bits(3))
        require(sum(recovered[i] * test(i) for i in range(5)) == exact, "lookup")


def sampling():
    # Toeplitz multiplication over F_2 with one offset reused across trials.
    for rows, cols in ((2, 3), (3, 2)):
        pairs = list(combinations(range(1 << cols), 2))
        counts = {pair: Counter() for pair in pairs}
        for tape in bits(2 * rows + cols - 1):
            def image(x):
                return tuple(
                    (tape[i] + sum(tape[rows + i + cols - 1 - j] * ((x >> j) & 1)
                                   for j in range(cols))) % 2
                    for i in range(rows)
                )
            outputs = [image(x) for x in range(1 << cols)]
            for pair in pairs:
                counts[pair][outputs[pair[0]], outputs[pair[1]]] += 1
        for hist in counts.values():
            require(len(hist) == 1 << (2 * rows) and set(hist.values()) == {1 << (cols - 1)},
                    "pairwise seed")
    for denominator in (2, 3, 17, 257):
        gamma = F(1, denominator)
        for reads in (1, 13, 2000):
            trials = 1000 * denominator * (reads + 1)
            bound = F(reads, trials) / (F(1, 2) - F(16, 1000)) ** 2
            require(bound < gamma / 32, "decoder union bound")
        require(gamma / 32 + 8 * gamma / 128 < gamma / 4 < gamma / 2, "gap")

    # Every pattern of bad occurrence bits for two names in eight slots.
    for n in range(1, 8):
        names = [0] * n + [1] * (8 - n)
        addresses = [[i for i, key in enumerate(names) if key == name] for name in (0, 1)]
        for pattern in bits(8):
            wrong = []
            for z in range(8):
                chosen = [positions[z * len(positions) // 8] for positions in addresses]
                wrong.append(sum(pattern[chosen[name]] for name in names))
            require(F(sum(wrong), 8) <= 2 * sum(pattern), "shared offset")
            require(min(wrong) <= 2 * sum(pattern), "fixed offset")
    # A duplicated variable in opposite unit clauses cannot satisfy both.
    require(min((1 - y) + y for y in (0, 1)) == 1, "consistent cofactors")
    require((1 - 1) + 0 == 0, "independent occurrences cheat")


def decoding():
    # GF(8) with modulus X^3+X+1. Decode degree-2 restrictions by
    # exhaustive nearest polynomial instead of Gaussian elimination.
    def mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & 8:
                a ^= 11
        return out

    words = []
    for a, b, c in product(range(8), repeat=3):
        words.append(tuple(a ^ mul(t, b ^ mul(t, c)) for t in range(1, 8)))
    # By linearity distance to zero suffices.
    require(min(sum(x != 0 for x in word) for word in words[1:]) == 5, "line distance")
    for i in range(7):
        for value in range(1, 8):
            received = tuple(value if j == i else 0 for j in range(7))
            nearby = [word for word in words if sum(x != y for x, y in zip(received, word)) <= 1]
            require(nearby == [words[0]], "line correction")
    had = [tuple((x & y).bit_count() % 2 for y in range(8)) for x in range(8)]
    for left, right in combinations(had, 2):
        require(sum(x != y for x, y in zip(left, right)) == 4, "Hadamard distance")
    for received in bits(8):
        costs = [sum(x != y for x, y in zip(received, word)) for word in had]
        best = costs.index(min(costs))
        require(all(i == best or cost >= 2 for i, cost in enumerate(costs)), "symbol cost")


def records():
    # Exhaust all patterns of P and root witnesses d for a four-index chain.
    H = 4
    valid = []
    for raw, d in product(bits(H), repeat=2):
        p = raw + (1,)
        if p[0] != int(any(d)) or any(p[i] > (1 - d[i]) * p[i + 1] for i in range(H)):
            continue
        j = p.index(1)
        require(1 <= j <= H and not any(d), "root")
        require(p == (0,) * j + (1,) * (H + 1 - j), "suffix")
        require(p[j - 1] == 0 and (1 - d[j - 1]) * p[j] == 1, "boundary")
        valid.append(j)
    require(sorted(valid) == list(range(1, H + 1)), "possible boundaries")

    # Each accepted index has two witnesses. The sentinel has one.
    for start in valid:
        for flags in bits(H):
            feasible = set()
            for j in range(start, H + 1):
                for w in ((0,) if j == H else (0, 1)):
                    feasible.add((j, w, 1, 0))
                    if flags[j - 1] ^ w:
                        feasible.add((j, w, 0, 1))
            winner = min(feasible)
            require(winner[:2] == (start, 0), "witness priority")
            require(winner[2] == 1 - flags[start - 1], "flag priority")
            all_records = list(product(range(H + 1), range(2), range(2), range(2)))
            def judge(a, b):
                return min((x for x in (a, b) if x in feasible), default=None)
            for rival in all_records:
                require(judge(winner, rival) == judge(rival, winner) == winner, "symmetric")
            candidates = [f"{j:03b}{w}{f}{a}" for j, w, f, a in feasible]
            for width in range(1, 7):
                prefix = ""
                for pos in range(0, 6, width):
                    end = min(6, pos + width)
                    replies = {word[:end] for word in candidates if word.startswith(prefix)}
                    prefix = min(replies)
                require(prefix == min(candidates), "batched prefix search")


def partitions():
    # A completion is (threshold, labels). A mark reveals its successor.
    H = 4
    end, fail = H, -1
    universe = [(j, (fail,) * j + ws + (end,))
                for j in range(1, H + 1) for ws in product(range(H), repeat=H - j)]
    require(len(universe) == 85, "oracle count")

    def probe(labels, i, w):
        return labels[i + 1] if labels[i] == w else fail

    # Each question is existential over paths. The second probe can
    # depend on the successor label returned by the first one.
    def accepting_path(labels, question):
        index, offset, mode = question
        for w in range(H):
            result = probe(labels, index, w)
            path = [(index, w, result)]
            if mode == 0 and result != fail:
                return path
            if mode == 1 and result == fail:
                k, label = index + 1, (w + offset) % H
                reply = probe(labels, k, label)
                path.append((k, label, reply))
                if reply != fail:
                    return path
            if mode == 2 and result != fail:
                k, label = index - 1, (result + offset) % H
                reply = probe(labels, k, label)
                path.append((k, label, reply))
                if reply == fail:
                    return path
        return None

    def batch(pool, questions):
        unresolved = set(range(len(questions)))
        yes = set()
        saved = []
        while unresolved:
            choices = [(j, labels, k, path)
                       for j, labels in pool for k in sorted(unresolved)
                       if (path := accepting_path(labels, questions[k])) is not None]
            if not choices:
                break
            t, chosen, k, path = max(choices)
            right = [(j, labels) for j, labels in pool if j > t]
            if right:
                saved.append((right, yes.copy()))
            pool = [(j, labels) for j, labels in pool if j <= t and labels[t:] == chosen[t:]
                    and all(labels[i] != w for i, w, _ in path if i < t)]
            require(all(probe(labels, i, w) == result for _, labels in pool
                        for i, w, result in path), "frozen path")
            unresolved.remove(k)
            yes.add(k)
        saved.append((pool, yes))
        return saved

    def verify(pool, questions):
        saved = batch(pool, questions)
        original = {j for j, _ in pool}
        intervals = []
        for group, yes in saved:
            indices = sorted({j for j, _ in group})
            require(indices == list(range(min(indices), max(indices) + 1)), "interval")
            intervals.extend(indices)
            for _, labels in group:
                actual = {k for k, q in enumerate(questions) if accepting_path(labels, q) is not None}
                require(actual == yes, "constant batch response")
        require(sorted(intervals) == sorted(original), "partition")
        require(len(saved) <= len(questions) + 1, "branch count")
        longest = max((group for group, _ in saved), key=lambda xs: len({j for j, _ in xs}))
        require(len({j for j, _ in longest}) >= ceildiv(len(original), len(questions) + 1),
                "retained thresholds")
        return longest

    simple = [(i, 0, 0) for i in range(1, H)]
    complex_questions = [(i, offset, mode) for i in range(1, H) for offset in range(H)
                         for mode in (1, 2) if mode != 1 or i < H - 1]
    for q in complex_questions + simple:
        for q2 in simple:
            retained = verify(universe, (q, q2))
            require({j % 2 for j, _ in retained} == {0, 1}, "opposite parities")
    for q in simple:
        retained = verify(universe, (q,))
        for q2 in complex_questions + simple:
            verify(retained, (q2,))

    # Matching subdivision upper bound for every threshold on small powers of two.
    for g in range(1, 9):
        for widths in product(range(5), repeat=3):
            for j in range(1, 2**g + 1):
                left, right = 1, 2**g
                cost = 0
                for width in widths:
                    size = right - left + 1
                    parts = min(width + 1, size)
                    cuts = [left - 1 + k * size // parts for k in range(1, parts)]
                    cost += len(cuts)
                    left = max([left] + [cut + 1 for cut in cuts if cut < j])
                    right = min([right] + [cut for cut in cuts if cut >= j])
                require(left <= j <= right, "correct interval")
                require(cost < 2**g, "path budget")
                require(right - left + 1 <= ceildiv(2**g, prod(q + 1 for q in widths)), "product")


def threshold_changes():
    # Hold the labels fixed throughout each sweep, then average over
    # labelings. A previous yes path can disappear on a new mark.
    H = 4
    for pos in range(1, H):
        for mode in range(3):
            losses = Counter()
            direct = Counter()
            for marks in product(range(H), repeat=H - 1):
                histories = []
                for j in range(H, 0, -1):
                    def call(i, label):
                        if i < j or marks[i - 1] != label:
                            return -1
                        return H if i == H - 1 else marks[i]

                    lead = call(pos, 0)
                    offset = (lead + 1) % H
                    yes = False
                    for w in range(H):
                        found = call(pos, w)
                        if mode == 0:
                            yes |= found >= 0
                        elif mode == 1:
                            yes |= w == offset and found < 0
                        else:
                            yes |= found >= 0 and call(pos - 1, (found + offset) % H) < 0
                    histories.append((lead, yes))
                changes = wins = drops = 0
                for step, ((old, a), (new, b)) in enumerate(zip(histories, histories[1:])):
                    if old != new:
                        changes += 1
                        direct[step] += 1
                    elif a and not b:
                        drops += 1
                        losses[step] += 1
                    elif b and not a:
                        wins += 1
                require(wins <= drops + changes + 1, "within-run telescoping")
            for step in range(H - 1):
                require(F(direct[step], H ** (H - 1)) <= F(1, H), "direct divergence")
                require(F(losses[step], H ** (H - 1)) <= F(2, H), "accepting path loss")

    # Toy code with four messages, linear polynomials and binary inner products.
    # GF(16) in the polynomial basis modulo X^4+X+1. Coefficients here
    # are binary, so multiplication by the slope is either identity or zero.
    tables = []
    for a, b in bits(2):
        row = [1 - 2 * (((a ^ (b * x)) & y).bit_count() % 2)
               for x, y in product(range(16), repeat=2)]
        tables.append(row)
    for x, y in combinations(tables, 2):
        correlation = F(sum(a * b for a, b in zip(x, y)), len(x))
        require(correlation in (0, F(1, 16)), "polynomial code overlap")
    for size in range(1, 5):
        for family in combinations(tables, size):
            square = F(sum(sum(column) ** 2 for column in zip(*family)), 256)
            require(square <= size + F(size * (size - 1), 16), "norm bound")


def main():
    for check in (arithmetic, sampling, decoding, records, partitions, threshold_changes):
        check()
        print(check.__name__, "ok")
    print("Seam 41M finite checks passed")


if __name__ == "__main__":
    main()
