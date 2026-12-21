"""Exact finite checks for the six loops. All randomness is enumerated."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, prod
from collections import Counter


def require(ok, where):
    if not ok:
        raise RuntimeError(where)


def interpolation(z, s):
    step = 1 + isqrt(10000 * z - 1)
    xs = (1, 9) + tuple((2 * step * i + 1) ** 2 for i in range(1, s + 1))
    weights = tuple(prod(F(y, y - x) for y in xs if y != x) for x in xs)
    return xs, weights


def moments(pair):
    xs, ws = pair
    return all(sum(w * x ** i for x, w in zip(xs, ws)) == int(i == 0)
               for i in range(len(xs)))


def gap(pair, z):
    xs, ws = pair
    values = [w * (1 + 16 * z * (x - 1)) for x, w in zip(xs, ws)]
    return (sum(values) == 1 - 16 * z and sum(x for x in values if x > 0) < 3
            and sum(values) + F(z - 1, z) * sum(map(abs, values)) <= -1)


def gram(m, s):
    # Direct moment matrix at the fractional slice, then rational Schur pivots.
    sets = [set(c) for j in range(s + 1) for c in combinations(range(m), j)]
    vals = [prod((F(m, 2) - i) / (m - i) for i in range(j))
            for j in range(2 * s + 1)]
    a = [[vals[len(x | y)] for x in sets] for y in sets]
    pivots = 0
    for i, row in enumerate(a):
        pivot = row[i]
        if pivot == 0:
            require(not any(row[i:]), "zero diagonal")
            continue
        require(pivot > 0, "negative moment pivot")
        pivots += 1
        for below in a[i + 1:]:
            f = below[i] / pivot
            for j in range(i, len(row)):
                below[j] -= f * row[j]
    return pivots


def tail(n, m, d, t):
    return F(sum(comb(d, j) * comb(n - d, m - j)
                 for j in range(t, min(m, d) + 1)), comb(n, m))


def tail_count(n, m, d, t):
    sets = [set(c) for c in combinations(range(n), m)]
    degrees = [set(c) for c in combinations(range(n), d)]
    rows = [[int(len(a & b) >= t) for b in degrees] for a in sets]
    h = tail(n, m, d, t)
    require(all(sum(r) == h * len(r) for r in rows), "row tail")
    require(all(sum(c) == h * len(rows) for c in zip(*rows)), "column tail")
    require(h >= F(comb(d, t), comb(n, t)), "containment")
    return sum(map(sum, rows))


# Complex pairs of rationals. No rounded phases.
def mul(a, b):
    x, y = a
    u, v = b
    return x * u - y * v, x * v + y * u


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def bar(a):
    return a[0], -a[1]


def inc(a):
    return a[0] - 1, a[1]


def triple(a, b):
    return mul(mul(inc(a), inc(b)), inc(bar(mul(a, b))))


def odd_formula(a, b):
    return add(triple(a, b), triple(a, bar(b)))


def phases():
    units = [(F(1 - i * i, 1 + i * i), F(2 * i, 1 + i * i))
             for i in range(-4, 5)]
    for a, b in product(units, repeat=2):
        require(odd_formula(a, b) == (0, 4 * a[1] * (1 - b[0])), "odd identity")
        require(mul(inc(a), inc(bar(a))) == (2 * (1 - a[0]), 0), "even identity")
        # Multiply three increments at two points with zero total frequency.
        c = bar(mul(a, b))
        left = (1, 0)
        right = (1, 0)
        for x, y in zip((a, b, c), (c, a, b)):
            left = mul(left, (x[0] - y[0], x[1] - y[1]))
            right = mul(right, inc(mul(x, bar(y))))
        require(left == right, "phase cancellation")
    return len(units) ** 2


def folded(h):
    sizes = {j: F(1, 2 ** abs(j)) for j in range(-9, 10)}
    direct = sum(u ** 3 for u in sizes.values())
    grouped = sum(sum(x for j, x in sizes.items() if j % h == r) ** 3
                  for r in range(h))
    outside = sum(x for j, x in sizes.items() if 2 * abs(j) >= h)
    require(0 <= grouped - direct <= 3 * outside * sum(sizes.values()) ** 2,
            "geometric alias")
    return grouped - direct


def graph(l):
    v = 2 ** l
    edges = [(a, b) for a in range(v) for bit in (0, 1)
             for b in [(2 * a + bit) % v] if a != b]
    loads = Counter()
    for x, y in product(range(v), repeat=2):
        u = x
        for j in reversed(range(l)):
            w = (2 * u + ((y >> j) & 1)) % v
            if u != w:
                loads[u, w] += 1
            u = w
        require(u == y, "route")
    require(set(loads) == set(edges), "edge support")
    require(all(2 * x == l * v for x in loads.values()), "load")
    return edges


def giant(v, edges, removed):
    left = set(range(v))
    while left:
        comp = {left.pop()}
        for _ in range(v):
            for i, (a, b) in enumerate(edges):
                if i not in removed and (a in comp or b in comp):
                    comp.update((a, b))
        if 2 * len(comp) > v:
            return comp
        left -= comp
    return set()


def solutions():
    # Small cycle plus diagonals with two nested deleted-edge sets.
    v = 5
    edges = [(i, j) for i, j in combinations(range(v), 2)]
    sol = []
    for bits in product(range(2), repeat=len(edges)):
        wrong = [i for i in range(v)
                 if sum(z for e, z in zip(edges, bits) if i in e) % 2 != int(i == 0)]
        if len(wrong) == 1:
            sol.append((bits, wrong[0]))
    a = (0, 1, 2)
    b = (3, 4)
    ga = giant(v, edges, a)
    gab = giant(v, edges, a + b)
    require(gab < ga, "nested giants")
    require(0 not in gab, "isolation")
    valid = {tuple(x[j] for j in a) for x, u in sol if u in ga}
    moved = {tuple(x[j] for j in a) for x, u in sol if u in gab}
    require(valid == moved, "defect movement")
    return len(sol), len(moved)


def sweep():
    # Drive all cap levels in an intentionally small alphabet.
    k, r, tau = 4, 2, 2
    counts = Counter()
    witnesses = {}
    selected = []
    rows = list(product(range(5), repeat=k))
    for row in rows:
        subs = [tuple(c) for j in range(k + 1) for c in combinations(enumerate(row), j)]
        for core in subs:
            if counts[core] == r ** (k - len(core)):
                witnesses[row] = core
                break
        else:
            counts.update(subs)
            selected.append(row)
    saturated = [c for c, n in counts.items() if n == r ** (k - len(c))]
    deleted = {x for x in rows if any(len(c) >= tau and all(x[i] == a for i, a in c)
                                      for c in saturated)}
    require(set(selected) <= deleted, "selected survive")
    def short(core):
        return len(core) < tau
    require(all(short(witnesses[x]) for x in rows if x not in deleted), "long core")
    require(not short(tuple(range(tau))), "saturation boundary")
    for j in range(k + 1):
        require(sum(len(c) == j for c in saturated) <= comb(k, j) * r ** j, "cap count")
    return len(selected), len(deleted)


def selector(columns, d, p):
    return sum((1 - p) ** sum((u & c).bit_count() % 2 for c in columns)
               for u in range(1, 2 ** d))


def code():
    cols = []
    for _ in range(8):
        cols.append(min(range(8), key=lambda c: selector(cols + [c], 3, F(1, 2))))
    upper = selector(cols, 3, F(1, 2))
    failures = 0
    for mask in product(range(2), repeat=8):
        span = {0}
        for c, on in zip(cols, mask):
            if on:
                span |= {x ^ c for x in span}
        failures += len(span) != 8
    require(F(failures, 256) <= upper <= 7 * F(3, 4) ** 8, "selector code")
    return cols, failures


def local_decoder():
    terms = (((0, 1), (1, 1)), ((1, 0), (2, 1)), ((0, 0), (3, 0)), ((4, 1),))
    total = Counter()
    for flags in product((-1, 0, 1), repeat=5):
        for truth in product(range(2), repeat=5):
            work = list(flags)
            image = list(flags)
            batches = []
            for trial in range(len(flags) + 1):
                term = next((t for t in terms if all(work[i] in (-1, z) for i, z in t)), ())
                fresh = [(j, truth[i]) for j, (i, z) in enumerate(term) if work[i] == -1]
                if not fresh:
                    break
                batches.append(fresh)
                for j, actual in fresh:
                    i, image[i] = term[j]
                    work[i] = actual
            else:
                raise RuntimeError("nonterminating DNF search")
            undo = []
            for fresh in batches:
                term = next(t for t in terms if all(image[i] == z for i, z in t))
                for j, actual in fresh:
                    i = term[j][0]
                    image[i] = actual
                    undo.append(i)
            for i in undo:
                image[i] = -1
            require(tuple(image) == flags, "DNF decode")
            total[len(undo)] += 1
    return tuple(sorted(total.items()))


# Each gate outputs 0,1,2. Only the middle child is mixed.
# The last gate is decisive even on the middle digit.
BANK = (((0, 1), (2, 0), (3, 4)), ((2, 3), (1, 4), (0, 2)))


def children(gate, known, last):
    a, b = gate
    return {int(x + y >= 1) * 2 if last else x + y
            for x in known.get(a, (0, 1)) for y in known.get(b, (0, 1))}


def reveal(known, words, bits):
    for i in words:
        known[i] = (bits[i],)


def bank_path(flags, bits, own):
    known = {i: (bits[i],) for i in range(len(bits)) if not flags[i]}
    image = list(flags)
    colors = list(bits)
    records = []
    transcript = []
    for test in BANK:
        batches = []
        for j, gate in enumerate(test):
            last = j == len(test) - 1
            choices = children(gate, known, last)
            if len(choices) > 1:
                new = [i for i in gate if i not in known]
                # All one or all zero on fresh positions forces an extreme
                # unless last. At last every outcome is decisive.
                force = int(2 in choices)
                saved = []
                for i in new:
                    if i not in own:
                        image[i] = 0
                        colors[i] = force
                        saved.append((gate.index(i), bits[i]))
                batches.append(tuple(saved))
                transcript.extend(bits[i] for i in new)
                reveal(known, new, bits)
            if 1 not in children(gate, known, last):
                break
        records.append(tuple(batches))
    return tuple(image), tuple(colors), tuple(records), tuple(transcript), known


def decode(own, image, colors, records):
    known = {i: (colors[i],) for i, on in enumerate(image) if not on}
    flags, bits = list(image), list(colors)
    for test, batches in zip(BANK, records):
        at = 0
        for saved in batches:
            while at < len(test):
                gate = test[at]
                at += 1
                if all(i in known or i in own for i in gate):
                    if children(gate, known, at == len(test)) - {1}:
                        break
            else:
                raise RuntimeError("lost charged node")
            for pos, actual in saved:
                i = gate[pos]
                flags[i], bits[i] = 1, actual
                known[i] = (actual,)
            reveal(known, own.intersection(gate), bits)
    return tuple(flags), tuple(bits)


def replay(flags, bits, counts, transcript):
    known = {i: (bits[i],) for i, on in enumerate(flags) if not on}
    stream = iter(transcript)
    for test, left in zip(BANK, counts):
        for j, gate in enumerate(test):
            if left == 0:
                break
            if len(children(gate, known, j == len(test) - 1)) > 1:
                left -= 1
                for i in gate:
                    if i not in known:
                        known[i] = (next(stream),)
        require(left == 0, "charge count")
    require(next(stream, None) is None, "transcript suffix")
    return known


def ordered_table():
    values = []
    for bits in product(range(2), repeat=5):
        for test in BANK:
            node = 1
            for j, gate in enumerate(test):
                known = {}
                reveal(known, gate, bits)
                node, = children(gate, known, j == len(test) - 1)
                if node != 1:
                    break
            values.append(str(node))
    return "".join(values)


def banks():
    stats = Counter()
    for own in ({0, 2}, {1, 3}, {0, 1, 4}):
        for flags in product(range(2), repeat=5):
            if any(not flags[i] for i in own):
                continue
            for bits in product(range(2), repeat=5):
                image, colors, records, stream, known = bank_path(flags, bits, own)
                require(decode(own, image, colors, records) == (flags, bits), "self decode")
                counts = tuple(map(len, records))
                require(replay(flags, bits, counts, stream) == known, "rowless replay")
                stats[sum(counts), sum(len(b) for r in records for b in r)] += 1
    return tuple(sorted(stats.items()))


def margins(row):
    mask, probes, live, other, width, logbank = row
    return ((mask + 1 - probes) * live - F(1, 2),
            (mask - 1 - width) * other - (F(19, 2) - mask),
            9 - mask - (F(1, 2) + live + 1 + other + 1 + logbank))


def literal_bound(row):
    q, j, ell, r = row
    return r >= 2 ** 16 * q * j * ell


def data_checks():
    a, b = (F(3, 5), F(4, 5)), (F(5, 13), F(12, 13))
    row = F(18, 5), F(7, 2), F(46, 100), F(232, 100), F(1, 20), F(1, 10)
    own = {0, 2}
    flags = 1, 1, 1, 1, 1
    bits = 0, 1, 1, 0, 1
    image, colors, records, stream, known = bank_path(flags, bits, own)
    good = dict(slice=interpolation(3, 5), tail=tail(10, 4, 6, 3),
                phase=odd_formula(a, b), cap=sweep(), selector=code()[0],
                local=local_decoder(), self=(image, colors, records),
                order=known, budget=row, literal=(7, 512, 4, 7 * 512 * 4 * 65536))
    tests = {
        "slice": lambda w: moments(w["slice"]) and gap(w["slice"], 3),
        "tail": lambda w: w["tail"] * comb(10, 4) ** 2 == 19950,
        "phase": lambda w: w["phase"] == (0, 4 * a[1] * (1 - b[0])),
        "cap": lambda w: w["cap"] == (16, 328),
        "selector": lambda w: selector(w["selector"], 3, F(1, 2)) <= 7 * F(3, 4) ** 8,
        "local": lambda w: sum(n for _, n in w["local"]) == 6 ** 5,
        "self": lambda w: decode(own, *w["self"]) == (flags, bits),
        "order": lambda w: w["order"] == replay(flags, bits, tuple(map(len, records)), stream),
        "budget": lambda w: all(x > 0 for x in margins(w["budget"])),
        "literal": lambda w: literal_bound(w["literal"]),
    }
    xs, ws = good["slice"]
    edits = [
        ("perturb weight", "slice", (xs, (-ws[0],) + ws[1:])),
        ("shift threshold", "tail", tail(10, 4, 6, 2)),
        ("reverse sine", "phase", bar(good["phase"])),
        ("omit saturated extensions", "cap", (16, 16)),
        ("zero generator", "selector", [0] * 8),
        ("drop crossing batch", "local", good["local"][:-1]),
        ("change cached self color", "self", (image, (1,) + colors[1:], records)),
        ("discard live answer", "order", {i: val for i, val in known.items() if i != 0}),
        ("undercharge probes", "budget", row[:2] + (F(45, 100),) + row[3:]),
        ("undercharge bank", "budget", row[:3] + (F(231, 100),) + row[4:]),
        ("overspend deletion", "budget", row[:-1] + (F(1, 8),)),
        ("shorten cap", "literal", good["literal"][:3] + (good["literal"][3] - 1,)),
    ]
    return good, tests, {label: (key, dict(good, **{key: value})) for label, key, value in edits}


def main():
    good, tests, edits = data_checks()
    for name, check in tests.items():
        require(check(good), name)
    for label, (key, altered) in edits.items():
        require(not tests[key](altered), label)
    for z in (1, 2, 3, 4, 9, 25):
        pair = interpolation(z, 8)
        require(moments(pair), "interpolation")
        require(gap(pair, z), "signed mass")
    require(gram(7, 2) == 21, "slice dimensions")
    require(tail_count(10, 4, 6, 3) == 19950, "double count")
    print("slice pivots 21, tail pairs 19950, phases", phases())
    aliases = tuple(folded(h) for h in (1, 2, 4, 8, 16, 32))
    require(aliases[-1] == 0, "separate scales")
    require(all(x > y for x, y in zip(aliases, aliases[1:])), "fold")
    print("alias excess", *aliases)
    require(solutions() == (320, 8), "parity solutions")
    print("routes", [len(graph(i)) for i in range(2, 8)], "sweep", sweep(), "code", code())
    print("local batches", good["local"])
    print("ordered acceptance", ordered_table(), "batches", banks())
    print("three slacks", *margins(good["budget"]), "targeted", len(edits))


if __name__ == "__main__":
    main()
