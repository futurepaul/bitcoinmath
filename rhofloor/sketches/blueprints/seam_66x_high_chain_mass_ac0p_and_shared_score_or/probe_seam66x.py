#!/usr/bin/env python3
"""Seam 66X. Exact finite instances, independently checked. Standard library only."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod


def check(tag, observed, expected):
    if observed != expected:
        raise RuntimeError((tag, "got", observed, "want", expected))


def par(n):
    return n.bit_count() % 2


def choose(p, d, k):
    if not 0 <= k <= d:
        return 0
    num = prod(p**d - p**i for i in range(k))
    den = prod(p**k - p**i for i in range(k))
    check("Gaussian division", num % den, 0)
    return num // den


def mu(p, gap):
    return (-1)**gap * p**comb(gap, 2)


def dim(p, space):
    for d in range(4):
        if 1 + (p - 1) * len(space) == p**d:
            return d
    raise ValueError(("not projective", p, space))


def dot(x, y, p):
    return sum(a * b for a, b in zip(x, y, strict=True)) % p


@lru_cache(None)
def geometry(p):
    vectors = tuple(product(range(p), repeat=3))
    points = tuple(v for v in vectors if next((x for x in v if x), 0) == 1)
    full = frozenset(points)
    planes = tuple(frozenset(v for v in points if dot(v, a, p) == 0) for a in vectors)
    hist = Counter(a & b for a in planes for b in planes)
    spaces = (frozenset(),) + tuple(sorted(hist, key=lambda f: (len(f), sorted(f))))
    check("row enumeration", sum(hist.values()), p**6)
    check("hyperplanes", len(set(planes)), p**2 + p + 2)
    check("whole kernel", hist[full], 1)
    return points, spaces, hist


def coefficients(p, spaces, floor, cut):
    out = {}
    for top in spaces:
        h = dim(p, top)
        if floor <= h < cut:
            out[top] = {sub: mu(p, h - dim(p, sub)) for sub in spaces
                        if sub <= top and dim(p, sub) >= floor}
    return out


def vector_on(kernel, transform):
    out = Counter()
    for top, column in transform.items():
        if top <= kernel:
            out.update(column)
    return {s: c for s, c in out.items() if c}


def charged(loss, radius):
    return 0 < loss <= radius * (2 + radius)


def lattice(p):
    pts, spaces, hist = geometry(p)
    ds = {s: dim(p, s) for s in spaces}
    for d in range(4):
        level = [u for u in spaces if ds[u] == d]
        check(("Grassmannian", p, d), len(level), choose(p, 3, d))
        for u in level:
            check(("containment", p, u), sum(n for k, n in hist.items() if k >= u),
                  p**(6 - 2*d))
    transforms = [coefficients(p, spaces, 1, cut) for cut in (2, 3, 4)]
    total = []
    for cut, transform in enumerate(transforms, 2):
        error = 0
        for kernel, n in hist.items():
            pred = vector_on(kernel, transform)
            if ds[kernel] < cut:
                check(("exact indicator", p, kernel), pred, {kernel: 1})
            diff = Counter(pred)
            diff[kernel] -= 1
            loss = sum(abs(x) for x in diff.values())
            if cut <= 3:
                cap = choose(p, ds[kernel], cut) * (1 + sum(
                    choose(p, cut, j) * sum(choose(p, j, i) * p**comb(j-i, 2)
                                            for i in range(1, j+1))
                    for j in range(1, cut)))
                check("overflow envelope", loss <= cap, True)
            error += n * loss
        total.append(Q(error, p**6))
    check("genuinely truncated", total[0] > total[1] > total[2] == 0, True)
    # Second kernel uses a different column shear for each declared first kernel.
    # Exact and signed answers use the SAME second row pair, not independent draws.
    first = {k: vector_on(k, transforms[1]) for k in hist}
    shear = {}
    for s in hist:
        b = (sum(x[1] for x in s) + len(s) + 1) % p
        shear[s] = {x: (x[0], (x[1] + b*x[0]) % p, x[2]) for x in pts}
        check("projective permutation", set(shear[s].values()), set(pts))
    check("adaptive variety", len({tuple(q.values()) for q in shear.values()}) > 1, True)
    exact = estimate = disagreements = 0
    def accept(u, v):
        return int(bool(u & v) ^ ((1, 0, 0) in v))
    for k, n in hist.items():
        for l, m in hist.items():
            real = frozenset(x for x, y in shear[k].items() if y in l)
            truth = accept(k, real)
            answer = 0
            for s, c in first[k].items():
                if ds[s] == 3:
                    raise ValueError("declaration above cutoff")
                pre = frozenset(x for x in pts if shear[s][x] in l)
                answer += c * sum(b * accept(s, v) for v, b in first[pre].items())
            if max(ds[k], ds[l]) < 3:
                check(("adaptive exact", p, k, l), answer, truth)
            exact += n*m*truth
            estimate += n*m*answer
            disagreements += n*m*abs(truth - answer)
    check("adaptive signed charge", charged(Q(disagreements, p**12), total[1]), True)
    check("signed endpoints", tuple(charged(loss, Q(1, p)) for loss in
          (0, Q(2*p + 1, p**2), Q(2*p + 2, p**2))), (False, True, False))
    expected = {2: (1560, 1376, 208), 3: (112968, 110322, 2790),
                5: (20103000, 20018750, 85450)}
    check(("ordered shears", p), (exact, estimate, disagreements), expected[p])
    check("both adaptive outcomes", 0 < exact < p**12, True)
    print("kernel", p, len(hist), tuple(map(str, total)), exact, estimate, disagreements)


def flags(p):
    # Affine chart (1,x,y), ordinary forward and reversed candidate labels.
    points, spaces, _ = geometry(p)
    chart = tuple(v for v in points if v[0])
    by_point = {v: [s for s in spaces if v in s] for v in chart}
    for ordering in (chart, chart[::-1], chart[1::2] + chart[::2]):
        counts = Counter()
        def expand(seq, prefix):
            closure = frozenset() if not seq else frozenset.intersection(
                *(s for s in by_point[seq[0]] if all(v in s for v in seq)))
            if seq:
                check("actual rank increment", dim(p, closure), len(seq))
                if any(v in closure for v in prefix):
                    return
            counts[len(seq)] += 1
            for i, v in enumerate(prefix):
                expand(seq + (v,), prefix[:i])
        expand((), ordering)
        check("order-independent live flags", tuple(counts[d] for d in range(4)),
              (1, p**2, (p**2 + p)*(p-1), (p**2 - 1)*(p-1)))
    # One nonconstant common pin and one equation per direction.
    words = tuple(product(range(p), repeat=3))
    hits = [sum(dot(v, x, p) == 0 for v in chart) for x in words]
    check("chart law", Counter(hits), Counter({0: p-1, p: p**3-p, p**2: 1}))
    check("pair energy", sum(y*(y-1) for y in hits), p**3*(p**2-1))
    check("relative variance", Q(sum((y-p)**2 for y in hits), p**5), Q(p-1, p**2))
    print("flags", p, tuple(counts[d] for d in range(4)), "holes", Q(hits.count(0), p**3))


def permuted(x):
    # First two rows of P, followed by the two untouched coordinates.
    z = ((x >> 2) & 1) + (x >> 3)
    return (x & 12) | (par(x & 13) ^ (z == 0)) | (par(x & 14) << 1)


def graph(key):
    return frozenset(x for x in range(16)
                     if all(((permuted(x) >> j) & 1) ==
                            par(((permuted(x) >> 2) | 4) & ((key >> (3*j)) & 7))
                            for j in range(2)))


def graph_experiment():
    graphs = tuple(graph(k) for k in range(64))
    check("distinct graphs", len(set(graphs)), 64)
    check("nonzero sizes", set(map(len, graphs)), {4})
    for x, y in product(range(16), repeat=2):
        together = sum(x in g and y in g for g in graphs)
        check(("point laws", x, y), together,
              16 if x == y else (0 if x // 4 == y // 4 else 4))
    # Cells on a second nonlinear bank, with all two-bit live affine phases.
    bank = tuple(x ^ ((x & 3) == 3)*4 for x in range(16))
    heavy = variance = extremes = 0
    tests = 0
    for frozen in combinations(range(4), 2):
        live = sorted(set(range(4)) - set(frozen))
        for pin in range(4):
            cell = frozenset(x for x in range(16) if all(
                ((bank[x] >> i) & 1) == ((pin >> j) & 1) for j, i in enumerate(frozen)))
            check("fiber size", len(cell), 4)
            raw = [g & cell for g in graphs]
            light = [s if len(s) <= 2 else frozenset() for s in raw]
            lost = sum(len(s) - len(t) for s, t in zip(raw, light, strict=True))
            heavy += lost
            check("heavy charge", lost * 2 <= sum(len(s)**2 for s in raw), True)
            check("pair bound", Q(sum(len(s)**2 for s in raw), 64*16) <= Q(1, 8), True)
            for a in range(8):
                sign = {x: 1-2*par(a & (4 | sum(((bank[x] >> i) & 1) << j
                                                 for j, i in enumerate(live)))) for x in cell}
                # Conditional means from the second-draw column frequencies.
                freq = {x: sum(x in g for g in light) for x in cell}
                means = [sum(sign[x]*(64-freq[x]) for x in cell - u) for u in light]
                check("expected truncated sign", sum(means),
                      sum(sign[x]*(64-freq[x])**2 for x in cell))
                center = Q(sum(means), 64)
                for u, val in zip(light, means, strict=True):
                    check("conditional center", sum(sum(sign[x] for x in cell - u - v)
                                                   for v in light), val)
                var = sum((v-center)**2 for v in means)
                check("quadratic budget", var <= 64 * 64**2 * 16 * Q(1, 8), True)
                variance += var
                extremes += max(means)-min(means)
                tests += 1
    check("weighted centers", (tests, heavy, variance, extremes),
          (192, 96, 21053628, 29472))
    check("changing conditional means", min(variance, extremes) > 0, True)
    print("graphs", len(graphs)**2, "phases", tests, "mass", heavy, "variance", variance,
          "ranges", extremes)


def certificate_experiment():
    # Exhaust the exact span obstruction for every function on a nonlinear 3-bit image.
    rows = tuple((1 | ((x ^ (4 * int((x & 3) == 3))) << 1)) for x in range(8))
    masks = tuple(sum(par(row & f) << i for i, row in enumerate(rows)) for f in range(16))
    check("full span", len(set(masks)), 16)
    guards = [255] + [sum(int(((row >> bit) & 1) == value) << i
                          for i, row in enumerate(rows))
                      for bit in range(1, 4) for value in (0, 1)]
    counts = Counter()
    for pos in range(256):
        covered = span_covered = 0
        for g in guards:
            neg = g & ~pos
            span = {0}
            for i, row in enumerate(rows):
                if (neg >> i) & 1:
                    span |= {x ^ row for x in span}
            for mask in masks:
                if not (mask & neg):
                    covered |= g & mask
            span_covered |= sum(1 << i for i, row in enumerate(rows)
                                if (g >> i) & 1 and row not in span)
        check(("dual criterion", pos), span_covered, covered)
        counts[pos == covered] += 1
    checks = 0
    for bits in product((0, 1), repeat=5):
        signs = Counter((-1)**(sum(a*b for a, b in zip(bits, coeff, strict=True)) % 2)
                        for coeff in product((0, 1), repeat=5))
        check(("OR compression", bits), (signs[1], signs[-1]),
              (16, 16) if any(bits) else (32, 0))
        checks += 1
    check("genuine missing certificates", (counts[True], counts[False]), (244, 12))
    print("certificates", counts[True], counts[False], "compression", checks*32)


def virtual_table():
    return tuple((x, (x >> 2).bit_count() % 3, permuted(x) & 3) for x in range(16))


def verify_table(rows):
    if tuple(x for x, _, _ in rows) != tuple(range(16)):
        return False
    for x, z, y in rows:
        feasible = [(t, a) for t in range(3) for a in range(4)
                    if ((x >> 2).bit_count() - t) % 3 == 0
                    and (a + (x & 13).bit_count() + (t == 0)) % 2 == 0
                    and ((a >> 1) + (x & 14).bit_count()) % 2 == 0]
        if feasible != [(z, y)]:
            return False
    return True


def records(data, coins):
    # Physical order is side, site, share. Each tuple is one printed sign twice.
    a, h = coins[:2]
    printed = []
    for side, word in enumerate(data):
        for site in range(3):
            mask = a ^ (side & h) ^ ((word >> site) & 1)
            coin = coins[2 + 3*side + site]
            printed.extend(((mask ^ coin, mask ^ coin), (coin, coin)))
    return tuple(printed)


def run_reader(side, printed):
    # First two queries can complete a hidden split. Third can repeat or go public.
    selected = tuple(pair[0] if j // 6 == side else 0 for j, pair in enumerate(printed))
    q0 = 6*(1-side) + 2*((selected[6*side]+selected[6*side+2]) % 3)
    a = printed[q0][0]
    q1 = q0+1 if a else q0
    b = printed[q1][1]
    q2 = (q0+2) % 12 if b else 6*side+5
    return selected, ((q0, 0, a), (q1, 1, b), (q2, 0, printed[q2][0]))


def print_ok(w):
    data, coins, side, table, _, _ = w
    if (len(data) != 2 or any(i not in range(4) for i in data) or
            len(coins) != 8 or any(b not in (0, 1) for b in coins) or
            len(table) != 12 or side not in (0, 1)):
        return False
    for j, row in enumerate(table):
        c, off = divmod(j, 6)
        i, u = divmod(off, 2)
        v = coins[2 + j//2]
        if not u:
            v = (v + coins[0] + c*coins[1] + (data[c] >> i)) % 2
        if row != (v, v):
            return False
    return True


def trace_ok(w):
    data, _, side, table, trace, _ = w
    if len(trace) != 12 or any(v != ((j//6 == side)*table[j][0]) for j, v in enumerate(trace)):
        return False
    v = [trace[j] ^ trace[j+1] for j in range(6*side, 6*side+6, 2)]
    possible = [(y, coeff) for y in range(4) for coeff in range(2)
                if all((v[i] ^ ((y >> i) & 1)) == coeff for i in range(3))]
    return possible == [(data[side], v[2])]


def path_ok(w):
    _, _, side, table, trace, path = w
    if len(path) != 3:
        return False
    first = side*6
    idx = 6 - first + 2*(trace[first] + trace[first+2])
    for k, (loc, replica, value) in enumerate(path):
        if (loc, replica) != (idx, k % 2) or value != table[loc][replica]:
            return False
        if k == 0:
            start = idx
            idx += value
        elif k == 1:
            idx = (start+2) % 12 if value else first+5
    return True


def make_trace(data, coins, side):
    table = records(data, coins)
    return (data, coins, side, table, *run_reader(side, table))


def privacy():
    laws = {}
    upgrades = repeats = count = 0
    for data in product(range(4), repeat=2):
        for side in range(2):
            law = Counter()
            for coins in product(range(2), repeat=8):
                w = make_trace(data, coins, side)
                check("printed signs", print_ok(w), True)
                check("decoder", trace_ok(w), True)
                check("adaptive path", path_ok(w), True)
                law[w[4:]] += 1
                repeats += w[5][1][0] == w[5][0][0]
                count += 1
                if not par(data[side]) and par(data[1-side]):
                    check("old legal, sibling rejected",
                          (data[side] in (0, 3), data[1-side] in (1, 2)), (True, True))
                    for replacement in (0, 3):
                        fresh = list(data)
                        fresh[1-side] = replacement
                        after = make_trace(tuple(fresh), coins, side)
                        changed = [i for i, (a, b) in enumerate(zip(w[3], after[3], strict=True))
                                   if a != b]
                        delta = replacement ^ data[1-side]
                        check("upgrade sign locations", changed,
                              [6*(1-side) + 2*i for i in range(2) if delta & (1 << i)])
                        check("old selected wires", w[4], after[4])
                        sibling = make_trace(tuple(fresh), coins, 1-side)
                        check("new sibling", (trace_ok(sibling), par(fresh[1-side])), (True, 0))
                        upgrades += 1
            key = (side, data[side])
            check("adaptive joint law", law, laws.setdefault(key, law))
    check("nonconstant split", (count, repeats, upgrades), (8192, 4096, 4096))
    check("individual supports", [len(law) for law in laws.values()], [60]*8)
    print("privacy", count, repeats, upgrades, "support", sum(map(len, laws.values())))


def replace(seq, pos, value):
    return seq[:pos] + (value,) + seq[pos+1:]


def data_checks():
    p = 3
    pts, spaces, hist = geometry(p)
    label = next(s for s in spaces if len(s) == p+1)
    w = dict(hist=dict(hist), column=coefficients(p, spaces, 1, 3)[label],
             matrix=(13, 14), equations=virtual_table(), graph=tuple(sorted(graph(45))),
             flags=(1, 9, 24, 16), trace=make_trace((3, 2), (1, 1, 0, 1, 0, 1, 0, 1), 0),
             compression=tuple(sum(1-2*par(v & k) for k in range(32)) for v in range(32)))

    def kernel_law(z):
        law = z["hist"]
        return (set(law) == set(hist) and all(law[u] == prod(p**2-p**j
                for j in range(3-dim(p, u))) for u in law))

    def inversion(z):
        c = z["column"]
        return set(c) == {s for s in hist if s <= label} and all(
            sum(b for s, b in c.items() if u <= s) == (u == label)
            for u in c)

    def distances(z):
        a, b = z["matrix"]
        return all(0 < v < 16 and v.bit_count() >= 2 for v in (a, b, a ^ b)) and all(
            par(a & (1 << j)) + par(b & (1 << j)) >= 1 for j in range(4))

    def graph_law(z):
        return z["graph"] == tuple(x for x, _, b in z["equations"]
                                   if b == (0 if x & 4 else 3))

    def counts(z):
        return z["flags"] == tuple(
            (choose(p, 3, h) - choose(p, 2, h)) * prod(p**j-1 for j in range(1, h))
            if h else 1 for h in range(4))

    tests = {"kernel": kernel_law, "inversion": inversion, "distance": distances,
             "definitions": lambda z: verify_table(z["equations"]), "graph": graph_law,
             "flags": counts, "compression": lambda z: z["compression"] == (32,)+(0,)*31,
             "print": lambda z: print_ok(z["trace"]), "decoder": lambda z: trace_ok(z["trace"]),
             "transcript": lambda z: path_ok(z["trace"])}
    edits = {}
    def damage(name, obligation, key, value):
        edits[name] = (obligation, {**w, key: value})
    damage("omit-whole", "kernel", "hist", {s: n for s, n in hist.items() if len(s) < len(pts)})
    damage("wrong-nullity", "kernel", "hist", {**hist, label: 0})
    damage("reverse-sign", "inversion", "column", {**w["column"], label: -1})
    damage("missing-line", "inversion", "column", {label: 1})
    damage("zero-column", "distance", "matrix", (9, 10))
    damage("row-duplicate", "distance", "matrix", (13, 13))
    damage("out-of-domain", "distance", "matrix", (13, 30))
    for j, row in enumerate(((0, 1, 1), (0, 0, 0), (0, 0, 5))):
        damage("residue-"+str(j), "definitions", "equations", replace(w["equations"], 0, row))
    damage("missing-input", "definitions", "equations", w["equations"][:-1])
    damage("empty-graph", "graph", "graph", ())
    damage("lost-graph-hit", "graph", "graph", w["graph"][1:])
    damage("ignore-forced", "flags", "flags", (1, 9, 36, 84))
    damage("zero-signs", "compression", "compression", (0,)*32)
    damage("constant-input", "compression", "compression", (32,)*32)
    tr = w["trace"]
    for j in (0, 7, 11):
        damage("print-"+str(j), "print", "trace",
               replace(tr, 3, replace(tr[3], j, (tr[3][j][0], 1-tr[3][j][1]))))
    damage("high-bit-word", "print", "trace", replace(tr, 0, (7, 2)))
    damage("short-word", "print", "trace", replace(tr, 0, (3,)))
    damage("invalid-side", "print", "trace", replace(tr, 2, 2))
    damage("long-print", "print", "trace", replace(tr, 3, tr[3]+((1, 1),)))
    damage("invalid-coin", "print", "trace", replace(tr, 1, replace(tr[1], 0, 2)))
    damage("different-coins", "print", "trace", replace(tr, 1, (0,)*8))
    damage("wire", "decoder", "trace", replace(tr, 4, replace(tr[4], 7, 1)))
    for j, v in enumerate(tr[5]):
        damage("response-"+str(j), "transcript", "trace",
               replace(tr, 5, replace(tr[5], j, (v[0], v[1], 1-v[2]))))
    damage("wrong-copy", "transcript", "trace", replace(tr, 5, replace(tr[5], 0,
           (tr[5][0][0], 1, tr[5][0][2]))))
    damage("other-input-path", "transcript", "trace",
           replace(tr, 5, make_trace((3, 2), (0,)*8, 0)[5]))
    return w, tests, edits


def saturation():
    # Full virtual vector, one physical probe, and one answer. All 256 inputs.
    laws = [Counter(), Counter()]
    counts = [Counter(), Counter()]
    for x in range(256):
        z = (x & 12).bit_count()
        y = (par(x & 93) ^ (z == 0), par(x & 174))
        label = par(x & 48)
        coin = par(x & 192)
        out = (coin, coin ^ label)
        counts[label][sum(out)] += 1
        for j, k in product(range(8), range(2)):
            laws[label][z, y, j, (x >> j) & 1, k, out[k]] += 1
    check("joint saturation", laws[0], laws[1])
    check("opposite OR", counts, [Counter({0: 64, 2: 64}), Counter({1: 128})])
    print("saturation", len(laws[0]), "gap", Q(counts[0][0]-counts[1][0], 128))


def main():
    for p in (2, 3, 5):
        lattice(p)
        flags(p)
    rows = virtual_table()
    check("all defining equations", verify_table(rows), True)
    check("bijective nonlinear scores", sorted(map(permuted, range(16))), list(range(16)))
    check("nonlinear rectangle", permuted(0) ^ permuted(4) ^ permuted(8) ^ permuted(12), 1)
    graph_experiment()
    certificate_experiment()
    privacy()
    saturation()
    original, tests, edits = data_checks()
    for name, test in tests.items():
        check(("positive", name), test(original), True)
    for case, (want, candidate) in edits.items():
        first = next((name for name, test in tests.items() if not test(candidate)), None)
        check(("first failed obligation", case), first, want)
    print("targeted", len(edits))


if __name__ == "__main__":
    main()
