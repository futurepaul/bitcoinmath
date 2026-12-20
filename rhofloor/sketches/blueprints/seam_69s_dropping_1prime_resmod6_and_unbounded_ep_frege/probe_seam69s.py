"""Exact finite diagnostics for Seam 69S. No asymptotic estimate is sampled."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def check(condition, name):
    if not condition:
        raise ValueError(name)


def rank(rows, p):
    pivots = {}
    for raw in rows:
        row = [v % p for v in raw]
        for i, a in enumerate(row):
            if not a:
                continue
            if i not in pivots:
                pivots[i] = [x * pow(a, -1, p) % p for x in row]
                break
            row[:] = [(x - a*y) % p for x, y in zip(row, pivots[i], strict=True)]
    return len(pivots)


def degree(tab, p):
    coeff = list(tab)
    n = len(coeff)
    check(n.bit_count() == 1, "power of two")
    for j in range(n.bit_length()-1):
        bit = 1 << j
        for s in range(n):
            if s & bit:
                coeff[s] -= coeff[s ^ bit]
    return max((s.bit_count() for s, x in enumerate(coeff) if x % p), default=-1)


def projections():
    degrees = []
    checksums = []
    for p, q in ((2, 3), (3, 2)):
        for d in range(1, 10):
            counts = [s.bit_count() for s in range(1 << d)]
            pieces = [degree([int(w % q == j) for w in counts], p) for j in range(q)]
            check(max(pieces) == d, "foreign channel")
            degrees.extend(pieces)
        for tab, answer in (([0]*32, -1), ([1]*32, 0),
                            ([s.bit_count() for s in range(32)], 1),
                            ([((s >> 1) & 1)*(s & 1) for s in range(32)], 2)):
            check(degree(tab, p) == answer, "low-degree control")
        checksums.append(sum((i+1)*v for i, v in enumerate(degrees)))
    # Ten unit switches on private squares, with two independent CRT rows.
    cols = ((1, 4), (1, 4), (1, 4), (1, 4), (1, 4),
            (2, 3), (2, 3), (2, 3), (2, 3), (2, 3))
    answers = {}
    for bits in product(range(2), repeat=len(cols)):
        key = tuple(sum(t*v[j] for v, t in zip(cols, bits, strict=True)) % 6
                    for j in range(2))
        answers.setdefault(key, bits)
    weighted = 0
    for i, j in product(range(6), repeat=2):
        selected = answers[-i % 6, -j % 6]
        a, b = sum(selected[:5]), sum(selected[5:])
        check(((i+a+2*b) % 6, (j+4*a+3*b) % 6) == (0, 0), "one CRT assignment")
        weighted += (6*i+j+1)*sum((r+1)*v for r, v in enumerate(selected))
    shifts = []
    for t in range(5):
        # Cross edges (00,01,10,11), path edges (left 0,1 and right 0,1).
        word = (t, -t, -t, t, -t, t, t, -t)
        boundary = [0]*8
        for (u, v), value in zip(((0, 4), (1, 6), (2, 5), (3, 7),
                                  (0, 1), (2, 3), (4, 5), (6, 7)), word, strict=True):
            boundary[u] += value
            boundary[v] -= value
        check(boundary == [0]*8, "square circulation")
        shifts.append(sum((a+1)**3*(x % 5) for a, x in enumerate(word)))
    # Perfect energy and bias, with the six-cell equality still dense.
    g = tuple(product(range(6), repeat=2))
    a = [tuple([x]*4+[y]*4) for x, y in g]
    b = [(x, -x, y, -y, x, -x, y, -y) for x, y in g]
    residues = Counter(sum(x*y for x, y in zip(u, v, strict=True)) % 6
                       for u in a for v in b)
    ternary = {tuple(x % 3 for x in u) for u in a}
    diffs = Counter(tuple((x-y) % 3 for x, y in zip(u, v, strict=True))
                    for u in ternary for v in ternary)
    return (tuple(checksums), tuple((1-x*x) % 6 for x in range(6)),
            len(answers), weighted, tuple(shifts), tuple(sorted(residues.items())),
            sum(z*z for z in diffs.values()))


def graph():
    # Indegree two, one possible loss per incoming edge. Freeze all names.
    labels = [set(s) for s in ("abc", "bcd", "ace", "bcde", "acde", "cde",
                               "bce", "abc", "abcde", "bcd", "bde", "ade", "acd")]
    parents = ((), (0,), (0,), (1,), (2,), (3, 4), (5,), (6,), (5, 7),
               (1, 6), (9,), (10,), (11, 4))
    children = [[] for _ in labels]
    marks = [set() for _ in labels]
    for v, ps in enumerate(parents):
        for u in ps:
            dropped = labels[u] - labels[v]
            check(len(dropped) <= 1, "edge loss")
            marks[v].update(dropped)
            children[u].append(v)
    universe = sorted(set.union(*labels))
    vertices = set(range(len(labels)))
    freq = Counter(x for s in labels for x in s)
    totals = Counter()
    for mask in range(1 << len(universe)):
        selected = {x for i, x in enumerate(universe) if mask >> i & 1}
        terminals = {v for v, drops in enumerate(marks) if drops & selected}
        cross = {x: sum(x in s and bool((d & selected)-{x})
                        for s, d in zip(labels, marks, strict=True)) for x in selected}
        anchors = [sorted(s & selected)[:2] for s in labels]
        costs = [sum(cross[x] for x in pair) for pair in anchors]
        rich = {v for v in vertices if len(anchors[v]) == 2}
        totals["weight"] += sum(costs)
        totals["terminals"] += len(terminals)
        totals["poor"] += len(vertices-rich)
        # Induced deletions keep the original charges. Include lost centers.
        for removed in (set(), {0}, {1, 7}, {3, 5, 10}, {2, 6, 8, 9}):
            live = vertices - removed
            first = {}
            for u in sorted(live, reverse=True):
                hits = set()
                for v in set(children[u]) & live:
                    hits.update({v} if v in terminals else first[v])
                first[u] = hits
                if u in rich:
                    check(len(hits) <= costs[u], "distinct cross charge")
                    for v in hits:
                        check(any(x in labels[v] and (marks[v] & selected)-{x}
                                  for x in anchors[u]), "surviving anchor")
                totals["pairs"] += len(hits)
            for u in live & terminals:
                layers = [{u}]
                seen = {u}
                for _ in range(len(live)):
                    new = {y for x in layers[-1] if x == u or x not in terminals
                           for y in children[x] if y in live-seen}
                    if not new:
                        break
                    layers.append(new)
                    seen.update(new)
                check(first[u] == (seen & terminals)-{u}, "BFS versus recursion")
                for a in (1, 2):
                    if len(layers) <= 2*a+1:
                        continue
                    if not (set.union(*layers[a+1:2*a+1])-terminals) <= rich:
                        continue
                    near = set.union(*layers[:2*a+1]) & first[u]
                    far = first[u] - near
                    pool = layers[a+1:2*a+1]
                    layer = min(pool, key=lambda s: sum(costs[v] for v in s-terminals))
                    bill = sum(costs[v] for v in layer-terminals)
                    check(a*bill <= sum(costs[v] for part in pool for v in part-terminals),
                          "weighted layer")
                    check(far <= set().union(*(first[v] for v in layer-terminals)),
                          "suffix coverage")
                    check(len(far) <= bill, "far endpoints")
                    totals["far"] += len(far)
                    totals["bill"] += bill
    check(totals["weight"] <= 2*len(labels)*max(freq.values())*2*16, "sampling mean")
    return tuple(totals[k] for k in ("terminals", "poor", "weight", "pairs", "far", "bill"))


def multiply_forms(forms, cap):
    poly = {(0,)*len(forms[0]): 1}
    for form in forms:
        out = Counter()
        for mon, coeff in poly.items():
            for i, x in enumerate(form):
                if x and mon[i] < cap:
                    key = mon[:i]+(mon[i]+1,)+mon[i+1:]
                    out[key] += coeff*x
        poly = {t: a % 3 for t, a in out.items() if a % 3}
    return poly


def derivative(poly, i):
    return {m[:i]+(m[i]-1,)+m[i+1:]: v*m[i] % 3
            for m, v in poly.items() if m[i]}


def span(polys):
    keys = sorted(set().union(*polys))
    return rank(([poly.get(k, 0) for k in keys] for poly in polys), 3)


def permanent():
    def profile(forms):
        f = multiply_forms(forms, 2)
        d = [derivative(f, i) for i in range(5)]
        d2 = [derivative(g, i) for g in d for i in range(5)]
        projected = [{m: v for m, v in g.items() if max(m) == 1} for g in d2]
        p3 = [multiply_forms(t, 1) for t in combinations(forms, 3)]
        check(span(projected+p3) == span(projected) == span(p3), "cubic projection")
        return span(d), span(d2), span(p3), min(m.count(2) for m in f)
    curves = []
    eye = tuple(tuple(int(i == j) for i in range(5)) for j in range(5))
    for k in range(3):
        forms = list(eye)
        for i in range(0, 2*k, 2):
            forms[i] = tuple(a+b for a, b in zip(eye[i], eye[i+1], strict=True))
            forms[i+1] = tuple(a-b for a, b in zip(eye[i], eye[i+1], strict=True))
        curves.append(profile(forms))
    # Every nonzero quartic sum on a three-coordinate block.
    triples = tuple(product(range(3), repeat=3))
    hist = Counter()
    edges = tuple(combinations(range(3), 2))
    for weights in triples[1:]:
        allowed = []
        for v in triples:
            a = [0]*3
            mixed = []
            for w, (i, j) in zip(weights, edges, strict=True):
                mixed.append(w*v[i]*v[j] % 3)
                a[j] += w*v[i]*v[i]
                a[i] += w*v[j]*v[j]
            if not any(mixed) and all(s % 3 == 0 for s in a):
                allowed.append(v)
        hist[len(allowed), rank(allowed, 3)] += 1
    # Direct top products, including the hard case with no 4-minor.
    full = []
    for s in (forms, list(reversed(eye)), [tuple(u[1:]+u[:1]) for u in forms]):
        values = Counter()
        for cols in combinations(forms+s, 5):
            v = multiply_forms(cols, 1).get((1,)*5, 0)
            full_term = multiply_forms(list(eye)+list(cols), 2).get((2,)*5, 0)
            check(v == full_term, "identity completion")
            values[v] += 1
        full.append(tuple(values[j] for j in range(3)))
    return tuple(curves), tuple(sorted(hist.items())), tuple(full)


def menu():
    # Two disjoint prisms. Vertical functions on 12 edges, then three
    # unrestricted tables on the horizontal pairs. Normalize constants away.
    rows = []
    for e, a in product(range(12), range(5)):
        row = [0]*120
        for j in range(3):
            i = 3*(e//3)+j
            old = a if e == i else 0
            if old:
                row[4*i+old-1] -= 1
            if old != 4:
                row[4*i+old] += 1
        before = [0]*12
        before[e] = a
        after = list(before)
        for i in range(3*(e//3), 3*(e//3)+3):
            after[i] = (before[i]+1) % 5
        exact = [int(new == k)-int(old == k)
                 for old, new in zip(before, after, strict=True) for k in range(1, 5)]
        check(row == exact+[0]*72, "triangle truth table")
        rows.append(row)
    vertical = rows[:]
    for side, j, a, r, s in product(range(2), range(3), range(5), range(5), range(5)):
        row = [0]*120
        other = (j+1) % 3
        for layer, old, new, partner in ((j, a, (a+1) % 5, r), (other, 0, 4, s)):
            for val, delta in ((old, -1), (new, 1)):
                index = 5*val+partner if side == 0 else val+5*partner
                if index:
                    row[47+24*layer+index] += delta
        # At the right triangle go j -> other, at the left reverse it.
        row[4*(6*side+3+j)] += 1
        row[4*(6*side+j)+3] += 1
        old_pairs = [[0, 0] for _ in range(3)]
        old_pairs[j][side] = a
        old_pairs[j][1-side] = r
        old_pairs[other][1-side] = s
        new_pairs = [list(t) for t in old_pairs]
        new_pairs[j][side] = (a+1) % 5
        new_pairs[other][side] = 4
        exact = [int(z == new)-int(z == old)
                 for old, new in zip(old_pairs, new_pairs, strict=True)
                 for z in ([x, y] for x, y in product(range(5), repeat=2) if x+y)]
        check(row[48:] == exact, "rectangle truth table")
        rows.append(row)
    # Connectivity after prescriptions on a rectangle and its partner.
    edges = tuple((v, 3*(v//3)+(v+1) % 3) for v in range(6))+((0, 3), (1, 4), (2, 5))
    tails = []
    for omitted in ({0, 1, 2}, {3, 4, 5}, {0, 3, 6, 7}, {6, 7}, {6, 7, 8}):
        reached = {0}
        for _ in range(5):
            for i, (u, v) in enumerate(edges):
                if i not in omitted and reached & {u, v}:
                    reached.update((u, v))
        tails.append(len(reached))
    return len(rows), tuple((rank(vertical, p), rank(rows, p)) for p in (2, 3)), tuple(tails)


def endpoints():
    stages = 0
    sums = [0]*6
    initial = []
    for q in (2, 3, 6):
        runs = 0
        for word in product(range(2), repeat=6):
            terms = [1-word[0], word[1]*word[4], word[2]*word[5],
                     1-word[0]*word[3], word[3], 1-word[5], 1, 1]
            prefix = [0]
            for bit in terms:
                prefix.append((prefix[-1]+bit) % q)
            check(prefix[0] == 0, "empty sum")
            runs += int(prefix[0] == 0)
            for i, bit in enumerate(terms):
                old = sum(terms[:i]) % q
                check(old == prefix[i], "prior residue")
                for j in range(q):
                    x, z, y = old == j, old == (j-1) % q, prefix[i+1] == j
                    check(y == (z if bit else x), "multiplexer")
                    check(all((bit or x or not y, bit or not x or y,
                               not bit or not y or z, not bit or y or not z)), "signed clauses")
                    sums[j] += (i+1)*(q+1)*int(y)
                    stages += 1
        initial.append(runs)
    return tuple(initial), stages, tuple(sums)


def walsh():
    side = range(16)
    sign = [[(-1)**((x & y).bit_count()) for y in side] for x in side]
    for i, j in product(side, repeat=2):
        dot = sum(u*v for u, v in zip(sign[i], sign[j], strict=True))
        check(dot == 16*int(i == j), "orthogonality")
    cells = list(product(range(3), repeat=4))
    squared = []
    errors = []
    for coef in cells:
        table = [[(sum(c for i, c in enumerate(coef) if (x & y) >> i & 1)**2) % 3
                  for y in side] for x in side]
        squared.append(rank(table, 3))
        errors.append(sum(1-2*table[x][y] != sign[x][y] for x, y in product(side, repeat=2)))
    for mask in side:
        count = sum((sum(c for i, c in enumerate(coef) if mask >> i & 1)**2) % 3
                    for coef in cells)
        check(Fraction(3*count, 2*len(cells)) == int(mask != 0), "ternary OR")
    bad = sum(int(bool(x & y)) != (x & y).bit_count() % 2 for x, y in product(side, repeat=2))
    # An affine transcript through zero on each side, with eight switches.
    masks = [s for s in range(256) if ((s & 15).bit_count()-(s >> 4).bit_count()) % 6 == 0]
    small = [[(-1)**((x & y).bit_count()) for y in masks] for x in masks]
    mass = sum(sum(row) for row in small)
    check(mass**2 <= 256*len(masks)**2, "spectral discrepancy")
    # #112 with one forbidden joint bit, width two, b=1, star probability 1/5.
    # On the all-live event the only hard path deletes the failing point.
    overlay = Fraction()
    for live in range(4):
        for fixed in range(4):
            point = [s for s in range(4) if ((s ^ fixed) & (3 ^ live)) == 0]
            hard = int(len(point) == 4)
            for s in point:
                easy = int(hard or s != 3)
                check(easy*(1-hard*int(s == 3)) == int(s != 3), "signed overlay")
            overlay += Fraction(4**(2-live.bit_count()), 100)*(1+hard)
    return (rank(sign, 3), tuple(sorted(Counter(squared).items())), min(errors), bad,
            len(masks), rank(small, 3), mass, overlay)


def evidence():
    return dict(crt=projections(), dag=graph(), permanent=permanent(),
                prism=menu(), append=endpoints(), rigidity=walsh())


EXPECTED = {
    "crt": ((2301, 5826), (1, 0, 3, 4, 3, 0), 36, 20811,
            (0, 3312, 3264, 3216, 3168), ((0, 1296),), 729),
    "dag": (152, 186, 1665, 1340, 23, 122),
    "permanent": (((5, 10, 10, 0), (5, 10, 7, 1), (5, 10, 4, 2)),
                  (((1, 0), 14), ((3, 1), 6), ((5, 2), 6)),
                  ((244, 4, 4), (202, 34, 16), (188, 44, 20))),
    "prism": (810, ((48, 120), (48, 120)), (6, 6, 6, 6, 3)),
    "append": ((64, 64, 64), 5632, (8637, 9492, 5937, 3262, 3066, 1862)),
    "rigidity": (16, ((0, 1), (1, 8), (3, 24), (6, 32), (10, 16)),
                 18, 55, 70, 34, 676, Fraction(26, 25)),
}


def data_checks():
    w = evidence()
    tests = {key: (lambda z, k=key: z[k] == EXPECTED[k]) for key in EXPECTED}
    corrupt = {}

    def damage(label, key, pos, value):
        part = list(w[key])
        part[pos] = value
        corrupt[label] = key, {**w, key: tuple(part)}

    damage("native degree only", "crt", 0, (2301, 2301))
    damage("collapse idempotents", "crt", 1, (1, 0, 0, 0, 0, 0))
    damage("missing CRT cell", "crt", 2, 35)
    damage("independent completions", "crt", 3, 20810)
    damage("reverse circulation", "crt", 4, (0, 3168, 3216, 3264, 3312))
    damage("leaked residue", "crt", 5, ((0, 1295), (1, 1)))
    damage("missing differences", "crt", 6, 728)
    damage("tail cuts", "dag", 0, 153)
    damage("weak richness", "dag", 1, 185)
    damage("allow own mark", "dag", 2, 1666)
    damage("stale reachability", "dag", 3, 1341)
    damage("ignore long paths", "dag", 4, 0)
    damage("cheaper layer", "dag", 5, 121)
    damage("singular Hessian", "permanent", 0, ((5, 9, 10, 0),)+w["permanent"][0][1:])
    damage("full quartic kernel", "permanent", 1, (((1, 0), 14), ((3, 1), 6), ((5, 3), 6)))
    damage("minor sign transfer", "permanent", 2, ((244, 3, 5),)+w["permanent"][2][1:])
    damage("lost option", "prism", 0, 809)
    damage("binary span only", "prism", 1, ((48, 120), (48, 119)))
    damage("three free links", "prism", 2, (6, 6, 6, 6, 6))
    damage("missing anchor", "append", 0, (64, 63, 64))
    damage("template omission", "append", 1, 5631)
    damage("residue transfer", "append", 2, (8638, 9491, 5937, 3262, 3066, 1862))
    damage("lost Walsh row", "rigidity", 0, 15)
    damage("compression solves parity", "rigidity", 2, 0)
    damage("OR equals parity", "rigidity", 3, 0)
    damage("full rank after conditioning", "rigidity", 5, 70)
    damage("bias vanishes", "rigidity", 6, 0)
    damage("missing hard path", "rigidity", 7, Fraction(1))
    check(len(corrupt) == 28, "unique corruptions")
    return w, tests, corrupt


def main():
    w, tests, corrupt = data_checks()
    for key, test in tests.items():
        check(test(w), key)
    for expected, candidate in corrupt.values():
        failure = next((k for k, fn in tests.items() if not fn(candidate)), None)
        check(failure == expected, "first failing obligation")
    for key, value in w.items():
        print(key, value)
    print("targeted", len(corrupt))


if __name__ == "__main__":
    main()
