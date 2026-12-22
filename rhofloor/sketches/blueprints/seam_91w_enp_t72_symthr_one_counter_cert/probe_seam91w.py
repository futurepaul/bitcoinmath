"""Finite integer and rational examples for the six sections of SEAM_REPORT."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def require(ok, name):
    if not ok:
        raise RuntimeError(name)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def bits(n):
    return tuple(product(range(2), repeat=n))


def live(rows):
    return tuple(i for i, col in enumerate(zip(*rows, strict=True))
                 if min(col) != max(col))


def pivot(w, active, bound):
    alphabet = range(-bound, bound+1)
    scales = {abs(F(x, a)) for x in w for a in alphabet if a} | {F(0)}
    options = []
    for d in sorted(scales):
        c = tuple(next((j for j in alphabet if d*j == x and x), 0) for x in w)
        e = tuple(x-d*j for x, j in zip(w, c, strict=True))
        options.append((sum(e[i] != 0 for i in active), d, c, e))
    return min(options)


def recipes():
    big = 2**79+19
    w = (5, -10, big, 2*big, -31)
    groups = [tuple((a, b, 0, 0, a & b) for a, b in bits(2)),
              tuple((1, 1, a, b, a ^ b) for a, b in bits(2))]
    require([live(g) for g in groups] == [(0, 1, 4), (2, 3, 4)], "straddlers")
    costs = []
    for g in groups:
        cost, d, c, e = pivot(w, live(g), 2)
        costs.append((cost, d))
        for ref, row in product(g, repeat=2):
            delta = tuple(a-b for a, b in zip(row, ref, strict=True))
            restore = dot(w, ref)+d*dot(c, delta)+dot(e, delta)
            require(restore == dot(w, row), "shifted scalar")
            require(d*dot(c, row)+dot(e, row) == restore, "full count")
    require(costs == [(1, 5), (1, big)], "moving pivot")
    require(pivot(w, range(5), 2)[0] == 3, "global misses")
    require(pivot((1, 3, -2), (0, 1, 2), 3)[0] == 0, "ratio limit")
    require(pivot((0, 0), (0, 1), 1)[1] == 0, "zero pivot")
    vectors = tuple(product(range(-1, 2), repeat=2))
    n = 0
    for a, b in combinations(vectors, 2):
        det = a[0]*b[1]-a[1]*b[0]
        if not det:
            continue
        for c in vectors:
            left = c[0]*b[1]-c[1]*b[0]
            right = a[0]*c[1]-a[1]*c[0]
            for d in ((2, big), (0, -1)):
                require(det*dot(c, d) == left*dot(a, d)+right*dot(b, d),
                        "cleared basis dependence")
            n += 1
    require(n == 216, "basis triples")
    return costs


def lines():
    # Adjacent lattice lines on the centered binomial grid.
    m = tuple(comb(6, i) for i in range(7))
    peaks = []
    for u, v in ((1, -1), (1, 1), (1, 0)):
        def mass(i, j):
            return m[i]*m[j] if 0 <= i < 7 and 0 <= j < 7 else 0
        mx = Counter()
        for i, j in product(range(7), repeat=2):
            mx[v*i-u*j] = max(mx[v*i-u*j], mass(i, j))
        variation = sum(abs(mass(i, j)-mass(i-u, j-v))
                        for i, j in product(range(-1, 8), repeat=2))
        require(variation == 2*sum(mx.values()), "line variation")
        peaks.append(sum(mx.values()))
    require(peaks == [1716, 1716, 1280], "lattice maxima")
    signs = tuple(product((-1, 1), repeat=5))
    columns = [tuple(dot(s, x) > 0 for s in signs) for x in signs]
    hist = Counter(len(live(pair)) for pair in combinations(columns, 2))
    by_distance = {}
    for (x, a), (y, b) in combinations(zip(signs, columns, strict=True), 2):
        distance = (5-dot(x, y))//2
        by_distance.setdefault(distance, set()).add(len(live((a, b))))
    require(by_distance == {1: {12}, 2: {12}, 3: {20}, 4: {20}, 5: {32}},
            "majority separation")
    require(hist == {12: 240, 20: 240, 32: 16}, "all sign pairs")
    return peaks


def lift(x, r):
    return sum(comb(2*r-1, j)*x**j*(1-x)**(2*r-1-j)
               for j in range(r, 2*r))


def arithmetic():
    total = 0
    for q, r, b, c in product((2, 3, 5, 7), range(1, 5), range(2), range(-3, 4)):
        require(lift(q*c+b, r) % q**r == b, "bit lift")
        total += 1
    require(total == 224, "lifting domain")
    for low, width in product(range(4), range(1, 7)):
        for j in range(width):
            # Newton forward interpolation of shifted delta.
            diff = [int(i == j) for i in range(width)]
            coef = []
            while diff:
                coef.append(diff[0])
                diff = [v-u for u, v in zip(diff, diff[1:])]
            values = []
            for w in range(low, low+width):
                sym = [1]+[0]*(width-1)
                for i in range(low+width):
                    sym = [x+(i < w)*y for x, y in zip(sym, [0]+sym)]
                require(sym == [comb(w, t) for t in range(width)], "elementary")
                shifted = [sum(sym[a]*((-1)**(t-a))*comb(low+t-a-1, t-a)
                               for a in range(t+1)) if low else sym[t]
                           for t in range(width)]
                values.append(dot(coef, shifted))
            require(values == [int(i == j) for i in range(width)], "window")
    penalties = []
    for row in bits(5):
        values = [2*dot(row, mask)-sum(row) for mask in bits(5)]
        w = sum(row)
        require(sum(t**4 for t in values) == 32*(3*w*w-2*w), "centered moment")
        penalties.append(values)
    for prefix in bits(3):
        def cost(p):
            return sum(v**4 for line in penalties for v, m in zip(line, bits(5), strict=True)
                       if m[:len(p)] == p)
        require(cost(prefix) == sum(cost(prefix+(i,)) for i in range(2)), "seed split")
    return total


def digit(x, place, radix):
    return (-1 if x < 0 else 1)*(abs(x)//place % radix)


def escape(ds, base, cap):
    exact = 0
    previous = 0
    alarms = []
    count = 0
    for j, d in enumerate(ds):
        local = base*previous+d
        if abs(local) > cap:
            alarms.append((j, local > cap))
        count += sum(exact == s and base*s+d > cap for s in range(-cap, cap+1))
        exact = base*exact+d
        previous = next((s for s in range(-cap, cap+1) if (d-s) % base == 0), 0)
    count += int(0 <= exact <= cap)
    require(count == int(exact >= 0), "disjoint escape cases")
    require((alarms[0][1] if alarms else previous >= 0) == (exact >= 0),
            "first alarm")
    return exact, alarms


def prefixes():
    cases = 0
    for ds in product(range(-8, 9), repeat=3):
        score, alarms = escape(ds, 5, 2)
        require(score == dot(ds, (25, 5, 1)), "prefix value")
        cases += 1
    require(cases == 4913, "all escape words")
    score, alerts = escape((5, -5, -5), 5, 2)
    require((score, alerts) == (95, [(0, True), (1, False), (2, False)]),
            "later alarms unreliable")
    require([s for s in range(-2, 3) if (2-s) % 4 == 0] == [-2, 2],
            "radix endpoint ambiguity")
    weights = (3141, -2915, 912, -709)
    collisions = 0
    for row, target in product(bits(4), (-2915, -9, 0, 8, 226, 3141)):
        words = tuple(a*b for a, b in zip(row, weights, strict=True))+(-target,)
        ds = tuple(sum(digit(x, place, 16) for x in words) for place in (256, 16, 1))
        score, _ = escape(ds, 16, 5)
        require(score == dot(row, weights)-target, "signed digits")
        for place in (256, 16, 1):
            trunc = [(-1 if x < 0 else 1)*(abs(x)//place) for x in words]
            require(sum(trunc) == sum(d*(p//place) for d, p in zip(ds, (256, 16, 1), strict=True)),
                    "unhashed signed prefix")
            for q in (2, 3, 5, 7, 11):
                hist = [sum(((x % q) >> j) & 1 for x in trunc[:-1])
                        for j in range(q.bit_length())]
                restored = sum(x << j for j, x in enumerate(hist))+trunc[-1]
                require((restored-sum(trunc)) % q == 0, "individual hash")
                collisions += int(sum(trunc) != 0 and restored % q == 0)
    require(collisions == 320, "false hash control")
    return collisions


def sharing():
    # Restrict to first two columns. The last, fixed bit affects only offsets.
    forms = ((1, 0, 4), (0, 2, 3), (3, 4, 0), (5, 2, 1), (1, 4, 5))
    lookup = {(v % 2, v % 3): v for v in range(6)}
    require(len(lookup) == 6, "six pairs")
    checked = 0
    for ref in bits(3):
        for a, b in bits(2):
            row = (a, b, ref[-1])
            diff = (a-ref[0], b-ref[1], 0)
            v, w = [dot(f, diff) for f in forms[:2]]
            for f in forms:
                two = f[0]*v % 2
                three = (f[0]*v+2*f[1]*w) % 3
                require((lookup[two, three]+dot(f, ref)) % 6 == dot(f, row) % 6,
                        "cell ranks and shifts")
                checked += 1
    require(checked == 160, "shared rows")
    patterns = tuple(product(range(6), repeat=2))
    signatures = {tuple(all((x-y) % 6 == 0 for x, y in zip(a, b, strict=True))
                        for b in patterns) for a in patterns}
    require(len(signatures) == 36, "offset sketches")
    return checked


def barriers():
    # All short relations on three positions, including a common large shift.
    visited = 0
    for c in product(range(-2, 3), repeat=3):
        if any(c):
            require(dot(c, (1, 17, 289)) != 0, "independent powers")
            if not sum(c):
                require(dot(c, (10001, 10017, 10289)) != 0, "translation")
            visited += 1
    require(visited == 124, "minor search")
    for m in (1, 3, 5, 7):
        cube = bits(m)
        signed = [(-1)**sum(x) for x in cube]
        for mask in cube:
            vals = [prod(i for i, j in zip(x, mask, strict=True) if j) for x in cube]
            require(dot(signed, vals) == (-1 if all(mask) else 0), "parity monomials")
        require(abs(dot(signed, [2*sum(x) > m for x in cube])) == comb(m-1, m//2),
                "parity majority gap")
    values = range(4)
    possible = []
    for a in product(values, repeat=4):
        if all(all(a[j] < a[i] for j in range(i)) for i in values):
            possible.append(a)
    require(possible == [(0, 1, 2, 3)], "strict levels")
    return visited


def counts(table):
    return tuple((2*i+int((i, j) in table), j)
                 for i, j in product(range(4), repeat=2))


def residue(points, q):
    return Counter((i % q, j % q) for i, j in points)


def xor(v):
    return int((v[0] >= 1) != (v[1] >= 1))


def certificates():
    a, b = counts({(0, 0), (2, 3)}), counts({(2, 0), (0, 3)})
    require([residue(a, q) == residue(b, q) for q in range(1, 6)] ==
            [True, True, True, True, False], "joint collision")
    for col in (0, 1):
        require(Counter(row[col] for row in a) == Counter(row[col] for row in b),
                "equal marginals")
    require(sum(map(xor, a))-sum(map(xor, b)) == 2, "XOR gap")
    # Compute a full label penalty from only zeroth, first and second moments.
    for table in (a, b):
        guesses = tuple(product(range(8), range(4)))
        raw = [tuple(int(t < value) for value, stop in zip(pair, (7, 3), strict=True)
                     for t in range(stop)) for pair in table]
        estimate = mass = energy = 0
        for v in guesses:
            label = tuple(int(pair == v) for pair in table)
            hits = sum(label)
            mass += hits
            estimate += hits*xor(v)
            for goal, band in zip(v, (range(7), range(7, 10)), strict=True):
                first = sum(sum(row[i] for i in band)*g
                            for g, row in zip(label, raw, strict=True))
                second = sum(sum(row[i]*row[j] for i, j in product(band, repeat=2))*g
                             for g, row in zip(label, raw, strict=True))
                energy += second-2*goal*first+goal*goal*hits
        require((mass, energy, estimate) == (16, 0, sum(map(xor, table))),
                "one label at a time")
    # Every subset of claims, for each of four true local counts.
    labels = bits(2)
    cases = 0
    for true, replies in product(labels, bits(4)):
        false = missing = penalty = 0
        for candidate, bit in zip(labels, replies, strict=True):
            if candidate == true:
                missing += 1-bit
            else:
                false += bit
            penalty += bit*sum((x-y)**2 for x, y in zip(candidate, true, strict=True))
        require(missing == false-(sum(replies)-1), "missing label identity")
        require(penalty >= false, "wrong labels")
        for decode in bits(4):
            error = abs(dot(replies, decode)-decode[labels.index(true)])
            require(error <= 2*penalty+abs(sum(replies)-1), "certificate inequality")
            cases += 1
    require(cases == 1024, "label truth tables")
    # Correct answers alone do not prevent a moving recipe from double counting.
    switches = ((1, 0), (0, 1))
    require([sum(row) for row in switches] == [1, 1], "frozen")
    require(sum(switches[i][i] for i in range(2)) == 2, "moving selector")
    # Mix two genuinely different partitions with common source choice.
    domain = range(8)
    bins = [tuple(x for x in domain if x//4 == i) for i in (0, 1)]
    def key(x, i):
        return ((x >> 1) & 1) ^ i
    def answer(x, v):
        return (x & 1) ^ v
    score = 0
    for i, group in enumerate(bins):
        for v in range(2):
            for selector in range(2):
                cell = [x for x in group if ((x >> v) & 1) == selector]
                score += sum(answer(x, v)*(key(x, i) == v) for x in cell)
    require(score == sum(answer(x, key(x, x//4)) for x in domain) == 4, "intersections")
    return cases


def data_checks():
    # Each damaged instance must first fail the named mathematical test.
    witness = dict(scalar=5, coeff=(1, -2, 0), residual=(0, 0, 13),
                   shift=-5, relation=(1, 1, -1), common=10000,
                   line=1716, lifted=1, moments=21,
                   prefix=(5, -5, -5), radix=5, signed=-11, crt=(1, 2),
                   modshift=4, table={(2, 0), (0, 3)}, gap=2, sandwich=20,
                   levels=(0, 1, 2, 3), labels=(1, 0, 0, 0),
                   freeze=(0, 0), coverage=1)
    rows = ((1, 0, 1), (0, 1, 0))
    w = (5, -10, 13)
    ref = (1, 1, 0)
    def reconstruction(d):
        return all(d["shift"] + d["scalar"]*dot(d["coeff"], delta)
                   + dot(d["residual"], delta) == dot(w, row)
                   for row in rows for delta in [tuple(a-b for a, b in zip(row, ref, strict=True))])
    def translated(d):
        powers = (1, 17, 289)
        return all(dot(c, powers) == dot(c, tuple(x+d["common"] for x in powers))
                   and min(x+d["common"] for x in powers) >= 10001
                   for c in ((1, -1, 0), (-2, 1, 1)))
    def frozen(d):
        return len(set(d["freeze"])) == 1
    def penalty(d):
        return sum(g*dot(v, v) for g, v in zip(d["labels"], bits(2), strict=True)) == 0
    baseline = counts({(0, 0), (2, 3)})
    obligations = {
        "reconstruct": reconstruction,
        "dependency": lambda d: dot((5, 13, 18), d["relation"]) == 0,
        "offset": translated,
        "peak": lambda d: d["line"] == sum(max(comb(6, i)*comb(6, j)
                     for i, j in product(range(7), repeat=2) if i+j == t) for t in range(13)),
        "lift": lambda d: d["lifted"] == lift(-14, 3) % 125,
        "moment": lambda d: 8*d["moments"] == sum((2*sum(x)-3)**4 for x in bits(3)),
        "radix": lambda d: d["radix"] > 2*2,
        "escape": lambda d: dot(d["prefix"], (25, 5, 1)) == 95,
        "truncate": lambda d: d["signed"] == -(179//16),
        "residue": lambda d: (5 % 2, 5 % 3) == d["crt"],
        "restore": lambda d: (5+d["modshift"]) % 6 == 3,
        "collision": lambda d: all(residue(baseline, q) == residue(counts(d["table"]), q)
                                   for q in (2, 3, 4)),
        "gap": lambda d: sum(map(xor, baseline))-sum(map(xor, counts(d["table"]))) == d["gap"],
        "sandwich": lambda d: abs(sum((-1)**sum(x) for x in bits(7) if sum(x) >= 4))
                                == d["sandwich"],
        "grid": lambda d: all(d["levels"][x] < d["levels"][y]
                              for x, y in combinations(range(4), 2)),
        "energy": penalty,
        "mass": lambda d: sum(d["labels"]) == d["coverage"] == 1,
        "partition": frozen,
    }
    mistakes = [
        ("pivot", "reconstruct", "scalar", -5),
        ("coefficient", "reconstruct", "coeff", (1, 2, 0)),
        ("omit exception", "reconstruct", "residual", (0, 0, 0)),
        ("omit shift", "reconstruct", "shift", 0),
        ("LP sign", "dependency", "relation", (1, 1, 1)),
        ("offset too small", "offset", "common", 0),
        ("line max", "peak", "line", 1280),
        ("lifted residue", "lift", "lifted", 0),
        ("wrong fourth moment", "moment", "moments", 27),
        ("endpoint", "radix", "radix", 4),
        ("later digit", "escape", "prefix", (5, 5, -5)),
        ("floor negative", "truncate", "signed", -12),
        ("wrong basis", "residue", "crt", (1, 1)),
        ("lost MOD shift", "restore", "modshift", 0),
        ("one table flip", "collision", "table", {(2, 0)}),
        ("no XOR gap", "gap", "gap", 0),
        ("central coefficient", "sandwich", "sandwich", 21),
        ("level tie", "grid", "levels", (0, 1, 1, 2)),
        ("swapped claim", "energy", "labels", (0, 0, 0, 1)),
        ("extra claim", "energy", "labels", (1, 1, 0, 0)),
        ("missing claim", "mass", "labels", (0, 0, 0, 0)),
        ("wrong target", "mass", "coverage", 0),
        ("moving label", "partition", "freeze", (0, 1)),
    ]
    mutations = {tag: (name, {**witness, field: value}) for tag, name, field, value in mistakes}
    return witness, obligations, mutations


def negative_controls():
    w, checks, changes = data_checks()
    require(len(changes) == 23, "control count")
    require(all(check(w) for check in checks.values()), "reference data")
    for tag, (expected, damaged) in changes.items():
        observed = next((name for name, check in checks.items() if not check(damaged)), None)
        require(observed == expected, tag)
    return len(changes)


if __name__ == "__main__":
    for run in (recipes, lines, arithmetic, prefixes, sharing, barriers, certificates, negative_controls):
        print(run.__name__, run())
