"""Exact finite checks for local syndromes and six sign pairs."""
from itertools import combinations, permutations, product
from math import comb


def equal(x, y):
    if x != y:
        raise ValueError((x, y))


def rank(rows, p):
    basis = {}
    for row in rows:
        v = [u % p for u in row]
        for i, x in enumerate(v):
            if x:
                if i not in basis:
                    inv = pow(x, -1, p)
                    basis[i] = tuple(a * inv % p for a in v)
                    break
                for j in range(i, len(v)):
                    v[j] = (v[j] - x * basis[i][j]) % p
    return len(basis)


def fibers():
    out = []
    for a in range(5):
        f = [x for x in product(range(2), repeat=9) if sum(x) % 5 == a]
        rows = [tuple(u - v for u, v in zip(x, f[0])) for x in f]
        out.append((len(f), rank(rows, 2), rank(rows, 3)))
    return tuple(out)


def span_checks():
    # Project a code off a pin. Test the exact extension criterion on every target.
    answer = []
    for p in (2, 3):
        words = list(product(range(p), repeat=3))
        cols = [(1, 1, 0), (1, 2, 0), (0, 1, 1), (0, 2, 2), (0, 0, 1)]
        def dot(x, y):
            return sum(i * j for i, j in zip(x, y)) % p
        totals = []
        for k in range(6):
            checks = [x for x in words if all(not dot(x, c) for c in cols[k:])]
            predicted = {x for x in words if all(not dot(x, y) for y in checks)}
            reached = {(0, 0, 0)}
            for c in cols[k:]:
                reached = {tuple((u + t * v) % p for u, v in zip(x, c))
                           for t in range(p) for x in reached}
            equal(predicted, reached)
            totals.append(len(reached))
        answer.append(tuple(totals))
    return tuple(answer)


def erasure(p, q, n, degree):
    # Boolean evaluation matrices restricted to each foreign fiber.
    terms = [s for s in range(1 << n) if s.bit_count() <= degree]
    return tuple(rank(([int(x & s == s) for s in terms] for x in range(1 << n)
                       if x.bit_count() % q == a), p) for a in range(q))


def interpolation():
    result = []
    for p in (2, 3):
        grid = list(product(range(p), repeat=4))
        cols = list(combinations(range(4), 2))
        for shift in grid:
            mat = [[(shift[i] + (i in s)) * (shift[j] + (j in s))
                    for i, j in cols] + [shift[i] + (i in s) for i in range(4)] + [1]
                   for s in cols]
            equal(rank(mat, p), comb(4, 2))
        result.append(len(grid))
    return tuple(result)


def transfer(v):
    a, b = v
    return (b - a) % 3, (a + b) % 3


def gamma(x, y):
    return (x[0] * y[0] - x[1] * y[1]) % 3


def sign_checks():
    vec = list(product(range(3), repeat=2))
    tally = [0, 0, 0]
    for v in vec:
        a, b = v
        f = transfer(v)
        for w in vec:
            c, d = w
            g = transfer(w)
            equal(gamma(f, g), (a*d + b*c) % 3)
            tally[gamma(f, g)] += 1
            for u, t in vec:
                # Full coefficient with two incoming rows whose constant terms are 1,2.
                base = (u, 1, 1), (t, 1, -1), (1, a, b), (2, c, d)
                val = 0
                for i, j in permutations(range(4), 2):
                    q = base[i][1] * base[j][2]
                    for k in range(4):
                        if k not in (i, j):
                            q *= base[k][0]
                    val += q
                equal(val % 3, ((g[0]+2*f[0])*u + (g[1]+2*f[1])*t
                                + gamma(f, g)*u*t) % 3)
    return tuple(tally)


def folds():
    # Quadratic coordinates are u^2, uv, v^2. Test all rank-one errors modulo image.
    vec = list(product(range(3), repeat=2))
    def mul(x, y):
        a, b = x
        c, d = y
        return (a*c, a*d+b*c, b*d)
    counts = [0, 0, 0]
    for f, g in product(vec, repeat=2):
        r = rank((f, g), 3)
        counts[r] += 1
        if r == 1:
            m = next(v for v in (f, g) if any(v))
            t = next(v for v in vec if rank((m, v), 3) == 2)
            images = [mul(m, v) for v in ((0, 1), (1, 0))]
            equal(rank(images + [(0, gamma(m, m), 0)], 3), 2)
            equal(rank(images + [mul(t, t)], 3), 3)
    return tuple(counts)


def shapes(s, size):
    # A reduced receiver is fed by at least two nodes or by a receiver.
    edges = [(i, j) for j in range(s, 6) for i in range(j)]
    group = [a+b for a in permutations(range(s)) for b in permutations(range(s, 6))]
    reps = set()
    for graph in combinations(edges, size):
        if all(len(src := [i for i, k in graph if k == j]) >= 2 or
               src and src[0] >= s for j in range(s, 6)):
            reps.add(min(tuple(sorted((p[i], p[j]) for i, j in graph))
                         for p in group if all(p[i] < p[j] for i, j in graph)))
    return sorted(reps)


def columns(a):
    # Permanent on each row subset, using the first len(S) columns.
    table = {0: 1}
    for col in zip(*a):
        layer = {}
        for mask, value in table.items():
            for i, x in enumerate(col):
                bit = 1 << i
                if x and not mask & bit:
                    key = mask | bit
                    layer[key] = (layer.get(key, 0) + x*value) % 3
        table = layer
    return table


def grid():
    # Six columns in twelve coordinates, extended to a basis by row pivots.
    return [tuple(((i+1)*(j+3) + i*i + 7*j + 19) % 17 % 3
                  for j in range(6)) for i in range(12)]


def low_columns(a):
    # Reference matching by direct permutation.
    got = columns(a)
    for rows in combinations(range(len(a)), len(a[0])):
        total = 0
        for seq in permutations(rows):
            x = 1
            for j, i in enumerate(seq):
                x *= a[i][j]
            total += x
        equal(got.get(sum(1 << i for i in rows), 0), total % 3)
    return len(got)


def plus(x, y, u, v):
    free = ~(x | y)
    gap = ~(u | v)
    return (x & gap) | (u & free) | (y & v), (y & gap) | (v & free) | (x & u)


ALL = (1 << (8**5)) - 1


def digits():
    masks = []
    for i in range(5):
        run = 8**i
        stripe = ALL // ((1 << (8*run)) - 1) * ((1 << run) - 1)
        masks.append(tuple(stripe << (run*t) for t in range(8)))
    return masks


def matching(graph, pattern, table, masks):
    # Bit j represents the j-th assignment of five signed matrix units.
    # Enumerate link rows first, then diagonal pair choices.
    pending = [(0, 0, ALL, 0)]
    for e, (src, dst) in enumerate(graph):
        more = []
        dest = 1 << dst
        c = (pattern >> dst) & 1
        for used, taken, x, y in pending:
            if not taken & dest:
                for r in range(2):
                    row = 1 << (2*src+r)
                    if not used & row:
                        pos = masks[e][2*r+c]
                        neg = masks[e][2*r+c+4]
                        more.append((used | row, taken | dest, (x & pos) | (y & neg),
                                     (x & neg) | (y & pos)))
        pending.extend(more)
    x = y = 0
    for used, taken, u, v in pending:
        rest = [(used, 1)]
        for j in range(6):
            if not taken >> j & 1:
                sign = 1 - 2*((pattern >> j) & 1)
                top = 1 << (2*j)
                rest = [(m | b, z*t) for m, z in rest
                        for b, t in ((top, 1), (top*2, sign)) if not m & b]
        weight = sum(t * table.get(4095 ^ m, 0) for m, t in rest) % 3
        if weight == 2:
            u, v = v, u
        if weight:
            x, y = plus(x, y, u, v)
    return x, y


def direct(graph, pattern, code, a):
    mat = []
    for i in range(12):
        row = [0]*6
        row[i//2] = (-1 if (i % 2 and (pattern >> (i//2)) & 1) else 1)
        mat.append(row + list(a[i]))
    for src, dst in graph:
        code, t = divmod(code, 8)
        if t % 2 == (pattern >> dst) & 1:
            mat[2*src + (t//2)%2][dst] = 1 if t < 4 else -1
    return columns(mat).get(4095, 0)


def census():
    a = grid()
    equal(rank(a, 3), 6)
    masks = digits()
    for bank in masks:
        equal(sum(bank), ALL)
        equal([z.bit_count() for z in bank], [4096]*8)
    table = columns(a)
    result = []
    for s in (2, 3):
        for graph in shapes(s, 5):
            hit = 0
            first = []
            for k in range(64):
                pattern = (k * 37 + 13) % 64
                x, y = matching(graph, pattern, table, masks)
                equal(x & y, 0)
                if k == 0:
                    for code in (0, 32767, 11249):
                        equal((x >> code & 1)+2*(y >> code & 1), direct(graph, pattern, code, a))
                hit |= x | y
                first.append(hit.bit_count())
                if hit == ALL:
                    break
            result.append((s, graph, tuple(first)))
    return result


def code_fibers(p, q):
    # Two equations sharing the third group. A slope of one is used in both.
    n = 9
    rows = {(a,b): [] for a in range(q) for b in range(q)}
    for x in product(range(2), repeat=n):
        k = (sum(x[:3]) + sum(x[6:])) % q
        l = (sum(x[3:6]) + sum(x[6:])) % q
        equal((k,l), (sum(x[0:3]+x[6:]) % q, sum(x[3:]) % q))
        rows[k,l].append((1,)+x)
    return tuple(rank(v, p) for v in rows.values())


def steering():
    # Saturation by sums of nonconstant CRT character images for a repeated row.
    out = []
    for a in range(5):
        words = [x for x in range(512) if x.bit_count() % 5 == a]
        stages = []
        for r in (1, 3, 7, 31, 511):
            local = {(x & r).bit_count() % 6 for x in words}
            span = {0}
            for t in range(1, 6):
                span = {(i+j) % 6 for i in span for j in local}
                if len(span) == 6 or r == 511:
                    break
            stages.append((len(local), len(span), t))
        out.append(tuple(stages))
    return tuple(out)


def projection():
    # Enumerate which 2-planes can fit every successful choice of one installed
    # line modulo a pending plane. Compare with the pure pending plane.
    vec = [x for x in product(range(3), repeat=4) if any(x) and
           next(t for t in x if t) == 1]
    ans = []
    for normal in ((1, 0), (1, 1), (0, 1), (1, 2)):
        lines = [(a, b, 0, 0) for a, b, c, d in vec
                 if c == d == 0 and (a*normal[0]+b*normal[1]) % 3]
        equal(len(lines), 3)
        pairs = []
        for v, w in combinations(vec, 2):
            if all(rank((v, w, x), 3) == 3 and
                   rank((v[:2], w[:2], x[:2]), 3) == 1 for x in lines):
                pairs.append((v, w))
        equal(all(not any(v[:2]+w[:2]) for v, w in pairs), True)
        ans.append(len(pairs))
    return tuple(ans)


def joint_trim():
    # Minimally preserve distance two. Every surviving edge needs a tight word.
    a = [(1,0,1,0,1,0,1), (0,1,1,0,0,1,1)]
    b = [(0,1,2,1,0,0,1), (1,2,1,0,1,1,0)]
    checks = []
    for p, (v, w) in ((2,a),(3,b)):
        for i,j in product(range(p), repeat=2):
            if i or j:
                checks.append({k for k in range(7) if (i*v[k]+j*w[k]) % p})
    counts = [0]*8
    for k in range(8):
        for seq in combinations(range(7), k):
            s = set(seq)
            if all(len(s & t) >= 2 for t in checks):
                tight = [t & s for t in checks if len(t & s) == 2]
                minimal = all(any(len((s - {e}) & t) < 2 for t in checks) for e in s)
                equal(minimal, set().union(*tight) == s)
                counts[k] += minimal
    return tuple(counts)


def data_checks():
    # Certificates and local constraints. The harness supplies isolated copies.
    graph = shapes(2, 5)[0]
    w = {
        "fiber": [x for x in range(512) if x.bit_count() % 5 == 2],
        "steer": tuple(range(6)),
        "extension": (1, 2, 1),
        "interpolate": tuple(combinations(range(4), 2)),
        "projection": ((0,0,1,0),(0,0,0,1)),
        "transfer": (1,1),
        "pairing": (2, 1),
        "fold": (1, 1),
        "graph": graph,
        "minor": columns(grid()).get(63, 0),
        "erasure": tuple(range(37)),
        "links": tuple(1 << (2*i) for i in range(6))
    }
    def fiber(d):
        f = d["fiber"]
        return all(rank(([(x >> i & 1)-(f[0] >> i & 1) for i in range(9)]
                         for x in f), p) == 9 for p in (2,3))

    def interp(d):
        return rank(([int(set(b) <= set(a)) for b in combinations(range(4), 2)]
                     for a in d["interpolate"]), 3) == 6

    def image(d):
        a,b = d["projection"]
        return rank((a,b),3) == 2 and not any(a[:2]+b[:2])

    def erase(d):
        mons = [x for x in range(256) if x.bit_count() <= 2]
        return rank(([int(x & mons[i] == mons[i]) for i in d["erasure"]]
                     for x in range(256) if x.bit_count() % 3 == 0), 2) == 37

    def selection(d):
        return all((z == 1 << (2*i) or z == 2 << (2*i))
                   for i,z in enumerate(d["links"]))

    checks = {
        "fiber": fiber,
        "steer": lambda d: {(i%2,i%3) for i in d["steer"]} == set(product(range(2),range(3))),
        "extension": lambda d: sum(a*b for a,b in zip(d["extension"],(1,2,1))) % 3 == 0,
        "interpolate": interp,
        "projection": image,
        "transfer": lambda d: d["transfer"] == transfer((0,1)),
        "pairing": lambda d: gamma(d["pairing"],(1,2)) == 0,
        "fold": lambda d: rank((d["fold"],(1,2)),3) == 2,
        "graph": lambda d: d["graph"] in shapes(2,5),
        "minor": lambda d: columns(grid()[:6]).get(63,0) == d["minor"],
        "erasure": erase,
        "links": selection
    }
    damaged = {
        "fiber": [x for x in w["fiber"] if x % 2 == 0],
        "steer": tuple(range(5)), "extension": (1,2,0),
        "interpolate": w["interpolate"][:-1]+((0,1),),
        "projection": ((1,0,1,0),(0,0,0,1)), "transfer": (1,2),
        "pairing": (1,1), "fold": (2,1), "graph": graph[:-1]+(graph[0],),
        "minor": 0, "erasure": tuple(range(36))+(0,),
        "links": w["links"][:-1]+(1,)
    }
    changes = {k+"-damage": (k, dict(w, **{k: v})) for k,v in damaged.items()}
    return w, checks, changes


def main():
    equal(fibers(), tuple((i,9,9) for i in (127,93,72,93,127)))
    equal(steering(), (((2,6,5),(3,6,3),(4,6,2),(6,6,1),(2,2,1)),)*5)
    equal(span_checks(), ((8,8,4,2,2,1),(27,27,9,9,3,1)))
    equal(joint_trim(), (0,0,0,2,13,1,0,0))
    equal(interpolation(), (16,81))
    equal(erasure(2,3,8,2), (37,37,37))
    equal(erasure(3,2,8,3), (93,93))
    equal(erasure(3,2,8,4), (128,128))
    for p,q in ((2,3),(3,2)):
        equal(erasure(p,p,8,1), (8,)*p)
        equal(code_fibers(p,q), (10,)*(q*q))
    print("fiber ranks, steering, trimming, extension, erasure and interpolation OK")
    equal(sign_checks(), (33,24,24))
    equal(folds(), (1,32,48))
    equal(projection(), (6,6,6,6))
    equal(low_columns([row[:4] for row in grid()[:8]]), 70)
    values = list(columns(grid()).values())
    equal([values.count(i) for i in range(3)], [322,281,321])
    print("transfers, quadratic folds, projections and permanent checks OK")
    equal([[len(shapes(s,j)) for j in range(6)] for s in (2,3,4)],
          [[0,0,0,0,0,4],[0,0,0,0,2,11],[0,0,0,1,6,8]])
    results = census()
    equal([len(c) for s,g,c in results], [10,13,11,10,13,11,11,14,10,9,13,12,11,8,10])
    equal(sum(sum(c) for s,g,c in results), 5186593)
    for s,g,c in results:
        equal(c[-1], 8**5)
        print("sources", s, "edges", " ".join(str(i)+str(j) for i,j in g),
              "covered", c[-1], "patterns", len(c))
    print("signed single-entry cases", sum(c[-1] for s,g,c in results))
    witness, checks, changes = data_checks()
    for k, predicate in checks.items():
        equal(predicate(witness), True)
        equal(predicate(changes[k+"-damage"][1]), False)
    print("targeted controls", len(checks))


if __name__ == "__main__":
    main()

