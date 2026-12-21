"""Exact finite checks for adaptive threshold counting."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def need(ok, why):
    if not ok:
        raise RuntimeError(why)


def cube(n):
    return tuple(product(range(2), repeat=n))


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def distance(test):
    n = 5
    rows = cube(n)
    table = [[sum(a == b for a, b in zip(x, w)) > 2 for w in rows] for x in rows]
    first, theory, changes = [], [], []
    for d in range(1, n+1):
        counts = {sum(x != y for x, y in zip(table[i], table[j]))
                  for i, j in combinations(range(32), 2) if (i ^ j).bit_count() == d}
        need(len(counts) == 1, "distance invariance")
        first.append(counts.pop())
        theory.append(sum(comb(d, a)*comb(n-d, b) for a in range(d+1) for b in range(n-d+1)
                          if abs(2*a-d) > abs(2*b-n+d)))
        votes = [[u*(v == sign) for u in table[j] for v in rows[j] for sign in range(2)]
                 for j in (0, (1 << d)-1)]
        changes.append(sum(a != b for a, b in zip(*votes)))
    test("pair obstruction", first, theory)
    test("shared votes", changes, [5*f+2*d*((32-f)//2) for d, f in enumerate(first, 1)])
    test("duplicate cut", [sum(sum(x) == 2 for x in cube(4))], [6])


def blocks(test):
    # Two overlapping supports, independent copies in the powered product.
    m = [comb(4, j) for j in range(5)]
    grid = list(product(range(5), repeat=2))
    maxima, variation, lines = [], [], []
    for b in ((1, -1), (1, 1)):
        group = {}
        def mass(i, j):
            return m[i]*m[j] if 0 <= i <= 4 and 0 <= j <= 4 else 0
        for i, j in grid:
            group.setdefault(j-b[1]*i, []).append((i, j))
        maxima.append(sum(max(mass(*pt) for pt in g) for g in group.values()))
        variation.append(sum(abs(mass(i, j)-mass(i-1, j-b[1]))
                             for i, j in product(range(-1, 6), repeat=2)))
        lines.append(group)
    test("line variation", variation, [2*z for z in maxima])
    need(max(variation) <= 4*max(m)*16, "binomial peak")
    box, full = Counter(), Counter()
    for g, h in product(*[v.values() for v in lines]):
        seen = set()
        for (i, j), (k, l) in product(g, h):
            x, y = i+k-4, j+l-4
            key = (10*(x-y), 10*x+y)
            need(key not in seen, "triangular injection")
            seen.add(key)
            box[key] += prod(m[u] for u in (i, j, k, l))
    for i, j in product(range(-4, 5), repeat=2):
        full[10*(i-j), 10*i+j] += comb(8, i+4)*comb(8, j+4)
    need(max(box.values()) <= prod(maxima), "maximum box mass")
    test("overlap convolution", [box[k] for k in sorted(full)], [full[k] for k in sorted(full)])
    # Average exponents with two different packing lengths and one deleted column.
    powers = [2*(n//8) for n in (16, 24)]
    avg = [F(sum(e*(j == a)+f*(j == b) for a in range(1, 16) for b in range(1, 24)), 345)
           for j in range(24) for e, f in [powers]]
    test("packing weights", avg, [F(0)]+[F(4, 15)+F(6, 23)]*15+[F(6, 23)]*8)


def cells(test):
    # Small parameters. The heavy multiplier n^eta is replaced by 7/4.
    w = ((10, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1),
         (9, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0),
         (8, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0),
         (9, 2, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0))
    cuts, q = (5, 2, 1, 3), (1, 2, 1, 2)
    batch = cube(3)
    dirs = []
    for size in range(1, 4):
        for subset in combinations(range(12), size):
            for signs in product((-1, 1), repeat=size):
                dirs.append((set(subset), tuple(abs(dot(signs, [r[j] for j in subset])) for r in w)))
    scores = [[dot(a, r[:3]) for a in batch] for r in w]
    limits, levels, forced = [], [], []
    def make(cell, prefix):
        if len(prefix) == 2:
            return None
        good = [(s, v) for s, v in dirs if all(v[i]*12**3 <= r for i, r in prefix)]
        lists = []
        for i in range(4):
            taken, series = set(), []
            for s, v in sorted(good, key=lambda z: -z[1][i]):
                if v[i] and s.isdisjoint(taken):
                    taken.update(s)
                    series.append((v[i], taken.copy()))
            lists.append(series)
        heavy = set()
        for l in (1, 2, 4, 8):
            ids = [i for i, r in enumerate(w) if sum(map(bool, r)) >= l]
            bound = 7*l*sum(q[i] for i in ids)
            for j in range(12):
                weight = sum(q[i] for i in ids if any(j in s for _, s in lists[i][:2*l]))
                if 8*weight > bound:
                    heavy.add(j)
        frozen = sorted(heavy & set(range(3)))
        if not prefix:
            candidates = [s for s in combinations(range(12), 3)
                          if len(heavy.intersection(s)) <= 1 and 11 not in s]
            need(candidates[0] == (0, 1, 2) and len(heavy) <= 6, "batch selection")
        forced.append(len(frozen))
        groups = {}
        for a in cell:
            groups.setdefault(tuple(batch[a][j] for j in frozen), []).append(a)
        tree = []
        for group in groups.values():
            choices, counts = {}, Counter()
            for i, row in enumerate(scores):
                low, high = min(row[a] for a in group), max(row[a] for a in group)
                if high == low:
                    continue
                r = 1 << (high-low-1).bit_length()
                hits = [s for z, s in lists[i] if 2*z >= r]
                need(hits and r//2 < high-low <= r, "scale")
                l = 1 << (len(hits).bit_length()-1)
                need((hits[-1] & set(range(3))) - heavy, "missed witness")
                need(all(s & hits[-1] for s, v in good if 2*v[i] >= r), "packing maximality")
                counts[l] += q[i]
                levels.append(l)
                split = {}
                for a in group:
                    split.setdefault(12**3*(row[a]-low)//r, []).append(a)
                kids = [(g, make(g, prefix+[(i, r)])) for g in split.values()]
                choices[i] = (low, high, kids)
            for l, cost in counts.items():
                cap = 21*l*sum(c for c, r in zip(q, w) if sum(map(bool, r)) >= l)
                need(8*cost <= cap, "incidence cap")
                limits.append(8*cost)
            tree.append((group, choices))
        return tree
    root = make(list(range(8)), [])
    test("packing levels", [forced[0], max(levels), min(limits)], [1, 4, 8])
    hist, greedy, losses = Counter(), Counter(), []
    for z in cube(9):
        cut = [c-dot(z, r[3:]) for c, r in zip(cuts, w)]
        def solve(g, tree):
            if tree is None:
                return len(g), F(len(g)), [len(g)]
            total, mean, allcost = 0, F(0), [0]
            for group, choices in tree:
                live = [i for i, (lo, hi, kids) in choices.items() if lo < cut[i] <= hi]
                actual = [i for i, row in enumerate(scores)
                          if len({row[a] >= cut[i] for a in group}) > 1]
                need(live == actual, "extrema")
                cost = sum(q[i] for i in live)
                hist[cost] += 1
                if cost <= 2:
                    continue
                trials, vals = [], []
                for i in live:
                    answers = [solve(*kid) for kid in choices[i][2]]
                    trials.append(sum(a for a, b, c in answers))
                    mean += F(q[i], cost)*sum(b for a, b, c in answers)
                    vals.extend(map(sum, product(*(c for a, b, c in answers))))
                total += min(trials)
                allcost = [u+v for u, v in product(allcost, vals)]
            return total, mean, allcost
        opt, avg, brute = solve(list(range(8)), root)
        need(opt <= avg <= max(brute), "path weights")
        greedy[opt] += 1
        losses.append((opt, min(brute)))
    test("cell DP", [a for a, b in losses], [b for a, b in losses])
    need(max(hist) > 2 and max(greedy) > 0, "depth coverage")


def hybrid(test):
    proj, rows = (2, 1, 4), ((1, 1, 0), (0, 1, 0), (-1, 1, 0), (0, 0, 1))
    slopes, cuts, weights = (1, -2, 1, 2), (4, -8, 2, 9), (9, -5, 7, -11)
    image = {0}
    for c in proj:
        image |= {z+c for z in image}
    test("prefix image", sorted(image), sorted(dot(a, proj) for a in cube(3)))
    shifted, direct, patterns, labels = [], [], [], []
    def votes(v):
        i, j, k, l = v
        return i, j*(1-k), int((i+2*j+k+2*l) % 6 == 0), k*l
    for x, y in product(cube(2), repeat=2):
        off = (x[0], x[1]-y[1], y[0], x[1]+y[1])
        rhs = [c-z for c, z in zip(cuts, off)]
        # Enumerate signed boundaries and endpoints of the slack box in dimension two.
        planes = [(1, 0, -8), (1, 0, 8), (0, 1, 0), (0, 1, 1)]
        planes.extend((s, u, F(2*c-1, 2)) for s, c in zip(slopes, rhs) for u in (-1, 1))
        menu = set()
        for (a, b, c), (d, e, f) in combinations(planes, 2):
            det = a*e-b*d
            if det:
                t = F(c*e-b*f, det)
                menu.add(tuple(int(2*s*t >= 2*r-1) for s, r in zip(slopes, rhs)))
        # Collision-free reply on this dictionary, found by finite search.
        forms = list(product(range(3), repeat=4))
        def reply(v):
            return tuple(dot(v, row) % 3 for row in key)
        key = next(k for k in combinations(forms, 3)
                   if len({tuple(dot(v, r) % 3 for r in k) for v in menu}) == len(menu))
        book = {reply(v): dot(weights, votes(v)) for v in menu}
        for a in cube(3):
            t = dot(proj, a)
            v = tuple(int(s*t >= c) for s, c in zip(slopes, rhs))
            raw = tuple(int(s*t+dot(a, r) >= c) for s, r, c in zip(slopes, rows, rhs))
            patterns.append(int(v in menu))
            labels.append(book[reply(v)])
            old, new = votes(v), votes(raw)
            delta = [u*(1-h)-h*(1-u) for u, h in zip(new, old)]
            need(dot(tuple(map(abs, delta)), (1, 1, 6, 1)) <=
                 dot([int(i != j) for i, j in zip(v, raw)], (7, 13, 8, 13)), "charge")
            shifted.append(int(book[reply(v)]+dot(delta, weights) >= 2))
            i, j, k, l = raw
            total = 9*i-5*j*(1-k)+7*int(i+j+j+k+l+l in (0, 6))-11*k*l
            need(total == dot(weights, new), "raw votes")
            direct.append(int(total >= 2))
    need(len(set(labels)) > 2 and set(direct) == {0, 1}, "hybrid coverage")
    test("vertex list", patterns, [1]*len(labels))
    test("hybrid comparison", shifted, direct)
    gated, separate = [], []
    for x, y in product(cube(2), repeat=2):
        v = int(sum(x+y) >= 2)
        gated.append(v*(dot(weights[:2], x)+dot(weights[2:], y)))
        separate.append(dot(weights, [v*b for b in x+y]))
    test("literal stars", gated, separate)
    scores = sorted(dot(x, (2, -1, 1, 3)) for x in cube(4))
    miss, expected = [], []
    for t in range(-2, 9):
        miss.append(sum((scores[i//4*4] >= t) != (s >= t) for i, s in enumerate(scores)))
        expected.append((-sum(s < t for s in scores)) % 4)
    test("tied buckets", miss, expected)


def field(test):
    el = list(product(range(3), repeat=3))
    def mul(x, y):
        p = [0]*5
        for i, j in product(range(3), repeat=2):
            p[i+j] += x[i]*y[j]
        for j in (4, 3):
            p[j-2] += p[j]
            p[j-3] += p[j]
        return tuple(z % 3 for z in p[:3])
    def add(*xs):
        return tuple(sum(t) % 3 for t in zip(*xs))
    def power(x, n):
        z = (1, 0, 0)
        for _ in range(n):
            z = mul(x, z)
        return z
    z = (0, 1, 0)
    b = (0, 0, 2)
    test("extension", [len({mul(x, y) for y in el}) for x in el[1:]], [27]*26)
    test("trace", list(add(b, power(b, 3), power(b, 9)))+list(power(z, 3)), [1, 0, 0, 1, 1, 0])
    test("independent samples", [len({(add(x, y), add(x, mul(y, z))) for x in el for y in el})], [729])
    zero = [int(dot(l, add(mul(t, t), (2, 0, 0))) % 3 == 0) for l, t in product(el, repeat=2)]
    test("hash roots", [sum(zero)], [2*27+25*9])
    # All residue indicators on sparse lists.
    decoded, true = [], []
    for w in range(82):
        a = [1]+[0]*81
        for bit in [1]*w+[0]*(92-w):
            for j in range(81, 0, -1):
                a[j] = (a[j]+bit*a[j-1]) % 3
        decoded.append(sum(a[3**j]*3**j for j in range(5)))
        true.append(w)
    test("sparse digits", decoded, true)
    hits, theory = [], []
    for w in range(64):
        good = 0
        for v in range(w+1):
            if abs(3*v-w) <= 13:
                ok = [r for r in range(w % 27, 64, 27) if abs(3*v-r) <= 13]
                need(ok == [w], "spacing")
                good += 1
        hits.append(good)
        theory.append(min(w, (w+13)//3)-max(0, (w-11)//3)+1)
    test("count window", hits, theory)
    moment = [sum(F(comb(w, j)*2**(w-j)*(3*j-w)**4, 3**w) for j in range(w+1))
              for w in range(1, 19)]
    test("sample moment", moment, [6*w+24*comb(w, 2) for w in range(1, 19)])


def addition(test):
    def chain(g, p):
        return [sum(g[i]*all(p[i+1:j+1]) for i in range(j+1)) for j in range(6)]
    def digits(words):
        raw = [sum(w//8**i % 8 for w in words) for i in range(6)]
        q, r = zip(*(divmod(z, 8) for z in raw))
        u = [a+b for a, b in zip(r, (0,)+q[:-1])]
        b = chain([x >= 8 for x in u], [x == 7 for x in u])
        return [(x+y) % 8 for x, y in zip(u, [0]+b[:-1])]
    samples = [(511, 1), (1, 0), (4095, 4095, 15), (43, 709, 63), (0,), (4095, 1, 1)]
    got, want, pred = [], [], []
    for x, y in product(samples, repeat=2):
        a, b = digits(x), digits(y)
        a[-1] = 1
        d = [u-v for u, v in zip(a, b)]
        h = chain([z < 0 for z in d], [z == 0 for z in d])
        got.append(sum(((z-t) % 8)*8**i for i, (z, t) in enumerate(zip(d, [0]+h[:-1]))))
        want.append(8**5+sum(x)-sum(y))
        m, n = [tuple(z >> i & 1 for i in reversed(range(18))) for z in (got[-1], 8**5)]
        pred.append(int(m == n)+sum(u*(1-v)*(m[:i] == n[:i]) for i, (u, v) in enumerate(zip(m, n))))
    test("carry borrow", got, want)
    test("prefix cut", pred, [int(z >= 8**5) for z in want])


def lift(test):
    diffs, v = [], [int(i % 3 == 1) for i in range(80)]
    while v:
        diffs.append(v[0])
        v = [y-x for x, y in zip(v, v[1:])]
    for p in (1, 2, 5):
        mod = 3**(p+1)
        need(all(z % mod == 0 for z in diffs[2*p+3:]), "vanishing differences")
        test("ring "+str(p), [sum(comb(i, j)*z for j, z in enumerate(diffs[:2*p+3])) % mod
                              for i in range(80)], [int(i % 3 == 1) for i in range(80)])
    got, want = [], []
    for x, y in product(cube(2), repeat=2):
        total = direct = 0
        for a, b in cube(2):
            terms = [(1, a), (x[0], b), (b, y[0]), (x[1], y[1]), (x[1], y[1]), (a, b), (1, 1)]
            direct += (1+a+x[0]*b+b*y[0]+2*x[1]*y[1]+a*b) % 3 == 1
            for j in range(7):
                for subset in combinations(terms, j):
                    total += diffs[j]*prod(u for u, v in subset)*prod(v for u, v in subset)
        got.append(total % 27)
        want.append(direct)
    test("batch lift", got, want)


def tensor(test):
    q = 3
    low, desired = [], []
    for x, y, z in product(range(q+1), range(q+1), range(q+2)):
        data = []
        for t in range(7):
            first = sum(((x == 0)+t*(x == i))*((y == 0)+t*(y == i))*((z == 0)+t*(z == i))
                        for i in range(1, q+1))
            second = prod((j == 0)+t*t*(1 <= j <= q) for j in (x, y, z))
            last = (x == y == 0)*(1-q*t)*((z == 0)+t**3*(z == q+1))
            data.append(t*first-second+last)
        coeff, b = [F(0)]*7, [F(1)]
        for j in range(7):
            for i, c in enumerate(b):
                coeff[i] += c*data[0]
            b = [F(v-j*w, j+1) for v, w in zip([0]+b, b+[0])]
            data = [v-u for u, v in zip(data, data[1:])]
        a, b, c = sorted((x, y, z))
        hit = (x == y == 0 and z == q+1) or (a == 0 and 1 <= b == c <= q)
        low.extend(coeff[:4])
        desired.extend([0, 0, 0, int(hit)])
    test("tensor basis", low, desired)
    # Partial greedy packing with q=2, r=6 and one common digit.
    def compatible(a, b, c, d):
        return len(a & d) != 1 and len(b & c) != 1
    sample = [set(s) for s in combinations(range(6), 3)]
    for x, y in product(sample, repeat=2):
        ok = sum(i in x for i in y) != 1
        need(compatible(x, x, x, y) == ok and compatible(x, x, y, x) == ok, "cross pair")
    pairs = []
    for i, j in product(range(6), repeat=2):
        if i == j:
            continue
        for split in combinations(set(range(6))-{i, j}, 2):
            a = set(split) | {i}
            b = (set(range(6))-a-{j}) | {i}
            if all(compatible(a, b, c, d) for c, d in pairs):
                pairs.append((a, b))
                break
    need(len(pairs) >= 2, "packing")
    def side(s):
        for h, digits in enumerate(product((1, 2), repeat=3)):
            col = dict(zip(sorted(s), digits))
            yield tuple(col.get(i, 0) for i in range(6)), h+1
    out, truth = Counter(), Counter()
    for (a, _), (_, b) in product(pairs, repeat=2):
        for (x, v), (y, w) in product(side(a), side(b)):
            if all(i == j or not i*j for i, j in zip(x, y)):
                key = tuple((0 if i else 3) if i == j else i+j for i, j in zip(x, y))
                if key.count(0) == 1:
                    out[key] += v*w
    for a, b in pairs:
        for digits in product((1, 2), repeat=4):
            d = dict(zip(sorted(a ^ b), digits))
            key = tuple(d.get(j, 0 if j in a else 3) for j in range(6))
            for t in (1, 2):
                truth[key] += prod(1+dot((4, 2, 1), [d.get(i, t)-1 for i in sorted(s)]) for s in (a, b))
    need(out.keys() == truth.keys(), "output support")
    test("tiled products", [out[k] for k in truth], list(truth.values()))
    bad = 2*66*65*33**2
    need(bad < 2*198**4 < 2**64//67 < comb(64, 32), "split bound")
    need(66*65*64**64*67**2 >= 66**66, "tile volume")


def data_checks():
    witness, checks, controls = {}, {}, {}
    def test(name, actual, expected):
        need(name not in witness and len(actual) > 0, name)
        witness[name] = tuple(actual)
        target = tuple(expected)
        checks[name] = lambda data: data[name] == target
    for run in (distance, blocks, cells, hybrid, field, addition, lift, tensor):
        run(test)
    for name, values in witness.items():
        changed = list(values)
        pos = len(changed)//2
        changed[pos] += 1
        controls["perturb "+name] = name, {**witness, name: tuple(changed)}
    return witness, checks, controls


def main():
    witness, checks, controls = data_checks()
    need(len(checks) == len(controls) == 28, "coverage")
    for name, check in checks.items():
        need(check(witness), name)
    for name, (key, data) in controls.items():
        need([n for n, check in checks.items() if not check(data)] == [key], name)
    print("Seam 88W verified", len(checks), "obligations and", len(controls), "controls")
    print("Pair distances", *witness["pair obstruction"])
    print("Discard histogram", sorted(Counter(witness["cell DP"]).items()))


if __name__ == "__main__":
    main()
