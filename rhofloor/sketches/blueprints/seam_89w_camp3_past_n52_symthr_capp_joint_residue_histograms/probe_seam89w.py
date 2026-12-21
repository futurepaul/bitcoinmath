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


def blocks(test):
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
    need(4*max(m)*16-max(variation) == 132, "binomial peak slack")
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
    powers = [2*(n//8) for n in (16, 24)]
    avg = [F(sum(e*(j == a)+f*(j == b) for a in range(1, 16) for b in range(1, 24)), 345)
           for j in range(24) for e, f in [powers]]
    test("packing weights", avg, [F(0)]+[F(4, 15)+F(6, 23)]*15+[F(6, 23)]*8)


def cells(test):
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
                          if len(heavy.intersection(s)) <= 1]
            test("initial batch", [len(prefix)], [0])
            need(set(candidates) == {s for s in combinations(range(12), 3)
                                     if sum(j not in heavy for j in s) >= 2}, "all subsets")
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
                met = (hits[-1] & set(range(3))) - heavy
                need(met and met == {j for j in range(3) if j in hits[-1] and j not in heavy}, "witness")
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
    def compatible(a, b, c, d):
        return len(a & d) != 1 and len(b & c) != 1
    sample = [set(s) for s in combinations(range(6), 3)]
    need(len(sample) == 20, "support coverage")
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


def lift(y, r):
    return sum(comb(2*r-1, j)*y**j*(1-y)**(2*r-1-j) for j in range(r, 2*r))


def algebra(test):
    scores = sorted(dot(x, (2, -1, 1, 3)) for x in cube(4))
    miss = [sum((scores[i//4*4]>=t) != (v>=t) for i,v in enumerate(scores)) for t in range(-2,9)]
    test("tied buckets", miss, [(-sum(v<t for v in scores))%4 for t in range(-2,9)])
    el = range(4)
    def mul(a, b):
        t = (a if b & 1 else 0) ^ (2*a if b & 2 else 0)
        return t ^ 7 if t & 4 else t
    test("trace", [z ^ mul(z, z) for z in el], [0, 0, 1, 1])
    rows = [tuple(a ^ mul(b, i) for i in el) for a, b in product(el, repeat=2)]
    test("independent", [len({(v[i], v[j]) for v in rows}) for i, j in combinations(el, 2)], [16]*6)
    test("linear hash", [(u & (mul(t, t) ^ 1)).bit_count() % 2 for u,t in product(el,repeat=2)],
         [(dot(divmod(u,2),divmod(v,2))%2) for u in el for v in (1,0,2,3)])
    moments, targets, votes = [], [], []
    for x in cube(4):
        w = sum(x)
        counts = [sum(b for b, z in zip(x, v) if not z) for v in rows]
        moments.append(sum((4*c-w)**2 for c in counts))
        targets.append(48*w)
        votes.append(prod(1-c for c in counts))
        need(16*counts.count(1) >= 16*(4*w-w*(w-1)), "isolation")
    test("pair moments", moments, targets)
    raw = [sum(F(comb(w,v)*3**(w-v)*(4*v-w)**4,4**w) for v in range(w+1))
           for w in range(1,15)]
    test("fourth moment", raw, [21*w+54*comb(w,2) for w in range(1,15)])
    test("AND", votes, [1]+[0]*15)
    got, want = [], []
    for q in (2, 3, 5, 7):
        for w in range(23):
            v = (w+1)//4
            lo, hi = max(0, 4*v-3), min(22, 4*v+3)
            a = [1]+[0]*6
            for b in [1]*w+[0]*(22-w):
                a = [a[0]]+[(z+b*y) % q for y, z in zip(a, a[1:])]
            values = [int(j % 6 == 0) for j in range(lo, hi+1)]
            # Differences at the left endpoint, translate by negative binomials.
            ans = 0
            for j in range(len(values)):
                ans += values[0]*sum(a[t]*(-1)**(j-t)*comb(lo+j-t-1, j-t)
                                     for t in range(j+1) if lo or t < j)
                if not lo:
                    ans += values[0]*a[j]
                values = [b-c for c, b in zip(values, values[1:])]
            got.append(lift(ans, 4) % q**4)
            want.append(int(w % 6 == 0))
    test("MOD windows", got, want)


def recover(rows):
    piv = {}
    for q, a, b, val in rows:
        row = {14*i+j:F(1) for i in range(a, 14, q) for j in range(b, 14, q)}
        while row:
            k = min(row)
            u = row.pop(k)
            if k not in piv:
                piv[k] = ({j:F(c, u) for j, c in row.items()}, F(val, u))
                break
            r, t = piv[k]
            val -= t*u
            for j, c in r.items():
                row[j] = row.get(j, 0)-c*u
                if not row[j]:
                    del row[j]
        else:
            need(not val, "consistent")
    out = [0]*196
    for k in reversed(range(196)):
        r, t = piv[k]
        out[k] = t-sum(out[j]*c for j, c in r.items())
    return out


def aggregate(test):
    # Two counters on a three-bit batch and two outside bits.
    def heads(a, z):
        i, j, k = a
        x, y = z
        b = (i+x >= 1, j+y >= 2, i+j+k >= 2, k+x-y >= 1)
        u, v, w, t = b
        return (u, 1-v, w*t, (v+w+4*t) % 6 == 0), (1-u, v, w, 1-t)
    cases = list(product(cube(2), cube(3)))
    lists, bases, direct = [], [], []
    for z, a in cases:
        old, new = heads((0, z[0], 0), z), heads(a, z)
        bases.append(tuple(map(sum, old)))
        lists.append([tuple(s*(1-t) for s, t in zip(x, y))
                      for b, c in zip(old, new) for x, y in ((c, b), (b, c))])
        direct.append(tuple(map(sum, new)))
    # Expand each atom by row buckets, concatenate batch columns, mask by x,y.
    def table(h, j, a, x, y):
        return lists[16*x+8*y+a][h][j]
    def separated(ids, h):
        return sum(prod(x == i for i in ix)*prod(table(h,j,a,i,y) for i,j in zip(ix, ids))
                   for (x,y), a in product(cube(2),range(8)) if a % 2 == (x ^ y)
                   for ix in cube(2))
    pairs = list(product(range(4), repeat=2))
    test("masked contraction", [separated(ids, h) for ids in pairs for h in range(4)],
         [sum(prod(data[h][j] for j in ids) for ((x,y),a),data in zip(cases,lists)
              if (x+y+a[2]) % 2 == 0) for ids in pairs for h in range(4)])
    # Fourth moments by full expansion before summing over assignments.
    def cost(seed):
        score = 0
        for h in range(4):
            for ids in product(range(4), repeat=4):
                coef = prod(2*seed[j]-1 for j in ids)
                score += coef*sum(prod(data[h][j] for j in ids) for data in lists)
        return score % 2**24
    weights = {s:cost(s) for s in cube(4)}
    test("moment pass", list(weights.values()),
         [sum((2*dot(s, x)-sum(x))**4 for data in lists for x in data) for s in cube(4)])
    seed = ()
    for i in range(4):
        sums = [sum(v for s, v in weights.items() if s[:i+1] == seed+(b,)) for b in range(2)]
        seed += (int(sums[1] < sums[0]),)
    need(16*weights[seed] <= sum(weights.values()), "conditional")
    actual, groups = [0]*196, {}
    rec = []
    for (z, a), base, data in zip(cases, bases, lists):
        v = tuple(dot(seed, x) for x in data)
        shift = tuple(b+2*(v[i]-v[i+1]) for b, i in zip(base, (0, 2)))
        e = [sum(x)-2*t for x, t in zip(data, v)]
        u, w = [6+e[i]-e[i+1] for i in (0, 2)]
        g = groups.setdefault((z, v, shift), len(groups))
        actual[14*u+w] += 1 << (6*g)
        rec.append((u, w, g))
    equations = []
    for q in (13, 11, 7, 5, 3, 2):
        for a, b in product(range(q), repeat=2):
            buckets = Counter()
            for u, w, g in rec:
                y = (1-pow(u-a, q-1, q))*(1-pow(w-b, q-1, q))
                buckets[g] += lift(y+q*(g+1), 4)
            val = sum((c % q**4) << (6*g) for g, c in buckets.items())
            equations.append((q, a, b, val))
    out = recover(equations)
    test("joint inversion", out, actual)
    recon = Counter()
    for (_, _, (x, y)), g in groups.items():
        for j, c in enumerate(out):
            recon[x+j//14-6, y+j%14-6] += (int(c) >> (6*g)) % 64
    test("paired", [recon[t] for t in product(range(5), repeat=2)],
         [direct.count(t) for t in product(range(5), repeat=2)])

def walls(test):
    x = list(range(8))
    test("precision", [120 % q for q in range(2, 6)], [0]*4)
    test("Fourier", [all(sum((-1)**(i+i*j//4) for i in x if i*j % 4 == k) == 0 for k in range(4))
                     for j in range(5)], [True]*4+[False])
    test("binomial", [sum((-1)**i*comb(8, i)*i**j for i in range(9)) for j in x]+
         [sum((-1)**i*comb(8, i) for i in range(4))], [0]*8+[-35])
    test("variance", [sum((4*sum(v[:2])-sum(v))**2 for v in cube(8))], [256*6])
    # Product of (X^j-1) is invisible for every modulus 1..4.
    a = Counter({0:1})
    for j in range(1, 5):
        b = Counter({i+j:v for i, v in a.items()})
        b.subtract(a)
        a = b
    test("collision", [sum(v for i, v in a.items() if i % q == r)
                       for q in range(1, 5) for r in range(q)]+[a[0]], [0]*10+[1])
    # A primitive fiber and two independent short vectors in three dimensions.
    vals = list(product(range(7), repeat=3))
    key = lambda z:(dot(z, (1, 1, -1)), dot(z, (3, -2, 0)))
    pairs = [(u, v) for u, v in combinations(vals, 2) if key(u) == key(v)]
    test("fiber", [a for u, v in pairs for a in u+v],
         [a for i, j, k in product(range(5), range(4), range(2)) for a in (i,j,k,i+2,j+3,k+5)])
    signs = list(product((-1, 1), repeat=6))
    coeff = []
    for w in signs:
        coeff.append(sum(prod(a*b for a, b in zip(w, z) if a > 0)
                         for z in signs if not sum(z)))
    def value(j):
        if j % 2:
            return 0
        return F(20*(-1)**(j//2)*comb(3, j//2), comb(6, j))
    test("slice", coeff, [value(w.count(1)) for w in signs])
    # Gram entries after projection to degree two, summed over random rows.
    gram = [sum(c*c*prod(z for a, z in zip(w, u) if a > 0)
                for c, w in zip(coeff, signs) if w.count(1) == 2) for u in signs]
    test("Gram", [gram[0], sum(g*g for g in gram)], [15*16, 64*15*256])


def data_checks():
    witness, checks, controls = {}, {}, {}
    def test(name, actual, expected):
        need(name not in witness and len(actual) > 0, name)
        witness[name] = tuple(actual)
        target = tuple(expected)
        checks[name] = lambda data: data[name] == target
    for run in (blocks, cells, tensor, algebra, aggregate, walls):
        run(test)
    for name, values in witness.items():
        changed = list(values)
        changed[len(changed)//2] += 1
        controls[name] = name, {**witness, name: tuple(changed)}
    return witness, checks, controls


if __name__ == "__main__":
    data, checks, controls = data_checks()
    need(len(checks) == 28, "coverage")
    for name, check in checks.items():
        need(check(data) and not check(controls[name][1]), name)
    print("Seam 89W verified", len(checks), "obligations and", len(controls), "controls")
    print("Recovered joint bins", len(data["joint inversion"]))
    print("Discard histogram", sorted(Counter(data["cell DP"]).items()))
