"""Exact finite witnesses for Seam 81N. No external data or imports from the project."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial, isqrt, prod


def check(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def det(rows):
    a = [list(map(F, row)) for row in rows]
    n = len(a)
    value = F(1)
    for j in range(n):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return F(0)
        if p != j:
            value = -value
            a[j], a[p] = a[p], a[j]
        value *= a[j][j]
        for i in range(j + 1, n):
            c = a[i][j] / a[j][j]
            for k in range(j, n):
                a[i][k] -= c * a[j][k]
    return value


def interpolation(powers):
    modulus = 1000003
    m = []
    for t in range(1, 19):
        m.append([pow(t, a, modulus) for a in powers])
        m.append([a * pow(t, a - 1, modulus) % modulus for a in powers])
    for j in range(36):
        pivot = next((i for i in range(j, 36) if m[i][j]), None)
        if pivot is None:
            return False
        m[j], m[pivot] = m[pivot], m[j]
        inv = pow(m[j][j], -1, modulus)
        for i in range(j + 1, 36):
            f = m[i][j] * inv
            m[i] = [(x - f*y) % modulus for x, y in zip(m[i], m[j])]
    return True


def tangent(d, u, x):
    c = []
    for j in range(d):
        c = [v * 2 * u**(2**j) for v in c] + [1]
    return sum(b * (x**(2**j) - u**(2**j))**2 for j, b in enumerate(c))


def kernel(d):
    n = (d + 1)**2
    nodes = [2**b for b in range(d + 1)]
    rows = [[F(i, n)**a * x**i for x in nodes for a in range(d + 1)]
            for i in range(n)]
    expected = prod((y-x)**n for x, y in combinations(nodes, 2))
    expected *= prod(factorial(a)*F(x, n)**a for x in nodes for a in range(d + 1))
    return det(rows) == expected


def slack_case(u, shift):
    n = len(u)
    a = [[(i-j)**2 + x - y + shift for j, y in enumerate(u)]
         for i, x in enumerate(u)]
    return (min(map(min, a)) == shift and max(map(max, a)) < n*n
            and det(a) == 0 and det([r[:3] for r in a[:3]]) != 0)


def decode(n, l, r, t):
    s = r*(r+1)//2 + 3
    eta = F(1, 256*l*s*n*n)
    loss = F(4*r**4, n**14)
    tol = F(1, 128*l*s)
    return (25*(s+r*t) < n and eta >= F(1, n**4)
            and eta*n*n + loss <= tol
            and s*(tol+loss)+F(1, 16*l) < F(1, 4*l))


def agm(p, u, steps):
    # Enclose both means by directed rounding on an integer lattice.
    scale = 2**(5*p)
    a = c = scale
    b = d = scale*u//(2**p)
    for j in range(steps):
        a, b, c, d = (a+b)//2, isqrt(a*b), (c+d+1)//2, isqrt(c*d)+1
        check(0 < b <= a <= c and b <= d, "mean intervals")
    return F(scale, c), F(scale, b)


def atan_part(x):
    return sum(F((-1)**i, (2*i+1)*x**(2*i+1)) for i in range(40))


def log_check(p, steps):
    lower, upper = agm(p, 1, steps)
    left, right = agm(p, 2, steps)
    pi_half = 8*atan_part(5) - 2*atan_part(239)
    ln2 = 2*sum(F(1, (2*i+1)*3**(2*i+1)) for i in range(48))
    err = F(1, 2**p)
    return (upper - lower < err**2 and right - left < err**2
            and ln2-2*err < pi_half*(lower-right)
            and pi_half*(upper-left) < ln2+2*err)


def stationary(a, c):
    # F=(z-c-a*b^2)^2, penalty z+z^6+b^6, stationary at (-1,1).
    # Reduce z times every basis vector and check its eigenvector equation.
    def reduce(i, j):
        if i >= 5:
            return (-2*reduce(i-4, j)+(2*c-1)*reduce(i-5, j)
                    +2*a*reduce(i-5, j+2))/6
        if j >= 5:
            return 4*a*(reduce(i+1, j-4)-c*reduce(i, j-4)-a*reduce(i, j-2))/6
        return F((-1)**i)
    return all(reduce(i+1, j) == -reduce(i, j) for i, j in product(range(5), repeat=2))


def rainbow(q):
    # Enumerate overlapping witnesses with distinct fixed core colors.
    k = q+1
    count = 0
    for h in range(1, k+1):
        for a in range(k-h+1):
            for b in range(k-h+1):
                for d in range(min(h, q-a)+1):
                    for e in range(min(h, q-b)+1):
                        for l in range(min(d, e)+1):
                            base = list(product(range(q), repeat=l))
                            def completions(fixed, size, z):
                                if len(set(z) | set(range(fixed))) != fixed+l:
                                    return 0
                                return prod(range(q-fixed-size+1, q-fixed-l+1))
                            x = [completions(a, d, z) for z in base]
                            y = [completions(b, e, z) for z in base]
                            check(sum(x) == factorial(q-a)//factorial(q-a-d), "completion count")
                            check(sum(y) == factorial(q-b)//factorial(q-b-e), "second count")
                            ratio = F(q**l * sum(i*j for i, j in zip(x, y)),
                                      sum(x)*sum(y))
                            check(ratio <= F(6*q, h)**l, "overlap ratio")
                            count += 1
    return count


def box_layer(k, t):
    layers = Counter(map(sum, product(range(t), repeat=k)))
    top = max(layers, key=layers.get)
    layer = [x for x in product(range(t), repeat=k) if sum(x) == top]
    for x, y in permutations(layer, 2):
        check(any(a > b for a, b in zip(x, y)), "private row")
    return len(layer)


def threshold(t, precision, budget):
    # Midpoints have one more bit than grid cutoffs.
    scale = 2**precision
    rows = list(product(range(scale), repeat=t))
    hist = Counter()
    codes = set()
    for y in rows:
        actual = {x for x in rows if all(a <= b for a, b in zip(x, y))}
        covered = set()
        for x in actual:
            lengths = [precision + 1 - (a ^ b).bit_length() for a, b in zip(x, y)]
            hist[sum(lengths)-t] += 1
            if sum(lengths)-t >= budget:
                continue
            omit = lengths.index(max(lengths))
            low = tuple(v >> max(0, precision-l) << max(0, precision-l)
                        for v, l in zip(y, lengths))
            code = tuple((i, lengths[i], low[i]) for i in range(t) if i != omit)
            check(t * sum(l for i, l, z in code) <= (t-1)*(budget+t), "code length")
            codes.add(code)
            prefix = {u for u in rows if u[omit] <= y[omit]
                      and all(u[i] <= z for i, l, z in code)}
            check(x in prefix and prefix <= actual, "dyadic order")
            covered.update(prefix)
        check(covered <= actual, "prefix union")
    return len(codes), sum(hist.values()), hist[0], hist[t*precision]


def scan(order, r):
    count = defaultdict(list)
    chosen = set()
    records = {}
    for x in order:
        proper = ((), ((0, x[0]),), ((1, x[1]),))
        full = tuple(enumerate(x))
        core = next((s for s in proper if len(count[s]) == r**(2-len(s))), None)
        if core is not None:
            records[x] = core, tuple(count[core])
            continue
        chosen.add(x)
        for s in proper+(full,):
            count[s].append(x)
            check(len(count[s]) <= r**(2-len(s)), "selection cap")
    return chosen, records


def sweep(weight):
    rows = list(product(range(5), repeat=2))
    label = {x: min(i, 3) for i, x in enumerate(rows)}
    orders = []
    mass = Counter()
    for pi in permutations(range(4)):
        order = sorted(rows, key=lambda x: pi.index(label[x]))
        selected, records = scan(order, 2)
        for x in selected:
            mass[x] += weight
        orders.append((order, records))
    deleted = {x for x in rows if mass[x] >= 1}
    check(len(deleted) <= 4*len(orders)*weight, "weighted deletion")
    hits = []
    canonical = 0
    for a, b in combinations(range(4), 2):
        section = {x for x in rows if label[x] not in (a, b)}
        for x in sorted(section):
            valid = [rec for order, rec in orders if set(order[:order.index(x)+1]) <= section]
            hits.append(weight*len(valid))
            if x not in deleted:
                core, witnesses = next(rec[x] for rec in valid if x in rec)
                check(len(witnesses) == 2**(2-len(core)), "core size")
                check(set(witnesses) <= section, "contained witnesses")
                check(all(y[i] == u for y in witnesses for i, u in core), "core containment")
                canonical += 1
    return min(hits), max(hits), len(deleted), canonical, sum(mass.values())


def thin(t, size, lines):
    width = 8**(t-1)*size//lines
    by_sum = Counter()
    for x in product(range(size//8), repeat=t-1):
        for z in range(width):
            v = size//2 + z - sum(x)
            check(0 <= v < size, "last cutoff")
            by_sum[sum(x)+v] += 1
    return (len(by_sum), min(by_sum.values()), F(sum(by_sum.values()), size**t))


def tier_test():
    # Repeated, dependent and cross-sign vectors, with both safe and queried cases.
    tiers = (((1, 0, 0), (2, 0, 0), (0, 1, 0)),
             ((0, 1, 0), (1, 1, 0), (0, 0, 1)))
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))
    def reduce_vec(v, basis):
        v = list(map(F, v))
        for i, row in basis.items():
            v = [x-v[i]*y for x, y in zip(v, row)]
        return v
    histories = {}
    totals = Counter()
    for high in ((0, 0, 0), (6, 2, 4), (4, 4, 4)):
        for low in product(range(2), repeat=3):
            words = tuple(x+y for x, y in zip(high, low))
            for cuts in product((0, F(1, 8), F(1, 4), F(3, 8), F(1, 2)), repeat=2):
                basis, names, vectors = {}, [], []
                for sign, block in enumerate(tiers):
                    c = F(cuts[sign])
                    score = sum(F(dot(v, words), 16*16**j) for j, v in enumerate(block))
                    for v in block:
                        center = F(dot(v, high), 16)
                        if abs(c-center) > F(1, 4):
                            passed = c < center
                            totals["safe"] += 1
                            break
                        u = reduce_vec(v, basis)
                        if any(u):
                            i = next(i for i, val in enumerate(u) if val)
                            basis[i] = [x/u[i] for x in u]
                            names.append(sign)
                            vectors.append(v)
                            totals["request"] += 1
                        else:
                            totals["dependent"] += 1
                        c = 16*c-dot(v, words)
                    else:
                        passed = c <= 0
                    check(passed == (cuts[sign] <= score), "tier decision")
                old = histories.setdefault(tuple(names), tuple(vectors))
                check(old == tuple(vectors), "request reconstruction")
    return len(histories), totals["safe"], totals["request"], totals["dependent"]


def square(v):
    alt = (1, -1, 1, -1)
    p = [F(i == 0) - F(a, 4) for i, a in enumerate(alt)]
    return p == v and min(p) < 0 and all(p[i]+p[i-1] == int(i in (0, 1)) for i in range(4))


def signed_example(n):
    # Targets exclude a dummy row. Negative mass on a dummy-first order.
    weights = [1]*n + [1-n]
    return sum(weights), sum(w for w in weights if w > 0)


def witnesses():
    ex = [2**a+2**b for a, b in combinations(range(4), 2)]
    return dict(projection=[F(i, 4) for i in (3, 1, -1, 1)],
                powers=[15*a+b for a, b in product(ex, repeat=2)],
                grid=[F(i, 16) for i in (1, 4, 2, 3)],
                decode=(2**18, 2**18, 8, 312),
                mean=(32, 12), penalty=(F(3, 5), F(-41, 10)),
                weight=F(1, 8), thin=(3, 64, 256),
                indices=(3, 2, 5), moment=4, layer=(4, 4))


def data_checks():
    w = witnesses()
    obligations = {
        "projection": lambda d: square(d["projection"]),
        "powers": lambda d: interpolation(d["powers"]),
        "grid": lambda d: slack_case(d["grid"], F(1, 64)),
        "decode": lambda d: decode(*d["decode"]),
        "mean": lambda d: log_check(*d["mean"]),
        "penalty": lambda d: stationary(*d["penalty"]),
        "weight": lambda d: sweep(d["weight"]) == (1, 1, 6, 57, 12),
        "thin": lambda d: thin(*d["thin"]) == (16, 64, F(1, 256)),
        "indices": lambda d: threshold(*d["indices"]) == (39, 1000, 64, 64),
        "moment": lambda d: rainbow(d["moment"]) == 710,
        "layer": lambda d: box_layer(*d["layer"]) == 44,
    }
    changes = [
        ("erase-negative", "projection", [1, 0, 0, 0]),
        ("duplicate-column", "powers", w["powers"][1:]+[w["powers"][1]]),
        ("crossing-heights", "grid", [2, 0, 0, 0]),
        ("excess-rank", "decode", (2**18, 2**18, 8, 2000)),
        ("early-stop", "mean", (32, 7)),
        ("wrong-stationary", "penalty", (F(3, 5), F(-4))),
        ("underweight", "weight", F(1, 9)),
        ("thick-layer", "thin", (3, 64, 128)),
        ("short-code", "indices", (3, 2, 4)),
        ("lose-color", "moment", 3),
        ("drop-field", "layer", (3, 4)),
    ]
    edits = {name: (key, dict(w, **{key: item})) for name, key, item in changes}
    return w, obligations, edits


def main():
    w, obligations, edits = data_checks()
    for key, evaluate in obligations.items():
        check(evaluate(w), key)
    for name, (key, changed) in edits.items():
        check(not obligations[key](changed), name)
    for d in range(1, 7):
        for x, u in permutations((F(1, 3), F(1), F(3, 2), F(2)), 2):
            n = 2**d
            check(tangent(d, u, x) == x**n-u**n-n*u**(n-1)*(x-u), "quadratic slack")
    check(kernel(1) and kernel(2) and kernel(3), "confluent determinants")
    check(tier_test() == (9, 1170, 986, 64), "tier totals")
    check(signed_example(10) == (1, 10), "signed obstruction")
    for a in (8, 9):
        e = 256
        q = 2**e
        k = q+1
        cap = a*k*e+1
        for c, power in ((4*cap, 17), (2*k*cap, 25)):
            r = 192*q*16*c
            check(r**8 < q**power, "variance budget")
        for t in (2, 3):
            digits = (2*a+1)*k*e//2+32*cap.bit_length()
            bits = (t*(digits+t+1)**t).bit_length()
            code_bits = t*bits+(t-1)*(digits+t)
            allowance = (t-1)*(2*a+1)*k*e//2 + t*k*e//32
            check(code_bits <= allowance, "digit budget")
    check(F(17, 8)+F(1, 2)+F(19, 3)+F(1, 32) == 9-F(1, 96), "three cuts")
    print("PSD: 36 Hermite columns, 72 tangent identities, 3 confluent determinants")
    print("AGM: 12 steps at p=32, integer enclosures and stationary table OK")
    print("Sweep: 710 overlap cases, 6 deletions, 57 canonical records, layer 44")
    print("Banks: 39 codes, 16 thin layers, 9 tier transcripts, 64 dependent visits")
    print("PASS", len(obligations), "targeted checks")


if __name__ == "__main__":
    main()

