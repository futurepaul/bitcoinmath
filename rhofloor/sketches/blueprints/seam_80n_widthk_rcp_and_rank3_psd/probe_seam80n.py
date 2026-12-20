"""Finite controls for the sweep, the two lifts and carry simulation."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, isqrt, prod


def require(ok, name):
    if not ok:
        raise RuntimeError(name)


def ceil(x):
    return -(-x.numerator // x.denominator)


def det(matrix):
    a = [list(map(F, row)) for row in matrix]
    ans = F(1)
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return F(0)
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            ans = -ans
        ans *= a[i][i]
        for j in range(i + 1, len(a)):
            scale = a[j][i] / a[i][i]
            a[j] = [x - scale * y for x, y in zip(a[j], a[i], strict=True)]
    return ans


def budgets():
    count = 0
    for e in (256, 257, 512):
        q = 2**e
        K, H = q + 1, e + 1
        for a in (8, 9):
            A = a * K * H
            B = A**2 if a == 8 else 64 * K**2 * A
            C = 8 * A * H if a == 8 else 2 * K * A
            r = 2**30 * q * H * (A + B)
            require(512 * K * q * C <= r, "partition budget")
            require(r**4 < q**(4 * a - 19), "strict log")
            cutoff = q**(2 * a - 9)
            cases = (4 * r**2, cutoff, cutoff + 1)
            require([v < cutoff for v in cases] == [True, False, False], "root")
            for d in (1, 2, 7):
                b = K // (2 * (d + 2))
                if a == 8:
                    b = min(b, isqrt(K * H // (d + 2)))
                P = q**d
                alphabet = 2 * P * (q - 1) + 1
                require(1 + b * alphabet <= q**(d + 2), "tokens")
                require(8 * P * q * b * alphabet <= q**(2 * d + 4), "tube")
                require(4 * b * (d + 2) <= 2 * K, "orders")
                bits = min((b + 1) * A, 4 * b**2 * (d + 2) * e + 2 * K * e + A)
                require(bits <= C, "sections")
                count += 1
    return count


def sweep():
    selected, histogram = [], Counter()
    for row in product(range(4), repeat=3):
        items = frozenset(enumerate(row))
        small = [frozenset(s) for i in range(3)
                 for s in combinations(sorted(items), i)]
        full = []
        for s in small:
            family = [v for v in selected if s <= v]
            cap = 2**(3 - len(s))
            require(len(family) <= cap, "selection cap")
            if len(family) == cap:
                full.append((s, family))
        if not full:
            selected.append(items)
            continue
        s, family = full[0]
        histogram[len(s)] += 1
        for v in family:
            for i in range(1, 4 - len(s)):
                for t in combinations(v - s, i):
                    freq = sum(set(t) <= w for w in family)
                    require(freq * 2**i <= len(family), "spread")
    return (len(selected), *(histogram[i] for i in range(3)))


def moments():
    # Each of two positions has three alternatives, each label-color in [4].
    counts = Counter()
    for y in product(range(4), repeat=6):
        z = sum(y[i] == j % 2 and y[3 + j] == i % 2
                for i, j in product(range(3), repeat=2))
        counts[z] += 1
    mu = F(sum(x * n for x, n in counts.items()), 4**6)
    second = sum((x - mu)**2 * n for x, n in counts.items()) / (4**6 * mu**2)
    require(second <= (1 + F(4, 3))**2 - 1, "conflicting colors")
    return mu, second, counts[0]


def strips():
    D, P, T = 16, 2, 4
    hit = safe = unresolved = 0
    for dot in range(-P * D, P * D + 1):
        z = F(dot, P * D)
        rounded = F((2 * dot * T + P * D) // (2 * P * D), T)
        for j in range(-40, 41):
            c = F(j, 32)
            lo, hi = ceil(P * D * (c - F(1, T))), ceil(P * D * (c + F(2, T))) - 1
            require((lo <= dot <= hi) == (c - F(1, T) <= z < c + F(2, T)), "ends")
            for residual in (-7, 0, 7):
                true = c <= z + F(residual, 32)
                if c <= rounded - F(3, 2 * T):
                    require(true, "false acceptance")
                    safe += 1
                elif c > rounded + F(3, 2 * T):
                    require(not true, "rounded strip rejected a true comparison at the upper boundary")
                else:
                    unresolved += 1
                    if true:
                        require(lo <= dot <= hi, "missed true strip")
                        hit += 1
    return safe, unresolved, hit


def slice_check():
    D, q, T = 32, 2, 8
    R = F(1, T) + F(q - 1, D)
    lengths = Counter()
    high_hits = set()
    for wh in product(range(D // q), repeat=2):
        for y in product(range(q), repeat=2):
            z = [F(q * v + w, D) for v, w in zip(wh, y, strict=True)]
            h = F(17, 32)
            c = h
            for i, v in enumerate(wh):
                center = F(q * v, D)
                inside = abs(center - c) <= R
                require(inside == (ceil((c - R) * D / q) <= v <= (c + R) * D // q),
                        "high endpoints")
                if not inside:
                    result = c <= center
                    lengths[i] += 1
                    break
                c = (c - z[i]) * 2 * T
            else:
                result = c <= -1
                lengths[2] += 1
                high_hits.add(wh)
            true = h <= z[0] + z[1] / (2 * T) - F(1, (2 * T)**2)
            require(result == true, "slice decoder")
    return lengths[0], lengths[1], lengths[2], len(high_hits)


def layer():
    cells = [t for t in product(range(4), repeat=3) if sum(t) == 4]
    require(all(u == v or any(i > j for i, j in zip(u, v, strict=True))
                for u, v in product(cells, repeat=2)), "boxes")
    p = F(1, 4)
    tail = 4 * sum(comb(3, i) * (1 - p)**i * p**(3 - i) for i in range(2))
    covered = {x for msg in product(range(2), repeat=2)
               for x in product(range(4), repeat=2)
               if tuple(i // 2 for i in x) == msg}
    return len(cells), tail, len(covered)


def slack():
    u = (F(1, 20), F(3, 20), F(2, 20), F(5, 20), F(4, 20))
    a = [[(i-j)**2 + x - y + F(1, 80) for j, y in enumerate(u)]
         for i, x in enumerate(u)]
    leading = det([row[:3] for row in a[:3]])
    require(leading != 0, "rank three")
    for rows, cols in product(combinations(range(5), 4), repeat=2):
        require(det([[a[i][j] for j in cols] for i in rows]) == 0, "order four")
    b = [row[:3] + [row[0]] for row in a[:3]]
    b.append(b[0][:])
    b[-1][-1] += 1
    require(det(b) == leading, "rank four extension")
    return leading, min(map(min, a)), max(map(max, a))


def reduction():
    # F=(z-X)^2. Stationarity at z=1/2, delta=1 fixes X.
    z = F(1, 2)
    X = z + F(1, 2) + 3 * z**5
    linear, constant = -F(1, 3), (2 * X - 1) / 6
    table = [[int(j == i + 1) for j in range(5)] for i in range(5)]
    table[-1] = [constant, linear, 0, 0, 0]
    for i in range(5):
        require(sum(table[i][j] * z**j for j in range(5)) == z**(i + 1), "stationary")
    for r in (1, 2, 5):
        s = r * (r + 1) // 2 + 3
        n = r**2 + 1
        N = 2 * (s**2 + 1)
        M = (100 * N)**(10 * n)
        require(5**(2 * n) * 3 * N < M, "dependence")
        require(5**(n * N) * (2 * N * M + 1)**(s**2 + 1) < (M + 1)**N, "dimension")
    def char(t):
        return det([[t * (i == j) - table[i][j] for j in range(5)] for i in range(5)])
    return X, char(z), char(1)


def kronecker():
    base = 101
    powers = [sum(d * 3**j for j, d in enumerate(digits))
              for digits in product(range(3), repeat=3)]
    require(sorted(powers) == list(range(27)), "mixed radix")
    val = sum(F((-1)**i, base**i) for i in powers)
    require(2 * val > 1, "leading coefficient")
    return len(powers), max(powers), val.numerator % 1009


def confluent():
    N, d = 9, 2
    lambdas = [F(9, 8)**b for b in range(d + 1)]
    matrix = [[F(i, N)**a * u**i for u in lambdas for a in range(d + 1)]
              for i in range(N)]
    value = det(matrix)
    closed = prod(factorial(a) * (u / N)**a for u in lambdas for a in range(d + 1))
    closed *= prod((v - u)**((d + 1)**2) for u, v in combinations(lambdas, 2))
    require(value == closed, "confluent determinant")
    return value.numerator, value.denominator.bit_length()


def taylor():
    l = 4
    h = 2**l
    c = [F(1, h**j * factorial(j)) for j in range(l + 1)]
    def poly(x):
        return sum(w * x**j for j, w in enumerate(c))
    count = 0
    for i, j in product(range(6), repeat=2):
        x, t = F(i, 5), F(j, 5)
        a, b = poly(x), poly(t)
        slope = sum(k * c[k] * t**(k - 1) for k in range(1, l + 1))
        gap = (x - t)**2 * sum(c[k] * (k - 1 - u) * x**u * t**(k - 2 - u)
                               for u in range(l - 1) for k in range(u + 2, l + 1))
        require(gap == a - b - slope * (x - t), "Taylor gap")
        target = a**h - b**h - h * b**(h - 1) * slope * (x - t)
        for step in range(l):
            gap = (a - b)**2 + 2 * b * gap
            a, b = a**2, b**2
        require(gap == target and gap >= 0, "Bregman composition")
        count += 1
    return count


def cheb(d, x):
    f, g = F(1), x
    for j in range(d):
        f, g = g, 2 * x * g - f
    return f


def carry():
    l = 6
    d = 12
    norm = cheb(d, 1 + F(1, l))
    Q = [cheb(d, 1 + F(1 - 2 * i, l)) / norm for i in range(l + 1)]
    require(Q[0] == 1 and max(map(abs, Q[1:])) * norm == 1, "mismatch")
    worst = F(0)
    ones = 0
    for x, y in product(range(2**l), repeat=2):
        gen, prop = [1], [0]
        c = 1
        for i in range(l):
            u = (y >> i) & 1
            v = 1 - ((x >> i) & 1)
            gen.append(u & v)
            prop.append(u ^ v)
            c = gen[-1] + prop[-1] * c
        exact = sum(g * prod(prop[i + 1:]) for i, g in enumerate(gen))
        require(exact == c == int(x <= y), "carry bits")
        approx = sum(g * Q[prop[i + 1:].count(0)] for i, g in enumerate(gen))
        worst = max(worst, abs(approx - c))
        ones += c
    require(worst * norm <= l + 1, "pointwise")
    return ones, norm, worst


def witness():
    return dict(
        budget=budgets(),
        sweep=sweep(), moments=moments(), strip=strips(), slice=slice_check(), boxes=layer(),
        slack=slack(), stationary=reduction(), radix=kronecker(), graph=confluent(),
        squares=taylor(), carry=carry(),
    )


def decoder():
    # The exact and rounded linear systems for a small diagonal factorization.
    N = 6
    u = [F(i, 4 * N) for i in (3, 1, 4, 6, 2, 5)]
    eps = F(1, 16 * N)
    def round_grid(x):
        return F((x * N**10 + F(1, 2)) // 1, N**10)
    recovered = []
    for i in range(N):
        options = []
        for tick in range(1, N + 1):
            offset = F(tick, 4 * N)
            residuals = []
            for j in range(N):
                v = (i - j)**2 + u[i] - u[j] + eps
                height = j**2 - u[j] + eps
                residuals.append(i**2 + offset - 2 * j * i + round_grid(height) - round_grid(v))
            if max(map(abs, residuals)) <= F(1, N**5):
                options.append(tick)
        require(len(options) == 1, "rounded decoding")
        recovered.append(options[0])
    return tuple(recovered)


def transcript():
    # Two signs share the leading direction and have independent second directions.
    # Reconstruct every section from blocks, grouping by transcript and tail label.
    high = (8, 0, 4)
    words = list(product(range(2), repeat=3))
    rows = list(product(range(6, 12), repeat=2))
    blocks = {}
    total = reused = 0
    for low in words:
        tail = (low[1] - low[2], low[2] - low[0])
        target = set()
        for row in rows:
            names, seen = [], {}
            passed = True
            for j in range(2):
                c = F(row[j], 16)
                for address in (0, j + 1):
                    center = F(high[address], 16)
                    if abs(center - c) > F(3, 16):
                        answer = center >= c
                        break
                    if address in seen:
                        reused += 1
                    else:
                        seen[address] = low[address]
                        names.append((j, low[address]))
                    c = 16 * (c - center - F(seen[address], 16))
                else:
                    answer = c <= tail[j]
                if not answer:
                    passed = False
                    break
            actual = all(16 * row[j] <= 16 * (high[0] + low[0]) + high[j + 1] +
                         low[j + 1] + tail[j] for j in range(2))
            require(actual == passed, "transcript acceptance")
            if passed:
                target.add(row)
                blocks.setdefault((tuple(names), tail), set()).add(row)
        total += len(target)
    sizes = []
    for low in words:
        tail = (low[1] - low[2], low[2] - low[0])
        union = set()
        for (names, label), rows_in_block in blocks.items():
            if label != tail:
                continue
            if all(low[0 if i == 0 else j + 1] == value
                   for i, (j, value) in enumerate(names)):
                union.update(rows_in_block)
        exact = {row for row in rows
                 if all(16 * row[j] <= 16 * (high[0] + low[0]) + high[j + 1] +
                        low[j + 1] + tail[j] for j in range(2))}
        require(union == exact, "transcript consistency")
        sizes.append(len(union))
    require(total == sum(sizes), "coverage")
    return total, len(blocks), reused, tuple(sizes)


def data_checks():
    observed = witness()
    observed.update(decoder=decoder(), transcript=transcript())
    expected = dict(
        budget=18, sweep=(8, 42, 12, 2), moments=(F(9, 16), F(49, 27), 2366),
        strip=(5787, 4584, 2208), slice=(640, 364, 20, 10), boxes=(12, F(5, 8), 16),
        slack=(F(1591, 200), F(1, 80), F(1293, 80)), stationary=(F(35, 32), 0, F(109, 96)),
        radix=(27, 26, 219), graph=(45943373101939347033, 160), squares=36,
        carry=(2080, F(247177841, 531441), F(1844164, 247177841)),
        decoder=(3, 1, 4, 6, 2, 5), transcript=(93, 14, 156, (9, 6, 9, 9, 16, 12, 16, 16)))
    obligations = {name: (lambda w, key=name: w[key] == expected[key]) for name in expected}
    damage = {}
    def change(name, key, pos, value):
        w = observed.copy()
        if pos is None:
            w[key] = value
        else:
            fields = list(w[key])
            fields[pos] = value
            w[key] = tuple(fields)
        damage[name] = (key, w)
    change("omit-e257", "budget", None, 12)
    change("select-extra", "sweep", 0, 9)
    change("drop-two-core", "sweep", 3, 0)
    change("ignore-conflicts", "moments", 1, F(3))
    change("wrong-label", "moments", 0, F(9, 4))
    change("open-left", "strip", 2, 2207)
    change("round-away", "strip", 0, 5786)
    change("erase-early", "slice", 0, 0)
    change("count-low", "slice", 3, 20)
    change("noncentral", "boxes", 0, 10)
    change("miss-budget", "boxes", 1, F(1, 4))
    change("zero-minor", "slack", 0, 0)
    change("unshift", "slack", 1, 0)
    change("omit-penalty", "stationary", 0, 1)
    change("nonroot", "stationary", 1, F(1, 32))
    change("collision", "radix", 0, 26)
    change("derivative-scale", "graph", 1, 159)
    change("drop-diagonal", "squares", None, 30)
    change("wrong-offset", "decoder", 1, 2)
    change("ignore-dependence", "transcript", 2, 0)
    change("merge-blocks", "transcript", 1, 13)
    change("strict-carry", "carry", 0, 2016)
    change("exact-chebyshev", "carry", 2, 0)
    return observed, obligations, damage


def main():
    w, checks, damage = data_checks()
    for label, predicate in checks.items():
        if not predicate(w):
            raise RuntimeError((label, w[label]))
    for label, (target, candidate) in damage.items():
        if checks[target](candidate):
            raise RuntimeError(label)
    for label, result in w.items():
        if isinstance(result, tuple):
            result = ' '.join(map(str, result))
        print(label, result)


if __name__ == "__main__":
    main()
