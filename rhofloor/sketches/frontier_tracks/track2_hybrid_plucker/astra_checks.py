"""Independent checks for the Track 2 referee report. Python 3.9+ standard library.
Run without -O. Uses only tiny enumerated groups and integer threshold arithmetic.
"""

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt, log2


def prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def group(p, a=0, b=7, sel=0):
    assert (4 * a**3 + 27 * b * b) % p != 0
    R = defaultdict(list)
    for y in range(p):
        R[y * y % p].append(y)
    pts = [(x, y) for x in range(p) for y in R[(x**3 + a * x + b) % p]]
    n = len(pts) + 1
    if not prime(n):
        return n, None, None
    G = pts[sel]
    tab = {1: G}
    X, Y = G
    for k in range(2, n):
        x, y = tab[k - 1]
        s = (
            (3 * x * x + a) * pow(2 * y, -1, p)
            if x == X
            else (Y - y) * pow(X - x, -1, p)
        ) % p
        t = (s * s - x - X) % p
        tab[k] = (t, (s * (x - t) - y) % p)
    assert set(tab.values()) == set(pts) and tab[n - 1] == (X, -Y % p)
    return n, G, tab


def rank(rows, p):
    bs = {}
    for row in rows:
        row = [t % p for t in row]
        for i, x in enumerate(row):
            if x:
                if i not in bs:
                    bs[i] = [(y * pow(x, -1, p)) % p for y in row]
                    break
                row[:] = [(y - x * z) % p for y, z in zip(row, bs[i])]
    return len(bs)


def mobtri(u, v, z, x, y, t, p):
    x, y, t = x % p, y % p, t % p
    if len({u, v, z}) < 3 or len({x, y, t}) < 3:
        return
    A = (t - x) * (z - v) % p
    B = (t - y) * (z - u) % p
    coeff = [
        (x * B - y * A) % p,
        (y * A * u - x * B * v) % p,
        (B - A) % p,
        (u * A - v * B) % p,
    ]
    h = pow(next(c for c in coeff if c), -1, p)
    a, b, c, d = [w * h % p for w in coeff]
    assert (a * d - b * c) % p and all(
        (a * i + b - j * (c * i + d)) % p == 0 for i, j in zip((u, v, z), (x, y, t))
    )
    return a, b, c, d


def bestfit(p, n, tab, fn=lambda x, y: x + y):
    """For n<p every fit on two complete pairs has a unique map fixed by three values."""
    assert n < p
    pairs = [
        (k, n - k, fn(x, y) % p, fn(x, -y) % p)
        for k, (x, y) in tab.items()
        if k < n - k
    ]
    good = defaultdict(set)
    af = defaultdict(set)
    for k, l, u, v in pairs:
        if u != v and (k - l) % p:
            a = (k - l) * pow(u - v, -1, p) % p
            af[a, (k - a * u) % p].add(k)
    for (k, l, u, v), (s, t, z, w) in combinations(pairs, 2):
        if len({u, v, z, w}) < 4 or len({k % p, l % p, s % p, t % p}) < 4:
            continue
        m = mobtri(u, v, z, k, l, s, p)
        a, b, c, d = m
        if (a * w + b - t * (c * w + d)) % p == 0:
            good[m].update((k, s))
    return (
        2 * max(map(len, af.values()), default=0),
        2 * max(map(len, good.values()), default=1),
        max(good.items(), key=lambda t: len(t[1]), default=None),
    )


def witness(p, L, R, K, injective_outputs):
    n, G, tab = group(p)
    assert len(set(L + R)) == 10 and all(s % p != 0 for _, s in L + R)
    assert len(K) == 3 and all(len(row) == 7 for row in K)
    assert all(1 <= k < n - k for row in K for k in row)
    assert len({z for row in K for k in row for z in (k, 2 * k)}) == 42
    rows = []
    labels = []
    for i, (a, b) in enumerate(L):
        for j, (c, d) in enumerate(R):
            k = K[i][j]
            x = tab[k][0]
            z = tab[2 * k][0]
            v = (a + b * x) % p
            assert (c + d * z - 2 * v) % p == 0
            labels.extend([v, 2 * v % p])
            row = [0] * 20
            row[2 * i : 2 * i + 2] = [-2, -2 * x]
            row[6 + 2 * j : 8 + 2 * j] = [1, z]
            rows.append(row)
    assert rank(rows, p) == 18
    if injective_outputs:
        assert (
            len(set(labels)) == 42
            and all(1 <= v < n for v in labels)
            and max(labels[::2]) * 2 < n
        )
    assert labels[0] != K[0][0]
    print(
        "Curve equations only",
        p,
        n,
        G,
        "42 distinct endpoints, rank 18, first assigned value",
        labels[0],
    )


witness(
    211,
    [(30, 82), (128, 132), (165, 27)],
    [(156, 1), (6, 18), (171, 19), (195, 34), (20, 73), (15, 149), (140, 178)],
    [
        [71, 29, 91, 5, 1, 63, 55],
        [97, 27, 25, 41, 19, 21, 45],
        [49, 99, 93, 89, 95, 13, 79],
    ],
    True,
)
witness(
    97,
    [(15, 41), (64, 66), (82, 14)],
    [(59, 1), (62, 2), (26, 15), (1, 16), (37, 24), (19, 36), (4, 38)],
    [
        [29, 3, 5, 21, 37, 36, 15],
        [27, 39, 20, 28, 16, 33, 1],
        [11, 17, 13, 9, 35, 25, 31],
    ],
    False,
)


def eval_rank(tab, p, K, include_k=False):
    u, v = K[:2]
    d = 3 if include_k else 2
    values = {k: tab[k] + ((k,) if include_k else ()) for k in K}
    rows = []
    for i, j in combinations(K[2:], 2):

        def bilinear(r, s, i=i, j=j):
            def diff(a, b, c):
                return values[a][c] - values[b][c]

            return (
                (u - j) * (v - i) * diff(u, i, r) * diff(v, j, s)
                - (u - i) * (v - j) * diff(u, j, r) * diff(v, i, s)
            ) % p

        rows.append(
            [
                (bilinear(r, s) + (bilinear(s, r) if r != s else 0)) % p
                for r in range(d)
                for s in range(r, d)
            ]
        )
    return rows


p = 211
n, G, T = group(p)
K = [108, 147, 21, 55, 127, 136, 154, 158]
assert (147 - 7 * 190) % p == 83
assert [
    k for k, (x, y) in T.items() if (x + 190 - k * (7 * x + 147)) % p == 0
] == sorted(K)
assert (
    rank(eval_rank(T, p, K), p) == 2
    and rank(eval_rank(T, p, list(range(1, 9))), p) == 3
)
print("Eight-point witness", p, n, G, sorted(K), "ranks 2 and 3")

for p, a, b in [
    (43, 0, 7),
    (79, 0, 7),
    (97, 0, 7),
    (211, 0, 7),
    (61, 0, 2),
    (79, 1, 14),
]:
    n, G, T = group(p, a, b)
    B = next(i for i in range(1, n + 1) if i**20 >= n**11)
    buckets = [[k for k, (x, y) in T.items() if x % B == i] for i in range(B)]
    ranks = [
        rank(
            [row for K in buckets if len(K) >= 4 for row in eval_rank(T, p, K, extra)],
            p,
        )
        for extra in (False, True)
    ]
    assert ranks == [3, 5]
    print("Feature comparison", p, n, "ranks with (x,y), (x,y,k)", ranks)
    if n == p:
        continue
    A = max(
        max(Counter((k - s * x) % p for k, (x, y) in T.items() if 2 * k < n).values())
        for s in range(1, p)
    )
    assert A == {43: 3, 79: 5, 97: 4, 211: 5}[p]
    fits = [
        bestfit(p, n, T, f)[:2]
        for f in (
            lambda x, y: x + y,
            lambda x, y: x * x + y,
            lambda x, y: x + x * y,
            lambda x, y: x * x + x * y,
        )
    ]
    assert all(f[1] == 4 for f in fits)
    print("Lower-half maximum", A, "exact complete-pair points (affine, Mobius)", fits)
    if p == 43:
        assert all(x not in (0, 1) and y not in (1, p - 1) for x, y in T.values())

# The script also lists p=67, outside n<p. Enumerate all PGL2 maps there.
p = 67
n, G, T = group(p)
assert n == 79
W = {k: (x + y) % p for k, (x, y) in T.items()}
pairs = [k for k in T if k < n - k]
best = 0
for a, c, d in [(1, c, d) for c in range(p) for d in range(p)] + [
    (0, 1, d) for d in range(p)
]:
    for b in range(p) if a == 1 else range(1, p):
        if (a * d - b * c) % p == 0:
            continue
        hits = sum(
            all((a * W[j] + b - j * (c * W[j] + d)) % p == 0 for j in (k, n - k))
            for k in pairs
        )
        best = max(best, 2 * hits)
assert best == 4
print("Out-of-scope example", p, n, "x+y paired maximum", best)

p = 97
n, G, T = group(p)
assert (18 - 73 * 67) % p == 74
for k in (30, 31, 37, 42, 48, 49):
    x, y = T[k]
    w = (x + 6 * y) % p
    assert (w + 67) * pow(73 * w + 18, -1, p) % p == k
print("Six-point sharpness witness verified")

n, G, T = group(127, 1, 54)
assert n == 113 and G == (2, 8)


def ord2(p):
    return next(k for k in range(1, p) if pow(2, k, p) == 1)


assert (ord2(113), ord2(127)) == (28, 7)
print("Vanishing orbit sum on non-anomalous curve verified")
p = 2**256 - 2**32 - 977
n = int("FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141", 16)
assert gcd(p - 1, n - 1) == 6 and pow(2, 6, p) != 1
assert n - 1 > 6 * 2**160 * 2**93 == 3 * 2**160 * 2**94
for r, t, cap in [
    (3, 7, 8),
    (4, 13, 10),
    (2, 3, 12),
    (2, 3, 15),
    (3, 7, 4),
    (4, 13, 5),
]:
    lo, hi = 0, n
    while lo + 1 < hi:
        B = (lo + hi) // 2
        q = (n - 1) // 2 - (2 + cap * (r - 1)) * B
        if q >= 0 and q**r >= cap**r * (t - 1) * B ** (2 * r - 1):
            lo = B
        else:
            hi = B
    print("KST", r, t, cap, "max B", lo, "log2", log2(lo))
print("All checks passed")
