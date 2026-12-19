"""Seam 59X. Finite rational checks, including complete small transcript laws."""

from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod


counts = Counter()
digest = sha256()


def check(key, value, target):
    if value != target:
        raise ArithmeticError((key, value, target))
    counts[key] += 1
    digest.update(repr((key, value)).encode("ascii") + b"\n")


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() % 2


def combine(words):
    result = 0
    for word in words:
        result ^= word
    return result


def laws(d, scale):
    nodes = [scale*i*i for i in range(d+1)]
    weights = {x: prod(Q(1-y, x-y) for y in nodes if y != x) for x in nodes}
    weights[1] = -1
    mass = sum(a for a in weights.values() if a > 0)
    return [{x: sign*a/mass for x, a in weights.items() if sign*a > 0}
            for sign in (1, -1)]


def tails(zero, one, b):
    return zero >= 1-Q(6, b), one >= 1-Q(4, b)


def moments():
    check("boundary", tails(Q(1, 4), Q(1, 2), 8), (True, True))
    check("below bound", tails(Q(1, 5), Q(2, 5), 8), (False, False))
    for d, b in product(range(1, 9), (2, 4, 11, 32)):
        off, on = laws(d, b)
        K = b*d*d
        check("tails", tails(off[0], on[1], b), (True, True))
        check("extreme node", max(max(off), max(on)), K)
        for law in (off, on):
            check("total", sum(law.values()), 1)
            for q in range(d+1):
                for h in range(q+1):
                    for x in law:
                        possible = 0 <= x-h <= K-q
                        check("support", possible, h <= x and q-h <= K-x)
                        prob = Q(comb(K-q, x-h), comb(K, x)) if possible else Q(0)
                        check("point", prob, Q(comb(x, h)*comb(K-x, q-h),
                                              comb(K, q)*comb(q, h)))
        for i in range(d+2):
            values = [sum(v*x**i for x, v in law.items()) for law in (off, on)]
            check("moment threshold", values[0] == values[1], i <= d)
        if (d, b) == (3, 4):
            check("signed weights", (off, on), ({0: Q(350, 526), 4: Q(175, 526),
                                                 36: Q(1, 526)}, {1: Q(512, 526), 16: Q(14, 526)}))
    # Exhaust actual exchangeable bit masks, including off-diagonal patterns.
    for on, law in enumerate(laws(2, 2)):
        dist = Counter()
        for x in range(256):
            w = x.bit_count()
            if w in law:
                dist[x] = law[w]/comb(8, w)
        for i, j in combinations(range(8), 2):
            seen = Counter()
            for x, p in dist.items():
                seen[bit(x, i), bit(x, j)] += p
            check("two-bit law", dict(seen), {(0, 0): Q(36, 49), (0, 1): Q(6, 49),
                                               (1, 0): Q(6, 49), (1, 1): Q(1, 49)})
        check("third bit", sum(p for x, p in dist.items() if x & 7 == 7), Q(on, 49))


def header(tag, h, last, K):
    g, offset = divmod(tag % (1 << h), K**3)
    g += h
    if g > last or (tag % (1 << g)) >> h:
        return None
    a, r = divmod(offset, K*K)
    b, c = divmod(r, K)
    return g, a, b, c


def faces():
    # h=5 leaves 32 slots for four indices of 2^3 triples, h=t allowed.
    K, h, t = 2, 5, 8
    inverse = {}
    for g in range(h, t+1):
        for tail in range(1 << (t-g)):
            for a, b, c in product(range(K), repeat=3):
                tag = (tail << g) ^ ((g-h) << 3) ^ (a << 2) ^ (b << 1) ^ c
                inverse[tag] = (g, a, b, c)
    check("inverse domain", (len(inverse), min(inverse), max(inverse)), (120, 0, 231))
    for tag in range(1 << t):
        check("header", header(tag, h, t, K), inverse.get(tag))
    for j in range(h, t+1):
        for tail in range(1 << (t-j)):
            for idx in product(range(2), repeat=3):
                hits = []
                for prefix in range(1 << j):
                    tag = (tail << j) ^ prefix
                    dec = header(tag, h, t, K)
                    if dec is None:
                        continue
                    g, a, b, c = dec
                    active = [g <= j or y == bit(tag, g-1) for y in (0, 1)]
                    labels = [True, True] if g <= j else [((tail >> (g-j-1)) % 2) == y for y in range(2)]
                    check("both labels", active, labels)
                    if g == t:
                        third = c == 0
                    else:
                        other = 1-bit(tag, g)
                        third = g >= j and other != bit(tail, g-j) and c == idx[2]
                    if all(active) and (a, b) == idx[:2] and third:
                        hits.append(tag)
                want = (tail << j) + 8*(j-h) + 4*idx[0] + 2*idx[1] + (idx[2] if j < t else 0)
                check("singleton", hits, [want])
    check("outside header", header(31, h, t-1, K), None)
    for h in range(1, 8):
        for j in range(h+1):
            gain = 0
            for k in range(h+1):
                wins = sum(sum(int(x % (1 << k) == y) for x in range(1 << j)) == 1
                           for y in range(1 << k))
                check("prefix wins", wins, (1 << j) if j <= k else 0)
                gain += Q(wins*(1+(k == h)), (h+2)*(1 << k))
            check("mixture", gain, Q(2, h+2))
    # The unconditioned product of two unbiased bits can be status-dependent.
    observed = [Counter((a, b) for a, b in product(range(2), repeat=2) if a ^ b == f)
                for f in (0, 1)]
    check("joint trap", observed, [{(0, 0): 1, (1, 1): 1}, {(1, 0): 1, (0, 1): 1}])


def components(hit, edges):
    pool = set(hit)
    answer = 0
    while pool:
        frontier = [pool.pop()]
        answer += 1
        while frontier:
            v = frontier.pop()
            for x, y in edges:
                if v == y:
                    x, y = y, x
                if v == x and y in pool:
                    pool.remove(y)
                    frontier.append(y)
    return answer


def geometry():
    for edges in ([(i, i+1) for i in range(6)], [(0, i) for i in range(1, 7)],
                  [(0, 2), (2, 3), (1, 4), (1, 5)]):
        for mask in range(128):
            hit = {i for i in range(7) if bit(mask, i)}
            d = len(hit)-sum(x in hit and y in hit for x, y in edges)
            check("forest", d, components(hit, edges))
            for cap in (1, 2, 4):
                z = 1-prod((1-Q(d, a))**2 for a in range(1, cap+1))
                check("minorant", z, 1-(comb(d-1, cap)**2 if d else 1))
                check("sharp range", z == int(bool(hit)), d <= cap)
    check("cycle", components(range(3), [(0, 1), (1, 2), (2, 0)]), 1)
    triangle = [(0, 1), (1, 2), (2, 0)]
    check("cycle Euler", len(set(range(3)))-len(triangle), 0)
    check("two islands", components([0, 2], [(0, 1), (1, 2)]), 2)
    # Expand T_h of the scaled component count as a formal coefficient list.
    for cap in (4, 9, 16):
        s = {4: 2, 9: 3, 16: 4}[cap]
        a, b = Q(cap+1, cap-1), Q(-2, cap-1)
        v = Q(s+1, s-1)
        prev, curr = [1], [a, b]
        for h in range(1, 9):
            den = (v**h+v**(-h))/2
            check("normalizer", curr[0], den)
            for d in range(cap+2):
                val = sum(c*d**i for i, c in enumerate(curr))
                check("Chebyshev", abs(val) <= 1, 1 <= d <= cap)
            check("norm", sum(abs(c)*32**i for i, c in enumerate(curr)) <= 71**h, True)
            prev, curr = curr, [2*a*x+2*b*y-z for x, y, z in
                                zip(curr+[0], [0]+curr, prev+[0, 0], strict=True)]
    # One star, exponentially many counts. Cantor-style gaps are absent.
    seen = Counter()
    for mask in range(64):
        for center in (0, 1):
            size = center*(1+sum((1 << i)*bit(mask, i) for i in range(6)))
            seen[size] += 1
    check("all counts", dict(seen), {0: 64, **{v: 1 for v in range(1, 65)}})


def pair_probability(groups, wanted, w):
    # Each group is a tuple of votes. A guessed sign is unbiased.
    plus = minus = Q(1)
    truth = 0
    for votes in groups:
        n = len(votes)
        ones = sum(votes)
        truth ^= int(2*ones > n)
        high = Q(max(ones, n-ones), n)**w
        low = Q(min(ones, n-ones), n)**w
        plus *= high+low
        minus *= high-low
    return (plus+(-1)**(wanted ^ truth)*minus)/2**(len(groups)+1)


def lottery():
    for s, ell, w in ((2, 3, 2), (4, 3, 1)):
        hist = [Counter(), Counter()]
        rows = list(product(range(2), repeat=ell))
        # Per sign, count all ordered vote samples directly, with replacement.
        ways = {(r, y): sum(all(r[i] == y for i in draw)
                            for draw in product(range(ell), repeat=w))
                for r in rows for y in range(2)}
        check("sample sign domain", sorted({y for r, y in ways}), sorted(set(sum(rows, ()))))
        for groups in product(rows, repeat=s):
            f = sum(sum(r) > 1 for r in groups) % 2
            margins = tuple(abs(2*sum(r)-ell) for r in groups)
            hist[f][margins] += 1
            for desired in (0, 1):
                numerator = sum(prod(ways[r, y] for r, y in zip(groups, guess, strict=True))
                                for guess in product(range(2), repeat=s) if sum(guess) % 2 == desired)
                p = pair_probability(groups, desired, w)
                check("lottery", p, Q(numerator, 2**s * ell**(s*w)))
                check("odds", p > pair_probability(groups, 1-desired, w), f == desired)
        ideal = {v: prod(6 if x == 1 else 2 for x in v)//2 for v in product((1, 3), repeat=s)}
        for side in hist:
            check("margins", dict(side), ideal)
    # Condition on both word statuses separately. Independent votes are
    # produced from adjacent pairs of raw bits, then sampled with repetition.
    for z in range(64):
        raw = tuple((z >> (2*i)) & 3 for i in range(3))
        votes = tuple(1 if u in (1, 2) else 0 for u in raw)
        for sign, eligible in ((0, (0, 3)), (1, (1, 2))):
            for draw in product(range(3), repeat=2):
                actual = Counter(tuple(int(x == raw[i]) for x, i in zip(hint, draw, strict=True))
                                 for hint in product(eligible, repeat=2))
                matches = [int(v == sign) for v in (votes[draw[0]], votes[draw[1]])]
                ideal = {}
                for i, j in product(range(2), repeat=2):
                    a, b = matches
                    mass = (a if i else 2-a)*(b if j else 2-b)
                    if mass:
                        ideal[i, j] = mass
                check("bundle law", dict(actual), ideal)
    joint = [Counter() for _ in range(4)]
    for values in product(range(8), repeat=4):
        signs = tuple(int(x.bit_count() >= 2) for x in values)
        label = 2*(signs[0] ^ signs[1])+(signs[2] ^ signs[3])
        joint[label][tuple(abs(3-2*x.bit_count()) for x in values)] += 1
    target = {m: 4*3**m.count(1) for m in product((1, 3), repeat=4)}
    for law in joint:
        check("conditional margins", dict(law), target)
    # A near tie has worse odds than a unanimous group. Wrong windows can win.
    near, far = (1, 0, 1), (1, 1, 1)
    check("near odds", pair_probability((near, near), 1, 1), Q(1, 9))
    for w, expected in enumerate((Q(1, 12), Q(1, 36), Q(1, 108)), 1):
        check("far odds", (pair_probability((far, far), 1, w),
                           pair_probability((far, near), 1, w)), (0, expected))
    check("reversal", pair_probability((far, near), 1, 1) >
          pair_probability((near, near), 0, 1), False)
    wrong = pair_probability((far, far, far, near), 1, 3)
    correct = pair_probability((near,)*4, 0, 3)
    check("wrong window", wrong, Q(1, 432))
    check("right window", correct, Q(8**4+6*8**2+1, 16*27**4))
    check("bad windows", wrong > correct, True)
    for t, B in ((9, 2), (12, 3), (20, 4)):
        for residue in range(B):
            grid = [i for i in range(B, t-B+1) if i % B == residue]
            for g, j in product(grid, repeat=2):
                mismatch = [i for i in range(g-B+1, g+B+1) if (i > g) != (i > j)]
                want = [] if g == j else list(range(g+1, g+B+1) if g < j else range(g-B+1, g+1))
                check("grid", mismatch, want)
    for a in range(7):
        N = 1 << a
        p = Q(3, 4*N)
        law = {i: comb(N, i)*p**i*(1-p)**(N-i) for i in range(N+1)}
        check("one", sum(law.values()), 1)
        check("hit", law[1] >= Q(1, 4), True)
    check("shared lottery trap", Counter(2*x for x in (0, 1)), {0: 1, 2: 1})
    check("independent", Counter(sum(z) for z in product(range(2), repeat=2)), {0: 1, 1: 2, 2: 1})


def orthogonal(x, rows):
    return not any(parity(x & row) for row in rows)


def span(rows):
    return [combine(row for i, row in enumerate(rows) if bit(mask, i))
            for mask in range(1 << len(rows))]


def tiny_field():
    # F4 = F2[z]/(z^2+z+1), two complementary records per basis direction.
    table = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    for a, c, b, X, y, D in product(range(4), range(4), range(4), range(4), range(2), range(2)):
        z = []
        for l, off in enumerate((a, c)):
            slope = b if l == 0 else ((b & 1)*2 ^ (b >> 1)*3)
            z.append(tuple(off ^ v*slope ^ (D*(v ^ bit(y, l)) << l) for v in range(2)))
        chosen = [pair[bit(X, i)] for i, pair in enumerate(z)]
        check("field action", combine(chosen), a ^ c ^ table[b][X] ^ D*(X ^ y))
        for i in range(2):
            check("opposite", z[i][1-bit(X, i)] ^ chosen[i], table[b ^ D][1 << i])
        if X == y:
            check("old trace", chosen, [a ^ y*b, c])
    check("omitted shift leak", {table[b][2] ^ table[b ^ 1][2] for b in range(4)}, {2})
    # Only four possible pairs of hidden differences, not sixteen.
    check("same slope", Counter((b, table[b][2]) for b in range(4)),
          {(0, 0): 1, (1, 2): 1, (2, 3): 1, (3, 1): 1})


def ask(printed, selector, w):
    # Probe two hidden records. Second index depends on the first answer.
    i = (w % 4)
    y = bit(printed[1-bit(selector, i)], i)
    j = (i+1+3*y) % 9
    z = bit(printed[1-bit(selector, j)], j)
    return (i, y, j, z)


def replay():
    # Three types of positions, interleaved in three consecutive blocks.
    A = (0b101101101, 0b110110110)
    B = (0b101101101, 0b010010010)
    ha = [7]+[(1 << i) ^ (1 << (i % 3)) for i in range(3, 9)]
    hb = [(1 << i) ^ (1 << int(i % 3 == 1)) for i in range(2, 9)]
    universe = range(512)
    check("primal", [x for x in universe if orthogonal(x, ha)], sorted(span(A)))
    check("other primal", [x for x in universe if orthogonal(x, hb)], sorted(span(B)))
    check("different", len(set(span(A)) & set(span(B))), 2)
    check("asymmetric trap", min(x.bit_count() for x in span([a & b for a in A for b in B]) if x), 3)
    check("wrong same-code dual", orthogonal(B[1], ha), False)
    images = span(hb)
    check("unique dual proof", len(set(images)), 128)
    check("redundant proof", Counter(span(hb+[hb[0]])), {x: 2 for x in images})
    offsets = [v for v in universe if orthogonal(v, B)]
    check("all offsets", sorted(images), offsets)
    for u, v in enumerate(images):
        check("certificate", v >> 2, u)
    slopes = [b for b in universe if all(orthogonal(b & a, B) for a in A)]
    triples = (73, 146, 292)
    check("product dual", slopes, [b for b in universe if orthogonal(b, triples)])
    check("slope count", len(slopes), 64)
    for size in range(1, 4):
        for idx in combinations(range(9), size):
            mask = sum(1 << i for i in idx)
            hist = Counter(x & mask for x in slopes)
            if mask in triples:
                want = {v: 16 for v in universe if v & mask == v and v.bit_count() in (0, 2)}
            else:
                want = {v: 64 >> size for v in universe if v & mask == v}
            check("projections", dict(hist), want)
    for flag in (0, 1):
        check("first leak", Counter(parity((b ^ flag) & 73) for b in slopes), {flag: 64})
    for tag, selector in enumerate(span(A)):
        check("tag order", selector, 73*(tag ^ (parity(tag) << 2)))
        # Independent uniform oracle, all answer strings, including query indices.
        ideal = {}
        for w in offsets:
            for first, second in product(range(2), repeat=2):
                start = 2*bit(w, 1)+bit(w, 0)
                nxt = start+(4 if first else 1)
                ideal[w, start, first, nxt, second] = 16
        check("transcript support", len(ideal), 512)
        for flags in product((-1, 0, 1), repeat=2):  # -1 free, else forbidden
            lo, hi = [sum(1 << i for i, f in enumerate(flags) if f == c) for c in range(2)]
            syndrome = sum((f == bit(tag, i)) << i for i, f in enumerate(flags))
            observed = Counter()
            for b in slopes:
                # Selected offsets translate the whole kernel, not the slope.
                shift = selector & b
                check("kernel shift", orthogonal(shift, B), True)
                for a in offsets:
                    printed = (a ^ lo, a ^ b ^ hi)
                    left, right = printed[0] & ~selector, printed[1] & selector
                    w = left ^ right
                    check("sparse check", w ^ images[w >> 2], syndrome)
                    if syndrome:
                        continue
                    check("visible", w, a ^ shift)
                    check("gates", (left, right), (w & ~selector, w & selector))
                    hidden = (printed[0] & selector) ^ (printed[1] & ~selector)
                    check("hidden", hidden, w ^ b ^ (lo ^ hi))
                    observed[(w,)+ask(printed, selector, w)] += 1
                    for i in range(2):
                        if flags[i] != -1:
                            clear = ~(1 << i)
                            updated = (a ^ (lo & clear), a ^ b ^ (hi & clear))
                            changed = (updated[0] & ~selector, updated[1] & selector)
                            check("upgrade", changed, (left, right))
                            check("updated proof", images[combine(changed) >> 2], w)
            check("entire law", dict(observed), {} if syndrome else ideal)
    # Translates on six sites. Independent information sets may miss.
    left, right = {0, 1}, {3, 4}
    sizes = [len(left & {(i+j) % 6 for i in right}) for j in range(6)]
    check("translate", sizes, [0, 0, 1, 2, 1, 0])
    check("mean", Q(sum(sizes), 6), Q(len(left)*len(right), 6))
    # New degree in the truncation kernel, checked against forbidden words.
    for n in range(1, 10):
        words = {''.join(x) for x in product("xyz", repeat=n)
                 if all(p not in ''.join(x) for p in ("xx", "xy", "yx", "yy", "zz", "xzx", "yzy"))}
        check("kernel layer", sorted(words), sorted({("zxzy"*4)[i:i+n] for i in range(4)}))
        check("layer size", len(words), 3 if n == 1 else 4)


def main():
    moments()
    faces()
    geometry()
    lottery()
    tiny_field()
    replay()
    print("59X", sum(counts.values()), "checks in", len(counts), "groups")
    print("singletons", counts["singleton"], "lotteries", counts["lottery"],
          "upgrades", counts["upgrade"], "joint laws", counts["entire law"])
    print("ordered checks", digest.hexdigest())


if __name__ == "__main__":
    main()
