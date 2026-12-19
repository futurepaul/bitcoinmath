"""Seam 60X. Finite identities, negative controls and complete small laws."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations, product
from math import comb, isqrt, prod

groups = Counter()
digest = sha256()


def check(key, observed, expected):
    if observed != expected:
        raise ArithmeticError((key, observed, expected))
    groups[key] += 1
    digest.update(repr((key, observed)).encode("ascii") + b"\n")


def bit(x, j):
    return (x >> j) & 1


def parity(x):
    return x.bit_count() % 2


def add(xs):
    y = 0
    for x in xs:
        y ^= x
    return y


def span(rows):
    return [add(a for i, a in enumerate(rows) if bit(x, i)) for x in range(1 << len(rows))]


def parts(mask, edges):
    cells = [{i} for i in range(mask.bit_length()) if bit(mask, i)]
    for i, j in edges:
        if not (bit(mask, i) and bit(mask, j)):
            continue
        a, b = (next(c for c in cells if x in c) for x in (i, j))
        if a != b:
            cells.remove(b)
            a.update(b)
    return len(cells)


def sinks(mask, arity, edges):
    return sum(bit(mask, i) * prod(1-bit(mask, y) for x, y in edges if i == x)
               for i in range(arity))


def graphs():
    pairs = list(combinations(range(4), 2))
    histogram = Counter()
    for raw in range(64):
        edges = {p for i, p in enumerate(pairs) if bit(raw, i)}
        perfect = all((x, y) in edges for i in range(4)
                      for x, y in combinations(sorted(v for u, v in edges if u == i), 2))
        defects = []
        for mask in range(16):
            k, c = sinks(mask, 4, edges), parts(mask, edges)
            check("sink count", k, (mask & ~sum(1 << i for i in range(4)
                  if any((i, j) in edges and bit(mask, j) for j in range(4)))).bit_count())
            check("at least one per component", k >= c, True)
            if c != k:
                defects.append(mask)
            histogram[c, k] += 1
        check("perfect elimination iff exact", not defects, perfect)
    check("graph histogram", dict(histogram), {(0, 0): 64, (1, 1): 565, (2, 2): 303, (3, 3): 38,
                                              (4, 4): 1, (1, 2): 48, (2, 3): 4, (1, 3): 1})
    check("cyclic orientation", sinks(7, 3, [(0, 1), (1, 2), (2, 0)]), 0)
    check("bad elimination", sinks(7, 3, [(0, 1), (0, 2)]), 2)
    for cap in (4, 9, 16):
        v = Q(isqrt(cap)+1, isqrt(cap)-1)
        for z in range(cap+3):
            x = Q(cap+1-2*z, cap-1)
            a, b = 1, x
            for h in range(1, 8):
                normal = (v**h+v**(-h))/2
                p = 1-(b/normal)**2
                check("old interval", 1-p <= 1/normal**2, 1 <= z <= cap)
                check("minorant", p <= int(z > 0), True)
                if z == 0:
                    check("origin", b, normal)
                a, b = b, 2*x*b-a


def root(e, d):
    height, _ = divmod(e, d)
    x = 1 << height
    for pos in reversed(range(height)):
        trial = x + (1 << pos)
        if trial**d <= (1 << e):
            x = trial
    return x


@cache
def budget(e):
    # epsilon=1/2, c=a=1. Dyadic m=2^e, exact floors in (5).
    t, r = root(e, 2400), root(e, 200)
    for x, d in ((t, 2400), (r, 200)):
        check("integer root", x**d <= 2**e < (x+1)**d, True)
    return t * (1 << e) * r*r


def bracket(n):
    # log budget lies in (2425e/2400 - 3, 2425e/2400].
    low = (n.bit_length()-1)*2400//2425
    for mid in range(low+4, low-1, -1):
        if budget(mid) <= n:
            return mid
    raise ArithmeticError("dyadic bracket")


def parameters():
    for j in (10, 12, 14):
        e = 2400*j
        t, r = 2**j, 2**(12*j)
        n = 2**(2425*j)
        check("dyadic center", budget(e) == n, True)
        other = budget(e+1)
        check("neighbor bounds", (n//16 <= budget(e-1) <= n//2, 2*n <= other <= 16*n),
              (True, True))
        check("nonpower floors", (root(e-1, 2400), root(e+1, 2400)),
              {10: (1023, 1024), 12: (4094, 4097), 14: (16379, 16388)}[j])
        for target, power in ((n-1, e-1), (n, e), (other-1, e), (other, e+1)):
            pos = bracket(target)
            check("bracket", pos, power)
            check("both endpoints", budget(pos) <= target < budget(pos+1), True)
        h = 4*isqrt(t)*(t+1).bit_length()
        check("integer height", h, 4*(j+1)*2**(j//2))
        cost = 6*(2*h*(2*t+4)+1)
        check("exact norm budget", cost, {10: 34670598, 12: 327315462, 14: 3020267526}[j])
        check("norm slack", cost < r, True)
        for name, gamma in zip(("B2", "DM"), (1, 2), strict=True):
            check("basis exponent", gamma, {"B2": 1, "DM": 2}[name])
            # Raise both sides to the fourth power. Charge up to 16x padding.
            used = (2*h*(t+1))**4*(16*n)**(4*gamma+2)
            limit = 2**(e*(4*gamma+3))
            check("exact ratio", Q(used, limit) ==
                  Q((8*(j+1)*(2**j+1))**4, 2**((2350-100*gamma-2)*j-16*gamma-8)), True)
            check("leaf slack", used < limit, True)
    # Concrete power choices in the open B interval.
    for a, b in ((Q(1, 8), Q(1, 4)), (Q(1, 4), Q(1, 2)), (Q(1, 2), Q(1, 8))):
        exponent = 1/(2+2*a+b)
        check("exact exponent", exponent, {Q(1, 8): Q(2, 5), Q(1, 4): Q(1, 3),
                                           Q(1, 2): Q(8, 25)}[a])
        check("strict third", exponent > Q(1, 3), (a, b) == (Q(1, 8), Q(1, 4)))


def planar(mask, n):
    # One crossing of opposite chords for each four terminals in convex position.
    out = mask
    for index, (a, b, c, d) in enumerate(combinations(range(n), 4), n):
        x = bit(mask, a)*bit(mask, c)
        y = bit(mask, b)*bit(mask, d)
        out += (x+y-x*y) << index
    return out


def route():
    edges = [(0, 1), (1, 2), (2, 3), (0, 3)]+[(i, 4) for i in range(4)]
    for mask in range(16):
        routed = planar(mask, 4)
        check("square routing", parts(routed, edges), int(mask != 0))
        check("square diagonals", routed >> 4, int(mask in (5, 7, 10, 11, 13, 14, 15)))
    # At eight terminals use a second crossing enumeration by interleaving pairs.
    positions = {quad: i for i, quad in enumerate(combinations(range(8), 4), 8)}
    check("slot count", (len(positions), max(positions.values())), (70, 77))
    for mask in range(256):
        enabled = set()
        for i, j in combinations([x for x in range(8) if bit(mask, x)], 2):
            for k in range(i+1, j):
                for l in set(range(8))-set(range(i, j+1)):
                    enabled.add(positions[tuple(sorted((i, j, k, l)))])
        routed = planar(mask, 8)
        check("chords", routed, mask+sum(1 << i for i in enabled))
        check("zero and one", (routed == 0, routed.bit_count() == 1),
              (mask == 0, mask.bit_count() == 1))

    # H=8, t=11, K=2. A decoder checks zeros after the header through g.
    def decode(x):
        q, slot = divmod(x % 256, 78)
        g = 9+q
        if g > 11 or (x >> 8) % (1 << (g-8)):
            return None
        return g, slot
    domain = {(suffix << g)+78*(g-9)+i: (g, i) for g in (9, 10, 11)
              for i in range(78) for suffix in range(1 << (11-g))}
    check("all slots", len(domain), 546)
    for x in range(2048):
        check("decoder", decode(x), domain.get(x))
    for j in range(12):
        suffixes = range(1 << (11-j))
        check("face sizes", len(suffixes)*2**j, 2048)
        for suffix in suffixes:
            tags = [(suffix << j)+x for x in range(1 << j)]
            blocks = Counter()
            for x in tags:
                if decode(x) is None:
                    continue
                g, slot = decode(x)
                if g in (j, j+1):
                    blocks[g, x >> g] += 1
            check("whole varying blocks", dict(blocks),
                  {(g, suffix >> (g-j)): 78 for g in (j, j+1)
                   if 9 <= g <= 11 and not (suffix % (1 << (g-j)))})
            if j < 9:
                continue
            for a, b, c in product(range(2), repeat=3):
                hit = []
                for x in tags:
                    pair = decode(x)
                    if pair is None:
                        continue
                    g, slot = pair
                    # At g both labels must be legal. Past g the opposite must be inactive.
                    both = all(g <= j or bit(x, g-1) == y for y in (0, 1))
                    label = 1-bit(x, g)
                    check("opposite label", label, int(x % (2 << g) < (1 << g)))
                    opposite = g == 11 or (g >= j and label != bit(suffix, g-j))
                    terminal = 4*a+2*b+(0 if g == 11 else c)
                    if both and opposite and slot == terminal:
                        hit.append(x)
                check("planar singleton", hit,
                      [suffix*2**j+78*(j-9)+4*a+2*b+c*(j != 11)])


def payloads():
    # Three disjoint pairs of literals, private affine payloads over F3.
    guards = (3, 12, 48)
    hist = Counter()
    failures = Counter()
    for z in range(64):
        polynomials = [(1+bit(z, i)-bit(z, (i+3) % 6)) % 3 for i in range(3)]
        values = [p*int(z & g == g) for p, g in zip(polynomials, guards, strict=True)]
        masses = Counter(sum(a*b for a, b in zip(coins, values, strict=True)) % 3
                         for coins in product(range(3), repeat=3))
        check("nonzero OR", dict(masses), {0: 9, 1: 9, 2: 9} if any(values) else {0: 27})
        if not any(values):
            continue
        first = next(i for i, a in enumerate(values) if a)
        for live in range(64):
            widths = [(g & live).bit_count() for g in guards]
            hist[first, widths[first]] += 1
            kept = [v for i, v in enumerate(values) if widths[i] <= 1]
            miss = not any(kept)
            lost = widths[first] > 1
            check("lost first", lost, live & guards[first] == guards[first])
            check("one witness", miss <= lost, True)
            failures[sum(v != 0 for v in values), miss] += 1
    check("selected width law", dict(hist), {(i, w): n*comb(2, w) for i, n in
                                             enumerate([256, 128, 80]) for w in range(3)})
    check("guard failure law", dict(failures), {(1, False): 1104, (1, True): 368,
                                                (2, False): 300, (2, True): 20,
                                                (3, False): 63, (3, True): 1})
    check("all guards trap", sum(max((g & live).bit_count() for g in guards) > 1
                                 for live in range(64)), 37)
    # On a fixed linear bank the union of all translates of small Hamming balls
    # must fit. Here the private linear direction ranges over the entire cube.
    check("private directions", sum(comb(16, j) for j in range(3))*2**4, 2192)
    check("private separation", 2192 < 2**16, True)


def affine_tests():
    # One private dense basis and three different one-coordinate residuals.
    a = (1, 2, 1, 1, 2)
    rows = ((2, 2, 1, 1, 2), (2, 1, 0, 2, 1), (1, 2, 1, 1, 0))
    forbidden = (1, 0, 2)
    hist = Counter()
    for x in product(range(2), repeat=5):
        dense = sum(u*v for u, v in zip(x, a, strict=True)) % 3
        vals = tuple(sum(u*v for u, v in zip(x, row, strict=True)) % 3 for row in rows)
        success = all(u != y for u, y in zip(vals, forbidden, strict=True))
        trials = []
        for g in range(3):
            reconstructed = ((g+x[0]) % 3, (2*g+x[2]) % 3, (g+x[4]) % 3)
            if g == dense:
                check("private residuals", reconstructed, vals)
            if g == dense and all(v != y for v, y in zip(reconstructed, forbidden, strict=True)):
                trials.append(g)
        check("unique pin", trials, [dense] if success else [])
        hist[dense, success] += 1
    check("affine law", dict(hist), {(0, False): 8, (2, True): 5, (1, False): 9,
                                    (0, True): 3, (2, False): 5, (1, True): 2})
    # A parity matrix of independent repeated columns retains full rank
    # precisely when every column type survives.
    for r in range(1, 5):
        sizes = Counter()
        for live in range(1 << (3*r)):
            types = {j % r for j in range(3*r) if bit(live, j)}
            sizes[len(types)] += 1
        check("dense surviving rank", dict(sizes), {v: comb(r, v)*7**v for v in range(r+1)})


def orth(x, rows):
    return all(parity(x & a) == 0 for a in rows)


A, B = (93, 98), (21, 122)
HA, HB = (5, 9, 17, 34, 67), (5, 10, 19, 34, 66)
selectors = span(A)
certificates = span(HB)


def trace(tag, words):
    sel = selectors[tag]
    lo, hi = words
    left, right = lo & ~sel, hi & sel
    w = left ^ right
    u = w >> 2
    scratch = w ^ certificates[u]
    return sel, left, right, w, u, scratch


def adaptive(words, sel, w):
    i = w % 4
    y = bit(words[1-bit(sel, i)], i)
    j = (i+1+2*y) % 7
    z = bit(words[1-bit(sel, j)], j)
    return i, y, j, z


def upgrade(words, data, side, site):
    return tuple(word ^ (d & (1 << site) if c == side else 0)
                 for c, (word, d) in enumerate(zip(words, data, strict=True)))


def private_words():
    universe = range(128)
    for code, H in ((A, HA), (B, HB)):
        check("primal", sorted(span(code)), [x for x in universe if orth(x, H)])
    dual = [x for x in universe if orth(x, B)]
    check("dual", sorted(certificates), dual)
    check("uniqueness", len(set(certificates)), 32)
    check("redundancy trap", Counter(span(HB+(HB[1],))), {v: 2 for v in dual})
    mixed = [a & b for a in A for b in B]
    square = [a & b for a in A for b in A]
    check("mixed generators", mixed, [21, 88, 0, 98])
    check("square generators", square, [93, 64, 64, 98])
    ab, aa = sorted(set(span(mixed))), sorted(set(span(square)))
    check("mixed product", ab, [0, 21, 47, 58, 77, 88, 98, 119])
    check("square differs", aa, [0, 29, 34, 63, 64, 93, 98, 127])
    check("two distances", (min(x.bit_count() for x in ab[1:]),
                            min(x.bit_count() for x in aa[1:])), (3, 1))
    slopes = [s for s in universe if orth(s, ab)]
    check("slopes", slopes, [0, 5, 25, 28, 34, 39, 59, 62, 74, 79, 83, 86, 104, 109, 113, 116])
    check("wrong mask", (orth(9, aa), orth(9, ab), orth(25, aa), orth(25, ab)),
          (True, False, False, True))
    for i, j in combinations(range(7), 2):
        check("pair law", Counter((bit(s, i), bit(s, j)) for s in slopes),
              {(0, 0): 4, (0, 1): 4, (1, 0): 4, (1, 1): 4})
    for d in range(2):
        check("first leak", Counter(parity((s ^ d) & 21) for s in slopes), {d: 16})

    for tag, sel in enumerate(selectors):
        check("systematic", sel % 4, tag)
        for lo, hi in product(range(4), repeat=2):
            data = lo, hi
            y = sum(bit(data[bit(tag, i)], i) << i for i in range(2))
            ideal = {}
            for v in dual:
                w = v ^ y
                i = w & 3
                for a, b in product(range(2), repeat=2):
                    ideal[w, i, a, i+(3 if a else 1), b] = 4
            hist = Counter()
            for s, off in product(slopes, dual):
                words = off ^ lo, off ^ s ^ hi
                full = trace(tag, words)
                _, l, r, w, u, scratch = full
                check("decoder", scratch, y)
                check("proof", (certificates[u], l, r), (w ^ y, w & ~sel, w & sel))
                hidden = (words[0] & sel) ^ (words[1] & ~sel)
                check("opposite", hidden, w ^ s ^ lo ^ hi)
                hist[(w,)+adaptive(words, sel, w)] += 1
                # Clear a genuine forced bit, including the newly valid trace.
                if y != 0:
                    continue
                for site in range(2):
                    side = 1-bit(tag, site)
                    if not bit(data[side], site):
                        continue
                    changed = upgrade(words, data, side, site)
                    delta = tuple(x ^ z for x, z in zip(words, changed, strict=True))
                    expected = [0, 0]
                    expected[side] = 2**site
                    check("exact edit", delta, tuple(expected))
                    check("old trace", trace(tag, changed), full)
                    other = tag ^ (1 << site)
                    before, after = trace(other, words), trace(other, changed)
                    check("new sibling", (before[-1], after[-1]), (2**site, 0))
                    check("sibling proof", (after[3] ^ before[3], certificates[after[4]]),
                          (2**site, after[3]))
            check("full histogram", dict(hist), ideal)
            check("support", (len(hist), sum(hist.values())), (128, 512))


def matrix_lift():
    # Column-major binary multiplication matrices for 0, 1, z, 1+z in F4.
    mul = (0, 9, 14, 7)
    pairs = list(product((1, 2, 3), repeat=2))
    columns = [u*bit(v, 0)+4*u*bit(v, 1) for u, v in pairs]
    matrices = span(columns)
    check("outer columns", columns, [1, 4, 5, 2, 8, 10, 3, 12, 15])
    check("onto", Counter(matrices), {x: 32 for x in range(16)})
    check("distance", Counter(sum(parity(a & v) for v in columns) for a in range(1, 16)),
          {4: 9, 6: 6})
    kappa = matrices.index(9)
    check("identity", kappa, 17)
    for m in range(16):
        fiber = [i for i, x in enumerate(matrices) if x == m]
        for subset in combinations(range(9), 3):
            hist = Counter(tuple(bit(x, i) for i in subset) for x in fiber)
            check("inner law", dict(hist), {x: 4 for x in product(range(2), repeat=3)})
    for b, h in enumerate(matrices):
        check("full shift", matrices[b ^ kappa], h ^ 9)
        if h not in mul:
            continue
        for flag, x in product((0, 1), range(4)):
            dst = add(u for i, (u, v) in enumerate(pairs)
                      if bit(b ^ (flag*kappa), i) and parity(v & x))
            # Schoolbook multiplication and z^2=z+1.
            f = mul.index(h) ^ flag
            raw = (f if x & 1 else 0) ^ (2*f if x & 2 else 0)
            check("multiply", dst, raw ^ (7 if raw >= 4 else 0))
    check("partial identity trap", sorted(set(mul) & {v ^ 1 for v in mul}), [])


def live_sites():
    # One potential accepting path per site, with a global linear nonzero test.
    # At every fixed input thin paths by the number of live guard sites.
    n = 5
    all_sets = list(combinations(range(n), 2))
    counts = Counter()
    for z in product((1, 2, 3), repeat=n):
        def active(v):
            return [i for i, x in enumerate(v)
                    if bit(x, 0) and (sum(bit(y, 1) for y in v)+i) % 2]

        old = active(z)
        for live in all_sets:
            kept = [i for i in old if i not in live]
            if old and not kept:
                check("lost path", old[0] in live, True)
            for j in live:
                new = active(z[:j]+(0,)+z[j+1:])
                reduced = [i for i in new if i not in live]
                check("new undercount", bool(reduced) <= bool(new), True)
                counts[bool(old), bool(kept), bool(new), bool(reduced)] += 1
    check("joint thinning", dict(counts), {
        (True, True, True, True): 2940, (True, False, True, False): 192,
        (True, True, True, False): 320, (True, False, False, False): 212,
        (True, False, True, True): 460, (False, False, False, False): 96,
        (False, False, True, True): 236, (True, True, False, False): 376,
        (False, False, True, False): 28})
    for i in range(n):
        check("uniform next", sum(i in x for x in all_sets), 4)
    for r in range(6):
        exposure = Counter(len(set(L) & set(range(r))) for L in all_sets)
        check("hypergeometric", dict(exposure),
              {k: comb(r, k)*comb(n-r, 2-k) for k in range(3) if k <= r and 2-k <= n-r})
    # A support condition on the punctured alphabet is essential.
    check("degree two trap", [(1-bit(z, 0))*(1-bit(z, 1)) for z in range(4)], [1, 0, 0, 0])
    for coeff in range(1, 8):
        vals = [parity(coeff & (4+z)) for z in (1, 2, 3)]
        check("linear failure", sum(vals), [0, 2, 2, 2, 3, 1, 1, 1][coeff])
    # A union of point guards does distinguish all single-site substitutions.
    for z in product(range(4), repeat=3):
        hits = sum(v == z for v in product((1, 2, 3), repeat=3))
        check("point cover", hits, int(0 not in z))


def layers():
    # Three binary choices. All labelled trees on six vertices via Prüfer codes.
    outcomes = [sum(1 << (2*i+x) for i, x in enumerate(choices))
                for choices in product((0, 1), repeat=3)]
    histogram = Counter()
    for code in product(range(6), repeat=4):
        left = set(range(6))
        edges = []
        for i, x in enumerate(code):
            y = min(left-set(code[i:]))
            edges.append((x, y))
            left.remove(y)
        edges.append(tuple(sorted(left)))
        k = sum(x//2 != y//2 for x, y in edges)
        defects = [parts(mask, edges) for mask in outcomes]
        check("forest mean", sum(defects), 24-2*k)
        histogram[k, max(defects)] += 1
    check("forest law", dict(histogram), {(4, 3): 570, (3, 3): 288, (4, 2): 6,
                                           (5, 3): 312, (5, 2): 72, (2, 3): 48})
    totals = Counter(3+sum(x*2**i for i, x in enumerate(bits))
                     for bits in product((0, 1), repeat=3))
    check("layer counts", dict(totals), {x: 1 for x in range(3, 11)})


def parity_trials():
    # A repeated guess reads the same bundle parity twice with no assignment cost.
    truth = Counter()
    for raw in range(64):
        votes = [parity((raw >> (2*i)) & 3) for i in range(3)]
        for y in (0, 1):
            hit = sum(all(votes[i] == y for i in draw)
                      for draw in product(range(3), repeat=2))
            check("parity trial", hit, votes.count(y)**2)
            truth[sum(votes) >= 2, y, hit] += 1
    check("vote histogram", dict(truth),
          {(False, 0, 9): 8, (False, 0, 4): 24, (False, 1, 0): 8, (False, 1, 1): 24,
           (True, 1, 9): 8, (True, 1, 4): 24, (True, 0, 0): 8, (True, 0, 1): 24})


def main():
    graphs()
    layers()
    parity_trials()
    parameters()
    route()
    payloads()
    affine_tests()
    private_words()
    matrix_lift()
    live_sites()
    check("planar total", groups["planar singleton"], 56)
    check("tree total", groups["forest mean"], 1296)
    check("upgrade total", groups["exact edit"], 8192)
    check("sibling total", groups["new sibling"], 8192)
    check("histogram total", groups["full histogram"], 64)
    print("60X", sum(groups.values()), "checks in", len(groups), "groups")
    print(groups["new sibling"], "upgrades,", groups["full histogram"], "adaptive laws,",
          groups["planar singleton"], "planar singletons")
    print("ordered checks", digest.hexdigest())


if __name__ == "__main__":
    main()
