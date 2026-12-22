"""Exact finite checks for the six local circuit tests in SEAM_REPORT."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, prod


def check(value, label):
    if not value:
        raise RuntimeError(label)


def grid(n, q=2):
    return tuple(product(range(q), repeat=n))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def norm6(phases):
    # In the basis 1,z with z^2=z-1.
    r = (1, 0, -1, -1, 0, 1)
    u = sum(r[i % 6] for i in phases)
    v = sum(r[(i-2) % 6] for i in phases)
    return u*u+u*v+v*v


def rank2(m, p):
    a, b, c, d = m
    if (a*d-b*c) % p:
        return 2
    return int(any(x % p for x in m))


def qualifies(lower, rank):
    # lower is the available lower bound for 16a. Use log(2s) >= 1.
    return 256*(lower+16) >= 16*rank


def valid_block(c, radix, amt, new):
    return 2*c < radix and amt+c <= new*radix


def local():
    hist = [0]*3
    pairs = grid(2)
    shifts = grid(2, 6)
    data = grid(4)
    for m in grid(4, 6):
        a0, b0, c0, d0 = m
        cuts = (m, (0, b0, c0, 0), (0, a0, d0, 0))
        r = max(rank2(cut, p) for cut in cuts for p in (2, 3))
        hist[r] += 1
        f = [dot(m, (x*u, x*v, y*u, y*v)) for x, y, u, v in data]
        for a, b in shifts:
            val = norm6([q+a*x+b*v for q, (x, y, u, v) in zip(f, data, strict=True)])
            check(val*16**r <= 256*15**r, "bias")
    check([norm6((0, 0)), norm6((1, 1)), norm6((0, 1))] == [4, 4, 3],
          "norm6 exact")
    check(hist == [1, 224, 1071], "CRT histogram")
    # Binary rank-two difference on each singleton row fiber.
    for x, y in pairs:
        s = sum((-1)**(x*u+y*v) for u, v in pairs)
        check(s == 4*int(x+y == 0), "fiber collapse")
    for r in range(1, 7):
        law = [sum(a & b for a, b in zip(x, y)) % 2
               for x in grid(r) for y in grid(r)]
        check(len(law)-2*sum(law) == 2**r, "matching")
    check(2*15**16 < 16**16, "rank constant")
    for r in range(1, 7):
        cut = 1 << r
        check(qualifies(cut, 16*(cut+16)), "boundary")
        check(not qualifies(cut, 16*(cut+16)+1), "outside")
    for s in range(1, 65):
        ell = (2*s - 1).bit_length()
        total = 0
        for i in range(s):
            r = ell << i
            lower = max(0, total-32)
            check(qualifies(lower, r), "induction")
            total += r
        check(total == ((1 << s)-1)*ell, "rank sum")
    return hist


def borders():
    count = 0
    for p in (2, 3):
        for w in grid(6, p):
            m = [[0]*4 for _ in range(4)]
            for (i, j), x in zip(combinations(range(4), 2), w, strict=True):
                m[i][j] = m[j][i] = x
            cuts = []
            for row in combinations(range(4), 2):
                cuts.append(rank2([m[i][j] for i in row for j in range(4)
                                   if j not in row], p))
            if max(cuts) == 1:
                for i, j in combinations(range(4), 2):
                    if m[i][j]:
                        a, b = sorted(set(range(4))-{i, j})
                        check((m[a][b]*m[i][j]-m[a][j]*m[i][b]) % p == 0,
                              "completed corner")
                        count += 1
    return count


def neighborhoods():
    cases = 0
    for mask in range(1, 1 << 10):
        pts = [i for i in range(10) if mask >> i & 1]
        gaps = {}
        for x in pts:
            for t in range(3):
                if not any(t < abs(x-y) <= 3*t+1 for y in pts):
                    gaps[x] = t
                    break
        if len(gaps) != len(pts):
            continue
        selected = []
        hit = set()
        for x in sorted(pts, key=gaps.get, reverse=True):
            if x in hit:
                continue
            ball = {y for y in pts if abs(x-y) <= gaps[x]}
            check(hit.isdisjoint(ball), "packing")
            check(all(abs(x-y) > 3*max(gaps[x], gaps[y])+1 for y in selected),
                  "isolated")
            selected.append(x)
            hit.update(ball)
        check(hit == set(pts), "cover")
        cases += 1
    # An isolated term and a nonisolated pair, with possible cancellation.
    for a, b, c in grid(3, 5):
        terms = [(a*(-1)**x, b*(-1)**(y*z), -c)
                 for x, y, z in grid(3)]
        energy = sum(sum(v)**2 for v in terms)
        other = sum((v+w)**2 for u, v, w in terms)
        check(energy == 8*a*a+other, "nonisolated square")
    X = grid(6)
    walsh = [sum((-1)**(dot(t, x)+dot(x[:3], x[3:])) for x in X) for t in X]
    check(set(map(abs, walsh)) == {8}, "tie support")
    check(sum(v != 0 and (t[2] or t[5]) for t, v in zip(X, walsh)) == 48,
          "private count")
    return cases


def times(a, b, modulus):
    x = 0
    while b:
        if b & 1:
            x ^= a
        b >>= 1
        a <<= 1
        if a >= 1 << (modulus.bit_length()-1):
            a ^= modulus
    return x


def parity_sum(terms):
    x = 0
    for t in terms:
        x ^= t
    return x


def tensors():
    # Descent of the ternary star with two-bit parties.
    mul = lambda a, b: times(a, b, 7)
    cube = (1, 2, 3)
    X = grid(2)
    outer = [[cube[dot(x, y) % 3] for y in X] for x in X]
    inv = [[3, 2], [2, 2]]
    mat = [[mul(inv[u][a], inv[v][b]) for a, b in X] for u, v in X]
    diag = 0
    for i, j, k, l in grid(4, 4):
        val = parity_sum(mul(mul(outer[i][a], mul(outer[i][b], outer[i][c])),
                             mul(mat[a][j], mul(mat[b][k], mat[c][l])))
                         for a, b, c in grid(3, 4))
        check(val == int(i == j == k == l), "star")
        diag += val
    # Fifth roots in the degree-four quotient and projection to bits.
    mul5 = lambda a, b: times(a, b, 31)
    z = [1]
    for _ in range(5):
        z.append(mul5(2, z[-1]))
    check(z[-1] == 1 and len(set(z[:-1])) == 5, "fifth root")
    mod5_hits = 0
    for t in grid(6):
        for r in range(5):
            value = 0
            for j in range(5):
                term = z[(-r*j) % 5]
                for bit in t:
                    term = mul5(term, 1 ^ (bit*(1 ^ z[j])))
                value ^= term
            check(value == int(sum(t) % 5 == r), "mod five")
            mod5_hits += value
    check(mod5_hits == 64, "mod five partition")
    for x, y, v, w in grid(4, 4):
        q = (x+1) & (y+1) & (v+1) & (w+1) & 3
        check((-1)**q.bit_count() == prod(1-2*prod(X[(a+1) % 4][i]
              for a in (x, y, v, w)) for i in range(2)), "permutation")
    return diag, z


def kernel(p, t):
    m = isqrt(4*p) | 1
    if m*m < 4*p:
        m += 2
    d = (m-1)//2
    return F(sum(comb(m, 2*r+1)*(-t)**r*(p-t)**(d-r)
                 for r in range(d+1)), m*p**d)


def filters():
    peak = 0
    for p in range(1, 65):
        check(kernel(p, 0) == 1, "origin")
        for t in range(1, p+1):
            val = 16*t*t*kernel(p, t)**4
            check(val <= 1, "suppression")
            if val > peak:
                peak = val
    check(peak == F(50176, 50625), "suppression peak")
    count = 0
    for t in product(range(3), range(5), range(9)):
        mass = prod(kernel(p, a)**4 for p, a in zip((2, 4, 8), t))
        check(16*sum(t)**2*mass <= 1, "product")
        count += 1
    return count


def walk(k, mask):
    w = sum(a*a for a in k)
    m = isqrt(64*w-1)+1
    mass = [4*w]
    edges = []
    tips = []
    potential = [1]
    for j, a in enumerate(k):
        last = 0
        for i in range(1, a+1):
            v = len(mass)
            edges.append((last, v, a))
            last = v
            mass.append(2*a)
            potential.append(F(a-i, a) if mask >> j & 1 else 1)
        tips.append(last)
    kill = {v for j, v in enumerate(tips) if mask >> j & 1}
    rows = [{i: F(1)} for i in range(len(mass))]
    for a, b, c in edges:
        for x, y in ((a, b), (b, a)):
            p = F(c, mass[x])
            rows[x][x] -= p
            if y not in kill:
                rows[x][y] = p
    for x in kill:
        rows[x] = {}
    check(sum(mass) == 6*w, "stationary")
    def step(f):
        return [sum(v*f[j] for j, v in row.items()) for row in rows]
    residual = [x-y for x, y in zip(potential, step(potential))]
    check(residual == [F(len(kill), 4*w)]+[0]*(len(mass)-1), "green")
    e = [1]+[0]*(len(mass)-1)
    old, cur = e, step(e)
    value = m
    for i in range(1, m):
        value += 2*(m-i)*cur[0]
        old, cur = cur, [2*a-b for a, b in zip(step(cur), old)]
    # Compare the polynomial identity (I-D) F_m = (I-T_m) / m^2 at root
    # through the Green column in the marked case.
    if kill:
        check(value*len(kill) == sum(mu*(a-b)*v for mu, a, b, v in
              zip(mass, e, cur, potential)), "Chebyshev")
    return F(value, m*m)


def walks():
    cases = 0
    for k in ((1,), (1, 2), (2, 3), (1, 2, 3), (1, 1, 1, 1)):
        b = walk(k, 0)
        check(2 <= 3*b <= 3, "root mass")
        ratios = []
        for mask in range(1 << len(k)):
            f = walk(k, mask)*F(b.denominator, b.numerator)
            check(0 <= f <= 1, "positive")
            check(16*mask.bit_count()*f <= 3, "marked")
            ratios.append(f*f)
        for symbols in product((-1, 0, 1), repeat=len(k)):
            if not any(symbols):
                continue
            first = next(x for x in symbols if x)
            mask = 0
            value = 0
            for j, x in enumerate(symbols):
                value += x*ratios[mask]
                mask |= x*x << j
            check(8*first*value >= 7, "walk margin")
            cases += 1
    return cases


def blocks(d):
    pos = 0
    c = 0
    numerator = 0
    out = []
    while pos < len(d):
        width = max(1, (2*c).bit_length())
        start = pos
        amt = 0
        uses = 0
        for i in range(width):
            count = d[pos] if pos < len(d) else 0
            uses += count
            amt += (1+count) << i
            numerator += (1+count) << pos
            pos += 1
        new = (numerator+(1 << pos)-1) >> pos
        radix = 1 << width
        check(valid_block(c, radix, amt, new), "range")
        out.append((start, pos, radix, new, c, uses))
        c = new
    return out[::-1]


def decide(parts, digits):
    rep = prefix = 0
    winner = None
    for (l, end, base, prev, cap, uses), digit in zip(parts, digits, strict=True):
        test = base*rep+digit
        prefix = base*prefix+digit
        rep = digit % base
        if rep > cap:
            rep = rep-base if rep >= base-cap else 0
        if winner is None:
            if abs(test) > cap:
                winner = int(test >= 0)
            else:
                check(rep == prefix, "tentative")
        else:
            check(abs(prefix) > cap, "escape magnitude")
            check(int(prefix > 0) == winner, "escape sign")
    return int(rep >= 0) if winner is None else winner


def carries():
    trials = tight = 0
    for cap in range(5):
        base = 2*cap+1
        high = base*(cap+1)-cap
        check(valid_block(cap, base, high, cap+1), "budget equality")
        check(not valid_block(cap, base, high+1, cap+1), "budget overflow")
        check(not valid_block(cap, base-1, 0, cap+1), "residue ambiguity")
    for d in grid(4, 3):
        parts = blocks(d)
        for row in product(*(range(-a-1, a+2) for a in d)):
            digits = [sum(x << i for i, x in enumerate(row[l:end]))
                      for l, end, *_ in parts]
            value = sum(x << i for i, x in enumerate(row))
            check(decide(parts, digits) == int(value >= 0), "binary comparison")
            tight += int(value == 0)
            trials += 1
    # Large isolated columns, zero gaps and constant tails.
    count = 0
    for e in range(12):
        for gap in (0, 1, 8, 37, 512):
            d = (1 << e,)+(0,)*gap+(1, 2, 3, 1, 0, 5)
            parts = blocks(d)
            v = [0]+[item[-1] for item in parts]+[0]
            check(sum((a+b)**2 for a, b in zip(v, v[1:]))
                  <= 4*dot(v, v), "adjacency")
            check(dot(v, v) <= 16*sum(a*a*(a+1).bit_length() for a in d),
                  "column charge")
            for signs in ((1, -1), (-1, 1), (-1, -1), (1, 1)):
                row = [signs[i % 2]*(1+a) for i, a in enumerate(d)]
                digits = [sum(x << i for i, x in enumerate(row[l:end]))
                          for l, end, *_ in parts]
                check(decide(parts, digits) == int(sum(x << i for i, x in
                      enumerate(row)) >= 0), "gap comparison")
                count += 1
    return trials, tight, count


def allocations():
    # Verify the charge estimate for distinct visits by a walk on paths.
    k = (1, 2, 4)
    graph = {0: []}
    target = {}
    for j, size in enumerate(k):
        v = 0
        for _ in range(size):
            u = len(graph)
            graph[v].append(u)
            graph[u] = [v]
            v = u
        target[v] = 1 << j
    states = {(0, 0)}
    found = {}
    for length in range(15):
        for v, mask in states:
            used = sum(a for i, a in enumerate(k) if mask >> i & 1)
            check(used <= length, "tip budget")
            if v == 0:
                found.setdefault(mask, length)
                check(found[mask] == 2*used, "tip minimum")
        states = {(u, mask | target.get(u, 0))
                  for v, mask in states for u in graph[v]+[v]}
    check(len(found) == 8, "all tip sets")
    return tuple(found[i] for i in range(8))


def data_checks():
    good, tests, edits = {}, {}, {}
    def add(name, example, damaged, predicate):
        good[name] = example
        tests[name] = lambda row: predicate(row[name])
        edits[name] = damaged
    add("sixth root", (0, 2, 4), (0, 2, 5), lambda x: norm6(x) == 0)
    add("bias", (15, 16), (16, 16), lambda x: 2*x[0]**16 <= x[1]**16)
    add("mixed minor", (1, 2, 1, 1), (1, 2, 1, 2),
        lambda x: rank2(x, 3) == 2)
    add("affine fiber", (0, 0), (0, 1),
        lambda x: sum((-1)**dot(x, y) for y in grid(2)) == 4)
    add("border", (2, 1, 1, 2), (2, 1, 1, 1),
        lambda x: rank2(x, 3) == 1)
    add("half rank", (0, 256), (0, 257), lambda x: qualifies(*x))
    add("radix collision", (2, 5, 6, 2), (2, 4, 6, 2), lambda x: valid_block(*x))
    add("budget", (2, 5, 8, 2), (2, 5, 9, 2), lambda x: valid_block(*x))
    add("rank sum", (2, 4, 8), (2, 4, 9), lambda x: sum(x) == 14)
    add("packing", (0, 3, 10), (0, 3, 9),
        lambda x: x[2]-x[0] > 3*x[1])
    add("nonisolated square", (2, -2, 0), (2, -2, 1),
        lambda x: (x[0]+x[1])**2 == x[2])
    add("Walsh", (1, 1, 1, -1), (1, 1, 1, 0),
        lambda x: all(abs(dot(x, [(-1)**dot(t, y) for y in grid(2)])) == 2
                      for t in grid(2)))
    add("inverse", (3, 2), (3, 3),
        lambda x: x[0] ^ times(2, x[1], 7) == 0)
    add("fifth", (8, 15), (8, 14),
        lambda x: times(x[0], 2, 31) == x[1])
    add("winner", (0, 1, -1), (0, 0, -1),
        lambda x: next(v for v in x if v) == 1)
    add("kernel", (4, 1), (4, 2), lambda x: kernel(*x) == F(1, 5))
    add("product", (1, 1, 2), (1, 1, 5),
        lambda x: 4*x[0]*x[1] >= x[2])
    add("Green", (14, 56), (14, 55), lambda x: x[1] == 4*x[0])
    add("stationary", (56, 28), (56, 29), lambda x: x[0] == 2*x[1])
    add("Chebyshev", (2, 1, 2), (2, 1, 3),
        lambda x: walk((x[0],), x[1]) == walk((x[2],), 1))
    add("tips", (1, 2, 4, 14), (1, 2, 4, 13),
        lambda x: 2*sum(x[:-1]) <= x[-1])
    add("radix", (2, 5), (2, 4), lambda x: 2*x[0] < x[1])
    add("carry", (1, -3, -7), (1, -4, -7),
        lambda x: decide([(0, 1, 5, 2, 2, 1)]*3, x) == 1)
    add("adjacent", (5, 3, 8), (5, 3, 7), lambda x: x[0]+x[1] <= x[2])
    add("column", (0, 0, 3), (0, 0, 4),
        lambda x: sum(t[-1] for t in blocks(x)) == 3)
    return good, tests, {k: (k, {**good, k: v}) for k, v in edits.items()}


def main():
    print("bias ranks and borders", local(), borders())
    print("isolated covers and tensor checks", neighborhoods(), tensors())
    print("products, tip lengths, margins", filters(), allocations(), walks())
    print("signed columns, ties, gap cases", carries())
    good, tests, edits = data_checks()
    for name, test in tests.items():
        check(test(good) is True, name)
    for name, sample in edits.values():
        check([k for k, test in tests.items() if test(sample) is False] == [name],
              name)
    print("targeted checks", len(edits))


if __name__ == "__main__":
    main()
