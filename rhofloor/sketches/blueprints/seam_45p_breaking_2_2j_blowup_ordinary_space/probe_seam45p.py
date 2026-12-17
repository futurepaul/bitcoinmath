"""Exact finite checks for 45P. Reference tables and snapshots are test fixtures."""
from functools import cache
from itertools import combinations, product
from math import comb, isqrt
from random import Random


def check(condition, context):
    if not condition:
        raise AssertionError(context)


def ceildiv(x, y):
    return (x + y - 1) // y


def clog(x):
    check(x > 0, "log domain")
    return (x - 1).bit_length()


def bits(x):
    while x:
        t = x & -x
        yield t.bit_length() - 1
        x ^= t


def submasks(x):
    y = x
    while True:
        yield y
        if y == 0:
            return
        y = (y - 1) & x


rng = Random(45037)


# A set of word positions is a bit mask. Half-open intervals have boundary
# indices in the word's gap set. The endpoints in a table key are ordered.
def intervals(x):
    endpoints = tuple(bits(x ^ (x << 1)))
    return tuple(zip(endpoints[::2], endpoints[1::2]))


def order(x):
    runs = intervals(x)
    k = x.bit_count() // 2
    check(x.bit_count() == 2 * k + 1 and 1 <= len(runs) <= 4, "arc domain")
    runs = sorted((tuple(range(a, b)) for a, b in runs), key=lambda r: (-len(r), r))
    if len(runs[0]) > k + 1:
        long, *rest = runs
        if len(rest) < 3:
            runs = [long[:k + 1], long[k + 1:]] + rest
        else:
            u, v, w = rest
            a = k + 1 - len(u)
            check(0 < a < len(long), "split")
            runs = [long[:a], u, v, long[a:], w]
            check(max(len(runs[i - 1]) + len(runs[i]) for i in range(5)) <= k + 1,
                  "adjacent lengths")
    return sum(runs, ())


def pivots(x):
    seq = order(x)
    k = len(seq) // 2
    check(k >= 1 and sum(1 << i for i in seq) == x, "arc permutation")
    seq = seq * 2
    for i in range(2 * k + 1):
        p = 1 << seq[i]
        a = sum(1 << t for t in seq[i + 1:i + 1 + k])
        b = x ^ p ^ a
        check(max(len(intervals(a)), len(intervals(b))) <= 4, "four runs")
        yield p, a, b


def check_arcs():
    total = special = 0
    for n in range(3, 34, 2):
        for count in range(1, min(n, 4) + 1):
            for cut in combinations(range(1, n), count - 1):
                sizes = [b - a for a, b in zip((0,) + cut, cut + (n,))]
                x = 0
                for size in sizes:
                    x = (x << (size + 1)) | ((1 << size) - 1)
                terms = list(pivots(x))
                left = [a for _, a, _ in terms]
                check(len(set(left)) == n and set(left) == {b for _, _, b in terms},
                      "paired arcs")
                special += int(count == 4 and max(sizes) > n // 2 + 1)
                total += 1
    check(special > 0, "no large interval")
    return total, special


# 3 by 3 binary matrices in lexicographic row-major bit order.
I = 273


def mm(a, b):
    return sum(((((a >> (3 * i)) & 7) & sum(((b >> (3 * h + j)) & 1) << h
                                            for h in range(3))).bit_count() & 1)
               << (3 * i + j) for i in range(3) for j in range(3))


def bit_gate(g, a, b):
    return (g >> (a + 2 * b)) & 1


# A tree is a pin index or (truth table, left, right).
def direct(tree, v):
    if isinstance(tree, int):
        return (v >> tree) & 1
    g, a, b = tree
    return bit_gate(g, direct(a, v), direct(b, v))


def word(tree, v, a=0, b=1, flip=0):
    e = 1 << (3 * a + b)
    if isinstance(tree, int):
        return [I ^ (e * (flip ^ direct(tree, v)))]
    g, left, right = tree
    c = (g & 1) ^ flip
    u = (g ^ (g >> 1)) & 1
    t = (g ^ (g >> 2)) & 1
    if g.bit_count() & 1:
        h = 3 - a - b
        p = word(left, v, a, h, t)
        q = word(right, v, h, b, u)
        out = (p + q) * 2
        c ^= u & t
    else:
        out = (word(left, v, a, b) if u else []) + (word(right, v, a, b) if t else [])
        out = out or [I]
    if c:
        out[0] = mm(I ^ e, out[0])
    return out


def check_words():
    count = 0
    for g in range(16):
        for h in range(16):
            tree = (g, (h, 0, 1), (15 - h, 2, 3))
            for v in range(16):
                out = I
                seq = word(tree, v)
                check(len(seq) <= 4 ** 2, "word length")
                for m in seq:
                    out = mm(out, m)
                check(out == (I ^ 2 * direct(tree, v)), "shear value")
                count += 1
    return count


@cache
def wiring(p, a, b):
    def ends(x):
        return tuple(z for pair in intervals(x) for z in pair)
    labels = tuple(sorted(set(ends(p) + ends(a) + ends(b))))
    loc = [tuple(labels.index(v) for v in ends(x)) for x in (p, a, b, p | a | b)]
    return [tuple(sum(states[j] * 3 ** i for i, j in enumerate(reversed(row)))
                  for row in loc)
            for states in product(range(3), repeat=len(labels))]


def glue(p, a, b, matrix, left, right):
    dst = 0
    for i, j, k, q in wiring(p, a, b):
        dst ^= ((matrix >> i) & (left >> j) & (right >> k) & 1) << q
    return dst


def true_joint(x, seq):
    out = 1
    for a, b in intervals(x):
        m = I
        for v in seq[a:b]:
            m = mm(m, v)
        out = sum(m << (9 * pos) for pos in bits(out))
    return out


def check_glue():
    count = 0
    for x in (7, 127, 0b1011011011, 0b111111111111010101):
        check(x.bit_count() % 2 == 1, "joint size")
        seq = [rng.getrandbits(9) for _ in range(x.bit_length())]
        arcs = list(pivots(x))
        true = {a: true_joint(a, seq) for _, a, _ in arcs}
        for _ in range(4):
            y = {a: rng.getrandbits(9 ** len(intervals(a))) for a in true}
            val = 0
            for p, a, b in arcs:
                m = seq[p.bit_length() - 1]
                val ^= glue(p, a, b, m, y[a], y[b])
                val ^= glue(p, a, b, m, y[a] ^ true[a], y[b] ^ true[b])
            check(val == true_joint(x, seq), "dirty joint pivot")
            count += 1
    return count


def levels(d):
    families = [set() for _ in range(d + 1)]
    families[d].add((1 << ((1 << d) - 1)) - 1)
    for j in range(d, 1, -1):
        for x in families[j]:
            families[j - 1].update(a for _, a, _ in pivots(x))
    return families


# Ragavan one-sided identity. Tables use constant, singletons and pairs.
def stages(r):
    check(r >= 1, "positive arity")
    out = []
    while r:
        out.append(r)
        r -= max(1, r // 8)
    check(len(out) <= 8 * clog(out[0] + 1) + 7, "round cap")
    return out


def dictionary(r):
    return [0] + [1 << i for i in range(r)] + [(1 << i) | (1 << j)
                                               for i, j in combinations(range(r), 2)]


def shift(r, x):
    check(0 <= x < 1 << r, "argument width")
    return sum(int(x & m == m) << i for i, m in enumerate(dictionary(r)))


def anf(table, r):
    v = list(table)
    check(len(v) == 1 << r, "ANF domain")
    for i in range(r):
        for x in range(1 << r):
            if (x >> i) & 1:
                v[x] ^= v[x ^ (1 << i)]
    return v


def small_read(coeff, t, table, r):
    check(1 <= t < 8 and t <= r, "small-step domain")
    check(0 <= table < 1 << len(dictionary(r)), "mask width")
    check(all(not v or x.bit_count() <= t for x, v in enumerate(coeff)), "degree cap")
    output = 0
    for s, v in enumerate(coeff):
        if v:
            mon = (table & 1) if s.bit_count() < t else 1
            for i in bits(s):
                mon &= (table >> (1 + i)) & 1
            output ^= mon
    return output


def quadratic(v, w, r):
    # Zero constant here, linear terms use the first copy.
    return sum((((v >> min(bits(m))) & (w >> max(bits(m)))) & 1) << i
               for i, m in enumerate(dictionary(r)) if m.bit_count() == 2)


def binary_product(v, z):
    out = 0
    for a in bits(z):
        out ^= v << a
    return out


def seed_checks():
    pairs = 0
    for h in range(2, 9):
        m = 7 * h
        for v in range(1, 1 << h):
            for z in range(1, 1 << (h - 1)):
                poly = binary_product(v, z)
                rows = [poly << i for i in range(m)]
                check(0 < poly.bit_length() <= 2 * h - 2, "product degree")
                check(len({x.bit_length() for x in rows}) == m and
                      rows[-1].bit_length() <= m + 2 * h, "independent seed rows")
                pairs += 1
    return pairs


def lower16():
    # All 2^16 inputs in parallel as bits. h=2 and every centre has size 1 or 2.
    n, h = 16, 2
    check(n >= 8 * h and h == n // 8, "one-sided domain")
    ones = (1 << (1 << n)) - 1
    variables = [ones // ((1 << (1 << i)) + 1) << (1 << i) for i in range(n)]
    cols = {m: i for i, m in enumerate(dictionary(n))}
    count = 0
    # Every centre of size two has m=14. Find one common seed for this size.
    m = n - h
    for seed in range(1 << (m + 2 * h)):
        weights = [sum(((seed >> i) & v).bit_count() & 1 for i in range(m))
                   for v in range(1, 1 << h)]
        if min(weights) >= h and max(weights) <= m - h:
            break
    else:
        raise AssertionError("no distance seed")
    for mask in (0, (1 << len(cols)) - 1, *(rng.getrandbits(len(cols)) for _ in range(5))):
        check(mask.bit_length() <= len(cols), "quadratic table width")

        def cell(q, p):
            i = cols[(1 << q) | (1 << p)]
            return (variables[q] & variables[p]) ^ (ones * ((mask >> i) & 1))

        def centre(c):
            other = [q for q in range(n) if q not in c]
            check(1 <= len(c) <= h and len(other) >= 7 * h, "centre size")
            val = 0
            # For two columns z' is a single bit. A row selects column 0 or 1.
            for v in range(1, 1 << h):
                rows = [int(len(c) == 2 and (((seed >> i) & v).bit_count() & 1))
                        for i in range(len(other))]
                for z in range(1, 1 << len(c)):
                    check(sum((z >> a) & 1 for a in rows) >= h, "matrix distance")
                term = ones
                for q, a in zip(other, rows):
                    term &= cell(q, c[a])
                val ^= term
            return val

        value = centre([0])
        for p in range(1, n):
            value ^= centre([0]) ^ centre([0, p])
        residual = value ^ (1 << ((1 << n) - 1))
        coeff = anf([(residual >> i) & 1 for i in range(1 << n)], n)
        check(all(not v or x.bit_count() <= n - h for x, v in enumerate(coeff)),
              "high coefficients remain")
        count += 1 << n
    return count

class Batch:
    """Test fixture. Two raw targets, two argument masks, one global workspace."""
    def __init__(self, mode):
        self.mode = mode
        self.j = 1 if mode == "matrix" else 2
        self.r = r = 1 << self.j
        self.m = 2
        self.d = 2 * self.j + 1
        self.L = stages(r)
        self.N = len(dictionary(r))
        self.K = 2 * (4 * self.d - 4) if mode == "matrix" else 16 * len(self.L)
        self.raw = [rng.getrandbits(self.m) for _ in range(2)]
        self.pin = [rng.getrandbits(r * self.m) for _ in range(2)]
        self.work = {}
        if mode == "matrix":
            self.fam = levels(self.d)
            for e in range(1, self.d):
                check(len(self.fam[e]) <= (1 << self.d) ** 7, "endpoint capacity")
                for x in self.fam[e]:
                    for i in range(self.m):
                        self.work[i, x] = rng.getrandbits(9 ** len(intervals(x)))
        else:
            for e in range(len(self.L)):
                for i in range(self.m):
                    self.work[i, e] = rng.getrandbits(self.N)
        # A reference layered circuit with 3, 2, 1 gates at the three group tops.
        # Each top is a complete height-j tree with fresh internal vertices.
        self.groups = [1, 1, 2, 3]
        self.width = [2, 1, 2, 1]
        self.edges = [[], [], [0, 1], [0, 2]]
        self.jobs, self.answers = [], []
        self.calls = 0
        for a, sources in enumerate(self.edges):
            check(all(self.groups[b] < self.groups[a] for b in sources), "rank order")
            tasks = []
            answer = 0
            for i in range(self.width[a]):
                tree = (rng.randrange(16), 0, 1)
                if r == 4:
                    tree = (rng.randrange(16), tree, (rng.randrange(16), 2, 3))
                ports = [(sources[p % len(sources)], i % self.width[sources[p % len(sources)]])
                         if sources else (None, rng.randrange(2)) for p in range(r)]
                check(1 <= len(ports) <= 2 ** self.j and i < self.m, "per-site cap")
                true = sum((u if b is None else (self.answers[b] >> u) & 1) << p
                           for p, (b, u) in enumerate(ports))
                answer ^= direct(tree, true) << i
                tasks.append((tree, ports))
            self.answers.append(answer)
            self.jobs.append(tasks)

    def snapshot(self):
        return tuple(self.raw), tuple(self.pin), self.work.copy()

    def gather(self, a, dst, which):
        def feed(b):
            for i, (_, ports) in enumerate(self.jobs[a]):
                for p, (source, u) in enumerate(ports):
                    if b == source:
                        val = u if b is None else (self.raw[1 - dst] >> u) & 1
                        self.pin[which] ^= val << (i * self.r + p)
        feed(None)
        for b in self.edges[a]:
            feed(b)
            self.visit(b, 1 - dst)
            feed(b)
            self.visit(b, 1 - dst)

    def readpin(self, which, i):
        return (self.pin[which] >> (self.r * i)) & ((1 << self.r) - 1)

    def matrix(self, a, dst):
        def local(e, zero):
            for i, (tree, _) in enumerate(self.jobs[a]):
                inp = 0 if zero else self.readpin(0, i)
                seq = word(tree, inp)
                check(len(seq) <= 4 ** self.j, "matrix cap")
                seq += [I] * ((1 << self.d) - 1 - len(seq))
                for x in self.fam[e]:
                    if e == 1:
                        result = seq[x.bit_length() - 1]
                    else:
                        result = 0
                        for p, u, v in pivots(x):
                            result ^= glue(p, u, v, seq[p.bit_length() - 1],
                                           self.work[i, u], self.work[i, v])
                    if e == self.d:
                        self.raw[dst] ^= ((result >> 1) & 1) << i
                    else:
                        self.work[i, x] ^= result
        for top in (self.d, self.d - 1):
            for e in (*range(top, 0, -1), *range(2, top + 1)):
                local(e, True)
                local(e, False)
                self.gather(a, dst, 0)
                local(e, False)

    def translate(self, a, dst, level):
        def add():
            for i in range(self.width[a]):
                self.work[i, level] ^= quadratic(self.readpin(0, i), self.readpin(1, i), self.r)
        add()
        self.gather(a, dst, 0)
        for i in range(self.width[a]):
            self.work[i, level] ^= self.readpin(0, i) << 1
        add()
        self.gather(a, dst, 1)
        add()
        self.gather(a, dst, 0)
        for i in range(self.width[a]):
            self.work[i, level] ^= 1 ^ (self.readpin(0, i) << 1)
        add()
        self.gather(a, dst, 1)

    def polynomial(self, a, dst):
        r = self.r

        def residual(i, level):
            tree, _ = self.jobs[a][i]
            values = [direct(tree, x) for x in range(1 << r)]
            for e in range(level):
                c = anf(values, r)
                for x in range(1 << r):
                    values[x] ^= small_read(c, self.L[e], self.work[i, e] ^ shift(r, x), r)
            return anf(values, r)
        for e, t in enumerate(self.L):
            self.translate(a, dst, e)
            for i in range(self.width[a]):
                self.raw[dst] ^= small_read(residual(i, e), t, self.work[i, e], r) << i
            self.translate(a, dst, e)
        for i in range(self.width[a]):
            last = residual(i, len(self.L))
            check(not any(last[1:]), "nonconstant tail")
            self.raw[dst] ^= last[0] << i

    def visit(self, a, dst):
        before = self.snapshot()
        self.calls += 1
        if not self.edges[a]:
            self.raw[dst] ^= self.answers[a]
        elif self.mode == "matrix":
            self.matrix(a, dst)
        else:
            self.polynomial(a, dst)
        after = self.snapshot()
        expected = list(before[0])
        expected[dst] ^= self.answers[a]
        check(after == (tuple(expected), *before[1:]), "restoration or padding")

    def run(self):
        before = self.snapshot()
        for _ in range(2):
            self.visit(3, 0)
        check(self.snapshot() == before, "inverse")
        check(self.calls == 2 * (1 + self.K * (2 + 2 * self.K)), "phase count")
        return self.calls


def obstruction():
    # Enumerate all dense quadratic two-bit shifts on three bits. Verify the
    # 4-versus-4 relation on each cube and the last-step degree bound.
    samples = 0
    good = 0
    cols = dictionary(3)
    for code in range(1 << (2 * len(cols))):
        q = [0] * 8
        for x in range(8):
            for i, m in enumerate(cols):
                if x & m == m:
                    q[x] ^= (code >> (2 * i)) & 3
        check(q[0] ^ q[1] ^ q[2] ^ q[3] == q[4] ^ q[5] ^ q[6] ^ q[7],
              "parity split")
        for z in range(4):
            # Arbitrary nonlinear function on the mask. Telescope its increments.
            total = 0
            for half in (range(4), range(4, 8)):
                state = z
                for x in half:
                    total ^= int(state == 3) ^ int((state ^ q[x]) == 3)
                    state ^= q[x]
            check(total == 0, "telescoping")
        samples += 1
        for h in (0b1000, 0b0110):
            rows = [anf([(h >> (z ^ v)) & 1 for v in q], 3) for z in range(4)]
            if all(row[1:] == rows[0][1:] for row in rows):
                check(rows[0][7] == 0, "last-shift degree")
                good += 1
    check(good > 0, "no invariant table")
    # Three independent blocks of two bits, and a genuinely quadratic
    # dense shift. Check the degree test on all 64 inputs at each offset.
    masks = [rng.getrandbits(2) for _ in dictionary(6)]
    q = []
    for x in range(64):
        val = 0
        for m, col in zip(dictionary(6), masks):
            if x & m == m:
                val ^= col
        q.append(val)
    for z in range(4):
        for h in range(16):
            values = []
            for x in range(64):
                cols = (x & 3, x & 12, x & 48)
                states = [z, z]
                value = 0
                for subset in range(8):
                    i = subset >> 2
                    u = sum(cols[j] for j in bits(subset))
                    F = int(u == 63)
                    # G_y(u) = H(y+Q(u)) + F(u), so its degree is 6.
                    value ^= ((h >> (states[i] ^ q[u])) & 1) ^ F
                    value ^= (h >> states[i]) & 1
                    states[i] ^= q[u]
                check(states[0] == states[1], "dense path endpoints")
                values.append(value)
            check(anf(values, 6)[63] == 1, "three-block mixed term")
    # An actual nonconstant error family in the one-step lemma. Use an
    # invertible dense linear change of variables (I + all-ones in even
    # dimension), then form three pair products and all 256 readouts.
    mu = []
    for x in range(64):
        y = x ^ (63 * (x.bit_count() & 1))
        mu.append(sum(int(((y >> (2 * i)) & 3) == 3) << i for i in range(3)))

    def degree(values):
        return max((i.bit_count() for i, v in enumerate(anf(values, 6)) if v), default=0)

    check(all(degree([(q >> i) & 1 for q in mu]) == 2 for i in range(3)),
          "nonlinear shifts")
    wins = 0
    for h in range(256):
        f = [(h >> q) & 1 for q in mu]
        d = degree(f)
        t = max(degree([w ^ ((h >> (q ^ z)) & 1) for w, q in zip(f, mu)])
                for z in range(8))
        check(d <= (4 * t if t else 2), "one-step inequality")
        wins += int(0 < t < d)
    check(wins > 0, "no positive degree reductions")
    return samples, good, wins


def scalar_scores():
    # All offsets. Equal numbers of slopes and terms also test any smaller
    # term count by padding with zero functions.
    def possible(p, slopes, shifts):
        pivots = {}
        width = p * len(shifts)
        for a, z, rhs in [(a, z, 0) for a in slopes for z in range(p)] + [(0, 0, 1)]:
            row = [0] * width + [rhs]
            for i, b in enumerate(shifts):
                row[i * p + (z + b * a) % p] = 1
            for j in range(width):
                c = row[j]
                if not c:
                    continue
                if j not in pivots:
                    inv = pow(c, -1, p)
                    pivots[j] = [v * inv % p for v in row]
                    break
                row = [(u - c * v) % p for u, v in zip(row, pivots[j])]
            else:
                if row[-1]:
                    return False
        return True

    no = yes = 0
    for p in (2, 3, 5, 7):
        for t in range(1, p):
            for slopes in combinations(range(1, p), t):
                for k in (t, t + 1):
                    for shifts in combinations(range(p), k):
                        check(0 not in slopes and 1 <= t < p and 1 <= k <= p, "score domain")
                        result = possible(p, slopes, shifts)
                        check(result == (k == t + 1), "prime score threshold")
                        yes += int(result)
                        no += int(not result)
        # u=(x,1), v=(1,-y) on a Boolean cube embedded in F_p.
        ell = p.bit_length() - 1
        scores = {(x - y) % p for x in range(1 << ell) for y in range(1 << ell) if x != y}
        check(0 not in scores and 1 << ell <= comb(2 + len(scores), len(scores)),
              "rank bound")
    return no, yes


def cost(j):
    r = 1 << j
    L = len(stages(r))
    return 2 + 2 * r + L * (1 + r + comb(r, 2)), 16 * L


def parameters():
    count = 0
    for exponent in (32, 63, 97, 256, 1024, 4096, 16384):
        n = (1 << exponent) + 101
        l = clog(n + 2)
        U = n * n // l
        H = n // l
        check(1 <= H and H * l <= n and U * l <= n * n, "unbounded row")
        for a in (1, 3, 7, 11):
            b, T = n // a, n * n // (a * a * l)
            B = ceildiv(T, b)
            check(clog(T + 2) <= b <= T and T >= n, "legal time blocking")
            check((B - 1) * b < T <= B * b and b + B * clog(b + 2) <= 5 * n // a,
                  "machine budget")
        for j in range(1, l.bit_length()):
            check(1 <= j <= l.bit_length() - 1, "uniform parameter")
            J = clog(j + 2)
            s, D = n * n // (4 ** j), n * j // J
            check(1 <= D <= s and clog(s + 1) <= D, "live tree capacity")
            check(s * 4 ** j <= n * n < (s + 1) * 4 ** j, "gate floor")
            check(D * J <= n * j < (D + 1) * J, "depth floor")
            check(H >= 2 and H * l <= n < (H + 1) * l and D < s and H * D < H * s,
                  "serial pieces")
            for depth in range(1, 4):
                leaves = H ** depth
                check(leaves * s <= n ** (depth + 2) and leaves * D < leaves * s,
                      "nested capacity")
                for i in range(1, depth + 1):
                    part = H ** (depth - i)
                    check(leaves // (H ** i) == part and (H - 1) * part >= 1,
                          "nonempty earlier siblings")
            C, K = cost(j)
            M, R = ceildiv(n, C), ceildiv(D, j)
            check(1 <= M <= s and 1 <= R <= D and C <= n, "batch domain")
            check(C <= 32 * j * 4 ** j and K <= 256 * j, "single exponential")
            frame = R * (clog(K) + clog(2 + ceildiv(s, M * R)) + 3)
            check(M * C <= 2 * n and frame <= 18 * n, "linear schedule")
            count += 1
    # Bit length log s = 2^a. The test uses an actual integer size bound.
    for a in (12, 14, 16):
        l = 1 << a
        s = 1 << l
        j = a // 4
        C, K = cost(j)
        M = isqrt(ceildiv(s, C) - 1) + 1
        B = isqrt(s * l)
        check(j >= 1 and C < l and (M - 1) ** 2 * C < s <= M * M * C, "root")
        for D in (B, B * a // clog(a + 2)):
            R = ceildiv(D, j)
            check(1 <= j <= D <= s and 1 <= R <= s, "feasible depth")
            check((R - 1) * j < D <= R * j, "last group")
            check(M * C + ceildiv(s, M) + R * clog(K) <= 15 * B, "frontier scale")
    return count


def moments():
    # A small exact union bound witness, n=4, k=1, three fixed predictors.
    # Check pairwise independence and second moments directly over GF(16).
    def mul(x, y):
        v = 0
        for _ in range(4):
            v ^= x * (y & 1)
            x = (x << 1) ^ (19 if x & 8 else 0)
            y >>= 1
        return v
    candidates = [sum(((mul(a, x) ^ b) & 1) << x for x in range(16))
                  for a in range(16) for b in range(16)]
    for x, y in combinations(range(16), 2):
        hist = [0] * 4
        for f in candidates:
            hist[2 * ((f >> x) & 1) + ((f >> y) & 1)] += 1
        check(hist == [64] * 4, "independent bits")
    # Actual second moment 16, threshold 8, 3*16 < 8^2.
    predictors = [0, 0x739B, 0x1A25]
    check(len(predictors) * 16 < 8 ** 2, "finite union bound")
    sums = [[16 - 2 * (f ^ g).bit_count() for f in candidates] for g in predictors]
    for row in sums:
        check(sum(z * z for z in row) == 16 * len(candidates), "moment")
    passing = sum(max(map(abs, zs)) <= 8 for zs in zip(*sums))
    check(0 < passing < len(candidates), "selection witnesses")
    return passing


if __name__ == "__main__":
    print("interval compositions and five-chunk cases", *check_arcs())
    print("width-three words and joint identities", check_words(), check_glue())
    print("seed rank pairs and 16-pin quadratic evaluations", seed_checks(), lower16())
    print("restored calls matrix and polynomial",
          sum(Batch("matrix").run() for _ in range(8)),
          sum(Batch("polynomial").run() for _ in range(4)))
    print("dense shifts, invariant tests and strict reductions", *obstruction())
    print("prime score systems impossible and sharp", *scalar_scores())
    print("exact uniform schedules and finite passing seeds", parameters(), moments())
    print("45P exact checks passed")
