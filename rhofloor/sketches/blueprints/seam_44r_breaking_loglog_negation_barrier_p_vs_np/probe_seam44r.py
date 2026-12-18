"""Exact finite checks for Seam 44R. No test relies on Python assertions."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, isqrt


def check(condition, *why):
    if not condition:
        raise AssertionError(why)


def ceil_log(n):
    check(n > 0, "log", n)
    return (n - 1).bit_length()


def column(values):
    return sum(int(bool(x)) << i for i, x in enumerate(values))


def bit(x, i):
    return (x >> i) & 1


def inputs(n):
    return [column(bit(x, i) for x in range(1 << n)) for i in range(n)]


class DAG:
    """Integer wire IDs, truth columns and a separate gate list for freezing."""

    def __init__(self, rows, wires):
        self.mask = (1 << rows) - 1
        self.value = [0, self.mask] + list(wires)
        self.x = list(range(2, len(self.value)))
        self.base = len(self.value)
        self.gates = []
        self.nots = 0

    def gate(self, op, x, y=0):
        a, b = self.value[x], self.value[y]
        v = (a & b) if op == "&" else (a | b) if op == "|" else self.mask ^ a
        self.gates.append((op, x, y))
        self.nots += int(op == "!")
        self.value.append(v)
        return len(self.value) - 1

    def both(self, x, y):
        return self.gate("&", x, y)

    def either(self, x, y):
        return self.gate("|", x, y)

    def all(self, terms):
        r = 1
        for x in terms:
            r = self.both(r, x)
        return r

    def any(self, terms):
        r = 0
        for x in terms:
            r = self.either(r, x)
        return r

    def sort(self, xs):
        a, pairs = list(xs), []
        for j in range(1, len(a)):
            for i in range(j, 0, -1):
                u, v = a[i-1:i+1]
                pairs.append((i, u, v))
                a[i-1:i+1] = [self.either(u, v), self.both(u, v)]
        return a, pairs

    def reverse(self, pairs, bars):
        a = list(bars)
        for i, u, v in reversed(pairs):
            h, l = a[i-1:i+1]
            a[i-1:i+1] = [self.either(h, self.both(v, l)),
                          self.either(h, self.both(u, l))]
        return a

    def invert(self, xs):
        def rec(a):
            if not a:
                return []
            h = len(a) // 2
            p = self.gate("!", a[h])
            w = rec([self.either(v, self.both(u, p))
                     for u, v in zip(a[:h], a[h+1:])])
            return [self.both(p, z) for z in w] + [p] + [self.either(p, z) for z in w]

        before, old = len(self.gates), self.nots
        d = ceil_log(len(xs)+1)
        m = (1 << d) - 1
        out = rec(list(xs) + [0]*(m-len(xs)))[:len(xs)]
        check(self.nots-old == d and len(self.gates)-before == 4*m-3*d, "inverter cost")
        for x, y in zip(xs, out):
            check(self.value[x] ^ self.value[y] == self.mask, "sorted inversion")
        return out

    def choose(self, ts, gs):
        # ts includes the two constant endpoints. Guards allow raw gs.
        bars = self.invert(ts[1:-1]) + [1]
        return [self.any(self.all((ts[i], bars[i], g)) for i, g in enumerate(col))
                for col in zip(*gs)]

    def monotone(self, truth):
        terms = []
        for x in range(1 << len(self.x)):
            if bit(truth, x):
                terms.append(self.all(w for j, w in enumerate(self.x) if bit(x, j)))
        g = self.any(terms)
        check(self.value[g] == truth, "nonmonotone cut", truth)
        return g

    def check_cuts(self, outputs):
        # Re-evaluate every gate at a frozen reference, without consulting the
        # unfrozen internal wires. Compare to the true transcript independently.
        real = [self.value[x] for op, x, _ in self.gates if op == "!"]
        gt, eq = 0, self.mask
        for ref in range(1 << self.nots):
            fixed = [(ref >> j) & 1 for j in reversed(range(self.nots))]
            vals, frozen = self.value[:self.base], []
            for op, x, y in self.gates:
                if op == "!":
                    vals.append(0 if fixed[len(frozen)] else self.mask)
                    frozen.append(vals[x])
                else:
                    vals.append((vals[x] & vals[y]) if op == "&" else (vals[x] | vals[y]))

            def compare(tie):
                for w, b in reversed(list(zip(frozen, fixed))):
                    tie = (w & tie) if b else (w | tie)
                return tie

            gt, eq = 0, self.mask
            for w, b in zip(real, fixed):
                if not b:
                    gt |= eq & w
                eq &= w if b else self.mask ^ w
            check(compare(self.mask) == gt | eq, "rank cut", ref)
            for y in outputs:
                check(compare(vals[y]) == gt | (eq & self.value[y]), "output cut", ref)


def threshold(ts, k):
    return 1 if k <= 0 else 0 if k > len(ts) else ts[k-1]


def ranks(table):
    ans = []
    for x, fx in enumerate(table):
        ans.append(max((ans[x ^ (1 << j)] + int(bool(table[x ^ (1 << j)] & ~fx))
                        for j in range(x.bit_length()) if bit(x, j)), default=0))
    return ans


def rank_tests():
    seen = [0, 0, 0, 0]
    for n, q in [(3, 1), (2, 2)]:
        for f in product(range(1 << q), repeat=1 << n):
            dx = ranks(f)
            b = max(dx)+1
            seen[b] += 1
            for bound in range(b, n+2):
                j = [((x.bit_count()+1-y)//2 if q == 1 else x.bit_count())
                     for x, y in enumerate(f)]
                h = max(0, ((n+1)//2 if q == 1 else n)-bound+1)
                r = [max(y-h, d) for y, d in zip(j, dx)]
                check(max(r) < bound, "feasible", f, r)
                c = DAG(1 << n, inputs(n))
                ts = [c.monotone(column(v >= i for v in r)) for i in range(bound+1)]
                gs = []
                for i in range(bound):
                    gs.append([c.monotone(column(v > i or (v == i and bit(y, k))
                                                    for v, y in zip(r, f))) for k in range(q)])
                    lo, hi = (2*i-1, 2*i+2*h+1) if q == 1 else (i, i+h)
                    for x, v in enumerate(r):
                        check((x.bit_count() >= lo or v < i) and
                              (x.bit_count() <= hi or v > i), "rank width")
                out = c.choose(ts, gs)
                check(c.nots == ceil_log(bound), "budget")
                check([c.value[o] for o in out] == [column(bit(y, k) for y in f)
                                                      for k in range(q)], "Markov")
                c.check_cuts(out)
    check(sum(seen) == 512 and seen[3] > 0, seen)
    print("rank tables", sum(seen), "by number of required states", seen[1:])


def slices():
    cases = 0
    for n in range(1, 8):
        c = DAG(1 << n, inputs(n))
        ts, history = c.sort(c.x)
        inv = c.reverse(history, c.invert(ts))
        check(all(c.value[u] ^ c.value[v] == c.mask for u, v in zip(c.x, inv)),
              "Fischer")
        for subset in range(1, 1 << (n+1)):
            layers = [i for i in range(n+1) if bit(subset, i)]
            first = c.nots
            bars = c.invert([threshold(ts, i) for i in layers[1:]])
            aug = c.x + [g for i, g in enumerate(bars)
                         for _ in range(layers[i+1]-layers[i])]
            _, pairs = c.sort(aug)
            out = c.reverse(pairs, [int(i >= layers[-1]) for i in range(len(aug))])
            promise = column(bit(subset, x.bit_count()) for x in range(1 << n))
            check(all((c.value[u] ^ c.value[v]) & promise == promise
                      for u, v in zip(c.x, out)), "multilayer", layers)
            check(c.nots-first == ceil_log(len(layers)), "inversion budget")
            cases += 1
    for n in (8, 31, 63, 127):
        c = DAG(n+1, [column(j > i for j in range(n+1)) for i in range(n)])
        c.invert(c.x)
    print("Fischer and simultaneous layer promises", cases)


def windows():
    n = 4
    xs = range(1 << n)
    count = 0
    for truth in range(1 << (1 << n)):
        if any(bit(truth, x) and not bit(truth, x | (1 << j))
               for x in xs for j in range(n)):
            continue
        for a in range(n+1):
            for b in range(a, n+1):
                c = DAG(len(xs), inputs(n))
                memo = {}

                def peel(s):
                    if s in memo:
                        return memo[s]
                    live = [i for i in range(n) if not bit(s, i)]
                    ts, pairs = c.sort([c.x[i] for i in live])
                    top = b-s.bit_count()
                    if top == a:
                        neg = c.reverse(pairs, [int(j >= a) for j in range(len(live))])
                    else:
                        neg = [peel(s | (1 << i)) for i in live]
                    # A deliberately signed core, with full equality terms.
                    core = c.any(c.all(c.x[i] if bit(x, i) else g
                                       for i, g in zip(live, neg))
                                 for x in xs if not x & s and bit(truth, x))
                    node = c.either(threshold(ts, top+1), c.both(threshold(ts, a), core))
                    expected = column((x & ~s).bit_count() > top or
                                      ((x & ~s).bit_count() >= a and bit(truth, x & ~s))
                                      for x in xs)
                    check(c.value[node] == expected, "peeling", truth, a, b, s)
                    memo[s] = node
                    return node

                peel(0)
                check(not c.nots and len(memo) == sum(comb(n, d) for d in range(b-a+1)),
                      "window DAG")
                count += 1
    check(count == 2520, "windows")
    for w in range(9):
        for weight, val in product(range(9), range(2)):
            total = sum(weight > a+w or (weight >= a and val) for a in range(-w, 9))
            check(total == weight + val*(w+1), "window sum")
    print("monotone windows", count)



def delta(law_a, law_b, tests):
    def mean(w, law):
        return Fraction(sum(bit(w, x) for x in law), len(law))
    return max(mean(w, law_a)-mean(w, law_b) for w in tests)


def dual():
    wires = inputs(3)
    tests = wires + [0, 255]
    lo, hi = [1, 2, 4], [3, 5, 6]
    seq = [lo, hi, lo, hi]
    cost = sum(delta(p, q, tests) for p, q in zip(seq, seq[1:]))
    check(cost == Fraction(1, 3), "path cost")
    # Two outputs, one hard for size-zero tests and one wire. Every mixture
    # below is an exact average of three tests. Construct the rounded circuit.
    f = [(int(x.bit_count() <= 1), x & 1) for x in range(8)]
    c = DAG(8, wires)
    t = [[0]*3, c.x, [0]*3]
    g = [[[0]*3, [c.x[0]]*3] for _ in range(2)]

    def score(a, x):
        return Fraction(sum(bit(c.value[w], x) for w in a), len(a))

    def cut(a, v):
        cols, _ = c.sort(a)
        return threshold(cols, -((-v.numerator*len(a))//v.denominator))

    v = Fraction(0)
    ts, gs, margins = [1], [], []
    for i in range(2):
        row, terms = [], []
        for j in range(2):
            a = min(score(g[i][j], x)-score(t[i], x) for x in range(8) if f[x][j])
            b = min(score(t[i+1], x)-score(g[i][j], x) for x in range(8) if not f[x][j])
            row.append(cut(g[i][j], v+a))
            terms.append(a+b)
        gs.append(row)
        margins.append(min(terms))
        v += margins[-1]
        ts.append(c.both(ts[-1], cut(t[i+1], v)))
    out = c.choose(ts, gs)
    check(v == cost and margins[-1] < 0 and c.nots == 1, "dual optimum")
    check(all(tuple(bit(c.value[w], x) for w in out) == f[x] for x in range(8)), "rounding")
    c.check_cuts(out)

    # f=(not x0, not x1), stages each mix both labels. Between stages the
    # label-blind law is identical, although both labeled comparisons cost 1.
    tests = inputs(2) + [0, 15]
    for j in range(2):
        x, y = 1 << j, 1 << (1-j)
        check(bit(x, j) and not bit(y, j) and delta([x], [y], tests) == 1, "label")
        check(delta([0], [x], tests) == delta([y], [3], tests) == 0, "outer steps")
    check(delta([1, 2], [2, 1], tests) == 0, "common rank")
    print("dual fractional optimum", cost, "mixed-label bridge", 0)


def barrel():
    n, r = 8, 3
    # Full address and data cube, using repeating bit patterns.
    rows = 1 << (2*n+r)
    mask = (1 << rows)-1
    wires = []
    for i in range(2*n+r):
        block = 1 << i
        wires.append((mask // ((1 << (2*block))-1)) * (((1 << block)-1) << block))
    c = DAG(rows, wires)
    x, y, a = c.x[:n], c.x[n:2*n], c.x[2*n:]
    ts, pairs = c.sort(a)
    bars = c.reverse(pairs, c.invert(ts))
    before = len(c.gates)
    for j in range(r):
        y = [c.either(c.both(bars[j], y[i]), c.both(a[j], y[(i+(1 << j)) % n]))
             for i in range(n)]
    out = c.both(x[0], y[0])
    for u, v in zip(x[1:], y[1:]):
        out = c.either(out, c.both(u, v))
    check(len(c.gates)-before == 3*n*r+2*n-1 and c.nots == 2, "shifter cost")
    small = (1 << (1 << (2*n))) - 1
    for h in range(n):
        goal = 0
        for i in range(n):
            goal |= wires[i] & wires[n+(i+h) % n]
        check((c.value[out] >> (h*(1 << (2*n)))) & small == goal & small, "shift", h)
    print("addressed matching assignments", rows)


def span(cols, target, x):
    reach = {0}
    for i, v in enumerate(cols):
        if bit(x, i):
            reach |= {a ^ v for a in reach}
    return int(target in reach)


def sensor():
    # Small Toeplitz instance from 38G. Enumerate every one-gate test.
    cols = [1, 2, 5, 11, 6, 12]
    seed = [None]*9
    for j, v in enumerate(cols):
        for i in range(4):
            p = 5+i-j
            check(seed[p] in (None, bit(v, i)), "Toeplitz")
            seed[p] = bit(v, i)
    check(all(v is not None for v in seed), "seed")
    vals = [span(cols, 7, x) for x in range(64)]
    pos = [x for x in range(64) if vals[x] and x.bit_count() == 2]
    neg = [column((v & u).bit_count() % 2 == 0 for v in cols)
           for u in range(16) if (u & 7).bit_count() % 2]
    tests = [0, (1 << 64)-1] + inputs(6)
    pairs = list(combinations_with_replacement(tests, 2))
    tests += [a & b for a, b in pairs] + [a | b for a, b in pairs]
    eta = delta(pos, neg, tests)
    check(all(not vals[x] for x in neg) and eta == Fraction(1, 3), "directed", eta)
    # Smaller code for exhaustive variation of seed, target and invalid pairs.
    def decode(x):
        pairs = [(x >> (3+2*i)) & 3 for i in range(7)]
        if 3 in pairs:
            return 1
        if 0 in pairs:
            return 0
        s = [int(z == 2) for z in pairs]
        vs = [s[2-j]+2*s[3-j] for j in range(3)]
        return span(vs, s[5]+2*s[6], x & 7)

    table = [decode(x) for x in range(1 << 17)]
    check(max(ranks(table)) == 0 and set(table) == {0, 1}, "paired code")
    print("Toeplitz laws", len(pos), len(neg), "one-gate gap", eta, "paired inputs", len(table))


def template(q, b, k, t, j):
    l = b if q > 1 else 2*b
    if t >= l*k or t//l != j:
        return 0
    return (1 << ((t % l) % q)) if q > 1 else int(t % 2 == 0)


def instance(q, b, k, m, kept=None):
    l = b if q > 1 else 2*b
    length, data = k*l, 1 << (m*k)
    winners = [next((i for i in range(k) if ((x >> (m*i)) & ((1 << m)-1)).bit_count()
                     > m//2), k) for x in range(data)]
    f = [[template(q, b, k, t, j) if kept is None or t//l == kept else 0
          for j in winners] for t in range(length+1)]
    # Dynamic program on data cube times clock chain. Each full-cube path
    # projects to this poset, and each path here lifts by clock prefixes.
    dx = []
    for t, row in enumerate(f):
        cur = []
        for x, y in enumerate(row):
            v = dx[x]+int(bool(f[t-1][x] & ~y)) if t else 0
            for j in range(m*k):
                if bit(x, j):
                    z = x ^ (1 << j)
                    v = max(v, cur[z]+int(bool(row[z] & ~y)))
            cur.append(v)
        dx = cur
    check(max(dx) == b, "semantic drops", q, b, k)
    return f


def clock_dag(f, m):
    data, length = 1 << m, len(f)-1
    check(len(f[0]) == data, "clock dimensions")
    wires = [column(bit(x, i) for _ in f for x in range(data)) for i in range(m)]
    wires += [column(t > i for t in range(length+1) for _ in range(data))
              for i in range(length)]
    c = DAG(len(f)*data, wires)
    clock, _ = c.sort(c.x[m:])
    return c, clock


def clock_upper(f, m, indices, budget):
    # Compile (4) with the exact set of potential drops.
    c, ts = clock_dag(f, m)
    weights, pairs = c.sort(c.x[:m])
    neg = [c.reverse(pairs, [int(i >= a) for i in range(m)]) for a in range(m+1)]
    mask = sum(1 << i for i in indices)
    passed = [0]
    for row, nxt in zip(f, f[1:]):
        passed.append(passed[-1]+int(any(x & ~y & mask for x, y in zip(row, nxt))))
    cuts, gs = [], []
    for r in range(m+passed[-1]+1):
        cuts.append(c.any(c.both(threshold(ts, t), threshold(weights, r-p))
                          for t, p in enumerate(passed)))
        row = []
        for j in indices:
            terms = []
            for t, p in enumerate(passed):
                a = r-p
                if 0 <= a <= m:
                    core = c.any(c.all(c.x[i] if bit(x, i) else neg[a][i]
                                       for i in range(m)) for x, y in enumerate(f[t])
                                 if x.bit_count() == a and bit(y, j))
                    terms.append(c.all((threshold(ts, t), threshold(weights, a), core)))
            row.append(c.any(terms))
        gs.append(row)
    out = c.choose(cuts+[0], gs)
    check(c.nots == ceil_log(len(gs)) <= budget, "clock budget", len(gs), budget)
    for j, w in zip(indices, out):
        check(c.value[w] == column(bit(y, j) for row in f for y in row), "upper", j)
    return passed[-1]


def cheap_sensor(q, b, k, f):
    m = 3
    c, ts = clock_dag(f, m*k)
    hs = [c.sort(c.x[m*i:m*(i+1)])[0][1] for i in range(k)]
    step = 2 if q == 1 else 1
    marks = [c.any(c.both(h, threshold(ts, step*(b*i+j)+1))
                   for i, h in enumerate(hs)) for j in range(b)]
    gs = [[c.any(c.both(h, threshold(ts, step*(b*i+j))) for i, h in enumerate(hs))
           if j % q == u else 0 for u in range(q)] for j in range(b)]
    out = c.choose([1]+marks+[0], gs+[[0]*q])
    check(c.nots == ceil_log(b+1), "cheap sensor budget")
    for u, y in enumerate(out):
        check(c.value[y] == column(bit(z, u) for row in f for z in row), "cheap sensor")
    c.check_cuts(out)



def transfers():
    # Exhaust all DAGs up to three binary gates, modulo identical available
    # truth columns, then exhibit the four-gate optimum for majority of three.
    a, b, c = inputs(3)
    target = (a & b) | (c & (a | b))
    states = {frozenset((0, 255, a, b, c))}
    for _ in range(3):
        states = {s | {w} for s in states for x, y in combinations_with_replacement(s, 2)
                  for w in (x & y, x | y)}
    check(all(target not in s for s in states), "majority size")
    # Every unsuccessful monotone test must pass a rejecting assignment
    # whenever it passes all accepting assignments of the sensor.
    fallback = [w for w in set().union(*states) if w & target == target]
    check(all(w & ~target for w in fallback) and len(fallback) > 1, "transfer")

    for q in (1, 2, 4):
        f = instance(q, 8, 2, 3)
        cheap_sensor(q, 8, 2, f)
        check(clock_upper(f, 6, range(q), 5) == 16, "all intervals")
        for i in range(2):
            partial = instance(q, 8, 2, 3, kept=i)
            check(clock_upper(partial, 6, range(q), 4) == 8, "isolated interval")
        if q > 1:
            for j in range(q):
                check(clock_upper(f, 6, [j], 4) == 16//q, "isolated bit")
        # Cost in (1), with a distinct falling-label test at every step.
        law = [1, 2, 4]
        positive = [3, 5, 6]
        tests = [0, 255, a, b, c]
        l = 16 if q == 1 else 8
        edges = 0
        for i in range(2):
            for prefix in product(law, repeat=i):
                pre = sum(z << (3*j) for j, z in enumerate(prefix))
                for x in positive:
                    z = pre | (x << (3*i))
                    for j in range(8):
                        t = l*i+(2*j if q == 1 else j)
                        check(bit(f[t][z], j % q) and not bit(f[t+1][z], j % q),
                              "charged clock edge")
                        edges += 1
        check(edges == 96 and delta(positive, law, tests) == Fraction(1, 3), "boundary")
    # Controls 10 and 01 are incomparable. The finite NP arm is a paired
    # 2-bit truth table, satisfiable precisely when some entry is 1.
    f = instance(1, 2, 2, 1)
    vals = []
    for x in range(1 << 12):
        ctl, z = x >> 10, x & 1023
        pair = [z & 3, (z >> 2) & 3]
        sat = 3 in pair or (0 not in pair and 2 in pair)
        vals.append([0, int(sat), f[(z >> 2).bit_count()][z & 3], 1][ctl])
    check(max(ranks(vals)) == 2, "NP selector")
    # A finite counting control with a lower bound exceeding the number of
    # active inputs. Count choices of arbitrary values on the middle layer.
    m, k, b0, s = 20, 2, 128, 3000
    count = comb(m, m//2)
    universe = (m+s+2) * (2*(m+s+2)**2)**s
    check(universe < 1 << count and s > k*(m+2*b0), "counting control")
    print("transfers", len(states), "small DAG states,", len(fallback),
          "fallback tests, counting bits", universe.bit_length(), "<", count)


def adaptive():
    # Add four unconditional clock marks to the two-state-increment rank
    # from cheap_sensor. The first two cuts now accept every block, so an
    # adversary can reach the third one with any rejecting prefix.
    f = instance(1, 2, 4, 2)
    c, ts = clock_dag(f, 8)
    hs = [c.both(c.x[2*i], c.x[2*i+1]) for i in range(4)]
    original = [1] + [c.any(c.both(h, threshold(ts, 4*i+2*j+1))
                            for i, h in enumerate(hs)) for j in range(2)]
    labels = [c.either(original[j+1],
                       c.any(c.both(h, threshold(ts, 4*i+2*j))
                             for i, h in enumerate(hs))) for j in range(2)] + [0]
    added = [1] + [threshold(ts, 2*i+1) for i in range(4)]
    cuts, gs = [], []
    for i in range(7):
        parts = [(a, i-a) for a in range(5) if 0 <= i-a <= 2]
        cuts.append(c.any(c.both(added[a], original[b]) for a, b in parts))
        gs.append([c.any(c.both(added[a], labels[b]) for a, b in parts)])
    out = c.choose(cuts+[0], gs)
    check(c.nots == 3 and c.value[out[0]] == column(y for row in f for y in row),
          "augmented rank")
    c.check_cuts(out)
    actual = [c.value[x] for op, x, _ in c.gates if op == "!"]
    for i in range(3):
        for prefix in product(range(3), repeat=i):
            x = sum(z << (2*j) for j, z in enumerate(prefix))
            for block in range(4):
                row = (4*i+4)*256 + x + (block << (2*i))
                u = sum(bit(t, row) << (2-j) for j, t in enumerate(actual))
                check((u >= 2*i+2) == (i < 2 or block == 3), "adaptive cut", i, block)
    print("adaptive transfers, successful cut at stage", 3)


def greedy():
    # A complete list of interior symmetric thresholds. With zero gates,
    # each singleton is easy. No wire works on layers straddling an
    # interior threshold. Enumerate all choices of the threshold sublist.
    n = 7
    layers = [column(x.bit_count() == a for x in range(1 << n)) for a in range(n+1)]
    wires = [0, sum(layers)] + inputs(n)
    count = 0
    for sub in range(1, 1 << (n-2)):
        active = [j for j in range(2, n) if bit(sub, j-2)]
        targets = [sum(layers[j:]) for j in active]

        def easy(a, b):
            mask = sum(layers[a:b+1])
            return all(any((t ^ w) & mask == 0 for w in wires) for t in targets)

        hard = []
        a = 0
        while a <= n:
            last = max(b for b in range(a, n+1) if easy(a, b))
            if last < n:
                check(not easy(a, last+1), "maximality")
                hard.append((a, last+1))
            a = last+1
        check([y for _, y in hard] == active, "hard windows")
        for budget in (1, 2, 4):
            if budget <= len(hard):
                widths = [y-x for x, y in hard[:budget]]
                check(sum(widths) <= n and min(widths) <= n//budget and
                      2*sum(w*budget <= 2*n for w in widths) >= budget, "width packing")
                count += 1
    print("greedy hard-window packings", count)


def randomized():
    # Exact loss from every subset of wrong positions, with no assumption
    # that the errors are independent.
    patterns = 0
    for q in (2, 3, 4, 7):
        for keep in range(1 << 11):
            seq = [i % q for i in range(11) if bit(keep, i)]
            e = 11-len(seq)
            drops = sum(x != y for x, y in zip(seq, seq[1:]))
            check(drops >= 10-e-Fraction(e, q-1), "vector error")
            patterns += 1

    # Use all scalar truth tables on three bits. For each coin fixing
    # synthesize the indicated rank by monotone cuts and the selector.
    n = 3
    for truth in range(256):
        f = [bit(truth, x) for x in range(1 << n)]
        for length in range(1, n+2):
            errors = [0]*len(f)
            for start, coin in product(range(n+1), range(2)):
                keep = [(j-start) % (n+1) < length for j in range(n+1)]
                selected = [v if keep[x.bit_count()] else coin for x, v in enumerate(f)]
                cur = 0
                r = [-1]*len(f)
                a = 0
                while a <= n:
                    end = a+1
                    while end <= n and keep[end] == keep[a]:
                        end += 1
                    for x, v in enumerate(f):
                        w = x.bit_count()
                        if a <= w < end:
                            r[x] = cur + ((w-a+1-v)//2 if keep[a] else 0)
                    cur += 1 + ((end-a)//2 if keep[a] else 0)
                    a = end
                check(min(r) >= 0 and max(r) < cur <= length//2+5, "random rank")
                c = DAG(len(f), inputs(n))
                ts = [c.monotone(column(v >= i for v in r)) for i in range(cur+1)]
                gs = [[c.monotone(column(v > i or (v == i and y)
                                         for v, y in zip(r, selected)))] for i in range(cur)]
                out = c.choose(ts, gs)
                check(c.value[out[0]] == column(selected), "selected bands")
                errors = [v+int(y != z) for v, y, z in zip(errors, f, selected)]
            check(set(errors) == {n+1-length}, "worst-case error")
    print("randomized drops", patterns, "scalar taped circuits", 256*4*4*2)


def arithmetic():
    count = 0
    for n in range(64, 65536):
        f = n.bit_length()
        for scale, divisor, shift in [(2, 9, 2), (1, 5, 1)]:
            d = (4*n//divisor).bit_length()-1
            b = 1 << d
            check(f-shift-1 <= d <= f-shift and 4*(n-scale*b) >= b, "all lengths")
            high = 1 << (f-shift)
            r = n-scale*high
            check(r == n-(1 << (f-1)) and 0 <= r < scale*high, "leftover")
            for k in (2, 4):
                m = (b//4-2)//k
                check(k*m+2 <= b//4 and b//k < b, "block sizing")
            count += 1

    bands = 0
    for f in (128, 257, 512, 4097, 8192):
        log_f = ceil_log(f)
        h = 1 + isqrt(log_f-1)
        pulse = 1 << ceil_log(f*f*log_f)
        for scale, shift in ((2, 2), (1, 1)):
            high = 1 << (f-shift)
            first = (high+h-1)//h
            for r in (0, first-1, first, first+1, scale*high-1):
                n = scale*high+r
                b = high if r*h >= high else high//2
                k = b//pulse
                m = (min(b//4, n-scale*b)-2)//k
                check(n.bit_length() == f and (b == high) == (r >= first), "density")
                check(k*pulse == b and 2*max(4, h)*m >= pulse and
                      scale*b+k*m+2 <= n and k*m+pulse+1 <= b, "adaptive budget")
                bands += 1
    # Non-vacuous imported scales and actual integer budgets. Verify strict
    # contradictions in (3) with a conservative rational bound on the gap.
    for lg in (148, 156, 164):
        b = 1 << lg
        for q, k, rho, length, data in (
                (1, 2, Fraction(1, 8), 3*b//2, b//8),
                (1, 4, Fraction(1, 3), 13*b//4, b//4),
                (4, 2, Fraction(1, 3), 15*b//8, b//16)):
            n = length*(2 if q == 1 else 1)+data
            check(n.bit_length()-lg == (1 if q == 4 else 2 if k == 2 else 3),
                  "Fischer offset")
            check(length % k == 0 and length//k < b, "finite randomized feasibility")
            m = data//k

            def need(ell):
                return 3*(1 << (2*ell)) + 4*ell*(1 << ell)

            e = max(i for i in range(60, lg) if need(i) <= m)
            exponent = 1 << (e-44)
            check(need(e) <= m < need(e+1) and exponent**2 * (1 << 94) > m,
                  "span fit")
            # A weaker rational bound avoids constructing an enormous denominator.
            check(6*exponent >= 12 and exponent > 100*n.bit_length(), "size cap")
            gamma = 1-2*rho if q == 1 else 1-Fraction(q, q-1)*rho
            check(length*(gamma-Fraction(1, 4096))-int(q > 1)*k > b-1, "random floor")
    # Symbolic powers are needed for the small-I construction. Take
    # F=2^L, L=2^j. Then log2(b)=2L+j, m=b/4-1. Certify the *largest*
    # fitting ell by checking m=4*4^ell-1, 4*ell+1 <= 2^ell. The next
    # instance already needs at least 12*4^ell bits. The last check is
    # exactly 2^(ell-44) > 100 F after cancelling 2^L.
    for j in (110, 120):
        log_f = 1 << j
        log_pulse = 2*log_f+j
        ell = (log_pulse-4)//2
        check(log_pulse-2 == 2*ell+2 and (4*ell+1).bit_length() <= ell, "span fit")
        check((log_pulse+3).bit_length() <= log_f and
              (1 << (ell-44-log_f)) > 100, "small I instance")
    # At the density-one boundary R=B/H, with j divisible by four,
    # m=b/H-1. The same exact exponent comparisons apply.
    for j in (220, 240):
        log_f = 1 << j
        log_pulse = 2*log_f+j
        ell = (log_pulse-j//2-2)//2
        check(log_pulse-j//2 == 2*ell+2 and (4*ell+1).bit_length() <= ell,
              "density span fit")
        check((1 << (ell-44-log_f)) > 100, "density exponent")
    print("budget and leftover cases", count, "density endpoints", bands,
          "large span scales", 13)


def main():
    rank_tests()
    slices()
    windows()
    dual()
    barrel()
    sensor()
    transfers()
    adaptive()
    greedy()
    randomized()
    arithmetic()
    print("Seam 44R PASS")


if __name__ == "__main__":
    main()
