"""Finite checks for 47P. Bit planes enumerate many independent runs at once."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def xor(values):
    result = 0
    for value in values:
        result ^= value
    return result


def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & s


def planes(n):
    length = 1 << n
    full = (1 << length) - 1
    return full, [full // ((1 << (1 << i)) + 1) << (1 << i) for i in range(n)]


def anf(values):
    out = list(values)
    for i in range((len(out) - 1).bit_length()):
        for s in range(len(out)):
            if (s >> i) & 1:
                out[s] ^= out[s ^ (1 << i)]
    return out


def select(values, x, y):
    c, a, b, d = anf(values)
    return c ^ (a & x) ^ (b & y) ^ (d & x & y)


def large_steps():
    """Check the centre cancellation on the whole cube, including h=2."""
    rng = Random(4701)
    checks = 0
    for n in (8, 16):
        h = n // 8
        full, pins = planes(n)
        pairs = list(combinations(range(n), 2))
        answers = []
        for _ in range(3):
            y = {key: rng.randrange(2) for key in pairs}
            tables = {key: (pins[key[0]] & pins[key[1]]) ^ (full * y[key])
                      for key in pairs}
            total = 0
            for size in range(h):
                for extra in combinations(range(1, n), size):
                    for mask in range(1 << size):
                        centre = [0] + [v for i, v in enumerate(extra) if mask >> i & 1]
                        outside = [i for i in range(n) if i not in centre]
                        w = len(outside)
                        seed = 0
                        if len(centre) == 2:
                            for candidate in range(1 << (w + 2 * h)):
                                words = [xor((candidate >> l) & ((1 << w) - 1)
                                             for l in range(h) if v >> l & 1)
                                         for v in range(1, 1 << h)]
                                if all(h <= a.bit_count() <= w - h for a in words):
                                    seed = candidate
                                    break
                            check(seed != 0, "seed search")
                        answer = 0
                        for v in range(1, 1 << h):
                            term = full
                            for row, pos in enumerate(outside):
                                swap = ((seed >> row) & v).bit_count() & 1
                                term &= tables[tuple(sorted((pos, centre[swap])))]
                            answer ^= term
                        total ^= answer
                        high = [0] + ([1 << i for i in range(n)] if h > 1 else [])
                        for missing in high:
                            sub = full if not missing else full ^ pins[missing.bit_length() - 1]
                            expected = 1 if not missing else (
                                y[0, missing.bit_length() - 1]
                                if missing.bit_length() - 1 in outside else 0)
                            check((answer & sub).bit_count() % 2 == expected,
                                  ("centre", centre, missing))
                            checks += 1
            residual = total ^ (1 << ((1 << n) - 1))
            check(residual.bit_count() % 2 == 0, "top coefficient")
            if h > 1:
                for pin in pins:
                    check((residual & (full ^ pin)).bit_count() % 2 == 0,
                          "next coefficient")
            answers.append(total)
        check(len(set(answers)) >= 2, "different large masks")
    return checks


# Four-bit fields with X^4 + X + 1. The exhaustive inverse test checks the field.
def mul(a, b):
    out = 0
    for _ in range(4):
        if b & 1:
            out ^= a
        b >>= 1
        a = (a << 1) ^ (19 if a & 8 else 0)
    return out


def basis(at, nodes, x):
    y = 1
    for v in nodes:
        if v != at:
            inv = next(a for a in range(1, 16) if mul(a, v ^ at) == 1)
            y = mul(y, mul(x ^ v, inv))
    return y


def scale(planes_in, a):
    return [xor(v for i, v in enumerate(planes_in) if mul(a, 1 << i) >> j & 1)
            for j in range(4)]


def times(a, b):
    return [xor(x & y for i, x in enumerate(a) for j, y in enumerate(b)
                if mul(1 << i, 1 << j) >> k & 1) for k in range(4)]


def digit_read(values, at, weight, full):
    result = 0
    for i in range(4):
        term = [values[i], 0, 0, 0]
        for j in range(4):
            if j != i:
                a = next(x for x in range(1, 16) if mul(i ^ j, x) == 1)
                factor = [v ^ (full * ((j >> r) & 1)) for r, v in enumerate(at)]
                term = scale(times(term, factor), a)
        result ^= scale(term, weight)[0]
    return result


class Walk:
    """Two lanes, two slots per distance class, two raw roles, no spare child banks."""

    def __init__(self, packed):
        self.packed = packed
        self.full, self.x = planes(6)
        random = Random(4702 + int(packed))
        self.banks = {}
        for raw in ("r0", "r1"):
            self.banks[raw] = [random.getrandbits(64) for _ in range(2)]
        for side in ("n", "f"):
            for name in ("v", "w", "0", "1"):
                self.banks[side + name] = [random.getrandbits(64) for _ in range(8)]
        self.calls = Counter()
        self.visited = {"mid": set(), "root": set()}
        self.weights = [(z, basis(z, range(1, 8), 0)) for z in range(1, 8)]
        self.sources = {"mid": ("x", "y"), "root": ("mid", "z")}
        self.truth = {"x": self.x[:2], "y": self.x[2:4], "z": self.x[4:6]}
        x, y, z = (self.truth[k] for k in ("x", "y", "z"))
        p = (x[0] & x[1]) ^ (y[0] & y[1])
        self.truth["mid"] = [p, (self.full ^ p) | x[0]]
        self.truth["root"] = [self.full ^ (z[0] & z[1]),
                              (p & (self.full ^ x[0])) ^ z[0] ^ z[1]]
        # Public rows are tabulated independently for each slot assignment.
        self.tables = {}
        for node in self.sources:
            table = []
            for bits in range(16):
                data = [(bits >> i) & 1 for i in range(4)]
                table.append(self.gate(node, data, 1))
            self.tables[node] = table
            for axis in range(4):
                check(any(table[s][0] != table[s ^ (1 << axis)][0] for s in range(16)),
                      ("unused slot", node, axis))
            for lane in range(2):
                for far in range(4):
                    values = [table[4 * far + i][lane] * self.full for i in range(4)]
                    for near in range(4):
                        got = select(values, (near & 1) * self.full, (near >> 1) * self.full)
                        check(got == table[4 * far + near][lane] * self.full,
                              "complete upper and lower row table")

    @staticmethod
    def gate(node, bits, full):
        a, b, c, d = bits
        if node == "mid":
            p = (a & b) ^ (c & d)
            return [p, (full ^ p) | a]
        return [(a | b) ^ (c & d), (a & (full ^ b)) ^ c ^ d]

    def snapshot(self):
        return {name: values[:] for name, values in self.banks.items()}

    def expect(self, before, target, delta):
        before[target] = [x ^ y for x, y in zip(before[target], delta, strict=True)]
        check(self.banks == before, ("postcondition", target))

    def pins(self, node, role, side, target):
        before = self.snapshot()
        source = self.sources[node][int(side == "f")]
        raw = "r1" if role == "r0" else "r0"
        bank = self.banks[raw]
        for _ in range(2):
            for i in (0, 4):
                self.banks[target][i] ^= bank[0]
                self.banks[target][i+1] ^= bank[1]
            self.run(source, raw)
        self.expect(before, target, (self.truth[source] + [0, 0]) * 2)
        self.calls["pin", node, side] += 1

    def shift(self, node, role, side, stage):
        before = self.snapshot()
        v, w = self.banks[side + "v"], self.banks[side + "w"]
        target = side + str(stage)
        bank = self.banks[target]
        for step, name in enumerate("vwvw"):
            for i in (0, 4):
                if step == 0:
                    bank[i] ^= self.full
                if step < 2:
                    bank[i+1] ^= v[i]
                    bank[i+2] ^= v[i+1]
                bank[i+3] ^= v[i] & w[i+1]
            self.pins(node, role, side, side + name)
        a, b = self.truth[self.sources[node][int(side == "f")]]
        self.expect(before, target, [self.full, a, b, a & b] * 2)
        self.calls["walk"] += 1

    def small_reader(self, truth, side, lane, stage):
        # Pull shorter monomials back by filling unused slots with ones.
        i = 4 * lane
        p = truth
        for e in range(stage + 1):
            if e == 2:
                check(len(set(p)) == 1, "constant residual")
                return p[0]
            y = self.banks[side + str(e)]
            c, a, b, d = anf(p)
            if e:
                check(not d, "one-step degree drop")

            def read(one, x, z):
                singles = (c & one) ^ (a & x) ^ (b & z)
                if e:
                    return singles
                return (singles & one) ^ (d & x & z)

            if e == stage:
                return read(y[i], y[i+1], y[i+2])
            p = [v ^ read(y[i] ^ self.full, y[i+1] ^ ((s & 1) * self.full),
                          y[i+2] ^ ((s >> 1) * self.full)) for s, v in enumerate(p)]
        raise AssertionError("unreachable reader")

    def service(self, node, role, side, emit):
        before = self.snapshot()

        def add(read):
            nonlocal change
            inc = emit(read)
            for i in range(2):
                if side == "f":
                    self.banks[role][i] ^= inc[i]
                change[i] ^= inc[i]

        change = [0, 0]
        if self.packed:
            name = side + "v"
            bank = self.banks[name]
            for z, weight in self.weights:
                for i in (0, 4):
                    bank[i:i+4] = scale(bank[i:i+4], z)
                self.pins(node, role, side, name)
                add(lambda truth, lane: digit_read(truth, bank[4*lane:4*lane+4],
                                                   weight, self.full))
                self.pins(node, role, side, name)
                inv = next(u for u in range(1, 16) if mul(u, z) == 1)
                for i in (0, 4):
                    bank[i:i+4] = scale(bank[i:i+4], inv)
        else:
            for stage in range(3):
                if stage < 2:
                    self.shift(node, role, side, stage)
                add(lambda truth, lane: self.small_reader(truth, side, lane, stage))
                if stage < 2:
                    self.shift(node, role, side, stage)
        self.expect(before, role, change)
        return change

    def run(self, node, role):
        before = self.snapshot()
        self.calls["raw", node, role] += 1
        truth = self.truth[node]
        if node not in self.sources:
            for i in range(2):
                self.banks[role][i] ^= truth[i]
        else:
            table = self.tables[node]
            near, far = (self.truth[s] for s in self.sources[node])
            for i in range(64):
                self.visited[node].add(sum(((a >> i) & 1) << j
                                           for j, a in enumerate(near + far)))
            if node == "mid":
                check((truth[0] | truth[1]) == self.full, "zero middle lane pair")
                bypass = self.truth["z"]
                active = self.gate("root", truth + bypass, self.full)[0]
                ablated = self.gate("root", [0, 0] + bypass, self.full)[0]
                check((active ^ ablated) == self.full, "dead middle descent")
                self.calls["sensitive"] += 1

            def near_emit(read):
                far_tables = [[read([self.full * table[4*f+n][i] for n in range(4)], i)
                               for f in range(4)] for i in range(2)]
                expected = [select(t, *far) for t in far_tables]
                # The far service adds straight into the shared raw target.
                got = self.service(node, role, "f",
                                   lambda r: [r(t, i) for i, t in enumerate(far_tables)])
                check(got == expected, "far readout under shifted near masks")
                return got

            check(self.service(node, role, "n", near_emit) == truth, "near translation")
        self.expect(before, role, truth)

    def test(self):
        for role in ("r0", "r1"):
            self.run("root", role)
        check(self.visited["mid"] == set(range(16)), "lower coverage")
        check(self.visited["root"] == {s for s in range(16) if s % 4},
              "all nonzero middle patterns crossed with every far assignment")
        check(0 < self.truth["root"][0] < self.full, "root values")
        a, z = (14, 7) if self.packed else (16, 3)
        for node, runs in (("root", 2), ("mid", 4*a)):
            for side, factor in (("n", 1), ("f", z)):
                check(self.calls["pin", node, side] == runs * a * factor, "phase split")
        check(self.calls["sensitive"] == 4*a, "recursive sample count")
        # A separate lower leaf supplies the otherwise unreachable 00 near
        # pair. No zero-answer middle call is used for this full-domain run.
        self.sources["root"] = ("x", "y")
        self.truth["root"] = self.gate("root", self.x[:4], self.full)
        self.visited["root"].clear()
        self.run("root", "r1")
        check(self.visited["root"] == set(range(16)), "upper coverage")
        return self.calls["sensitive"] * 64, self.calls["walk"], sum(
            n for k, n in self.calls.items() if isinstance(k, tuple) and k[0] == "raw")


def rank(rows, p):
    pivots = {}
    for original in rows:
        row = [a % p for a in original]
        for i in range(len(row)):
            a = row[i]
            if a:
                if i not in pivots:
                    pivots[i] = [x * pow(a, -1, p) % p for x in row]
                    break
                row = [(x - a*y) % p for x, y in zip(row, pivots[i], strict=True)]
    return len(pivots)


def energies():
    # All five nonzero residues occur, and the two directions can differ.
    # Duplicate parity rows create genuine collisions. Not a distance score.
    w = [[0, 3, 2, 4, 1, 5], [1, 0, 3, 2, 4, 5], [5, 2, 0, 1, 3, 4],
         [4, 4, 2, 0, 5, 1], [5, 1, 4, 3, 0, 2], [1, 5, 2, 1, 3, 0]]
    # Make the last two rows equal in parity while retaining asymmetry.
    w[4][4:] = [0, 2]
    w[5][4:] = [4, 0]
    K = len(w)
    u = [[int(a % 3 == 0) for a in row] for row in w]
    h = rank(u, 3)
    z = [sum(((1-a) & 1) << j for j, a in enumerate(row)) for row in w]
    check(len(set(z)) < K and h > 1, "colliding rows and marked edges")
    check(any(u[i][j] != u[j][i] for i in range(K) for j in range(K)),
          "forward direction matters")
    check(set(sum(w, [])) == set(range(6)), "residue coverage")
    for i, row in enumerate(w):
        for j, x in enumerate(row):
            check((x == 0) == (i == j), "matching scores")
            check((u[i][j] & (z[i] >> j) & 1) == (i == j), "support")
    # Restrict every collision until one ordered clique remains, checking
    # each multiplicative loss, including collisions with repeated labels.
    counts = []
    for t in (1, 2, 4):
        halves = {}
        for group in product(range(K), repeat=t):
            halves.setdefault(xor(z[i] for i in group), []).append(group)
        total = sum(len(group)**2 for group in halves.values())
        check(total > K**t, "nontrivial equal sums")
        losses = [0] * ((2*t).bit_length())
        for group in halves.values():
            for left in group:
                for right in group:
                    blocks = [(i,) for i in left + right]
                    losses[0] += 1
                    while len(blocks) > 1:
                        mid = len(blocks) // 2
                        next_blocks = [sum(zip(a, b, strict=True), ())
                                       for a, b in zip(blocks[:mid], blocks[mid:], strict=True)]
                        if any(not u[a][b] for block in next_blocks
                               for a, b in combinations(block, 2)):
                            break
                        blocks = next_blocks
                        losses[len(blocks[0]).bit_length()-1] += 1
                    if len(blocks) == 1:
                        check(all(v % 2 == 0 for v in Counter(blocks[0]).values()),
                              "unmatched label")
        check(total == losses[0] > losses[-1] > 0, "strict filtering")
        for r, after in enumerate(losses[1:]):
            check(losses[r] <= h**(t << r) * after, "rank loss")
        check(losses[-1] <= (2*t)**(2*t) * K**t, "pairing")
        counts.extend(losses)

    # All distinguished sums, all negative suffixes, zero tests, and the
    # prefix generator bound in each projection, including a prime power.
    checks = 0
    for m in (6, 18):
        for length in (1, 2, 3):
            sums = {tuple(sum(w[i][j] for i in a) % m for j in range(K))
                    for a in combinations_with_replacement(range(K), length)}
            for a in sums:
                for b in sums:
                    zeros = [((b[j] + (m-1)*a[j]) % m == 0) for j in range(K)]
                    check(all(zeros) == (a == b), "separating suffix")
                    checks += 1
            for p in (2, m//2):
                span = {(0,)*K}
                d = 0
                for row in w:
                    v = tuple(x % p for x in row)
                    if v in span:
                        continue
                    d += 1
                    span = {tuple((x+i*y) % p for x, y in zip(s, v, strict=True))
                            for s in span for i in range(p)}
                projected = {tuple(x % p for x in a) for a in sums}
                check(comb(d, length) <= len(projected), "short generators")
        for a in range(20*m):
            size = m//2
            check(comb(a+size-1, size-1) % 3 == (a % size == 0), "prime-power digit")
    return counts, checks


def offsets():
    experiments = 0
    for p in (3, 5, 7):
        for r in range(1, p):
            # All z and all annihilated values. Exhaustive column-space
            # feasibility for every subset of distinct multipliers.
            for k in range(1, r+2):
                for multipliers in combinations(range(p), k):
                    rows = []
                    for a in range(1, r+1):
                        for z in range(p):
                            rows.append([int((z+c*a) % p == u)
                                         for c in multipliers for u in range(p)])
                    normalization = [int(u == 0) for _ in multipliers for u in range(p)]
                    possible = rank(rows + [normalization], p) > rank(rows, p)
                    check(possible == (k > r), "scalar decoder cutoff")
                    experiments += 1
    mixed = 0
    for modulus, dim, p, scale_factor in ((3, 2, 3, 1), (9, 1, 3, 1), (9, 1, 3, 3),
                                          (5, 2, 5, 1)):
        points = list(product(range(modulus), repeat=dim))
        all_terms = list(product(points, repeat=2)) if p == 3 else [
            ((0, 0), (1, 2), (3, 0)), ((1, 1), (2, 4), (0, 2), (3, 1))]
        for terms in all_terms:
            # For every tested system, add all shifted equations for each
            # exponent, and test whether they already force zero at origin.
            k = len(terms)
            exponents = list(range(1, k+1))
            if modulus == 9 and scale_factor == 1:
                exponents = [4, 8]
            if p == 5 and k == 3:
                exponents = [1, 3, 4]
            rows = []
            for a in exponents:
                for z in points:
                    row = []
                    for direction in terms:
                        moved = tuple((u + a*scale_factor*c) % modulus
                                      for u, c in zip(z, direction, strict=True))
                        row.extend(int(moved == u) for u in points)
                    rows.append(row)
            target = [int(z == points[0]) for _ in terms for z in points]
            check(rank(rows, p) == rank(rows + [target], p), "joint offset bound")
            mixed += 1
    # Numerical instances in which (3) actually rules out the small bank.
    witnessed = 0
    for b in (1 << 12, 1 << 14, 1 << 16, 1 << 18):
        length = (b.bit_length()-1)**2
        t = 1 << ((b.bit_length()-1).bit_length()-1)
        W = b * t // 32
        # If log h <= 2 ceil(log(1+L 2^(W/L))), (4) still fails.
        log_rank = 2 * (length.bit_length() + (W+length-1)//length + 1)
        rhs = Fraction(W, t) + 2*t*log_rank + 2*((2*t).bit_length()-1)
        if rhs < b:
            witnessed += 1
    check(witnessed >= 3, "strict short-history contradiction")
    return experiments, mixed, witnessed


def shift_word(word, h, b):
    return sum(((word >> (x ^ h)) & 1) << x for x in range(1 << b))


def actions():
    count = 0
    noncommuting = 0
    for b in (1, 2, 3):
        n = 1 << b
        shifts = [[shift_word(s, h, b) for s in range(1 << n)] for h in range(n)]
        for f in range(1 << n):
            deriva = [shift_word(f, h, b) ^ f for h in range(n)]
            span = {0}
            for d in deriva:
                span.update([a ^ d for a in span])
            dim = rank([[(v >> i) & 1 for i in range(n)] for v in deriva], 2)
            check(len(span) == 1 << dim, "span dimension")
            if f.bit_count() == 1:
                check(dim == n-1, "point rank")
            for s in span:
                for h in range(n):
                    a = shifts[h][s]
                    d = a ^ deriva[h]
                    check(a in span and d in span, "invariant orbit")
                    check((a ^ d ^ f) & 1 == (f >> h) & 1, "action answer")
                    g = (h+1) % n
                    check((shifts[g][d] ^ deriva[g]) ==
                          (shifts[g ^ h][s] ^ deriva[g ^ h]), "second action")
                    noncommuting += shifts[g][d] != (shifts[h][shifts[g][s]] ^ deriva[h])
                    count += 1
    check(noncommuting > 0, "noncommuting example required")
    return count, noncommuting


def dense():
    # Each nonlinear difference is rank one with dense pair support.
    # Affine terms use additional coordinates freely.
    b, k = 36, 6
    rng = Random(4703)
    forms = [[rng.getrandbits(b) for _ in range(b)] for _ in range(k)]
    # Ensure the interaction support of each difference is genuinely dense.
    def quad(i, x):
        return xor((forms[i][l] & x).bit_count() & 1 for l in range(b) if (x >> l) & 1)

    def diff(i, j, x):
        return quad(i, x) ^ quad(j, x)

    def polar(i, j, x, y):
        return diff(i, j, x ^ y) ^ diff(i, j, x) ^ diff(i, j, y)

    sizes = [sum(polar(i, j, 1 << a, 1 << c) for a, c in combinations(range(b), 2))
             for i, j in combinations(range(k), 2)]
    check(min(sizes) > comb(b, 2)//3, "dense pair differences")
    check(b > (k-1)*3, "strict rank obstruction")
    directions = []
    for i in range(k):
        # Choose independent directions in disjoint blocks of k bits.
        found = next(x << (i*k) for x in range(1, 1 << k)
                     if all(polar(j, i, v, x << (i*k)) == 0
                            for j, v in enumerate(directions)))
        directions.append(found)
    pts = [xor(v for i, v in enumerate(directions) if (s >> i) & 1)
           for s in range(1 << k)]
    check(len(set(pts)) == 1 << k, "independent axes")
    views = [[((1 << 40)-1)*quad(i, x) ^ (x << i) for x in pts] for i in range(k)]
    coefficients = list(map(anf, views))
    y = anf([0 if not s else coefficients[(s & -s).bit_length()-1][s]
             for s in range(1 << k)])
    for i in range(k):
        for s in range(1 << k):
            u = s ^ (1 << i)
            check((views[i][s] ^ y[s]) == (views[i][u] ^ y[u]), "missed dense axis")
    # A separate cubic example uses a single common dense cubic scalar per
    # difference. Check the zero-count argument at every greedy extension.
    b, k = 32, 4
    check(b > k-1 + 3*sum(a*comb(k-1, a) for a in (1, 2)), "strict cubic regime")
    triples = [sum(1 << i for i in triple) for triple in combinations(range(b), 3)]
    def cubic(x):
        return sum(x & t == t for t in triples) & 1
    directions = []
    for i in range(k):
        previous = [xor(v for l, v in enumerate(directions) if s >> l & 1)
                    for s in range(1 << i)]
        # Use the closed formula for the all-triples form on a subspace.
        def good(v):
            return all((comb((v ^ u).bit_count(), 3) ^ comb(v.bit_count(), 3)
                        ^ comb(u.bit_count(), 3)) % 2 == 0 for u in previous)
        candidates = [v << (8*i) for v in range(256) if good(v << (8*i))]
        check(len(candidates) % 2 == 0 and len(candidates) >= 2, "even safe solutions")
        directions.append(candidates[-1])
    pts = [xor(v for i, v in enumerate(directions) if (s >> i) & 1)
           for s in range(1 << k)]
    check(all(not c or i.bit_count() <= 1 for i, c in enumerate(anf(list(map(cubic, pts))))),
          "cubic polar restrictions")
    return min(sizes), max(sizes), len(pts)


def schedules():
    cases = 0
    for height in range(2, 101):
        for degree in range(1, height+1):
            a = (height+degree-1)//degree
            q = 1 << a
            d = min(degree, q)
            entries = sum(comb(q, l) for l in range(d+1))
            check(entries <= (q+1)**d, "dictionary upper bound")
            check(entries * d**d >= q**d, "dictionary lower bound")
            if d == 1:
                calls = q
            else:
                calls = 1
                cap = d
                while cap < q:
                    cap <<= d
                    calls += 1
            check(calls*d >= a, "triangular steps")
            num = (height+a-1)//a
            check(max(2, calls)**num >= num, "phase multiplication")
            cases += 1
    budgets = 0
    for power in range(6, 15):
        n = 1 << (1 << power)
        for j in (power, power//2, 2*power):
            for a, f, C in ((1, (j+1).bit_length(), (j+1) << (2*j)),
                            (2, j+1, 1 << j)):
                for g in (1, f):
                    J = a + (f+g-1)//g
                    S = n*n//C
                    Jp = J + (1+J).bit_length()
                    D = min(S, n*j//Jp)
                    R = (D+j-1)//j
                    M = (n+C-1)//C
                    log_charge = ((2*M*R + S-1)//(M*R)).bit_length()
                    check(M*C <= 2*n and R*J + R*log_charge <= 4*n, "rounded budget")
                    budgets += 1
    return cases, budgets


def selection():
    # A fully enumerated pairwise-independent family on four-bit inputs.
    predictors = [0, 0x7777, 0x1e53]
    moment = Counter()
    passed = 0
    for c0, c1 in product(range(16), repeat=2):
        word = sum(((c0 ^ mul(c1, x)) & 1) << x for x in range(16))
        z = [16 - 2*(word ^ p).bit_count() for p in predictors]
        for i, v in enumerate(z):
            moment[i] += v*v
        passed += all(abs(v) <= 8 for v in z)
    check(all(moment[i] == 16*256 for i in range(len(predictors))), "second moments")
    check(Fraction(16*len(predictors), 8*8) < 1 and 0 < passed < 256, "strict selection")
    return passed


def main():
    check(all(any(mul(a, b) == 1 for b in range(1, 16)) for a in range(1, 16)),
          "field inverses")
    print("large centre coefficients", large_steps())
    for mode in (False, True):
        print("packed" if mode else "quadratic", "sensitive inputs, walks, calls",
              *Walk(mode).test())
    print("ordered collision counts and short suffix pairs", *energies())
    print("scalar systems, joint systems, strict storage contradictions", *offsets())
    print("two-action evaluations and noncommuting cases", *actions())
    print("dense pair range and cubic cube size", *dense())
    print("dictionary cases, rounded budgets and passing seeds", *schedules(), selection())
    print("47P exact checks passed")


if __name__ == "__main__":
    main()
