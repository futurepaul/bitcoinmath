"""Exact finite checks for Seam 45S. No random sampling or optimization-sensitive asserts."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def check(condition, label):
    if not condition:
        raise AssertionError(label)


def crt_and_semantics():
    def lift(a, b):
        return (3 * a + 4 * b) % 6

    for a, b in product(range(6), repeat=2):
        check(lift(a, b) == next(i for i in range(6)
                                 if i % 2 == a % 2 and i % 3 == b % 3), "CRT")
        for c, d in product(range(6), repeat=2):
            check((c * a + d * b) % 6 == lift((c * a + d * b) % 2,
                                              (c * a + d * b) % 3), "image")
        check((a * b) % 6 == lift(a * b % 2, a * b % 3), "product")
    check(2 * 3 % 6 == 0 and all(x % 6 != 0 for x in (2, 3)), "zero divisors")
    trials = 0
    for table, row, x in product(range(64), range(6), range(2)):
        accepted = sum(((table >> j) & 1) * int((row + x) % 2 == j % 2)
                       * int((row + x) % 3 == j % 3) for j in range(6))
        check(accepted == (table >> ((row + x) % 6)) & 1, "table recurrence")
        trials += 1
    for w in range(1, 6):
        for word in product(range(2), repeat=w):
            check((sum(word) % 6 == 0) == (not any(word)), "clause test")
    for coeff in product(range(6), repeat=6):
        seen = {0}
        current = 0
        for a in coeff:
            current = (current + a) % 6
            if current in seen:
                break
            seen.add(current)
        else:
            raise AssertionError("missing nonempty zero subword")
    # An actual inconsistent one-hot instance, with all Boolean assignments.
    # Edges 0->1->2 have demands (1,0,0).
    clauses = []
    for e in range(2):
        clauses.append(tuple(5 * e + j + 1 for j in range(5)))
        clauses.extend((-i, -j) for i, j in combinations(clauses[-1], 2))
    clauses += [(-j-1,) for j in range(5) if j != 1]
    clauses += [(-j-6,) for j in range(5) if j != 0]
    clauses += [(-i-1, -j-6) for i, j in product(range(5), repeat=2) if i != j]
    failures, truths = [], []
    for clause in clauses:
        mask = truth = 0
        for word in range(1 << 10):
            values = [((word >> (abs(x)-1)) & 1) ^ int(x < 0) for x in clause]
            if sum(values) % 6 == 0:
                mask |= 1 << word
            if any(values):
                truth |= 1 << word
        failures.append(mask)
        truths.append(truth)
    line = 0
    for mask, truth in zip(reversed(failures), reversed(truths), strict=True):
        parent = line | mask
        check(parent & truth & ~line == 0, "semantic deletion")
        line = parent
    check(line == (1 << 1024) - 1, "semantic initial tautology")
    print("CRT tables", trials, "width-six coefficients", 6**6,
          "semantic deletions", len(failures))


def plus(x, y):
    return tuple((a + b) % 5 for a, b in zip(x, y, strict=True))


def crt_space():
    ring = set(product(range(2), range(3)))
    left = {x for x in ring if not x[0]}
    right = {x for x in ring if not x[1]}
    check(len(left) == 3 and len(right) == 2 and left & right == {(0, 0)},
          "incompatible kernel supports")
    for a, b in product(range(6), repeat=2):
        action = {(a*x % 2, b*y % 3) for x, y in ring}
        check(len(action) == 2**int(a % 2 != 0) * 3**int(b % 3 != 0), "image size")
    # Every operation term built from componentwise constants, + and *
    # preserves both congruences. The paired zero-test truth bit fails both.
    truth = {x: (int(x == (0, 0)),)*2 for x in ring}
    for j in (0, 1):
        check(any(x[j] == y[j] and truth[x][j] != truth[y][j]
                  for x in ring for y in ring), "invisible component")
    # Fifth-tensor gauge phase, with arbitrary repeated destination vertices.
    gauges = 0
    for indices in product(range(3), repeat=5):
        for r in product(range(5), repeat=3):
            exponent = sum(r[i] for i in indices)
            exponent -= sum(r[i]-r[indices[4]] for i in indices[:4])
            check(exponent % 5 == 0, "five-index gauge")
            gauges += 1
    # Exact mask count and the squared row term in the clipped bound.
    masks = 0
    for mask in range(1, 1 << 6):
        pairs = set()
        for j, (a, b) in enumerate(combinations(range(4), 2)):
            if mask >> j & 1:
                pairs.update(((a, b), (b, a)))
        counts = [sum(a == x for a, _ in pairs) for x in range(4)]
        touched = cost = 0
        for indices in product(range(4), repeat=5):
            touched += int(any((i, indices[4]) in pairs for i in indices[:4]))
            cost += sum(counts[i] for i in indices)
        check(0 < touched <= 4 * 4**3 * len(pairs), "tensor mask")
        check(cost == 5 * 4**4 * len(pairs), "tensor row sum")
        masks += 1
    print("CRT kernels", len(left), len(right), "gauge phases", gauges, "masks", masks)


def minus(x, y):
    return tuple((a - b) % 5 for a, b in zip(x, y, strict=True))


def gradient(edges, r):
    return tuple((r[i] - r[j]) % 5 for i, j in edges)


def flow_checks():
    # Triangular prism. Edges 0..4 form a tree.
    edges = [(0, 1), (1, 2), (0, 3), (3, 4), (4, 5),
             (2, 0), (5, 3), (1, 4), (2, 5)]
    flows = []
    answers = []
    independent = []
    for defect in range(6):
        joint = Counter()
        extra = set()
        for chord in product(range(5), repeat=4):
            need = [int(i == 0) - int(i == defect) for i in range(6)]
            f = [0] * 5 + list(chord)
            for e, (i, j) in enumerate(edges[5:], 5):
                need[i] -= f[e]
                need[j] += f[e]
            for e in (4, 3, 2, 1, 0):
                i, j = edges[e]
                f[e] = -need[j] % 5
                need[i] -= f[e]
            actual = [0] * 6
            for x, (i, j) in zip(f, edges, strict=True):
                actual[i] += x
                actual[j] -= x
            check(all((actual[i] - int(i == 0) + int(i == defect)) % 5 == 0
                      for i in range(6)), "defect equation")
            if defect == 0:
                flows.append(tuple(f))
            joint[sum((i+1) * a for i, a in enumerate(f)) % 6,
                  sum((i*i+2) * a*a + a for i, a in enumerate(f)) % 6] += 1
            extra.add((sum((i+1)*x for i,x in enumerate(f)) % 6,
                       sum((i*i+2)*x*x for i,x in enumerate(f)) % 6))
        independent.append(len(extra))
        check(all(a % 2 == b % 2 for a,b in joint), "binary dependency")
        answers.append(len(joint))
    check(answers == [18]*6 and independent == [36]*6, ("dense residue pairs", answers, independent))
    check(len(set(flows)) == 625, "cycle space")
    cycles = []
    for e in range(9):
        options = [f for f in flows if f[e] == 1 and sum(bool(x) for x in f) <= 4]
        pair = next((x, y) for x, y in combinations(options, 2)
                    if sum(bool(a and b) for a, b in zip(x, y, strict=True)) == 1)
        cycles.append(pair)
    mixed = 0
    for p in (2, 3):
        for tail in product(range(p), repeat=4):
            u = (0,) + tail
            for x in range(5):
                diffs = {(u[(x+a+b) % 5] - u[(x+a) % 5] -
                          u[(x+b) % 5] + u[x]) % p
                         for a, b in product(range(5), repeat=2)}
                check((diffs == {0}) == (not any(tail)), "mixed difference")
                mixed += 1
    # Exact sixth-root Fourier norms in the basis (1, exp(pi i/3)).
    roots = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    norms = []
    for a, b in product(range(6), repeat=2):
        if a == b == 0:
            continue
        vals = [roots[(a*sum((i+1)*x for i, x in enumerate(f))
                       + b*sum((i*i+2)*x*x+x for i, x in enumerate(f))) % 6]
                for f in flows]
        r, s = map(sum, zip(*vals, strict=True))
        norms.append(r*r + r*s + s*s)
    check(norms.count(625**2) == 1 and 0 < sorted(norms)[-2] < 625**2, "Fourier kernel")
    print("prism answer counts", answers, independent, "cycle pairs", len(cycles),
          "mixed differences", mixed, "max off-kernel norm squared", sorted(norms)[-2])


def clocks():
    # Three row directions on nine blocks, each repeated on two private blocks.
    cols = [1, 1, 2, 2, 4, 4, 3, 5, 7]
    rows = [tuple(sum(a*b for a, b in zip(v, [(c >> i) & 1 for i in range(3)],
                                          strict=True)) % 3 for c in cols)
            for v in product(range(3), repeat=3)]
    expected = Fraction(0)
    falling = 0
    for subset in range(1 << 9):
        remaining = [r for r in rows if all(not (subset >> i & 1) or not x
                                              for i, x in enumerate(r))]
        dim = {1: 0, 3: 1, 9: 2, 27: 3}[len(remaining)]
        touched = sum(any(r[i] for r in remaining) for i in range(9))
        check(touched >= 2 * dim, "clock support")
        falling += int(touched > 2 * dim > 0)
        expected += Fraction(len(remaining), 1 << 9)
    direct = sum(Fraction(1, 1 << sum(bool(x) for x in r)) for r in rows)
    check(direct == expected and 1 < direct < (1 + Fraction(2, 4))**3, "clock mgf")
    check(falling > 0, "strict rates")
    print("clock survivor expectation", direct, "strict positive rates", falling)


class Field:
    def __init__(self, p):
        self.p = p
        self.zero = (0, 0, 0, 0)
        self.one = (1, 0, 0, 0)
        self.roots = [tuple(int(i == j) for i in range(4)) for j in range(4)]
        self.roots.append((p-1,)*4)

    def add(self, x, y):
        return tuple((a+b) % self.p for a, b in zip(x, y, strict=True))

    def mul(self, x, y):
        base = [0] * 5
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                base[(i+j) % 5] += a*b
        return tuple((v-base[4]) % self.p for v in base[:4])

    def verify(self):
        for x in product(range(self.p), repeat=4):
            if x == self.zero:
                continue
            y = self.one
            for _ in range(self.p**4 - 1):
                y = self.mul(x, y)
            check(y == self.one, "field units")
        inv = pow(5, -1, self.p)
        for j, k in product(range(5), repeat=2):
            scalar = self.zero
            for i in range(5):
                scalar = self.add(scalar, self.mul(self.roots[-j*i % 5], self.roots[k*i % 5]))
            check(self.mul((inv, 0, 0, 0), scalar) ==
                  (self.one if j == k else self.zero), "Fourier inversion")



def local_operators():
    # Cube graph. Build one section on all classes met by a star or any pair.
    # The representative search uses every endpoint, before testing any word.
    edges = [(i, i ^ bit) for i in range(8) for bit in (1, 2, 4) if not i & bit]
    stars = [tuple(e for e, ends in enumerate(edges) if v in ends) for v in range(8)]
    zero = (0,)*12
    ends = set()
    for support in stars + list(combinations(range(12), 2)):
        for values in product(range(5), repeat=len(support)):
            x = list(zero)
            for i, value in zip(support, values, strict=True):
                x[i] = value
            ends.add(tuple(x))

    def split(c):
        r = [0]*8
        for v in range(1, 8):
            par = v & (v-1)
            r[v] = (r[par] - c[edges.index((par, v))]) % 5
        return minus(c, gradient(edges, r)), tuple(r)

    def normalize(r):
        return min((tuple((x-i) % 5 for x in r) for i in range(5)),
                   key=lambda s: (sum(bool(x) for x in s), s))

    classes = defaultdict(list)
    for x in ends:
        classes[split(x)[0]].append(x)
    reps = {q: min(xs, key=lambda s: (sum(bool(x) for x in s), s))
            for q, xs in classes.items()}
    potentials = {x: normalize(minus(split(x)[1], split(reps[split(x)[0]])[1]))
                  for x in ends}
    for x, d in potentials.items():
        check(plus(reps[split(x)[0]], gradient(edges, d)) == x, "section")
    moves = {}
    nonzero = 0
    for x in ends:
        for e in range(12):
            target = list(x)
            target[e] = (target[e] + 1) % 5
            y = tuple(target)
            if y not in ends:
                continue
            delta = minus(potentials[y], potentials[x])
            check(normalize(delta) == delta, "step telescoping")
            key = (split(x)[0], e)
            value = (split(y)[0], delta[0])
            check(moves.setdefault(key, value) == value, "well-defined quotient step")
            nonzero += int(delta[0] != 0)
    check(nonzero > 0, "nonzero phase")
    for p in (2, 3):
        field = Field(p)
        field.verify()
        wrong = 0
        for v, star in enumerate(stars):
            for labels in product(range(5), repeat=3):
                # Sum the full Fourier word on the start vector.
                word = defaultdict(lambda: field.zero)
                for shifts in product(range(5), repeat=3):
                    q, phase = zero, 0
                    for e, k, j in zip(star, shifts, labels, strict=True):
                        phase -= k*j
                        for _ in range(k):
                            q, step = moves[q, e]
                            phase += step
                    word[q] = field.add(word[q], field.roots[phase % 5])
                legal = sum((1 if edges[e][0] == v else -1)*j
                            for e, j in zip(star, labels, strict=True)) % 5 == int(v == 0)
                check(any(val != field.zero for val in word.values()) == legal,
                      "star product")
                wrong += int(not legal)
        check(wrong == 800, "star count")
    print("shared local shifts", len(ends), "endpoints", len(moves),
          "moves", nonzero, "charged transitions, 800 killed stars per field")


def signed_rank():
    # W is the zero-sum hyperplane on 16 coordinates. For a proper set I,
    # restriction W -> F_3^I is onto, and rank on the full set is 15.
    # Direct row elimination checks the formula on every mask encountered.
    from functools import lru_cache

    @lru_cache(None)
    def rank(mask):
        rows = {}
        for i in range(16):
            if not (mask >> i & 1):
                continue
            row = [int(i == j) - int(i == 15) for j in range(15)]
            for j in range(15):
                if not row[j] % 3:
                    continue
                if j in rows:
                    z = row[j]
                    row = [(a-z*b) % 3 for a, b in zip(row, rows[j], strict=True)]
                else:
                    rows[j] = [(a * row[j]) % 3 for a in row]
                    break
        check(len(rows) == min(mask.bit_count(), 15), "rank elimination")
        return len(rows)

    masks = (65535, 0x5555, 0xe73b)
    bits = [[(x >> j) & 1 for j in range(4)] +
            [int(x % 3 == 0), int(x >= 7), int(x & 3 == 2), 1] for x in range(16)]
    totals = [[0]*4 for _ in masks]
    scalar = [0]*4
    products_checked = 0
    for signs in product((-1, 1), repeat=8):
        partition = defaultdict(int)
        for x, word in enumerate(bits):
            z = sum(a*b for a, b in zip(signs, word, strict=True))
            u = (z+4) % 9 - 4
            partition[u] |= 1 << x
            # Independent Lucas evaluation using elementary-symmetric DP.
            sym = [1, 0, 0, 0]
            for a, bit in zip(signs, word, strict=True):
                b = bit if a > 0 else 1-bit
                for j in range(3, 0, -1):
                    sym[j] = (sym[j] + b*sym[j-1]) % 3
            check((sym[1]+3*sym[3]-signs.count(-1)) % 9 == u % 9, "signed Lucas")
        for i, mask in enumerate(masks):
            for u, domain in partition.items():
                r = rank(domain & mask)
                for j in range(4):
                    totals[i][j] += u**(2*j)*r
                products_checked += int(r > 0)
        for j in range(4):
            scalar[j] += sum(signs)**(2*j)
    rho = Fraction(16, 15)
    for mask, moments in zip(masks, totals, strict=True):
        check(moments[0] <= rho*256*rank(mask), "zeroth moment")
        for j in range(1, 4):
            check(0 < moments[j] <= rho**(4*j)*scalar[j]*rank(mask), "rank moment")
    check(totals[0][0] > 256*rank(masks[0]), "noninvariant rank excess")
    print("nonzero weighted cells", products_checked, "full rank moments", totals[0])

    for m, q, r in ((8200, 6561, 2), (100, 9, 1)):
        total = 1 << m
        tail = wrong = 0
        weight = 1
        for i in range(m+1):
            z = 2*i-m
            u = (z+q//2) % q - q//2
            tail += weight * int(10*abs(u) >= q)
            wrong += weight * ((u-z) % 2)
            if i < m:
                weight = weight*(m-i)//(i+1)
        if q == 6561:
            check(weight == 1 and 0 < wrong < tail < total, "nonvacuous tails")
            check(Fraction(tail, total) <= Fraction(800*r*m, q*q)**r < 1,
                  "strict rank certificate")
            print("large signed sum", m, q, "tail and wrong numerator bit lengths",
                  tail.bit_length(), wrong.bit_length(), "over 2^8200")
        else:
            check(5*wrong > 2*total and 5*wrong < 3*total, "dense wrap obstruction")
            print("dense failure", Fraction(wrong, total))


def bridges():
    # Test XOR and AND composition, cancellation, and one-sign changes.
    q = 27
    def decode(value):
        return ((value + q//2) % q - q//2) % 2

    joined = 0
    for u, v in product(range(-13, 14), repeat=2):
        x, y = decode(u), decode(v)
        if abs(u+v) <= 13:
            check(decode(u+v) == x+y-2*x*y, "no-wrap XOR")
            joined += 1
        else:
            check(decode(u+v) != (x ^ y), "wrap must be detected")
        for b in (0, 1):
            check(decode(b*u) == b*x, "termwise product")
            # Every old and new sum here fits, with a two-unit guard band.
            if abs(u) <= 11:
                for s, t in product((-1, 1), repeat=2):
                    check(decode(u+b*(s+t)) == x, "pair deletion")
                    check(decode(u+b*s) == decode(u+b*t), "sign change")
    # Full ring arithmetic, including repeated binary monomials after product.
    polys = list(product(range(6), repeat=3))
    tests = 0
    for f, g in product(polys, repeat=2):
        prod6 = [0]*4
        for i, j in product(range(3), repeat=2):
            prod6[i | j] += f[i]*g[j]
        for word in range(4):
            def value(a):
                return sum(c for j, c in enumerate(a) if j & word == j) % 6
            actual = value(prod6)
            check(actual == value(f)*value(g) % 6, "multilinear ring product")
            slots = [int((i | j) & word == (i | j)) for i, j in product(range(3), repeat=2)
                     if f[i] % 2 and g[j] % 2]
            check(decode(sum((-1)**j*x for j, x in enumerate(slots))) == actual % 2,
                  "multilinear binary product")
            tests += 1
    print("centered joins", joined, "ring products", tests)


def main():
    crt_and_semantics()
    crt_space()
    flow_checks()
    clocks()
    local_operators()
    signed_rank()
    bridges()
    print("PASS seam 45S")


if __name__ == "__main__":
    main()
