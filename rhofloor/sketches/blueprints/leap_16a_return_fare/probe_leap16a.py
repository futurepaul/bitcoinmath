"""Finite checks for The Return Fare. Only Gates counts Boolean gates."""

from itertools import combinations, product
from random import Random


def times(a, b):
    """F4 in the basis 1,w. Nonzero representations 1,2,3 are w^0,w^1,w^2."""
    return 1 + (a + b - 2) % 3 if a and b else 0


def chi(a, b, sign=1):
    return 1 + (sign * sum(i * j for i, j in zip(a, b, strict=True))) % 3


def points(k):
    return list(product(range(3), repeat=k))


def transform(data, sign=1):
    items = [(p, v) for p, v in data.items() if v]
    result = {}
    for f in points(len(next(iter(data)))):
        y = 0
        for p, v in items:
            y ^= times(v, chi(p, f, sign))
        result[f] = y
    return result


class Gates:
    """A bit of a Python int is one assignment. All lanes share each gate."""

    def __init__(self, n):
        self.one = (1 << (1 << n)) - 1
        self.x = [(self.one // ((1 << (1 << i)) + 1)) << (1 << i) for i in range(n)]
        self.xors = self.ands = 0

    def add(self, a, b):
        self.xors += 1
        return a ^ b

    def mul(self, a, b):
        self.ands += 1
        return a & b

    def total(self, seq):
        it = iter(seq)
        acc = next(it, 0)
        for a in it:
            acc = self.add(acc, a)
        return acc

    def projections(self, x, m):
        def half(z):
            table = []
            for f in points(1):
                a, b = (self.total(w for p, w in zip(points(1), z, strict=True)
                                   if chi(f, p) & mask) for mask in (1, 2))
                table.append((a, b, self.add(a, b)))
            return table

        assert m == 3
        out = []
        for t in (0, 1):
            rows = [self.total(x[2 * (u * m + v) + t] for v in range(m)) for u in range(m)]
            cols = [self.total(x[2 * (u * m + v) + t] for u in range(m)) for v in range(m)]
            out.append((half(rows), half(cols)))
        return out

    def cross(self, left, right, m):
        out = []
        for i, j in product(range(m), repeat=2):
            z = []
            for t in (0, 1):
                p, q, s = (self.mul(a, b) for a, b in zip(left[t][0][i], right[t][1][j],
                                                          strict=True))
                z.extend((self.add(p, q), self.add(p, s)))
            out.extend((self.add(z[0], z[3]), self.total(z[1:])))
        return out

    def repair(self, r):
        m = 3
        px = self.projections(self.x, m)
        shadow = self.cross(px, px, m)
        assert self.ands == 6 * m * m
        odd, unseen, left, right = self.one, self.one, [], []
        for x in self.x:
            first = self.mul(x, unseen)
            unseen = self.add(unseen, first)
            if r == 2:
                left.append(first)
            else:
                left.append(self.mul(x, odd))
                odd = self.add(x, odd)
                right.append(self.add(x, first))
        a = self.projections(left, m)
        b = px if r == 2 else self.projections(right, m)
        out = [self.total(triple) for triple in zip(shadow, self.cross(a, b, m),
                                                   self.cross(b, a, m), strict=True)]
        assert self.ands + self.xors <= (71 if r == 2 else 89) * m * m
        return shadow, out


def direct_bits(x):
    result = []
    for f in points(2):
        bits = [0, 0]
        for i, p in enumerate(points(2)):
            for t in (0, 1):
                v = times(1 << t, chi(f, p))
                for b in (0, 1):
                    if v & (1 << b):
                        bits[b] ^= x[2 * i + t]
        result.extend(bits)
    return result


def errors(x):
    out = []
    for i, j, t in product(range(3), range(3), range(2)):
        z = x[2 * (3 * i + j) + t]
        row = col = 0
        for k in range(3):
            if k != j:
                row ^= x[2 * (3 * i + k) + t]
            col ^= x[2 * (3 * k + j) + t]
        out.append((row & col) ^ (z & (col ^ z)))
    return out


def check_gates():
    for r in (2, 3):
        dag = Gates(18)
        shadow, result = dag.repair(r)
        reference = direct_bits(dag.x)
        residual = direct_bits(errors(dag.x))
        bad = 0
        for y, z, s, d in zip(result, reference, shadow, residual, strict=True):
            assert s ^ d == z  # all 2^18 assignments
            bad |= y ^ z
        tested = 0
        for k in range(r + 1):
            for indices in combinations(range(18), k):
                assert not (bad >> sum(1 << i for i in indices)) & 1
                tested += 1
        witness = sum(1 << (2 * i) for i in range(r + 1))
        assert (bad >> witness) & 1
        assert sum(((a ^ b) >> 257) & 1 for a, b in zip(reference, shadow, strict=True)) == 8
        print(f"B{r}: {tested} correct, XOR={dag.xors}, AND={dag.ands}, "
              f"outside failure={witness:#x}, spatial repair correct on all 262144")
    for s in range(1, 33):
        for i, j in product(range(s), repeat=2):
            def term(a, b, k):
                return int((a == k or a >= k + 2) and b >= k + 1)
            assert sum(term(i, j, k) ^ term(j, i, k) for k in range(0, s - 1, 2)) % 2 == (i != j)


def peel(edges, active):
    """One parallel round assigns every vertex with a private neighbor."""
    live = set(active)
    assigned = {}
    while live:
        counts = {}
        for i in live:
            for p in edges[i]:
                counts[p] = counts.get(p, 0) + 1
        batch = {}
        for i in live:
            for p in edges[i]:
                if counts[p] == 1:
                    batch[i] = p
                    break
        assert batch
        assigned.update(batch)
        live.difference_update(batch)
    assert len(set(assigned.values())) == len(assigned)
    return assigned


def check_packing():
    # Every mask on 16 sites. Track the location of each marked item by rank.
    for mask in range(1 << 16):
        marked = [i for i in range(16) if mask >> i & 1]
        positions = marked.copy()
        stages = []
        for j in range(4):
            bit = 1 << j
            swaps = {i & ~bit for r, i in enumerate(positions) if (r ^ i) & bit}
            stages.append(swaps)
            positions = [i ^ bit if (i & ~bit) in swaps else i for i in positions]
            assert all((i ^ r) & (2 * bit - 1) == 0 for r, i in enumerate(positions))
        assert positions == list(range(len(marked)))
        for j in reversed(range(4)):
            bit = 1 << j
            positions = [i ^ bit if (i & ~bit) in stages[j] else i for i in positions]
        assert positions == marked
    print("Explicit rank switches: all 65536 masks on 16 sites compact and reverse")

    # Illustrative small graph, distinct binary labels and their complements.
    # Any <=3 distinct labels have a coordinate with a private bit.
    edges = [[2 * j + ((i >> j) & 1) for j in range(5)] for i in range(32)]
    for s in range(4):
        for subset in combinations(range(32), s):
            peel(edges, subset)
    rng = Random(16)
    for _ in range(100):
        original = {(rng.randrange(32), rng.randrange(32)): rng.randrange(1, 4)
                    for _ in range(3)}
        rows = peel(edges, {i for i, _ in original})
        cols = peel(edges, {j for _, j in original})
        small = {(rows[i], cols[j]): v for (i, j), v in original.items()}
        assert len(small) == len(original)
        assert {(i, j): small[rows[i], cols[j]] for i in rows for j in cols
                if (rows[i], cols[j]) in small} == original

    # A length-27 suffix, with a deliberately repeated address. The graph
    # is shared by all frequency prefixes. Test the formula against direct DFT.
    for _ in range(12):
        a, b = rng.sample(points(3), 2)
        suffix = [a, a, b]
        data = {p + u: rng.randrange(1, 4)
                for p, u in zip(rng.sample(points(2), 3), suffix, strict=True)}
        indices = {u: i for i, u in enumerate(points(3))}
        route = peel(edges, {indices[u] for u in suffix})
        got = {}
        for f in points(2):
            cells = [0] * 10
            for p, v in data.items():
                cells[route[indices[p[2:]]]] ^= times(v, chi(f, p[:2]))
            scattered = {u: cells[route[i]] if i in route else 0 for u, i in indices.items()}
            for g, y in transform(scattered).items():
                got[f + g] = y
        assert got == transform(data)
    print("Routing: 5489 supports, 100 grid round trips, 12 suffix DFTs with collisions")


def solve(matrix, n):
    """Full-column-rank F4 system with multiple right-hand sides."""
    for j in range(n):
        pivot = next(i for i in range(j, len(matrix)) if matrix[i][j])
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        p = matrix[j][j]
        matrix[j] = [times(times(p, p), v) for v in matrix[j]]
        for i, row in enumerate(matrix):
            if i != j and row[j]:
                matrix[i] = [u ^ times(row[j], v) for u, v in zip(row, matrix[j], strict=True)]
    if any(any(row) for row in matrix[n:]):
        raise ValueError("inconsistent samples")
    return [row[n:] for row in matrix[:n]]


def recover(samples, k, r):
    def tests(length):
        t = (3 * r).bit_length() - 1
        return [p for p in points(length) if sum(bool(i) for i in p) <= t]

    prefixes = {(): 1}
    for d in range(1, k + 1):
        candidates = [p + (i,) for p in prefixes for i in range(3)]
        mat = [[chi(f, p, -1) for p in candidates] + [samples[f + g] for g in tests(k - d)]
               for f in tests(d)]
        rows = solve(mat, len(candidates))
        prefixes = {p: row[0] for p, row in zip(candidates, rows, strict=True) if any(row)}
        if len(prefixes) > r:
            raise ValueError("overflow")
    return prefixes


def check_dual():
    rng = Random(17)
    for k, r, rounds in ((2, 2, 12), (5, 2, 12), (7, 1, 5)):
        for _ in range(rounds):
            original = {p: 1 << rng.randrange(2) for p in rng.sample(points(k), r)}
            samples = transform(original, -1)
            t = (3 * r).bit_length() - 1
            restricted = {f: v for f, v in samples.items() if sum(map(bool, f)) <= 2 * t}
            assert recover(restricted, k, r) == original
    vanish = {(0, 0): 1, (0, 1): 1, (1, 0): 1, (1, 1): 1}
    assert all(v == 0 for p, v in transform(vanish).items() if not all(p))
    print("Dense second basis: 29 sparse spectra recovered, weight-1 sample obstruction checked")

    # Three disjoint radius-two sample sets in five trits. Spoil one.
    grid = points(5)
    tests = [p for p in grid if sum(map(bool, p)) <= 2]
    for bad in range(3):
        spectrum = {grid[86]: 3}
        spatial = {(bad,) * 5: 2}
        x = transform(spectrum, -1)
        x[(bad,) * 5] ^= 2
        votes = []
        for i in range(3):
            samples = {p: x[tuple((a + i) % 3 for a in p)] for p in tests}
            try:
                shifted = recover(samples, 5, 1)
            except ValueError:
                shifted = {}
            votes.append({p: times(v, chi(p, (i,) * 5)) for p, v in shifted.items()})
        assert votes.count(spectrum) == 2 and votes[bad] != spectrum
        winner = max(votes, key=votes.count)
        dense = transform(winner, -1)
        assert {p: x[p] ^ dense[p] for p in grid if x[p] != dense[p]} == spatial
        expected = transform(spatial)
        assert transform(x) == {p: expected[p] ^ winner.get(p, 0) for p in grid}
    print("Mixed bases: 3/3 corrupted translates outvoted, all 243 outputs checked per case")


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots)


def check_stock():
    # ANF monomial with variable mask s has bit index s in a signal.
    for b in (2, 3, 6):
        history = []
        for i in range(b):
            x, y = 3 * i, 3 * ((i + 1) % b)
            a, c = 3 << x, 4 << x
            u, v = 1 << y, 2 << y
            history.extend([(1 << (a | v)) ^ (1 << (u | c)), 1 << (u | c)])
        assert rank(history) == 2 * b

    for a, c, u, v, target in product(range(2), repeat=5):
        temp = target ^ ((a ^ u) & (c ^ v))
        temp ^= a & v
        temp ^= u & (c ^ v)
        assert temp == target ^ (a & c)

    # First mixed gate is (x0*x1 + y0)(x2 + y1). Drop y by y0=x0*x1,
    # y1=y2=0. The substituted input is nonlinear and must be available.
    x, z, w, y, u, v = Gates(6).x
    q, h = x & z, y & u
    wires = [x, z, w, y, u, v, q, (q ^ y) & (w ^ u), q & w, h, h & v]
    restricted = [sum(((signal >> (i | (int(i & 3 == 3) << 3))) & 1) << i
                      for i in range(8)) for signal in wires]
    assert restricted[7] == 0 and restricted[3] == restricted[6]
    assert rank(wires) - 6 == 5 and rank(restricted) - 3 == 2
    print("Stock: peak 1, history 2b, 5b Toffolis. Nonlinear substitution 5 -> 2 dimensions")


if __name__ == "__main__":
    check_gates()
    check_packing()
    check_dual()
    check_stock()
