"""Independent exact Track 75 certificates. No random inputs, floating point or CAS."""

from pathlib import Path
import ast
from math import gcd
from itertools import permutations, combinations, product
from functools import cache
from collections import Counter, defaultdict
from time import monotonic

P = (1, 0, 3, 4, 2)
Q = (1, 2, 3, 4, 0)
R = (1, 2, 0, 4, 3)
terms = ((-175, P, P), (-1440, Q, Q), (3540, P, Q), (228, P, R))
colors = range(6)


def parity(v):
    return (-1) ** sum(a > b for a, b in combinations(v, 2))


edges = tuple(combinations(colors, 2))


def symbolic(terms):
    # A degree-five product of brackets is packed in a base-8 exponent vector.
    lookup = {}
    for v in permutations(colors, 4):
        e = tuple(sorted(set(colors) - set(v)))
        lookup[v] = parity(v + e) * (1 << (3 * edges.index(e)))
    raw = Counter()
    t = monotonic()
    totals = []
    for c, B, C in terms:
        blocks = (
            [(4 * b, 4 * b + 1, 4 * b + 2, 4 * b + 3) for b in range(5)]
            + [(4 * b, 4 * b + 1, 4 * B[b] + 2, 4 * B[b] + 3) for b in range(5)]
            + [(4 * b, 4 * b + 2, 4 * C[b] + 1, 4 * C[b] + 3) for b in range(5)]
        )
        prev = [set() for _ in range(20)]
        for block in blocks:
            for i in block:
                prev[i].update(set(block) - {i})
        order = []
        while len(order) < 20:
            x = max(
                (i for i in range(20) if i not in order),
                key=lambda i: (len(prev[i].intersection(order)), -i),
            )
            order.append(x)
        order.reverse()
        assigned = [-1] * 20
        finished = [[[] for _ in range(3)] for i in order]
        for i, v in enumerate(blocks):
            finished[min(map(order.index, v))][i // 5].append(v)

        def visit(k, n, a, b, d, s):
            if k < 0:
                raw[a, b, d] += s
                return 1
            x = order[k]
            forbidden = {assigned[i] for i in prev[x]}
            total = 0
            for j in range(min(n + 1, 6)):
                if j not in forbidden:
                    assigned[x] = j
                    u, v, w = a, b, d
                    sign = s
                    for l, h, i, m in finished[k][0]:
                        z = lookup[assigned[l], assigned[h], assigned[i], assigned[m]]
                        u += abs(z)
                        if z < 0:
                            sign = -sign
                    for l, h, i, m in finished[k][1]:
                        z = lookup[assigned[l], assigned[h], assigned[i], assigned[m]]
                        v += abs(z)
                        if z < 0:
                            sign = -sign
                    for l, h, i, m in finished[k][2]:
                        z = lookup[assigned[l], assigned[h], assigned[i], assigned[m]]
                        w += abs(z)
                        if z < 0:
                            sign = -sign
                    total += visit(k - 1, max(n, j + 1), u, v, w, sign)
            assigned[x] = -1
            return total

        count = visit(19, 0, 0, 0, 0, c)
        totals.append(count)
        print("colorings", c, count, len(raw), monotonic() - t, flush=True)
    assert totals == [3398232, 1475273, 1859048, 2464208]
    return raw


@cache
def unpack(a):
    return tuple(e for i, e in enumerate(edges) for _ in range((a >> (3 * i)) & 7))


@cache
def degrees(a):
    ct = Counter(i for e in unpack(a) for i in e)
    return tuple(ct[i] for i in colors)


@cache
def sorting(deg):
    q = sorted(colors, key=lambda i: -deg[i])
    return tuple(q.index(i) for i in colors)


@cache
def relabel(a, p):
    x = 0
    s = parity(p)
    for i, j in unpack(a):
        i, j = p[i], p[j]
        if i > j:
            i, j = j, i
            s = -s
        x += 1 << (3 * edges.index((i, j)))
    return s * x


def sort_terms(raw):
    reduced = defaultdict(Counter)
    for (a, b, c), v in raw.items():
        if v:
            deg = degrees(a)
            assert deg == degrees(b) == degrees(c)
            p = sorting(deg)
            i, j, k = relabel(a, p), relabel(b, p), relabel(c, p)
            key = tuple(sorted(deg, reverse=True))
            reduced[key][abs(i), abs(j), abs(k)] += v if i * j * k > 0 else -v
    print("sorted", sum(map(len, reduced.values())), flush=True)
    return reduced


@cache
def straighten(a):
    pairs = unpack(a)
    for (i, k), (j, l) in combinations(pairs, 2):
        if i < j < k < l:

            def unit(x, y):
                return 1 << (3 * edges.index((x, y)))

            b = a - unit(i, k) - unit(j, l)
            left = straighten(b + unit(i, j) + unit(k, l))
            right = straighten(b + unit(i, l) + unit(j, k))
            return tuple((Counter(dict(left)) + Counter(dict(right))).items())
    return ((a, 1),)


def reduce_triples(raw):
    out = Counter()
    for (a, b, c), v in raw.items():
        if v:
            for i, x in straighten(a):
                for j, y in straighten(b):
                    for k, z in straighten(c):
                        out[i, j, k] += v * x * y * z
    return {k: v for k, v in out.items() if v}


def project(deg, c):
    # Relabel the straightened expression by the stabilizer of the sorted weight.
    reduced = reduce_triples(c)
    sym = Counter()
    for p in permutations(colors):
        if all(deg[i] == deg[p[i]] for i in colors):
            for (a, b, d), v in reduced.items():
                i, j, k = relabel(a, p), relabel(b, p), relabel(d, p)
                sym[abs(i), abs(j), abs(k)] += v if i * j * k > 0 else -v
    return reduce_triples(sym)


def check_symbolic():
    raw = symbolic(terms)
    assert len(raw) == 477606
    grouped = sort_terms(raw)
    assert len(grouped) == 23
    for deg, coeffs in grouped.items():
        result = project(deg, coeffs)
        assert not result, (deg, next(iter(result.items())))
    # Changing a single orbit coefficient must leave a nonzero remainder.
    deg = (2, 2, 2, 2, 1, 1)
    first = (134517248, 1208225793, 8724414977)
    assert first in grouped[deg]
    mutated = grouped[deg].copy()
    mutated[first] += 1
    assert project(deg, mutated)
    print(
        "All 23 sorted weights cancel over Z. Rejected a changed coloring coefficient."
    )


def resultant(u, v, w):
    def coeffs(x, y):
        return (x - y) ** 2, -2 * ((x + y) * x * y + 14), (x * y) ** 2 - 28 * (x + y)

    a, b, c = coeffs(u, v)
    d, e, f = coeffs(w, 77)
    return (a * f - c * d) ** 2 - (a * e - b * d) * (b * f - c * e)


def witness(mode, i, j, k):
    if mode == 0:
        return int(i % 2 == j // 2 and i // 2 == k // 2 and j % 2 == k % 2)
    if mode == 1:
        return pow((1 << i) + (16 << j) + (256 << k) - 5000, -1, 10007)
    return pow(resultant(i + 1, j + 10, k + 20), -1, 10007)


def transfer(tensor):
    # One 4-slot A block. The two B outputs and two C outputs use complementary pairs.
    pairs = tuple(combinations(range(4), 2))
    cols = tuple(product(range(6), repeat=2))
    perm4 = tuple((p, parity(p)) for p in permutations(range(4)))

    def orientations(i):
        return ((pairs[i], 1), (pairs[i][::-1], -1))

    def cell(i, j, k, l):
        t = 0
        for ((b0, b1), sb), ((c0, c2), sc), ((b2, b3), sx), ((c1, c3), su) in product(
            orientations(i), orientations(j), orientations(5 - k), orientations(5 - l)
        ):
            det = sum(
                s
                * tensor[a, b0, c0]
                * tensor[d, b1, c1]
                * tensor[e, b2, c2]
                * tensor[f, b3, c3]
                for (a, d, e, f), s in perm4
            )
            t += det * sx * su * sb * sc
        return t * parity(pairs[k] + pairs[5 - k]) * parity(pairs[l] + pairs[5 - l])

    return [[cell(i, j, k, l) for k, l in cols] for i, j in cols]


def values(T):
    def mul(A, B):
        cols = list(zip(*B))
        return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in A]

    def tr(A):
        return sum(row[i] for i, row in enumerate(A))

    def trb(A):
        return [
            [sum(A[6 * i + j][6 * i + l] for i in range(6)) for l in range(6)]
            for j in range(6)
        ]

    def trc(A):
        return [
            [sum(A[6 * i + j][6 * k + j] for j in range(6)) for k in range(6)]
            for i in range(6)
        ]

    A = transfer(T)
    B = mul(A, A)
    C = mul(B, A)
    L = trb(B)
    R = trc(B)
    D = [
        [R[i][k] * L[j][l] for k, l in product(range(6), repeat=2)]
        for i, j in product(range(6), repeat=2)
    ]
    hs = tr(B) * tr(C), tr(mul(B, C)), tr(mul(L, trb(C))), tr(mul(A, D))
    return hs, sum(x * y for x, y in zip(hs, (row[0] for row in terms)))


def check_values():
    assert gcd(*(row[0] for row in terms)) == 1
    outputs = []
    for m in range(3):
        T = {(i, j, k): witness(m, i, j, k) for i, j, k in product(range(4), repeat=3)}
        hs, v = values(T)
        if m == 0:
            assert v == -1318809600
        residues = tuple(h % 10007 for h in hs)
        assert all(residues)  # a unit error in any coefficient changes the output
        print("H residues", residues, "P20", v % 10007)
        outputs.append(v % 10007)
    assert outputs == [2923, 7203, 7985]

    field = 2**256 - 2**32 - 977
    literal = {
        (i, j, k): pow(resultant(1 + i, 10 + j, 20 + k), -1, field)
        for i, j, k in product(range(4), repeat=3)
    }
    residue = values(literal)[1] % field
    assert residue == 0xD90B657D9B63741597C0C14EBF65D81932D93D9DDC415515ED276DE7108D5488
    print("S4 over the secp256k1 base field", hex(residue))


def check_upper(prime):
    # An integral point with a surjective differential of the seven-sum map.
    # The entries are small deterministic integers. Elimination only needs one good prime.

    def entry(s, m, i):
        return pow(3 + 12 * s + 4 * m + i, 7, 101)

    rows = []
    for indices in product(range(4), repeat=3):
        rows.append(
            [
                int(indices[m] == i)
                * entry(s, (m + 1) % 3, indices[(m + 1) % 3])
                * entry(s, (m + 2) % 3, indices[(m + 2) % 3])
                for s, m, i in product(range(7), range(3), range(4))
            ]
        )
    rank = 0
    for j in range(84):
        ix = next((i for i in range(rank, 64) if rows[i][j] % prime), None)
        if ix is None:
            continue
        rows[ix], rows[rank] = rows[rank], rows[ix]
        inv = pow(rows[rank][j], -1, prime)
        for i in range(rank + 1, 64):
            c = rows[i][j] * inv % prime
            rows[i] = [(x - c * y) % prime for x, y in zip(rows[i], rows[rank])]
        rank += 1
    assert rank == 64
    print("Seven-sum Jacobian rank 64 modulo", prime)


def check_aronhold():
    """Reconstruct both integer coefficient dictionaries from alternating tensors."""
    axes = range(3)
    eps = {p: parity(p) for p in permutations(axes)}

    def coord(*indices):
        return tuple(sorted(indices))

    tetra = Counter()
    for a, b, c, d in product(eps, repeat=4):
        m = tuple(
            sorted(
                (
                    coord(a[0], b[0], c[0]),
                    coord(a[1], b[1], d[0]),
                    coord(a[2], c[1], d[1]),
                    coord(b[2], c[2], d[2]),
                )
            )
        )
        tetra[m] += eps[a] * eps[b] * eps[c] * eps[d]
    basis = [[(i, j, 1)] for i, j in permutations(axes, 2)]
    basis.extend([[(0, 0, 1), (1, 1, -1)], [(1, 1, 1), (2, 2, -1)]])
    matrix = {}
    for i, j in product(range(8), repeat=2):
        row = Counter()
        for (r, c, v), (s, t, w), a in product(basis[i], basis[j], axes):
            row[coord(a, t, c)] += v * w * eps.get((a, s, r), 0)
        matrix[i, j] = {k: e for k, e in row.items() if e}

    def pfaffian(ids):
        if not ids:
            return {(): 1}
        out = Counter()
        for j in range(1, len(ids)):
            for var, x in matrix[ids[0], ids[j]].items():
                for mon, y in pfaffian(ids[1:j] + ids[j + 1 :]).items():
                    out[tuple(sorted(mon + (var,)))] += (-1) ** (j - 1) * x * y
        return {m: c for m, c in out.items() if c}

    pf = pfaffian(tuple(range(8)))
    assert len(pf) == 25 and {m: -8 * c for m, c in pf.items()} == {
        m: c for m, c in tetra.items() if c
    }
    print("Aronhold: all 1296 tetrahedral terms and the exact 25 coefficients verified")


def check_clows():
    def visit(start, n):
        if not n:
            yield ()
        for head in range(start, 3):
            for length in range(1, n + 1):
                for middle in product(range(head + 1, 3), repeat=length - 1):
                    word = tuple(zip((head,) + middle, middle + (head,)))
                    for rest in visit(head + 1, n - length):
                        yield (word,) + rest

    words = {}
    for cycles in visit(0, 3):
        word = sum(cycles, ())
        assert word not in words
        words[word] = (-1) ** (3 + len(cycles))
    junk = {w: c for w, c in words.items() if len({a for a, _ in w}) != 3}
    expected = {}
    for i, j in combinations(range(3), 2):
        expected[(i, j), (j, j), (j, i)] = 1
        expected[(i, j), (j, i), (j, j)] = -1
    assert len(words) == 12 and junk == expected
    print("Clows: 12 distinct words, 6 cycle covers and 3 commutator pairs")


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    tree = ast.parse(Path(__file__).read_text())
    defs = {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}
    uses = {
        n.id
        for n in ast.walk(tree)
        if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Load)
    }
    assert not defs - uses, defs - uses
    print(f"AST: {len(defs)} top-level functions, 0 unused")
    check_values()
    check_upper(10007)
    check_upper(2**256 - 2**32 - 977)
    check_aronhold()
    check_clows()
    check_symbolic()


if __name__ == "__main__":
    main()
