"""Independent, deterministic checks for Track 54. Standard library only."""
from ast import literal_eval
from fractions import Fraction as Q
from functools import reduce
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from operator import and_, xor
from pathlib import Path
from random import Random
import re

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
FRONT = HERE.parents[2] / "RhoFloor" / "Frontier"
FILES = sorted(FRONT.glob("Track54*.lean"))
SRC = {p.name: p.read_text() for p in FILES}
RNG = Random(54)
STAGE1 = {
    "SKETCH.md": "244bbab59a4698ee6a11a290cbbb83d3476849de8e13ac42288161da9fc29df8",
    "WISH_PROOFS.md": "771ee4953525f72e2c6d24f72d9a68da7acae3e78e5bde34918113eb46893652",
    "probe_track54.py": "12a7cb2e69be9db832af1c6c5283e844ab3bbc275d1a96bbae72a2c13825764a",
}


def rank2(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def eliminate(matrix):
    """Return rank and, for square matrices only, determinant over the rationals."""
    a = [list(map(Q, row)) for row in matrix]
    m, n = len(a), len(a[0])
    assert all(len(row) == n for row in a)
    rank, det = 0, Q(1)
    for j in range(n):
        pivot = next((i for i in range(rank, m) if a[i][j]), None)
        if pivot is None:
            continue
        if pivot != rank:
            a[rank], a[pivot] = a[pivot], a[rank]
            det = -det
        det *= a[rank][j]
        for i in range(rank + 1, m):
            if a[i][j]:
                c = a[i][j] / a[rank][j]
                for k in range(j, n):
                    a[i][k] -= c * a[rank][k]
        rank += 1
    return rank, (det if rank == n else 0) if m == n else None


def lean_array(name):
    text = SRC["Track54BorderPerm3AndKoszulMM2.lean"]
    body = re.search(r"^def " + name + r" .*?:=\s*(!\[.*?\])(?=\n\S|\n\n)", text, re.M | re.S)
    return literal_eval(body[1].replace("!", ""))


def monomial(n, mask):
    return sum(1 << x for x in range(1 << n) if x & mask == mask)


def inputs(n):
    return [monomial(n, 0)] + [monomial(n, 1 << i) for i in range(n)]


def anf(n, table):
    bits = [(table >> i) & 1 for i in range(1 << n)]
    for j in range(n):
        for i in range(1 << n):
            if i & (1 << j):
                bits[i] ^= bits[i ^ (1 << j)]
    return bits


def degree(n, table):
    return max((i.bit_count() for i, x in enumerate(anf(n, table)) if x), default=0)


def shape():
    # A single AND adds the one missing ANF direction on two inputs.
    one, x, y = inputs(2)
    assert rank2([one, x, y]) == 3 and rank2([one, x, y, x & y]) == 4
    assert rank2([one, x, y, x & x]) == 3
    u, v = {(1, 0)}, {(0, 1)}
    for d in range(7):
        # All coefficients are positive, so support is exact under Minkowski addition.
        assert max(map(sum, u)) == 2**d
        assert (2*d < 2**d) == (d == 0 or d >= 3)
        def times(s, t):
            return {(i+k, j+l) for i, j in s for k, l in t}
        u, v = times(u | v, u), times(u | v, v)
    for modulus in (2, 4, 101):
        def rhs(x, z):
            a, b, c, d = x
            i, j, _ = z
            return [((a + (1 if modulus == 2 else 2)*b + 1)*(b+c)) % modulus,
                    ((i+c)*(a+3*d+1)) % modulus, ((i+j+d)*(j+b)) % modulus]

        cases = (product(range(modulus), repeat=7) if modulus < 5 else
                 (RNG.choices(range(modulus), k=7) for _ in range(1000)))
        for pt in cases:
            x, z = pt[:4], pt[4:]
            p = [0]*3
            for j in range(3):
                p[j] = rhs(x, p)[j]
            w = [(a+b) % modulus for a, b in zip(p, z)]
            assert [(a-b) % modulus for a, b in zip(w, p)] == list(z)
            residual = [(a-b) % modulus for a, b in zip(w, rhs(x, w))]
            for j in range(3):
                if not any(z[:j]):
                    assert residual[j] == z[j]
            assert any(residual) == any(z)
    # No corresponding elimination for the cyclic equation z=z^2.
    assert sum(z == z*z for z in range(2)) == 2
    print("T54.0-4  AND, diamond 64/12, triangular substitution mod 2,4,101 OK")


def gf32():
    def mul(a, b):
        c = 0
        while b:
            if b & 1:
                c ^= a
            b >>= 1
            a <<= 1
            if a & 32:
                a ^= 0b100101
        return c

    def power(a, k):
        return reduce(mul, [a]*k, 1)

    cube, inv = ([power(x, k) for x in range(32)] for k in (3, 21))
    for y in range(32):
        assert [x for x in range(32) if cube[x] == y] == [inv[y]]
        for t in range(32):
            assert cube[y ^ t] ^ cube[y] ^ cube[t] == mul(mul(y, t), y ^ t)
    assert any(cube[power(y, 20)] != y for y in range(32))
    assert [max(degree(5, sum(((v >> j) & 1) << i for i, v in enumerate(f)))
                for j in range(5)) for f in (cube, inv)] == [2, 3]
    print("T54.5    GF(32) unique inverses 32/32, polar identity 1024/1024, degrees 2,3 OK")


def wires():
    def kernel(w):
        # Build the actual exterior basis, choosing representatives zero at the origin.
        basis = [w[0]]
        for x in w[1:]:
            if rank2(basis+[x]) > len(basis):
                basis.append(x ^ (w[0] if x & 1 else 0))
        blades = [x & y for x, y in combinations(basis[1:], 2)]
        k = len(blades) - (rank2(basis + blades) - len(basis))
        assert k == comb(len(basis), 2) + 1 - rank2(x & y for x in w for y in w)
        return k

    for n, length in ((8, 4), (6, 5)):
        a = inputs(n)
        for s in range(length+1):
            gates = ([a[2*i+1] & a[2*i+2] for i in range(s)] if n == 8 else
                     [reduce(and_, a[1:i+3]) for i in range(s)])
            assert kernel(a + gates) == (3*s if n == 8 else s*(s+2))
    a = inputs(6)
    _, x, y, z, t, u, v = a
    for trial in range(50):
        w = a.copy()
        for _ in range(1 + trial % 6):
            def linear():
                return reduce(xor, (i for i in w if RNG.getrandbits(1)), 0)
            w.append(linear() & linear())
            assert kernel(w) >= 3*(rank2(w) - 7)
    assert kernel(a + [x & x]) < 3  # Redundant gates cost no new direction.
    i = (x ^ z) & (y ^ z)
    j = (t ^ v) & (u ^ v)
    k = (x ^ y ^ z) & (t ^ u ^ v)
    l = (i ^ z ^ k) & (j ^ v ^ k)
    e4 = [i, j, k, l]
    j = (x ^ y ^ z ^ u) & (t ^ u)
    k5 = (i ^ z) & (j ^ u)
    e5 = [i, j, k5, k5 & (x ^ y ^ z ^ t ^ u ^ v)]
    for d, value in ((4, l ^ k), (5, e5[-1])):
        assert value == sum((comb(i.bit_count(), d) % 2) << i for i in range(64))
    trace = [x & z, y & t, (x ^ y) & (z ^ t)]
    trace += [(trace[0] ^ trace[1]) & v, (trace[2] ^ trace[0]) & (u ^ v)]
    assert trace[3] ^ trace[4] == ((x & z & v) ^ (x & t & u) ^ (x & t & v)
                                  ^ (y & z & u) ^ (y & z & v) ^ (y & t & u))
    assert [kernel(a + gates) for gates in (e4, e5, trace)] == [12, 14, 21]
    b = a + [x & y, x & z, y & z, x & y & z]
    sq = [i & j for i in b for j in b]
    assert (rank2(b), rank2(sq), kernel(b)) == (11, 35, 21)
    f1 = (x & u) ^ (z & v) ^ (z & t & u) ^ (y & t) ^ (x & y & v) ^ (x & y & z & t & u & v)
    f2 = ((t & u) ^ (z & t & u) ^ (y & u) ^ (y & t) ^ (y & t & v) ^ (x & u & v)
          ^ (x & t) ^ (x & z) ^ (x & y & t & u) ^ (x & y & z & v))
    for f, expected in ((f1, 25), (f2, 22)):
        assert rank2(b + [f]) == 12 and kernel(b + [f]) == expected >= 21 > 15
        assert rank2(sq + [f]) == 36
    assert rank2(sq + [x & u]) == 35
    for f in [f1, f2] + [RNG.getrandbits(64) for _ in range(20)]:
        for line in range(32):
            p, q = [(f >> (2*line + i)) & 1 for i in range(2)]
            assert all(p ^ ((p ^ q) & i) == ((f >> (2*line+i)) & 1) for i in range(2))
    print("T54.2,6  22 x 32 lines, disjoint/chain, 50 DAGs, e4/e5/trace 12/14/21, B3,B3+f1,B3+f2 21,25,22 OK")


def truth_tables():
    def compile_poly(n, f):
        if f in (0, (1 << (1 << n))-1):
            return f, 1
        r = sum(((f >> (2*i)) & 1) << i for i in range(1 << (n-1)))
        q = r ^ sum(((f >> (2*i+1)) & 1) << i for i in range(1 << (n-1)))
        a, m = compile_poly(n-1, r)
        b, k = compile_poly(n-1, q)
        out = 0
        for x in range(1 << n):
            u = (a >> (x >> 1)) & 1
            v = (x & 1) & (b >> (x >> 1))
            out |= ((u | v) & (1 ^ (u & v))) << x
        return out, m+k+5

    for n in range(4):
        for f in range(1 << (1 << n)):
            value, size = compile_poly(n, f)
            assert value == f and size+5 <= 6*(n+1)**degree(n, f)
            assert ((f.bit_count() << degree(n, f)) >= 1 << n) == bool(f)

    def outputs(w):
        for u, v in product(w, repeat=2):
            cells = [~u & ~v & 255, ~u & v, u & ~v, u & v]
            for subset in range(16):
                yield sum(c for j, c in enumerate(cells) if subset & (1 << j))

    start = [0] + inputs(3)
    first = set(outputs(start))
    second = {z for u in first for z in outputs(start+[u])}
    assert (len(first), len(second)) == (38, 152)
    table = 0
    for f in range(256):
        _, a, b, d, c, e, g, h = anf(3, f)
        p = (h & ((a & b) ^ (b & c) ^ (c & a))) ^ (d & e & g)
        p ^= (d & e & (b ^ c)) ^ (g & d & (a ^ c)) ^ (g & e & (a ^ b))
        assert (p == 0) == (f in second)
        table |= p << f
    assert degree(8, table) == 3 and table.bit_count() == 104
    assert degree(8, table ^ 1) == 8
    assert [sum(degree(3, f) == d for f in set(range(256))-second) for d in (2, 3)] == [40, 64]
    for d in (1, 2, 3):
        columns = [monomial(8, m) for m in range(256) if m.bit_count() <= d]
        mask = sum(1 << i for i in second)
        assert len(columns) - rank2(col & mask for col in columns) == int(d == 3)
    print("T54.7    RM and evaluator through N=3, raw B2 sizes 38/152, P3 256/256, weight 104, cubic nullity 1 OK")


def inverse(w):
    return tuple(-i for i in reversed(w))


def word(*parts):
    stack = []
    for w in parts:
        for x in w:
            if stack and stack[-1] == -x:
                stack.pop()
            else:
                stack.append(x)
    return tuple(stack)


def geometry():
    rules = [(1, 2), (3, -1), (4, 3), (5, -4), (6, 5), (7, 6)]
    psi = {1: (1,), 2: (2,)}

    def retract(w):
        return word(*(psi[i] if i > 0 else inverse(psi[-i]) for i in w))

    def cell(c, w):
        return word(c, w, inverse(c))

    ds = []
    for j, w in enumerate(rules, 3):
        psi[j] = retract(w)
        ds.append(word((j,), inverse(w)))
        assert retract(ds[-1]) == ()
        assert retract(word((j,), w)) != ()
    assert len(psi[8]) == 11
    # Insert cancelling extension pairs on the two sides of old factors.
    old = (1, 2, -1, -2)
    cells = [cell((j+3,), r) for j, r in enumerate(ds)]
    kept = [cell((1, 2)*i, old if i % 2 else inverse(old)) for i in range(4)]
    extended = cells + list(map(inverse, reversed(cells))) + kept
    assert [retract(w) for w in extended if retract(w)] == kept
    assert retract(word(*extended)) == word(*extended) == word(*kept)
    # Interleaved example: D = z_3 W_3^{-1}, cells [D^{-1}, z_3 r z_3^{-1}, D] -> W_3 r W_3^{-1}
    d_first = ds[0]
    interleaved = [inverse(d_first), cell((3,), old), d_first]
    target_w = cell(psi[3], old)
    assert word(*interleaved) == target_w
    assert [retract(w) for w in interleaved if retract(w)] == [target_w]
    assert retract(word(*interleaved)) == target_w
    for n in range(1, 8):
        s = 2*n+1
        fill = [{(a+b+c+j) % s for j in range(n)} for a, b, c in product(range(n), repeat=3)]
        kappa = Q(max(sum(i in row for row in fill) for i in range(s)), n*n)
        assert n*min(map(len, fill)) <= kappa*s
    for size in [1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512]:
        sides = [0]*size + [2*size]*size + [0]*(2*size)
        assert all(2*(i+1)-(2*i+1) == (2*i+1)-2*i == 1 for i in range(size))
        spokes = [i*i+1 for i in range(4*size)]
        cone = [x + spokes[j] - spokes[(j+1) % len(sides)] for j, x in enumerate(sides)]
        assert sum(cone) == sum(sides) == 2*size**2
        assert (len(cone) < 2*size**2) == (size > 2)
    print("T54.8    depth 6, four old cells, incidence, grid and cone through L=512 OK")


def bs12():
    def mul(x, y):
        return x[0]*y[0], x[0]*y[1]+x[1]

    def inv(x):
        return 1/x[0], -x[1]/x[0]

    a, b, unit = (Q(1), Q(1)), (Q(2), Q(0)), (Q(1), Q(0))
    conj = lambda x: mul(mul(b, x), inv(b))
    square = lambda x: mul(x, x)

    def check(left, right):
        assert left == right
        return left, right

    base = check(conj(a), square(a))
    assert base[0] != mul(square(a), a)
    for n in range(1, 13):
        proof = [base]
        sq = exp = base
        for _ in range(n-1):
            sq = check(*map(square, sq))
            mid = check(*map(conj, exp))
            assert mid[1] == sq[0]
            exp = check(mid[0], sq[1])
            proof += [sq, mid, exp]
        assert exp[0] == (Q(1), Q(2**n))
        proof.append(check(mul(mul(mul(exp[0], a), inv(exp[0])), inv(a)), unit))
        assert len(proof) == (2 if n == 1 else 3*n-1)
    assert len(proof) == 35 and 2*(2**n-1) == 8190
    print("T54.9    exact Aff(Q) all lines n=1..12, lengths 2..35 OK")


def terms(sign):
    for p in permutations(range(3)):
        parity = sum(a > b for a, b in combinations(p, 2)) % 2
        yield (p[0], 3+p[1], 6+p[2]), sign**parity


def symmetries():
    def dims(f):
        # Ordinary sorted triples give an independent basis without base-four codes.
        labels = list(combinations_with_replacement(range(9), 3))
        columns = []
        for i, j in product(range(9), repeat=2):
            col = [0]*len(labels)
            for triple, c in f:
                for k, index in enumerate(triple):
                    if index == i:
                        y = list(triple)
                        y[k] = j
                        col[labels.index(tuple(sorted(y)))] += c
            columns.append(col)
        vec = [sum(c for t, c in f if t == m) for m in labels]
        r, _ = eliminate(columns)
        s, _ = eliminate(columns + [vec])
        return 81 + int(any(vec)) - s, 81-r

    assert dims(list(terms(-1))) == (17, 16)
    assert dims(list(terms(1))) == (5, 4)
    assert dims([((i, i, i), 1) for i in range(9)]) == (1, 0)
    assert dims([]) == (81, 81)  # Zero has no extra line.
    print("T54.10a  exact Jacobian ranks 65,77,81 and stabilizer/kernel 17/16,5/4,1/0 OK")


def matmul(a, b):
    return [[sum(i*j for i, j in zip(r, c)) for c in zip(*b)] for r in a]


def perm3():
    def perm(v):
        return sum(prod(v[i] for i in t) for t, _ in terms(1))

    def seven(v):
        rows = [[0] + v[:3] + [0]*3]
        for i in range(3):
            identity = [int(i == j) for j in range(3)]
            rows.append([0] + identity + [v[6-i-j] if i != j else 0 for j in range(3)])
        for i in range(3):
            rows.append([v[6+i], 0, 0, 0] + [int(i == j) for j in range(3)])
        return rows

    x = lean_array("tiny")
    assert x == [1, -1, -1, -1, 1, 1, 1, -1, 2] and perm(x) == 0
    identity = lean_array("unitPoint")
    assert perm(identity) == 1
    for v in [x, identity] + [RNG.choices(range(-5, 6), k=9) for _ in range(30)]:
        assert eliminate(seven(v))[1] == perm(v)
    h, g = [[0]*9 for _ in x], [0]*9
    for t, _ in terms(1):
        for i, j, k in permutations(t):
            h[i][j] += x[k]
            if j < k:
                g[i] += x[j]*x[k]
    assert h == lean_array("H9") and eliminate(h) == (9, 128)
    l, u = map(lean_array, ("L9", "U9"))
    assert eliminate(l)[1] == 576 and eliminate(u)[1] == -73728
    assert matmul(l, [h[i] for i in [4, 3, 5, 1, 0, 2, 6, 7, 8]]) == u
    assert rank2(sum((a % 2) << i for i, a in enumerate(row)) for row in h) < 9
    assert all(sum(a*b for a, b in zip(row, x)) == 2*c for row, c in zip(h, g))
    assert sum(i*j for i, j in zip(x, g)) == 0
    for ell, k in product((-2, 1, 3), range(5)):
        mixed = [k*Q(ell)**(k-1)*i for i in g]
        padded = [[ell**k*v for v in row] + [m] for row, m in zip(h, mixed)] + [mixed+[0]]
        assert eliminate(padded)[0] == 9
    # At ell=0 and k=1 the gradient survives in the mixed block.
    assert eliminate([[0]*9+[v] for v in g] + [g+[0]])[0] == 2
    print("T54.10bc perm3=0, Hessian rank/det 9/128, LU, size 7, Euler, char 2 and ell=0 controls OK")


def koszul():
    four = range(4)
    coords = list(product(four, repeat=3))
    mm = {(a, b, c): int(a % 2 == b//2 and c == 2*(a//2)+b % 2) for a, b, c in coords}

    def flatten(t):
        return [[(p == i)*t[j, b, c] - (p == j)*t[i, b, c]
                 for p, b in product(four, repeat=2)]
                for i, j in combinations(four, 2) for c in four]

    m = flatten(mm)
    assert len(m) == 24 and len(m[0]) == 16 and eliminate(m)[0] == 16
    rows, cols = map(lean_array, ("minorRow", "minorCol"))
    minor = [[m[i][j] for j in cols] for i in rows]
    assert eliminate(minor) == (16, 1)
    assert eliminate([minor[1]] + minor[1:])[1] == 0
    total = dict.fromkeys(coords, 0)
    for r in range(1, 6):
        a, b, c = (RNG.choices(range(-4, 5), k=4) for _ in range(3))
        t = {(i, j, k): a[i]*b[j]*c[k] for i, j, k in coords}
        assert eliminate(flatten(t))[0] == 3
        total = {i: total[i]+t[i] for i in coords}
        assert eliminate(flatten(total))[0] <= 3*r < 16
    assert 3*5 < 16 <= 3*6
    print("T54.11   K1 24x16 rank 16, minor +1, rank-one 3, size five deficient, lower bound 6 OK")


def singular_pencils():
    # Leibniz expansion at the identity and at a corank-one diagonal matrix.
    for s in range(1, 6):
        for corank in (0, 1):
            h = [[0]*(s*s) for _ in range(s*s)]
            for p in permutations(range(s)):
                sign = (-1)**sum(i > j for i, j in combinations(p, 2))
                for i, j in permutations(range(s), 2):
                    if all(p[k] == k < s-corank for k in range(s) if k not in (i, j)):
                        h[s*i+p[i]][s*j+p[j]] += sign
            rank = eliminate(h)[0]
            if corank:
                assert rank <= 2*s
            elif s >= 3:
                assert rank > 2*s
    print("T54.10b  singular determinant Hessians s=1..5 and nonsingular controls OK")


def homogeneous():
    # Additional finite Stage 1 checks. Monomials are sorted tuples, coefficients mod 101.
    def rank101(rows):
        pivots = {}
        for row in rows:
            w = dict(row)
            while w:
                m = min(w)
                if m not in pivots:
                    pivots[m] = {k: v*pow(w[m], -1, 101) % 101 for k, v in w.items()}
                    break
                c = w[m]
                for k, v in pivots[m].items():
                    t = (w.get(k, 0)-c*v) % 101
                    if t:
                        w[k] = t
                    else:
                        w.pop(k, None)
        return len(pivots)

    def multiply(g, m):
        return {tuple(sorted(k+m)): v for k, v in g.items()}

    examples = [
        ([(1, 2), (3, 4), (13, 24)], 225, 0),
        ([(1, 2), (5, 3), (6, 4)], 225, 0),
        ([(1, 2), (53, 14), (56, 14)], 225, 1),
        ([(1, 2), (1, 3), (1, 4)], 226, 3)]
    for spec, fourth, sat in examples:
        gens = []
        for i, (left, right) in enumerate(spec):
            g = {(0, i+5): 1}
            for a, b in product(str(left), str(right)):
                g[tuple(sorted((int(a), int(b))))] = -1
            gens.append(g)
        basis = [list(combinations_with_replacement(range(8), d)) for d in range(5)]
        multiples = [[], []] + [[multiply(g, m) for g in gens for m in basis[d]] for d in range(3)]
        assert [len(basis[d])-rank101(multiples[d]) for d in range(1, 5)] == [8, 33, 96, fourth]
        enlarged = multiples[3] + [{(0,) + m: 1} for m in basis[2]]
        assert 33 - rank101(enlarged) + rank101(multiples[3]) == sat
    print("Extra    four homogeneous Hilbert checks mod 101, degree-two colon quotients 0,0,1,3 OK")


DECL = re.compile(r"^(private )?(abbrev|structure|inductive|def|lemma|theorem) ([\w.]+)")
ANCHOR = re.compile(r"\[([\w.]+)\]\(\.\./\.\./\.\./RhoFloor/Frontier/(Track54\w*\.lean)#L(\d+)\)")
NS = "RhoFloor.Frontier.Track54."
FORBIDDEN = ("sorry", "admit", "axiom ", "native_decide", "unsafe", "implemented_by",
             "extern ", "maxHeartbeats", "maxRecDepth", "linter.")


def inventory():
    decls = {}
    for name, source in SRC.items():
        for i, line in enumerate(source.splitlines(), 1):
            match = DECL.match(line)
            if match:
                assert match[3] not in decls
                decls[match[3]] = (name, i, bool(match[1]), match[2])
    return decls


def checks():
    assert len(FILES) == 5
    for name, expected in STAGE1.items():
        assert sha256((HERE/name).read_bytes()).hexdigest() == expected, name
    for p in FILES + [p for p in HERE.rglob("*") if p.is_file()]:
        assert b"file:" + b"//" not in p.read_bytes().lower(), p
    decls = inventory()
    public = {n for n, (_, _, private, _) in decls.items() if not private}
    status = (HERE/"TRACK54_LEAN_STATUS.md").read_text()
    imports = {"Mathlib", "RhoFloor.NaturalProofs", "RhoFloor.ComplexityBridge",
               "RhoFloor.Cat0TrivalentTransfers"} | {"RhoFloor.Frontier." + p.stem for p in FILES}
    for name, src in SRC.items():
        assert all(t.lower() not in src.lower() for t in FORBIDDEN), name
        assert set(re.findall(r"^(?:public )?import (\S+)", src, re.M)) <= imports
        assert len(src.splitlines()) < 1500 and src.endswith("\n")
        names = {k for k, v in decls.items() if v[0] == name}
        row = f"| {name} | {len(src.splitlines())} | {len(names)} | {len(names & public)} |"
        assert row in status and sha256(src.encode()).hexdigest() in status, name
    master = SRC["Track54.lean"].split(":=\n  ⟨@")[-1]
    used = set(re.findall(r"[\w.]+", master)) & decls.keys()
    assert len(used) == 45 and "gateIdeal_quotient_equiv" in used
    for doc in ("BRIEF.md", "PROOF_DRAFT.md", "TRACK54_LEAN_STATUS.md"):
        text = (HERE/doc).read_text()
        links = ANCHOR.findall(text)
        assert len(links) == text.count(".lean#L")
        for n, filename, line in links:
            assert decls[n][:2] == (filename, int(line)), (doc, n, line)
        linked = {n for n, _, _ in links}
        assert (used | {"track54_master_capstone"}) <= linked, (doc, used-linked)
        if doc.startswith("TRACK"):
            assert linked == set(decls)
        else:
            assert all("WL54."+str(i) in text for i in range(1, 5))
    assert sum(len(s.splitlines()) for s in SRC.values()) == 2528
    assert len(decls) == 273 and len(public) == 263
    print(f"Sources  3/3 Stage 1 hashes, five modules, {len(decls)} declarations ({len(public)} public),"
          " 45 conjuncts, anchors and hygiene OK")
    transcript = status.split("## Public dependency transcript\n")[1].split("~~~text\n")[1].split("\n~~~")[0]
    assert "warning:" not in status and "error:" not in status
    assert "Build completed successfully" in status
    entries = {}
    for line in transcript.replace("\n ", " ").splitlines()[1:]:
        m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^]]*)\])", line)
        assert m and m[1] not in entries, line
        entries[m[1]] = set(m[2].split(", ")) if m[2] else set()
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    assert len(entries) == 513 and {NS+n for n in public} <= entries.keys()
    assert entries[NS+"track54_master_capstone"] == allowed
    assert all(a <= allowed for a in entries.values())
    assert [sum(len(a) == n for a in entries.values()) for n in range(4)] == [123, 51, 84, 255]
    print(f"Audit    {len(entries)} distinct public names, dependency subsets OK")


if __name__ == "__main__":
    shape()
    homogeneous()
    gf32()
    wires()
    truth_tables()
    geometry()
    bs12()
    symmetries()
    singular_pencils()
    perm3()
    koszul()
    checks()
