#!/usr/bin/env python3
"""Independent finite checks for Track 79. Uses only the standard library."""
import ast
import math
import re
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations, product
from operator import xor
from pathlib import Path

HERE = Path(__file__).resolve()
CONTROLS = []


def check(test, message):
    if not test:
        raise AssertionError(message)


def reject(name, test):
    try:
        check(test, name)
    except AssertionError:
        CONTROLS.append(name)
    else:
        raise AssertionError("mutation survived: " + name)


def parity(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2*x


def killer(x):
    gates = [(32, 1, 55, 1), (82, 0, 115, 1), (197, 1, 249, 0), (276, 0, 163, 0)]
    for i, (a, s, b, t) in enumerate(gates, 6):
        x |= ((parity(a & x) ^ s) & (parity(b & x) ^ t)) << i
    return parity(x & 1016)


def walsh(row):
    a = row.copy()
    m = 1
    while m < len(a):
        for i in range(len(a)):
            if not (i & m):
                a[i], a[i+m] = a[i]+a[i+m], a[i]-a[i+m]
        m *= 2
    return a


def moments(f):
    n = len(f)
    r = range(n)
    phase = list(map(sign, f))
    l1 = fourth = derivative = cubes = 0
    for a in r:
        d = [sign(f[x] ^ f[x ^ a]) for x in r]
        spectrum = walsh(d)
        derivative += sum(map(abs, spectrum))
        for b in r:
            val = sum(phase[x] * phase[x ^ a] * sign(parity(b & x)) for x in r)
            check(val == spectrum[b], "Weyl vs Walsh")
            check(not (parity(a & b) and val), "skew expectation")
            l1 += abs(val)
            fourth += val**4
            cubes += sum(d[x] * d[x ^ b] for x in r)**2
    moment = Fraction(fourth, n**5)
    u8 = Fraction(cubes, n**4)
    check(moment == u8 and l1 == derivative, "moment and Pauli L1")
    check(math.isclose(-math.log2(moment), -8*math.log2(float(u8)**(1/8)),
                       abs_tol=1e-13), "logarithms")
    check(u8 >= Fraction(n-2*sum(f), n)**8, "mean bound")
    return u8, Fraction(l1, n*n)


def quantum():
    f = [killer(x) for x in range(64)]
    moment, norm = moments(f)
    check(sum(f) == 32 and moment >= Fraction(1, 2**12), "four-gate ceiling")
    check(max(i.bit_count() for i, c in enumerate(mobius(f)) if c) == 5, "killer degree")
    reject("extra normalization", moment / 64 == moment)
    print(f"MC4_KILLER_6 U3^8={moment} D={norm} M2={-math.log2(moment):.12f}")
    check(moments([0]*8) == (1, 1), "constant phase")
    check(moments([0]*7+[1])[0] == Fraction(11, 32), "CCZ")
    f3, target = [], []
    for x in range(64):
        u, v, a, b = int(x & 3 == 3), int(x & 12 == 12), x >> 4 & 1, x >> 5
        f3.append((u ^ a) & (v ^ b))
        target.append(u*a ^ v*b)
    transformed = [sum(sign(f3[(x & 15) + 16*z] ^ parity(z & (x >> 4)))
                       for z in range(4)) for x in range(64)]
    expected = [2*sign(t) for t in target]
    check([h * sign(int(x >= 48)) for x, h in enumerate(transformed)] == expected, "CZ HH")
    reject("drop CZ", transformed == expected)
    check(moments(f3)[0] == moments(target)[0] == Fraction(11, 32)**2, "jump moment")
    check(max(i.bit_count() for i, c in enumerate(mobius(f3)) if c) == 4, "f3 degree")
    # Check both obstructions to a three-gate circuit on six essential bits.
    derivatives = [[target[x] ^ target[x ^ a] for x in range(64)] for a in range(64)]
    check(all(len(set(row)) == 2 for row in derivatives[1:]), "essential inputs")
    check(all(any(row[x] == row[x ^ b] for x in range(64))
              for row in derivatives for b in range(64)), "no constant-one second difference")
    print("CZ HH: 64/64 amplitudes, U3^8=121/1024, double-CCZ derivative tests passed")


def field(n, modulus):
    q = 1 << n
    r = range(q)

    def mul(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return out

    m = [[mul(a, b) for b in r] for a in r]
    inv = [0] + [m[x].index(1) for x in range(1, q)]
    tr = []
    fibers = [[] for _ in r]
    for x in r:
        t = 0
        for _ in range(n):
            t = m[t][t] ^ x
        check(t in (0, 1), "absolute trace")
        tr.append(t)
        fibers[m[x][x] ^ x].append(x)
    check(all(len(fibers[t]) == 2*(1-tr[t]) for t in r), "Artin-Schreier weights")
    k = [sum(sign(tr[m[u][x] ^ inv[x]]) for x in range(1, q)) for u in r]
    count = 0
    for a in range(1, q):
        for b in r:
            s = sum(sign(tr[inv[x ^ a] ^ inv[x] ^ m[b][x]]) for x in r)
            if tr[m[a][b]]:
                check(s == 0, "forbidden frequency")
            for c in fibers[m[a][b]]:
                terms = sum(k[m[m[z][z]][inv[a]]] for z in (c, c ^ 1))
                check(s == 2*sign(tr[inv[a]]) + terms, "Kloosterman split")
                if count == 0:
                    reject("omit poles GF(2^%d)" % n, s == terms)
                count += 1
    check(count == q*(q-1), "both roots")
    print(f"GF(2^{n}): {count} splits including b=0, all a != 0")


def mm(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def tensor(a, b):
    return tuple(tuple(x*y for x in u for y in v) for u in a for v in b)


def combine(a, b, scale=1):
    return tuple(tuple(x + scale*y for x, y in zip(u, v)) for u, v in zip(a, b))


def games():
    bits = range(2)
    chsh = [sum(a[x] ^ b[y] == x*y for x, y in product(bits, repeat=2))
            for a, b in product(product(bits, repeat=2), repeat=2)]
    check(len(chsh) == 16 and max(chsh) == 3, "CHSH local")
    check(all((x & y) == x*y for x, y in product(bits, repeat=2)), "CHSH signal")
    reject("erase message", all(0 == x*y for x, y in product(bits, repeat=2)))
    i = ((1, 0), (0, 1))
    x = ((0, 1), (1, 0))
    z = ((1, 0), (0, -1))
    eye = tensor(i, i)
    neg = tuple(tuple(-a for a in row) for row in eye)
    # Bob's observables multiplied by sqrt(2), hence all arithmetic is integral.
    u, v = tensor(i, combine(z, x)), tensor(i, combine(z, x, -1))
    check(mm(u, u) == mm(v, v) == combine(eye, eye), "CHSH settings")
    beta = combine(mm(tensor(z, i), combine(u, v)), mm(tensor(x, i), combine(u, v, -1)))
    bell = ((1,), (0,), (0,), (1,))
    check(mm(beta, bell) == ((4,), (0,), (0,), (4,)), "Tsirelson saturation")
    rows = list(product([w for w in product(bits, repeat=3) if sum(w) % 2 == 0], repeat=3))
    cols = [(u, v, tuple(1-t for t in w)) for u, v, w in rows]
    cells = list(product(range(3), repeat=2))
    check(max(sum(a[r][c] == b[c][r] for r, c in cells) for a in rows for b in cols) == 8,
          "square classical")
    for r, c in cells:
        msg, flag = int(r == 2), int(c == 2)
        reply = (msg*flag, 0, (1 ^ msg)*flag)
        check(reply[r] == 0 and sum(reply) == flag, "square signal")
    xx, zz = tensor(x, x), tensor(z, z)
    yy = mm(neg, mm(xx, zz))
    grid = [(tensor(x, i), tensor(i, x), xx), (tensor(i, z), tensor(z, i), zz),
            (tensor(x, z), tensor(z, x), yy)]
    for r, c in cells:
        a = grid[r][c]
        check(a == tuple(zip(*a)) and mm(a, a) == eye, "square observables")
        check(sum(t*t for row in a for t in row) == 4, "entangled correlation")
    for j, line in enumerate(grid + list(zip(*grid))):
        check(all(mm(a, b) == mm(b, a) for a, b in combinations(line, 2)), "commutators")
        check(reduce(mm, line) == (neg if j == 5 else eye), "square signs")
    reject("wrong YY sign", mm(mm(xx, zz), mm(xx, zz)) == neg)
    print("CHSH: 16 local, 3/4, 2 sqrt(2), signal 4/4; square: 4096 local, 8/9, Pauli and signal 9/9")


def sumcheck():
    q = 7

    def ev(coeffs, x):
        return sum(a * x**i for i, a in enumerate(coeffs)) % q

    def verify(claim, first, second, x, y):
        return (len(first) <= 3 and len(second) <= 2
                and (ev(first, 0) + ev(first, 1) - claim) % q == 0
                and (ev(second, 0) + ev(second, 1) - ev(first, x)) % q == 0
                and (ev(second, y) - (x*x + y)) % q == 0)

    true = sum(x*x + y for x, y in product(range(2), repeat=2))
    honest, false = (1, 0, 2), (1, -2, 3)
    wins = 0
    for x in range(q):
        t = (x+1) % q
        if 2*t % q == 1:
            t = 0
        scale = (ev(false, x) - ev(honest, x)) * pow(1-2*t, -1, q) % q
        second = (x*x-scale*t, 1+scale)
        for y in range(q):
            check(verify(true, honest, (x*x, 1), x, y), "completeness")
            wins += verify(true-1, false, second, x, y)
    check(wins == 19 and Fraction(wins, q*q) <= Fraction(3, q), "soundness")
    reject("alter claim", verify(true-1, honest, (0, 1), 0, 0))
    # X^3-X agrees on the Boolean cube and at challenge zero.
    reject("degree overflow", verify(true, (1, -1, 2, 1), (0, 1), 0, 0))
    print("Sum-check F7 degrees (2,1): honest 49/49, adaptive false claim 19/49 <= 3/7")


def charts(n, k):
    """Generate every normalized frame, taking each minor by independence."""
    edges = list(combinations(range(n), k))
    cones = {0}

    def independent(rows):
        span = {0}
        for v in rows:
            if v in span:
                return False
            span |= {v ^ w for w in span}
        return True

    for pivot in edges:
        rest = [i for i in range(n) if i not in pivot]
        for free in product(range(1 << k), repeat=n-k):
            row = dict(zip(rest, free))
            row.update({i: 1 << j for j, i in enumerate(pivot)})
            cones.add(sum(1 << j for j, edge in enumerate(edges)
                          if independent(row[i] for i in edge)))
    return cones


def circuit(n, k, word):
    edges = list(combinations(range(n), k))
    bits = {s: word >> i & 1 for i, s in enumerate(edges)}
    cost = 0

    def gate(x, y):
        nonlocal cost
        cost += 1
        return x & y

    left = 1
    flags = {}
    for i, e in enumerate(edges[:-1]):
        hit = gate(left, bits[e]) if i else bits[e]
        left ^= hit
        flags[e] = hit
    flags[edges[-1]] = left
    selector = [[0]*n for _ in range(k)]
    pair = {}
    for e, bit in flags.items():
        for j, v in enumerate(e):
            selector[j][v] ^= bit
        pair[e[1:]] = pair.get(e[1:], 0) ^ bit
    pred = dict.fromkeys(edges, 0)
    if k == 2:
        a, b = selector
        u, v = [0]*n, [0]*n
        for i, j in edges:
            u[j] ^= gate(a[i], bits[i, j])
        for i in range(1, n):
            for j in range(n):
                if i != j:
                    v[j] ^= gate(b[i], bits[tuple(sorted((i, j)))])
        for i in range(1, n):
            for j in range(n):
                if i != j:
                    pred[tuple(sorted((i, j)))] ^= gate(u[i], v[j])
    else:
        a, b, c = selector
        u, v, w = [0]*n, [0]*n, [0]*n
        rest = range(1, n)
        slab = [[0]*n for _ in range(n)]
        for h, i, j in edges:
            slab[i][j] ^= gate(a[h], bits[h, i, j])
        for i, j in permutations(rest, 2):
            val = slab[min(i, j)][max(i, j)]
            v[j] ^= gate(c[i], val)
            w[j] ^= gate(b[i], val)
        for i, j in combinations(rest, 2):
            for h in range(n):
                if h != i and h != j:
                    u[h] ^= gate(pair[i, j], bits[tuple(sorted((h, i, j)))])
        for i, j in combinations(rest, 2):
            cross = gate(v[i], w[j]) ^ gate(v[j], w[i])
            for h in range(n):
                if h != i and h != j:
                    pred[tuple(sorted((h, i, j)))] ^= gate(cross, u[h])
    tests = [1 ^ bits[e] ^ pred[e] for e in edges]
    accepted = reduce(gate, tests)
    return accepted, cost


def mobius(values):
    out = bytearray(values)
    for b in range((len(out)-1).bit_length()):
        m = 1 << b
        for i in range(len(out)):
            if i & m:
                out[i] ^= out[i ^ m]
    return out


def grass():
    for k, n in [(2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5)]:
        cone = charts(n, k)
        m = math.comb(n, k)
        exact = 7*m-2*n-1 if k == 2 else 9*m+2*math.comb(n-1, 2)-3
        bound = 7*m-7 if k == 2 else 9*m+(3*n*n-n-28)//2
        check(exact <= bound, "advertised cost")
        for x in range(1 << m):
            yes, count = circuit(n, k, x)
            check(yes == (x in cone) and count == exact, "pivot reconstruction")
        table = bytearray(int(i in cone) for i in range(1 << m))
        degree = max(i.bit_count() for i, b in enumerate(mobius(table)) if b)
        check(degree <= m-n and (k == 3 or degree == m-n), "degree")
        check(0 in cone and all(1 << j in cone for j in range(m)), "greedy path")
        reject(f"undercount Gr({k},{n})", count <= exact-1)
        print(f"Gr({k},{n}): {len(cone)}/{1<<m} accepted, degree={degree}, AND={count}<={bound}")
    # Truth tables reached by an affine product and an arbitrary affine tail.
    affine = [sum((parity(a & x) ^ b) << x for x in range(16))
              for a, b in product(range(16), range(2))]
    one = {(a & b) ^ c for a, b, c in product(affine, repeat=3)}
    tests = [sum(1 << j for j in e) for e in combinations(range(4), 2)]
    high = [j for j in range(16) if j.bit_count() > 2]
    compiled = [circuit(4, 2, w) for w in range(64)]
    table = bytearray(1 << 16)
    for word in range(1 << 16):
        anf = mobius((word >> i) & 1 for i in range(16))
        p = sum(anf[t] << j for j, t in enumerate(tests))
        ok, cost = compiled[p]
        for j in high:
            ok &= 1 ^ anf[j]
            cost += 1
        check(cost <= 16+6*6-4-8 and ok == (word in one), "total MCSP")
        table[word] = ok
    degree = max(i.bit_count() for i, b in enumerate(mobius(table)) if b)
    check(degree == 7, "total degree")
    # AND of four variables has zero quadratic data and a nonzero residual.
    reject("omit residual", bool(compiled[0][0]) == ((1 << 15) in one))
    print(f"MCSP(4,1): {len(one)}/65536 accepted, degree={degree}, AND={cost}<=40")


def buddy():
    graphs = [("K3", 3, list(combinations(range(3), 2))),
              ("C5", 5, [(j, (j+1) % 5) for j in range(5)]),
              ("K4", 4, list(combinations(range(4), 2)))]
    for name, n, edges in graphs:
        required = [(j, j+n) for j in range(n)] + edges
        query = {0: 0, **{1 << j: 0 for j in range(2*n)}}
        query.update({(1 << i) + (1 << j): 1 for i, j in required})
        check(len(query) == 3*n + len(edges) + 1, "distinct queries")
        good = {c for c in product(range(1, 4), repeat=n) if all(c[i] != c[j] for i, j in edges)}
        # Polarity fixes the affine tail after the origin and all unit queries.
        valid = set()
        for c in product(range(4), repeat=n):
            mates = [[t for t in range(4) if (v & 1)*(t >> 1) ^ (v >> 1)*(t & 1)] for v in c]
            for d in product(*mates):
                a = sum((v & 1) << j for j, v in enumerate(c+d))
                b = sum((v >> 1) << j for j, v in enumerate(c+d))
                if all(((parity(a & x) & parity(b & x)) ^ parity(a & b & x)) == y
                       for x, y in query.items()):
                    valid.add(c)
        check(valid == good, "reduction both ways")
        print(f"{name}: {2*n} bits, {len(query)} queries, {len(good)} colorings")
    reject("K4 completion", bool(valid))


def cubic_boundary():
    # Lexicographic Plücker mask 507. On five bits this is a decomposable
    # cubic with no affine restriction to a hyperplane.
    edges = [sum(1 << i for i in e) for e in combinations(range(5), 3)]
    check(507 in charts(5, 3), "decomposable counterexample")
    truth = sum((sum((507 >> i) & 1 for i, e in enumerate(edges) if x & e == e) % 2) << x
                for x in range(32))
    affine = [sum((parity(a & x) ^ b) << x for x in range(32))
              for a, b in product(range(32), range(2))]
    faces = [m for m in affine if m.bit_count() == 16]
    check(len(faces) == 62 and all((truth ^ a) & m for a in affine for m in faces),
          "no affine hyperplane restriction")
    print("Pure cubic 507: decomposable, no affine restriction on 62 hyperplanes")


def orbit(start):
    edges = list(combinations(range(6), 3))
    # A cycle and a transposition generate permutations. One elementary
    # transvection and its conjugates then generate GL(6,2).
    def lookup(move):
        cols = []
        for edge in edges:
            col = 0
            for triple in product(*(move[i] for i in edge)):
                if len(set(triple)) == 3:
                    col ^= 1 << edges.index(tuple(sorted(triple)))
            cols.append(col)
        return [[reduce(xor, (cols[j+h] for j in range(10) if mask >> j & 1), 0)
                 for mask in range(1024)] for h in (0, 10)]

    maps = [lookup([(1,), (2,), (3,), (4,), (5,), (0,)]),
            lookup([(1,), (0,), (2,), (3,), (4,), (5,)]),
            lookup([(0, 1), (1,), (2,), (3,), (4,), (5,)])]
    seen = bytearray(1 << 20)
    seen[start] = 1
    stack = [start]
    while stack:
        x = stack.pop()
        for lo, hi in maps:
            y = lo[x & 1023] ^ hi[x >> 10]
            if not seen[y]:
                seen[y] = 1
                stack.append(y)
    return seen


def cubics():
    tan, hyp, ell = 16513, 524289, 83496
    triples = list(combinations(range(6), 3))
    for x in product(range(2), repeat=6):
        a, b, c, d, e, f = x
        active = sum((x[i]*x[j]*x[k]) << h for h, (i, j, k) in enumerate(triples))
        q, r, shift = a*e ^ b*f, a*b, c ^ e ^ f
        check(q*r == r*(e ^ f), "Koszul relation")
        check((q ^ shift)*(r ^ d) == parity(active & tan) ^ shift*d, "tan program")
        check(a*b*c ^ d*e*f == parity(hyp & active), "hyp code")
        s = (a ^ d)*(b ^ e)
        check((a*b ^ s)*c ^ (d*e ^ s)*f == parity(ell & active), "ell program")
    decomposable = charts(6, 3)
    check(len(decomposable) == 1396, "Grassmannian 3,6")
    check(all(i in decomposable for i in (1, 128, 16384)) and tan == 1 ^ 128 ^ 16384,
          "three summands")
    reject("rank two tan", any((tan ^ i) in decomposable for i in decomposable))
    seen = orbit(ell)
    check(sum(seen) == 166656, "ell orbit size")
    masks = {i for i, b in enumerate(mobius(seen)) if b}
    src = (HERE.parents[3] / "RhoFloor/Frontier/Track79Arf.lean").read_text(encoding="utf-8")
    for degree, name, size in [(5, "quintics", 120), (6, "sextics", 240)]:
        body = src.split("def " + name + " : List ℕ := [", 1)[1].split("]", 1)[0]
        lean = list(map(int, re.findall("[0-9]+", body)))
        check(lean == sorted(m for m in masks if m.bit_count() == degree)
              and len(lean) == size, "exact Lean polynomial support")
    check(len(masks) == 360, "ANF support")
    reject("homogeneous sextic", all(m.bit_count() == 6 for m in masks))
    for code, expected in [(tan, (0, 0)), (hyp, (1, 0)), (ell, (1, 1))]:
        phi = sum((code >> i & 1) * (code >> (19-i) & 1) for i in range(10)) % 2
        arf = sum(code & m == m for m in masks) % 2
        check((phi, arf) == expected and seen[code] == arf, "Klein and Arf")
    print("tan rank 3; (Phi2,I6) tan=00 hyp=10 ell=11; GL orbit=166656; all 1048576 inputs, ANF 120+240")


def main():
    quantum()
    field(6, 0x43)
    field(7, 0x83)
    games()
    sumcheck()
    grass()
    buddy()
    cubic_boundary()
    cubics()
    tree = ast.parse(HERE.read_text(encoding="utf-8"))
    defined = {f.name for f in tree.body if isinstance(f, ast.FunctionDef)}
    used = {node.func.id for node in ast.walk(tree)
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
    check(not defined - used, f"unused functions: {defined-used}")
    check(len(CONTROLS) == len(set(CONTROLS)) == 18, "negative control count")
    print(f"PASS: {len(CONTROLS)} mutations rejected, {len(defined)} top-level functions, 0 unused")


if __name__ == "__main__":
    main()
