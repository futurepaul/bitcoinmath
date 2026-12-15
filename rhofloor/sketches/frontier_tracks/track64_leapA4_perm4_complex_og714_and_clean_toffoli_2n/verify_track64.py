#!/usr/bin/env python3
"""Independent, exact Track 64 finite checks. No Stage 1 imports."""
import ast
import hashlib
import itertools as it
from collections import Counter
from fractions import Fraction
from math import isqrt, prod
from pathlib import Path
from random import Random


def require(ok, what):
    if not ok:
        raise ValueError(what)


def rejected(test, name):
    try:
        test()
    except ValueError as exc:
        require(str(exc) == name, f"wrong failure for {name}")
        return
    raise AssertionError(f"accepted mutation {name}")


def reachable(source):
    tree = ast.parse(source)
    funcs = {node.name: node for node in tree.body if isinstance(node, ast.FunctionDef)}
    roots = [node for node in tree.body if not isinstance(node, ast.FunctionDef)]
    todo = roots[:]
    seen = set()
    while todo:
        for node in ast.walk(todo.pop()):
            if isinstance(node, ast.Name) and node.id in funcs and node.id not in seen:
                seen.add(node.id)
                todo.append(funcs[node.id])
    require(seen == set(funcs), "unreachable helper")
    return len(seen)


def rank(rows, modulus):
    """Incremental row basis over a prime field."""
    pivots = {}
    for row in rows:
        a = list(row)
        for i, x in enumerate(a):
            if x % modulus == 0:
                continue
            if i not in pivots:
                inv = pow(x, -1, modulus)
                pivots[i] = [z * inv % modulus for z in a]
                break
            a = [(z - x * b) % modulus for z, b in zip(a, pivots[i])]
    return len(pivots)


def hilbert(det):
    """Expand every derivative space over Q, keeping just a basis at each step."""
    n = 5 if det else 3
    polynomial = {}
    for p in it.permutations(range(n)):
        inv = sum(a > b for a, b in it.combinations(p, 2))
        variables = tuple(n*i + j for i, j in enumerate(p))
        polynomial[variables if det else variables + (9, 9)] = (-1)**inv if det else 1
    basis = [polynomial]
    dims = []
    while basis:
        dims.append(len(basis))
        pivots = {}
        for f in basis:
            derivatives = {}
            for term, coeff in f.items():
                for i, var in enumerate(term):
                    df = derivatives.setdefault(var, Counter())
                    df[term[:i] + term[i+1:]] += coeff
            for df in derivatives.values():
                while df:
                    lead = min(df)
                    c = df[lead]
                    if lead not in pivots:
                        pivots[lead] = {t: Fraction(x, c) for t, x in df.items()}
                        break
                    for t, x in pivots[lead].items():
                        df[t] -= c*x
                        if not df[t]:
                            del df[t]
        basis = list(pivots.values())
    return dims


def fourier_check(point, p):
    terms = [tuple(4*i+j for i, j in enumerate(s)) for s in it.permutations(range(4))]
    require(sum(prod(point[i] for i in m) for m in terms) % p == 0, "permanent")
    g = [0]*16
    h = [[0]*16 for _ in range(16)]
    for m in terms:
        for i in m:
            g[i] += prod(point[k] for k in m if k != i)
            for j in m:
                if i != j:
                    h[i][j] += prod(point[k] for k in m if k not in (i, j))
    require(all(x % p for x in g), "smoothness")
    require(rank(h, p) == 16, "Hessian")
    support = [(i, j) for i in range(16) for j in range(16) if h[i][j] % p]
    require(len(support) == 80 and all((sum(divmod(i, 4))+sum(divmod(j, 4))) % 2 == 0
                                      for i, j in support), "parity blocks")

    def dot(x, y):
        return sum(a*b for a, b in zip(x, y)) % p

    def combine(weights, vectors):
        return [dot(weights, column) for column in zip(*vectors)]

    def form(x, y):
        return dot(x, [dot(row, y) for row in h])

    # Remove the radial direction by setting the last entry to zero.
    tangent = [[-g[i]*pow(g[0], -1, p) % p] + [int(i == j) for j in range(1, 16)]
               for i in range(1, 15)]
    require(rank([point]+tangent, p) == 15 and all(dot(g, v) == 0 for v in tangent),
            "tangent complement")
    rng = Random(400064)
    # Hyperbolic splitting by finding a null vector in a random secant.
    # Square roots via a lookup in the order-32 subgroup.
    q = (p-1)//32
    nu = next(x for x in range(2, p) if pow(x, (p-1)//2, p) != 1)
    roots = {pow(nu, 2*i*q, p): pow(nu, i*q, p) for i in range(16)}

    def isotropic(space):
        for _ in range(512):
            a, b = [combine([rng.randrange(p) for _ in space], space) for _ in range(2)]
            aa, ab, bb = form(a, a), form(a, b), form(b, b)
            delta = (ab*ab-aa*bb) % p
            if not bb or not delta or pow(delta, q, p) not in roots:
                continue
            root = pow(delta, (q+1)//2, p) * pow(roots[pow(delta, q, p)], -1, p) % p
            e = combine([bb, root-ab], [a, b])
            if form(e, b):
                f = combine([pow(form(e, b), -1, p)], [b])
                return e, combine([1, -form(f, f)*pow(2, -1, p)], [f, e])
        raise ArithmeticError("no isotropic vector")

    left, right = [], []
    for _ in range(7):
        e, f = isotropic(tangent)
        left.append(e)
        right.append(f)
        tangent = [combine([1, -form(v, f), -form(v, e)], [v, e, f]) for v in tangent]
    basis = left+right
    require(all(form(x, y) == int(abs(i-j) == 7) for i, x in enumerate(basis)
                for j, y in enumerate(basis)), "hyperbolic basis")
    # Differentiate the coefficient of t^3 in Perm(A+t*v) at 84 directions.
    # These are evaluations of the jet, not the probe's polarization coordinates.
    ranks = []
    for _ in range(2):
        rows = []
        for triple in it.combinations_with_replacement(range(7), 3):
            alpha = [triple.count(i) for i in range(7)]
            v = combine(alpha, left)
            grad = [0]*16
            for m in terms:
                for i, j in it.permutations(m, 2):
                    grad[j] += point[i]*prod(v[k] for k in m if k != i and k != j)
            dual = [dot(grad, y) for y in right]
            rows.append([alpha[i]*dual[j]-alpha[j]*dual[i]
                         for i, j in it.combinations(range(7), 2)])
        ranks.append(rank(rows, p))
        left[0], right[0] = right[0], left[0]
    require(ranks == [21, 21], "spinor ranks")
    return ranks


def field_power(x, n, exponent):
    """Carryless exponentiation with polynomial long division."""
    def mul(a, b):
        z = 0
        for j in range(n):
            if (b >> j) & 1:
                z ^= a << j
        while z.bit_length() > n:
            z ^= {7: 0x83, 8: 0x11b}[n] << (z.bit_length()-1-n)
        return z
    result = 1
    for digit in bin(exponent)[2:]:
        result = mul(result, result)
        if digit == '1':
            result = mul(result, x)
    return result


def rotate(x, n, amount):
    return ((x << amount) | (x >> (n-amount))) % (1 << n)


def aes(x):
    y = field_power(x, 8, 254)
    return 0x63 ^ y ^ rotate(y, 8, 1) ^ rotate(y, 8, 2) ^ rotate(y, 8, 3) ^ rotate(y, 8, 4)


def check_permutation(table):
    require(sorted(table) == list(range(len(table))), "bijection")
    require(sum(a > b for a, b in it.combinations(table, 2)) % 2 == 0, "parity")


def planes(n):
    # Reduced echelon bases, taking the most significant pivot first.
    for a in range(1, 1 << n):
        for b in range(1, 1 << (a.bit_length()-1)):
            if not a & (1 << (b.bit_length()-1)):
                yield a, b


def bitrank(rows):
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return len(basis)


def transform(mask, n):
    """Walsh-free binary ANF transform of a packed truth table."""
    for i in range(n):
        k = 1 << i
        low = ((1 << (1 << n))-1) // ((1 << k)+1)
        mask ^= (mask & low) << k
    return mask


def audit(table, n):
    check_permutation(table)
    size = 1 << n
    indices = range(size)
    pairs = list(it.combinations(range(n), 2))
    bits = [1 << i for i in range(n)]
    signals = [sum(((m & y).bit_count() % 2) << x for x, y in enumerate(table)) for m in indices]
    # First moments from the ANF coefficients of degree n-1. Use the
    # full inverse dictionary instead of solving a matrix per candidate.
    def top(poly):
        return sum(((poly >> (size-1-i)) & 1)*i for i in bits)
    correction = {top(transform(mask, n)): mask for mask in signals}
    require(len(correction) == size, "moment map")

    def corrected(mask):
        return mask ^ correction[top(transform(mask, n))]

    def matrix(mask):
        poly = transform(corrected(mask), n)
        require(not (poly >> (size-1)) and not top(poly), "moment correction")
        return sum(((poly >> (size-1-(1 << i)-(1 << j))) & 1) << k
                   for k, (i, j) in enumerate(pairs))

    def rows(jet):
        row = [0]*n
        for k, (i, j) in enumerate(pairs):
            if jet >> k & 1:
                row[i] |= 1 << j
                row[j] |= 1 << i
        return row

    products = [(a, b, signals[a] & signals[b]) for a, b in planes(n)]
    jets = [(a, b, tt, matrix(tt)) for a, b, tt in products]
    hist = Counter(bitrank(rows(j)) for _, _, _, j in jets)
    require(len(jets) == (size-1)*(size-2)//6, "plane count")
    require(min(hist) >= 4, "single product hit")
    if n == 7:
        require(hist == {4: 453, 6: 2214}, "seven-bit histogram")
        return sorted(hist.items()), None
    require(hist == {4: 209, 6: 6058, 8: 4528}, "AES histogram")
    blades = {0: (0, 0)}
    for u, v in planes(n):
        m = sum((((u >> i & v >> j) ^ (u >> j & v >> i)) & 1) << k
                for k, (i, j) in enumerate(pairs))
        blades[m] = u, v
    require(len(blades) == 10796, "blade count")
    hits = {}
    # All XORs of distinct two-planes cover quadratic candidates.
    # Splitting each quadratic into two products is nonunique.
    for i, (_, _, mask, j) in enumerate(jets):
        for _, _, other, k in jets[:i]:
            if j ^ k in blades:
                q = corrected(mask ^ other)
                if q:
                    hits[q] = j ^ k

    # Cubics are (d+delta)*a*b + d*c modulo affine outputs.
    # For each d enumerate the coset of d*c using its seven free bits.
    ones = (1 << size)-1
    cubic = 0
    for d in range(1, size):
        pivot = d.bit_length()-1
        yd = signals[d]
        coset = {matrix(yd & signals[c]): yd & signals[c]
                 for c in indices if not c & (1 << pivot)}
        require(len(coset) == 128, "coset size")
        # Project onto a complement
        # by eliminating seven pivots.
        pivots = {}
        for j in coset:
            y = j
            for i, b in pivots.items():
                if y >> i & 1:
                    y ^= b
            if y:
                pivots[y.bit_length()-1] = y

        def project(j):
            for i, b in pivots.items():
                if j >> i & 1:
                    j ^= b
            return j

        targets = {}
        for blade in blades:
            targets.setdefault(project(blade), []).append(blade)
        for a, b, ab, jab in jets:
            if (a | b) >> pivot & 1:
                continue
            dab = yd & ab
            jd = matrix(dab)
            for r, jr in ((dab, jd), (dab ^ ab, jd ^ jab)):
                cubic += len(coset)
                for blade in targets.get(project(jr), ()):
                    q = corrected(r ^ coset[jr ^ blade])
                    require(q != 0 and q != ones, "affine cubic")
                    hits[q] = blade
    require(cubic == 255*2667*2*128, "cubic count")
    low_degree = sum(1 << i for i in indices if i.bit_count() <= n-6)
    for q, blade in hits.items():
        require(matrix(q) == blade and corrected(q) == q, "blade witness")
        require(blade != 0, "zero matrix")
        u, v = blades[blade]
        # The translations commute, so the two differences can be fused.
        delta = sum((((q >> x) ^ (q >> (x ^ u)) ^ (q >> (x ^ v)) ^
                      (q >> (x ^ u ^ v))) & 1) << x for x in indices)
        require(transform(delta, n) & ~low_degree, "double difference")
    require(len(hits) == 7093, "distinct hits")
    return sorted(hist.items()), (len(jets)*(len(jets)-1)//2, cubic, len(hits))


def main():
    source = Path(__file__).read_text(encoding="utf-8")
    total = reachable(source)
    rejected(lambda: reachable(source + "\ndef orphan(): pass\n"), "unreachable helper")
    print(f"AST: {total} reachable top-level functions, 0 unused")
    p = 1000033
    require(all(p % i for i in range(2, isqrt(p)+1)), "prime")
    w = pow(next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1), (p-1)//4, p)
    require(w*w % p == p-1, "fourth root")
    point = [pow(w, i*j, p) for i, j in it.product(range(4), repeat=2)]
    rejected(lambda: fourier_check([2]+point[1:], p), "permanent")
    ranks = fourier_check(point, p)
    print(f"DFT mod {p}: smooth, Hessian 16/16, 80 nonzeros, parity split, OG ranks {ranks}")
    padded, det = hilbert(False), hilbert(True)
    require(padded == [1, 10, 19, 19, 10, 1] and det == [1, 25, 100, 100, 25, 1], "Hilbert")
    print(f"Rational derivative dimensions: padded Perm3 {padded}, det5 {det}")
    seven = list(range(128))
    for c in (13, 18):
        seven = [field_power(x ^ rotate(x, 7, 1) ^ rotate(x, 7, 2) ^ c, 7, 124) for x in seven]
    hist, _ = audit(seven, 7)
    print(f"7-bit even permutation: 2667 planes, ranks {hist}, criterion >= 12")
    s = list(map(aes, range(256)))
    require(hashlib.sha256(bytes(s)).hexdigest() == 'c2d8e5eed6cbebd8625fc18f81486a7733c04f9b0129ffbe974c68b90308b4f2', "S-box")
    double = [s[y] for y in s]
    rejected(lambda: check_permutation([double[1]]+double[1:]), "bijection")
    rejected(lambda: check_permutation([double[1], double[0]]+double[2:]), "parity")
    hist, counts = audit(double, 8)
    print(f"AES squared even: 10795 planes, ranks {hist}")
    print(f"Two products: {counts[0]} quadratic pairs, {counts[1]} cubic cases, {counts[2]} distinct hits")
    print("Zero-J survivors 0, double-difference survivors 0, criterion >= 15")
    print("Rejected mutations: orphan helper, DFT entry, repeated AES output, odd AES swap")
    print("PASS")


if __name__ == "__main__":
    main()
