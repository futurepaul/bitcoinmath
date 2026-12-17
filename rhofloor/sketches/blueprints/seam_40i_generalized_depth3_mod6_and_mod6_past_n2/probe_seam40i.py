"""Finite checks for Seam 40I. No random draws or interpreter assertions."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def rank(rows, p):
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            t = v[i] % p
            if t == 0:
                continue
            if i not in basis:
                inv = pow(t, -1, p)
                basis[i] = [inv * a % p for a in v]
                break
            v = [(a - t * b) % p for a, b in zip(v, basis[i])]
    return len(basis)


def dot(row, x):
    return sum(a * b for a, b in zip(row, x))


def cube(n):
    return product((0, 1), repeat=n)


def controls():
    for blocks in ((1,), (2,), (7,), (2, 3), (1, 2, 3)):
        n = sum(blocks) + len(blocks)
        start = 0
        rows = []
        expected = Q(1)
        for width in blocks:
            expected *= Q(1, 2) + Q(1, 2 ** (width + 1))
            for j in range(start + 1, start + width + 1):
                for a, b in ((3, 4), (4, 3)):
                    rows.append([a * (i == start) + b * (i == j)
                                 for i in range(n)])
            start += width + 1
        for p in (2, 3):
            check(rank(rows, p) == n, "multi-pivot rank")
        count = sum(all(dot(row, x) % 6 != 0 for row in rows) for x in cube(n))
        check(Q(count, 2**n) == expected, "multi-pivot density")

    for n in (6, 12):
        bank = [tuple(int(i != j) for j in range(n)) for i in range(n)]
        rows = [tuple((a * u + b * v) % 6 for u, v in zip(bank[0], bank[i]))
                for i in range(1, n) for a, b in ((3, 4), (4, 3))]
        check(all(all(row) for row in rows), "dense pivots")
        for p in (2, 3):
            check(rank(rows, p) == n, "dense projected rank")
            words = {tuple(sum(bank[i][j] for i in subset) % p for j in range(n))
                     for subset in combinations(range(n), 3)}
            check(len(words) == comb(n, 3), "cubic pool collapse")
        count = 0
        for x in cube(n):
            if sum(x[1:]) % 6 in (1, 5):
                check(all(dot(row, x) % 6 for row in rows), "dense accepting branch")
                count += 1
        check(count == 2 * sum(comb(n - 1, i) for i in range(n)
                               if i % 6 in (1, 5)), "dense layer count")


# F4 = F2[w]/(w^2+w+1) in the bit basis 1,w. Addition is integer XOR.
def mul4(x, y):
    a, b, c, d = x & 1, x >> 1, y & 1, y >> 1
    return (a * c ^ b * d) | ((a * d ^ b * c ^ b * d) << 1)


def sum4(values):
    ans = 0
    for v in values:
        ans ^= v
    return ans


def residue_expansions():
    for mask in range(64):
        def tab(a, b):
            return (mask >> ((3 * a + 4 * b) % 6)) & 1

        # In characteristic two inverse 3 is 1. Interpolate the two rows.
        w = (1, 2, 3)
        coeff = [[sum4(mul4(tab(a, b), w[-t*b % 3]) for b in range(3))
                  for t in range(3)] for a in range(2)]
        for a, b in product(range(2), range(3)):
            value = sum4(mul4(coeff[0][t] ^ a * (coeff[0][t] ^ coeff[1][t]),
                              w[t*b % 3]) for t in range(3))
            check(value == tab(a, b), "F4 character filter")
        # In characteristic three inverse 2 is 2. Delta_j(b)=1-(b-j)^2.
        polys = [[2 * sum(tab(a, j) * (-1) ** (t * a) for a in range(2)) % 3
                  for j in range(3)] for t in range(2)]
        for a, b in product(range(2), range(3)):
            value = sum((-1) ** (a*t) * polys[t][j] * (1 - (b-j)**2)
                        for t in range(2) for j in range(3))
            check(value % 3 == tab(a, b), "F3 character filter")


def witness_estimates():
    rho20 = Q(3, 4)**10
    check(rho20 < Q(1, 17), "uniform coefficient")
    check(Q(13, 16) < Q(15, 16)**2, "biased coefficient")
    check(Q(15, 16)**64 < Q(1, 50), "biased block")
    for k in range(1, 7):
        check(Q(3*k, 50**(k+1)) < Q(1, 6**k), "log margin")
        for rho in (rho20 if k == 1 else Q(1, 50**(k+1)), Q(1, 50**(k+1))):
            for a, b in product(range(k+1), repeat=2):
                if a+b == 0:
                    continue
                size = 2**a * 3**b
                bound = (1+rho)**a * (1+2*rho)**b * Q(size-1, size)
                check(bound < 1, "forbidden tuple saving")
    check(sum(min(1, d) * (1 + 20 * sum(range(d+1, 3)))
              for d in (1, 2)) == 42, "stage exponent")

    # Check all 40 minors of the dense six-row witness, and convolve
    # the exact law of the smaller two-row witness modulo six.
    for n in (2, 6):
        block = [tuple(int(i != j) for j in range(n)) for i in range(n)]
        wide = [row * 40 for row in block]
        for j in range(40):
            check(rank([row[n*j:n*(j+1)] for row in wide],
                       2 if j < 20 else 3) == n, "repeated minors")
    law = {(0, 0): 1}
    for _ in range(40):
        new = {}
        for (a, b), mass in law.items():
            for i, j in cube(2):
                key = ((a + j) % 6, (b + i) % 6)
                new[key] = new.get(key, 0) + mass
        law = new
    check(sum(law.values()) == 2**80, "convolution mass")
    factor = (1+rho20) * (1+2*rho20)
    check(Q(max(law.values()), 2**80) <= (factor*Q(1, 6))**2, "atom bound")
    for u, v in product(range(6), repeat=2):
        ok = sum(mass for (a, b), mass in law.items() if a != u and b != v)
        check(Q(ok, 2**80) <= (5*factor*Q(1, 6))**2, "co-singleton pair")
    # Compare the actual probability of surviving sampled constraints with
    # the binomial averaging bound (4), including unsampled and partial cases.
    for prob in (Q(1, 3), Q(2, 3), Q(1)):
        actual = sum(mass*(1-prob)**((a == 0)+(b == 0))
                     for (a, b), mass in law.items()) * Q(1, 2**80)
        check(actual <= (1-prob+prob*5*factor*Q(1, 6))**2, "thinned witness")


def branch_elimination():
    # One old reading (pivot zero), two new ones, an old pinned bit,
    # a guard and a column already used by a previous minor.
    # Test every pair of residual rows on the eligible pair of columns.
    for p in (2, 3):
        old = (1, 2, 1, 1, 0, 1)
        counts = [0, 0]
        for a, b, c, d in product(range(p), repeat=4):
            r1 = (0, 2, 0, 1, a, b)
            r2 = (0, 0, 1, 2, c, d)
            rows = [old, tuple(i+j for i, j in zip(r1, old)),
                    tuple(i+2*j for i, j in zip(r2, old))]
            success = (a*d-b*c) % p != 0
            counts[int(success)] += 1
            minor = [[row[i] for i in (0, 4, 5)] for row in rows]
            check((rank(minor, p) == 3) == success, "minor extension")
            if success:
                continue
            u, v = next((i, j) for i, j in product(range(p), repeat=2)
                        if (i or j) and (i*a+j*c) % p == (i*b+j*d) % p == 0)
            for x in cube(6):
                base, y, z = (dot(row, x) % p for row in rows)
                known = (u+2*v)*base + sum((u*r1[i]+v*r2[i])*x[i] for i in (1, 2, 3))
                if u:
                    check((known-v*z)*pow(u, -1, p) % p == y, "solve first")
                else:
                    check((known-u*y)*pow(v, -1, p) % p == z, "solve second")
        check(all(counts), "both extension branches")


def sampling():
    for size in range(1, 9):
        for r in range(1, size+1):
            for d in range(1, min(4, size)+1):
                sets = combinations(range(size), d)
                exact = sum(Q(1, 2**sum(i < r for i in sample))
                            for sample in sets) * Q(1, comb(size, d))
                check(exact <= (1-Q(r, 2*size))**d, "without replacement")
                draws = product(range(size), repeat=d)
                moment = sum(Q(1, 2**len({i for i in row if i < r}))
                             for row in draws) * Q(1, size**d)
                marked = sum(comb(r, j) * Q(size-j, size)**d
                             for j in range(r+1)) * Q(1, 2**r)
                check(moment == marked, "marks with replacement")


def pinning_obstruction():
    # Count joint affine values for every pair of distinct three-bit strings.
    # Reversing the order only transposes the table.
    for modulus in (2, 3, 6):
        for x, y in combinations(cube(3), 2):
            counts = [[0]*modulus for _ in range(modulus)]
            for params in product(range(modulus), repeat=4):
                u = (dot(x, params[:3])+params[3]) % modulus
                v = (dot(y, params[:3])+params[3]) % modulus
                counts[u][v] += 1
            check(all(j == modulus**2 for row in counts for j in row),
                  "joint uniformity of an affine row")
        # Exact variance on a fixed Boolean fiber, for one random equation.
        fiber = [x for x in cube(4) if (3*x[0]+4*x[1]+x[2]+x[3]) % 6 == 1]
        check(len(fiber) > 1, "nontrivial fiber")
        moments = [sum((dot(x, row[:4])+row[4]) % modulus == 0 for x in fiber)
                   for row in product(range(modulus), repeat=5)]
        mean = Q(len(fiber), modulus)
        check(Q(sum(moments), len(moments)) == mean, "fiber mean")
        var = Q(sum(t*t for t in moments), len(moments))-mean**2
        check(var == mean*(1-Q(1, modulus)), "fiber variance")
    # ln 8 < 3 and log_2 6 < 3 suffice in the example at n = 10^6.
    n = 10**6
    d, r, h = n//10000, n//100, n//100
    check(n-18*d-3*r >= 96*n//100, "many expected hits")
    check(3*(n+1)*d+100*n-96*n*h//100 < -n, "all pin lists at once")
    check(6*(n//1000+3*d) < r-1, "sparse support contradiction")


def binary_closure():
    n, f = 7, 2
    monomials = [t for t in range(2**n) if t.bit_count() <= f]
    evals = [tuple(int(x & t == t) for t in monomials) for x in range(2**n)]
    check(rank(evals, 2) == len(monomials), "full evaluation rank")
    groups = []
    for shift, masks in [(13, (3, 6, 12, 24, 48)), (51, (5, 10, 20, 40, 80))]:
        subset = [x for x in range(2**n)
                  if all(((x ^ shift) & a).bit_count() % 2 == 0 for a in masks)]
        check(len(subset) == 4, "binary affine dimension")
        check(rank([evals[x] for x in subset], 2) ==
              sum(comb(n-len(masks), i) for i in range(f+1)), "restriction rank")
        groups.extend(evals[x] for x in subset)
    dim = rank(groups, 2)
    closed = sum(rank([*groups, row], 2) == dim for row in evals)
    check(closed * len(monomials) <= dim * 2**n, "translation closure")


def local_spaces():
    # Substitution of a ternary core plus row-specific corrections inside
    # each arbitrary acceptance table. The core and the parity can be dense.
    core = (1, 2, 2, 1, 1, 2)
    binary = (1, 1, 0, 1, 0, 1)
    for u, v in combinations(range(6), 2):
        ternary = [(c + (i == u) - (i == v)) % 3 for i, c in enumerate(core)]
        for x in cube(6):
            b = dot(binary, x) % 2
            t = (dot(core, x) + x[u] - x[v]) % 3
            direct = (3*dot(binary, x)+4*dot(ternary, x)) % 6
            for mask in range(64):
                check((mask >> direct) & 1 == (mask >> ((3*b+4*t) % 6)) & 1,
                      "ternary substitution")
    # Verify the degree-restricted dimension count in a nontrivial
    # affine binary coordinate system with disjoint forbidden patterns.
    for n, a, blocks, f in ((6, 1, 3, 2), (8, 2, 3, 3), (8, 3, 2, 4)):
        mons = [t for t in range(1 << n) if t.bit_count() <= f]
        masks = [((1 << a)-1) << (a*i) for i in range(blocks)]

        def allowed(z):
            return all((z & t) != t for t in masks)

        count = sum(allowed(t) for t in mons)
        values = [[int((x & t) == t) for t in mons] for x in range(1 << n)
                  if allowed(x ^ (x >> 1) ^ 13)]
        check(rank(values, 2) == count, "forbidden monomials")
        check(Q(count, len(mons)) <= (n+1)*(1-Q(f, n)**a)**blocks,
              "block restriction estimate")
    for h in range(2, 10):
        kappa = Q(1, 2000**h)
        scale = 1+8*h*2000**h
        sizes = [Q(1, 2000*h)*Q(1, scale**(h-i)) for i in range(1, h+1)]
        check(h*sum(sizes) <= Q(1, 1000), "local branch depth")
        for i, rate in enumerate(sizes):
            check(h*sum(sizes[:i]) <= kappa*rate*Q(1, 8), "earlier branches")


def rigidity_controls():
    # The XOR kernels of order-three characters, parity phases and residue bits.
    for n in range(1, 7):
        size = 2**n
        weights = [[(i ^ j).bit_count() for j in range(size)] for i in range(size)]
        signs = [[(-1)**w for w in row] for row in weights]
        check(rank(signs, 3) == 1, "parity separates")
        ranks = [rank([[int(w % 3 == b) for w in row] for row in weights], 2)
                 for b in range(3)]
        check(3*max(ranks) >= size, "ternary rank barrier")
        # Multiply the ternary character XOR matrix by itself in F4.
        words = [[(1, 2, 3)[w % 3] for w in row] for row in weights]
        scalar = (1, 2, 3)[n % 3]
        for i, j in product(range(size), repeat=2):
            value = sum4(mul4(x, y) for x, y in zip(words[i], words[j]))
            check(value == scalar*(i == j), "full F4 rank")
    for a in cube(4):
        for b in cube(4):
            def det(t):
                x, y, z, w = [u ^ mul4(t, v) for u, v in zip(a, b)]
                return mul4(x, w) ^ mul4(y, z)
            if all(det(t) == 0 for t in (1, 2, 3)):
                check(det(0) == 0, "three-root pencil")
    # The fifth-root filter, represented by a basis of formal exponents modulo 5.
    for w in range(80):
        histogram = [0]*5
        for j in range(5):
            histogram[-j % 5] += int((w+j) % 5 == 0)
        check(histogram == [int(i == w % 5) for i in range(5)], "slice recovery")
    check(16 * Q(1, 2**20) < Q(1, 512), "slice errors")
    check(1+Q(4, 10000) < (Q(400, 199)-1)**2, "target price")
    check((Q(199, 100)-Q(3, 2))*Q(50, 51) > Q(12, 25), "rank gap")
    check((Q(199, 100)+Q(1, 2))*Q(50, 51) > Q(12, 5), "support gap")
    check(Q(4, 3)**25 < 2**12 and 5**5 < 2**12, "normalized sum")


def randomized_detector():
    check(20 * 100**2 * 2**12 < 4 * 2**23 * 19**2, "trial error")
    check(Q(1, 2)-Q(1, 20)-Q(1, 100) > Q(2, 5), "detection margin")
    for n in range(10000, 11000, 113):
        lo, hi, m = (n+2)//3, 2*n//3, n//1000
        for yes, no in ((1, 0), (0, 1)):
            source = {w for w in range(lo, hi+1) if w % 5 == yes}
            padding = [{w for w in range(lo, hi+1) if w % 5 == j}
                       for j in range(5)]
            for u, v in product(range(5), repeat=2):
                if u == v:
                    continue
                k = (yes-no) * pow(u-v, -1, 5) % 5
                check(1 <= k <= 4, "nonzero replication")
                for w in range(m+1):
                    target = {b+k*w for b in padding[(no-k*v) % 5]}
                    check(4*min(target) >= n and 4*max(target) <= 3*n, "central")
                    if w % 5 == v:
                        check(all(t % 5 == no for t in target), "zero class")
                    if w % 5 == u:
                        distance = 1-Q(len(target & source), max(len(target), len(source)))
                        check(distance < Q(1, 20), "translated weight law")


def bbr():
    for n in range(1, 65):
        powers = []
        for p in (2, 3):
            power = 1
            while power**2 <= n:
                power *= p
            check((power-1)**2 < 9*n, "degree bound")
            powers.append(power)
        for w in range(n+1):
            residues = []
            for p, bound in zip((2, 3), powers):
                i = z = 1
                while i < bound:
                    value = comb(w, i) % p
                    check(value == (w // i) % p, "digit")
                    z = (z*(1-value**(p-1))) % p
                    i *= p
                residues.append(1-z)
            code = (3*residues[0] + 4*residues[1]) % 6
            check((code == 0) == (w == 0), "BBR zero set")


def main():
    for test in (controls, residue_expansions, witness_estimates, branch_elimination,
                 sampling, pinning_obstruction, binary_closure, local_spaces,
                 rigidity_controls, randomized_detector, bbr):
        test()
        print("PASS", test.__name__)


if __name__ == "__main__":
    main()
