"""Finite exact checks for Seam 40L. Run normally and with python -O."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def binary_field_product(x, y):
    # Polynomial basis over F2, X^4 + X + 1.
    z = 0
    while y:
        if y & 1:
            z ^= x
        x = (x << 1) ^ (19 if x & 8 else 0)
        y >>= 1
    return z


def coded_test():
    f = range(16)
    mul = [[binary_field_product(i, j) for j in f] for i in f]
    for row in mul[1:]:
        check(set(row) == set(f), "F16 nonzero multiplication")
    # k = 3, u = 2, v = 4. Exhaust W's minimum distance.
    def evaluate(poly, t):
        v = 0
        for z in reversed(poly):
            v = mul[v][t] ^ z
        return v

    distance = min(sum(evaluate(poly, t) != 0 for t in f)
                   for poly in product(f, repeat=4) if any(poly))
    check(distance == 13, "Reed-Solomon distance")
    check(len({(evaluate(z, 0), evaluate(z, 1))
               for z in product(f, repeat=2)}) == 256, "information set")
    words = [(2, 9), (11, 6), (8, 2)]
    coeff = [1]
    for pair in words:
        new = [0] * (1 + len(coeff))
        for i, c in enumerate(coeff):
            for j, d in enumerate(pair):
                new[i+j] ^= mul[c][d]
        coeff = new
    for t in f:
        a, b, c = (evaluate(z, t) for z in words)
        check(mul[mul[a][b]][c] == evaluate(coeff, t), "product containment")
    for k in range(3, 20):
        ell = k << (k+2)
        q = 1 << (max(8*k, k*k)-1).bit_length()
        lam = 1 - Q(q-1, q)**(k-1)
        check(Q(1, q) <= lam and q*lam**2 <= 1, "GIP base")
        check(ell == (4*k) * (1 << k), "GIP exponent")
        check(4*k*2 - (k+1) >= 3*k*2, "net mass exponent")
    # Every intersection of binary three-party cylinders on a single column.
    triples = list(product(range(2), repeat=3))
    sets = [[sum(1 << j for j, x in enumerate(triples)
                 if mask >> (2*x[(i+1) % 3] + x[(i+2) % 3]) & 1)
             for mask in range(16)] for i in range(3)]
    for a, b, c in product(*sets):
        mask = a & b & c
        phase = mask.bit_count() - 2*(mask >> 7)
        check(Q(phase, 8)**4 <= Q(3, 4), "binary GIP cylinder")
    print("PASS coded products, distance 13/16, 4096 cylinder intersections")


def phase_test():
    # cos(2*pi/5) and cos(4*pi/5) are roots of 4z^2+2z-1.
    check(5 < (4*Q(7, 8)-1)**2, "absolute cosine bound")
    for k in range(2, 7):
        n = 1 << (k-1)
        for offset in (0, 1):
            unequal = 0
            for x, y in product(range(n), repeat=2):
                z = sum((-1)**j.bit_count() *
                        ((offset + ((x & (n-1-j)) | (y & j)).bit_count()) & 1)
                        for j in range(n))
                if x ^ y == n-1:
                    unequal += 1
                    check(abs(z) == n//2 and z % 5 != 0, "nonzero derivative")
                else:
                    check(z == 0, "repeated bit cancellation")
            check(unequal == n, "exception probability")
            check(1 - Q(unequal, 8*n*n) == 1 - Q(1, 2**(k+2)), "phase factor")
    # Exact restriction probabilities on three independent rows.
    for length, k in [(4, 2), (7, 3), (10, 4)]:
        for widths in product(range(length+1), repeat=3):
            w = sum(widths)
            if w < k:
                continue
            num = 0
            for lives in product(range(k+1), repeat=3):
                b = sum(lives)
                if b < k:
                    continue
                ways = 1
                for live, width in zip(lives, widths, strict=True):
                    ways *= comb(width, live)*comb(length-width, k-live)
                num += ways << b
            prob = Q(num, (comb(length, k)**3) << w)
            bound = comb(w, k)*Q(k, length)**k * Q(length+k, 2*length)**(w-k)
            check(prob <= bound <= 4*Q(4*k, length)**k, "restriction")
    # A concrete large-length contradiction using (4)-(6).
    m = 1 << 64
    k = 24
    size = 1 << 1360
    check(4*size*Q(4*k, m)**k < 1, "good projection")
    # Square the voter inequality to eliminate the square root.
    check(4*(size+1)**3 < Q(16, 25) * (1 << (m//4**k)), "majority lower bound")
    print("PASS column phases, restrictions, m=L=2^64 excludes size 2^1360")


def parity_circuits():
    # Count copies of each monomial, even when discarded degrees are present.
    for length in range(2, 10):
        for bits in range(1, 6):
            mod = 1 << bits
            for c in (-4, 1):
                terms = [(sum(1 << i for i in subset), (c*(-2)**(j-1)) % mod)
                         for j in range(1, min(length, bits)+1)
                         for subset in combinations(range(length), j)]
                for x in range(1 << length):
                    count = sum(w for mask, w in terms if mask & x == mask)
                    check(count % mod == c*(x.bit_count() & 1) % mod, "SYM count")
    points = list(product(range(5), repeat=2))[:9]
    seeds = list(product(range(5), repeat=3))
    votes = [[1-5*((dot(seed[:2], v)+seed[2]) % 5 == 0)
              for v in points] for seed in seeds]
    for i in range(len(points)):
        check(sum(v[i] for v in votes) == 0, "centered weight")
        for j in range(len(points)):
            check(sum(v[i]*v[j] for v in votes) == 4*len(seeds)*(i == j),
                  "pairwise covariance")
    errors = []
    mod = 32
    for row in product(range(2), repeat=len(points)):
        target = sum(row) % 5 < 3
        z = [dot(v, row) for v in votes]
        check(all((t-sum(row)) % 5 == 0 for t in z), "residue invariant")
        count = sum((((t+mod//2) % mod-mod//2) % 5 < 3) != target for t in z)
        errors.append(count)
        check(count*mod**2 <= len(seeds)*16*sum(row), "variance bound")
        check(2*count < len(seeds), "exact majority")
    check(max(errors) > 0, "wrapping control exercised")
    print("PASS truncated SYM count and 125 votes on 512 parity vectors, worst error",
          Q(max(errors), len(seeds)))


def threshold_control():
    # On a row, conditioning on parity leaves any proper subcube test unbiased
    # between the two parity classes. Fixed literals may have either sign.
    for length in range(1, 6):
        for pattern in product((-1, 0, 1), repeat=length):
            mass = [0, 0]
            for x in product((0, 1), repeat=length):
                if all(a == -1 or a == b for a, b in zip(pattern, x, strict=True)):
                    mass[sum(x) % 2] += 1
            check((mass[0] == mass[1]) == (-1 in pattern), "parity masking")
            # -1 is also the live symbol for the restriction enumeration.
            valid = sum(all((r != -1 if a == -1 else r in (-1, a))
                            for r, a in zip(restriction, pattern, strict=True))
                        for restriction in product((-1, 0, 1), repeat=length))
            check(valid == 2**length, "full coverage probability")
    for m in range(3, 10):
        signs = [int(j % 5 < 3) for j in range(m+1)]
        changes = sum(signs[j-1] != signs[j] for j in range(1, m+1))
        check(changes == (m+2)//5 + m//5, "sign change count")
        for i in range(m+1):
            for j in range(m+1):
                containing = comb(m-i, j-i) if j >= i else 0
                check(Q(containing, comb(m, j)) == Q(comb(j, i), comb(m, i)),
                      "symmetrized monomial")
    print("PASS real threshold restriction and sign-degree controls")


def rank_prime(mat, p):
    a = [[v % p for v in row] for row in mat]
    r = 0
    for col in range(len(a[0])):
        pivot = next((j for j in range(r, len(a)) if a[j][col]), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        inv = pow(a[r][col], -1, p)
        a[r] = [x*inv % p for x in a[r]]
        for j in range(r+1, len(a)):
            c = a[j][col]
            a[j] = [(x-c*y) % p for x, y in zip(a[j], a[r], strict=True)]
        r += 1
    return r


def rigidity_test():
    h = [[(-1)**(x & y).bit_count() for y in range(4)] for x in range(4)]
    check(rank_prime(h, 2) == 1 and rank_prime(h, 3) == 4, "Walsh characteristic")
    check(rank_prime([[v-2*(i == j) for j, v in enumerate(row)]
                      for i, row in enumerate(h)], 3) == 2, "diagonal edit")
    witness = [row[:] for row in h]
    for x, y in [(0, 0), (1, 2), (2, 1)]:
        witness[x][y] += 1
    check(rank_prime(witness, 3) == 2, "three-edit witness")
    for edits in range(3):
        for cells in combinations(range(16), edits):
            for changes in product((1, 2), repeat=edits):
                edited = [row[:] for row in h]
                for pos, change in zip(cells, changes, strict=True):
                    edited[pos//4][pos % 4] += change
                check(rank_prime(edited, 3) > 2, "tiny exact rigidity")
    check(Q(200, 199) < Q(101, 100)**2, "distance to axis")
    check(Q(424, 100)**2 < 18 < Q(425, 100)**2, "rational root bracket")
    check(Q(323, 100)**2/8 > Q(13, 10) > Q(128, 100) >
          1 + Q(525, 1900), "price contradiction")
    # Character orthogonality in F_p[X]/(1+X+X^2+X^3+X^4).
    # For p=2,3 the order of p mod 5 is four. Subtract the last
    # coefficient to reduce a cyclic polynomial of degree <=4.
    for p in (2, 3):
        check(len({pow(p, j, 5) for j in range(4)}) == 4, "fifth root field")
        labels = list(product(range(5), repeat=2))
        for x, y in product(labels, repeat=2):
            coeff = [0]*5
            for b in labels:
                coeff[(dot(x, b)-dot(y, b)) % 5] += 1
            value = [(z-coeff[4]) % p for z in coeff[:4]]
            check(value == [25*(x == y) % p, 0, 0, 0], "order-25 orthogonality")
    print("PASS exact F3 rigidity R_H2(2)=3, price constants, order-25 tables")


def convolution(x, y):
    return tuple(sum(x[i]*y[(j-i) % 5] for i in range(5)) for j in range(5))


def embedding_test():
    dist = [Q(comb(40, j), 1 << 40) for j in range(41)]
    active = [Q(j in (16, 18, 20, 22, 24), 5) for j in range(41)]
    dead = [(4*u-v)/3 for u, v in zip(dist, active, strict=True)]
    check(min(dead) >= 0 and sum(dead) == 1, "inactive law")
    for a, b in product(range(5), repeat=2):
        counts = [0]*41
        for c in range(5):
            alice = 15 << (4*a)
            segs = [(u*b+c) % 5 for u in range(5)]
            bob = sum(((1 << t)-1) << (4*i) for i, t in enumerate(segs))
            bob |= ((1 << (20-sum(segs)))-1) << 20
            e = (alice ^ bob).bit_count()
            check(bob.bit_count() == 20 and e == 24-2*segs[a], "active weights")
            check((e+2*a*b) % 5 == (24-2*c) % 5, "public shift")
            counts[e] += 1
        check([Q(n, 5) for n in counts] == active, "law independent of input")
        for e in range(41):
            # After the random permutation and mask, every ordered pair.
            check((Q(counts[e], 20) + 3*dead[e]/4) / (comb(40, e) << 40)
                  == Q(1, 1 << 80), "exact pair probability")
    for h in (8, 16, 128, 512):
        bad = Q(sum(comb(h, j)*3**(h-j) for j in range(h//8)), 4**h)
        check(bad <= Q(12, h), "occupancy")
    # Check the complete five-channel observation law on two active blocks.
    for a, b, x, y in product(range(5), repeat=4):
        data = [0]*5
        expected = [0]*5
        v = (a*b+x*y) % 5
        for c, d in product(range(5), repeat=2):
            w = 48 - 2*((a*b+c) % 5 + (x*y+d) % 5)
            s = (48-2*c-2*d) % 5
            # A deliberately asymmetric distance test.
            data[s] += w >= 42
            expected[(48-2*c-2*d+2*v) % 5] += 48-2*c-2*d >= 42
        check(data == expected, "two-block shift law")
    uniform = (Q(1, 5),)*5
    residual = tuple(sum(dead[j::5]) for j in range(5))
    check(convolution(uniform, residual) == uniform, "inactive convolution")
    check(5*144*512 < 2**20, "decoder tail")
    for nu in product(range(4), repeat=5):
        spread = max(nu)-min(nu)
        if not spread:
            continue
        for v in range(1, 5):
            check(4*max(abs(nu[j]-nu[(j-2*v) % 5]) for j in range(5))
                  >= spread, "translated decoder gap")
    print("PASS 40-row embedding, 625 shift laws, five-channel decoder")


def joint_types_test():
    # Constant weights allow any local truth table with nonzero mixed term.
    for q in (2, 3, 5, 7, 11):
        u, b = q*(q-1), (q-1)//2
        masses = [Q(comb(4*u, 2*u)*comb(2*u, u-b+t)**2, 1 << (8*u))
                  for t in range(q)]
        theta = Q(1, 256) if q == 5 else q*min(masses)/2
        check(0 < theta < 1 and min(masses) >= theta/q, "active type budget")
        leftover = 1-sum(masses)
        inactive = [w-theta/q for w in masses]
        check(min(inactive) >= 0 and sum(inactive)+leftover == 1-theta,
              "inactive type budget")
        for x, y in product(range(q), repeat=2):
            counts = [0]*q
            for c in range(q):
                segs = [(j*y+c) % q for j in range(q)]
                alice = (((1 << (q-1))-1) << (x*(q-1))) | (((1 << (2*u-q+1))-1) << u)
                bob = sum(((1 << t)-1) << (j*(q-1)) for j, t in enumerate(segs))
                bob |= ((1 << (u-b))-1) << u
                bob |= ((1 << (u+b-sum(segs)))-1) << (3*u-q+1)
                check(max(alice, bob).bit_length() <= 4*u, "local maps fit")
                check(alice.bit_count() == bob.bit_count() == 2*u, "fixed weights")
                j = (alice & bob).bit_count()
                check(j == u-b+(x*y+c) % q, "intersection identity")
                counts[j-u+b] += 1
                types = [j, 2*u-j, 2*u-j, j]  # 00, 01, 10, 11
                for table in product(range(2), repeat=4):
                    gamma = table[3]-table[2]-table[1]+table[0]
                    offset = 2*u*(table[1]+table[2])+gamma*(u-b+c)
                    check((dot(table, types)-offset-gamma*x*y) % q == 0,
                          "local statistic shift")
            check(counts == [1]*q, "active type law")
    check(9*512 < 2**16, "prime decoder tail")
    print("PASS binary IP and all 16 local Boolean tables for q=2,3,5,7,11")


def rank_and_digits():
    for p in (2, 3, 5):
        for width in range(1, 12):
            for start in (0, 1, 17, 80):
                table = [[comb(t, j) for j in range(width)]
                         for t in range(start, start+width)]
                check(rank_prime(table, p) == width, "windowed interpolation")
        for count in range(120):
            for i in range(4):
                check(comb(count, p**i) % p == (count//p**i) % p, "digit extraction")
    # The first-difference formula is a disjoint sum with no collisions.
    for x, y in product(range(16), repeat=2):
        less = sum((x >> (i+1) == y >> (i+1)) and
                   (x >> i & 1 == 0) and (y >> i & 1 == 1) for i in range(4))
        check(less == (x < y), "ordered labels")
    for p in (2, 3):
        for z in product(range(2), repeat=4):
            wrong = sum((pow(dot(a, z), p-1, p) != any(z))
                        for a in product(range(p), repeat=4))
            check(wrong == p**3 * any(z), "random field zero test")
        # Explicitly pull a rank-two matrix through noninjective local maps.
        src = [[(i*j+1) % p for i in range(5)] for j in range(5)]
        sub = [[src[(a*a) % 5][(b+1) % 5] for b in range(8)] for a in range(9)]
        check(rank_prime(sub, p) <= rank_prime(src, p) == 2, "rank pullback")
    # Low-rank countercontrol when the characteristic is 5.
    for m in (3, 4, 5):
        w = [[(a ^ b).bit_count() % 5 for b in range(1 << m)] for a in range(1 << m)]
        check(rank_prime(w, 5) <= m+2, "characteristic five")
        check(all((1-pow(v, 4, 5)) == (v == 0) for row in w for v in row),
              "zero test in target characteristic")
    print("PASS interpolation, digit polynomials, threshold and rank controls")


def crt_test():
    for w in range(6):
        check((6-w)*w + w*(w-6) == 0, "foreign gate centering")
        for lifted in (w, w-6):
            check(lifted % 6 == w, "foreign gate residue")
    for x, y in product(range(-12, 13), repeat=2):
        failed = (x % 6 != 0 or y % 6 != 0)
        check(failed == any(v % p for p in (2, 3) for v in (x, y)),
              "grouped CRT")
    for r in (1, 2, 3, 4):
        for size in range(1, 5):
            pi = Q(size, 5)
            cutoff = min(pi, (1-pi)/r)
            for hits in product(range(9), repeat=r):
                t = Q(sum(hits), 8)
                check(pi*max(0, 1-t)+(1-pi)*Q(max(hits), 8) >= cutoff,
                      "unequal marginal LP")
            # The two sharp examples for the marginal bound.
            positive = [1 << i for i in range(r)]
            negative = [(1 << r)-1] + [0]*(r-1)
            for i in range(r):
                check(sum(u >> i & 1 for u in positive) ==
                      sum(u >> i & 1 for u in negative), "same marginals")
            err = pi*Q(positive.count(0), r) + (1-pi)*Q(r-negative.count(0), r)
            check(min(pi, err) == cutoff, "sharp error controls")
    check(min(Q(2, 5), Q(3, 10)) == Q(3, 10), "zero convention")
    check(min(Q(3, 5), Q(2, 10)) == Q(1, 5), "nonzero convention")
    print("PASS CRT grouping, foreign centering, sharp marginal cutoffs 3/10 and 1/5")


if __name__ == "__main__":
    coded_test()
    phase_test()
    parity_circuits()
    threshold_control()
    rigidity_test()
    embedding_test()
    joint_types_test()
    rank_and_digits()
    crt_test()
    print("Seam 40L finite checks passed.")
