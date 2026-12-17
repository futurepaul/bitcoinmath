"""Finite checks for Seam 41L. No numerical tolerances or implicit asserts."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt


def check(truth, context):
    if not truth:
        raise ArithmeticError(context)


def bits(n):
    return product((0, 1), repeat=n)


def field_check():
    # Fifth roots in F_p[X]/(1+X+X^2+X^3+X^4), encoded low digit first.
    for p in (2, 3):
        def add(a, b):
            return tuple((x + y) % p for x, y in zip(a, b))

        def mul(a, b):
            c = [0] * 5
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    c[(i + j) % 5] += x * y
            return tuple((x - c[4]) % p for x in c[:4])

        def power(a, exponent):
            v = one
            while exponent:
                if exponent & 1:
                    v = mul(v, a)
                a = mul(a, a)
                exponent //= 2
            return v

        zero, one, root = (0,) * 4, (1, 0, 0, 0), (0, 1, 0, 0)
        for a in product(range(p), repeat=4):
            if a != zero:
                check(power(a, p**4 - 1) == one, ("inverse", p, a))
        z = [power(root, i) for i in range(5)]
        check(power(root, 5) == one and len(set(z)) == 5, "root order")
        for i, j in product(range(5), repeat=2):
            s = zero
            for k in range(5):
                s = add(s, mul(z[i * k % 5], z[-j * k % 5]))
            check(s == ((5 % p,) + zero[1:] if i == j else zero), "orthogonality")
        for m in range(1, 9):
            for count in range(m + 1):
                out = one
                for j in range(1, m + 1):
                    padded = int(count + (m - j) >= m)
                    if padded:
                        minus = tuple(-a % p for a in z[(j - 1) % 5])
                        out = add(out, add(z[j % 5], minus))
                check(out == z[count % 5], ("padded threshold", m, count))
    print("fields OK  F16 and F81, orthogonality and threshold telescoping")


def common_law():
    theta = F(1, 256)
    masses = [F(comb(80, 40) * comb(40, j)**2, 2**160) for j in range(41)]
    residual = [w - (theta / 5 if 18 <= j <= 22 else 0)
                for j, w in enumerate(masses)]
    check(min(residual) >= 0, "type deficits")
    check((1 - sum(masses) + sum(residual)) / (1 - theta) == 1, "residual mass")
    for a, b in product(range(5), repeat=2):
        types = Counter()
        for c in range(5):
            alice = set(range(4*a, 4*a + 4)) | set(range(20, 56))
            bob = {4*j + k for j in range(5) for k in range((j*b+c) % 5)}
            padding = 22 - len(bob)
            bob.update(range(20, 38))
            bob.update(range(56, 56 + padding))
            j = len(alice & bob)
            check(len(alice) == len(bob) == 40 and max(bob) < 80, "type range")
            check(j == 18 + (a*b+c) % 5, "product offset")
            check((len(alice ^ bob) - 80 + 2*(18+c+a*b)) % 5 == 0, "xor offset")
            types[j] += 1
        for j, w in enumerate(masses):
            check(residual[j] + theta*types[j]/5 == w, "common mixture")
    for v in product(range(4), repeat=5):
        spread = max(v) - min(v)
        for step in range(1, 5):
            gap = max(abs(v[j] - v[(j + step) % 5]) for j in range(5))
            check(4*gap >= spread, "cyclic separation")
    check(F(5*32**2, 4*2**22) < F(1, 512), "decoder tail")
    print("common law OK  125 active encodings, 41 types, 1024 shift vectors")


def tables():
    # All probability couplings with denominator four on the CRT grid.
    joints = [v for v in product(range(5), repeat=6) if sum(v) == 4]

    def marginal(v):
        return (sum(v[:3]),) + tuple(v[i]+v[i+3] for i in range(3))

    pairs = [(x, y) for x in joints for y in joints if marginal(x) == marginal(y)]
    nested_count = 0
    for table in bits(6):
        a, b = ({i for i, v in enumerate(row) if v} for row in (table[:3], table[3:]))
        nested = a <= b or b <= a
        rectangle = not a or not b or a == b
        nested_count += nested
        def accepted(v):
            return sum(x*y for x, y in zip(v, table))
        best = -4
        for x, y in pairs:
            u, v = accepted(x), accepted(y)
            best = max(best, u - v)
            if rectangle:
                check(v >= 2*u - 4, "rectangle coupling")
                for size in range(1, 5):
                    check(size*(4-u)+(5-size)*v >= min(2*size, 4*(5-size)), "cutoff")
        check(best <= 2 if nested else best == 4, ("checkerboard", table, best))
    check(nested_count == 46, "nested table count")
    print("top tables OK  46 nested, 18 checkerboards,", len(pairs), "coupling pairs")


def transitions():
    checked = 0
    for weights in product(range(-3, 4), repeat=5):
        d = len(weights)
        # The first coordinate is the bias. Negative division must round down.
        for z in bits(4):
            s = [sum((w // (2**j))*bit for w, bit in zip(weights, (1,)+z))
                 for j in range(3)]
            check(s[-1] <= 0, "last scale")
            hits = int(0 <= s[0] <= d)
            for lo, hi in zip(s, s[1:]):
                check(0 <= lo - 2*hi <= d, "scale remainder")
                hits += int(0 <= hi <= d < lo <= 3*d)
            check(hits == int(s[0] >= 0), ("disjoint", weights, z, s))
            checked += 1
    print("integer scales OK ", checked, "signed threshold evaluations")


def circle():
    # Full distribution of the sum of independent stochastic roundings.
    # At each grid point every choice has common denominator P**len(values).
    cases = [(1, -1), (-2, 0, 1, 1), (1, 2, -1), (-3, 1, -1, 2, 0),
             (3, -2, 1, 1), (0, -2, -1, -1), (2, -3, 2, -1, 0, 0)]
    trials = 0
    for values in cases:
        d = sum(values)
        modulus = 128*max(1, abs(d)) + 2
        k = isqrt(16*len(values) - 1) + 1
        for p in (2, 3):
            q = 1
            while q < 128*k:
                q *= p
            errors = 0
            grid = Counter()
            for h in range(modulus):
                grid[(h*d) % modulus] += 1
                law = {0: 1}
                for w in values:
                    base, remainder = divmod(q*h*w, modulus)
                    new = Counter()
                    for u, mass in law.items():
                        new[u+base] += mass*(modulus-remainder)
                        new[u+base+1] += mass*remainder
                    law = new
                den = modulus**len(values)
                check(sum(law.values()) == den, "rounding mass")
                check(sum(c*m for c, m in law.items())*modulus == den*q*h*d,
                      "rounding mean")
                tail = sum(m for c, m in law.items() if abs(c*modulus-q*h*d) > k*modulus)
                check(64*tail <= den, "rounding tail")
                errors += sum(m for c, m in law.items()
                              if (min(c % q, -c % q) <= k) != (d == 0))
            check(len(grid) == modulus // gcd(d, modulus), "grid")
            check(len(set(grid.values())) == 1, "grid uniformity")
            check(16*errors < modulus*den, ("circle error", values, p))
            trials += 1
    for p in (2, 3):
        for a in (1, 2, 3):
            q = p**a
            for n in range(3*q+1):
                digits = [comb(n, p**i) % p for i in range(a)]
                check(sum(v*p**i for i, v in enumerate(digits)) == n % q, "Lucas digits")
                for r in range(q):
                    eq = 1
                    for i, v in enumerate(digits):
                        eq = eq * (1 - pow(v-r//(p**i), p-1, p)) % p
                    check(eq == int(n % q == r), "lookup")
    print("circle OK ", trials, "complete rational laws and prime-power lookups")


def prefix_hash():
    # Shared maps on all prefixes of length 0, 1 and 2, into two buckets.
    codes = tuple(bits(3))
    errors = Counter()
    for hashes in bits(7):
        for x, y in product(codes, repeat=2):
            u = v = total = 0
            for a, b in zip(x, y):
                total += (1-a)*b*int(hashes[u] == hashes[v])
                u, v = 2*u+1+a, 2*v+1+b
            for p in (2, 3):
                out = pow(1-total, p-1, p)
                check(out in (0, 1), "Booleanization")
                errors[p, x, y] += int(out != (x >= y))
    # A false match can only occur strictly after the first difference.
    for (p, x, y), n in errors.items():
        risky = sum(x[:j] != y[:j] and x[j] < y[j] for j in range(3))
        check(2*n <= risky*128, ("prefix", p, x, y))
    print("prefix hashing OK  128 maps, all three-bit comparisons")

def witnesses():
    # Four blocks of length two. Each term has a support mask and a ones mask.
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(8), 2)]
    family = [(mask, mask & sign) for mask in pairs for sign in (0, 85, 170)]
    family += [(255, 85), (255, 170), (15, 4), (252, 8), (63, 12)]
    restrictions = []
    for positions in bits(4):
        live = sum(1 << (2*i+j) for i, j in enumerate(positions))
        for frozen in bits(4):
            base = sum(x << (2*i+1-j) for i, (x, j) in enumerate(zip(frozen, positions)))
            restrictions.append((live, base))
    for count in (2, 4):
        for (a, u), (b, v) in combinations(family[::4], 2):
            w = (a | b).bit_count()
            hits = sum(((a | b) & live).bit_count() >= count and
                       ((base ^ u) & a & ~live) == ((base ^ v) & b & ~live) == 0
                       for live, base in restrictions)
            bound = F(comb(w, count), 2**count)*F(3, 4)**max(0, w-count)
            check(F(hits, len(restrictions)) <= bound, ("union", a, b, count))

    # Six live sites in six length-two blocks let a size-four cover fail.
    # Enumerate all size-four covers, then count every ordered witness
    # of one or two steps, including jumps of four or more in one step.
    failures = Counter()
    opportunities = Counter()
    pairs = [(1 << i) | (1 << j) for i, j in combinations(range(12), 2)]
    families = [
        [(q, q) for q in pairs if q < 1024],
        [(q, q) for q in pairs],
        [(q, q & sign) for q in pairs for sign in (0, 1365, 2730)]
        + [(4095, 0), (1365, 0), (2730, 0), (341, 1), (217, 0)]]
    for positions in bits(6):
        locations = [1 << (2*i+j) for i, j in enumerate(positions)]
        live = sum(locations)
        covers = tuple(map(sum, combinations(locations, 4)))
        for family in families:
            base = 0
            terms = [a & live for a, u in family if ((base ^ u) & a & ~live) == 0]
            supports = [a & live for a, u in family]
            for tag, faces in (("AND", terms), ("MOD", supports)):
                faces = [a for a in faces if a.bit_count() >= 2]
                for budget in (0, 2):
                    opportunities[tag, budget] += 1
                    if any(sum((a & ~cover).bit_count() >= 2 for a in faces) <= budget
                           for cover in covers):
                        continue
                    failures[tag, budget] += 1
                    if tag == "AND":
                        first = sum(a.bit_count() >= 4 for a in faces)
                        second = sum((b & ~a).bit_count() >= 2
                                     for a in faces if a.bit_count() < 4 for b in faces)
                        check(F(first, budget+1) + F(second, (budget+1)**2) >= 1,
                              "ordered path multiplicity")
                    else:
                        edge_list = [q for a in faces for q in pairs if a & q == q]
                        ordered = sum((x & y) == 0 for x in edge_list for y in edge_list)
                        check(ordered >= (budget+1)**2, "disjoint pair multiplicity")
    check(all(0 < failures[key] < n for key, n in opportunities.items()),
          "nonvacuous covers")
    for t in range(1, 20):
        check(4*F(48*2, 4096)**t <= 4*F(1, 32)**t, "unordered bound")
        check(4*t*F(1, 256)**t <= 4*F(1, 32)**t, "ordered bound")
    print("witnesses OK ", len(restrictions), "restrictions, failure cases",
          tuple(failures[k] for k in sorted(failures)))


def grading():
    # Gram-Schmidt without normalizing to square roots. P has sign majority
    # of three, and |P|=(2+x_1*x_2)^2, so both flags are rational.
    u, size = 4, 16
    points = range(size)

    def char(x, mask):
        return (-1)**((x & mask).bit_count())

    weight = [2 + char(x, 3) for x in points]
    sign = [1 if (x & 7).bit_count() <= 1 else -1 for x in points]
    parity = [char(x, 15) for x in points]
    degree = max(s.bit_count() for s in points
                 if sum(sign[x]*weight[x]**2*char(x, s) for x in points))
    check(degree == 3, "test polynomial")

    def flag(inverse):
        basis = []
        op = [[F(0) for _ in points] for _ in points]
        for s in sorted(points, key=int.bit_count):
            v = [char(x, s)*(F(1, weight[x]) if inverse else F(weight[x])) for x in points]
            for _, w, norm in basis:
                c = sum(a*b for a, b in zip(v, w))/norm
                v = [a-c*b for a, b in zip(v, w)]
            norm = sum(a*a for a in v)
            check(norm > 0, "flag basis")
            r = s.bit_count()
            basis.append((r, v, norm))
            for x, y in product(points, repeat=2):
                op[x][y] += (r-F(u, 2))*v[x]*v[y]/norm
        return basis, op

    plus, a = flag(False)
    minus, b = flag(True)
    energy = weighted = changed = count = F(0)
    for x, y in product(points, repeat=2):
        check(b[x][y] == -parity[x]*parity[y]*a[x][y], "flag duality")
        distance = (x ^ y).bit_count()
        if distance:
            check(abs(a[x][y]) <= F(1, 2), "entry cap")
        count += int(distance == 1 and sign[x] != sign[y])
        energy += a[x][y]**2
        weighted += distance*a[x][y]**2
        changed += (b[x][y]*sign[y]-a[x][y]*sign[x])**2
    check(weighted <= energy == F(u*size, 4), "mass comparison")
    check(count <= 2*changed, "edge deficit")
    law = Counter()
    for (r, v, nv), (s, w, nw) in product(plus, minus):
        inner = sum(v[x]*w[x]*sign[x] for x in points)
        law[r, s] += inner**2/(nv*nw*size)
        check(s-r <= degree or inner == 0, "one-sided displacement")
    for i in range(u+1):
        check(sum(law[i, j] for j in range(u+1)) == F(comb(u, i), size)
              == sum(law[j, i] for j in range(u+1)), "binomial coupling")
    check(sum(prob*(s-r)**2 for (r, s), prob in law.items()) * size == changed,
          "sensitivity norm")
    print("weighted grades OK  dual flags and displacement on 16 vertices")


def coupling():
    # One pair of blocks of length three. Compare the entire joint law of
    # (live set, first completion, second completion) in two experiments.
    columns = (9, 18, 36)
    direct, grouped = Counter(), Counter()
    for base in range(64):
        for live in columns:
            for flip in range(64):
                if flip & ~live == 0:
                    direct[live, base, base ^ flip] += 1
        for mask in range(64):
            for control in range(8):
                changed = sum(col & mask for i, col in enumerate(columns) if control >> i & 1)
                for live in columns:
                    x = base ^ changed
                    grouped[live, x, x ^ (mask & live)] += 1
    check(grouped == Counter({k: v*128 for k, v in direct.items()}), "pair coupling")
    for j in range(65):
        a = F(j, 64)
        check(min(a, 1-a) <= 2*a*(1-a), "freeze error")
    print("column resampling OK ", len(direct), "joint atoms")


def circuits():
    for length in (1, 2, 3):
        m = 2
        mask = (1 << length) - 1
        odd = tuple(a for a in range(mask+1) if a.bit_count() % 2)
        for raw in product(range(mask+1), repeat=2*m):
            true_count = distance = and_count = modular = sym = mod_distance = 0
            for x, y in zip(raw[::2], raw[1::2]):
                a, b = x.bit_count() % 2, y.bit_count() % 2
                true_count += a*b
                distance += a ^ b
                and_count += sum(x == u and y == v for u, v in product(odd, repeat=2))
                weights = (x.bit_count(), y.bit_count(), x.bit_count()+y.bit_count())
                par = [int((3*w+3) % 6 == 0) for w in weights]
                mod_distance += par[2]
                modular += par[0] + par[1] - par[2]
                for w, width, sign in zip(weights, (length, length, 2*length), (1, 1, -1)):
                    for i in range(1, width+1):
                        coeff = sign if i % 2 else -sign
                        sym += int(w >= i) if coeff > 0 else int(w < i) - 1
                if length == 1:
                    for modulus in (3, 6):
                        check(int((x+y-2) % modulus == 0) == x*y, "AND by residue")
            check(true_count == and_count and modular == sym == 2*true_count,
                  ("short circuits", raw))
            check(distance == mod_distance,
                  "distance parity")
    for m in range(1, 18):
        for count in range(m+1):
            for subset in bits(5):
                z = subset[0] - 1
                for j in range(1, m+1):
                    z += ((subset[j % 5]-subset[(j-1) % 5]) % 6)*int(count >= j)
                check(int(z % 6 == 0) == subset[count % 5], "telescoping residues")
    print("circuits OK  all masks at lengths 1 to 3, all 32 residue targets")


def main():
    field_check()
    common_law()
    tables()
    transitions()
    circle()
    prefix_hash()
    witnesses()
    grading()
    coupling()
    circuits()
    print("PASS Seam 41L")


if __name__ == "__main__":
    main()
