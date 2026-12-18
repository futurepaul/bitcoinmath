"""Finite positive and negative controls for Seam 55X. No approximate phases."""
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, prod

digest = sha256()
mutations = set()
checks = 0


def equal(observed, expected, label):
    if observed != expected:
        raise RuntimeError((label, observed, expected))


def test(label, observed, expected, **mutants):
    """Run the very same oracle on the calculation and on each faulty variant."""
    global checks
    equal(observed, expected, label)
    checks += 1
    digest.update(repr((label, observed)).encode("ascii") + b"\n")
    for name, wrong in mutants.items():
        if name in mutations:
            raise RuntimeError(("duplicate mutant", name))
        try:
            equal(wrong, expected, label)
        except RuntimeError:
            mutations.add(name)
            digest.update(repr((name, wrong)).encode("ascii") + b"\n")
        else:
            raise RuntimeError(("surviving mutant", name))


def parity(v):
    return v.bit_count() & 1


def sign(v):
    return 1 - 2 * parity(v)


def delta(x, y):
    return int(x == y)


def rank(rows, p):
    a = [list(row) for row in rows]
    if not a:
        return 0
    r = 0
    for c in range(len(a[0])):
        for j in range(r, len(a)):
            if a[j][c] % p:
                break
        else:
            continue
        a[r], a[j] = a[j], a[r]
        inv = pow(a[r][c], -1, p)
        a[r] = [x * inv % p for x in a[r]]
        for i in range(r + 1, len(a)):
            z = a[i][c]
            a[i] = [(x - z*y) % p for x, y in zip(a[i], a[r])]
        r += 1
    return r


def pair_laws():
    # The prefix u is stored in the high bits. Scale nu x mu by |U_b|.
    entries = 0
    for b in range(2, 7):
        n = (1 << b) - 1
        cube = range(n + 1)
        g = Counter()
        err = Counter()
        live = Counter()
        for u in range(1 << (b - 1)):
            a, c = 2*u, 2*u + 1
            for x, w in ((a, sign(u)), (c, -sign(u))):
                g[x, c] += n*w
                for y in range(1, n+1):
                    err[x, y] += w*(1 - n*delta(y, c))
            if u:
                live.update(((a, c), (c, a), (c, c)))
        for x, y in product(cube, repeat=2):
            target = sign(x)*int(y > 0)
            test("G+E", g[x, y]+err[x, y], target)
            test("G entry", g[x, y], n*sign(x)*delta(y, x | 1))
            test("paired mask", live[x, y], int(x >= 2 and x//2 == y//2 and (x | y) % 2))
            entries += 1
        for x in cube:
            test("marginals", (sum(g[x, y] for y in cube), sum(g[y, x] for y in cube),
                               sum(err[x, y] for y in cube), sum(err[y, x] for y in cube)),
                 (n*sign(x), 0, 0, 0))
        test("eligible pairs", (sum(live.values()), len(live)), (3*(n//2), 3*(n//2)))
        if b == 5:
            test("nonzero boundary", (g[1, 1], err[0, 1], live[2, 3]), (-31, -30, 1),
                 no_diagonal=(0, err[0, 1], 1), uniform_error=(-31, 1, 1),
                 reverse_only=(-31, -30, live[2, 2]))
            # Inverse inclusion-exclusion, with all four orders present.
            coords = [(0, 1), (1, 1), (2, 3), (6, 7)]
            original = [sign(x)*int(y > 0) for x, y in coords]
            terms = Counter()
            for flags in product((0, 1), repeat=4):
                terms[sum(flags)] += prod(err[z] if f else w for z, f, w in zip(coords, flags, original))
            good = prod(g[z] for z in coords)
            right = good+sum((-1)**(r+1)*terms[r] for r in range(1, 5))
            test("error reconstruction", right, prod(original),
                 all_positive=good+sum(terms[r] for r in range(1, 5)),
                 no_fourth=right+terms[4])
            test("nonvanishing orders", tuple(abs(terms[r]) for r in range(5)),
                 tuple(comb(4, r)*30**r for r in range(5)))
    print("paired entries", entries, "quartic live pairs", 45)


def cyclic_product(a, b):
    return tuple(sum(a[i]*b[(j-i) % len(a)] for i in range(len(a))) for j in range(len(a)))


def canonical(hist):
    # Reduction modulo 1+z+...+z^(p-1).
    return tuple(c-hist[-1] for c in hist[:-1])


def phase_checks():
    for p in (2, 3, 5):
        # Test a product of two genuine quadratics, with asymmetric lower terms.
        bits = lambda x: [(x >> i) & 1 for i in range(5)]

        def f(x, y, drop=False):
            a, b, c, d, e = bits(x)
            h, i, j, k, l = bits(y)
            return ((a*b+c*i+e*l)*(j*k+d*h+int(not drop)*a*e)+b*c*l+x%2+2*i) % p

        for first, second in product(range(2), repeat=2):
            values = [0]*256
            for z in range(256):
                x, y = 2*(z & 15), 2*(z >> 4)
                values[z] = (f(x+first, y+second)-f(x+1, y+1)) % p
            coeff = values[:]
            for bit in (1 << i for i in range(8)):
                for z in range(256):
                    if z & bit:
                        coeff[z] = (coeff[z]-coeff[z ^ bit]) % p
            test("degree drop", tuple(coeff[z] for z in range(256) if z.bit_count() >= 4), (0,)*163)
            if first == second == 0:
                test("cubic attained", max(z.bit_count() for z in range(256) if coeff[z]), 3)
        # Signed gaps scaled by 31^2 and independent histogram expansion.
        def gap(drop=False):
            count = [0]*p
            for x, y in product(range(1, 32), repeat=2):
                count[f(0, y, drop)] += 1
                count[f(x, y, drop)] -= 1
            return tuple(count)

        exp = [0]*p
        for x, y in product(range(32), range(1, 32)):
            exp[f(x, y)] += 31*delta(x, 0)-int(x != 0)
        test("signed histogram", gap(), tuple(exp), **{
            "reversed_gap_"+str(p): tuple(-c for c in exp),
            "erased_quadratic_"+str(p): gap(True)})
        test("mass", sum(exp), 0)
        test("sharp puncture", canonical(tuple(31**2*(delta(z, 1)-delta(z, 0)) for z in range(p))),
             canonical(tuple(31**2*(delta(z, prod(1-x for x in bits(0))) -
                                   delta(z, prod(1-x for x in bits(17)))) for z in range(p))))
        # Scalar derivative identity on F_p^2, including the translation character.
        field = range(p)
        value = lambda x, y: (x*y+x+2*y) % p

        def fourier(a, b):
            out = [0]*p
            for x, y in product(field, repeat=2):
                out[(value(x, y)-a*x-b*y) % p] += 1
            return tuple(out)

        left = cyclic_product(fourier(1, 0), tuple(fourier(0, 1)[-i] for i in field))
        right, wrong = [0]*p, [0]*p
        for x, y, u, v in product(field, repeat=4):
            z = value(x+u, y+v)-value(x, y)-x+y
            right[(z-u) % p] += 1
            wrong[z % p] += 1
        test("translated character", canonical(tuple(right)), canonical(left),
             **{"lost_shift_"+str(p): canonical(tuple(wrong))})
        print("prime", p, "signed gaps", gap(), "derivative", canonical(left))


def two_marks():
    # For a quadratic on three triples, evaluate the whole paired integral:
    # opposite marked sites, one unmarked mixture site, and two cross errors.
    n = 7
    sites = range(n+1)

    def energy(x, y, z):
        return (x & 1)*((x >> 1 & 1) + (x >> 2)) + (y & 1)*(
            (y >> 1 & 1) + (y >> 2)) + (z & 1)*((x >> 1 & 1)+(y >> 1 & 1))

    def entries(swap, kind):
        for x, y in product(sites, repeat=2):
            original = sign(x)*int(y != 0)
            good = n*sign(x)*delta(y, x | 1)
            mass = (original, good, original-good)[kind]
            if mass:
                yield (y, x, mass) if swap else (x, y, mass)

    def integral(i, j, p):
        counts = [0]*p
        for a, b, u in entries(False, i):
            for c, d, v in entries(True, j):
                for z, w in product(range(1, 8), repeat=2):
                    counts[(energy(a, c, z)-energy(b, d, w)) % p] += u*v
        return tuple(counts)

    # Build G on both sites independently from the dimension-two live inputs.
    for p in (2, 3, 5):
        first, second = [0]*p, [0]*p
        for x, y, z in product(sites, sites, range(1, 8)):
            if y:
                first[energy(x, y, z) % p] += sign(x)
            if x:
                second[-energy(x, y, z) % p] += sign(y)
        expected = cyclic_product(first, second)
        original = integral(0, 0, p)
        test("independent phase sums", original, expected)
        lower = [0]*p
        for a, c, h, j in product(range(4), range(4), range(2), range(2)):
            for z, w in product(range(1, 8), repeat=2):
                value = energy(2*a+h, 2*c+1, z)-energy(2*a+1, 2*c+j, w)
                lower[value % p] += n*n*sign(a)*sign(c)*(-1)**(h+j)
        good, left, right, both = [integral(i, j, p) for i, j in ((1, 1), (2, 0), (0, 2), (2, 2))]
        test("joint descent", tuple(lower), good)
        full = tuple(a+b+c-d for a, b, c, d in zip(good, left, right, both))
        test("phase contraction", full, expected, **{
            "omitted_cross_"+str(p): tuple(a+b for a, b in zip(full, both)),
            "unscaled_good_"+str(p): tuple(a-b+b//49 for a, b in zip(full, good))})
        test("nonzero good and error", all(any(canonical(v)) for v in (good, both, expected)), True)
        print("joint", p, "good", canonical(good), "cross", canonical(both), "sum", canonical(full))


def overlap_checks():
    # A two-group sum, a nonzero variance, and a distinct-site Bessel calculation.
    matrix = ((3, -2, 1), (1, 4, -1))
    signed = []
    for s in product((-1, 1), repeat=5):
        signed.append(sum(s[i]*s[2+j]*v for i, row in enumerate(matrix) for j, v in enumerate(row)))
    test("random signs", Q(sum(z*z for z in signed), 32), 32,
         lost_row=sum(x*x for x in matrix[0]))
    sums = []
    for s in product((0, 1), repeat=5):
        sums.append(sum(s[i]*s[2+j]*v for i, row in enumerate(matrix) for j, v in enumerate(row)))
    mean = Q(sum(sums), 32)
    variance = sum((z-mean)**2 for z in sums)/32
    test("orthogonal halves", (mean, variance), (Q(3, 2), Q(32+20+20, 16)))
    # Densities of mu-delta_v on U_2. Unselected coordinates are integrated out.
    basis = [(0, 2), (0, 3), (1, 2), (1, 3)]
    vectors = [[prod(1-3*delta(x[j], 1) for j in pair) for x in product((1, 2, 3), repeat=4)]
               for pair in basis]
    gram = tuple(tuple(sum(x*y for x, y in zip(a, b)) for b in vectors) for a in vectors)
    test("ordinary Gram", gram, tuple(tuple(324*delta(i, j) for j in range(4)) for i in range(4)),
         repeated_tuple=gram[:3]+gram[:1])
    # Historical failure controls only. No lift or bilinear completion is used in (3).
    for modulus, length, divisor in ((9, 3, 6), (16, 4, 24)):
        hits = 0
        for v in product(range(3), repeat=length+1):
            t = [sum(x**i for x in v) for i in range(1, 5)]
            a, b, c, d = t
            expr = a**3-3*a*b+2*c if length == 3 else a**4-6*a*a*b+3*b*b+8*a*c-6*d
            direct = sum(prod(w) for w in combinations(v, length))
            test("integer polarization", expr, divisor*direct)
            hits += int(expr % modulus != 0)
        test("carry", divisor % modulus, (6 if length == 3 else 8),
             **{"lost_carry_"+str(modulus): divisor % (modulus//(3 if length == 3 else 2))})
        test("carry reached", hits > 0, True)
    form = ((1, 1, 1), (1, 0, 0), (1, 0, 0))
    vectors = list(product((0, 1), repeat=3))
    for v, w in product(vectors, repeat=2):
        lift = lambda z: (z[0]+2*z[0]*(z[1]+z[2])) % 4
        dot = sum(x*y*form[i][j] for i, x in enumerate(v) for j, y in enumerate(w))
        test("binary refinement", (lift(tuple(x ^ y for x, y in zip(v, w)))-lift(v)-lift(w)) % 4,
             2*dot % 4)
    test("isotropic subspace", (rank(form, 2), tuple(row[1:] for row in form[1:])),
         (2, ((0, 0), (0, 0))), cross_leak=(2, ((0, 1), (1, 0))))
    print("overlap signs", len(signed), "variance", variance, "Gram diagonal", gram[0][0])


def private_game():
    t = 4
    for j in range(t+1):
        weights = [1]*t+[2]
        value = sum(Q(w, (t+2)*2**(k-j)) for k, w in enumerate(weights) if k >= j)
        test("pattern value", value, Q(1, 3))
    for p in (2, 3, 5):
        for v in product(range(p), repeat=3):
            nz = sum(int(sum(x*y for x, y in zip(v, c)) % p != 0)
                     for c in product(range(p), repeat=3))
            test("list compression", Q(nz*p, p**3*(p-1)), int(any(v)))
    # Enumerate every retained subset of a 3-dimensional parent.
    slack = 0
    for subset in range(256):
        q = int(subset != 0)
        s = int(subset.bit_count() == 1)
        child = Q(int(subset & 15 != 0)+int(subset >> 4 != 0), 2)
        gain = 2*(q-child)
        test("child inequality", gain >= s, True)
        slack += int(gain > s)
    test("strict nonsingletons", slack, 22, singleton_only=0)
    # All clauses, including the pinned bit, at a five-bit puncture.
    for word in range(32):
        for tag, truth in product((0, 1), repeat=2):
            positives = [int(tag != label or truth != ((w >> j) & 1))
                         for label, w in enumerate((0, word)) for j in range(5)]
            test("signs", (len(positives)+1, int(truth and all(positives))),
                 (11, int(truth and (not tag or not word))))
    print("child subsets", 256, "strict", slack, "prefix value", value)


def apply_matrix(rows, x):
    return sum(parity(r & x) << i for i, r in enumerate(rows))


def xor_sum(values):
    v = 0
    for x in values:
        v ^= x
    return v


def encode_rows(z, columns, e):
    width = len(columns)
    return tuple(xor_sum(e[j] for i, j in enumerate(columns) if (z >> (r*width+i)) & 1)
                 for r in range(3))


def check_map(z, columns, e):
    a, b, c = encode_rows(z, columns, e)
    return (a ^ c) | ((b ^ c) << 3)


def project(z, positions):
    return sum(((z >> j) & 1) << i for i, j in enumerate(positions))


def spread(z, columns):
    return tuple(sum(((z >> (r*len(columns)+i)) & 1) << j for i, j in enumerate(columns))
                 for r in range(3))


def trace(rows, x, e, b):
    def chain(row, value, width):
        return tuple(parity((row & value) & ((1 << j)-1)) for j in range(1, width+1))
    X = apply_matrix(e, x)
    Y = apply_matrix(rows, X)
    return (tuple(chain(r, x, 3) for r in e), tuple(chain(r, X, 7) for r in rows),
            tuple(chain(r, Y, 3) for r in b))


def matrix_masks():
    e, b = tuple(range(1, 8)), (5, 6)
    cosets, projections, public, fourth = 0, 0, 0, 0
    for x in range(1, 8, 2):
        X = apply_matrix(e, x)
        seen = tuple(i for i in range(7) if X >> i & 1)
        hidden = tuple(i for i in range(7) if not X >> i & 1)
        test("support", (len(seen), len(hidden)), (4, 3))
        test("shortened kernel", tuple(v for v in range(8) if not apply_matrix([e[j] for j in hidden], v)),
             (0, x))
        buckets = {}
        for z in range(512):
            h = check_map(z, hidden, e)
            buckets.setdefault(h, []).append(z)
            rows = spread(z, hidden)
            truth = tuple(apply_matrix(b, apply_matrix(rows, apply_matrix(e, v))) for v in range(8))
            test("matrix entries", truth, tuple(apply_matrix((h & 7, h >> 3), v) for v in range(8)))
        allowed = tuple(h for h in range(64) if not apply_matrix((h & 7, h >> 3), x))
        test("image and multiplicities", tuple((h, len(buckets[h])) for h in sorted(buckets)),
             tuple((h, 32) for h in allowed))
        linear = [check_map(1 << j, hidden, e) for j in range(9)]
        coeff = [[w >> i & 1 for w in linear] for i in range(6)]
        dual = {apply_matrix(linear, w) for w in range(64)}
        test("dual spectrum", (rank(coeff, 2), tuple(sorted(w.bit_count() for w in dual))),
             (4, (0,)+(4,)*9+(6,)*6))
        for h, bucket in sorted(buckets.items()):
            cosets += 1
            for j in (1, 2, 3):
                for subset in combinations(range(9), j):
                    counts = Counter(project(z, subset) for z in bucket)
                    test("all conditional projections", tuple(counts[q] for q in range(1 << j)),
                         (32 >> j,)*(1 << j))
                    projections += 1
            # A depth-three adaptive query with distinct coordinates on each path.
            paths = Counter()
            for z in bucket:
                u = z & 1
                v = z >> (1+u) & 1
                w = z >> (3+2*u+v) & 1
                paths[u, v, w] += 1
            test("adaptive", tuple(paths[q] for q in product((0, 1), repeat=3)), (4,)*8)
        leak = min(w for w in dual if w.bit_count() == 4)
        values = [set(parity(z & leak) for z in bucket) for bucket in buckets.values()]
        test("first leak", (values.count({0}), values.count({1})), (8, 8))
        fourth += 1

        # Every allowed revealed matrix A admits the same number of completions
        # at every level. Check all its mask bits and all three layers of traces.
        legal_T = [((2 | ((x >> 1) & 1)) if i else 0) |
                   (((4 | ((x >> 2) & 1)) if j else 0) << 3) for i, j in product((0, 1), repeat=2)]
        eligible = 0
        for a in range(4096):
            A = spread(a, seen)
            valid = not apply_matrix(b, apply_matrix(A, X))
            offset = check_map(a, seen, e)
            counts = tuple(len(buckets.get(T ^ offset, ())) for T in legal_T)
            test("public fibers", counts, (32*int(valid),)*4)
            if not valid:
                continue
            eligible += 1
            base = trace(A, x, e, b)
            for T in legal_T:
                z = buckets[T ^ offset][(a+T) % 32]
                rows = tuple(u | v for u, v in zip(A, spread(z, hidden)))
                current = trace(rows, x, e, b)
                test("complete witness", current, base)
                test("read mask", tuple(xor_sum(((w ^ v) << i) for i, (w, v) in
                     enumerate(zip(seq, (0,)+seq))) for seq in current[1]), A)
                test("tag face", tuple(v for v in range(1, 8, 2)
                     if not apply_matrix(b, apply_matrix(rows, apply_matrix(e, v)))),
                     tuple(v for v in range(1, 8, 2) if not apply_matrix((T & 7, T >> 3), v)))
            public += 1
        test("visible multiplicity", eligible, 1024)
        if x == 1:
            def weight(w):
                return tuple(sorted((parity(w & z) for z in buckets[0])))
            test("sharp joint law", weight(leak), (0,)*32,
                 missing_column=weight(leak & (leak-1)), wrong_eligible=weight(1))
            test("visible support", seen, (0, 2, 4, 6), complement=hidden,
                 dropped_first=tuple(i for i in seen if i))
            test("mask rank", rank(coeff, 2), 4, deleted_check=rank(coeff[:3], 2))
            offset = check_map(1, seen, e)
            test("forbidden A", tuple(len(buckets.get(T ^ offset, ())) for T in legal_T), (0,)*4,
                 ignored_visible=tuple(len(buckets[T]) for T in legal_T))
            test("hidden mask", trace(spread(1, hidden), x, e, b), trace((0, 0, 0), x, e, b),
                 revealed_mask=trace(spread(1, seen), x, e, b))
    # Four wrong-tuple records even at coefficient zero.
    for c in (0, 1):
        clauses = [u for u in product((0, 1), repeat=3) if (u[0] ^ (c*u[1])) != u[2]]
        if not c:
            clauses = [(a, None, b) for a, _, b in clauses]
        for a, v, y in product((0, 1), repeat=3):
            failed = sum(a == i and (j is None or j == v) and y == k for i, j, k in clauses)
            test("copy multiplicity", (len(clauses), failed), (4, (2-c)*int(y != (a ^ c*v))))
    print("matrix cosets", cosets, "projections", projections, "first leaks", fourth, "visible", public)


def upgrades():
    # E already contains both selector rows for each tag. B starts with I.
    e, b = tuple(range(1, 8)), (5, 6)
    selectors = ((3, 2), (5, 4))

    def inject(labels):
        return tuple(0 if z is None else 1 << (selectors[i][1-z]-1)
                     for i, z in enumerate(labels))+(0,)

    def equations(rows):
        return tuple(xor_sum(e[j] for j in range(7) if (r ^ rows[2]) >> j & 1)
                     for r in rows[:2])

    # Vary all 15 kernel coordinates via a systematic basis and its complements.
    basis = [1 << i for i in range(15)]
    masks = []
    for w in [0, *basis, *((1 << 15)-1-v for v in basis), (1 << 15)-1]:
        shared = w & 127
        private = []
        for j in (7, 11):
            subset = (w >> j) & 15
            entry = sum((subset >> i & 1) << q for i, q in enumerate((2, 4, 5, 6)))
            syndrome = xor_sum(e[u] for u in range(7) if entry >> u & 1)
            private.append(entry ^ sum((syndrome >> i & 1) << q for i, q in enumerate((0, 1, 3))))
        rows = (shared ^ private[0], shared ^ private[1], shared)
        test("kernel", equations(rows), (0, 0))
        masks.append(rows)
    test("kernel basis", rank([[(r >> j) & 1 for r in rows for j in range(7)]
                               for rows in masks], 2), 15, only_shared=7)
    comparisons = 0
    for base in masks:
        def printed(labels):
            return tuple(a ^ b0 for a, b0 in zip(base, inject(labels)))
        for labels in product((None, 0, 1), repeat=2):
            rows = printed(labels)
            check = tuple(0 if z is None else (2 << i) | z for i, z in enumerate(labels))
            test("all flags", equations(rows), check)
            for i, z in enumerate(labels):
                if z is None:
                    continue
                next_labels = list(labels)
                next_labels[i] = None
                new = printed(next_labels)
                test("one changed slot", sum((v ^ w).bit_count() for v, w in zip(rows, new)), 1)
                for x in range(1, 8, 2):
                    if apply_matrix(check, x):
                        continue
                    old_trace = trace(rows, x, e, b)
                    test("same private trace", trace(new, x, e, b), old_trace)
                    if comparisons == 0:
                        faulty = list(new)
                        faulty[i] ^= 1 << (selectors[i][z]-1)
                        test("selector orientation", trace(new, x, e, b), old_trace,
                             selected_instead=trace(faulty, x, e, b))
                    comparisons += 1
    test("upgrade count", comparisons, 32*16, one_child=32*8)
    print("injected masks", len(masks), "unchanged private traces", comparisons)


def leaves(f):
    if type(f) is int:
        return [f]
    if type(f) is bool:
        return []
    return leaves(f[1])+leaves(f[2])


def compute(f, x):
    if type(f) is bool:
        return f
    if type(f) is int:
        return bool((x >> (abs(f)-1) & 1) ^ int(f < 0))
    return (compute(f[1], x) and compute(f[2], x)) if not f[0] else (compute(f[1], x) or compute(f[2], x))


def clean(f, var=0, value=False):
    if type(f) is bool:
        return f
    if type(f) is int:
        return (value ^ (f < 0)) if abs(f) == var else f
    op, left, right = f
    a, b = clean(left, var, value), clean(right, var, value)
    if type(a) is bool:
        return a if a == bool(op) else b
    if type(b) is bool:
        return b if b == bool(op) else a
    for leaf, sibling in ((a, b), (b, a)):
        if type(leaf) is int and abs(leaf) in map(abs, leaves(sibling)):
            fixed = (not op) ^ (leaf < 0)
            return clean((op, leaf, clean(sibling, abs(leaf), fixed)))
    return (op, a, b)


def forcing(f, j, value):
    if type(f) is not tuple:
        return 0
    op, a, b = f
    return sum(int(abs(u) == j and ((u < 0) ^ value) == op)
               if type(u) is int else forcing(u, j, value) for u in (a, b))


def formula_checks():
    formulas = [(op, (p, i, j), (q, k, h)) for op, p, q in product((0, 1), repeat=3)
                for i, j, k, h in product((1, -1, 2, -2, 3), repeat=4)]
    formulas += [(0, 1, (1, (0, -1, 2), (0, 3, -2))), (1, (0, 1, 2), (0, 1, 3))]
    tight = repeated = 0
    for f in formulas:
        g = clean(f)
        table = tuple(compute(f, x) for x in range(8))
        test("sibling reduction", tuple(compute(g, x) for x in range(8)), table)
        size = len(leaves(g))
        if size < 2:
            continue
        total = 0
        for j in (1, 2, 3):
            r = sum(abs(w) == j for w in leaves(g))
            repeated += int(r > 1)
            for value in (False, True):
                h = clean(g, j, value)
                credit = r+forcing(g, j, value)
                total += credit
                drop = size-len(leaves(h))
                tight += int(credit == drop and credit > 0)
                test("drop", r <= credit <= min(2*r, drop), True)
                mask = 1 << (j-1)
                for x in range(8):
                    if bool(x & mask) != value:
                        continue
                    alive = [i for i in (1, 2, 4) if i != mask]
                    test("surviving flips", tuple(compute(h, x) != compute(h, x ^ i) for i in alive),
                         tuple(table[x] != table[x ^ i] for i in alive))
        test("conditional credit", total, 3*size)
    g = formulas[-1]
    r = sum(abs(v) == 1 for v in leaves(g))
    credit = tuple(r+forcing(g, 1, x) for x in (False, True))
    test("heavy repeated", credit, (4, 2), single_credit=(2, 1),
         reversed_forcing=tuple(reversed(credit)))
    # Threshold A=5/4, l=3. This variable is heavy, one copy would not be.
    test("heavy test", 3*r > Q(5, 4)*len(leaves(g)), True, distinct_only=3 > Q(5, 4)*len(leaves(g)))
    for l in range(2, 10):
        for z in range(l+1):
            increments = [Q(z-int(i < z), l-1)-Q(z, l) for i in range(l)]
            test("uniform fraction", (sum(increments), max(map(abs, increments)) <= Q(1, l-1)), (0, True))
    # OR over unrelated formulas, with signs chosen to give a strict nonzero gap.
    selected = [(0, 1, 2), (0, -1, 3), (0, 2, -3)]
    rows = [tuple(int(compute(f, x)) for f in selected) for x in range(8)]
    answers = list(map(max, rows))
    gaps = sum(sign(i)*v for i, v in enumerate(answers))
    pos = 0
    for x in range(8):
        if answers[x]:
            edges = sum(not answers[x ^ j] for j in (1, 2, 4))
            pos += edges
            for i, v in enumerate(rows[x]):
                if v:
                    test("firing", edges <= sum(not rows[x ^ j][i] for j in (1, 2, 4)), True)
    total = sum(answers[x] != answers[x ^ j] for x in range(8) for j in (1, 2, 4))
    test("edge orientation", total, 2*pos, missed_endpoint=pos)
    test("nonzero parity", gaps, -1, wrong_orientation=-gaps, canceled=0)
    test("signed flip gap", Q(gaps, 4), Q(sum(answers[x]-answers[x ^ j]
         for x in range(8) if not parity(x) for j in (1, 2, 4)), 12))
    print("formulas", len(formulas), "repeated", repeated, "tight credits", tight,
          "signed gap", Q(gaps, 4), "changing flips", total)


def affine_checks():
    # Exhaust the subset-sum claim at the minimal p-1 nonzero coefficients.
    for p in (2, 3, 5):
        for coeff in product(range(1, p), repeat=p-1):
            counts = Counter(sum(a*b for a, b in zip(coeff, x)) % p
                             for x in product((0, 1), repeat=p-1))
            test("subset sums", (len(counts), min(counts.values()) >= 1), (p, True))
        test("tight rejection", sum(sum(x) == 0 for x in product((0, 1), repeat=p-1)), 1,
             **{"one_less_"+str(p): int(p-1 in range(p-1))})
    # Two systems with a common dense direction. Each row has a private residual.
    p = 3
    dense = (1, 1, 2, 2, 1, 2)
    systems = (((1, (0, 2), (1,)), (2, (3,), (0, 2))),
               ((2, (1, 4), (2,)), (1, (5,), (0, 1))))
    values = list(product((0, 1), repeat=6))

    def residual(x, test_row, pin):
        coeff, positions, allowed = test_row
        return (coeff*pin+sum(x[i] for i in positions)) % p in allowed

    def tree(system, pin, assignment, limit):
        for row in system:
            live = tuple(i for i in row[1] if i not in assignment)
            options = [assignment | dict(zip(live, z)) for z in product((0, 1), repeat=len(live))]
            ok = [residual(z, row, pin) for z in options]
            if not any(ok):
                return []
            if not all(ok):
                if limit == 0:
                    return []
                return [path for z in options for path in tree(system, pin, z, limit-1)]
        return [assignment]

    trees = {(pin, cap): [path for system in systems for path in tree(system, pin, {}, cap)]
             for pin in range(p) for cap in (1, 2)}
    full, truncated, no_pins = [], [], []
    for x in values:
        pin = sum(a*b for a, b in zip(dense, x)) % p
        actual = any(all(sum((c*d+int(i in supp))*x[i] for i, d in enumerate(dense)) % p in allow
                         for c, supp, allow in system) for system in systems)
        def accepts(q, cap):
            return any(all(x[i] == b for i, b in path.items()) for path in trees[q, cap])
        answer = sum(accepts(q, 2)*(1-pow((pin-q) % p, p-1, p)) for q in range(p))
        test("dense pins", answer, int(actual))
        full.append(int(actual))
        truncated.append(int(accepts(pin, 1)))
        no_pins.append(int(any(accepts(q, 2) for q in range(p))))
    test("bank OR", tuple(full), tuple(int(any(all(residual(x, row, sum(a*b for a, b in zip(dense, x)))
         for row in system) for system in systems)) for x in values),
         no_pins=tuple(no_pins), early_stop=tuple(truncated))
    # A small point-table barrier. Every rank-two choice of two independent
    # directions in F_2^2 preserves distance one from affine truth tables.
    barrier = 0
    for a, b, c in product(range(1, 4), range(1, 4), range(4)):
        if a == b:
            continue
        truth = tuple(int((c ^ (a*u) ^ (b*v)) == 3) for u, v in product((0, 1), repeat=2))
        dist = min(sum(z != ((h*u+j*v+k) % 2) for z, (u, v) in zip(truth, product((0, 1), repeat=2)))
                   for h, j, k in product((0, 1), repeat=3))
        test("projection distance", dist, 1)
        barrier += 1
    print("pinned truth count", sum(full), "unpinning", sum(no_pins), "rank-two projections", barrier)


def switching():
    terms = (((0, 1), (1, 1)), ((1, 0), (2, 0)), ((3, 1), (4, 0)), ((0, 0), (4, 1)))
    def first(state):
        for term in terms:
            if all(state[i] in (-1, b) for i, b in term):
                return term
        return ()

    def paths(state, batches=()):
        term = first(state)
        stars = [j for j, (i, _) in enumerate(term) if state[i] == -1]
        if not stars:
            return
        for ans in product((0, 1), repeat=len(stars)):
            updated = list(state)
            for j, bit in zip(stars, ans):
                updated[term[j][0]] = bit
            batch = (term, tuple(stars), ans)
            more = batches+(batch,)
            if sum(len(entry[1]) for entry in more) >= 3:
                yield more
            else:
                yield from paths(updated, more)
    encodings = set()
    hist = Counter()
    for state in product((-1, 0, 1), repeat=5):
        for batches in paths(state):
            encoded, record = list(state), []
            for term, stars, ans in batches:
                for j in stars:
                    i, v = term[j]
                    encoded[i] = v
                record.append((stars, ans))
            code = (tuple(encoded), tuple(record))
            test("injection", code in encodings, False)
            encodings.add(code)
            restored = list(encoded)
            positions = []
            for stars, ans in record:
                term = first(restored)
                for j, bit in zip(stars, ans):
                    i = term[j][0]
                    restored[i] = bit
                    positions.append(i)
            for i in positions:
                restored[i] = -1
            test("recovery", tuple(restored), state)
            rho = Q(1, 200)
            def weight(s):
                return prod(rho if bit == -1 else (1-rho)/2 for bit in s)
            test("star odds", weight(state)/weight(encoded), Q(2, 199)**len(positions))
            hist[len(positions)] += 1
    test("batch lengths", tuple(sorted(hist)), (3, 4))
    test("encoding count", len(encodings), sum(hist.values()),
         lost_overshoot=hist[3], no_answers=len({(z, tuple(a for a, _ in rec)) for z, rec in encodings}))
    # Independent parity completion of one live literal per bundle.
    words = list(product((0, 1), repeat=6))
    count = Counter()
    for x in words:
        y = tuple(x[2*i] ^ x[2*i+1] for i in range(3))
        count[y] += 1
        test("last cube", int(sum(y) >= 2), int(sum(x[2*i] != x[2*i+1] for i in range(3)) >= 2))
    test("bundle law", tuple(sorted(count.values())), (8,)*8)
    print("switch records", len(encodings), "lengths", tuple(sorted(hist.items())))


if __name__ == "__main__":
    pair_laws()
    phase_checks()
    two_marks()
    overlap_checks()
    private_game()
    matrix_masks()
    upgrades()
    formula_checks()
    affine_checks()
    switching()
    print("exact checks", checks, "mutants rejected", len(mutations))
    print("transcript", digest.hexdigest())
