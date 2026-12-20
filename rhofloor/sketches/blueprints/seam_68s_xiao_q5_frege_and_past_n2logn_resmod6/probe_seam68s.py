"""Exact finite audits for 68S. The runtime checks also run with optimization."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod


def check(value, label):
    if not value:
        raise RuntimeError(label)


def words(q, n):
    return product(range(q), repeat=n)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            x = v[j]
            if x % p:
                if j not in pivots:
                    pivots[j] = tuple(a * pow(x, -1, p) % p for a in v)
                    break
                v = [(a-x*b) % p for a, b in zip(v, pivots[j], strict=True)]
    return len(pivots)


# Every column is a projective point. A mask records positive and negative
# evaluations of a product on one representative of each projective point.
def canonical(v):
    scale = next(x for x in v if x)
    return tuple(scale*x % 3 for x in v)


def combine(pair, other):
    a, b = pair
    c, d = other
    return ((a & c) | (b & d), (a & d) | (b & c))


def profile(points, basis):
    masks = {(j, x): sum(1 << i for i, y in enumerate(points)
                         if dot(x, y) % 3 == j) for x in points for j in (1, 2)}
    full = (1 << len(points)) - 1

    @cache
    def value(cols):
        if not cols:
            return full, 0
        x = cols[-1]
        return combine(value(cols[:-1]), (masks[1, x], masks[2, x]))

    options = Counter((k, value(sub)) for block in basis for k in range(len(block)+1)
                      for sub in combinations(block, k))
    return value, options


def coeff(pair):
    pos, neg = pair
    return 2*(pos.bit_count()-neg.bit_count()) % 3


def ryser(cols):
    n = len(cols)
    ans = 0
    for k in range(1, n+1):
        for sub in combinations(cols, k):
            ans += (-1)**(n-k)*prod(sum(row)**2 for row in zip(*sub, strict=True))
    return ans % 3


def basis_orbits(d):
    pts = tuple(x for x in words(3, d) if any(x) and x == canonical(x))
    blocks = {b for b in combinations(pts, d) if rank(b, 3) == d}
    identity = tuple(x for x in pts if sum(x) == 1)
    mon = [(p, s) for p in permutations(range(d)) for s in product((1, 2), repeat=d)]
    check(len(blocks)*len(mon) == prod(3**d-3**i for i in range(d)), "GL coverage")
    owners = {}
    for b in sorted(blocks):
        if b in owners:
            continue
        orbit = {tuple(sorted(canonical(tuple(s[i]*v[j] % 3 for i, j in enumerate(p)))
                              for v in b)) for p, s in mon}
        check(orbit.issubset(blocks), "orbit stays in GL")
        check(orbit.isdisjoint(owners), "orbit disjointness")
        owners.update(dict.fromkeys(orbit, b))
    check(set(owners) == blocks, "exhaustive normalization")
    return pts, sorted(blocks), identity, Counter(owners.values())


def four_blocks(d, value, options, identity, count):
    # Count independent random projective bases with labelled subchoices.
    # Quotient a profile by global sign between blocks.
    states = Counter((k, value(sub)) for k in range(d+1)
                     for sub in combinations(identity, k))
    for left in (2, 1, 0):
        new = Counter()
        for (k, pr), mult in states.items():
            for (j, mask), weight in options.items():
                if k+j <= 2*d <= k+j+left*d:
                    a, b = combine(pr, mask)
                    new[k+j, (min(a, b), max(a, b))] += mult*weight
        states = new
    total = sum(states.values())
    check(total == count**3*comb(4*d, 2*d), "four block multiplicities")
    return F(sum(w for (k, mask), w in states.items() if not coeff(mask)), total)


@cache
def cosets(d):
    pts, blocks, identity, orbit = basis_orbits(d)
    value, options = profile(pts, blocks)
    hist, checked, least = Counter(), set(), comb(3*d, 2*d)
    nonzero = 0
    choices = list(combinations(range(3*d), 2*d))
    for b, w in orbit.items():
        if d == 3:
            # Put a nonzero square-free pair first, independently of S.
            i, j = next((i, j) for i, j in combinations(range(3), 2)
                        if any((b[i][u]*b[j][v]+b[i][v]*b[j][u]) % 3
                               for u, v in combinations(range(3), 2)))
            b = (b[i], b[j], b[3-i-j])
        for c in blocks:
            cols = identity+b+c
            hits = 0
            for j, idx in enumerate(choices):
                sub = tuple(sorted(cols[t] for t in idx))
                val = coeff(value(sub))
                if val:
                    if not hits:
                        hist[j+1] += 1
                        if sub not in checked:
                            check(ryser(sub) == val, "first minor via Ryser")
                            checked.add(sub)
                    hits += 1
            check(hits > 0, "nonzero doubled minor")
            least = min(least, hits)
            nonzero += w*hits
    three = 1-F(nonzero, len(blocks)**2*len(choices))
    four = four_blocks(d, value, options, identity, len(blocks))
    return len(orbit), len(blocks), tuple(sorted(hist.items())), least, three, four


def permanent_checks():
    # The unconditioned odd-field recurrence and a repeated-basis obstruction.
    for d in (2, 3):
        print("minors", d, cosets(d))
    for n in range(3, 25):
        # Repeated unit columns give the only feasible exponent profile (2,...,2).
        check(2*6**n < comb(4*n, 2*n), "identity blocks are not uniform")
    for n in (2, 3):
        w = [cols for cols in product(tuple(words(3, n)), repeat=n-1)]
        failures = sum(all(sum(prod(col[i] for col, i in zip(cols, order, strict=True))
                               for order in permutations(rows)) % 3 == 0
                           for rows in combinations(range(n), n-1)) for cols in w)
        print("uniform alpha", n, F(failures, len(w)))


def ordinary(cols):
    return sum(prod(v[j] for v, j in zip(cols, idx, strict=True))
               for idx in permutations(range(len(cols)))) % 3


def inverse(rows):
    aug = [list(v)+[int(i == j) for j in range(4)] for i, v in enumerate(rows)]
    for i in range(4):
        j = next(j for j in range(i, 4) if aug[j][i])
        aug[j], aug[i] = aug[i], aug[j]
        aug[i] = [a*aug[i][i] % 3 for a in aug[i]]
        for k in range(4):
            if k != i:
                aug[k] = [(x-aug[k][i]*y) % 3 for x, y in zip(aug[k], aug[i], strict=True)]
    return tuple(tuple(v[4:]) for v in aug)


@cache
def four_dim():
    cnt = Counter()
    for bits in product((1, 2), repeat=9):
        b = ((1,)*4,)+tuple((1,)+bits[i:i+3] for i in range(0, 9, 3))
        if rank(b, 3) == 4:
            a = inverse(b)
            check(all(dot(row, col) % 3 == int(i == j) for i, row in enumerate(b)
                      for j, col in enumerate(zip(*a, strict=True))), "inverse multiplication")
            minors = [ordinary(tuple(tuple(v[i] for i in subset) for v in rows))
                      for rows in combinations(a, 3) for subset in combinations(range(4), 3)]
            cnt[sum(bool(x) for x in minors)] += 1
    return tuple(sorted(cnt.items()))


# Fourier projector arithmetic in Z[z]/Phi_5, at primes two and three
# and before specialization. Store numerators, clearing 5 once per projector.
def cyclo(values, modulus):
    row = [0]*5
    for exp, a in values:
        row[exp % 5] += a
    return tuple((x-row[4]) % modulus if modulus else x-row[4] for x in row[:4])


def projectors(modulus):
    zero = (0,)*4
    rows = []
    for a, b, k in words(5, 3):
        lhs = cyclo(((-a*i-b*(k-i), 1) for i in range(5)), modulus)
        rhs = cyclo([(-a*k, 5)], modulus) if a == b else zero
        check(lhs == rhs, "orthogonal after clearing denominators")
        rows.append(lhs)
    for k in range(5):
        check(cyclo(((-a*k, 1) for a in range(5)), modulus)
              == cyclo([(0, 5*int(k == 0))], modulus), "partition of unity")
    # A signed three-edge star, with orientation +,-,+ and charge 1.
    for a, b, c in words(5, 3):
        phase = cyclo([(a-b+c, 1), (1, -1)], modulus)
        check((phase == zero) == ((a-b+c) % 5 == 1), "signed star phase")
    return tuple(rows)


def degree(table, n, p):
    v = list(table)
    for i in range(n):
        for mask in range(1 << n):
            if mask & (1 << i):
                v[mask] -= v[mask ^ (1 << i)]
    return max((k.bit_count() for k, x in enumerate(v) if (x % p if p else x)), default=-1)


def mod_degrees():
    return tuple(max(degree([int(x.bit_count() % m == j) for x in range(1 << n)], n, p)
                     for j in range(m))
                 for p, m in ((2, 3), (3, 2), (0, 2)) for n in range(1, 10))


# Exact signed path formula (10) on a multiset. A clause is its unique
# falsifying pattern (mask, bits). z is a completed assignment.
CLAUSES = ((3, 0), (3, 0), (12, 0), (5, 1), (10, 8), (1, 1))


def signed_paths(clauses, live, z):
    violations = [m for m, b in clauses if z & m == b]
    easy = lambda used: sum((m & live & ~used).bit_count() <= 1 for m in violations)

    def visit(used):
        out = [F(1)]
        for m in violations:
            if (m & live & ~used).bit_count() > 1:
                target = used | (m & live)
                sub = visit(target)
                while len(out) <= len(sub):
                    out.append(F(0))
                for i, t in enumerate(sub):
                    out[i+1] -= t/easy(target)
        return out

    terms = visit(0)
    check(int(easy(0) == 0)*sum(terms) == int(not violations), "signed identity")
    return tuple(terms)


def path_weights(clauses):
    # Full-assignment averaging. On a compatible path multiply its
    # cylinder probability by 2^|U| before averaging over completions.
    p = F(1, 5)
    weights = [F(0)]*3
    for z in range(16):
        violations = [m for m, b in clauses if z & m == b]
        for live in range(16):
            terms = signed_paths(clauses, live, z)
            direct = int(all(z & m != b for m, b in set(clauses)))
            check((sum(terms) if all((m & live).bit_count() > 1 for m in violations)
                   else 0) == direct, "direct CNF truth")
            mass = p**live.bit_count()*(1-p)**(4-live.bit_count())/16

            def branch(rest, level, w):
                weights[level] += w
                for m in violations:
                    k = (m & rest).bit_count()
                    if k > 1:
                        new = rest & ~m
                        c = sum(t & new == 0 for t in violations)
                        branch(new, level+1, w*2**k/c)
            branch(live, 0, mass)
    check(all(w <= F(1, 4)**j for j, w in enumerate(weights)), "backwards mass")
    return tuple(weights)


def signed_checks():
    # These two hard steps share an old bit. Forgetting the overlap
    # incorrectly reopens a third violation at the next frontier.
    check(signed_paths(((3, 0), (14, 0), (18, 0)), 31, 0)
          == (1, F(-4, 3), F(1, 3)), "overlapping hard scopes")
    print("path masses", path_weights(CLAUSES), signed_paths(CLAUSES, 15, 0))
    check(path_weights(CLAUSES*2) == path_weights(CLAUSES), "repeated list")
    for n in range(1, 10):
        table = [int(x == 0) for x in range(1 << n)]
        check(degree(table, n, 0) == n, "unit CNF still full degree")
        # A linear combination of width-one CNFs computing parity
        # must pay for each odd word in the signed inner product.
        check(sum((-1)**x.bit_count()*(x.bit_count() % 2) for x in range(1 << n))
              == -(1 << (n-1)), "parity pairing")
    check(all((a-a**3) % 6 == 0 for a in range(6)), "CRT annihilator")
    check(mod_degrees() == tuple(range(1, 10))*3, "non-native degree")


# An exact version of the planted mixture from S-2. The uniform-Y arm
# is summed by character orthogonality, including the x=0 contribution.
def planted():
    v = (1, 2, 3, 4, 5, 1)
    sizes = Counter()
    hist = Counter()
    for x in words(6, 6):
        k = dot(x, v) % 6
        sizes[k] += 1
        for t in range(6):
            hist[k, t*k % 6] += 1
    res = []
    for keys in (range(6), [0], range(1, 6)):
        mass = F(0)
        real = F(0)
        imag = F(0)
        for k in keys:
            w = F(7, 10*6**6)+F(3*int(k == 0), 10*6**5)
            mass += sizes[k]*w
            # basis 1,zeta_6 with zeta_6^2=zeta_6-1
            for j, (a, b) in enumerate(((1, 0), (0, 1), (-1, 1),
                                        (-1, 0), (0, -1), (1, -1))):
                weight = F(3, 60)*hist[k, j]*w
                real += a*weight
                imag += b*weight
            real += F(7*int(k == 0), 10)*w
        check(imag == 0, "planted phase is real")
        res.append((mass, real/mass))
    return tuple(res)


def energy(rows):
    counts = Counter(tuple((a-b) % 3 for a, b in zip(x, y, strict=True))
                     for x in rows for y in rows)
    return sum(v*v for v in counts.values())


def geometry():
    # Small d=3 boundary inside a 4-simplex. A triangle belongs to two facets.
    faces = list(combinations(range(5), 3))
    facets = list(combinations(range(5), 4))
    rows = tuple(tuple(int(set(f).issubset(t)) for f in faces) for t in facets)
    counts = Counter(tuple(dot(x, r) % 2 for r in rows) for x in words(2, len(faces)))
    check(set(counts) == {x for x in words(2, 5) if sum(x) % 2 == 0}, "simplex image")
    check(set(counts.values()) == {64}, "simplex fibers")
    basis = tuple(tuple(int(i == j) for i in range(6)) for j in range(6))
    check(energy(basis) == 2*6**2-6, "independent row energy")
    sub = tuple(words(3, 2))
    check(energy(sub) == 9**3, "maximal energy")
    return rows, planted(), (energy(basis), energy(sub))
def residual_ok(recon, w, e):
    return recon == w and not any(e[1:])


def minor_vectors():
    # A=uu^t. The two ambient matrices differ only on a row and column.
    # w is deliberately left at its original scale to stay over the rationals.
    out = []
    for sign in (-1, 1):
        u = (F(sign, 2),)+(F(1, 2),)*3
        w = (F(0),)+u[1:]
        x = dot(w, w)
        a = dot(u, w)
        e = tuple(x*w[i]-a*u[i] for i in range(4))
        g = tuple(tuple((int(i == j)-u[i]*u[j])/x for j in range(4)) for i in range(4))
        recon = tuple(a*u[i]+dot(row, e) for i, row in enumerate(g))
        check(residual_ok(recon, w, e), "principal minor residual")
        check(not residual_ok(u, w, e), "detect wrong eigenvector")
        check(not residual_ok(recon, w, w), "detect residual outside mask")
        check(g[0][0]*e[0] == -a*u[0], "compressed inverse")
        out.append((x, a, e, g[0][0]))
    return tuple(out)


def star_price(edges, size):
    return min(len(c) for i in range(size+1) for c in combinations(range(size), i)
               if all(set(c).intersection(e) for e in edges))


def stars():
    edges = ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2))
    families = [frozenset(e for e, bit in zip(edges, m, strict=True) if bit)
                for m in words(2, len(edges))]
    cost = {s: star_price(s, 3) for s in families}
    check(all(cost[a | b] <= cost[a]+cost[b] for a in families for b in families),
          "subadditive center filtration")
    return tuple(Counter(cost.values())[i] for i in range(4))


def affine_semantics():
    # On each fixed foreign slice, nonconstant mod-two scores are affine.
    # Check every parity-output list of distinct nonconstant homogeneous
    # tests, and every two affine requirements on the premise side.
    rows = tuple(words(2, 3))
    masks = {r: sum(1 << j for j, x in enumerate(rows) if dot(r, x) % 2) for r in rows}
    reqs = tuple((r, v, masks[r] if v else 255 ^ masks[r]) for r in rows for v in range(2))
    counts = Counter()
    for selected in words(2, 7):
        output = [r for r, take in zip(rows[1:], selected, strict=True) if take]
        allowed = 255
        for r in output:
            allowed &= ~masks[r]
        basis = [r+(0,) for r in output]
        for r, v, m in reqs:
            for s, w, n in reqs:
                system = basis+[r+(v,), s+(w,)]
                bad = not (allowed & m & n)
                check(bad == (rank(system, 2) > rank([t[:3] for t in system], 2)),
                      "affine entailment")
                counts[bad] += 1
    return counts[False], counts[True]


def clause_kills():
    # Reachable equation residues after adjoining all remaining Boolean literals.
    out = []
    for width in range(1, 7):
        possible = {1}
        for _ in range(1, width):
            possible = {(r+v) % 6 for r in possible for v in (0, 1)}
        check(possible == {sum(z) % 6 for z in words(2, width) if any(z)}, "RT sum images")
        out.append(tuple(sorted(possible)))
    return tuple(out)


def endpoint_values():
    # Dense baseline plus independent single-bit changes. The mixed outer
    # chain appends each test three times before going on to the next.
    xrows = tuple(words(2, 6))
    masks = tuple(tuple(int(i != j) for i in range(6)) for j in range(6))
    ranks = tuple(rank(masks, p) for p in (2, 3))
    sizes = []
    for prime, other in ((2, 3), (3, 2)):
        for x in xrows:
            raw = []
            for row in masks:
                bit = int(dot(row, x) % prime == 1)
                for t in range(1, other+1):
                    raw.append(bit)
                    check(sum(raw) % other == t*bit % other, "one-query endpoint")
                    check((sum(raw)-bit) % other == (t-1)*bit % other, "append predecessor")
            sizes.append(len(raw))
    return ranks, sum(sizes)


def serves(order, columns):
    return tuple(int(order.index(i) < min((order.index(j) for j in range(len(order))
                                          if j not in allowed), default=len(order)))
                 for i, allowed in enumerate(columns))


def cover_test():
    rows = tuple(words(2, 3))
    # Three disjoint directed triangles have independent circulations 0,1.
    # Column labels are reindexed by the three binary prefix sums.
    outputs = []
    for x in rows:
        z = tuple(sum(x[:i]) % 2 for i in (1, 2, 3))
        outputs.append(z)
        check(all((z[i]-z[i-1]) % 2 == x[i] for i in (1, 2)), "prefix differences")
    check(sorted(outputs) == list(rows), "reachable diagonal")
    exact = tuple({i} for i in range(len(rows)))
    incidence = Counter(serves(order, exact) for order in permutations(range(8)))
    check(all(sum(v) == 1 for v in incidence), "singleton dual")
    check(set(incidence.values()) == {5040}, "every starting row")
    tri = tuple(set(range(3))-{(i+1) % 3} for i in range(3))
    trial = tuple(serves(o, tri) for o in permutations(range(3)))
    primal = tuple(F(1, 2) if sum(v) == 2 else F(0) for v in trial)
    check(all(sum(t*w for t, w in zip(col, primal, strict=True)) == 1
              for col in zip(*trial, strict=True)), "fractional primal")
    check(max(map(sum, trial)) == 2, "dual congestion")
    check(sum(primal) == F(3, 2), "primal total")
    return len(incidence), sum(incidence.values()), sum(primal)


def hadamard():
    words4 = tuple(words(2, 4))
    matrix = tuple(tuple((-1)**dot(x, y) for y in words4) for x in words4)
    check(all(dot(x, y) == 16*int(i == j) for i, x in enumerate(matrix)
              for j, y in enumerate(matrix)), "rectangle rank")
    return rank(matrix, 3)


@cache
def evidence():
    return dict(minor=minor_vectors(), price=stars(), phase=projectors(0),
                degrees=mod_degrees(), crt=tuple((1-x*x) % 6 for x in range(6)),
                paths=path_weights(CLAUSES), signed=signed_paths(CLAUSES, 15, 0),
                d2=cosets(2), d3=cosets(3), d4=four_dim(), geometry=geometry(),
                slices=affine_semantics(), rt=clause_kills(), endpoint=endpoint_values(),
                cover=cover_test(), rectangle=hadamard())

def obligations():
    # Independent regression anchors. In particular, check the cleared
    # characteristic-zero coefficients again in both residue fields.
    phase = tuple(tuple(5*x for x in cyclo([(-a*k, int(a == b))], 0))
                  for a, b, k in words(5, 3))
    expected = dict(
        minor=tuple((F(3, 4), F(3, 4), (s*F(3, 8), 0, 0, 0), 1) for s in (1, -1)),
        price=(1, 18, 37, 8), phase=phase, degrees=tuple(range(1, 10))*3,
        crt=(1, 0, 3, 4, 3, 0), paths=(1, F(353, 3750), F(3, 1250)),
        signed=(1, -2, 1), d2=(3, 6, ((1, 12), (2, 6)), 9, F(7, 30), F(71, 280)),
        d3=(18, 234, ((1, 2574), (2, 1278), (3, 302), (4, 58)),
            27, F(2417, 7098), F(25757, 72501)), d4=((13, 96), (16, 78)),
        geometry=(tuple(tuple(int(i in pair) for pair in reversed(list(combinations(range(5), 2))))
                        for i in reversed(range(5))),
                  ((1, F(23335, 186624)), (F(5, 12), F(4667, 15552)), (F(7, 12), 0)),
                  (66, 729)),
        slices=(10439, 22329), rt=tuple(tuple(range(1, i+1)) for i in range(1, 6))
                                  +(tuple(range(6)),),
        endpoint=((6, 6), 1920), cover=(8, 40320, F(3, 2)), rectangle=16)
    return {k: (lambda w, key=k: w[key] == expected[key]) for k in expected}


def data_checks():
    w = evidence()
    mutations = {}

    def damage(label, key, idx, new):
        def replace(v, pos):
            if not pos:
                return new
            i, *tail = pos
            return v[:i]+(replace(v[i], tail),)+v[i+1:]
        changed = deepcopy(w)
        changed[key] = replace(w[key], idx)
        mutations[label] = key, changed

    damage("opposite residual", "minor", [1, 2, 0], F(3, 8))
    damage("lost compression", "minor", [0, 3], F(3, 4))
    damage("charge per edge", "price", [1], 6)
    damage("orthogonality leak", "phase", [5, 0], 1)
    damage("denominator", "phase", [0, 0], 1)
    damage("missing foreign bit", "degrees", [8], 8)
    damage("conflate idempotents", "crt", [2], 4)
    damage("frontier sign", "signed", [2], -1)
    damage("uniform marker", "paths", [1], F(7, 75))
    damage("drop duplicate", "paths", [2], F(1, 1250))
    damage("random block weight", "d2", [4], F(1, 3))
    damage("uncovered coset", "d3", [1], 233)
    damage("histogram move", "d3", [2], ((1, 2574), (2, 1278), (3, 301), (4, 59)))
    damage("wrong extremum", "d3", [3], 28)
    damage("four-block law", "d3", [5], F(2417, 7098))
    damage("sign normalization", "d4", [1, 1], 77)
    damage("facet swap", "geometry", [0, 0], w["geometry"][0][1])
    damage("planted law", "geometry", [1, 0, 1], F(1, 8))
    damage("conditional bias", "geometry", [1, 2, 1], F(1, 6))
    damage("energy diagonal", "geometry", [2, 0], 72)
    damage("wrong affine slice", "slices", [], (10440, 22328))
    damage("premature wrap", "rt", [4], tuple(range(6)))
    damage("false width six", "rt", [5], tuple(range(1, 6)))
    damage("silent rank cap", "endpoint", [0, 1], 5)
    damage("incomplete order list", "cover", [1], 40319)
    damage("integral relaxation", "cover", [2], 2)
    damage("missing character", "rectangle", [], 15)
    return w, obligations(), mutations


def main():
    w = evidence()
    for key, test in obligations().items():
        check(test(w), key)
    for p in (2, 3):
        check(projectors(p) == tuple(tuple(x % p for x in v) for v in w["phase"]),
              "common coefficients")
    _, checks, corrupt = data_checks()
    for expected, candidate in corrupt.values():
        failure = next((key for key, pred in checks.items() if not pred(candidate)), None)
        check(failure == expected, "first failure")
    permanent_checks()
    signed_checks()
    for k in ("price", "d4", "slices", "endpoint", "cover", "rectangle"):
        print(k, w[k])
    print("coset mass and bias", w["geometry"][1])


if __name__ == "__main__":
    main()
