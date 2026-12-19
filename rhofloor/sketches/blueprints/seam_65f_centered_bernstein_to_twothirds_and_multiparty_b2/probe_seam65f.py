"""65F. Standard-library finite replay. Pass tools' peak module to optimize for CEGIS."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import lcm, prod


def equal(a, b, where):
    if a != b:
        raise ArithmeticError((where, a, b))


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


O, V, A, B = 10000, 6521, 2350, 2800
G, C, R, D = 2*V-O, 2*O-V, 2*O-3*V, 6*O-8*V
W, RESERVE = 10**10, 90


def dimensions():
    equal((O, V, A, B, G, C, R, D), (10000, 6521, 2350, 2800, 3042, 13479, 437, 7832),
          "price parameters")
    equal(C-D, 2*G-R, "high intercept")
    equal(4*G-C, -3*R, "small M")
    require(G < 2*A < 2*B < 2*G, "compression domain")
    require(4*(G-A) < 9*R, "no exceptions")
    require(4*(G-A)+2*G < 21*R, "tail M")
    require(4*(G-A)+4*G-C-3*R-(G-R) < 0, "short M")
    require(4*(2*G-A-B) < 42*89, "long list")
    for n, sign in ((64262964, 1), (64262965, -1)):
        v = Q(n, 10**8)
        require(sign*((4-5*v)*(1+v)**2-8*v**3) > 0, "64F root")
    v = Q(V, O)
    residual = 4+3*v-6*v*v-13*v**3
    equal(residual, (4-5*v)*(1+v)**2-8*v**3, "old identity")
    equal(residual, Q(-1, 10**12)*199946123893, "strict old deficit")


def finite_prices():
    # Multiply ticks by a common denominator per M,L. The summand at
    # sorted index i is bounded separately for an eligible and a dear bin.
    best, sizes = {}, {}
    for mode, y, floor in (("first", A, 0), ("second", B, A), ("plain", G, B)):
        z = G-y
        top = (Q(-100000), ())
        count = 0
        for length in range(1, 42):
            for M in range(3*length, 21*length):
                q = min(0, (M-length)*G-C*length)
                unit = lcm(*range(M-length, M))
                vals = [max(floor if i > 2 else 0, 0)*unit for i in range(1, length+1)]
                for i in range(1, length+1):
                    vals[i-1] = max(vals[i-1], (C*i+q)*(unit//(M-i)))
                base = (-M*R+2*G*length+q+4*z)*unit
                if mode == "plain":
                    score, split = base-2*sum(vals), 0
                    count += 1
                else:
                    # Start with all dear, then turn each successive slot cheap.
                    cur = base-2*sum(max(y*unit, x) for x in vals)
                    score, split = cur-6*R*unit, 0
                    for j, x in enumerate(vals, 1):
                        cur += 2*(max(0, y*unit-x)-z*unit)
                        now = cur-2*R*max(0, 3-j)*unit
                        if now > score:
                            score, split = now, j
                    count += length+1
                require(score < 0, ("finite", mode, length, M, split))
                if score > top[0]*unit:
                    top = Q(score, unit), (length, M, split)
        best[mode], sizes[mode] = top, count
    return best, sizes


def law():
    mass = []
    f = j = 0
    for x in range(G):
        line = D+2*min(x+G-A, max(x, A))-RESERVE
        n = max(0, min(W-f, (line*W-C*f-j)//(C+x)))
        mass.append(n)
        f += n
        j += x*n
    mass.append(W-f)
    return tuple(mass)


def domain():
    return tuple((d, side) for d in range(G+1) for side in (-1, 0, 1)
                 if 0 <= 2*d+side <= 2*G)


def right(d, side, x):
    return x < d or (x == d and side > 0)


def certificate():
    mass = law()
    equal(sum(mass), W, "total")
    equal(sum(n > 0 for n in mass), 2351, "support")
    equal(mass[-1], 54831218, "cap atom")
    moment = sum(i*n for i, n in enumerate(mass))
    equal(R*W-moment, 14133452021, "mean")
    sites = domain()
    oracle = [(0, 0), (0, 1)]
    for d in range(1, 3042):
        oracle.extend(((d, -1), (d, 0), (d, 1)))
    oracle.extend(((3042, -1), (3042, 0)))
    equal(sites, tuple(oracle), "ordered sides")
    f = j = 0
    rows = {}
    for d, side in sites:
        if side == 1:
            f += mass[d]
            j += d*mass[d]
        switched = right(d, side, 0)
        cheap = not right(d, side, A)
        equal((switched, cheap, right(d, side, B), right(d, side, d)),
              (2*d+side > 0, 2*d+side <= 4700, 2*d+side > 5600, side == 1),
              "exact ties and limits")
        # Gap in tick-mass units, coefficient of cap-to-zero mass,
        # slope with d, and slope with V (fixed sites except moving cap).
        u = R*W-moment
        r = (4*O-5*V-2*G+2*d)*W-moment
        e = (D+2*d+2*(G-A)*cheap)*W-C*f-j
        entries = {"U": (u, -G, 0, 3*W+2*mass[-1]),
                   "R": (r, -G, 2*W, 9*W+2*mass[-1]),
                   "E": (e, C*switched, 2*W, (8-4*cheap)*W-f)}
        # Rebuild in primitive size, dictionary, uniform-density and energy prices.
        def primitive(v, tick):
            g = 2*v-O
            mu = moment + (g-G)*mass[-1]
            singleton = (2*O-2*v-v)*W-mu
            regular = (4*O-2*(v+g)-2*(v-tick)-v)*W-mu
            h = g-(g-A)*cheap
            low = 4*O-2*(h+tick)-4*(v-tick)
            high = 4*O-2*(h+O)-2*(v-tick)-v
            return singleton, regular, low*(W-f)+high*f-j
        raw, lifted, moved = primitive(V, d), primitive(V+1, d), primitive(V, d+1)
        for i, (name, (gap, shift, slope, rate)) in enumerate(entries.items()):
            equal((gap, slope, rate), (raw[i], moved[i]-raw[i], raw[i]-lifted[i]),
                  ("all prices", d, side, name))
            require(gap >= (RESERVE*W if name == "E" else 0), "law passes")
            rows[d, side, name] = (W, shift, gap-(89*W if name == "E" else 0))
    equal((f, j), (W-mass[-1], moment-G*mass[-1]), "strict cap prefix")
    return rows


def optimize(peak):
    rows = certificate()

    def gaps(pt, d, side):
        def gap(row):
            a, b, c = row
            return c-a*pt[0]-b*pt[1]
        return {name: gap(rows[d, side, name]) for name in ("U", "R", "E")}

    start = [(1, 0, 10), (-1, 0, 0), (0, 1, law()[-1]), (0, -1, law()[0])]
    result = peak.cegis_rational_lp(start, range(G+1), gaps,
                                    lambda w: rows[w.breakpoint, w.sign, w.case])
    require(peak.verify(result.active, result.proof), "peak multipliers")
    equal(result.scan.sites, 9127, "peak sides")
    equal(result.proof.point, dual(rows), "peak optimum")
    print("peak", result.proof, result.violations, result.scan.worst)


def dual(rows):
    u = min(c for (d, side, k), (a, b, c) in rows.items() if k == "U")
    e = min(c for (d, side, k), (a, b, c) in rows.items() if k == "E" and b)
    move = Q(e-u, G+C)
    optimum = Q(u+G*move, W)
    require(-law()[0] <= move <= law()[-1], "shift support")
    require(all(a*optimum+b*move <= c for a, b, c in rows.values()), "dual feasibility")
    equal((C*(-G)+G*C, Q(C, G+C)+Q(G, G+C)), (0, 1), "dual cancellation")
    return optimum, move


def branch_price(u, regular, high, low, b):
    pairs = regular+high+low
    return (u+2*pairs+b, 2*pairs, u+regular+high,
            3*u+5*regular+3*high+4*low+4*b)


def budgets():
    hits = 0
    for counts in product(range(5), repeat=5):
        u, r, h, l, b = counts
        if not any(counts):
            continue
        actual = branch_price(*counts)
        # Per-position expansion: order, twice the anchor and fresh-copy
        # likelihood powers separately, and four times the size discount.
        tape = "U"*u+"AR"*r+"AE"*h+"AL"*l+"B"*b
        expected = (len(tape), 2*tape.count("A"), sum(ch in "URE" for ch in tape),
                    sum(dict(U=3, A=0, R=5, E=3, L=4, B=4)[ch] for ch in tape))
        equal(actual, expected, ("likelihood and discount", counts))
        a, anchor, fresh, saving = actual
        power = anchor+fresh
        equal(power, u+3*r+3*h+2*l, "combined likelihood")
        require(power <= 2*a <= 2*saving, "Taylor budget")
        hits += 1
    return hits


def anchor_exchange():
    # Two ordered distinct anchors, a genuine collision pattern, tilted laws.
    dom = range(3)
    injections = list(permutations(dom, 2))
    palettes = list(product(range(2), repeat=3))
    equal([sum((p[i], p[j]) == (0, 1) for p in palettes) for i, j in injections],
          [2]*6, "index decoupling")
    total = []
    for tilt in (0, 1, 2):
        z = (1, -1, 1)
        rho = [[3+tilt*w*g for g in (1, 0, -1)] for w in z]
        left = right_sum = wrong = Q(0)
        for x in product(dom, repeat=3):
            for y in permutations(dom, 2):
                def kernel(a):
                    return (a[0]+y[0]+1)*(a[2]-y[1])*(1+int(a[1] == y[0]))
                for i, j in injections:
                    mass = Q(prod(rho[t][x[t]] for t in dom)*z[i]*z[j], 9**4)
                    a, b, ab = list(x), list(x), list(x)
                    a[i] = ab[i] = y[0]
                    b[j] = ab[j] = y[1]
                    left += mass*(kernel(ab)-kernel(a)-kernel(b)+kernel(x))
                    u = Q(9*int(x[i] == y[0]), rho[i][x[i]])
                    v = Q(9*int(x[j] == y[1]), rho[j][x[j]])
                    right_sum += mass*kernel(x)*(u-1)*(v-1)
                    wrong += mass*kernel(x)*u*v
        equal(left, right_sum, "injection identity")
        require(wrong != left, "centering matters")
        total.append((left, wrong))
    return total


DIRECTIONS = tuple(product((-1, 1), repeat=2))


def moment(f):
    rho = (1, 3, 1, 3)
    mu = Q(sum(f), 4)
    return sum(Q(rho[i], 8)*(Q(2*f[i], rho[i])-mu)**2 for i in range(4))


def moment_reference(f):
    a, b, c, d = f
    return Q(3*a*a+b*b+3*c*c+d*d, 6)-Q((a+b+c+d)**2, 16)


def vector_cases():
    equal(DIRECTIONS, ((-1, -1), (-1, 1), (1, -1), (1, 1)), "ordered sign cube")
    n = 0
    check = Q(0)
    for a, b in product(range(16), repeat=2):
        vec = tuple((a >> i & 1, -(b >> i & 1)) for i in range(4))
        equal((sum(x << i for i, (x, y) in enumerate(vec)),
               -sum(y << i for i, (x, y) in enumerate(vec))), (a, b), "vector columns")
        order = sorted(range(4), key=lambda i: -sum(map(abs, vec[i])))
        for width in range(1, 5):
            equal(width, n//4 % 4+1, "all trims")
            trim = set(order[:width])
            for j, (s, t) in enumerate(DIRECTIONS):
                equal(2*(s > 0)+(t > 0), j, "direction by index")
                f = [0 if i in trim else s*x+t*y for i, (x, y) in enumerate(vec)]
                second = moment(f)
                equal(second, moment_reference(f), ("exact second", a, b, width, s, t))
                require(second >= 0, "variance sign")
                n += 1
                check += n*second
    return n, check


def thinning():
    # Signed functions on two lists of three positions. Two separate draws
    # with replacement in each list; repeated words and off-diagonal terms.
    pairs = tuple(product(range(3), repeat=2))
    tensors = 0
    for mask in range(512):
        g = {(i, j): (1 if mask >> (3*i+j) & 1 else -1)*(i+3-j) for i, j in pairs}
        equal(sum(2**p for p, ij in enumerate(pairs) if g[ij] > 0), mask, "tensor signs")
        equal(sum(abs(v) for v in g.values()), 27, "tensor magnitudes")
        full = sum(g.values())**2
        lhs = Q(sum(sum(g[i, j] for i in a for j in b)**2
                    for a, b in product(pairs, repeat=2)), 16)
        row = sum(sum(g[i, j] for j in range(3))**2 for i in range(3))
        col = sum(sum(g[i, j] for i in range(3))**2 for j in range(3))
        diag = sum(x*x for x in g.values())
        rhs = Q(full+3*row+3*col+9*diag, 4)
        equal(lhs, rhs, ("tensor second moment", mask))
        require(full <= lhs <= full+Q(3, 2)*(row+col)+Q(9, 4)*diag, "thinning bounds")
        tensors += 1
    return tensors


def spread():
    # All sections on four words, all sample triples, including ties.
    n = 0
    for section in product(range(3), repeat=4):
        for sample in product(range(4), repeat=3):
            for quota in (1, 2):
                equal(quota, n % 2+1, "both list lengths")
                vals = sorted((section[i] for i in sample), reverse=True)
                cutoff = vals[quota]
                for h in range(1, 3):
                    if sum(x >= h for x in vals) > quota:
                        require(sum(x >= h for x in vals) <= 4*sum(x >= h for x in section),
                                "empirical upper levels")
                residual = vals[quota:]
                tail, total, base = (sum(x*x for x in seq) for seq in (residual, vals, section))
                for seq, sq in zip((residual, vals, section), (tail, total, base), strict=True):
                    equal(sq, seq.count(1)+4*seq.count(2), "quadratic levels")
                require(tail <= 4*base, "residual RMS")
                require(sum(vals)**2 <= 2*quota*total+2*(3-quota)*4*base, "sparse split")
                equal(cutoff, max(residual), "trim direction")
                n += 1
    return n


def span(rows):
    out = [0]
    for r in rows:
        out += [s ^ r for s in out]
    return out


def switches():
    # Tiny product-code analogue. A=B=affine functions on F2^3.
    # C=even functions, two systematic sites 0,1. B0=<x,y>.
    x, y, z = 240, 204, 170
    alpha = span([255, x, y, z])
    c0 = [v for v in range(256) if not v & 3 and v.bit_count() % 2 == 0]
    equal(len(c0), 32, "zero-site subcode")
    equal(len(set(alpha)), 16, "all switches")
    successes = failures = 0
    for a in alpha:
        require(all(a & w in c0 for w in span([x, y])), "product containment")
        for fixed in (0, *[1 << i for i in range(8)], 3):
            # Kernel differences satisfy dU=a*dV and both syndrome constraints.
            image = []
            for dv in range(256):
                du = dv & a
                if dv & fixed or any((v & dv).bit_count() % 2 for v in c0):
                    continue
                require(all((v & du).bit_count() % 2 == 0 for v in (x, y)), "masked trace")
                image.append(((5 & dv).bit_count() % 2, (6 & dv).bit_count() % 2))
            if fixed == 3:
                require(len(set(image)) < 4, "distance boundary")
                failures += 1
            else:
                equal([image.count(u) for u in product(range(2), repeat=2)],
                      [len(image)//4]*4, "uniform completion")
                require(len(image) >= 4, "nonempty completion")
                successes += 1
    return successes, failures


FIBERS = tuple(tuple(i for i in range(16) if int(i < 5) == a) for a in (0, 1))


def bias(fiber, bit, answers):
    sums = {}
    for p in fiber:
        key = tuple(f(p) for f in answers)
        sums[key] = sums.get(key, 0) + (1-2*((p >> bit) & 1))
    return Q(sum(map(abs, sums.values())), len(fiber))


def privacy():
    equal(FIBERS, (tuple(range(5, 16)), tuple(range(5))), "two distinct advice fibers")
    equal(sorted(sum(FIBERS, ())), list(range(16)), "fiber partition")
    cases = 0
    totals = [Q(0), Q(0)]
    for code in range(256):
        def f(p):
            return code >> (p % 8) & 1
        equal(sum(f(p) << p for p in range(8)), code, "all one-bit views")
        for a, fiber in enumerate(FIBERS):
            require(all(int(p < 5) == a for p in fiber), "fiber label")
            cost = sum(bias(fiber, j, (f,))**2 for j in range(4))
            totals[a] += len(fiber)*cost/16
            cases += 1
    shares = [(lambda p, j=j: p >> j & 1) for j in range(1, 4)]
    shares.append(lambda p: p.bit_count() % 2)
    equal([bias(range(16), 0, T) for n in range(5) for T in combinations(shares, n)],
          [0]*15+[1], "all proper subsets")
    # All cardinalities up to eight and all counts of positive hits.
    # An atom is heavy only when its biased signed mass beats both floors.
    paths = 0
    for n in range(1, 9):
        for hit in range(n+1):
            for pos in range(hit+1):
                p, signed = Q(hit, n), Q(2*pos-hit, n)
                if abs(signed) > Q(1, 3)*(p+Q(1, 8)):
                    require(signed**2/p > Q(1, 72), "heavy path information")
                paths += 1
    return cases, tuple(totals), paths


def centered_samples():
    cases = 0
    for fiber in FIBERS:
        for code in range(256):
            hit = [i for i in fiber if code >> (i % 8) & 1]
            for j in range(4):
                def s(x):
                    return 1-2*((x >> j) & 1)
                n = len(fiber)
                mass = Q(sum(s(x) for x in hit), n)-Q(len(hit)*sum(map(s, fiber)), n*n)
                sample = [s(x)-s(y) for x in hit for y in fiber]
                equal(Q(sum(sample), n*n), mass, "pair estimator")
                squares = sum(v*v for v in sample)
                equal(squares, 4*(sample.count(-2)+sample.count(2)), "path energy")
                require(squares <= 4*len(hit)*n, "path variance")
                cases += 1
    return cases


def data_checks():
    # One independent obligation per corruption. The same identities are
    # exercised on the full domains in main.
    original = dict(domain=domain()[:3]+domain()[-3:], sites=len(domain()),
                    atom=law()[-1], slack=R*W-sum(i*n for i, n in enumerate(law())),
                    tie=right(A, 0, A), after=right(A, 1, A), slope=9*W+2*law()[-1],
                    drift=8*W, likelihood=branch_price(2, 3, 4, 1, 3),
                    discount=branch_price(1, 2, 0, 1, 0)[3], directions=DIRECTIONS,
                    variance=moment((2, -1, 1, 0)), fibers=FIBERS, support=42,
                    cheap=G-A, group=2*A-G, product=(170 & 240),
                    path=Q(1, 72), multiplier=Q(507, 27535000000000),
                    cap=G, joint=9, leakage=Q(5, 16), spread=Q(sum(1-2*(x & 1) for x in FIBERS[1]), len(FIBERS[1])))
    tests = {
        "endpoints": lambda w: w["domain"] == ((0, 0), (0, 1), (1, -1), (3041, 1),
                                               (3042, -1), (3042, 0)),
        "side count": lambda w: w["sites"] == 3*3042+1,
        "atom": lambda w: w["atom"] == 54831218,
        "first moment": lambda w: w["slack"] == 14133452021,
        "tie": lambda w: w["tie"] is False,
        "strict right": lambda w: w["after"] is True,
        "regular rate": lambda w: w["slope"] == 90109662436,
        "dear rate before prefix": lambda w: w["drift"] == 80000000000,
        "anchor and replacements": lambda w: w["likelihood"] == (21, 16, 9, 49),
        "discount": lambda w: w["discount"] == 17,
        "sign cube": lambda w: w["directions"] == ((-1, -1), (-1, 1), (1, -1), (1, 1)),
        "second moment": lambda w: w["variance"] == moment_reference((2, -1, 1, 0)),
        "both fibers": lambda w: w["fibers"] == (tuple(range(5, 16)), tuple(range(5))),
        "tail": lambda w: w["support"]*89 >= 4*(2*G-A-B),
        "sample exponent": lambda w: w["cheap"] == 692,
        "cell batch": lambda w: w["group"]+692 == 2350,
        "switch": lambda w: w["product"] == 160,
        "rare event": lambda w: w["path"]*8*3**2 == 1,
        "dual": lambda w: w["multiplier"]*W*(C+G) == G,
        "cap": lambda w: w["cap"] == 3042,
        "two diagonals": lambda w: w["joint"] == 3**2,
        "unequal law": lambda w: w["leakage"] == Q(len(FIBERS[1]), 16),
        "old mean": lambda w: w["spread"] == Q(1, 5),
    }
    changes = [
        ("outward endpoint", "endpoints", "domain", ((0, -1),)+original["domain"][1:]),
        ("omit tie", "side count", "sites", 9126),
        ("discard cap mass", "atom", "atom", 0),
        ("forget cap in mean", "first moment", "slack", 14133452021+G*54831218),
        ("count at tie", "tie", "tie", True),
        ("miss right side", "strict right", "after", False),
        ("freeze cap", "regular rate", "slope", 9*W),
        ("wrong nonbinding rate", "dear rate before prefix", "drift", 7*W),
        ("omit anchors", "anchor and replacements", "likelihood", (21, 0, 9, 49)),
        ("omit fresh", "anchor and replacements", "likelihood", (21, 16, 0, 49)),
        ("omit high copies", "anchor and replacements", "likelihood", (21, 16, 5, 49)),
        ("drop low discount", "discount", "discount", 13),
        ("duplicate sign", "sign cube", "directions", DIRECTIONS[:-1]+DIRECTIONS[:1]),
        ("zero variance", "second moment", "variance", 0),
        ("duplicate advice fiber", "both fibers", "fibers", FIBERS[:1]*2),
        ("premature asymptotic", "tail", "support", 41),
        ("short list", "sample exponent", "cheap", 691),
        ("oversized group", "cell batch", "group", 1659),
        ("use XOR", "switch", "product", 170 ^ 240),
        ("omit path probability", "rare event", "path", Q(1, 9)),
        ("negate price", "dual", "multiplier", -original["multiplier"]),
        ("move upper end", "cap", "cap", 3043),
        ("drop second diagonal", "two diagonals", "joint", 3),
        ("uniform advice", "unequal law", "leakage", Q(1, 2)),
        ("drop prior", "old mean", "spread", 0),
    ]
    return original, tests, {name: (ob, dict(original, **{key: value}))
                             for name, ob, key, value in changes}


def main():
    dimensions()
    best, sizes = finite_prices()
    equal(best, {"first": (Q(-48997, 3045), (5, 30, 3)),
                 "second": (Q(-139022, 969), (3, 20, 3)),
                 "plain": (Q(-11527, 68), (3, 18, 0))}, "integer maxima")
    equal(sizes, {"first": 444276, "second": 444276, "plain": 15498}, "all scores")
    print("fourfold tick maxima", best, sum(sizes.values()))
    rows = certificate()
    optimum = dual(rows)
    equal(optimum, (Q(73641599934409, 55070000000000), Q(-1377817339, 5507)), "dual")
    equal(len(rows), 27381, "all six endpoint tests and interiors")
    print("sides", len(rows)//3, "dual", optimum)
    for check, expected in (
            (budgets, 3124),
            (anchor_exchange, [(Q(2, 27), Q(-2, 3)), (Q(104, 729), Q(8, 9)),
                               (Q(362, 729), Q(22, 9))]),
            (vector_cases, (4096, Q(5532844, 3))),
            (thinning, 512), (spread, 10368), (switches, (144, 16)),
            (privacy, (512, (Q(1262, 11), 144), 164)), (centered_samples, 2048)):
        result = check()
        equal(result, expected, check.__name__)
        print(check.__name__, result)
    good, tests, changes = data_checks()
    equal([k for k, check in tests.items() if not check(good)], [], "baseline")
    for name, (target, changed) in changes.items():
        equal([k for k, check in tests.items() if not check(changed)], [target], name)
    equal(len(changes), 25, "target count")
    print("targeted corruptions", len(changes))


if __name__ == "__main__":
    main()
