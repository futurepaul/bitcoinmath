#!/usr/bin/env python3
"""64F. Exact finite tests. The optional optimize(peak) has no import-time dependency."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod


def equal(a, b, where):
    if a != b:
        raise ArithmeticError((where, a, b))


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def root_test(n, o):
    return (4*o-5*n)*(o+n)**2-8*n**3


def roots():
    o = 10**8
    sides = [root_test(v, o) for v in (64262964, 64262965)]
    equal(sides, [38590132567534528, -169584840479267625], "cubic bracket")
    for i in range(60, 67):
        v = Q(i, 100)
        g, c, b = 2*v-1, 4-5*v, 8-12*v
        equal(c+3*g, 1+v, "upper endpoint")
        equal(2*c-b, 2*v, "atom numerator")
        equal(b+2*g-c, 2-3*v, "first moment")
        equal(root_test(v, 1), 4+3*v-6*v*v-13*v**3, "expanded cubic")
    return tuple(sides)


O, V, B = 2000, 1284, 10**10
G, C, L = 2*V-O, 4*O-5*V, 8*O-12*V


def law():
    f = m = 0
    atoms = []
    for t in range(G):
        n = min(B-f, ((L+4*t-2)*B-(C+2*t)*f-m)//(C+3*t))
        require(n > 0, "positive allocation")
        atoms.append((t, n))
        f += n
        m += t*n
        if f == B:
            break
    equal((f, m, atoms[0], atoms[-1]),
          (B, 1421680941247, (0, 3734177215), (567, 512639)), "integer law")
    return atoms, m


def high(x, d, side):
    return x < d or (x == d and side > 0)


def sides(d):
    return tuple(h for h in (-1, 0, 1) if 0 <= 2*d+h <= 2*G)


def lines(m, f, j, d):
    # Fourfold costs negated in tick units and their loss per lift tick.
    return {"singleton": ((2*O-3*V)*B-m, 3*B),
            "regular": ((4*O-5*V-2*G)*B-m, 9*B),
            "exception": ((L+4*d)*B-(C+2*d)*f-j, 12*B-5*f)}


def scan():
    atoms, m = law()
    table = {}
    minima = {}
    f = j = 0
    mass = dict(atoms)
    for d in range(G+1):
        for sign in sides(d):
            if sign == 1:
                f += mass.get(d, 0)
                j += d*mass.get(d, 0)
            row = lines(m, f, j, d)
            table[d, sign] = row
            # Independent sum of the pre-simplification squared costs.
            cut = d + Q(sign, 2)
            limit = int(2*cut)
            direct = slope = 0
            for x, n in atoms:
                switch = high(x, d, sign)
                equal(switch, 2*x < limit, "one-sided threshold")
                if switch:
                    cost = 2*(V-d)+4*G-4*O + 2*(O-G) + V+x
                    rate = 2+8-4+1
                else:
                    cost = 4*(V-d)+4*G-4*O
                    rate = 4+8
                direct -= n*cost
                slope += n*rate
            equal(row["exception"], (direct, slope), "squared branch")
            for name, (gap, rate) in row.items():
                require(min(gap, rate) > 0, "strict slack and slope")
                here = Q(gap, rate), d, sign, gap
                minima[name] = min(minima.get(name, here), here)
    equal((f, j), (B, m), "all sites below cap")
    equal(len(table), 1705, "closed interval")
    equal(table[0, 0]["exception"], (592*B, 12*B), "zero tie")
    equal(table[G, 0]["exception"][0], (2*O-3*V)*B-m, "cap tie")
    for name, base, rate in (("singleton", 2*O-3*V, 3),
                             ("regular", 4*O-5*V-2*G, 9)):
        equal(table[0, 0][name], (sum((base-x)*n for x, n in atoms), rate*B),
              "nonvarying branches")
    return table, minima


def optimize(peak):
    """External Gen-3 CEGIS. 'python3 probe_seam64f.py' needs only stdlib."""
    table, minima = scan()

    def gaps(point, d, side):
        return {k: b-a*point[0] for k, (b, a) in table[d, side].items()}

    def separate(w):
        b, a = table[w.breakpoint, w.sign][w.case]
        return a, b

    result = peak.cegis_rational_lp([(-1, 0), (1, 10)], range(G+1), gaps, separate)
    require(peak.verify(result.active, result.proof), "LP dual")
    equal(result.scan.sites, len(table), "CEGIS sides")
    equal(result.proof.point, (min(minima.values())[0],), "independent optimum")
    print("CEGIS", result.proof, result.violations, result.scan.worst)


def branch_checks():
    # u singletons, r centered regular, h high and l low exceptions, a anchors.
    out = 0
    for u, r, h, l, b in product(range(5), repeat=5):
        a = u+2*(r+h+l)+b
        if not a:
            continue
        likelihood2 = 2*(r+h+l)+u+r+h
        discount = 3*u+5*r+3*h+4*l+4*b
        require(likelihood2 <= 2*a, "endpoint integration")
        require(discount >= a, "size discount")
        out += 1
    return out


def signed_check():
    # Three pair anchors. Two other dimensions model the retained copy
    # vector / cell choice. Nonuniform row laws.
    signs = (1, -1)
    k = 4
    points = tuple(product(range(2), repeat=k))
    targets = list(product(range(k), repeat=3))
    targets = [a for a in targets if len(set(a)) == 3]
    paint = list(product(range(3), repeat=k))
    colors = {a: sum(tuple(p[i] for i in a) == (0, 1, 2) for p in paint)
              for a in targets}
    equal(set(colors.values()), {3}, "rainbow count")
    totals = []
    for t, j in product((Q(0), Q(1, 3), Q(4, 5)), range(2)):
        z = tuple(signs[(i+j+i*j) % 2] for i in range(k))
        rho = [[1+t*w*g for g in signs] for w in z]

        def value(x, y):
            a, b, c, d = x
            u, v, w = y
            return (a ^ (b & u) ^ (c | v) ^ (w & d) ^ (j & a & v)) * (1+u+w)

        lhs = rhs = rainbow = uncentered = 0
        for x in points:
            mass = prod(rho[i][v] for i, v in enumerate(x))
            for a in targets:
                weight = mass*prod(z[i] for i in a)
                for y in product(range(2), repeat=3):
                    s = 0
                    for mask in range(8):
                        row = list(x)
                        for e, i in enumerate(a):
                            if mask >> e & 1:
                                row[i] = y[e]
                        s += (-1)**(3-mask.bit_count())*value(row, y)
                    lhs += weight*s
                    delta = [2*int(x[i] == v)/rho[i][v] for i, v in zip(a, y, strict=True)]
                    obs = weight*value(x, y)
                    term = obs*prod(d-1 for d in delta)
                    rhs += term
                    rainbow += term*colors[a]
                    uncentered += obs*prod(delta)
        equal(lhs, rhs, "signed row exchange")
        equal(27*rainbow, 81*lhs, "decoupling")
        totals.append((lhs/128, uncentered/128))
    return totals



def marked_check():
    """Three distinct pair words, one singleton, two cells and seven positions."""
    domain = range(4)
    g = (1, -1, -1, 1)
    xs = list(product(domain, repeat=3))
    ys = list(permutations(domain))
    anchors = list(permutations(range(3)))
    kernels = {}
    for x in xs:
        for y in ys:
            # The three copy bases and singleton base are fixed at 0,1,2,3.
            result = [0, 0]
            for c in range(16):
                v = [y[i] if c >> i & 1 else i for i in domain]
                cell = ((x[0]+v[0])*(x[1]+v[1]) + (x[2]+v[2])*(1+v[3])) % 5
                if cell < 2:
                    result[cell] += (-1)**c.bit_count()*g[y[3]]
            kernels[x, y] = result
    sums = []
    for tilt in (0, 1):
        for cell, z in enumerate(((1, -1, 1), (-1, -1, 1))):
            original = transformed = 0
            for x in xs:
                densities = [3+tilt*z[i]*g[x[i]] for i in range(3)]
                weight = prod(densities)*prod(z)
                for y in ys:
                    for a in anchors:
                        delta = 0
                        centered = prod(12*int(x[i] == y[h])-densities[i]
                                        for h, i in enumerate(a))
                        for mask in range(8):
                            row = list(x)
                            for h, i in enumerate(a):
                                if mask >> h & 1:
                                    row[i] = y[h]
                            delta += (-1)**(3-mask.bit_count())*kernels[tuple(row), y][cell]
                        original += weight*delta
                        transformed += prod(z)*centered*kernels[x, y][cell]
            equal(original, transformed, "three-pair collision pattern")
            sums.append(original)
    return sums


def truncate_check():
    # Deterministic top part of vector Bernstein, including multiplicities,
    # and the exact scalar second moment for every retained sign direction.
    domain = range(4)
    count = 0
    for a, b in product(range(16), repeat=2):
        vec = [(int(a >> i & 1), -int(b >> i & 1)) for i in domain]
        equal((sum(x << i for i, (x, _) in enumerate(vec)),
               -sum(y << i for i, (_, y) in enumerate(vec))), (a, b), "both coordinates")
        norms = [abs(x)+abs(y) for x, y in vec]
        order = sorted(domain, key=lambda i: -norms[i])
        rho = (1, 3, 1, 3)  # twice density
        for m in (1, 2, 3, 4):
            equal(m, count // 4 % 4 + 1, "all widths")
            sample = (0, 0, 1, 2, 0, 2, 3)
            equal(max(sample.count(i) for i in domain), 3, "maximal multiplicity")
            require(sum(norms[i] for i in sample if i in order[:m]) <=
                    3*sum(norms[i] for i in order[:m]), "distinct-word trim")
            top = order[:m]
            bound = Q(sum(norms[i] for i in top), m)
            for eps, eta in product((-1, 1), repeat=2):
                f = [0 if i in top else eps*x+eta*y for i, (x, y) in enumerate(vec)]
                mean = Q(sum(f), 4)
                equal(sum(Q(rho[i], 8)*(Q(2*f[i], rho[i])-mean) for i in domain),
                      0, "center")
                second = sum(Q(rho[i], 8)*(Q(2*f[i], rho[i])-mean)**2 for i in domain)
                require(second <= Q(sum(x*x for x in norms), 2), "variance")
                require(max(map(abs, f)) <= bound, "tail maximum")
                count += 1
    return count


def log_interval():
    # ln 2 via the atanh series. Verify both directions independently
    # by nested alternating enclosures for ln(3/2)+ln(4/3).
    z = Q(1, 3)
    low = 2*sum(z**j/j for j in range(1, 32, 2))
    high_bound = low+2*z**33/(33*(1-z*z))
    ref = sum(sum((-1)**(i-1)*x**i/i for i in range(1, 81))
              for x in (Q(1, 2), Q(1, 3)))
    end = ref + (Q(1, 2)**81+z**81)/81
    require(low < ref < end < high_bound, "directed enclosure")
    equal((low*100 // 1, high_bound*100 // 1), (69, 69), "both log endpoints")
    return low, high_bound


def code_checks():
    # Greedy toy inner code, minimum distance 2 at length 8.
    words = []
    for x in range(256):
        if all((x ^ y).bit_count() >= 2 for y in words):
            words.append(x)
    equal(len(words), 128, "greedy packing")
    # Linear example hashes; a projection retaining the complement of a
    # small set is onto iff no nonzero codeword is supported inside it.
    rows = (85, 102, 120)
    span = [0]
    for x in rows:
        span += [y ^ x for y in span]
    good = bad = 0
    for fixed in range(128):
        outcomes = {tuple((r & x).bit_count() % 2 for r in rows)
                    for x in range(128) if x & fixed == 0}
        live = not any(s & fixed == s for s in span[1:])
        equal(live, len(outcomes) == 8, "surjectivity")
        if fixed.bit_count() < 4:
            require(live, "distance")
        good += live
        bad += not live
    # Explicit linear inner-code existence proof uses a greedy avoidance
    # step at relative 1/8. Verify entropy bound by rational powers.
    require(8**8 < 2**5*7**7, "H(1/8) < 5/8")
    return good, bad


def bias(y, secret, views):
    sums = {}
    for p in y:
        key = tuple(t[p] for t in views)
        sums[key] = sums.get(key, 0) + (-1)**secret[p]
    return Q(sum(map(abs, sums.values())), len(y))


def privacy_checks():
    y = range(16)
    coords = [tuple(p >> j & 1 for p in y) for j in range(4)]
    shares = coords[1:] + [tuple(x.bit_count() % 2 for x in y)]
    vals = [bias(y, coords[0], sub) for n in range(5) for sub in combinations(shares, n)]
    equal(vals, [0]*15+[1], "parity privacy")
    # One-bit advice fixed before a further query.
    cases = 0
    for code in range(256):
        bit = tuple(code >> (x % 8) & 1 for x in y)
        equal(sum(x << i for i, x in enumerate(bit[:8])), code, "all truth tables")
        for a in (0, 1):
            fiber = [x for x in y if coords[3][x] == a]
            squared = sum(bias(fiber, c, [bit])**2 for c in coords)
            require(squared <= 2, "conditional Bessel example")
            cases += 1
    # Centered estimator for signed bucket masses, including an empty atom.
    labels = (1, -1, 1, -1)
    sample_cases = 0
    for bucket in product(range(3), repeat=4):
        mu = [Q(sum(labels[i] for i in range(4) if bucket[i] == b), 4) for b in range(3)]
        mse = 0
        for draw in product(range(4), repeat=2):
            emp = [Q(sum(labels[i] for i in draw if bucket[i] == b), 2) for b in range(3)]
            mse += sum((u-v)**2 for u, v in zip(mu, emp, strict=True))/16
        equal(mse, (1-sum(v*v for v in mu))/2, "signed sampling")
        sample_cases += 1
    return cases, sample_cases


def privacy_exponent(jt, advice):
    return jt+Q(1, 64)-Q(63, 64)*(1-advice)


def data_checks():
    lo, hi = log_interval()
    atoms, m = law()
    n = atoms[0][1]
    good = dict(left=64262964, right=64262965, m=m, n=n, log=(lo, hi),
                zero=False, after=True, cap=False, rate=12*B-5*n, sites=1705,
                signed=Q(-32, 9), rainbow=27, degree=4, near=Q(-29, 128),
                coarse=Q(-49, 512), secret=[0, 0, 0, 1], distance=4)
    predicates = {
        "lower": lambda w: root_test(w["left"], 10**8) > 0,
        "upper": lambda w: root_test(w["right"], 10**8) < 0,
        "moment": lambda w: w["m"] == sum(x*y for x, y in atoms),
        "first": lambda w: w["n"] == (L-2)*B//C,
        "direction": lambda w: Q(69, 100) < w["log"][0] < w["log"][1] < Q(7, 10),
        "tie": lambda w: w["zero"] == high(0, 0, 0),
        "limit": lambda w: w["after"] == high(0, 0, 1),
        "cap": lambda w: w["cap"] == high(G, G, 0),
        "slope": lambda w: w["rate"] == lines(m, n, 0, 0)["exception"][1],
        "sites": lambda w: w["sites"] == 3*G+1,
        "center": lambda w: 9*w["signed"] == -32,
        "colors": lambda w: w["rainbow"]*3 == 81,
        "integral": lambda w: w["degree"] <= 4,
        "small": lambda w: w["near"] == privacy_exponent(Q(1, 4), Q(1, 2)),
        "large": lambda w: w["coarse"] == privacy_exponent(Q(3, 4), Q(1, 8)),
        "join": lambda w: w["secret"] == [0, 0, 0, 1],
        "live": lambda w: w["distance"] == min(i.bit_count() for i in (85, 102, 120)),
    }
    changes = [
        ("rounded up", "lower", "left", 64262965),
        ("rounded down", "upper", "right", 64262964),
        ("first moment off", "moment", "m", m+1),
        ("zero allocation", "first", "n", n-1),
        ("reversed log", "direction", "log", (hi, lo)),
        ("include tie", "tie", "zero", True),
        ("skip right", "limit", "after", False),
        ("include cap", "cap", "cap", True),
        ("ignore changing cap", "slope", "rate", 12*B),
        ("drop side", "sites", "sites", 1704),
        ("unsubtracted", "center", "signed", Q(-7, 3)),
        ("noninjective", "colors", "rainbow", 6),
        ("extra likelihood", "integral", "degree", 5),
        ("forget union", "small", "near", Q(-61, 128)),
        ("transfer free", "large", "coarse", Q(-1, 8)),
        ("lose last share", "join", "secret", [0]*4),
        ("fix a codeword", "live", "distance", 5),
    ]
    return good, predicates, {name: (p, dict(good, **{k: v})) for name, p, k, v in changes}


def main():
    print("cubic", roots())
    table, minima = scan()
    equal(minima, {"singleton": (Q(19439686251, 10**10), 0, 0, 58319058753),
                   "regular": (Q(3018319058753, 9*10**10), 0, 0, 3018319058753),
                   "exception": (Q(800000012, 4053164557), 0, 1, 20000000300)}, "lift")
    print("sides", len(table), "lifts", minima)
    values = signed_check()
    equal(values, [(Q(-21, 8), -2), (Q(-3, 2), -27), (Q(-32, 9), Q(-7, 3)),
                   (Q(-8, 3), Q(-57, 2)), (Q(-5101, 1000), Q(-14, 5)),
                   (Q(-1539, 1250), Q(-153, 5))], "three-anchor controls")
    print("centered vs uncentered", values)
    equal(marked_check(), [8586, 31374, -8784, 36864], "distinct words and signs")
    for test, expected in ((branch_checks, 3124), (truncate_check, 4096),
                           (code_checks, (92, 36)), (privacy_checks, (512, 81))):
        result = test()
        equal(result, expected, test.__name__)
        print(test.__name__, result)
    good, predicates, damages = data_checks()
    require(all(fn(good) for fn in predicates.values()), "intact data")
    equal(len(damages), 17, "coverage")
    equal(good["sites"]-damages["drop side"][1]["sites"], 1, "drop exactly one side")
    equal(damages["ignore changing cap"][1]["rate"], table[0, 0]["exception"][1], "flat prefix slope")
    for name, (expected, w) in damages.items():
        equal([k for k, fn in predicates.items() if not fn(w)], [expected], name)
    print("data controls", len(damages))


if __name__ == "__main__":
    main()
