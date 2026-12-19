#!/usr/bin/env python3
"""Seam 63F. Exact finite checks, including the continuum certificate."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def need(condition, name):
    if not condition:
        raise ArithmeticError(name)


def same(actual, expected, name):
    if actual != expected:
        raise ArithmeticError((name, actual, expected))


O = 10**8
B = 10**12
RUNS = ((62258970, 0, 100, 2), (62258000, 2000, 500, 25))


def log_bounds(a, t):
    # (a+t) ln(1+t/a) - t
    z = t/a
    need(0 < z < 1, "alternating series")
    lo = (a+t)*sum((-1)**(j-1)*z**j/j for j in range(1, 25))-t
    hi = lo + (a+t)*z**25/25
    need(hi-lo < Q(1, 10**18), "log interval")
    return lo, hi


def endpoints(ell, y0, t, g):
    return ell > 0 and y0 > 0 and t+2*ell > g


def dual(v, e, t, ell=None):
    g = 2*v-1
    a = 2-v+2*e
    lo, hi = log_bounds(a, t)
    # Constant plus ell times coefficient on the direct arm.
    shared = 2*t+(4*v-4)*t/a
    slope = 2*v+4*e+shared
    need(slope > 0, "direct dual slope")
    if ell is None:
        ell = -(6*v+4*e-4+shared)/slope
    k = 1+ell
    direct = 6*v+4*e-4+shared+ell*slope
    rms = (6*v+4*e-4+g+ell*(3*v+2*e-2)
           + k*(t-(4-4*v-2*g)*t/a-2*hi))
    y0 = 2*ell+k*((1-2*g/a)*t+2*lo)-g
    need(endpoints(ell, y0, t, g), "old y endpoints")
    return direct, rms, ell


def dual_checks():
    for args in ((0, 1, 2, 1), (1, 0, 1, 1), (1, 1, 1, 3)):
        need(not endpoints(*args), "endpoint equality")
    first, old, _ = dual(Q(".622474"), Q(0), Q(".22855"), Q(".02826"))
    same(first, Q(-75690883298761, 4304768750000000), "62L-D direct integral")
    need(old > Q(2, 10**8), "old obstruction")
    floors = []
    for v, e in ((Q(".62258973"), Q(0)), (Q(".62258016"), Q(".00002"))):
        direct, rms, ell = dual(v, e, 2*v-1)
        same(direct, 0, "direct binds")
        need(Q(29, 1000) < ell < Q(3, 100), "multiplier")
        floors.append(rms*10**10 // 1)
    return first, floors


def law(v, e, step, reserve):
    """Integer greedy allocation. Append a last interior point before the cap."""
    g, a = 2*v-O, 2*O-v+2*e
    q = B*(5*v+2*e-3*O)//(a+g)
    mass = B-q
    left = mass
    price = (4*v-4*O)*B + 2*g*mass + 2*q*a
    prev = 0
    atoms = []
    for t in (*range(0, g-1, step), g-1):
        price -= 2*(t-prev)*mass
        n = min(left, (-price-reserve*B)//(a+t))
        need(n > 0, "unused or infeasible site")
        atoms.append((t, n))
        left -= n
        price += n*(a+t)
        if not left:
            break
        prev = t
    same(left, 0, "normalization")
    return q, atoms


def valid_atoms(q, atoms, g):
    return (0 < q < B and sum(n for _, n in atoms) == B-q
            and atoms[0][0] == 0 and atoms[-1][0] < g
            and all(n > 0 for _, n in atoms)
            and all(a[0] < b[0] for a, b in zip(atoms, atoms[1:])))


def strict_prices(values):
    return max(values) < 0


def admissible(slope, c):
    return slope > 0 and c < 0


def improves(num, den, best_num, best_den):
    return num*best_den < best_num*den


def scan(params):
    """Four prices in O*B units. Also separate the optimal lift in 1/O units."""
    v, e, _, _ = params
    q, atoms = law(*params)
    g, a, r = 2*v-O, 2*O-v+2*e, B-q
    need(valid_atoms(q, atoms, g), "law support")
    mom = sum(t*n for t, n in atoms)
    u = (3*v+2*e-2*O)*B+mom+q*a
    reg = (6*v+4*e-4*O)*B+mom+r*g
    mix = reg+r*(g-v-2*e)
    # Separate U,R,M and the strongest split constraint on positive lift.
    cuts = [(3*B-q, -u), (6*B+2*r, -reg), (6*B+3*r, -mix)]
    worst, nb, nm, count = -10*O*B, 0, 0, 0
    best_num, best_den = 10*O, 1
    site = lift_site = None
    prev_d, prev_right = 0, 0
    for d, n in atoms+[(g, 0)]:
        for side in ((0, 1) if d == 0 else ((-1, 0) if d == g else (-1, 0, 1))):
            if side > 0:
                nb += n
                nm += d*n
            active = int(d > 0 or side > 0)
            jump = a*nb+nm
            c = (4*v-4*O)*B+2*r*(g-d)+jump+2*q*a*active
            # Reconstruct the two squares and the direct price separately.
            support2 = 2*r*(v+g-d)
            energy2 = 2*v*(r-nb)+(2*O+v+2*e)*nb+nm
            direct = q*((2*v+4*e) if active else (4*v-4*O))
            same(c, support2+energy2-4*O*r+direct, "split factorization")
            mixed_direct = (6*v+4*e-4*O)*q
            mixed_energy2 = (3*v+2*e)*r+mom
            same(mix-2*r*d, support2+mixed_energy2-4*O*r+mixed_direct,
                 "mixed factorization on every side")
            if side <= 0 and d:
                same(c, prev_right-2*r*(d-prev_d), "affine interval")
            if side == 1:
                prev_d, prev_right = d, c
            if c > worst:
                worst, site = c, (d, side)
            slope = 4*B+4*r-nb-2*q*active
            need(admissible(slope, c), "uniform split margin")
            if improves(-c, slope, best_num, best_den):
                best_num, best_den, lift_site = -c, slope, (d, side)
            count += 1
    same((nb, nm, c), (r, mom, u), "cap identity")
    same(count, 3*len(atoms)+1, "ties and inward limits")
    need(strict_prices((u, reg, mix, worst)), "negative prices")
    cuts.append((best_den, best_num))
    lift = min(Q(b, a) for a, b in cuts)
    return ((q, atoms[0][1], atoms[-1], mom, count), (u, reg, mix, worst),
            site, lift_site, lift), cuts


def optimize(peak):
    """Optional discovery replay with repository peak v3. No import in normal runs."""
    for params in RUNS:
        info, cuts = scan(params)
        names = ("U", "R", "M", "C")
        rows = dict(zip(names, cuts))
        # Each family has already been reduced by exact positive ratios.
        def checker(point, d, sign):
            return {name: b-a*point[0] for name, (a, b) in rows.items()}

        result = peak.cegis_rational_lp([(1, 100), (-1, 0)], [0], checker,
                                        lambda w: rows[w.case])
        need(peak.verify(result.active, result.proof), "peak replay")
        same(result.proof.point, (info[-1],), "optimal law lift")
        need(result.scan.worst.slack == 0 and result.violations, "active bound")
        print("CEGIS", params, info[-1], [w.case for w in result.violations])


EXPECTED = (
    ((69610019094, 625560263970, (24517939, 446926), 3634930358176152014, 735544),
     (-3913496621166, -3913369394346, -35113880094442167526, -2000000000750),
     (21311900, 1), (800, 1), Q(2000003505670, 6956768814089)),
    ((69603480790, 625597627083, (24515999, 5555775), 3634345029640552725, 147100),
     (-53905460107275, -53905407087275, -35118800919507747275, -25000000001000),
     (18743000, 1), (1000, 1), Q(12500000727500, 3478383989689)))


def phi2(a, x):
    return min(a*x, x*x)


def root_sum_ge(x, y, z):
    # sqrt(x)+sqrt(y) >= sqrt(z), allowing exact ties.
    return x+y >= z or 4*x*y >= (z-x-y)**2


def empirical():
    sharp = strict = total = nested = 0
    for a, b, x, y in product(range(9), repeat=4):
        first, second = phi2(a, x), phi2(b, y)
        need(root_sum_ge(phi2(a+b, x+y), 0, first+second), "joint trim")
        joint = phi2(a+b, x+y)
        need((joint-first-second)**2 >= 4*first*second, "joint cross term")
        need(root_sum_ge(first, phi2(a, y), phi2(a, x+y)), "two energy terms")
        sharp += (joint-first-second)**2 == 4*first*second
        strict += 0 < first < a*x
        total += first+joint
    # M=(2,1,1). Delete two positions by phi. The tail is dominated by
    # U_scaled=(1,1,1) on level sets. M <= U_scaled + top_1 per section.
    for rows in product(product(range(3), repeat=3), repeat=2):
        energy = [sum(col) for col in zip(*rows)]
        support = [int(x > 0) for x in energy]
        for scale in (1, 2, 6):
            val = [phi2(scale*a, x) for a, x in zip(support, energy)]
            order = sorted((0, 0, 1, 2), key=val.__getitem__, reverse=True)
            for level in set(val):
                need(sum(val[i] >= level for i in order[2:]) <=
                     sum(t >= level for t in val), "residual domination")
            aa = scale*sum(sorted(support)[-2:])*2
            bb = sum(energy)
            cc = sum(max(row) for row in rows)
            head = [val[i] for i in order[:2]]
            bound = phi2(aa, bb+cc)
            need(bound >= sum(head) and (bound-sum(head))**2 >= 4*prod(head),
                 "head dominated")
            need(root_sum_ge(phi2(aa, bb), phi2(aa, cc), bound), "mixed and split")
            nested += cc > max(energy)
    return sharp, strict, total, nested


def likelihood():
    tried = tight = 0
    for u, r, m, c in product(range(6), repeat=4):
        pairs = r+m+c
        order = u+2*pairs
        for hi1, hi2 in product(range(m+c+1), range(c+1)):
            two_rms = 2*pairs+2*r+hi1+u+m+hi2
            direct = pairs+u+r+m+hi2
            need(two_rms <= 2*order and direct <= order, "Taylor powers")
            need(3*u+6*r+5*m+4*c-hi1-hi2 >= order, "RMS discount")
            need(2*u+6*(r+m)+4*c-2*hi2 >= order, "direct discount")
            tight += direct == order
            tried += 1
    return tried, tight


def parity(x):
    return x.bit_count() % 2


def span(basis):
    values = {0}
    for x in basis:
        values |= {v ^ x for v in values}
    return values


def peeling(space, width):
    steps = []
    while True:
        erase = 0
        for x in space:
            if x.bit_count() <= width:
                erase |= x
        if not erase:
            return steps, space
        steps.append(erase)
        smaller = {x & ~erase for x in space}
        need(2*len(smaller) <= len(space), "projected rank drop")
        space = smaller


def lift_checks():
    same(peeling({0, 3, 13, 14}, 2), ([3, 12], {0}), "two passes")
    cases = 0
    for a, b in combinations(range(1, 32), 2):
        space = span((a, b))
        steps, left = peeling(space, 2)
        removed = sum(steps)
        need(len(steps) <= 2 and removed.bit_count() <= 4, "peeling budget")
        same(left, {x & ~removed for x in space}, "exact projection")
        need(all(x == 0 or x.bit_count() >= 3 for x in left), "minimum support")
        cases += 1
    # Two overlapping parities. The residual decoder may depend on both.
    checks = (0b001111, 0b111100)
    truth = []
    for x in range(64):
        a, b = (parity(x & s) for s in checks)
        result = (a & b) ^ ((x & 1) if a else (x >> 5))
        truth.append(result)
    # Largest advice fiber, arbitrary section on two shattered coordinates.
    # After fixing advice, a signed clipping can return either orientation.
    mask = lambda y: ((y >> 2) & 1) ^ (y & (y >> 1) & 1)
    section = [next(y for y in range(8) if y % 4 == x and mask(y) == 1)
               for x in range(4)]
    same(section, [4, 5, 6, 3], "nonlinear advice section")
    cols = [[(y >> j) & 1 for y in section] for j in range(2)]
    hits = [0, 0]
    for x, j in product(range(64), range(2)):
        out = [((y >> j) & 1) ^ (truth[x] & mask(y)) for y in section]
        aliases = [(i, s) for i, s in product(range(2), repeat=2)
                   if out == [v ^ s for v in cols[i]]]
        same(aliases, [(j, truth[x])], "signed projection")
        hits[truth[x]] += 1
    return cases, tuple(hits)


def xor(values):
    result = 0
    for x in values:
        result ^= x
    return result


def weight_sum(code, k):
    return sum(1 << (k-w.bit_count()) for w in code if w)


def keep(x, a, word, k):
    return tuple(a[i] if word >> i & 1 else x[i] for i in range(k))


def color_checks():
    # Generator columns are the seven nonzero triples. Each nonzero word
    # has weight four. Singleton colors may all occur without full rank.
    code = [sum(parity(t & col) << i for i, col in enumerate(range(1, 8)))
            for t in range(8)]
    same(len(set(code)), 8, "code size")
    same(weight_sum(code, 7), 56, "boundary words")
    transversal = survive = 0
    for mask in range(128):
        cols = [i+1 for i in range(7) if mask >> i & 1]
        rank_full = len(span(cols)) == 8
        corners = [w & mask for w in code]
        same(len(set(corners)), len(span(cols)), "projected rank")
        out = xor(int(z == 0) for z in corners)
        same(out, int(rank_full), "binary monomial")
        transversal += bool(cols) and len(cols) >= 3 and not out
        survive += out
    # Raw degree four on two rows. Sum also includes arbitrary functions
    # on the dependent triple {1,2,3}; both disappear under the code.
    tests = 0
    for raw in product(range(4), repeat=3):
        for fixed in product(range(4), repeat=3):
            cube = [keep(raw, fixed, w, 3) for w in code]
            same(xor(int(x[0] == x[1] == 3) for x in cube), 0, "whole rows")
            same(xor(1 << (16*x[0]+4*x[1]+x[2]) for x in cube), 0, "dependent triple")
            tests += 1
    # A coordinate of a sparse response can be invisible at every corner.
    origin = (3, 1, 2, 0, 2, 0, 1)
    anchor = (0, 1, 3, 2, 1, 0, 2)
    indices = [keep(origin, anchor, w, 7)[0] for w in code]
    same(xor(1 << i for i in indices), 0, "hidden sparse derivative")
    need(indices[0] in indices[1:], "boundary disclosure")
    return transversal, survive, tests


def cube_checks():
    # Label fibers 00,11 and 01,10. A representative cube shares its
    # endpoints between names. Count each conditional matrix exactly.
    k = 3
    fibers = ((0, 3), (1, 2))
    reps = tuple(product(*fibers))
    totals = [0]*8
    coeffs = set()
    for array in product(reps, repeat=k):
        matrices = [tuple(pair[c >> i & 1] for i, pair in enumerate(array))
                    for c in range(8)]
        for w in range(8):
            images = {keep(x, (0, 2, 1), w, k) for x in matrices}
            same(len(images), 1 << (k-w.bit_count()), "cube image size")
        values = [int(x[0] == 3) ^ (x[1] & 1) ^ int(x[2] == 1) for x in matrices]
        slopes = [values[1 << j] ^ values[0] for j in range(k)]
        for i, predicate in enumerate(((3,), (1, 3), (1,))):
            same(slopes[i], sum(y in predicate for y in array[i]) % 2, "individual slope")
        for c, x in enumerate(matrices):
            same(values[c], values[0] ^ xor(slopes[j] for j in range(k) if c >> j & 1),
                 "coefficient decode")
            same(sum(parity(v) << j for j, v in enumerate(x)), c, "label")
            totals[c] += 1
        coeffs.add(tuple(slopes))
    for c in range(8):
        counts = {}
        for array in product(reps, repeat=k):
            x = tuple(pair[c >> i & 1] for i, pair in enumerate(array))
            counts[x] = counts.get(x, 0)+1
        same(counts, {x: 8 for x in product(*(fibers[c >> i & 1] for i in range(k)))},
             "representative law")
    same(totals, [64]*8, "array counts")
    return len(coeffs)


def costs(z, h, rho, beta):
    t = rho+1-beta
    return (z+h+t, z+h+Q(1, 32)+Q(63, 64)*t, z+rho+Q(3, 5), z+h+rho-beta,
            2*z-beta, 2*z+Q(1, 2)-1)


def budget_checks():
    same(costs(Q(1, 4), Q(1, 8), Q(1, 10), Q(1, 2)),
         (Q(39, 40), Q(319, 320), Q(19, 20), Q(-1, 40), 0, 0), "six budgets")
    count = 0
    for z, h, rho, beta in product((17, 23, 25), (4, 9, 12), (6, 8, 10), (45, 50, 66)):
        args = [Q(i, 100) for i in (z, h, rho, beta)]
        a = z+h+rho+100-beta
        ref = [64*a, 64*(z+h)+200+63*(rho+100-beta), 64*(z+rho+60),
               64*(a-100), 64*(2*z-beta), 64*(2*z-50)]
        same([6400*t for t in costs(*args)], ref, "unequal exponents")
        count += 1
    # Sum over the actual maps of a small random linear code, allowing
    # duplicate words. Count incidences per NONZERO seed even in its kernel.
    total = 0
    for columns in product(range(4), repeat=4):
        total += sum(1 << sum(not parity(t & c) for c in columns) for t in range(1, 4))
    same(total, 4**4*3*Q(3, 2)**4, "code first moment")
    need(3**5 < 2**8 and 10**20 < 2**10*9**18, "entropy bases")
    for k in range(1, 101):
        need(sum(comb(k, j) for j in range(k//10+1))**2 <= 2**k, "binary message")
    return count


def recovery_checks():
    # On four rows, the two code generators include one dependent pair.
    # Extra mask on an arbitrary block of two rows. Check all 16 names.
    masks = sorted(span((0b0111, 0b1100)))
    replace = masks+[w | 0b1010 for w in masks]
    need(0 not in replace[1:], "unique origin")
    reports = blind = clean = 0
    for anchor in range(16):
        for x in range(16):
            corners = [(x & ~w) | (anchor & w) for w in replace]
            # F2 masks depending on one row and on block {0,2}.
            checked = []
            for subset in (1, 2, 4, 8, 5):
                checked.append(subset)
                same(xor(1 << (z & subset) for z in corners), 0, "composed stencil")
            same(sorted(checked), [1, 2, 4, 5, 8], "all unit masks and extra block")
            for choices in (lambda z: z % 4, lambda z: parity(z), lambda z: (z*7) % 5):
                variables = list(map(choices, corners))
                i = variables[0]
                other = i in variables[1:]
                def dense(z, y):
                    return parity(y & (3+(z & 5))) ^ (parity(y) & (z >> 3))

                def f(z, y):
                    return dense(z, y) ^ (y >> choices(z) & 1) ^ int(z == 6 and y == 3)

                def test(y):
                    return xor(f(z, y) for z in corners)

                same(sum(f(x, y) ^ dense(x, y) ^ (y >> i & 1) for y in range(32)),
                     int(x == 6), "individual address error")
                changes = sum(test(y) != test(y ^ (1 << i)) for y in range(32))
                errors = sum(z == 6 for z in corners)
                need(other or changes+2*errors >= 32, "recovery with errors")
                if changes < 8 and errors < 8:
                    need(other, "boundary must disclose")
                    blind += 1
                clean += not other
                reports += changes
    return reports, blind, clean


def data_checks():
    # tools/mutate supplies isolated deep copies and requires the intended
    # first failed obligation. Keep these witnesses small and transparent.
    q, atoms = law(*RUNS[1])
    g = 2*RUNS[1][0]-O
    good = dict(q=q, last=atoms[-1], transfer=Q(319, 320), extra=Q(-1, 40),
                support=3, energy=4, direct=phi2(3, 4), peel=[3, 12],
                column=[1, 2, 3], weight=56, signs=[0, 1], mass=B-q,
                threshold=0, zero_jump=False, cap_jump=False,
                toll=RUNS[1][1], reserve=25)
    predicates = {
        "mass": lambda w: w["mass"]+w["q"] == B,
        "endpoint": lambda w: w["last"] == (g-1, 5555775),
        "heavy": lambda w: w["transfer"] == costs(Q(1,4), Q(1,8), Q(1,10), Q(1,2))[1],
        "extra": lambda w: w["extra"] == costs(Q(1,4), Q(1,8), Q(1,10), Q(1,2))[3],
        "joint": lambda w: w["direct"] == phi2(w["support"], w["energy"]),
        "peeling": lambda w: w["peel"] == peeling(span((3, 13)), 2)[0],
        "rank": lambda w: len(span(w["column"])) == 4,
        "cost": lambda w: w["weight"] == weight_sum(span((85, 102, 120)), 7),
        "signs": lambda w: sorted(w["signs"]) == [0, 1],
        "tie": lambda w: w["zero_jump"] == (w["threshold"] < 0),
        "cap": lambda w: not w["cap_jump"],
        "toll": lambda w: 50000*w["toll"] == O,
        "reserve": lambda w: w["reserve"]*B <= -EXPECTED[1][1][-1],
    }
    damages = (
        ("lost atom", "mass", "mass", B-q-1),
        ("at cap", "endpoint", "last", (g, 5555775)),
        ("forget transfer", "heavy", "transfer", Q(39, 40)),
        ("wrong junta exponent", "extra", "extra", Q(-1, 8)),
        ("linear only", "joint", "direct", 16),
        ("one pass", "peeling", "peel", [3]),
        ("full rank", "rank", "column", [1, 2, 4]),
        ("count zero", "cost", "weight", 184),
        ("positive only", "signs", "signs", [0]),
        ("closed prefix", "tie", "zero_jump", True),
        ("cap right", "cap", "cap_jump", True),
        ("free degree", "toll", "toll", 0),
        ("overbook", "reserve", "reserve", 26),
    )
    return good, predicates, {name: (test, dict(good, **{key: value}))
                              for name, test, key, value in damages}


def main():
    for a, b in product(range(-1, 2), repeat=2):
        same(admissible(a, b), (a, b) == (1, -1), "slope and margin")
    need(not improves(2, 3, 4, 6), "keep first lift minimizer")
    good, predicates, mutations = data_checks()
    need(all(p(good) for p in predicates.values()), "baseline witness")
    for name, (expected, damaged) in mutations.items():
        failures = [key for key, check in predicates.items() if not check(damaged)]
        same(failures, [expected], name)
    for i in range(4):
        tied = [-1]*4
        tied[i] = 0
        need(not strict_prices(tied), "strict margin at zero")
    checks = [
        (dual_checks, (Q(-75690883298761, 4304768750000000), [660, 196])),
        (empirical, (2209, 2268, 442362, 720)),
        (likelihood, (30996, 7776)),
        (lift_checks, (465, (64, 64))),
        (color_checks, (7, 92, 4096)),
        (cube_checks, 8),
        (budget_checks, 81),
        (recovery_checks, (3440, 661, 80)),
    ]
    for check, expected in checks:
        out = check()
        same(out, expected, check.__name__)
        print(check.__name__, out)
    for params, ref in zip(RUNS, EXPECTED, strict=True):
        result, _ = scan(params)
        same(result, ref, "integer witness")
        print(params, result)


if __name__ == "__main__":
    main()
