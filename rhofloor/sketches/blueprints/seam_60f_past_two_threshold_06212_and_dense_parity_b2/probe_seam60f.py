#!/usr/bin/env python3
"""Seam 60F. Finite certificates in integers and rational arithmetic."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def equal(a, b, what):
    if a != b:
        raise ArithmeticError((what, a, b))


def require(condition, what):
    if not condition:
        raise ArithmeticError(what)


def bit(x, i):
    return (x >> i) & 1


def dot(x, y):
    return (x & y).bit_count() % 2


def sign(x):
    return 1 - 2 * x


def trim():
    # Ordered sample *positions*, then distinct words. The residual counting
    # measure is at most one per word on each surviving upper level.
    cases = sharp = tied = total = 0
    for sample in ((0, 0, 1, 2), (1, 2, 3, 3), (0, 2, 0, 2)):
        mult = Counter(sample)
        for roots in product(range(3), repeat=4):
            for other in product(range(3), repeat=4):
                a = [x*x for x in roots]
                b = [x*x for x in other]
                f = [x*y for x, y in zip(roots, other)]
                ordered = sorted(sample, key=f.__getitem__, reverse=True)
                head = sum(f[x] for x in ordered[:2])
                tail = sum(f[x] for x in ordered[2:])
                ref = max(sum(f[sample[t]] for t in subset)
                          for subset in combinations(range(4), 2))
                equal(head, ref, "largest two positions")
                equal(tail, sum(mult[i]*f[i] for i in mult)-ref, "residual mass")
                require(tail <= sum(f), "residual domination")
                h = sum(sorted(a)[-2:])
                equal(h, max(a[i]+a[j] for i, j in combinations(range(4), 2)),
                      "distinct support words")
                for bsize in (1, 2):
                    m = sum(b[i] for i in sample)
                    price = sum(b)+sum(sorted(b)[-bsize:])
                    excess = sum((n-1)*b[i] for i, n in mult.items())
                    # A local trim is invoked only where its premise holds.
                    if excess > sum(sorted(b)[-bsize:]):
                        continue
                    require(m <= price, "energy repricing")
                    require(head**2 <= 2*h*m, "exceptional Cauchy")
                    sharp += head**2 == 2*h*m
                    tied += f[ordered[1]] == f[ordered[2]]
                    total += h*(price+2*m) + head + 3*tail
                    cases += 1
    return cases, sharp, tied, total


def nested():
    # Two exceptional slots over a two-point singleton. The energy top
    # operator must be inside the singleton integral. Exercise both orders.
    def top(rows, size):
        return sum(sorted(rows)[-size:])

    def direct(rows, size):
        return max(sum(rows[j] for j in js) for js in combinations(range(len(rows)), size))

    strict = tested = total = 0
    for bits in range(512):
        mats = [[[bit(bits, 3*i+j) ^ (z & int(i == j)) for j in range(3)]
                 for i in range(3)] for z in range(2)]
        for order in (mats, [list(zip(*mat)) for mat in mats]):
            a = [[int(any(mat[i][j] for mat in order)) for j in range(3)] for i in range(3)]
            ah = top([top(row, 2) for row in a], 2)
            equal(ah, direct([direct(row, 2) for row in a], 2), "support menu")
            energies = [top([top(row, 1) for row in mat], 2) for mat in order]
            energy = sum(energies)
            ref = sum(direct([direct(row, 1) for row in mat], 2) for mat in order)
            equal(energy, ref, "local energy before singleton mean")
            pooled = top([top([sum(mat[i][j] for mat in order) for j in range(3)], 1)
                          for i in range(3)], 2)
            require(pooled <= energy, "convex direction")
            strict += pooled < energy
            total += (ah+2)*energy+pooled
            tested += 1
    return tested, strict, total


def prices(v, g, d, x, y, e, one, lift, lower):
    # Four times log_N, in arbitrary common units. lift is the independent
    # log capacity of the local energy trim, equal to d in the proof.
    support = (2*one-v-2*g+2*d+y+2*e) if y < d else 0
    energy = (2*one-v-2*lift+2*d+x+2*e) if x < d else 0
    u = 3*v+x+2*e-2*one+2*lower
    r = 6*v+x+y+4*e-4*one
    mixed = 5*v+2*g-2*d+x+2*e-4*one+support
    split = 4*v+2*g+2*lift-4*d-4*one+support+energy
    return u, r, mixed, split


def direct_prices(v, g, d, x, y, e, one, lift, lower):
    # Assemble twice each squared factor. No jumps or aggregated prices.
    deg1 = v+y+2*e
    deg2 = v+x+2*e
    first = 2*(g+v-d) if d <= y else 2*one+deg1
    second = 2*(lift+v-d) if d <= x else 2*one+deg2
    return (2*(v+lower)+deg2-2*one, (2*v+deg1)+(2*v+deg2)-4*one,
            first+2*v+deg2-4*one, first+second-4*one)


def price_grid():
    profile = Counter()
    total = 0
    for v, g, d, x, y, e, lift in product((33, 39), (10, 16), range(17),
                                         (0, 5, 9), (9, 10, 16), (0, 1), (1, 8, 13)):
        if max(y, d) > g:
            continue
        args = v, g, d, x, y, e, 64, lift, 64*int(y != g)
        got = prices(*args)
        equal(got, direct_prices(*args), "two independent capacities")
        profile[(d > x)+(d > y)] += 1
        total += sum((j+1)*p for j, p in enumerate(got))
    return tuple(sorted(profile.items())), total


def certificate():
    # Exponents in 1/100000, probabilities in 1/10000000.
    one, mass = 100000, 10000000
    v, g, e = 62220, 24440, 2
    equal(2*v-one, g, "transfer equality")
    xlaw, ylaw = {}, {}
    fx = fy = mx = my = 0
    for t in range(0, 24401, 100):
        cx = 2*one-v+2*e
        cy = cx-2*g+2*t
        slack = (4*one-4*v-2*g+2*t)*mass-cx*fx-mx-cy*fy-my
        if fx < mass:
            add = min(mass-fx, slack//(cx+t))
            xlaw[t] = add
            fx += add
            mx += t*add
        elif fy < 530000:
            add = min(530000-fy, slack//(cy+t))
            ylaw[t] = add
            fy += add
            my += t*add
    equal((fx, fy), (mass, 530000), "stopping masses")
    ylaw[g] = mass-fy
    equal((min(xlaw), max(xlaw), min(ylaw), max(ylaw)), (0, 19000, 19100, g), "ranges")
    equal((sum(xlaw.values()), sum(ylaw.values())), (mass, mass), "probability laws")
    equal((mx, my), (24079134500, 11155964800), "integer first moments")
    # Independent charging at each tie and right limit, checking the affine
    # pieces between them. Entries are doubled for half-grid points.
    def reference(d, right):
        def pair(x, y):
            xx, yy = 2*x, 2*y
            args = 2*v, 2*g, 2*d+right, xx, yy, 2*e, 2*one, 2*d+right, 2*one*int(y < g)
            got = direct_prices(*args)
            equal(got, prices(*args), "independent atomic charges")
            return got
        # Additive in x and y. Subtract the duplicated reference point.
        base = pair(0, g)
        parts = [(wt, pair(x, g)) for x, wt in xlaw.items()]
        parts += [(wt, pair(0, y)) for y, wt in ylaw.items()]
        return tuple(sum(wt*row[i] for wt, row in parts)-base[i]*mass for i in range(4))

    worst = [-10**15]*4
    count = 0
    for d in sorted(set(xlaw) | set(ylaw)):
        for right in range(1 if d == g else 2):
            row = list(reference(d, right))
            # Extrapolate the half-step back to the actual right limit.
            if right:
                active = sum(w for y, w in ylaw.items() if y <= d)
                for j in (2, 3):
                    row[j] += 2*(mass-active)
            worst = list(map(max, worst, row))
            count += 1
    equal(worst[:2], [-6561731000, -76201400], "singleton and regular slack")
    require(all(n <= 0 for n in worst), "all profile charges")
    # Restoring the old energy capacity H at the same law must fail.
    witness = sum(w*prices(v, g, 1, x, g, e, one, g, 0)[3] for x, w in xlaw.items())
    require(witness > 0, "constant-capacity control")
    return count, tuple(worst), witness


def profiles():
    totals = []
    for p in (19, 20):
        k = p*p+2*p
        best = 10**9
        shapes = half = 0
        for u, r, m, c in product(range(p+1), range(p//2+1), range(p//2+1), range(p//2+1)):
            l = r+m+c
            for b in range(p-u-2*l+1):
                a = u+2*l+b
                if a == 0 or b in (1, 2):
                    continue
                mult = max(1, b//3)
                for ah in range(m+c+1):
                    for bh in range(c+1):
                        slope = 3*u+6*r+4*b+5*m+4*c-ah-bh
                        require(slope >= a, "size discount")
                        toll = 2*l+(r+ah)+(u+r+m+bh)
                        equal(2*a-toll, u+2*b+(m+c-ah)+(c-bh), "likelihood cost")
                        saving = 16*p*slope-a*(u+c)-2*(vbits(k)+3)*int(a == p)
                        require(saving > 0, "terminal discount")
                        half += mult*(saving % 2)
                        shapes += mult
                        if a == p:
                            best = min(best, saving)
        totals.append((best, shapes, half))
    return totals


def vbits(k):
    return 3111*k//5000


def parity_energy():
    # Two-bit records at all four difference corners. Test the individual
    # parity coefficients, the exact energy and the number of joint-only hits.
    total = joint = tested = 0
    for record in product(range(4), repeat=4):
        for mask in (1, 2, 3):
            corners = [s for s in range(4) if s & mask == s]
            counts = Counter()
            for s in corners:
                counts[record[s]] += sign(s.bit_count() % 2)
            energy = 0
            coeff = []
            for w in range(4):
                val = sum(sign(dot(w, record[s]) ^ dot(s, mask)) for s in corners)
                ref = sum(n*(-1)**((w & z).bit_count()) for z, n in counts.items())
                equal(val, ref, "individual signed corner count")
                energy += val*val
                coeff.append(val)
            equal(energy, 4*sum(n*n for n in counts.values()), "exact record energy")
            joint += coeff[1:3] == [0, 0] and coeff[3] != 0
            total += energy
            tested += 1
    # Row ANOVA over the three-bit cube, checked for every ordered subset's
    # underlying support. The empty subset fixes the normalization.
    raw = 0
    for f in product(range(2), repeat=8):
        walsh = [sum(v*sign(dot(x, j)) for x, v in enumerate(f)) for j in range(8)]
        for mask in range(8):
            corners = [i for i in range(8) if i | mask == mask]
            sq = sum(sum((-1)**i.bit_count()*f[(x & ~i) | (y & i)] for i in corners)**2
                     for x in range(8) for y in corners)
            high = sum(w*w for j, w in enumerate(walsh) if j & mask == mask)
            equal(8*sq, high*len(corners)**2, "exact replacement energy")
            raw += sq
    return tested, joint, total, raw


def peel(space, width):
    erased = 0
    while True:
        nonzero = [x & ~erased for x in space if x & ~erased]
        if not nonzero or min(x.bit_count() for x in nonzero) > width:
            return erased, set(nonzero) | {0}
        erased |= min(nonzero, key=lambda x: (x.bit_count(), x))


def masks():
    # Peeling is iterative. A short combination can appear after projection.
    equal(peel([0, 1, 3, 2], 1), (3, {0}), "second pass")
    forced, cells, energy, correlated = 0, 0, 0, 0
    for a, b in combinations(range(1, 32), 2):
        space = {0, a, b, a ^ b}
        erased, rest = peel(space, 1)
        equal(rest, {x & ~erased for x in space}, "projected space")
        require(erased.bit_count() <= 2, "row budget")
        require(all(w.bit_count() >= 2 for w in rest-{0}), "distance")
        forced += erased.bit_count()
        # Independent biased bits, P(1)=1/4. For each high parity the
        # degree<=1 mass can be computed two ways in the weighted basis.
        for w in rest-{0}:
            n = w.bit_count()
            low = Q(0)
            for j in (0, 1, 2, 4, 8, 16):
                # (1-4x)/sqrt(3) is orthonormal with the constant.
                num = sum(3**(5-x.bit_count())*sign(dot(x, w))*
                          (1-4*int(bool(j & x))) for x in range(32))
                low += Q(num*num, 4**10*(3 if j else 1))
            equal(low, Q(1+3*n, 4**n), "individual low parity energy")
            energy += low
            correlated += n == 2
        # On uniform bits, every individual affine test of a single
        # remaining row is exactly independent of the residual checks.
        for i in range(5):
            fiber = Counter((dot(x, a & ~erased), dot(x, b & ~erased), bit(x, i))
                            for x in range(32))
            for u, v in product(range(2), repeat=2):
                equal(fiber[u, v, 0], fiber[u, v, 1], "per-syndrome test")
                cells += fiber[u, v, 0] > 0
    equal(dot(1, 1), bit(1, 0), "short residual fails independence")
    return forced, cells, str(energy), correlated


def relabel(y):
    # Self-inverse nonlinear change. It flips the target low bit on 6 and 7.
    return y ^ (bit(y, 1)*bit(y, 2))


def distances():
    # All six degree-two squarefree monomials on four address bits.
    masks = [3, 5, 9, 6, 10, 12]
    rows = [sum(int(x & m == m) << i for i, m in enumerate(masks)) for x in range(16)]
    words = [sum(dot(row, p) << x for x, row in enumerate(rows)) for p in range(64)]
    pairs = 0
    hist = Counter()
    for a, b in product(range(64), repeat=2):
        gap = (words[a] ^ words[b]).bit_count()
        coeff = [(i, j) for t, (i, j) in enumerate(combinations(range(4), 2))
                 if bit(a ^ b, t)]
        ref = sum(sum(x[i]*x[j] for i, j in coeff) % 2 for x in product(range(2), repeat=4))
        equal(gap, ref, "individual ordered Hamming distance")
        if a != b:
            require(gap >= 4, "quadratic evaluation distance")
        hist[gap] += 1
        pairs += gap*(a+1)*(2*b+1)
    # Check *each* relabeled edge of a three-bit payload.
    perm = tuple(relabel(y) for y in range(8))
    equal(perm, (0, 1, 2, 3, 4, 5, 7, 6), "target-bit permutation")
    require(perm[2]^perm[4] != perm[6]^perm[0], "nonlinear")
    image = [(p & 3) + 8*(p & 4) for p in perm]
    edges = []
    for y in range(8):
        for i in range(3):
            z = y ^ (1 << i)
            got = (words[image[y]] ^ words[image[z]]).bit_count()
            want = sum(dot(row, image[y]) != dot(row, image[z]) for row in rows)
            equal(got, want, "each recoded distance")
            edges.append(got)
    return tuple(sorted(hist.items())), pairs, tuple(edges)


def second(values, x, a, b):
    return values[x] ^ values[x ^ a] ^ values[x ^ b] ^ values[x ^ a ^ b]


def detectors():
    # A dense address-affine part with arbitrary payload coefficients,
    # sparse residuals, and asymmetric point errors.
    cube = range(8)
    f, g, err = {}, {}, {}
    for x in cube:
        for y in cube:
            p = relabel(y)
            dense = dot(x, p) ^ (p == 7)
            g[x, y] = bit(y, x % 3) & bit(y, (x+1) % 3)
            err[x, y] = (x, y) in {(1, 7), (2, 6), (4, 1)}
            f[x, y] = dense ^ g[x, y] ^ err[x, y]
    hits = residue = alias = 0
    by_slot = []
    for i in range(3):
        observed = Counter()
        local = Counter()
        for y in cube:
            z = y ^ (1 << i)
            diff = [f[x, y] ^ f[x, z] for x in cube]
            model = [g[x, y] ^ g[x, z] ^ err[x, y] ^ err[x, z] for x in cube]
            for x, a, b in product(cube, repeat=3):
                got = second(diff, x, a, b)
                # Compare with an address-plane sum, retaining repeats.
                corners = [x ^ (a*t) ^ (b*u) for t, u in product(range(2), repeat=2)]
                equal(got, sum(model[t] for t in corners) % 2, "annihilate dense part")
                observed[x] += got
                alias += len(set(corners)) < 4
            for x in cube:
                local[x] += g[x, y] ^ g[x, z]
        for x in cube:
            error = sum(err[x, y] for y in cube)
            total = sum(local.values())+2*sum(err.values())
            # Denominator 8*8*8. Three other vertices, each uniform.
            require(64*local[x] <= observed[x]+128*error+24*total, "origin recovery")
            hits += observed[x]
            residue += local[x]
        by_slot.append(tuple(observed[x] for x in cube))
    # Above-cutoff address degree survives the plane sum.
    equal(second([int(x & 3 == 3) for x in cube], 0, 1, 2), 1, "degree control")
    return hits, residue, alias, tuple(by_slot)


def cubes():
    # All ordered pairs of opposite fiber representatives per row.
    # Recover address coefficients from the restricted truth table itself.
    pairs = tuple(product((0, 3), (1, 2)))
    marginals = [Counter() for c in range(8)]
    checksum = nonlinear = 0
    for bank in product(pairs, repeat=3):
        data = []
        for c in range(8):
            x = tuple(bank[i][bit(c, i)] for i in range(3))
            marginals[c][x] += 1
            data.append(sum(v << (2*i) for i, v in enumerate(x)))
        for y in range(8):
            p = relabel(y)
            # Degree two in address and arbitrary in payload.
            table = [dot(p, x) ^ (bit(x, 0)*bit(x, 5)*(p == 6)) ^ (p == 7)
                     ^ (bit(x, 2)*bit(x, 4)*(p == 4)) ^ (bit(x, 1)*bit(x, 3)*(p == 2))
                     for x in data]
            coeff = [sum(table[t] for t in range(8) if t & m == t) % 2 for m in range(8)]
            equal(coeff[7], 0, "no cubic term")
            for m, guard, lo, hi in ((3, 2, 1, 3), (5, 6, 0, 5), (6, 4, 2, 4)):
                slopes = data[0] ^ data[7]
                equal(coeff[m], (p == guard)*bit(slopes, lo)*bit(slopes, hi),
                      "individual quadratic coefficient")
            for c in range(8):
                got = sum(coeff[m] for m in range(7) if c & m == m) % 2
                equal(got, table[c], "every dense response")
                decoded = got ^ (table[c] ^ bit(p, c % 3))
                equal(decoded, bit((0, 1, 2, 3, 4, 5, 7, 6)[y], c % 3), "actual target")
                nonlinear += decoded != bit(y, c % 3)
                checksum += (1+c+9*y)*got
    for c, count in enumerate(marginals):
        ref = {x: 8 for x in product(range(4), repeat=3)
               if sum((v.bit_count() % 2) << i for i, v in enumerate(x)) == c}
        equal(dict(count), ref, "each matrix marginal")
    return checksum, nonlinear


def exposure():
    # Two nonuniform conditional laws of supports. Check hidden load,
    # visibility and the advice posterior on every mask, for each target.
    supports = [(1, 2, 0, 3, 1, 5, 4, 2), (3, 0, 6, 4, 4, 2, 1, 2)]
    large = trace = changed = 0
    misses = Q(0)
    for seq in supports:
        frequency = [sum(bit(w, i) for w in seq) for i in range(3)]
        heavy = sum((n >= 4) << i for i, n in enumerate(frequency))
        for hidden in range(8):
            if hidden & heavy:
                continue
            load = sum(n*bit(hidden, i) for i, n in enumerate(frequency))
            equal(load, sum((hidden & w).bit_count() for w in seq), "hidden incidence")
            miss = sum(bool(w & hidden) for w in seq)
            require(miss <= load, "union bound")
            large += load >= 4
            trace += miss
            nlight = 3-heavy.bit_count()
            misses += Q(miss*miss*3**(nlight-hidden.bit_count()), 64*4**nlight)
    # Exact law given the visible values and an extra nonlinear message.
    # The independent second point must be uniform in its own class.
    paircount = mass = 0
    perm = (0, 1, 2, 3, 4, 5, 7, 6)
    for mask in range(8):
        groups = defaultdict(list)
        for y in range(8):
            groups[y & mask, perm[y] in (1, 3, 6)].append(y)
        for i in range(3):
            actual = Q(0)
            for y in range(8):
                options = [z for z in range(8) if ((z ^ y) & mask) == 0
                           and ((relabel(y) in (1, 3, 6)) == (relabel(z) in (1, 3, 6)))]
                for z in options:
                    group = groups[y & mask, perm[y] in (1, 3, 6)]
                    require(z in group, "conditional pair")
                    weight = Q(1, 8*len(options))
                    equal(weight, Q(1, 8*len(group)), "individual pair weight")
                    delta = bit(relabel(y) ^ relabel(z), i)
                    equal(delta, bit(perm[y], i) ^ bit(perm[z], i), "recoded pair")
                    changed += delta != bit(y ^ z, i)
                    actual += weight*delta
                    paircount += 1
            ref = Q(0)
            for group in groups.values():
                ones = sum(bit(perm[y], i) for y in group)
                ref += Q(2*ones*(len(group)-ones), 8*len(group))
            equal(actual, ref, "posterior energy")
            mass += actual
    return large, trace, str(misses), changed, paircount, str(mass)


def budgets(z, h, r, err, moment):
    spread = r+1-err
    return (z+h+spread, z+h+2*Q(1, moment)+(1-Q(1, moment))*spread,
            2*z+Q(3, 8), 2*z-err)


def exponents():
    # z, h, r and the error exponent all vary independently.
    checks = 0
    totals = [0]*4
    for i, j, t, b, m in product((9, 15, 16), (2, 8, 10), (0, 3, 4), (32, 36), (32, 64)):
        result = budgets(Q(i, 64), Q(j, 64), Q(t, 64), Q(b, 64), m)
        raw = (m*(i+j+64-b+t), m*i+m*j+128+(m-1)*(64+t-b),
               m*(2*i+24), m*(2*i-b))
        for col, (got, target) in enumerate(zip(result, raw)):
            equal(got*64*m, target, "separate heavy, advice and error prices")
            totals[col] += target
        checks += i != j
    end = budgets(Q(1, 4), Q(1, 8), Q(1, 16), Q(1, 2), 64)
    equal(end, (Q(15, 16), Q(983, 1024), Q(7, 8), 0), "endpoint conditions")
    # Sum of all binomial terms through k/16 via a weighted binomial.
    require(16**16 < 64*15**15, "address dimension exponent")
    for k in (16, 31, 79, 128):
        r = k//16
        require(sum(comb(k, j) for j in range(r+1))**8 < 2**(3*k), "cube rank")
        equal(sum(comb(k, j)*15**(k-j) for j in range(k+1)), 16**k, "weighted sum")
    # Discounted size, floor and peeling reserve.
    for k in (10000, 10404):
        p = 100 if k == 10000 else 102
        s = 1 << (vbits(k)-32*p)
        big = s//(1 << (611*k//2500))
        q = 64*(p+1)*k
        removed = q*(1 << ((k+15)//16))*(1 << ((313*k+999)//1000))
        equal(removed//k, (p+1) << (6-(-k//16)-(-313*k//1000)), "all test subtrees")
        equal(big, 2**(vbits(k)-(611*k//2500))//(2**p)**32, "heavy count")
        # The reserve separates powers only asymptotically. Use a common
        # upper bound instead of assuming that removed <= big at these k.
        a = (2**p-1-p)*(big+removed)
        equal(a.bit_length(), {10000: 3881, 10404: 4037}[k], "rounded transfer size")
        require(a*a < 2**(k-1), "replica square")
        require(a*s*k**8 < 2**(k-1), "description reserve")
    return checks, tuple(totals)


def main():
    tests = (
        (trim, (36855, 3047, 21519, 5015070)),
        (nested, (1024, 84, 27352)),
        (price_grid, (((0, 1020), (1, 1104), (2, 504)), -425704)),
        (certificate, (467, (-6561731000, -76201400, -752161731000, -744), 126070080860)),
        (profiles, [(5692, 71139, 20124), (5648, 98804, 20124)]),
        (parity_energy, (768, 8, 6144, 14336)),
        (masks, (225, 7200, "63705/256", 420)),
        (distances, (((0, 64), (4, 1600), (6, 1728), (8, 640), (10, 64)),
                     45460480, (4, 4, 4, 4, 4, 4, 4, 4, 6, 4, 4, 6,
                                4, 4, 4, 4, 4, 4, 4, 4, 6, 4, 4, 6))),
        (detectors, (2832, 64, 4224, ((156, 204, 156, 156, 204, 204, 156, 156),
                                      (84, 84, 84, 84, 84, 84, 132, 84),
                                      (84, 84, 84, 132, 84, 84, 84, 84)))),
        (cubes, (64640, 384)),
        (exposure, (2, 20, "1/8", 36, 426, "1261/240")),
        (exponents, (108, (271296, 281628, 262656, -38016))),
    )
    for panel, expected in tests:
        actual = panel()
        equal(actual, expected, panel.__name__)
        print(panel.__name__, actual)


if __name__ == "__main__":
    main()
