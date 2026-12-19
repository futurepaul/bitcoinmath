"""66F. Exact arithmetic and hostile controls. The ordinary replay needs only Python."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import lcm, prod


def equal(actual, expected, label):
    if actual != expected:
        raise ArithmeticError((label, actual, expected))


def require(value, label):
    if not value:
        raise ArithmeticError(label)


V, G = Q(2, 3), Q(1, 3)
ROWS = ((2, -1, 1), (3, 0, 2), (5, 2, 4), (4, 4, 4))
DUAL = (G, 0, 0, Q(1, 12))


def optimum():
    equal(tuple(sum(w*x for w, x in zip(DUAL, col, strict=True))
                for col in zip(*ROWS, strict=True)), (1, 0, V), "upper bound")
    equal(ROWS, ((2, -1, 1), (3, 0, 2), (5, 2, 4), (4, 4, 4)), "price rows")
    equal(tuple(a*V+b*G-c for a, b, c in ROWS), (0,)*4, "all bind")
    equal(V-Q(6521, 10000), Q(437, 30000), "gain")
    equal(V+G, 1, "terminal cap")
    return V, G


def optimize(peak):
    proof = peak.peak(ROWS)
    require(peak.verify(ROWS, proof), "optimizer proof")
    require(peak.verify(ROWS, ((V, G), DUAL)), "two-row dual")
    equal(proof.point, optimum(), "optimizer")


def budgets():
    count = ties = 0
    blocks = [(0, 0)]+[(b, e) for b in range(3, 16) for e in range(1, b//3+1)]
    equal(set(blocks), {(b, e) for b in range(16) for e in range(6)
                        if 3*e <= b and bool(b) == bool(e)}, "block domain")
    for u, r, z, (b, e) in product(range(6), range(6), range(6), blocks):
        ell = r+z
        a = u+2*ell+b
        if a == 0:
            continue
        # (15) expanded with denominator 12, including energy and count separately.
        def raw(v, g):
            return (4*(b*v-3*(ell+b-e))+2*ell*g-6*u+2*v*(u+ell)
                    +u*v+3*v*r+2*(v+g)*z)
        score = raw(2, 1)
        tape = "U"*u+"AR"*r+"AT"*z+"B"*b
        discount = 3*u+5*r+4*z+4*b
        anchor, fresh = 2*ell, u+r
        equal((a, anchor, fresh, anchor+fresh, discount),
              (len(tape), 2*tape.count("A"), sum(c in "UR" for c in tape),
               u+3*r+2*z, raw(3, 1)-score), "discount and powers")
        equal(raw(2, 2)-score, 2*r+4*z, "cap coefficient")
        equal(score, 4*(3*e-b), "every score")
        equal((score <= 0, discount >= a, anchor+fresh <= 2*a),
              (True, True, True), "integration")
        ties += int(score == 0)
        count += 1
    return count, ties


def old_scores():
    # 65F (14). Prefix sums of independently priced slots vs a one-slot update.
    best = []
    for floor, y in ((0, 2350), (2350, 2800), (2800, 3042)):
        z = 3042-y
        maximum = Q(-100000)
        tested = 0
        for n in range(1, 42):
            for m in range(3*n, 21*n):
                q = min(0, (m-n)*3042-13479*n)
                unit = lcm(*range(m-n, m))
                costs = [max(floor*unit if i > 2 else 0, (13479*i+q)*(unit//(m-i)))
                         for i in range(1, n+1)]
                base = (-437*m+6084*n+q+4*z)*unit
                refq = min(0, m*(2*6521-10000)-n*(10000+6521))
                equal(q, refq, "last-bin constraint")
                reference = [max((0 if j < 2 else floor)*unit,
                                 divmod((refq+(20000-6521)*(j+1))*unit, m-1-j)[0])
                             for j in range(n)]
                equal(costs, reference, "sorted-bin lower bounds")
                prefix = [0]
                for v in reference:
                    prefix.append(prefix[-1]+v+z*unit)
                suffix = [0]
                for v in reversed(reference):
                    suffix.append(suffix[-1]+max(y*unit, v))
                cur = base-2*sum(max(y*unit, v) for v in costs)
                for j in range(n+1) if z else (n,):
                    if z and j:
                        cur += 2*(max(0, y*unit-costs[j-1])-z*unit)
                    penalty = 874*max(0, 3-j)*unit if z else 0
                    now = (cur if z else base-2*sum(costs))-penalty
                    # Direct score including every unselected split.
                    alt = (-437*(m+2*(3-min(3, j))*int(z != 0))+q+4*z)*unit
                    alt += 2*(3042*n*unit-prefix[j]-suffix[n-j])
                    equal(now, alt, "every legacy split")
                    require(now < 0, "legacy sign")
                    if now*maximum.denominator > maximum.numerator*unit:
                        maximum = Q(now, unit)
                    tested += 1
        best.append((tested, maximum))
    return best


def cap_scan():
    # Reconstruct the old law, then rebuild its prefix moments after a real move.
    W, C, G0, A = 10**10, 13479, 3042, 2350
    weights = []
    f = m = 0
    for tick in range(G0):
        rhs = 7832+2*min(tick+692, max(tick, A))-90
        val = max(0, min(W-f, (rhs*W-C*f-m)//(C+tick)))
        weights.append(val)
        f, m = f+val, m+tick*val
    weights.append(W-f)
    equal((weights[-1], sum(x > 0 for x in weights)), (54831218, 2351), "65F law")

    def gaps(move):
        mass = weights.copy()
        mass[0] += move
        mass[-1] -= move
        equal((sum(mass), min(mass)), (W, 0), "mass")
        mean = sum(t*x for t, x in enumerate(mass))
        f = m = 0
        for d in range(G0+1):
            for side in (-1, 0, 1):
                if not 0 <= 2*d+side <= 2*G0:
                    continue
                if side == 1:
                    f, m = f+mass[d], m+d*mass[d]
                h = A if 2*d+side <= 4700 else G0
                low = 40000-2*(h+d)-4*(6521-d)
                high = 40000-2*(h+10000)-2*(6521-d)-6521
                yield (d, side), (437*W-mean, (1311+2*d)*W-mean,
                                  low*(W-f)+high*f-m)
        equal((f, m), (W-mass[-1], mean-G0*mass[-1]), "strict prefix")
    seen = []
    pref = moment = 0
    for (point, base), (left, plus), (right, minus) in zip(gaps(0), gaps(1), gaps(-1), strict=True):
        d, side = point
        equal((left, right), (point, point), "fixed sites")
        direction = (-3042, -3042, 13479 if d > 0 or side == 1 else 0)
        equal(tuple(x-y for x, y in zip(base, plus, strict=True)), direction, "move cap to zero")
        equal(tuple(x-y for x, y in zip(minus, base, strict=True)), direction, "reverse move")
        equal(base[:2], (14133452021, 14133452021+(874+2*d)*W), "ordinary gaps")
        require(base[2] >= 90*W, "exception reserve")
        if side == 1:
            pref += weights[d]
            moment += d*weights[d]
        eligible = d < A or (d == A and side <= 0)
        equal(base[2], (7832+2*d+1384*eligible)*W-13479*pref-moment,
              "exception from closed form")
        seen.append(point)
    equal(seen, [(0, 0), (0, 1)]+list(product(range(1, 3042), (-1, 0, 1)))
          +[(3042, -1), (3042, 0)], "every inward side")
    return len(seen)


def anchors():
    # Three indices for V, two distinguishable anchors, one unused row.
    visits = {}
    for paint in product(range(3), repeat=6):
        pools = [tuple(i for i, c in enumerate(paint) if c == j) for j in range(3)]
        for v, i, j in product(permutations(pools[0], 3), pools[1], pools[2]):
            key = v+(i, j)
            visits[key] = visits.get(key, 0)+1
    equal(visits, dict.fromkeys(permutations(range(6), 5), 3), "fixed pools")
    # Two anchored pairs, one singleton alternative, all distinct, actual tilted words.
    dom = range(4)
    g = (1, -1, 1, -1)
    results = []
    for tilt in (0, 1, 2):
        left = centered = missing = 0
        for z, w in product((-1, 1), repeat=2):
            rx = [3+tilt*z*v for v in g]
            ry = [3+tilt*w*v for v in g]
            equal((sum(rx), sum(ry)), (12, 12), "tilted law")
            for a, b, c in permutations(dom, 3):
                def kernel(x, y):
                    return (x+a+1)*(y-b+2)*(1+int(c == x))*(1+int(y == a))
                for x, y in product(dom, repeat=2):
                    scale = g[c]*z*w*(2+z)*(2-w)
                    delta = kernel(a, b)-kernel(a, y)-kernel(x, b)+kernel(x, y)
                    left += scale*rx[x]*ry[y]*delta
                    centered += scale*kernel(x, y)*(12*int(x == a)-rx[x])*(12*int(y == b)-ry[y])
                    missing += scale*kernel(x, y)*144*int(x == a and y == b)
        equal(left, centered, "two simultaneous changes of base")
        require(left != missing, "unchanged corners necessary")
        results.append((Q(left, 144*64), Q(missing, 144*64)))
    return len(visits), results


def submasks(mask):
    return tuple(i for i in range(8) if i & mask == i)


def relative_energy():
    # Condition on an actual anchor a. The remaining copy is based at 1-a.
    # Use integer product masses of denominator 4^3 for X and its fresh copy.
    subs = tuple(submasks(i) for i in range(8))
    equal([len(x) for x in subs], [1, 2, 2, 4, 2, 4, 4, 8], "all subsets")
    replace = {}
    for x, y, j in product(range(8), repeat=3):
        dest = x-(x & j)+(y & j)
        equal(dest, sum((1 << b) for b in range(3)
                       if (y if j >> b & 1 else x) >> b & 1), "each fresh corner")
        replace[x, y, j] = dest
    total = cases = 0
    for bias in (0, 1):
        weights = tuple(prod(2+bias*(1-2*((x >> j) & 1)) for j in range(3))
                        for x in range(8))
        equal(sum(weights), 64, "mass of three rows")
        pairs = [(x, y, weights[x]*weights[y]) for x, y in product(range(8), repeat=2)]
        for table, a in product(range(256), range(2)):
            # Use both alternatives with weights 2*Lambda, including the sampled atom.
            def f(x, bit):
                return ((table >> (x ^ (3*a))) & 1) * (bit ^ ((x >> a) & 1))
            g = tuple(f(x, a)-f(x, 1-a) for x in range(8))
            equal(tuple(f(x, 1-a)-f(x, 1-a) for x in range(8)), (0,)*8, "base corner")
            mass = sum(w*g[x]**2 for x, w in enumerate(weights))*64
            # Conditional-mean squares, then inclusion-exclusion over supports.
            spectrum = []
            for m in range(8):
                buckets = [0]*8
                for x in range(8):
                    buckets[x & m] += weights[x]*g[x]
                # The conditional denominator need not divide 64 under tilt.
                moment = sum((Q(64*buckets[z]**2, sum(weights[x] for x in range(8)
                                  if x & m == z)) for z in subs[m]), Q(0))
                spectrum.append(moment-sum(spectrum[z] for z in subs[m] if z != m))
            equal(sum(spectrum), mass, "Parseval")
            require(min(spectrum) >= 0, "positive components")
            for m in range(8):
                signs = tuple((j, (-1)**((m ^ j).bit_count())) for j in subs[m])
                direct = sum(w*sum(sign*g[replace[x, y, j]] for j, sign in signs)**2
                             for x, y, w in pairs)
                rhs = (1 << m.bit_count())*sum(spectrum[z] for z in range(8) if m & z == m)
                equal(direct, rhs, "fresh energy before summing indices")
                require(direct <= len(subs[m])*mass, "relative bound")
                # At alternative 1-a the difference vanishes. 2 Lambda has
                # masses 5 and 7 from five uniform units and a single sample.
                coeff = sum((5+2*int(y == a))*int(y != 1-a) for y in range(2))
                equal(coeff, 7, "conditional empirical weight")
                total += coeff*direct
                cases += 1
    return cases, total


def trimmed(tensor, samples, size):
    # All masses below are multiplied by size per coordinate. Coordinates
    # 0 and 1 are individual words, 2 represents the other size-2 words.
    r = len(samples)
    s = 2
    uniform = (s, s, s*(size-2))
    laws = [tuple(u+size*pool.count(x) for x, u in enumerate(uniform)) for pool in samples]
    equal([sum(law) for law in laws], [4*size]*r, "complete measures")
    marginals = [[0]*3 for _ in samples]
    total = 0
    for pt, value in tensor.items():
        factors = [law[x] for law, x in zip(laws, pt, strict=True)]
        weight = value*prod(factors)
        total += weight
        for i, x in enumerate(pt):
            marginals[i][x] += weight//factors[i]
    lists = []
    released = residual = 0
    for i, (row, pool) in enumerate(zip(marginals, samples, strict=True)):
        m = sum(x*y for x, y in zip(row, uniform, strict=True))
        points = [x for x in pool if size*row[x] > m]   # L=1
        rest = size*sum(row[x] for x in pool if size*row[x] <= m)
        equal(m+rest+size*sum(row[x] for x in points), total, "whole marginal")
        equal(m, sum(value*uniform[pt[i]]*prod(laws[j][pt[j]] for j in range(r) if j != i)
                     for pt, value in tensor.items()), "release against complete measures")
        require(rest <= 5*m and len(points) <= 6, "truncated sample event")
        lists.append(points)
        released += 6*m
        residual += m+rest
    inside = size**r*sum(tensor[pt] for pt in product(*lists))
    box = size**r*prod(map(len, lists))*max(tensor.values())
    require(0 <= total-inside <= residual <= released, "off-list union")
    require(inside <= box <= (6*size)**r*max(tensor.values()), "terminal product")
    require(total <= released+box, "simultaneous bound")
    return total, released, inside, tuple(map(tuple, lists))


def trimming():
    tests = failures = mixed = 0
    for r in (1, 2, 3):
        corners = list(product(range(2), repeat=r))
        for table in range(1 << len(corners)):
            small = {pt: (table >> j) & 1 for j, pt in enumerate(corners)}
            equal(sum(small[pt] << j for j, pt in enumerate(corners)), table, "tensor mask")
            for samples in product(((0, 0), (1, 0), (1, 1)), repeat=r):
                total, released, inside, lists = trimmed(small, samples, 128)
                failures += int(total > released)
                mixed += int(0 < inside < total)
                tests += 1
    # Nonzero background, repeated sampled words and a strict threshold tie.
    dense = {pt: 1+128*int(pt == (0, 0)) for pt in product(range(3), repeat=2)}
    equal(trimmed(dense, ((0, 0), (0, 1)), 128)[3], ((0, 0), (0,)), "adaptive lists")
    tied = {(0,): 1, (1,): 63, (2,): 0}
    equal(trimmed(tied, ((0, 1),), 128)[3], ((1,),), "strict tag")
    return tests, failures, mixed


def spread():
    # Count distinct projections at all levels. At s=8 and D=64, 4sU
    # alone misses rare levels. Deleting two positions cures every deficit.
    hits = (0, 0, 1, 2, 3, 4, 5, 6)
    b = (9, 4, 2, 2, 1, 1, 1, 1, 2, 2, 1, 1)+(0,)*52
    observed = sorted((b[j] for j in hits), reverse=True)
    out = []
    for t in sorted(set(b)-{0}):
        whole = sum(x >= t for x in observed)
        tail = sum(x >= t for x in observed[2:])
        regular = Q(4*len(hits)*sum(x >= t for x in b), len(b))
        equal((whole-tail, whole-regular), (2, Q(3, 2) if t == 9 else 2),
              "deleted mass and uncorrected deficit")
        equal((tail <= regular, whole <= regular+2), (True, True), "rare level correction")
        out.append((t, whole, tail, regular))
    equal(observed, [9, 9, 4, 2, 2, 1, 1, 1], "positions not distinct words")
    return tuple(out)


def rare_paths():
    # Fair sign bit on a 32 point space. Count all possible atom types.
    theta, eta = Q(1, 8), Q(1, 3)
    cases = rare = bad_rare = rescues = 0
    for pos, neg in product(range(17), repeat=2):
        p, d = Q(pos+neg, 32), Q(pos-neg, 32)
        flag = abs(d) > eta*(p+theta)
        equal(flag, 3*abs(pos-neg) > pos+neg+4, "strict rare threshold")
        if flag:
            require(d*d/p > 4*theta*eta*eta, "rare information")
        if 0 < p < theta:
            rare += 1
            bad_rare += int(flag)
            rescues += int(not flag and abs(d) > eta*p)
        cases += 1
    unprotected = sum(3*abs(u-v) > u+v for u, v in product(range(4), repeat=2) if 0 < u+v < 4)
    equal((unprotected, bad_rare+rescues), (6, 6), "floor-free comparison")
    return cases, rare, bad_rare, rescues


def switches():
    # Affine factors on 3 bits, C the even code with systematic sites 0,1.
    affine = tuple(a ^ b ^ c ^ d for a, b, c, d in product((0, 255), (0, 240),
                                                             (0, 204), (0, 170)))
    equal(len(set(affine)), 16, "switch set")
    openings = (0,)+tuple(1 << i for i in range(8))+(3,)
    equal(openings, (0, 1, 2, 4, 8, 16, 32, 64, 128, 3), "unique ordered masks")
    zero = [x for x in range(256) if x & 3 == 0 and x.bit_count() % 2 == 0]
    equal(len(zero), 32, "zero subcode")
    good = boundary = 0
    for alpha in affine:
        require(all((alpha & b) in zero for b in affine if b & 3 == 0), "masked products")
        for fixed in openings:
            counts = [0]*4
            for dv in range(256):
                if dv & fixed or any((x & dv).bit_count() % 2 for x in zero):
                    continue
                du = alpha & dv
                require(not any((b & du).bit_count() % 2 for b in affine if b & 3 == 0),
                        "switch syndrome")
                bits = ((dv & 5).bit_count() % 2, (dv & 6).bit_count() % 2)
                counts[2*bits[0]+bits[1]] += 1
            if fixed == 3:
                equal(counts, [1, 0, 0, 1], "rank lost")
                boundary += 1
            else:
                equal(counts, [1 if fixed else 2]*4, "onto")
                good += 1
    return good, boundary, openings


def affine_stop():
    counts = []
    for r in range(1, 6):
        scores = [[] for _ in range(2*r+1)]
        for u, second in product(range(1 << r), repeat=2):
            score = u.bit_count()+second.bit_count()
            output = (u ^ second).bit_count() % 2
            scores[score].append(output)
        equal([set(row) for row in scores], [{i % 2} for i in range(2*r+1)], "alternation")
        equal(sum(map(len, scores)), 4**r, "whole two-record cube")
        counts.append(len(scores))
    return tuple(counts)


def gate(code, l, r):
    return (code >> (2*l+r)) & 1


def relations():
    # Child pairs use order 00,01,10,11. Test all local failures against
    # the independent 16-bit rectangle of reachable input combinations.
    sets = [tuple(p for p in range(4) if (m >> p) & 1) for m in range(16)]
    rect = [(a, b, sum(1 << (4*x+y) for x, y in product(sets[a], sets[b])))
            for a, b in product(range(16), repeat=2)]
    equal(len(set(mask for _, _, mask in rect)), 226, "all nonempty rectangles and empty")
    tested = bad = gauge = 0
    for f, g in product(range(16), repeat=2):
        def outputs(x, y):
            return gate(f, x//2, y//2), gate(g, x % 2, y % 2)
        disagree = sum(1 << (4*(2*a+c)+2*b+d) for a, b, c, d in product(range(2), repeat=4)
                       if ((f >> (2*a+b)) ^ (g >> (2*c+d))) & 1)
        for a, b, mask in rect:
            defect = any(x0 != x1 for x0, x1 in (outputs(x, y) for x, y in product(sets[a], sets[b])))
            equal(defect, bool(mask & disagree), "all child pairs at the root")
            bad += int(defect)
            tested += 1
        for left, right, out in product(range(2), repeat=3):
            shifted = sum((gate(g, a ^ left, b ^ right) ^ out) << (2*a+b)
                          for a, b in product(range(2), repeat=2))
            failing = [gate(f, a, b) ^ gate(shifted, a ^ left, b ^ right) ^ out
                       for a, b in product(range(2), repeat=2)]
            equal(sum(b << i for i, b in enumerate(failing)), f ^ g, "wire change")
            gauge += 1
    return tested, bad, gauge


def shares():
    # Two blocks of four shares. Independence concerns the requested bit.
    def answers(p, i):
        block = (p >> (4*(i//4))) & 15
        others = tuple((block >> j) & 1 for j in range(4) if j != i % 4)
        return others+(block.bit_count() % 2,)
    checks = pairs = 0
    for i in range(8):
        bank = [answers(p, i) for p in range(256)]
        equal([sum(bits) % 2 for bits in bank], [p >> i & 1 for p in range(256)], "recovery")
        for n in range(4):
            for subset in combinations(range(4), n):
                law = {}
                for p, bits in enumerate(bank):
                    key = tuple(bits[j] for j in subset)
                    law[key] = law.get(key, 0)+(1-2*(p >> i & 1))
                equal(law, dict.fromkeys(product(range(2), repeat=n), 0), "proper subset")
                checks += 1
    for p in range(256):
        for j in range(8):
            effects = [sum(a != b for a, b in zip(answers(p, i), answers(p ^ (1 << j), i),
                                                  strict=True)) for i in range(8)]
            equal(effects, [0 if i//4 != j//4 else 1 if i == j else 2 for i in range(8)],
                  "leaves changing")
            equal(sum(effects), 7, "unnormalized distance")
            pairs += 1
    return checks, pairs


def data_checks():
    total, released, inside, tags = trimmed({(0, 0): 1}, ((0, 0), (0, 0)), 128)
    peak, shift = optimum()
    masks = switches()[2]
    # Independent numerical fixtures for the auditor. Keep the error local.
    witness = dict(v=peak, g=shift, dual=DUAL, cap=(-3042, -3042, 13479),
                   tie=(-3042, -3042, 0), old=(444276, 444276, 15498),
                   centered=anchors()[1][1][0], masks=masks, zero=masks[0],
                   r=rare_paths(), tail=spread()[-1], scores=budgets(),
                   total=total, release=released, box=inside, tags=tags, cube=affine_stop(),
                   gate=gate(6, 1, 1), price=Q(5, 4), denom=Q(1, 8),
                   discount=3*2+5*3+4*2+4*6, parity=Q(7, 8), exposure=2*(3+2)+2+3)
    tests = {
        "primal": lambda x: x["v"]*3 == 2,
        "heavy": lambda x: x["g"]*3 == 1,
        "dual": lambda x: x["dual"] == (Q(1, 3), 0, 0, Q(1, 12)),
        "move": lambda x: x["cap"] == (-3042, -3042, 13479),
        "zero tie": lambda x: x["tie"] == (-3042, -3042, 0),
        "legacy": lambda x: sum(x["old"]) == 904050,
        "subtract": lambda x: 16*x["centered"] == -13,
        "open": lambda x: x["masks"] == (0, 1, 2, 4, 8, 16, 32, 64, 128, 3),
        "none": lambda x: x["zero"] == 0,
        "rare": lambda x: x["r"] == (289, 9, 2, 4),
        "spread": lambda x: x["tail"] == (9, 2, 0, Q(1, 2)),
        "branch": lambda x: x["scores"] == (7775, 1295),
        "product": lambda x: x["total"] == 258**2,
        "full marginal": lambda x: x["release"] == 2*6*2*258,
        "terminal": lambda x: 66564 <= 6192+x["box"] and x["box"] == 256**2,
        "positions": lambda x: x["tags"] == ((0, 0), (0, 0)),
        "thresholds": lambda x: x["cube"] == (3, 5, 7, 9, 11),
        "wire": lambda x: x["gate"] == 0,
        "release rate": lambda x: 4*x["price"] == 5,
        "atom floor": lambda x: 32*x["denom"] == 4,
        "saving": lambda x: x["discount"] == 53,
        "control": lambda x: 8*x["parity"] == 7,
        "likelihood": lambda x: x["exposure"] == 15,
    }
    return witness, tests, mutations(witness, masks)


def mutations(witness, masks):
    edits = [
        ("old coefficient", "primal", "v", Q(6521, 10000)),
        ("lower cap", "heavy", "g", Q(3, 10)),
        ("wrong dual normalization", "dual", "dual", (G, 0, 0, G)),
        ("wrong direction", "move", "cap", (3042, 3042, -13479)),
        ("skip exceptional movement", "move", "cap", (-3042, -3042, 0)),
        ("count zero atom at tie", "zero tie", "tie", witness["cap"]),
        ("maxima alone", "legacy", "old", (1, 1, 1)),
        ("drop uniform term", "subtract", "centered", -1),
        ("duplicate opening", "open", "masks", masks[:4]+(4,)+masks[5:]),
        ("lose empty opening", "none", "zero", 1),
        ("no rare paths", "rare", "r", (289, 0, 0, 0)),
        ("skip floor effect", "rare", "r", (289, 9, 6, 0)),
        ("ignore repeats", "spread", "tail", (9, 1, 0, Q(1, 2))),
        ("skip nonbinding", "branch", "scores", (1295, 1295)),
        ("samples only", "product", "total", 256**2),
        ("release after trimming", "full marginal", "release", 2*6*2*256),
        ("delete terminal box", "terminal", "box", 0),
        ("diagonal only", "terminal", "box", 2*128**2),
        ("deduplicate words", "positions", "tags", ((0,), (0,))),
        ("merge threshold leaves", "thresholds", "cube", (3, 5, 7, 9, 10)),
        ("OR instead of XOR", "wire", "gate", gate(14, 1, 1)),
        ("forget release energy", "release rate", "price", 1),
        ("drop atom floor", "atom floor", "denom", 0),
        ("discount terminal cap", "saving", "discount", 55),
        ("omit parity share", "control", "parity", Q(3, 8)),
        ("omit anchor densities", "likelihood", "exposure", 5),
        ("omit released copies", "likelihood", "exposure", 12),
    ]
    return {label: (ob, dict(witness, **{key: val})) for label, ob, key, val in edits}


def main():
    for fn, expected in (
        (optimum, (Q(2, 3), Q(1, 3))),
        (budgets, (7775, 1295)),
        (anchors, (720, [(Q(7, 16), -1), (Q(-13, 16), -1), (Q(-139, 48), -1)])),
        (relative_energy, (8192, 69214208)),
        (trimming, (7068, 5125, 5125)),
        (spread, ((1, 8, 6, 6), (2, 5, 3, 3), (4, 3, 1, 1), (9, 2, 0, Q(1, 2)))),
        (rare_paths, (289, 9, 2, 4)),
        (switches, (144, 16, (0, 1, 2, 4, 8, 16, 32, 64, 128, 3))),
        (affine_stop, (3, 5, 7, 9, 11)),
        (relations, (65536, 50046, 2048)),
        (shares, (120, 2048)),
        (cap_scan, 9127),
        (old_scores, [(444276, Q(-48997, 3045)), (444276, Q(-139022, 969)),
                      (15498, Q(-11527, 68))]),
    ):
        actual = fn()
        equal(actual, expected, fn.__name__)
        print(fn.__name__, actual)
    good, tests, edits = data_checks()
    equal([k for k, check in tests.items() if not check(good)], [], "baseline")
    for name, (target, changed) in edits.items():
        equal([k for k, check in tests.items() if not check(changed)], [target], name)
    equal(len(edits), 27, "mutation count")
    print("targeted", len(edits))


if __name__ == "__main__":
    main()

