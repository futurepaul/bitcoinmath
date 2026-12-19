"""Seam 66W. Exact finite audits of resampling, signed digits and rank."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def check(tag, actual, expected):
    if actual != expected:
        raise RuntimeError(f"{tag} got {actual!r}, expected {expected!r}")


def bind(log, tag, actual, expected, damaged):
    check(tag, actual, expected)
    check("duplicate " + tag, tag in log, False)
    check("ineffective control " + tag, damaged == expected, False)
    log[tag] = (actual, expected, damaged)


def avg(xs):
    xs = tuple(xs)
    return F(sum(xs), len(xs))


def phase(x):
    return (-1) ** x.bit_count()


def sgn(x):
    return 1 if x >= 0 else -1


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def cube(k):
    return tuple(product((0, 1), repeat=k))


def thinning(log):
    # Ordered lists. A repeated word at different positions is still two draws.
    left, right = (2, 5), (1, 3, 7)
    trials = tuple(product(product(left, repeat=2), product(right, repeat=2)))
    check("trial count", len(trials), 36)
    totals = []
    for signs in product((-1, 1), repeat=6):
        h = dict(zip(product(left, right), signs, strict=True))
        samples = [avg(h[a, b] for a in aa for b in bb) for aa, bb in trials]
        mu = avg(signs)
        same = avg(y*y for y in signs)
        row = avg(avg(h[a, b] for b in right)**2 for a in left)
        col = avg(avg(h[a, b] for a in left)**2 for b in right)
        pred = (same + row + col + mu**2)/4
        check(("first", signs), avg(samples), mu)
        check(("second", signs), avg(z*z for z in samples), pred)
        totals.append(pred)
    bind(log, "two independent diagonals", sum(totals), 32, sum(totals)/2)
    check("nonconstant tensor", min(totals), F(5, 18))
    # Strict majority of all-mask matches, with an even-size tie too.
    def clip(x, masks):
        return int(2*sum((x & mask) == 0 for mask in masks) > len(masks))
    odd = [clip(x, (1, 2, 4)) for x in range(8)]
    bind(log, "clip majority", odd, [1, 1, 1, 0, 1, 0, 0, 0],
         [int(x != 7) for x in range(8)])
    bind(log, "clip tie", clip(1, (1, 2)), 0, 1)
    # h_i=x_i and k_i=1 iff x_i=z=0. With b last, cutoff is m+1.
    def bank(x, z, b):
        return x + tuple(int(2*v + z < 1) for v in x) + (b,)
    rows = [bank(x, z, b) for x in cube(4) for z, b in cube(2)]
    check("realized rows", len(set(rows)), 62)
    check("singleton layer control", sum(sum(r) == 5 for r in rows), 17)
    near = [r for r in rows if abs(sum(r)-5) <= 1]
    bind(log, "boundary band", len(near), 38, sum(sum(r) == 5 for r in rows))
    check("actual narrow layer", log["boundary band"][2], 17)
    bind(log, "weak vote", sum(sum(r) >= 5 for r in rows), 17,
         sum(sum(r) > 5 for r in rows))
    # Conditional lists have both labels and a common unit band. Trim any
    # proper subset and resample. Include equal draws in distinct positions.
    words = [sum(bank(x, 0, b)) for x in cube(1) for b in (0, 1)]
    lists = [p for size in range(1, 5) for p in combinations(range(4), size)]
    terms = 0
    for i, j in product(lists, repeat=2):
        for a, b in product(product(i, repeat=2), product(j, repeat=2)):
            val = sum(abs(words[u]-words[v]) <= 1 for u in a for v in b)
            check("surviving rectangle", val, 4)
            terms += 1
    bind(log, "all trims", terms, 6400, len(lists)**2)
    # Large score differences are unnecessary even for a well-spread tuple.
    vs = [bank(tuple(int(i == j) for j in range(4)), 0, i % 2) for i in range(5)]
    w = [tuple(a-b for a, b in zip(row, vs[-1], strict=True)) for row in vs[:-1]]
    gram = [[dot(a, b) for b in w] for a in w]
    bind(log, "independent differences", gram,
         [[2, 0, 0, 0], [0, 3, 0, 1], [0, 0, 2, 0], [0, 1, 0, 3]],
         [[2*int(i == j) for j in range(4)] for i in range(4)])
    return len(totals), terms


def regression(rows):
    features, ys = zip(*rows, strict=True)
    d = len(features[0])
    cols = tuple(zip(*features, strict=True))
    mat = [[F(dot(a, b)) for b in cols + (ys,)] for a in cols]
    answer = [F(0)] * d
    pivots = []
    for j in range(d):
        k = len(pivots)
        idx = next((i for i in range(k, d) if mat[i][j]), None)
        if idx is None:
            continue
        mat[k], mat[idx] = mat[idx], mat[k]
        mat[k] = [v/mat[k][j] for v in mat[k]]
        for i in range(d):
            if i != k:
                mat[i] = [a-mat[i][j]*b for a, b in zip(mat[i], mat[k], strict=True)]
        pivots.append(j)
    for i, j in enumerate(pivots):
        answer[j] = mat[i][-1]
    errors = [dot(answer, x)-y for x, y in rows]
    check("normal equations", [dot(errors, c) for c in cols], [0]*d)
    return answer


def residue(weights, x, q):
    # Each true bit contributes its weight modulo q in unary.
    poly = [1]+[0]*(q-1)
    for w, bit in zip(weights, x, strict=True):
        for _ in range((w % q)*bit):
            poly = [a ^ b for a, b in zip(poly, [0]+poly[:-1], strict=True)]
    return sum(1 << i for i in range(q.bit_length()-1) if poly[1 << i])


def closest(y, r, q, cap):
    low = (-cap-r+q-1)//q
    high = (cap-r)//q
    if low > high:
        raise ValueError("empty coset")
    t = (F(y)-r)/q
    floor = t//1
    index = floor + int(t-floor > F(1, 2))
    return r + q*max(low, min(high, index))


def combine(ds, cap, width):
    base = 1 << width
    if base <= 2*cap:
        raise ValueError("block too short")
    lo = hi = 0
    for off in range(0, len(ds), width):
        block = sum((d+cap) << j for j, d in enumerate(ds[off:off+width]))
        lo += (block % base) << off
        hi += (block // base) << (off+width)
    return lo, hi, lo + hi - cap*((1 << len(ds))-1)


def digits(log):
    q = 4
    trials = 0
    for w in product((-1, 0, 1), repeat=5):
        for x in cube(5):
            check(("Lucas", w, x), residue(w, x, q), dot(w, x) % q)
            trials += 1
    bind(log, "negative residue", residue((-1, 1), (1, 0), 8), 7, 1)
    counts = [0, 0, 0]
    for r in range(q):
        for j in range(-48, 49):
            y = F(j, 4)
            candidates = [a for a in range(-7, 8) if a % q == r]
            truth = min(candidates, key=lambda a: (abs(a-y), a))
            got = closest(y, r, q, 7)
            check(("clip", r, y), got, truth)
            for a in candidates:
                check("pointwise loss", (a-got)**2 <= 4*(a-y)**2, True)
            counts[0] += y < min(candidates)-2
            counts[1] += y > max(candidates)+2
            counts[2] += sum(abs(a-y) == abs(truth-y) for a in candidates) == 2
    bind(log, "nearest tie", closest(-1, 1, q, 7), -3, 1)
    bind(log, "low saturation", closest(-12, 3, q, 7), -5, -13)
    bind(log, "high saturation", closest(12, 1, q, 7), 5, 13)
    bind(log, "quarter grid", counts, [72, 72, 11], [36, 36, 11])
    # Learn each digit on z,r, using deliberately singular designs.
    weights = (1, 1, 1, 1, 1, 1, 1, 1, 1)
    mixed = (257, -258, 65, -32, 125, -62, 129, -514, 513)
    xs = cube(6)
    hs = {x: x[:4] + tuple((1-x[i])*(1-x[4]) for i in range(4)) + (x[-1],) for x in xs}
    out = []
    for w in (weights, mixed):
        dec = {x: [] for x in xs}
        for j in range(max(map(abs, w)).bit_length()):
            signed = tuple(sgn(a)*((abs(a) >> j) & 1) for a in w)
            for z, r in product((0, 1), range(q)):
                domain = [x for x in xs if x[4] == z and residue(signed, hs[x], q) == r]
                if not domain:
                    continue
                data = [((1,)+x, dot(signed, hs[x])) for x in domain]
                fit = regression(data)
                for x, (feat, val) in zip(domain, data, strict=True):
                    guess = closest(dot(feat, fit), r, q, len(w))
                    check("learned digit", guess, val)
                    dec[x].append(guess)
        got = [combine(dec[x], len(w), 5)[-1] for x in xs]
        check("decoded scores", got, [dot(w, hs[x]) for x in xs])
        out.append(got)
    bind(log, "shifted blocks", combine((7, -6, 2, 7, -2, 5, 0, -1, 4), 7, 4),
         (2964, 1696, 1083), (2964, 106, 1083))
    check("lost block shift", log["shifted blocks"][2], (2964, 1696//16, 2964+1696-7*511))
    # All cuts on two exceptional patterns. Filter before summing the pair.
    cuts = (-260, -1, 0, 5, 65, 257, 513)
    hist = [0]*4
    asym = []
    for a, b in product(cuts, repeat=2):
        for x, h, k in zip(xs, *out, strict=True):
            pick = (a, b)[x[0]]
            diff = (h >= 5) != (k >= pick)
            control = (x[1]+x[4]+x[5]) % 2
            hist[2*control + int(diff)] += 1
            u, v, t, s, z, last = x
            subtotal = 257*u-258*v+65*t-32*s+513*last
            if not z:
                subtotal += 125*(1-u)-62*(1-v)+129*(1-t)-514*(1-s)
            first = last and (not z or u+v+t+s == 4)
            second = subtotal >= (b if u else a)
            check(("cut pair", a, b, x), (diff, control), (bool(first) ^ second, v ^ z ^ last))
            if a == -260 and b == 513 and diff:
                asym.append(sum(val << j for j, val in enumerate(x)))
    bind(log, "ordered cutoff table", (len(asym), sum(asym)), (28, 1061), (28, 1060))
    bind(log, "shared parity filter", hist, [791, 777, 910, 658], [sum(hist), 0, 0, 0])
    # Two cosets, an alias with a cost, and a correct clipped extreme.
    ys = (0, 0, 4, 8, 5, 5, 5, 1)
    fit = {r: avg(y for y in ys if y % q == r) for r in (0, 1)}
    gs = [closest(fit[y % q], y % q, q, 8) for y in ys]
    price = sum((y-g)**2 for y, g in zip(ys, gs, strict=True))
    bind(log, "alias squared certificate", F(price, q*q*len(ys)), F(1, 2), F(1, 4))
    check("halved charge control", log["alias squared certificate"][2], F(price, 2*q*q*len(ys)))
    bind(log, "alias mistakes", sum(y != g for y, g in zip(ys, gs, strict=True)), 4, 3)
    # Every table for an affine predictor on a pair has zero mixed difference.
    spreads = []
    for a, b in product(range(-4, 5), repeat=2):
        res = [F(2*x*y-a*x-b*y, 2) for x, y in cube(2)]
        check("mixed derivative", res[0]-res[1]-res[2]+res[3], 1)
        spreads.append(max(res)-min(res))
    bind(log, "sharp pair gap", min(spreads), F(1, 2), 1)
    return trials, tuple(hist)


def learned_tree(log):
    # Ternary conjunctions replicated four times. The residue is constant.
    xs = cube(5)
    d = {x: 4*(x[1]*x[3] if x[0] else x[2]*x[4]) for x in xs}
    losses = {}
    def price(free):
        if free not in losses:
            rows = [((1,)+x, d[x]) for x in free]
            fit = regression(rows)
            losses[free] = sum((dot(a, fit)-b)**2 for a, b in rows)/len(xs)
        return losses[free]
    def children(domain, j):
        return tuple(tuple(x for x in domain if x[j] == v) for v in (0, 1))
    def best(domain, available, depth):
        cost = price(domain)
        if depth:
            for j in available:
                branch = sum(best(side, available-{j}, depth-1) for side in children(domain, j))
                cost = min(cost, branch)
        return cost
    profile = [best(xs, set(range(5)), depth) for depth in range(3)]
    fixed = [sum(price(tuple(x for x in xs if (x[i], x[j]) == bits)) for bits in cube(2))
             for i, j in combinations(range(5), 2)]
    # Independent formula by dropping all residual Walsh terms of order >1.
    for free, actual in losses.items():
        js = [j for j in range(5) if len({x[j] for x in free}) == 2]
        totals = [sum(d[x]*(-1)**sum(x[j] for j in indices) for x in free)
                  for k in range(2, len(js)+1) for indices in combinations(js, k)]
        check("residual energy", actual, F(dot(totals, totals), len(free)*32))
    bind(log, "adaptive query costs", profile, [2, 1, 0], [2, 1, F(1, 2)])
    bind(log, "fixed query cost", min(fixed), F(1, 2), profile[-1])
    check("static tree control", log["adaptive query costs"][2], [profile[0], profile[1], min(fixed)])
    cube3 = cube(3)
    case = [((1,)+x, 4*int(sum(x) >= 2)) for x in cube3]
    fit = regression(case)
    bind(log, "positive loss fit", fit, [-1, 2, 2, 2], [0, 2, 2, 2])
    check("zero alias", [closest(dot(a, fit), 0, 4, 4) for a, _ in case], [b for _, b in case])
    return len(losses), tuple(profile)


def fourier(log):
    # Inner products of U (nonzero row labels) against all column labels.
    # R = row-centered matrix multiplied by r. RR^t = s*r*(rI-J).
    cells = 0
    for s in (4, 8):
        r = s-1
        a = [[phase(u & v) for v in range(s)] for u in range(1, s)]
        b = [[r*y - sum(col) for y, col in zip(row, zip(*a, strict=True), strict=True)]
             for row in a]
        check("right constants", [sum(row) for row in b], [0]*r)
        check("left constants", [sum(c) for c in zip(*b, strict=True)], [0]*s)
        gram = [[dot(v, w) for w in b] for v in b]
        target = [[s*r*(r*int(i == j)-1) for j in range(r)] for i in range(r)]
        check("centered Gram", gram, target)
        cells += r*s
        # With normalized counting and the row-centering divided out.
        mass2 = F(sum(gram[j][j] for j in range(r)), r*r*r*s)
        bind(log, f"trace factor s={s}", mass2*(r-1), F((r-1)**2, r), F(r-1))
    # Each projected block of the table is checked entry by entry.
    coeff = (3, -1, 2, -4)
    blocks = {}
    for i, j in product(range(1, 4), repeat=2):
        for x, y in product(range(4), repeat=2):
            u, v = phase(i & x), phase(j & y)
            blocks[i, j, x, y] = dot(coeff, (1, u, v, u*v))
    for i, j, x, y in blocks:
        def get(l, h):
            return blocks[l, h, x, y]
        mean_i = avg(get(l, j) for l in range(1, 4))
        mean_j = avg(get(i, h) for h in range(1, 4))
        joint = avg(get(l, h) for l, h in product(range(1, 4), repeat=2))
        q = get(i, j)-mean_i-mean_j+joint
        ref = -4*(phase(i & x)-F(4*int(x == 0)-1, 3))*(phase(j & y)-F(4*int(y == 0)-1, 3))
        check(("project both", i, j, x, y), q, ref)
    bind(log, "signed centered product", blocks[1, 2, 1, 2], -2, 6)
    prices = []
    for table in product((-1, 0, 1), repeat=4):
        c = [avg(table[x]*phase(x & mask) for x in range(4)) for mask in range(4)]
        if not any(c):
            continue
        k = max(j.bit_count() for j in range(4) if c[j])
        check("integer step", all((v*(2**k)).denominator == 1 for v in c), True)
        t = F(9, 8)
        price = sum(abs(v)*t**j.bit_count() for j, v in enumerate(c))
        prices.append(price/((t+1)/2)**k)
    bind(log, "integer induction", min(prices), 1, F(9, 8))
    # Exact Fourier inversion in Z[w]/(w^8+1) at primitive order 16.
    def roots(exps):
        out = [0]*8
        for j in exps:
            out[j % 8] += (-1)**((j % 16)//8)
        return tuple(out)
    gate = tuple(range(7))
    check("frequency one", roots(-t for t in gate), (1, 0, -1, -1, -1, -1, -1, -1))
    wire = (-3, 2, -1, 4)
    for x in cube(4):
        a, b = dot(wire[:2], x[:2]), dot(wire[2:], x[2:])
        z = roots(j*a + j*b - j*t for j in range(16) for t in gate)
        check(("cyclic gate", x), z, (16*int(a+b >= 0),)+(0,)*7)
    bind(log, "inverse phase", roots(-t for t in gate),
         (1, 0, -1, -1, -1, -1, -1, -1), roots(gate))
    # Fourth-root atoms on four inputs. Verify the rank-two real decomposition
    # in every nontrivial orientation and an exact two-sample variance.
    def real(a):
        return (1, 0, -1, 0)[a % 4]
    def imag(a):
        return (0, 1, 0, -1)[a % 4]
    values = []
    for x in cube(4):
        sample = []
        for start, step in ((1, 1), (0, 3), (0, 3), (2, -1)):
            angles = [step*a*b for a, b in zip((1, 2, 1, -1), x, strict=True)]
            f = real(start+sum(angles))
            sample.append(4*f)
            for mask in cube(4)[1:-1]:
                a = start+dot(mask, angles)
                b = dot(tuple(1-v for v in mask), angles)
                check("two real factors", real(a)*real(b)-imag(a)*imag(b), f)
        mu = avg(sample)
        err = avg((F(y+z, 2)-mu)**2 for y, z in product(sample, repeat=2))
        check("two draws", 2*err, avg(y*y for y in sample)-mu**2)
        values.append(err)
    bind(log, "sampling normalization", avg(values), F(7, 2), 7)
    return cells, len(blocks), len(prices)


def fwht(a):
    w = list(a)
    k = 1
    while k < len(w):
        for i in range(0, len(w), 2*k):
            for j in range(i, i+k):
                a0, a1 = w[j], w[j+k]
                w[j], w[j+k] = a0+a1, a0-a1
        k *= 2
    return w


def selector(log):
    # Three raw control bits, one bit in each of three left/right blocks,
    # three independent tags. The sign of W already has no ties.
    def letter_score(u, v, z, tag):
        perm = u ^ int(z.bit_count() >= 2)
        return tuple(phase(((perm & v) ^ tag) & (1 << i)) for i in range(3))
    def score(t):
        a, b, c = t
        return ((1+a)*b+(1-a)*c)//2
    def explicit(u, v, z, tag):
        u0, u1, u2 = ((u >> i) % 2 for i in range(3))
        maj = int(z in (3, 5, 6, 7))
        flip = ((u0+maj)*(v % 2)+tag) % 2
        return (-1)**(u2*(v//4)+tag//4) if flip else (-1)**(u1*((v//2)%2)+tag//2)
    vals = []
    count = [0, 0]
    swapped = 0
    for tag, z, v, u in product(range(8), repeat=4):
        y = letter_score(u, v, z, tag)
        b = score(y)
        check(("selector", u, v, z, tag), b, explicit(u, v, z, tag))
        swapped += b != score((-y[0], y[1], y[2]))
        count[int(y[0] > 0)] += int(y[1] != y[2])
        vals.append(b)
    bind(log, "selector polarities", count, [1024, 1024], [swapped, 0])
    bind(log, "tag at null site", vals[(5 << 9) + (3 << 6)], -1, 1)
    bind(log, "weak zero", [sgn(j) for j in (-2, 0, 2)], [-1, 1, 1], [-1, -1, 1])
    # Project tags 0 and 1, divide out their product, translate v at 0.
    proj = {}
    def project(arr):
        return sum(phase(tag & 3)*arr[tag] for tag in range(8))
    check("nonunit projection", project((3, -5, 7, 1, 9, 4, -6, 3)), 16)
    for u, v, z in product(range(8), repeat=3):
        p = project(vals[u + 8*v + 64*z::512])
        a, b, _ = letter_score(u, v, z, 0)
        check("projected coefficient", p, 4*a*b)
        proj[u, v, z] = p
    for u, v, z in proj:
        p = proj[u, v, z]*proj[u, v ^ (v & 1), z]
        check("right translation", p, 16*letter_score(u, v, z, 0)[0])
    bind(log, "projection denominator", proj[0, 1, 7], -4, -8)
    spectrum = fwht(vals)
    check("selector Parseval", dot(spectrum, spectrum), 4096**2)
    support = sum(v != 0 for v in spectrum)
    bind(log, "physical support", support, 88, 16)
    angles = []
    for size in (3, 5, 7, 9):
        m = (size-1)//2
        maj = [int(x.bit_count() > m) for x in range(1 << size)]
        spec = fwht(maj)
        for j in range(1 << size):
            k = j.bit_count()
            if k == 0:
                target = 1 << (size-1)
            elif k % 2 == 0:
                target = 0
            else:
                l = k//2
                target = -((-1)**l)*comb(2*m, m)*comb(m, l)//comb(2*m, 2*l)
            check(("majority", size, j), spec[j], target)
        angles.append(sum(y != 0 for y in spec))
    bind(log, "odd levels", angles, [5, 17, 65, 257], [4, 16, 64, 256])
    # Parity on overlapping coordinates times a control, via TWO thresholds.
    rows = 0
    for mask in range(32):
        for x in range(32):
            a = (x & mask).bit_count()
            b = (x & 7).bit_count()
            fired = []
            for j in range(mask.bit_count()+1):
                fired.append(int(4*(a-j)+b >= 2)-int(a >= j+1))
            check("exact firing", fired, [int(b >= 2 and a == j) for j in range(len(fired))])
            check("compiled character", sum((-1)**i*v for i, v in enumerate(fired)),
                  phase(x & mask)*int((x & 7) in (3, 5, 6, 7)))
            rows += 1
    bind(log, "overlapping selector", rows, 1024, 512)
    return support, swapped, rows


def pinning(log):
    # Permutation on 3 bits nonlinear in the two low coordinates.
    def perm(u):
        return u ^ (4*int((u & 3) == 0))
    def target(u, v):
        return phase(perm(u) & v)
    cols = (1, 2, 4, 3)
    def lin(x):
        return sum(1 << j for j in range(3) if (x & (1 << j)).bit_count()) ^ (3*int(x >= 8))
    # The fourth column is 3. The third is 4.
    def image_of(x):
        return (x & 7) ^ (3*((x >> 3) & 1))
    check("columns", [image_of(1 << j) for j in range(4)], list(cols))
    for x in range(16):
        check("column word", lin(x), image_of(x))
    def freq(mask):
        return sum((1 << j) for j, col in enumerate(cols) if phase(col & mask) < 0)
    def restrict(x, free):
        return sum(((x >> i) & 1) << j for j, i in enumerate(free))
    def place(x, free):
        return sum(((x >> j) & 1) << i for j, i in enumerate(free))
    # Transform both orientations on many affine subcubes.
    runs = changes = 0
    for rev, left, right in product((False, True), ((0, 1), (0, 3)), ((2, 3), (0, 1))):
        for a, b in product(range(16), repeat=2):
            if restrict(a, left) or restrict(b, right):
                continue
            table = []
            for y, x in product(range(4), repeat=2):
                u, v = image_of(place(x, left) | a), image_of(place(y, right) | b)
                table.append(target(v, u) if rev else target(u, v))
            true = fwht(table)
            folded = [0]*16
            unsigned = [0]*16
            for l, r in product(range(8), repeat=2):
                i, j = (r, l) if rev else (l, r)
                coefficient = 2*phase(i & perm(j))
                f, g = freq(l), freq(r)
                idx = restrict(f, left)+4*restrict(g, right)
                folded[idx] += coefficient*phase(f & a)*phase(g & b)
                unsigned[idx] += coefficient
            check(("phase fold", rev, left, right, a, b), folded, true)
            changes += int(folded != unsigned)
            runs += 1
    bind(log, "pinned phase effects", changes, 115, 0)
    bind(log, "both orientations", runs, 128, 64)
    return runs, changes


def autocorrelation(log):
    # Numerators over 13. The projection uses every monomial involving i.
    weights = (1, -2, 7, -5, 0, 6, -3, 4)
    values = [sum(phase(t & j)*w for j, w in enumerate(weights)) for t in range(8)]
    energy = []
    for i in (1, 2, 4):
        e = sum(w*w for j, w in enumerate(weights) if i & j)
        energy.append(F(e, 169))
        g = [(values[t]-values[t ^ i])//2 for t in range(8)]
        for a, b in product(range(8), repeat=2):
            lifted = b ^ (a & i)
            value = avg(g[t ^ b]*g[t ^ lifted] for t in range(8))
            check(("tag correlation", a, b, i), value, e*phase(a & i))
    bind(log, "tag autocorrelation", energy, [F(j, 169) for j in (81, 99, 61)],
         [F(j, 169) for j in (8, 19, 13)])
    # Removing terms meeting even one insignificant coordinate.
    kept = [w if j & 4 == 0 else 0 for j, w in enumerate(weights)]
    alt = fwht(kept)
    drop = avg((x-y)**2 for x, y in zip(values, alt, strict=True))
    bind(log, "discarded energy", drop, 61, 36)
    shift = F(1, 2)
    raw = (F(-1), -shift, F(-1, 4), F(0), F(1, 4))
    changed = [i for i, x in enumerate(raw) if sgn(x) != sgn(x+shift)]
    bind(log, "one sided gap", changed, [1, 2], [0, 1, 2, 3])
    return tuple(energy)


def tails(log):
    # Frozen positive bit of mass 1/4, then an unbiased bit. Flip rate 1/3.
    joint = {(x, y): F(int(x == y == 1), 4) + F(1+int(x == y), 8)
             for x, y in product((-1, 1), repeat=2)}
    bias = F(1, 4)
    check("pair normalization", sum(joint.values()), 1)
    corr = sum(p*(x-bias)*(y-bias) for (x, y), p in joint.items())/(1-bias**2)
    bind(log, "freeze correlation", corr, F(7, 15), F(1, 3))
    legal = tuple(product((-1, 1), repeat=3))
    mu = {x: prod(F(4+v, 8) for v in x) for x in legal}
    def raw(x):
        a, b, c = x
        return a*b + c - a - 1
    def fun(x):
        return sgn(raw(x))
    freq = []
    for mask in cube(3):
        inner = sum(mu[x]*fun(x)*prod(v-bias for v, i in zip(x, mask, strict=True) if i)
                    for x in legal)
        freq.append(inner**2/(1-bias**2)**sum(mask))
    check("biased Parseval", sum(freq), 1)
    change = sum(prod(joint[a, b] for a, b in zip(x, y, strict=True))
                 for x, y in product(legal, repeat=2) if fun(x) != fun(y))
    check("noise diagonal", sum(v*(1-corr**sum(s)) for s, v in
                                zip(cube(3), freq, strict=True)), 2*change)
    bind(log, "biased ties", sum(mu[x] for x in legal if fun(x) == 1),
         F(17, 32), sum(mu[x] for x in legal if raw(x) > 0))
    bind(log, "disagreement", change, F(41, 128), 2*change)
    errors = []
    for l, r in ((1, 5), (2, 6), (1, 6), (2, 5)):
        def oscillate(t):
            return (-1)**r * prod(2*t-2*i-1 for i in range(l, r))
        wrong = []
        for t in range(9):
            ref = (-1)**min(r, max(l, t))
            check(("phase", l, r, t), sgn(oscillate(t)), ref)
            check("odd score", oscillate(t) % 2, 1)
            if ref != (-1)**t:
                wrong.append(t)
        errors.append(sum(comb(8, t) for t in wrong))
    bind(log, "central oscillations", errors, [30, 16, 9, 37], [1, 2, 1, 2])
    return change, tuple(errors)


def audit():
    log = {}
    info = tuple(f(log) for f in (thinning, digits, learned_tree, fourier, selector, pinning, autocorrelation, tails))
    return log, info


def data_checks():
    log, _ = audit()
    good = {k: val for k, (val, _, _) in log.items()}
    checks = {k: (lambda item, key=k, ref=ref: item[key] == ref)
              for k, (_, ref, _) in log.items()}
    mutations = {k: (k, {**good, k: damage}) for k, (_, _, damage) in log.items()}
    return good, checks, mutations


def negative_controls(log):
    # Run all first-failure checks in ordinary standalone mode, too.
    good, tests, edits = data_checks()
    check("bound names", tuple(good), tuple(log))
    check("all originals", [k for k, test in tests.items() if not test(good)], [])
    failures = []
    for key, (want, item) in edits.items():
        misses = [k for k, test in tests.items() if not test(item)]
        check(("one change", key), misses, [want])
        failures.extend(misses)
    check("complete targeted replay", failures, list(log))
    return len(failures)


if __name__ == "__main__":
    facts, results = audit()
    for label, numbers in zip(("thinning/trims", "Lucas/pair", "trees", "tensor", "selector",
                               "pinning", "tag energy", "noise/windows"), results, strict=True):
        print(label, *numbers)
    print("rejected", negative_controls(facts), "targeted changes")
