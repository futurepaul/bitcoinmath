"""Exact finite tests for the six sections. All large-parameter proofs are analytic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def require(ok, name):
    if not ok:
        raise ValueError(name)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def outer(a, b):
    return tuple(x*y for x in a for y in b)


def minus(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


def scale(c, x):
    return tuple(c*y for y in x)


def parity(mask):
    return (-1)**mask.bit_count()


def subsets(row):
    for n in range(len(row)+1):
        yield from combinations(row, n)


def heat():
    # All low Fourier components of six two-bit blocks, degree through two.
    blocks = [3 << (2*i) for i in range(6)]
    unions = [sum(b for j, b in enumerate(blocks) if a >> j & 1)
              for a in range(64)]
    sizes = Counter()
    for invariant in range(4096):
        ball = [a for a, u in enumerate(unions) if (invariant ^ u).bit_count() <= 2]
        sizes[len(ball)] += 1
        matrix = [[Q(6*(a == b)-2*((a ^ b).bit_count() == 1)) for b in ball]
                  for a in ball]
        while matrix:
            pivot, *v = matrix[0]
            require(pivot > 0, "compression pivot")
            matrix = [[x-y*z/pivot for x, z in zip(row[1:], v, strict=True)]
                      for row, y in zip(matrix[1:], v, strict=True)]
    require(sum(k*n for k, n in sizes.items()) == 64*(1+12+66), "Fourier count")
    # Direct noise convolution and simultaneous sign diagonalization.
    weights = [9**(2-z.bit_count()) for z in range(4)]
    damp = sum(w*parity(z) for z, w in enumerate(weights))/Q(sum(weights))
    spectrum = Counter()
    for eig in range(64):
        vec = [parity(a & eig) for a in range(64)]
        signs = [parity(37 & (1 << i)) for i in range(6)]
        val = 1-2*damp*Q(6-2*(eig ^ 37).bit_count(), 6)
        for a in range(64):
            applied = vec[a]-damp*dot(signs, [vec[a ^ (1 << j)] for j in range(6)])/3
            require(applied == val*vec[a], "eigencharacter")
        spectrum[val] += 1
    return dict(sorted(sizes.items())), tuple(sorted(spectrum.items()))


def tensors():
    n = 5
    rows = [tuple(int(i in s) for i in range(n))
            for s in combinations(range(n), 3)]
    basis = []
    for x in rows:
        a = outer(x, x)
        for u in basis:
            a = minus(a, scale(Q(dot(a, u), dot(u, u)), u))
        if any(a):
            basis.append(a)
    def projected_norm2(a):
        return sum(Q(dot(a, u)**2, dot(u, u)) for u in basis)
    lev = tuple(projected_norm2(tuple(int(i == j) for j in range(n*n)))
                for i in range(n*n))
    require(sum(lev) == len(basis), "leverage trace")
    require(all(projected_norm2(outer(x, x)) == 9 for x in rows), "projection")
    mask = tuple(int(w < Q(2, 5)) for w in lev)
    require(0 < sum(mask) < n*n, "nontrivial light mask")
    x = rows[0]
    samples = [tuple(Q(3*pair.count(i), 2) for i in range(n))
               for pair in product(range(3), repeat=2)]
    residuals = [minus(x, y) for y in samples]
    covariance = tuple(sum(outer(a, a)[i] for a in residuals)/len(samples)
                       for i in range(n*n))
    exact = tuple(Q(3*x[i]*(i == j)-x[i]*x[j], 2)
                  for i, j in product(range(n), repeat=2))
    require(covariance == exact, "sample covariance")
    total = 0
    z = rows[-1]
    shared = tuple(3*x[i]*z[i] for i in range(n))
    b = tuple((1-x[i])*z[i] for i in range(n))
    u = minus(z, shared)
    def light(a, c):
        return tuple(m*t for m, t in zip(mask, outer(a, c), strict=True))
    pairing = dot(light(u, u), outer(x, x))
    require(pairing == sum(light(u, u))-2*sum(light(b, u))+sum(light(b, b)),
            "missing pair expansion")
    for a, c in product(residuals, repeat=2):
        total += projected_norm2(light(a, c))
    mean = total/len(samples)**2
    require(mean <= Q(2, 5)*Q(81, 4), "two independent samples")
    return len(basis), tuple(sorted(Counter(lev).items())), mean, pairing


def slice_test():
    m, C = 5, 12
    def f(w):
        return 1+C*(w-2)*(w-3)
    def noise(x):
        return sum(Q(1, 10)**u.bit_count()*Q(9, 10)**(m-u.bit_count())
                   *f((x ^ u).bit_count()) for u in range(1 << m))
    vals = [noise((1 << j)-1) for j in range(m+1)]
    for j, y in enumerate(vals):
        require(y == f(j)+C*(1-Q(4, 5)**2)*(Q(m, 4)-(j-Q(m, 2))**2), "heat law")
    return (9*vals[2]-vals[1])/8


def newton():
    # delta=1. Include the singular directions and every orthant.
    exps = ((4, 2, 0), (2, 4, 0), (0, 0, 6), (2, 2, 2))
    faces = set()
    for u in product(range(-3, 4), repeat=3):
        scores = [dot(u, a) for a in exps]
        faces.add(tuple(i for i, w in enumerate(scores) if w == max(scores)))
    zeros = 0
    ratios = []
    for a, b, c in product(range(-3, 4), repeat=3):
        vals = a**4*b**2, a**2*b**4, c**6, a**2*b**2*c**2
        F = sum(vals[:3])-2*vals[3]
        require((F == 0) == (c == 0 and a*b == 0), "singular planes")
        if F:
            ratios.append(Q(F, sum(vals)))
        else:
            zeros += 1
    return sorted(faces), zeros, min(ratios)


def increments():
    # Laurent coefficients verify the paired and odd divisors identically.
    def poly(angles):
        ans = Counter()
        for ids in subsets(range(len(angles))):
            ans[sum(angles[i] for i in ids)] += (-1)**(len(angles)-len(ids))
        return {i: c for i, c in ans.items() if c}
    pair = poly((1, -1))
    triple = poly((1, 1, -2))
    # Sum of the equal-scale terms versus the residue product on a finite window.
    totals = []
    for H in range(1, 8):
        f = lambda j: Q(1, 2**abs(j))
        window = range(-8, 9)
        mixed = sum(sum(f(j) for j in window if j % H == i)**3 for i in range(H))
        diag = sum(f(j)**3 for j in window)
        tail = sum(f(j) for j in window if 2*abs(j) >= H)
        require(0 <= mixed-diag <= 3*tail*sum(map(f, window))**2, "tail charge")
        totals.append(mixed-diag)
    return pair, triple, totals[-1]


def simplex():
    # Walsh inversion and uncovered-variable cancellation for a test polynomial.
    # At p=0, 1, 2 test an explicit Walsh polynomial.
    basis = list(product((-1, 1), repeat=2))
    def char(a, s):
        return s[0]**a[0]*s[1]**a[1]
    masks = list(product(range(2), repeat=2))
    out = []
    for p in range(3):
        values = {s: 3+p*s[0]+(2-p)*s[1] for s in basis}
        coeff = [Q(sum(v*char(a, s) for s, v in values.items()), 4) for a in masks]
        for s in basis:
            require(dot(coeff, [char(a, s) for a in masks]) == values[s], "Walsh inversion")
        out.append(tuple(coeff))
    return tuple(out)


def geometry():
    # Compare exact weak sign patterns with a common infinitesimal displacement.
    tests = [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (1, 1, 1), (2, -1, 0)]
    words = set()
    for x, y in product(range(-8, 9), repeat=2):
        values = [a*x+b*y-c for a, b, c in tests]
        word = tuple(v >= 0 for v in values)
        require(word == tuple(2*v+1 > 0 for v in values), "weak test shift")
        words.add(word)
    require(len(words) <= sum(comb(len(tests), i) for i in range(4)), "region count")
    return len(words), sum(w[0] and w[1] for w in words)


def cores():
    # K4 with a single charge. Exhaust all partial assignments of size at most two.
    edges = list(combinations(range(4), 2))
    def check(row, defect):
        return all(sum(row[j] for j, e in enumerate(edges) if i in e) % 2
                   == ((i == 0) ^ (i == defect)) for i in range(4))
    rows = list(product(range(2), repeat=len(edges)))
    require(not any(check(row, None) for row in rows), "contradiction")
    sols = [[row for row in rows if check(row, i)] for i in range(4)]
    count = 0
    for c in subsets(range(6)):
        if len(c) > 2:
            continue
        for vals in product(range(2), repeat=len(c)):
            for i in range(4):
                require(any(tuple(row[j] for j in c) == vals for row in sols[i]),
                        "moving defect")
                count += 1
    return tuple(map(len, sols)), count


def sampling():
    # Two free positions. Exact second moment by pairs and by full labels/colors.
    rows = list(product(range(3), repeat=2))
    def prescription(row):
        return (row[1] % 2, row[0] % 2)
    def agrees(row, coloring):
        return all(coloring[3*j+x] == bit for j, (x, bit) in
                   enumerate(zip(row, prescription(row), strict=True)))
    hist = Counter(sum(agrees(row, z) for row in rows)
                   for z in product(range(4), repeat=6))
    moment = sum(count*Q(n*16, 9)**2 for n, count in hist.items())/4**6
    direct = 0
    for x, y in product(rows, repeat=2):
        overlap = [j for j in range(2) if x[j] == y[j]]
        if all(prescription(x)[j] == prescription(y)[j] for j in overlap):
            direct += 4**len(overlap)
    require(moment == Q(direct, 81), "incompatible overlaps")
    require(moment <= (1+Q(4, 3))**2, "subset expansion")
    return moment, hist[0]


def sweep():
    R = 2
    rows = sorted(product(range(4), repeat=3),
                  key=lambda x: (sum(x) % 3, x[0], -x[1], x[2]))
    seen = Counter()
    selected = []
    records = []
    for x in rows:
        pieces = list(subsets(tuple(enumerate(x))))
        full = [s for s in pieces if seen[s] == R**(3-len(s))]
        if full:
            core = max(full, key=len)
            w = [z for z in selected if all(z[j] == val for j, val in core)]
            require(len(w) == R**(3-len(core)), "cap witnesses")
            require(all(rows.index(z) < rows.index(x) for z in w), "prefix witnesses")
            records.append(len(core))
        else:
            selected.append(x)
            seen.update(pieces)
    for j in range(4):
        require(sum(n for c, n in seen.items() if len(c) == j) == len(selected)*comb(3, j),
                "core incidence")
    return len(selected), tuple(sorted(Counter(records).items()))


def opposite():
    # Four pairwise uniform scores on a five by five field grid.
    rows = [tuple((x+i*y) % 5 for i in range(4))
            for x, y in product(range(5), repeat=2)]
    for i, j in combinations(range(4), 2):
        require(len({(r[i], r[j]) for r in rows}) == 25, "pair uniformity")
    # Exhaust all lists in the first three coordinates.
    best = 0
    feasible = 0
    for a, b, c in product(range(32), repeat=3):
        lists = (a, b, c)
        hits = [sum((word >> z) & 1 for word, z in zip(lists, r[:3], strict=True))
                for r in rows]
        sizes = tuple(map(int.bit_count, lists))
        total = sum(sizes)
        expected = 5*total+2*sum(x*y for x, y in combinations(sizes, 2))
        require(dot(hits, hits) == expected, "residue second moment")
        if sum(bool(x) for x in hits) <= 12:
            feasible += 1
            require(2*sum(hits)**2 <= 25*expected, "half deletion")
            best = max(best, total)
    return feasible, best


def observations():
    return (heat(), tensors(), slice_test(), newton(), increments(), simplex(),
            geometry(), cores(), sampling(), sweep(), opposite())


def data_checks():
    blocks, projection, center, faces, inc, signs, planes, defects, mass, caps, lists = observations()
    witness = dict(component=blocks[0], energy=blocks[1], rank=projection[0],
                   leverage=projection[1], variance=projection[2], pairing=projection[3],
                   center=center, faces=faces[0], zeros=faces[1], domination=faces[2],
                   paired=inc[0], triple=inc[1], residue=inc[2], signs=signs,
                   regions=planes, solutions=defects[0], extensions=defects[1],
                   overlap=mass[0], missing=mass[1], sweep=caps, lists=lists)
    def spectrum(w):
        eig = w["energy"]
        return all(v == 1-2*Q(16, 25)*(1-Q(j, 3)) and mult == comb(6, j)
                   for j, (v, mult) in enumerate(eig)) and len(eig) == 7
    def exposed(w):
        return set(w["faces"]) == {s for s in subsets((0, 1, 2)) if 0 < len(s) < 3} | {
            (0, 1, 2, 3)}
    def inverse(w):
        for i, coeff in enumerate(w["signs"]):
            for a, b in product((-1, 1), repeat=2):
                if dot(coeff, (1, b, a, a*b)) != 3+i*a+(2-i)*b:
                    return False
        return len(w["signs"]) == 3
    obligations = {
        "component": lambda w: w["component"] == {0: 2688, 2: 384, 4: 960, 7: 64},
        "energy": spectrum,
        "rank": lambda w: w["rank"] == comb(5, 2),
        "leverage": lambda w: w["leverage"] == ((Q(7, 22), 5), (Q(37, 88), 20)),
        "variance": lambda w: w["variance"] == Q(45, 44),
        "pairing": lambda w: w["pairing"] == 4,
        "center": lambda w: w["center"] == 1-3+15*(1-Q(16, 25)),
        "faces": exposed,
        "zeros": lambda w: w["zeros"] == 2*7-1,
        "domination": lambda w: w["domination"] == Q(1, 4),
        "paired": lambda w: w["paired"] == {-1: -1, 0: 2, 1: -1},
        "triple": lambda w: w["triple"] == {-2: 1, -1: -2, 1: 2, 2: -1},
        "residue": lambda w: w["residue"] == Q(209781, 2097152),
        "signs": inverse,
        "regions": lambda w: w["regions"] == (11, 3),
        "solutions": lambda w: w["solutions"] == (2**(6-4+1),)*4,
        "extensions": lambda w: w["extensions"] == 4*(1+6*2+15*4),
        "overlap": lambda w: w["overlap"] == Q(76, 27),
        "missing": lambda w: w["missing"] == 2366,
        "sweep": lambda w: w["sweep"] == (8, ((0, 32), (1, 20), (2, 4))),
        "lists": lambda w: w["lists"] == (221, 3),
    }
    damages = dict(component={0: 2688, 2: 384, 4: 959, 7: 65},
                   energy=((Q(7, 25), 1),)+blocks[1][1:], rank=9,
                   leverage=((Q(1, 2), 5), (Q(3, 8), 20)), variance=Q(45, 43),
                   pairing=0, center=-2, faces=faces[0]+[(3,)], zeros=14,
                   domination=Q(1, 3), paired={0: 2, 1: 1, -1: 1},
                   triple={k: -v for k, v in inc[1].items()}, residue=0,
                   signs=((3, 2, 1, 0),)+signs[1:], regions=(11, 0),
                   solutions=(7, 8, 8, 8), extensions=288, overlap=Q(25, 9),
                   missing=2365, sweep=(8, ((0, 32), (1, 21), (2, 3))), lists=(221, 4))
    mutations = {"damage_"+k: (k, dict(witness, **{k: value}))
                 for k, value in damages.items()}
    return witness, obligations, mutations


def main():
    w, checks, controls = data_checks()
    require(set(w) == set(checks), "coverage")
    for key, test in checks.items():
        require(test(w) is True, key)
        print(key, w[key])
    for name, (target, candidate) in controls.items():
        first = next((k for k, test in checks.items() if not test(candidate)), None)
        require(first == target, name)
    print("passed", len(w), len(controls))


if __name__ == "__main__":
    main()
