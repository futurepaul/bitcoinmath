"""Exact finite checks for Seam 68F. Only standard library dependencies."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def require(ok, what):
    if not ok:
        raise RuntimeError(what)


def equal(left, right, what):
    if not left == right:
        raise RuntimeError(f"{what} got {left}, expected {right}")


def value(row, v, gamma):
    a, b, c = row
    return a*v + b*gamma - c


def optimum(rows):
    limits = rows + ((-1, 0, 0), (0, -1, 0), (1, 0, 1), (0, 1, 1))
    points = set()
    for (a, b, c), (d, e, f) in combinations(limits, 2):
        det = a*e - b*d
        if det:
            z = F(c*e - b*f, det), F(a*f - c*d, det)
            if all(value(row, *z) <= 0 for row in limits):
                points.add(z)
    return max(points)


def prices(w):
    rows = ((2, -1, 1), (3, 0, 2), (5, 2, 4), (4, 4, 4))
    w["old"] = optimum(rows)
    w["two"] = optimum((rows[0], (F(8, 3), 0, 2), (F(9, 2), 2, 4), rows[3]))
    scaled = (rows[0],) + tuple((F(8*a, 9), b, c) for a, b, c in rows[1:])
    w["tripod"] = optimum(scaled)
    w["slack"] = tuple(value(row, *w["tripod"]) for row in scaled)
    w["tax"] = 4*(3*w["tripod"][0] - 2)
    for j, dual in enumerate(((4, 0, 0, 1), (2, 0, 1, 0), (0, 1, 0, 0))):
        w[f"dual{j}"] = tuple(sum(x*y for x, y in zip(col, dual, strict=True))
                              for col in zip(*rows, strict=True))
    # Clear denominators independently for the new five costs.
    count = 0
    for tick in range(53):
        delta = F(tick, 156)
        v = (3-delta)/4
        g = 2*v-1
        equal(optimum(((2, -1, 1), (1, 0, 1-delta), (2, 1, 2-delta),
                       (2, 1, 2), (6, 1, 5), (4, 0, 3))), (v, g), "new optimum")
        for x in (0, g/2, g):
            charges = ((v+delta-1)/2, v+(g+delta)/2-1, v+(g-x)/2-1,
                       3*v+(g-1)/2-2, 4*v-3)
            equal(charges, ((3*delta-1)/8, 0, -(delta+x)/2, -delta, -delta), "costs")
            if tick == 36 and x == 0:
                w["gain"] = v, g, delta
                for tag, charge in zip(("single", "release", "terminal", "odd", "four"), charges, strict=True):
                    w[tag] = charge
            count += 1
    equal(count, 159, "cutoff grid")
    counts = set()
    for u, r, t, j, b in product(range(4), repeat=5):
        a = u+2*(r+t)+3*j+4*b
        if not a:
            continue
        likelihood = r+t+F(u+r, 2)
        discount = F(u, 2)+r+t+3*j+4*b
        equal(2*(a-likelihood), u+r+2*t+6*j+8*b, "tilt slack")
        equal(2*discount-a, 3*j+4*b, "s discount")
        counts.add((u, r, t, j, b))
    equal(len(counts), 1023, "partitions")
    w["tilt"] = max(F(u+3*r+2*t, 2*(u+2*r+2*t+3*j+4*b)) for u,r,t,j,b in counts)
    w["saving"] = min(F(u+2*r+2*t+6*j+8*b, 2*(u+2*r+2*t+3*j+4*b)) for u,r,t,j,b in counts)


def geometry(w):
    w["triangle"] = F(sum((3, 4, 5)), 2)
    # Compare copying onto the segment and outside it with the same law.
    w["copy"] = tuple(F(a+b-5, 2) for a,b in ((2,3),(3,4),(5,6)))
    w["tripod_ratio"] = 6/F(8, 3)
    # Squared distances for three unit arms and the center.
    def d2(i, j):
        if i == j:
            return 0
        return 1 if 3 in (i, j) else 4
    gaps = [d2(a,b)+d2(b,c)+d2(c,d)+d2(d,a)-d2(a,c)-d2(b,d)
            for a,b,c,d in permutations(range(4))]
    w["quad"] = min(gaps), max(gaps)
    ranks = []
    for size in (2, 4, 8):
        # Rows of first flattening as binary integers.
        diagonal = [sum(1 << (size*y+z) for y,z in product(range(size), repeat=2)
                        if x == y == z) for x in range(size)]
        equal([v.bit_count() for v in diagonal], [1]*size, "diagonal supports")
        equal(sum(diagonal).bit_count(), size, "disjoint pivots")
        ranks.append(len(set(diagonal)))
        equal(F(sum(v.bit_count() for v in diagonal), size**3), F(1, size**2), "unsigned")
        for rate in (F(8, 3), F(3)):
            equal((rate*(size.bit_length()-1))/rate, size.bit_length()-1, "price units")
    w["ranks"] = tuple(ranks)
    # The mixing tensor includes the odd sign, even for a repeated word.
    g = (1, -1, -1, 1)
    volume = len(g)**3
    w["odd_loss"] = F(sum(a**3 * a for a in g), volume)
    w["erased"] = F(sum(g), volume)
    # Independent sign second moment on every two-slot test, including exclusions.
    n = 0
    for mask in range(256):
        vector = [((mask >> (2*i+j)) & 1) - ((mask >> (4+2*i+j)) & 1)
                  for i,j in product(range(2), repeat=2)]
        bits = tuple(map(int, f"{mask:08b}"[::-1]))
        equal(vector, [a-b for a,b in zip(bits[:4],bits[4:],strict=True)], "signed differences")
        energies = []
        for signs in product((-1, 1), repeat=4):
            energies.append(sum(vector[2*i+j]*signs[i]*signs[2+j] for i,j in
                                product(range(2), repeat=2))**2)
        equal(sum(energies), 16*sum(x*x for x in vector), "decoupled signs")
        n += 1
    equal(n, 256, "all sign fixtures")
    # The balanced parity tree has n^2 leaves. Its true top coefficient is nonzero.
    w["parity"] = tuple(sum((-1)**x.bit_count() * (x.bit_count() % 2)
                            for x in range(1 << n)) for n in (2, 4, 8))


def trim(w):
    # First trim the heavy slot by its complete marginal, then the other
    # conditional on each retained POSITION. Measures are in units of 1/D.
    D, s = 256, 2
    u = (s, s, (D-2)*s)
    samples = tuple(product(range(2), repeat=2))
    stats = [0, 0, 0, 0]
    for high, low in product(samples, repeat=2):
        high_law, low_law = (tuple(u[i]+D*pool.count(i) for i in range(3)) for pool in (high, low))
        for mask in range(512):
            c = [[(mask >> (3*i+j)) & 1 for j in range(3)] for i in range(3)]
            def dot(v, a):
                return sum(x*y for x,y in zip(v, a, strict=True))
            def tags(v, pool, limit):
                m = dot(v, u)
                picked = [z for z in pool if D*limit*v[z] > m]
                rest = m+D*sum(v[z] for z in pool if D*limit*v[z] <= m)
                require(rest <= 5*m, "regular samples")
                require(len(picked) <= 6*limit, "tag count")
                return picked, rest
            b = [dot(row, low_law) for row in c]
            total = dot(b, high_law)
            first, outside = tags(b, high, 2)
            box = []
            for i in first:
                second, mass = tags(c[i], low, 1)
                outside += D*mass
                box.extend((i, j) for j in second)
            inside = D**2*sum(c[i][j] for i,j in box)
            equal(inside+outside, total, "ordered trimming identity")
            terms = [(i,j) for i,j in product(range(3), repeat=2) if c[i][j]]
            release = sum(u[i]*low_law[j]+high_law[i]*u[j] for i,j in terms)
            equal(release, dot(b, u)+dot([dot(row,u) for row in c], high_law), "complete releases")
            require(outside <= 6*release, "domination after deleting prefix")
            require(inside <= 72*D**2, "terminal bound")
            stats[0] += 1
            stats[1] += int(total > 6*release)
            stats[2] += int(len(box) != len(set(box)))
            stats[3] += int(bool(first) and len({tuple(tags(c[i], low, 1)[0]) for i in first}) > 1)
            if mask == 1 and high == low == (0,0):
                w["mass"], w["full"], w["inside"] = total, release, inside
    w["trim"] = tuple(stats)


def placements(w):
    # All ordered split trees and path terminals, through seven slots.
    # Sum the dyadic coefficients by squared length of a cluster boundary.
    def trees(lo, hi):
        here = (lo,hi)
        if hi-lo == 1:
            yield (here,)
        for mid in range(lo+1, hi):
            for lt,rt in product(trees(lo,mid), trees(mid,hi)):
                yield (here,)+lt+rt
    counts = []
    exceptional = 0
    for d in range(2,8):
        shapes = set(trees(0,d))
        counts.append(len(shapes))
        for nodes in shapes:
            equal(len(nodes), 2*d-1, "split tree")
            by_boundary = [0,0,0]
            for power in range(d.bit_length()-1):
                k = 1 << power
                left = right = 0
                clusters = []
                while right != d:
                    right = max(b for a,b in nodes if a == right and b-a <= k)
                    if right-left >= k or right == d:
                        clusters.append((left,right))
                        left = right
                require(2*k*len(clusters) >= d, "clusters")
                for a,b in clusters:
                    size = int(a != 0)+int(b != d)
                    equal(size, sum((a <= i < b) != (a <= i+1 < b)
                                    for i in range(d-1)), "path boundary")
                    by_boundary[size] += F(k,d)
                for a,b in nodes:
                    hits = sum(u < b and a < v for u,v in clusters)
                    if b-a <= k:
                        equal(hits, 1, "common translation")
                    require(k*hits <= 2*k+b-a, "intersection bound")
                    exceptional += int(hits > 1)
            equal(by_boundary[0], 0, "proper clusters")
            require(2*sum(by_boundary) >= d.bit_length()-1, "shortening lower bound")
            if d == 4:
                equal(by_boundary, [0,F(3,2),F(1,2)], "exact radical coefficients")
    w["trees"] = tuple(counts), exceptional


def information(w):
    # Every nonzero raw difference has half the masks as witnesses.
    count = 0
    for width in (1,2,4,8):
        for x in range(1, 1 << width):
            hits = 0
            for mask in range(1 << width):
                active = mask & x
                if active.bit_count() % 2:
                    hits += 1
                    lo, hi = 0, width
                    while hi-lo != 1:
                        mid = (lo+hi)//2
                        left = ((active >> lo) & ((1 << (mid-lo))-1)).bit_count()
                        if left % 2:
                            hi = mid
                        else:
                            lo = mid
                    equal((active >> lo) & 1, 1, "certified bit")
            equal(hits*2, 1 << width, "fair parity")
            count += 1
    w["differences"] = count
    # A fixed mask tape with fallback sends the full word at the budget.
    w["fallback"] = sum(F(2, 2**j) for j in range(4)) + F(8, 16)
    w["vic"] = sum(1-a*b*(a*b) for a,b in product((-1,1), repeat=2))


def gates(w):
    def and_bit(v):
        return (v >> 1) & v
    # Nonzero normals in the two-dimensional image. Constants are allowed.
    hist = []
    for count in (2,3):
        covered = []
        for pts in product(range(4), repeat=count):
            good = any(len({(p & a).bit_count() % 2 for p in pts}) == 1 for a in (1,2,3))
            equal(good, len(set(pts)) <= 2, "line test")
            if not good:
                fourth = pts[0] ^ pts[1] ^ pts[2]
                equal(set(pts+(fourth,)), set(range(4)), "fourth point")
                equal(sum(and_bit(x) for x in pts+(fourth,)) % 2, 1, "quadratic on hull")
            covered.append(good)
        hist.append((sum(covered), len(covered)))
    w["cover"] = tuple(hist)
    # Boolean evaluation of x*x*y and coefficient of x*y disagree.
    monomial = (0,0,1)
    degree = tuple(monomial.count(i) for i in range(2))
    w["formal"] = (sum(prod(v[j] for j in monomial) for v in product(range(2), repeat=2)),
                   int(degree == (1,1)), degree, prod((2,3)[j] for j in monomial))
    # Every binary gate at a free unary skeleton node, modulo complements.
    def columns(n):
        return [sum(((x >> i) & 1) << x for x in range(1 << n)) for i in range(n)]
    def build(cols, mask, gate):
        if len(cols) == 1:
            return {0, mask, cols[0], mask ^ cols[0]}
        cut = len(cols)//2
        left = build(cols[:cut], mask, gate)
        right = build(cols[cut:], mask, gate)
        out = {0, mask}
        for x, y in product(left, right):
            cells = ((mask ^ x) & (mask ^ y), (mask ^ x) & y, x & (mask ^ y), x & y)
            value = sum(z for i,z in enumerate(cells) if (gate >> i) & 1)
            out.update((value, mask ^ value))
        return out
    sizes = []
    for n in range(1,6):
        cols = columns(n)
        mask = (1 << (1 << n))-1
        yields = [len(build(cols, mask, gate)) for gate in range(16)]
        equal(max(yields), (5**n+3)//2, "fixed skeleton maximum")
        equal(yields[8], max(yields), "AND attainment")
        sizes.append(yields[8])
    w["skeleton"] = tuple(sizes)
    # Four labelled records, two bits each. Check independent destinations and rank.
    perms = tuple(permutations(range(4)))
    destinations = [[p[i] for p in perms] for i in range(4)]
    w["destinations"] = tuple(tuple(row.count(j) for j in range(4)) for row in destinations)
    for p in perms:
        images = {sum(((y >> (2*p[i])) & 3) << (2*i) for i in range(4)) for y in range(256)}
        equal(len(images), 256, "tag flattening")
    w["router"] = len(perms), len(images), len({x & 1 for x in range(256)})


def kernel(w):
    # An adaptive two-query positive example. A column has full kernel iff zero.
    def g(x):
        return ((x >> 2) ^ ((x >> 1) & x)) & 1
    def hit(d, pin):
        return tuple(v for v in range(2) if v*(d ^ pin) == 0) == (0,1)
    cells = [[0]*16 for _ in range(4)]
    for x,y,z,t in product(range(16), repeat=4):
        first = hit(x ^ y, 1)
        second = hit(z ^ t, 2 if first else 3)
        equal((first,second), (x ^ y == 1, z ^ t == 3-int(x ^ y == 1)), "declared kernels")
        name = sum(g(r) << i for i,r in enumerate((x,y,z,t)))
        cells[2*first+second][name] += 1
    w["law"] = tuple(row[0] for row in cells)
    for row in cells:
        equal(len(set(row)), 1, "conditional name uniform")
    for predicate in range(16):
        counts = [sum(row[i] for j,row in enumerate(cells) if (predicate >> j) & 1)
                  for i in range(16)]
        equal(16*max(counts), sum(counts), "uncapped transcript predicate")
    # Adversarial observation [I|X]. Nonzero chart vector is (X,1).
    distinct = set()
    names = [0]*16
    for x in range(1 << 16):
        chart = x + (1 << 16)
        equal((chart % (1 << 16)) ^ (x*(chart >> 16)), 0, "matrix image")
        recovered = chart % (1 << 16)
        equal(recovered, x, "kernel inversion")
        distinct.add(chart)
        names[sum(g((x >> (4*i)) % 16) << i for i in range(4))] += 1
    w["chart"] = len(distinct), min(names), max(names)
    w["tail"] = tuple(int(ell <= 1) for ell in range(5))
    # A masked XOR cut. Only the root can fail under actual singleton relations.
    failures = []
    for flip in range(16):
        err = [0,0,0]
        for i, n in enumerate(names):
            mask = g(i)
            bit = (i ^ (i >> 1)) & 1
            child = ((bit ^ mask, bit ^ mask ^ int(flip == i)), (mask, mask))
            rel = [{pair} for pair in child]
            for j in range(2):
                err[j] += n*int(child[j] not in rel[j])
            err[2] += n*int(any((a ^ c) != (b ^ d) for (a,b),(c,d) in product(*rel)))
        failures.append(tuple(err))
    equal(set(failures), {(0,0,4096)}, "actual pair by name")
    w["wire"] = F(sum(failures[0]), sum(names))
    w["gap"] = 32*3*w["wire"]**2
    # Three exact groups, including overlap and a missed point on the envelope.
    rows = ((1,1,1,1), (1,2,1,0), (3,3,0,0))
    rates = []
    for row in rows:
        mu = F(sum(row), len(row))
        nu = sum((1-y/mu)**2 for y in row)/len(row)
        miss = F(row.count(0), len(row))
        require(miss <= nu, "variance envelope")
        rates.append((miss, nu))
    w["dense"] = tuple(rates)
    # Coupled two-row replica moment by signs and by ordered table pairs.
    family = list(combinations(range(4), 2))
    for pin in range(1,4):
        for label in product((0,1), repeat=2):
            def match(y, tab):
                return int(((y in tab), ((y ^ pin) in tab)) == label)
            lhs = sum(F(4*sum(match(y, t) for t in family), len(family))**2
                      for y in range(4))/4
            rhs = F(4*sum(match(y, a)*match(y, b)
                          for y,a,b in product(range(4), family, family)), len(family)**2)
            equal(lhs, rhs, "replica expansion")
            equal(lhs, F(4 if label[0] == label[1] else 16, 9), "bundle count")
    w["replica"] = lhs
    # For y -> (y,y+1,y+2), supports meeting a fixed support give dependencies.
    edges = [{y ^ d for d in (0,1,2)} for y in range(16)]
    w["neighbors"] = max(sum(bool(e & f) for f in edges) for e in edges)
    w["collision"] = F(sum(1 for i,j in product(range(8), repeat=2) if i == j), 8**2)


def data_checks():
    w = {}
    for experiment in (prices, geometry, trim, placements, information, gates, kernel):
        experiment(w)
    # A different derivation or exact reference count for each witness.
    checks = {
        "old": lambda z: z == (F(2,3), F(1,3)),
        "two": lambda z: z == (F(2,3), F(1,3)),
        "dual0": lambda z: z == (12,0,8),
        "dual1": lambda z: z == (9,0,6),
        "dual2": lambda z: z == (3,0,2),
        "tripod": lambda z: z == (F(9,13), F(5,13)),
        "slack": lambda z: tuple(13*x for x in z) == (0,-2,-2,0),
        "tax": lambda z: 13*z == 4,
        "triangle": lambda z: 2*z == 12,
        "copy": lambda z: z == (0,1,3),
        "tripod_ratio": lambda z: z*8 == 18,
        "quad": lambda z: z == (5,5),
        "ranks": lambda z: z == (2,4,8),
        "odd_loss": lambda z: 16*z == 1,
        "erased": lambda z: z == 0,
        "parity": lambda z: z == (-2,-8,-128),
        "gain": lambda z: tuple(13*x for x in z) == (9,5,3),
        "single": lambda z: 26*z == -1,
        "release": lambda z: z == 0,
        "terminal": lambda z: 26*z == -3,
        "odd": lambda z: 13*z == -3,
        "four": lambda z: 13*z == -3,
        "tilt": lambda z: 4*z == 3,
        "saving": lambda z: 2*z == 1,
        "mass": lambda z: z == 514**2,
        "full": lambda z: z == 2*2*514,
        "inside": lambda z: z == 4*256**2,
        "trim": lambda z: z == (8192,380,1140,424),
        "trees": lambda z: z == ((1,2,5,14,42,132),1744),
        "differences": lambda z: z == 1+3+15+255,
        "fallback": lambda z: 4*z == 17,
        "vic": lambda z: z == 0,
        "cover": lambda z: z == ((16,16),(40,64)),
        "formal": lambda z: z == (1,0,(2,1),12),
        "skeleton": lambda z: z == (4,14,64,314,1564),
        "destinations": lambda z: z == ((6,6,6,6),)*4,
        "router": lambda z: z == (24,256,2),
        "law": lambda z: z == (3600,240,240,16),
        "chart": lambda z: z == (65536,4096,4096),
        "tail": lambda z: z == (1,1,0,0,0),
        "wire": lambda z: 16*z == 1,
        "gap": lambda z: 8*z == 3,
        "dense": lambda z: z == ((0,0),(F(1,4),F(1,2)),(F(1,2),1)),
        "replica": lambda z: 9*z == 4,
        "neighbors": lambda z: z == 4,
        "collision": lambda z: z*8 == 1,
    }
    equal(set(w), set(checks), "witness coverage")
    tests = {key: (lambda data, k=key, test=fn: test(data[k])) for key,fn in checks.items()}
    return w, tests, mutations(w)


def mutations(w):
    damage = {
        "old": (F(7,10), F(1,3)), "two": w["tripod"],
        "dual0": (12,1,8), "dual1": (8,0,6), "dual2": (3,0,1),
        "tripod": w["old"], "slack": (0,0,0,0), "tax": 0,
        "triangle": 12, "copy": 2, "tripod_ratio": 2, "quad": (-1,5),
        "ranks": (2,4,7), "odd_loss": 0, "erased": F(1,16), "parity": (-2,-8,0),
        "gain": (F(9,13),F(5,13),F(1,3)), "single": 0, "release": F(1,13),
        "terminal": 0, "odd": F(1,13), "four": 0, "tilt": F(1,2), "saving": 1,
        "mass": 512**2, "full": 2048, "inside": 256**2, "trim": (8192,380,1140,0),
        "trees": ((1,2,5,14,42,132),0), "differences": 255, "fallback": F(15,4), "vic": 1,
        "cover": ((16,16),(64,64)), "formal": (1,1,(1,1),6), "skeleton": (4,14,64,314,1566),
        "destinations": ((6,6,6,6),)*3+((5,7,6,6),), "router": (24,256,256),
        "law": (3600,240,239,17), "chart": (65535,4096,4096), "tail": (1,1,1,0,0),
        "wire": F(1,8), "gap": 1, "dense": ((0,0),(0,F(1,2)),(F(1,2),1)),
        "replica": F(16,9), "neighbors": 1, "collision": F(1,16),
    }
    equal(set(w), set(damage), "mutation coverage")
    return {"corrupt "+key: (key, {**w, key: item}) for key,item in damage.items()}


if __name__ == "__main__":
    data, obligations, _ = data_checks()
    for key, check in obligations.items():
        require(check(data), key)
    print("66F 2/3; scaled 9/13 with old triple tax", data["tax"])
    print("Conditional (v,gamma,delta)", *(str(x) for x in data["gain"]))
    print("Singleton/release/terminal/triple/quad", *(str(data[k]) for k in
          ("single","release","terminal","odd","four")))
    print("Two-slot cases, terminal needed, multiplicities, branch changes", *data["trim"])
    print("Parity-search differences", data["differences"], "AND covers", data["cover"])
    print("Unary skeleton maxima", *data["skeleton"])
    print("Adaptive cells per name", *data["law"], "full kernel", data["chart"])
    print("Wire failure", data["wire"], "scaled gap", data["gap"], "checks", len(data))
