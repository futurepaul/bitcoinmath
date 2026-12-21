"""Finite exact witnesses for the six arguments. No external data."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, factorial


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def bits(x):
    return x.bit_count()


def parity(x):
    return bits(x) % 2


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def mul(x, y, p):
    a, b, c, d = x
    u, v, w, t = y
    return ((a*u+b*w) % p, (a*v+b*t) % p,
            (c*u+d*w) % p, (c*v+d*t) % p)


def det(x):
    a, b, c, d = x
    return a*d-b*c


def group_tests():
    p = 5
    group = [x for x in product(range(p), repeat=4) if det(x) % p == 1]
    require(len(group) == p*(p*p-1), "group order")
    identity = (1, 0, 0, 1)
    cells = list(product(range(4), range(1, p), range(4)))
    queries = []
    for u, v, w in cells:
        x = (1, u, 0, 1)
        y = (v, 0, 0, pow(v, -1, p))
        z = (1, 0, w, 1)
        s = mul(mul(x, y, p), z, p)
        a, b, c, d = s
        require(s in group, "determinant")
        require((b*v % p, pow(d, -1, p), c*v % p) == (u, v, w),
                "box inverse")
        inv = (d, -b, -c, a)
        require(mul(s, inv, p) == identity == mul(inv, s, p), "two translations")
        queries.append(s)
    impulses = [sum(1 << i for i, t in enumerate(queries) if t == s) for s in queries]
    require(rank(impulses) == 64, "point masses")
    masks = []
    for i, j in combinations(range(3), 2):
        proj = [(c[i], c[j]) for c in cells]
        part = [sum(1 << k for k, a in enumerate(proj) if a == b) for b in set(proj)]
        require(rank(part) == 16, "pair span")
        masks.extend(part)
    require(rank(masks) == 37, "three pair spaces")
    for subset in range(256):
        test = [x for j, x in enumerate(product(range(2), repeat=3)) if subset >> j & 1]
        areas = [len({(x[a], x[b]) for x in test}) for a, b in combinations(range(3), 2)]
        require(len(test)**2 <= areas[0]*areas[1]*areas[2], "projection")
    return len(group), len(set(queries)), rank(masks)


def private(triples):
    left = {(x, y) for x, y, z in triples}
    right = {(y, z) for x, y, z in triples}
    outer = {(x, z) for x, y, z in triples}
    if min(len(left), len(right), len(outer)) != len(triples):
        return False
    return all(sum((x, i) in left and (i, z) in right for i in range(3)) == 1
               for x, y, z in triples)


def latin_tests():
    cube = list(product(range(3), repeat=3))
    free = []
    for t in combinations(cube, 3):
        pairs = [{(e[i], e[j]) for e in t} for i, j in combinations(range(3), 2)]
        triangles = [(x, y, z) for x, y, z in cube if (x, y) in pairs[0]
                     and (x, z) in pairs[1] and (y, z) in pairs[2]]
        ok = min(map(len, pairs)) == 3 and len(triangles) == 3
        require(ok == private(t), "list versus triangle")
        if ok:
            free.append(set(t))
    chosen = set()
    L = 9
    path = []
    def potential(s):
        r = 3-len(s)
        return sum(comb(r, j)*factorial(j)*L**(3-j)
                   for t in free for j in (len(t-s),))
    for step in range(3):
        options = [e for e in cube if all(sum(a == b for a, b in zip(e, f)) < 2 for f in chosen)]
        weights = [(potential(chosen | {e}), e) for e in options]
        require(len(weights) >= L, "fresh triples")
        require(sum(u for u, e in weights) <= len(weights)*potential(chosen),
                "conditional potential")
        path.append(potential(chosen))
        chosen.add(min(weights)[1])
    require(potential(chosen) == L**3*int(private(chosen)), "terminal potential")
    latin = list(permutations(range(4)))
    tables = [a for a in permutations(latin, 4) if all(len(set(c)) == 4 for c in zip(*a))]
    partial = set()
    for mask in product(range(3), repeat=4):
        entries = [(j//2, j % 2, v) for j, v in enumerate(mask) if v != 2]
        if all(len({(t[k], t[2]) for t in entries}) == len(entries) for k in range(2)):
            require(any(all(a[i][j] == v for i, j, v in entries) for a in tables), "embedding")
            partial.add(mask)
    return len(free), tuple(path), len(tables), len(partial)


def union_tests():
    seen = set()
    for seed in range(256):
        layers = [set(), set()]
        for x, y, k in product(range(4), range(4), range(2)):
            i, j = x//2, y//2
            twist = (seed >> (4*i+2*j+k)) & 1
            z = 2*k+((x ^ y ^ twist) & 1)
            layers[(k-i-j) % 2].add((x, y, z))
        for part in layers:
            for a, b in combinations(range(3), 2):
                require(len({(t[a], t[b]) for t in part}) == 16, "Latin layers")
        seen.add(frozenset(layers[0] | layers[1]))
    require(len(seen) == 256, "distinct unions")
    require(all(len(t) == 32 for t in seen), "disjoint layers")
    l = 101
    tail = sum(comb(l, j)*2**(l-j) for j in range(51, l+1))
    require(tail**2 <= 8**l, "majority bound")
    return len(seen), tail


def principal(rows, s):
    return rank(v & s for i, v in enumerate(rows) if s >> i & 1)


def pivot(rows, i, j):
    return tuple(v ^ rows[i] if v >> j & 1 else v for v in rows)


def valid_losses(drops, value):
    return min(drops) >= 0 and max(drops) <= 2 and sum(drops) <= 2*value


def compression():
    for a, b in product(range(4), repeat=2):
        rows = (1 + ((1 ^ a) << 2), 2 + ((2 ^ b) << 2), 1 + (a << 2), 2 + (b << 2))
        require(rank(rows) == 4, "dense inverse")
        require(tuple(rows[i] ^ rows[i+2] for i in range(2)) == (4, 8), "compression")
    total = [0]*4
    for code in range(512):
        B = tuple((code >> j) & 7 for j in (0, 3, 6))
        values = [principal(B, s) for s in range(8)]
        total[values[-1]] += 1
        for s, value in enumerate(values):
            drops = [value-values[s & ~(1 << i)] for i in range(3)]
            require(valid_losses(drops, value), "minor drops")
            for i in range(3):
                for j in range(3):
                    if (B[i] >> j) & (s >> i) & (s >> j) & 1:
                        C = pivot(B, i, j)
                        require(principal(C, s)+1 == value, "pivot rank")
                        require(C[i] == 0, "cleared row")
                        require(all((v >> j) & 1 == 0 for v in C), "cleared column")
        for d in (2, 3, 5):
            weights = [(d-1)**(3-bits(s)) for s in range(8)]
            mean = F(sum(a*b for a, b in zip(values, weights)), d**3)
            power = F(sum((1 << a)*b for a, b in zip(values, weights)), d**3)
            qweights = [(4*d-1)**(3-bits(s)) for s in range(8)]
            qpower = F(sum((1 << a)*b for a, b in zip(values, qweights)), (4*d)**3)
            require(qpower**mean.denominator <= (1 << mean.numerator), "two-rate bound")
            y = 15*mean/4
            require(power <= 1+y+y*y/2+y**3/6, "same-rate exponential")
            if B == (2, 1, 0):
                require(power == 1+3*mean/2, "sharp two-cycle")
                require(mean == F(2, d*d), "two-cycle mean")
    return tuple(total)


# a + b omega, with omega^2 + omega + 1 = 0
roots = ((1, 0), (0, 1), (-1, -1))


def scale(k, x):
    return (k*x[0], k*x[1])


def add(*xs):
    return (sum(x[0] for x in xs), sum(x[1] for x in xs))


def times(x, y):
    a, b = x
    c, d = y
    return (a*c-b*d, a*d+b*c-b*d)


def norm(x):
    a, b = x
    return a*a-a*b+b*b


def dot(x, y):
    return sum(a*b for a, b in zip(x, y)) % 3


def walsh():
    labels = ((0, 0), (0, 1), (1, 1), (2, 1))
    etas = list(product(range(3), repeat=2))
    def phases(t):
        return [roots[dot(t, a)] for a in labels]
    moments = []
    for j in range(1, 4):
        counts = {e: 0 for e in etas}
        for rows in product(labels, repeat=j):
            counts[tuple(sum(col) % 3 for col in zip(*rows))] += 1
        lhs = sum(norm(add(*phases(t)))**j for t in etas)
        require(lhs == len(etas)*sum(v*v for v in counts.values()), "Fourier collision")
        moments.append(lhs)
    for t in etas:
        phi = phases(t)
        mass = add(*phi)
        energy = 0
        for y, b in enumerate(labels):
            tau = [(-1)**parity(x & y) for x in range(4)]
            r = [dot(a, b) for a in labels]
            def bracket(g):
                return add(*(scale(k, z) for k, z in zip(g, phi)))
            G = bracket(tau)
            energy += norm(G)
            pos = bracket([int(a == 1 and v != 0) for a, v in zip(tau, r)])
            neg = bracket([int(a == -1 and v == 0) for a, v in zip(tau, r)])
            signed = bracket([(0, 1, -1)[v] if a == 1 else 0 for a, v in zip(tau, r)])
            A = []
            for sign in (1, -1):
                hp = [times(z, roots[sign*v % 3]) for z, v in zip(phi, r)]
                moved = phases(tuple((u+sign*v) % 3 for u, v in zip(t, b)))
                require(hp == moved, "translation")
                A.append(add(*hp))
                D = add(*(scale(k, z) for k, z in zip(tau, hp)))
                require(add(A[-1], D) == add(mass, G, scale(-3, pos), times((sign, 2*sign), signed)),
                        "oriented error")
            require(scale(2, add(*A)) == add(mass, scale(3, G), scale(6, neg), scale(-6, pos)),
                    "combined error")
        require(energy == 16, "Walsh norm")
    return tuple(moments)


def wire_tests():
    # Exhaust the coefficient tables of two frozen bits, with offsets.
    options = []
    for mask in range(8):
        row = tuple(parity(mask & (1+2*t)) for t in range(4))
        require(sum(row) % 2 == 0, "frozen row")
        options.append(row)
    columns = [sum(row[t] << i for i, row in enumerate(options)) + ((t//3) << 8)
               for t in range(4)]
    require(columns[0] ^ columns[1] ^ columns[2] ^ columns[3] == 256, "unit syndrome")
    # Repeated blocks realize two disjoint copies, each of length four.
    short = [s for s in range(256) if bits(s) <= 4 and syndrome(columns*2, s) == 256]
    require(len(short) == 16, "short count")
    require(all(255 ^ s in short for s in short), "packing")
    for u in (1, 2, 4, 8, 16):
        d = 2*u
        for s in range(u, 2*u):
            odd = sum(comb(s, j)*(d-1)**(s-j) for j in range(1, s+1, 2))
            require(2*odd == d**s-(d-2)**s, "dyadic parity")
            require(4*odd > d**s, "flip probability")
    require(2**5 * 7**32 < 8**32, "tail constant")
    # Tiny joint height experiment. Coordinates are different primal directions.
    directions = [1, 7, 2, 8]
    weights = [1, 3, 2, 4]
    require(rank(directions) == 4, "basis")
    heights = [sum(w*(-1)**((s >> j) & 1) for j, w in enumerate(weights)) for s in range(16)]
    mass = []
    for gate in range(16):
        shift = sum(parity(gate & u) << j for j, u in enumerate(directions))
        cost = sum(w*w for w, u in zip(weights, directions) if parity(gate & u))
        require(sum((heights[s]-heights[s ^ shift])**2 for s in range(16)) == 64*cost,
                "weighted Fourier shift")
        mass.append(cost)
    return tuple(columns), tuple(mass)


def syndrome(columns, s):
    total = 0
    for j, col in enumerate(columns):
        if s >> j & 1:
            total ^= col
    return total


def data_checks():
    # Each damaged witness violates a different first mathematical obligation.
    good = {
        "query": (3, 4, 1, 0),
        "project": (4, 4, 4, 8),
        "free": ((0, 0, 0), (0, 1, 1), (2, 1, 2)),
        "latin": ((0, 1, 2), (1, 2, 0), (2, 0, 1)),
        "step": (3, 2, 9, 2),
        "layers": (0, 1, 1, 0),
        "minor": (5, 6, 4),
        "drop": (2, 1, 0),
        "bounds": (2, 2, 0),
        "pivot": (3, 5, 1),
        "zero": (5, 10, 1, 2),
        "power": (2, 1, 0),
        "orthogonal": (0, 1, 2, 3),
        "character": ((2, 1), (1, 2), (2, 1)),
        "odd": (8, 5, 12496),
        "syndrome": (1, 3, 5, 15),
        "directions": (3, 12, 48)
    }
    def potential_step(w):
        r, j, L, a = w["step"]
        def ff(n, k):
            return comb(n, k)*factorial(k)
        return a*L*ff(r-1, j-1)+(L-a)*ff(r-1, j) <= L*ff(r, j)
    def power(w):
        values = [principal(w["power"], t) for t in range(8)]
        return (2*sum(2**r-1 for r in values), sum(values)) == (12, 4)
    def character(w):
        t, x, y = w["character"]
        return roots[dot(t, y)] == times(roots[dot(t, x)], roots[dot(t, x)])
    def odd(w):
        d, s, count = w["odd"]
        return 2*count == d**s-(d-2)**s
    tests = {
        "SL2": lambda w: det(w["query"]) % 5 == 1,
        "pair projections": lambda w: w["project"][3]**2 <= w["project"][0]*w["project"][1]*w["project"][2],
        "private matching": lambda w: private(w["free"]),
        "Latin completion": lambda w: all(sorted(c) == [0, 1, 2] for c in zip(*w["latin"])),
        "potential drift": potential_step,
        "layer permutations": lambda w: all(sum(w["layers"][i::2]) == 1 for i in range(2)),
        "independent images": lambda w: rank(w["minor"]) == 3,
        "principal losses": lambda w: [2-principal(w["drop"], 7 ^ (1 << i)) for i in range(3)] == [2, 2, 0],
        "self-bounding": lambda w: valid_losses(w["bounds"], 2),
        "pivot minor": lambda w: pivot(w["pivot"], 0, 0) == (0, 6, 2),
        "killed block": lambda w: all((a ^ b) & 3 == 0 for a, b in zip(w["zero"], w["zero"][2:])),
        "sharp power": power,
        "Walsh cross terms": lambda w: all(sum((-1)**parity(u & v) for v in w["orthogonal"]) == 0 for u in range(1, 4)),
        "ternary translation": character,
        "odd coefficients": odd,
        "unit target": lambda w: syndrome(w["syndrome"], 15) == 8,
        "disjoint supports": lambda w: all(a & b == 0 for a, b in combinations(w["directions"], 2))
    }
    damage = {
        "query": (3, 4, 2, 0), "project": (4, 3, 4, 8),
        "free": ((0, 0, 0), (0, 1, 1), (2, 1, 0)),
        "latin": ((0, 1, 2), (1, 2, 0), (0, 2, 1)),
        "step": (3, 2, 9, 3), "layers": (0, 1, 0, 1),
        "minor": (5, 6, 3), "drop": (1, 2, 0),
        "bounds": (2, 2, 1), "pivot": (3, 4, 1), "zero": (5, 11, 1, 2),
        "power": (1, 2, 0), "orthogonal": (0, 1, 1, 3),
        "character": ((2, 1), (1, 2), (1, 1)), "odd": (8, 5, 12497),
        "syndrome": (1, 3, 4, 15), "directions": (3, 12, 40)
    }
    controls = {key: (name, {**good, key: damage[key]}) for key, name in zip(good, tests, strict=True)}
    for key, vec in (("negative loss", (-1, 2, 0)), ("oversized loss", (3, 1, 0))):
        controls[key] = ("self-bounding", {**good, "bounds": vec})
    return good, tests, controls


def main():
    results = {
        "SL2 order, box size, pair span": group_tests(),
        "free sets, potential, squares, partials": latin_tests(),
        "regular unions, majority numerator": union_tests(),
        "binary 3-by-3 rank counts": compression(),
        "ternary moment numerators": walsh(),
        "unit-sum columns, squared shift masses": wire_tests(),
    }
    good, tests, controls = data_checks()
    for name, test in tests.items():
        require(test(good) is True, name)
    for key, (name, candidate) in controls.items():
        require([s for s, test in tests.items() if not test(candidate)] == [name], key)
    for label, record in results.items():
        print(label, record)
    print("exact controls", len(controls))


if __name__ == "__main__":
    try:
        main()
    except ValueError as failure:
        raise SystemExit(str(failure)) from None
