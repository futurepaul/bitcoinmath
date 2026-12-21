"""Finite exact checks of the six arguments. All arithmetic uses integers or ratios."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

MOD = 1000003


def rank_mod(matrix):
    rows = [[v % MOD for v in row] for row in matrix]
    used = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(used, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[used] = rows[used], rows[pivot]
        scale = pow(rows[used][j], -1, MOD)
        base = [(x * scale) % MOD for x in rows[used]]
        for i in range(used + 1, len(rows)):
            mul = rows[i][j]
            if mul:
                rows[i] = [(x - mul * y) % MOD for x, y in zip(rows[i], base)]
        used += 1
    return used


def shadow(n, t, length=84):
    edges = list(combinations(range(1, n + 1), 2))
    def entry(i, k):
        return tuple(sorted((i, k - i)))
    forms = {}
    gaps = []
    for i, j in edges:
        terms = []
        for k in range(2, 2 * n + 1):
            left, right = entry(i, k), entry(j, k)
            if left in edges and right in edges:
                raw = (k - 2*i)**2 + (k - 2*j)**2 - 2*(i-j)**2
                if raw != 2*(k-i-j)**2:
                    raise RuntimeError("wrong Gram rescaling")
                gaps.append(raw)
                terms.append((left, right, pow(t, raw, MOD)))
        forms[i, j] = terms
    u = {edge: [0, i] for i, edge in enumerate(edges, 1)}
    for degree in range(2, length):
        for edge in edges:
            value = sum(a * sum(u[b][h] * u[c][degree-h] for h in range(1, degree))
                        for b, c, a in forms[edge])
            u[edge].append(-value % MOD)
    def convolution(x, y):
        return [sum(x[j] * y[i-j] for j in range(i+1)) % MOD for i in range(length)]
    y = [0] * length
    for (i, j), coeff in u.items():
        scale = 2 * pow(t, 2*(i-j)**2, MOD)
        y = [(a + b + scale*c) % MOD for a, b, c in zip(y, coeff, convolution(coeff, coeff))]
    terms = []
    power = [1] + [0] * (length - 1)
    for _ in range(8):
        for i in range(8):
            terms.append([0]*i + power[:length-i])
        power = convolution(power, y)
    return gaps.count(0), len(gaps), rank_mod(terms), tuple(y[:4])


def hermite(d):
    powers = [2**j for j in range(d)]
    indices = [a+b for a, b in combinations(powers, 2)]
    exponents = [(2**d-1)*a+b for a, b in product(indices, repeat=2)]
    size = len(exponents) // 2
    samples = []
    for t in range(1, size+1):
        samples.append([pow(t, a, MOD) for a in exponents])
        samples.append([a*pow(t, a-1, MOD) for a in exponents])
    return size, len(set(exponents)), rank_mod(samples)


def signed(m, s):
    center = F(m, 2)
    nodes = range(m//2-s, m//2+s+1)
    coeff = [prod((center-j)/(i-j) for j in nodes if i != j) for i in nodes]
    densities = {i: a * 2**m / comb(m, i) for i, a in zip(nodes, coeff)}
    moments = [sum(a * comb(i, j) for i, a in zip(nodes, coeff)) / comb(m, j)
               for j in range(2*s+1)]
    by_bits = []
    for j in range(2*s+1):
        mask = 2**j-1
        by_bits.append(sum(densities.get(x.bit_count(), F(0)) for x in range(2**m)
                           if (x & mask) == mask) / 2**m)
    if by_bits != moments:
        raise RuntimeError("slice weights disagree with bit average")
    b = m//2
    objective = sum(a * (8*(i-b)*(i-b-1)+1) for i, a in zip(nodes, coeff))
    basis = [x for x in range(2**m) if x.bit_count() <= s]
    gram = [[moments[(x | y).bit_count()] for y in basis] for x in basis]
    pivots = []
    for i, row in enumerate(gram):
        diag = row[i]
        if diag < 0:
            raise RuntimeError("negative moment pivot")
        if diag == 0:
            if any(row[i:]):
                raise RuntimeError("nonzero residual on null diagonal")
            continue
        pivots.append(diag)
        for j in range(i+1, len(gram)):
            factor = gram[j][i] / diag
            if factor:
                for k in range(i+1, len(gram)):
                    gram[j][k] -= factor * row[k]
    return tuple(coeff), objective, len(pivots), max(map(abs, densities.values()))


def matrix_rank(n):
    vectors = list(product(range(3), repeat=n))
    rows = []
    for x in vectors:
        entries = []
        for z in vectors:
            u = sum(i*j for i, j in zip(x, z))-1
            entries.append(8*u*(u-1)+1)
        rows.append(entries)
    return min(map(min, rows)), rank_mod(rows)


def power_test():
    # Diagonal matrices on two inputs, equal input weights. Compare a
    # trace-weighted spectral average to the threshold used in amplification.
    spectrum = [[F(-1, 4), F(1, 2)], [F(0), F(1)]]
    numbers = sum(spectrum, [])
    weights = [(1-v)**64 for v in numbers]
    total = sum(weights)
    tail = sum(w for v, w in zip(numbers, weights) if v > F(-1, 8))
    mean = sum(v*w for v, w in zip(numbers, weights)) / total
    if total*4**64 != 5**64 + 2**64 + 4**64:
        raise RuntimeError("spectral normalization")
    if mean*total*4**65 != -5**64 + 2**65:
        raise RuntimeError("amplified trace")
    # Explicit Fourier restriction, including the cross terms before averaging.
    n, m, s = 6, 3, 1
    terms = {0: 4, 3: -2, 14: 3, 17: 1}
    def square_mass(removed):
        return F(sum(sum(a*(-1)**((i & x).bit_count()) for i, a in removed.items())**2
                     for x in range(2**n)), 2**n)
    errors = []
    for mask in range(2**n):
        if mask.bit_count() == m:
            errors.append(square_mass({i:a for i, a in terms.items()
                                       if (mask & i).bit_count() > s}))
    reference = F(0)
    for i, a in terms.items():
        d = i.bit_count()
        reference += F(a*a*sum(comb(d,j)*comb(n-d,m-j) for j in range(s+1, m+1)),
                       comb(n,m))
    return tail*32 < total, mean < F(-1, 16), square_mass(terms), sum(errors)/len(errors), reference


def fragments():
    # Conflict at address 0. A batch has mass 1/2 absent, 1/4 per color.
    family = [frozenset(((0, 0), (1, 0))), frozenset(((0, 1), (2, 0))),
              frozenset(((1, 0), (2, 0))), frozenset(((2, 1), (3, 1)))]
    weights = [F(1, 8), F(1, 4), F(1, 4), F(3, 8)]
    first = second = untouched = loss = touch = F(0)
    for draw in product((-1, 0, 1), repeat=4):
        prob = prod(F(1, 2) if x == -1 else F(1, 4) for x in draw)
        batch = frozenset((i, x) for i, x in enumerate(draw) if x != -1)
        contained = [v for v in family if v <= batch]
        density = F(0)
        for u, mass in zip(family, weights):
            if u <= batch and all(len(v & u) > 1 for v in contained):
                density += 16*mass
            if any(draw[i] != -1 for i, _ in u):
                touch += prob*mass
                continue
            untouched += prob*mass
            candidates = [v for v in family if v <= (batch | u) and len(v & u) <= 1]
            if candidates:
                v = candidates[0]
                fragment = v & u
                if not v <= (batch | fragment):
                    raise RuntimeError("missing reconstructed prescription")
            else:
                loss += prob*mass
        first += prob*density
        second += prob*density**2
    bound = 16*sum(a*a for a in weights)
    return touch, untouched, loss, first, second, bound


def scan(rows, caps):
    counts = {}
    selected = []
    records = []
    for row in rows:
        parts = [p for l in range(len(row)+1) for p in combinations(tuple(enumerate(row)), l)]
        core = next((p for p in parts if counts.get(p, 0) == caps[len(row)-len(p)]), None)
        if core is None:
            selected.append(row)
            for p in parts:
                counts[p] = counts.get(p, 0)+1
        else:
            earlier = [z for z in selected if all(z[i] == x for i, x in core)]
            if len(earlier) != caps[len(row)-len(core)]:
                raise RuntimeError("unsaturated core")
            records.append(len(core))
    return len(selected), tuple(records.count(i) for i in range(len(caps)))


def dyadic():
    # Exact finite uniform bits, using one extra half-unit to break ties.
    def outside(left, bound, right):
        return left > bound or bound > right
    for a, b, c in product(range(8), repeat=3):
        if outside(a, b, c) != (b not in range(a, c+1)):
            raise RuntimeError("prefix endpoints")
    rows = list(product(range(4), repeat=3))
    passing = short = long = 0
    codes = set()
    for u in rows:
        for x in rows:
            if any(a>b for a, b in zip(x,u)):
                continue
            passing += 1
            lengths = [3-((2*b+1) ^ (2*a)).bit_length() for a, b in zip(x,u)]
            j = lengths.index(max(lengths))
            intervals = [(i, l, (2*u[i]+1) >> (2-l))
                         for i, l in enumerate(lengths) if i != j]
            codes.add((j, tuple(intervals)))
            lower = {i: h << (2-l) for i, l, h in intervals}
            if any(outside(2*x[i], a, 2*u[i]+1) for i, a in lower.items()):
                raise RuntimeError("invalid contained prefix")
            if max(lower_l for _, lower_l, _ in intervals) > 1:
                long += 1
            else:
                short += 1
    return passing, short, long, len(codes)


def regimes():
    old, whole, selected = [], [], []
    for k in range(2, 8):
        private = F(19*(k-1), 2*k)
        if 5+2*private < 18:
            old.append(k)
        if 3+2*private < 18:
            whole.append(k)
        if 3*k < 18:
            selected.append(k)
    e = 256
    q = 2**e
    K = q+1
    J = 16*e*(3*e*K*e+1)
    R = 2**16*q*J*(e+1)
    ratio = F(6*R, K*q)
    if ratio**4 >= q:
        raise RuntimeError("factorial cap too large")
    # sqrt(12/65536) < 1/64
    geometric = F(65,64)*F(1,31) + F(4*K, J*(e+1))
    return tuple(old), tuple(whole), tuple(selected), geometric < F(1,8)


def cuts():
    paths = [(i, j, 4) for i in (0,1) for j in (2,3)]
    def price(costs):
        return min(sum(c for i,c in enumerate(costs) if mask & (1 << i))
                   for mask in range(32)
                   if all(any(mask & (1 << i) for i in path) for path in paths))
    sections = {tuple(x for x in range(16) if x%4 <= scores[x//4])
                for scores in product(range(4), repeat=4)}
    losses = [sum(1 for x in range(16) if x%2 == i and (x//2)%2 != j)
              for i, j in product(range(2),repeat=2)]
    return price([9,9,1,1,8]), price([1]*5), len(sections), tuple(losses)


def witness():
    return dict(shadow=(shadow(3,0), shadow(4,pow(2,-1,MOD))), contacts=hermite(4),
                signed=signed(7,2), matrix=matrix_rank(3), amplification=power_test(),
                conflict=fragments(), sweep=scan(product(range(5),repeat=3), (1,4,8,16)),
                cuts=dyadic(), regimes=regimes(), separator=cuts())


def data_checks():
    actual = witness()
    expected = {
        "shadow": ((3,3,64,(0,6,999989,72)), (6,10,64,(0,21,74614,427580))),
        "contacts": (18,36,36),
        "signed": ((F(3,128), F(-5,32), F(45,64), F(15,32), F(-5,128)), -1, 21, F(18,7)),
        "matrix": (1,10),
        "amplification": (True,True,30,F(11,2),F(11,2)),
        "conflict": (F(3,4),F(1,4),F(3,16),F(3,4),F(113,32),F(9,2)),
        "sweep": (16,(91,17,1,0)),
        "cuts": (1000,648,352,79),
        "regimes": ((2,3),(2,3,4),(2,3,4,5),True),
        "separator": (2,1,256,(4,4,4,4))
    }
    obligations = {key: (lambda data, key=key: data[key] == expected[key]) for key in expected}
    mutations = {}
    def alter(key, label, index, new_value):
        candidate = actual.copy()
        values = list(candidate[key])
        values[index] = new_value
        candidate[key] = tuple(values)
        mutations[label] = (key, candidate)
    alter("shadow", "lost_minor", 0, (3,3,63,(0,6,999989,72)))
    alter("shadow", "dropped_cross", 1, (6,6,64,(0,21,74614,427580)))
    alter("contacts", "exponent_collision", 1, 35)
    alter("signed", "wrong_midpoint", 1, 1)
    alter("signed", "extra_pivot", 2, 22)
    alter("matrix", "missing_quadratic", 1, 9)
    alter("amplification", "spectral_leak", 0, False)
    alter("amplification", "lost_Fourier_term", 3, F(9,2))
    alter("conflict", "double_color", 4, F(9,2))
    alter("sweep", "late_saturation", 0, 17)
    alter("cuts", "omitted_tie", 2, 351)
    alter("regimes", "six_at_equality", 2, (2,3,4,5,6))
    alter("separator", "unit_cost", 0, 1)
    return actual, obligations, mutations


def main():
    data, tests, _ = data_checks()
    for label, test in tests.items():
        if not test(data):
            raise RuntimeError(f"unexpected {label} certificate: {data[label]}")
    print("shadow jets", *(item[2] for item in data["shadow"]), "Hermite rank", data["contacts"][2])
    print("slice value", data["signed"][1], "pivots", data["signed"][2],
          "ordinary rank", data["matrix"][1], "Fourier loss", data["amplification"][3])
    print("fragment second moment", data["conflict"][4], "<=", data["conflict"][5],
          "scan", data["sweep"], "dyadic", data["cuts"])
    print("last widths", *(max(k) for k in data["regimes"][:3]), "separator", data["separator"])
    print(len(tests), "exact checks passed")


if __name__ == "__main__":
    main()
