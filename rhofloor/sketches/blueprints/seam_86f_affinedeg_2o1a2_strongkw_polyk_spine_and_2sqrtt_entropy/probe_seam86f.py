"""Finite exact replays of the six loops. No estimate of the asymptotic constants."""
from itertools import combinations, product
from fractions import Fraction as Q
from math import comb, prod
from functools import reduce
from operator import xor
from hashlib import sha256


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def parity(x):
    return x.bit_count() % 2


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            bit = x.bit_length()
            if bit not in pivots:
                pivots[bit] = x
                break
            x ^= pivots[bit]
    return len(pivots)


def allocation(s, l, a, b, delta):
    r = min(s, b // 2)
    n = s + l + 1
    account = max(2*delta*n, a+b+2-delta*r)
    costs = []
    for t in range(n+1):
        if t > l:
            cost = a-delta*(t-l-1)
        else:
            cost = a-delta*r+max(r+1, b-delta*t)
        check(cost+delta*t <= account, 'interruption')
        costs.append(cost)
    check(2*delta*n <= account <= 2*n, 'account range')
    if r < s:
        check(a+b+2 <= 4*r+6, 'proportional split')
    return r, account, costs


def accounts():
    results = []
    for delta in (Q(1, 4), Q(1, 9)):
        choices = [(s, a) for s in (0, 1, 2, 6, 10)
                   for a in {2*delta*s, Q(s), Q(2*s)}]
        for (s, a), (l, b) in product(sorted(choices), repeat=2):
            if a <= b:
                results.append(allocation(s, l, a, b, delta))
    return results


def product_game(P, D):
    """Exact symmetric product transition including both outcomes of a test."""
    n = len(P)-1
    def test_cost(other):
        return min(c+max(i+1, other) for i, c in enumerate(P))
    R = []
    for t in range(2*n+2):
        keep = [P[i]+P[t-1-i] for i in range(max(0, t-1-n), min(n+1, t))]
        R.append(min([2*n+1, test_cost(P[min(t, n)])]+keep))
    G = []
    for j, old in enumerate(D):
        split = min(D[i]+D[j-i] for i in range(j+1))
        G.append(min(R[0]+int(j == 0), split, test_cost(old),
                     0 if j >= 2*n+2 else 2*n+1+int(j == 0)))
    return R, G


def game():
    P, D = product_game([0], [1]+[0]*32)
    check(P == [1, 0], 'first invariant in atom')
    check(D[:3] == [1, 1, 0], 'atom')
    traces = []
    for seed, proportional in product((2, 5), (False, True)):
        P = list(range(seed, -1, -1))
        D = [seed, seed]+[0]*31
        for h in range(5):
            n = len(P)-1
            check(P[-1] == D[-1] == 0, 'first invariant in budgets')
            check(P[0] == D[1], 'budgets')
            check(all(x >= y for x, y in zip(D, D[1:])), 'monotonicity')
            traces.append((n, P, D))
            if h < 4:
                pad = 1+h
                def shares(t):
                    if proportional:
                        return [t*pad//(n+pad)]
                    return range(max(0, t-n), min(pad, t)+1)
                P = [min(P[t-j]+pad-j for j in shares(t)) for t in range(n+pad+1)]
                D = [v+pad if j < 2 else v for j, v in enumerate(D)]
                P, D = product_game(P, D)
    for m, proportional in product((32, 47, 64), (True, False)):
        base = m*m
        n = base
        rate = base if proportional else m
        for h in range(rate//32):
            pad = (8*n+rate-1)//rate
            s = n+pad
            r = (2*s+1)//m
            retained = r*pad//s if proportional else r
            check(2*retained <= pad, 'padding retention')
            check((m-1)*pad >= 2*(r+1), 'padding slack')
            check((r+2)*m >= 2*s+1, 'large test')
            n = 2*s+1
            check(n <= (base << (h+2)), 'growth')
        traces.append((m, n))
    return traces


def polar(a, b):
    return (parity(a)*parity(b)) ^ parity(a & b)


def pfaff(v):
    if not v:
        return 1
    return sum(polar(v[0], v[i])*pfaff(v[1:i]+v[i+1:])
               for i in range(1, len(v))) % 2


def difference(base, v):
    values = [base]
    for a in v:
        values += [x ^ a for x in values]
    return sum(comb(x.bit_count(), len(v)) for x in values) % 2


def forms():
    counts = [0, 0]
    for v in combinations(range(16), 4):
        y = pfaff(v)
        check(y == difference(5, v), 'Pfaffian expansion')
        counts[y] += 1
    check(counts == [980, 840], 'four-dimensional bases')
    ranks = []
    for normal in range(1, 128):
        p = normal & -normal
        basis = [e ^ (p if normal & e else 0)
                 for e in (1, 2, 4, 8, 16, 32, 64) if e != p]
        check(all(not parity(normal & x) for x in basis), 'kernel')
        rows = [sum(polar(a, b) << i for i, b in enumerate(basis)) for a in basis]
        ranks.append(rank(rows))
        check(ranks[-1] >= 4, 'rank loss')
        for base in (0, p):
            check(any(difference(base, v) for v in combinations(basis, 4)), 'flat')
    return counts, ranks


def cuts():
    results = []
    for left in combinations(range(8), 4):
        sizes = []
        for shift in range(4):
            pairs = [(i, 4+(i+shift)%4) for i in range(4)]
            n = sum((i in left) != (j in left) for i, j in pairs)
            sizes.append(n)
            rows = [sum(1 << y for y in range(1 << n) if x == y)
                    for x in range(1 << n)]
            check(rank(rows+[(1 << len(rows))-1]) == 1 << n, 'identity')
        b = sum(i < 4 for i in left)
        check(sum(sizes) == b*b+(4-b)*(4-b), 'first invariant in shifts')
        check(max(sizes) >= 2, 'shifts')
        results.append(sizes)
    return results


def profiles():
    # Two outer bits. Inner function is XOR on two bits.
    # Hidden bits index each fiber. Probe selected hidden bits at the frontier.
    records = []
    for leak in range(4):
        mass = enlarged = leaves = 0
        edge_cost = {}
        for x, y in product((1, 2), (0, 3)):
            i = (x ^ y).bit_length()-1
            paths = {}
            for a, b in product(range(4), repeat=2):
                tag = ((a >> i & 1)*int(bool(leak & 1)),
                       (b >> i & 1)*int(bool(leak & 2)))
                paths.setdefault(tag, []).append((a, b))
            for pairs in paths.values():
                mass += Q(len(pairs), 64)
                enlarged += Q(1, 4)
                leaves += len(pairs)//4
                for a, b in pairs:
                    key = (x, y, a & ~(1 << i), b & ~(1 << i))
                    edge_cost[key] = edge_cost.get(key, 0)+1
                    ax = (a >> i) & 1
                    by = (b >> i) & 1
                    check(ax == (a // (2**i)) % 2, 'Alice fiber')
                    check(by == (b // (2**i)) % 2, 'Bob fiber')
                    av = (ax, ax ^ (x >> i & 1))
                    bv = (by, by ^ (y >> i & 1))
                    check(av[int(ax == by)] != bv[int(ax == by)], 'protocol leaf')
        check(mass == 1, 'mass')
        check(enlarged == 2**leak.bit_count(), 'projection')
        check(len(edge_cost) == 16, 'edge count')
        check(set(edge_cost.values()) == {4}, 'filled edges')
        check(leaves*enlarged >= 16, 'composition')
        records.append((mass, enlarged, leaves))
    return records


def evaluate(x, pattern):
    for j, (mask, sign, stop) in enumerate(pattern):
        output = int((x & mask) == mask) ^ sign
        if output == stop:
            return j, stop
    return len(pattern), parity(x & 1)


def spines():
    # Bit biases have common denominator 7. Count each edge exactly once.
    biases = (1, 2, 4, 6)
    results = []
    for code in range(256):
        pattern = [(mask, code >> j & 1, code >> (j+4) & 1)
                   for j, mask in enumerate((3, 5, 9, 14))]
        table = [evaluate(x, pattern) for x in range(16)]
        masses = [prod(p if x >> i & 1 else 7-p for i, p in enumerate(biases))
                  for x in range(16)]
        check(sum(masses) == 7**4, 'law')
        stops = [0]*5
        directions = [0, 0]
        charge = edges = 0
        for x, (j, out) in enumerate(table):
            stops[j] += masses[x]
            mask = pattern[j][0] if j < 4 else 1
            for i, p in enumerate(biases):
                y = x ^ (1 << i)
                weight = masses[x]*(7-p if x >> i & 1 else p)
                changed = (x & mask == mask) != (y & mask == mask)
                charge += weight*changed
                if out != table[y][1]:
                    directions[out] += weight
                    if (j, x) < (table[y][0], y):
                        check(changed, 'earlier endpoint')
                        edges += weight
        check(directions == [edges, edges], 'first invariant in directed')
        check(charge >= edges, 'directed')
        # Each input is used in at most four chips.
        prefix = 1
        for j, (mask, sign, stop) in enumerate(pattern):
            single = sum(masses[x] for x in range(16)
                         if ((x & mask == mask) ^ sign) != stop)
            prefix *= Q(single, 7**4)
            check(Q(sum(stops[j+1:]), 7**4)**4 <= prefix, 'read product')
        results.append((edges, charge, stops))
    return results


def options(prefix, i):
    # Affine dependence on the current pair, nonlinear history permitted.
    a = sum(prefix) % 4
    b = parity(sum((j+1)*v for j, v in enumerate(prefix)))
    return tuple((a ^ (y*(1+b)) ^ (z*((i % 3)+1))) | (y*z << 2)
                 for y, z in product(range(2), repeat=2))


def exposure():
    # Expose retained columns after one deletion. Recompute history including
    # the omitted pair, never use it as a summand.
    records = []
    for deleted in range(5):
        fails = successes = weight = 0
        for pairs in product(range(4), repeat=5):
            seen = []
            score = 0
            reachable = {0}
            for i, pair in enumerate(pairs):
                if i == deleted:
                    continue
                opts = options(pairs[:i], i)
                check(reduce(xor, opts) == 4, 'triangular options')
                short = {0, *seen, *(a ^ b for a, b in combinations(seen, 2))}
                if 4 not in reachable:
                    check(any(c not in short for c in opts), 'forced novelty')
                col = opts[pair]
                score += int(4 in reachable or col not in short)
                seen.append(col)
                reachable |= {x ^ col for x in reachable}
            fails += int(4 not in reachable)
            successes += score
            weight += 1 << (4-score)
        check(weight*8**4 <= 4**5*16*7**4, 'conditional moment')
        records.append((fails, successes, weight))
    return records


def threshold():
    # Two blocks of three. Uniform mixing over the retained positions.
    scores = []
    for coeff in ((1, 0, 2, 3, 0, 1), (0, 0, 0, 1, 1, 1), (1, 2, 3, 4, 5, 6)):
        outcomes = list(product((-1, 1), repeat=6))
        support = [i for i, c in enumerate(coeff) if c]
        counts = [{}, {}]
        for a, b in product(range(3), range(3, 6)):
            for v in outcomes:
                for k, sign in enumerate((-1, 1)):
                    row = tuple(sign if i in (a, b) else v[i] for i in support)
                    counts[k][row] = counts[k].get(row, 0)+1
        for k, sign in enumerate((-1, 1)):
            var = 0
            for row, multiplicity in counts[k].items():
                density = Q(multiplicity*(1 << len(row)), 9*64)
                expected = prod(1+Q(sign*sum(z for i, z in zip(support, row)
                                              if i//3 == j), 3) for j in range(2))
                check(density == expected, 'endpoint density')
                var += (density-1)**2
            missing = (1 << len(support))-len(counts[k])
            var = Q(var+missing, 1 << len(support))
            check(var == prod(1+Q(sum(i//3 == j for i in support), 9)
                              for j in range(2))-1, 'variance')
            scores.append(var)
    return scores


def footprint():
    # H square and divisible by 3. log2(e) < 2.
    records = []
    for root in (384, 768, 1536):
        H = root*root
        exponent = root//128
        check(H%3 == 0, 'first invariant in integral test')
        check(H//3 > exponent, 'integral test')
        # r = 2^(H/3-exponent). f is capped when exponent <= 6.
        bill = 2*(1 << exponent)*root if exponent <= 6 else 32*root*(exponent-3)
        check(bill+2 < H//2, 'footprint cap')
        records.append((H, bill))
    return records


def data_checks():
    """Each mutation changes one proof witness and preserves the other fields."""
    witness = dict(interrupt=(6, 10, Q(8), Q(12), Q(1, 4), 6, Q(41, 2)),
                   padding=(32, 1024, 8, 2065),
                   basis=(1, 2, 4, 8),
                   shift=(0, 1, 4, 5),
                   projection=(4, 16, 16),
                   edge=(0, 1, 0, 1),
                   options=(0, 1, 2, 7),
                   sumset=(1, 2, 4, 8, 16),
                   partition=((0, 3), (1, 2), (4, 5)),
                   variance=(2, 2, Q(40, 81)))
    def interrupt(d):
        s, l, a, b, delta, r, cost = d['interrupt']
        return allocation(s, l, a, b, delta)[:2] == (r, cost)
    def padding(d):
        m, n, p, total = d['padding']
        return p*m*m >= 8*n and total == 2*(n+p)+1
    def basis(d):
        v = d['basis']
        return difference(0, v) == pfaff(v) == 1
    def shift(d):
        left = d['shift']
        return max(sum((x in left) != (4+(x+i)%4 in left)
                       for x in range(4)) for i in range(4)) == 4
    def projection(d):
        tag, a, b = d['projection']
        return tag*a == 4*b
    def edge(d):
        x, y, j, mask = d['edge']
        return (x ^ y) == 1 << j and (x & mask) != (y & mask)
    def square(d):
        return reduce(xor, d['options']) == 4
    def sumset(d):
        v = d['sumset']
        return len({x ^ y for x, y in combinations(v, 2)}) == comb(len(v), 2)
    def partition(d):
        return sorted(i for s in d['partition'] for i in s) == list(range(6))
    def variance(d):
        x, y, v = d['variance']
        return (9+x)*(9+y) == 81*(1+v)
    tests = dict(interrupt=interrupt, padding=padding, basis=basis, shift=shift,
                 projection=projection, edge=edge, options=square, sumset=sumset,
                 partition=partition, variance=variance)
    changes = {
        'overcharge': ('interrupt', witness['interrupt'][:-1]+(20,)),
        'lost gate': ('padding', (32, 1024, 8, 2064)),
        'dependent tuple': ('basis', (1, 2, 4, 7)),
        'worse cut': ('shift', (0, 1, 4, 6)),
        'missing projection': ('projection', (3, 16, 16)),
        'irrelevant bit': ('edge', (0, 1, 0, 2)),
        'pair corruption': ('options', (0, 1, 2, 3)),
        'two-sum collision': ('sumset', (1, 2, 4, 7, 16)),
        'overlap': ('partition', ((0, 3), (1, 2), (4, 3))),
        'forgot cross term': ('variance', (2, 2, Q(4, 9)))}
    cases = {name: (key, dict(witness, **{key: val}))
             for name, (key, val) in changes.items()}
    # The edge negative control must keep the directed edge fixed and change
    # only the mask. Otherwise it tests malformed endpoints instead.
    check(changes['irrelevant bit'][1][:-1] == witness['edge'][:-1], 'fixed endpoints')
    for key, value in changes.values():
        check(len(value) == len(witness[key]), 'same arity')
        check(sum(a != b for a, b in zip(value, witness[key])) == 1, 'single edit')
    return witness, tests, cases


def main():
    # Pin complete replay traces in addition to the algebraic invariants.
    expected = {
        accounts: '11d271efa863bcfa86ccea0afeb0f19122f4e2a6b46704f0871074e5ead22ec8',
        game: 'dab6e44ca401e2798c0ad4fce5e653e105a1f75acba3a5993977f472c93ea29d',
        forms: '1e73ac6b9334e089b5547777ab7cb2d491ae7d47573a90ce3ebf58787c50d125',
        cuts: 'aecd6a4a91f82004b006d60fe47e244c3470b4f0c52cd2ac29a7c06915e43d6a',
        profiles: '552cec52a3826c9d3ede5130923ba2467ad694700e4e21f33b3f4da7386ade16',
        spines: 'c23ea7847418c63f7ce7562493e69bfb5568726d7a9a19ff7de6d2e48cb5a52a',
        exposure: 'aa5d6401613e0ac7afa26f4afbf99deb3ca78a43daff93f14dea660cf6b82406',
        threshold: 'a6550e081a55ac5ca12a058456c33189e432ec1afb3e7ef9053eb2505a7d600b',
        footprint: '8381e741873fd7158d3d7ebc406751cecbc9d51683f23a945f48d664c8c730a5'}
    for func, digest in expected.items():
        trace = func()
        check(sha256(repr(trace).encode()).hexdigest() == digest, func.__name__)
        print(func.__name__, len(trace), 'OK')
    original, tests, cases = data_checks()
    for name, predicate in tests.items():
        check(predicate(original), name)
    for label, (name, case) in cases.items():
        check([n for n, pred in tests.items() if not pred(case)] == [name], label)
    print('targeted', len(cases), 'OK')


if __name__ == '__main__':
    main()
