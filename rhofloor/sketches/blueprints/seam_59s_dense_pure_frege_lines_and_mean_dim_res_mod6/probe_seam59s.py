#!/usr/bin/env python3
"""Seam 59S finite certificates. All checks run in both Python modes."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations, product
from math import comb


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def words(p, r):
    return product(range(p), repeat=r)


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for i in range(len(v)):
            x = v[i]
            if x:
                if i not in pivots:
                    pivots[i] = [y * pow(x, -1, p) % p for y in v]
                    break
                v = [(a - x*b) % p for a, b in zip(v, pivots[i], strict=True)]
    return len(pivots)


def boundary(edges, values, n):
    out = [0]*n
    for (i, j), z in zip(edges, values, strict=True):
        out[i] += z
        out[j] -= z
    return tuple(x % 5 for x in out)


def routing():
    # Revisit the 58S prism fixture with every horizontal and vertical column.
    base = list(combinations(range(4), 2))
    edges = [(3*u+i, 3*v+i) for u, v in base for i in range(3)]
    edges += [(3*u+i, 3*u+(i+1) % 3) for u in range(4) for i in range(3)]
    lifted = []
    columns = []
    for j, (x, y) in enumerate(edges):
        if j < 18:
            a, b = 12+j, 30+j
            lifted.extend(((x, a), (b, a), (b, y)))
            columns.append((1, -1, 1))
        else:
            lifted.append((x, y))
            columns.append((1,))
    check((len(lifted), len(set(lifted))) == (66, 66), "lifted edge census")
    # Charge travels from the first new site through a reversed link to site 3.
    shift = [0]*66
    shift[1:3] = [-1, 1]
    offset = tuple(1 if i == 12 else 4 if i == 3 else 0 for i in range(48))
    check(boundary(lifted, shift, 48) == offset, "independent charge")
    touched = Counter()
    for j in range(30):
        for z in range(1, 5):
            v = [0]*30
            v[j] = z
            delta = [w*s for w, signs in zip(v, columns, strict=True) for s in signs]
            got = boundary(lifted, [x+y for x, y in zip(shift, delta, strict=True)], 48)
            target = boundary(edges, v, 12) + (0,)*36
            check(got == tuple((x+y) % 5 for x, y in zip(target, offset, strict=True)),
                  "transport every basis column")
            start = 3*j if j < 18 else 54+j-18
            check((delta[start], sum(map(abs, delta))) == (z, z*(3 if j < 18 else 1)),
                  "support of transported column")
            touched[j] += 1
    check(touched == {j: 4 for j in range(30)}, "all 30 columns")
    # Endpoint bunches of disjoint hidden edges use disjoint subdivision vertices.
    links = {i: ((u, 4+i), (4+i, 10+i), (10+i, v)) for i, (u, v) in enumerate(base)}
    bunch = {x: [link for path in links.values() for link in path if x in link]
             for x in range(4)}
    def zone(i):
        u, v = base[i]
        return set(sum(bunch[u] + [links[i][1]] + bunch[v], ()))
    pairs = [(i, j) for i, j in combinations(range(6), 2) if not set(base[i]) & set(base[j])]
    check(pairs == [(0, 5), (1, 4), (2, 3)], "disjoint pairs")
    check([(len(zone(i)), zone(i) & zone(j)) for i, j in pairs] == [(8, set())]*3, "arms")
    return len(lifted), len(touched), sum(touched.values()), len(pairs)


def cube():
    edges = [(i, i ^ d) for i in range(8) for d in (1, 2, 4) if not i & d]
    incidence = [[int(i == x) - int(i == y) for x, y in edges] for i in range(8)]
    units = [tuple(int(i == j) for i in range(12)) for j in range(12)]
    stars = [[units[i] for i, e in enumerate(edges) if v in e] for v in range(8)]
    check((len(edges), rank(incidence, 5)) == (12, 7), "cube cycle dimension")
    def projected(rows):
        return rank(incidence + rows, 5) - 7
    check([projected(s) for s in stars] == [2]*8, "core restrictions")
    dims = Counter()
    for i, j in combinations(range(8), 2):
        d = projected(stars[i] + stars[j])
        check(d == (3 if (i ^ j) in (1, 2, 4) else 4), "shared modes")
        dims[d] += 1
    check(dims == {3: 12, 4: 16}, "two-core counts")
    check(all(projected([a, b]) == 2 for a, b in combinations(units, 2)), "private directions")
    # Star unaries and all balanced tables, including nonzero shifts.
    fibers = list(words(5, 2))
    for p in (2, 3):
        for c in range(5):
            triple = [(x, y, (c-x+y) % 5) for x, y in fibers]
            check(triple[17] == (3, 2, (c+4) % 5), "signed port")
            rows = [[1]*25] + [[int(w[i] == a) for w in triple]
                               for i in range(3) for a in range(1, 5)]
            basis = [[int(i == j) for i in range(25)] for j in range(25)]
            check((rank(rows, p), rank(rows+basis, p)) == (13, 25), "star quotient")
    strand = [tuple(int(i == j) for i in range(4)) for j in range(4)]
    check(all(rank([[1]*4, a, b], 5) == 3 for a, b in combinations(strand, 2)),
          "parallel correction")
    check(rank([[1, 1], [1, 0], [0, 1]], 5) == 2, "two-strand obstruction")
    # Freezing x in x=y-z creates different through-row ranks.
    check([rank([[int(y == 0 and (y-x) % 5 == 0) for y in range(5)]], 3)
           for x in range(5)] == [1, 0, 0, 0, 0], "specialization depends on value")
    return len(edges), tuple(sorted(dims.items())), len(fibers)


def gap():
    # Two positive branches with different kernel. The split coset yields a negative cell.
    # Leaf 0 fixes a=0, leaf 1 fixes a=b. Joint parity moments are listed in dual order.
    law = {(0, 0): 1, (0, 1): F(1, 32), (1, 0): 1, (1, 1): F(1, 32)}
    def inverse(coeff, x):
        return sum(value*(-1)**(s*x[0]+t*x[1]) for (s, t), value in coeff.items()) / F(4)
    truncated = dict(law)
    truncated[1, 1] = 0
    first = [inverse(truncated, w) for w in words(2, 2)]
    check(first == [F(x, 128) for x in (65, 63, 1, -1)], "coset split")
    second = [F(int(a == b), 2) for a, b in words(2, 2)]
    signed = [F(x+4*y, 5) for x, y in zip(first, second, strict=True)]
    check(signed == [F(x, 640) for x in (321, 63, 1, 255)], "adaptive mixture")
    check((sum(signed[:2]), sum(signed[2:])) == (F(3, 5), F(2, 5)), "exact marginal")
    for weights, expected in ((first, {0, 1}), (signed, {0, 1, 3})):
        good = {i for i, value in enumerate(weights) if value > F(1, 20)}
        check(good == expected, "support threshold")
        for axis in (0, 1):
            for v in (0, 1):
                block = {i for i in range(4) if (i >> axis) & 1 == v}
                check(block == {i for i, w in enumerate(words(2, 2)) if w[1-axis] == v},
                      "projection axis")
                check((sum(weights[i] for i in block) > F(1, 20)) == bool(good & block),
                      "forget and extend")
    error, floor = F(1, 2**30), F(1, 2*5**3*6**3)
    ratio = (2+6**3)*error*2/floor
    check(ratio == F(218*108000, 1073741824), "gap ratio")
    check((ratio < 1, ratio*64 > 1) == (True, True), "gap sizes")
    return tuple(int(x*128) for x in first), tuple(int(x*640) for x in signed)


def replay():
    prices = 0
    for m in range(1, 35):
        s = 1 + F(1, 2**m + 2**(m-1) - 1)
        # Propagate tight scans from first-layer cost, independently of closed forms.
        previous = F(0)
        for j in range(1, m+1):
            stored = s + 2*previous - 1
            purchase_cap = 1 - (2**(j-1)-1)*(s-1)
            check(purchase_cap + previous == 1, "actual prior payment")
            check(stored == (2**j-1)*(s-1), "scan value")
            prices += 1
            if j == m:
                check(s + previous + stored == 2, "segment bill")
            previous = stored
    check((prices, F(3, 2)*(2-F(6, 5))) == (595, F(6, 5)), "pure prices")
    for u, x, a in ((0, F(32, 19), F(1, 19)), (1, F(38, 25), F(2, 25))):
        rows = [(3+u, -1, 5+u), (1, 6, 2), (-1, 5, -1), (-1, 2, -1), (0, -1, 0)]
        slacks = [c-i*x-j*a for i, j, c in rows]
        check(slacks == [0, 0, (8-5*u)*F(1, 19+6*u), (11-2*u)*F(1, 19+6*u), a], "quota primal")
        dual = [6*r+s for r, s in zip(rows[0], rows[1], strict=True)]
        check((dual, F(dual[2], dual[0])) == ([19+6*u, 0, 32+6*u], x), "quota dual")
    clauses = wraps = 0
    for q in (2, 3, 6):
        for phase, bit, j in product(range(q), range(2), range(q)):
            e = bool(bit)
            x, z = phase == j, phase == (j-1) % q
            for y in (False, True):
                ok = all((e or x or not y, e or not x or y,
                          not e or not y or z, not e or y or not z))
                check(ok == (y == ((phase+bit) % q == j)), "append table")
                clauses += 1
            wraps += int(bit and phase == q-1 and j == 0)
    check((clauses, wraps) == (196, 3), "all clauses and wraps")
    # A prefix sequence with reversals that sees all four switches in the end.
    support = 0
    path = []
    for i in (0, 2, 0, 1, 3, 0):
        support ^= 1 << i
        path.append(support)
    check(path == [1, 5, 4, 6, 14, 15], "prefix signs")
    table = [[1]*16] + [[(w >> i) & 1 for w in range(16)] for i in range(4)]
    rows = [[(w & mask).bit_count() % 2 for w in range(16)] for mask in path]
    check((rank(table+rows, 3), rank(table+rows, 2)) == (9, 5), "dense quotient")
    for w in range(16):
        parity = 0
        for i, row in zip((0, 2, 0, 1, 3, 0), rows, strict=True):
            parity = (parity + table[i+1][w]) % 2
            check(row[w] == parity, "prefix truth")
    check([int(x or y) for x, y in words(2, 2)] == [0, 1, 1, 1], "literal OR")
    return prices, clauses, wraps, tuple(path)


def cores():
    counts = Counter()
    triples = list(combinations(range(5), 3))
    for mask in range(1, 1024):
        family = [e for i, e in enumerate(triples) if (mask >> i) & 1]
        degree = Counter(t for e in family for j in range(4) for t in combinations(e, j))
        # Break ties toward smaller cores, then lexicographically.
        score = {s: d * 3**len(s) * 2**(3-len(s)) for s, d in degree.items()}
        best = min(score, key=lambda s: (-score[s], len(s), s))
        petals = [tuple(i for i in e if i not in best) for e in family if set(best) <= set(e)]
        check((len(petals), len(set(petals))) == (degree[best], degree[best]), "petal count")
        check({tuple(sorted(best + t)) for t in petals} ==
              {e for e in family if all(i in e for i in best)}, "reconstruct supports")
        check(set(map(len, petals)) == {3-len(best)}, "petal sizes")
        seen = {}
        for t in degree:
            if set(t).isdisjoint(best):
                d = sum(set(t) <= set(e) for e in petals)
                seen[t] = d
                check(d*3**len(t) <= len(petals)*2**len(t), "all codegrees")
        check(seen == {t: degree[tuple(sorted(best+t))] for t in degree
                       if all(i not in t for i in best)}, "domain of codegrees")
        if len(family) >= 4:
            check(len(best) < 3, "proper core")
        counts[len(best)] += 1
    check(counts == {0: 48, 1: 585, 2: 365, 3: 25}, "core census")
    n = 0
    for signs in product((-1, 1), repeat=3):
        for a, b, c in words(6, 3):
            hits = [x for x in range(6) if (signs[0]*a+signs[1]*b+signs[2]*x) % 6 == c]
            root = signs[2]*(c-signs[0]*a-signs[1]*b) % 6
            check(hits == [root], "signed petal root")
            n += 1
    for k in range(2, 81):
        den = 4096*k
        variance = 36*64*sum(comb(k, j)*den**(k-j) for j in range(1, k+1))
        check(variance == 2304*((den+1)**k-den**k), "binomial factor")
        check(variance <= den**k, "uniform variance")
        s = 2 + F(1, 2*k)
        d = 1 - F(1, 2*k)
        check([s-d-F(1, k), s+d] == [1, 3], "sample and low prices")
    return tuple(sorted(counts.items())), n


def crt():
    # Normalized acceptance points over Z/6, including a shift, zero, and nonunits.
    hist = Counter()
    for a, b in words(6, 2):
        supports = [tuple(i for i, x in enumerate((a, b)) if x % p) for p in (2, 3)]
        if not all(supports) or supports[0] == supports[1]:
            kind = "ordinary"
        else:
            kind = "split" if sum(map(len, supports)) == 2 else "nested"
        hist[kind] += 1
        for x, y in words(6, 2):
            accepted = [j for j in range(6) if all(
                (a*(x % p)+b*(y % p)) % p == (j-5) % p for p in (2, 3))]
            check(accepted == [(5+a*x+b*y) % 6], "two prime reconstruction")
    check(hist == {"ordinary": 20, "split": 4, "nested": 12}, "coefficient classes")
    check([(1+2*i) % 2 for i in range(6)] == [1]*6, "hidden endpoint")
    check([(1+2*i) % 3 for i in range(6)] == [1, 0, 2, 1, 0, 2], "visible endpoint")
    # Distinct tails remain private even when the other coordinate was sampled.
    for p in (2, 3):
        pairs = [(1, 0, 0, 1), (0, 1, 0, -1), (0, 0, 1, 1)]
        bought = [(1, 1, 0, 0), (0, 0, 0, 1)]
        check(rank(pairs + bought, p) == 4, "private tail span")
        check(rank(pairs + [(0, 0, 0, 1)], p) == 4, "no sampled tail")
        check(rank([row[:2] for row in pairs], p) == 2, "private tail removed")
    return tuple(sorted(hist.items())), 6**4


def pack(edges, cap):
    guards = set()
    loads = Counter()
    kept = []
    for i, j in edges:
        if i not in guards and loads[j] < cap:
            kept.append((i, j))
            guards.add(i)
            loads[j] += 1
    return kept, guards, {j for j in loads if loads[j] == cap}


def packing():
    universe = list(product(range(3), repeat=2))
    counts = Counter()
    for mask in range(1, 512):
        edges = [e for t, e in enumerate(universe) if mask >> t & 1]
        kept, guards, full = pack(edges, 2)
        check((len(kept), max(Counter(j for _, j in kept).values()) <= 2) == (len(guards), True),
              "capacity and distinct guards")
        check(all(i in guards or j in full for i, j in edges), "maximal packing")
        check(full == {j for j in range(3) if sum(v == j for u, v in kept) == 2},
              "saturated partners")
        counts[len(kept)] += 1
        # On a blocker, record false selected guards and read true full partners' neighborhoods.
        for bits in words(2, 6):
            hit = any(bits[i] and bits[3+j] for i, j in edges)
            check(hit == bool(sum(bits[i]*bits[3+j] for i, j in edges)), "blocker domain")
            if hit:
                continue
            read = guards | {i for i, j in edges if j in full and bits[3+j]}
            neighborhoods = {j: {i for i, v in edges if v == j} for j in full}
            expected = guards.union(*(neighbors for j, neighbors in neighborhoods.items()
                                      if bits[3+j]))
            check(read == expected, "read only saturated true neighborhoods")
            false_guards = {(i, j) for i, j in edges if not bits[i]}
            check(false_guards == set(edges) - {(i,j) for i,j in edges if bits[i]},
                  "guard polarity")
            certified = {(i, j) for i, j in false_guards
                         if i in read or (j in full and not bits[3+j])}
            check(certified == false_guards, "falsity certificate")
    check(pack(universe, 2) == ([(0, 0), (1, 0), (2, 1)], {0, 1, 2}, {0}), "cap equality")
    check(counts == {1: 21, 2: 168, 3: 322}, "packing census")
    # Distinct groups, a repeated partner and reversed index roles at different primes.
    groups = (((0, 2), (1, 2)), ((2, 0),))
    hist = Counter()
    for flags in words(2, 3):
        for vals in words(3, 3):
            for other in words(2, 2):
                wins = [int(not other[j] and any(flags[i] and vals[i] == i for i, _ in group))
                        for j, group in enumerate(groups)]
                check(wins == [int(other[0] == 0 and ((flags[0], vals[0]) == (1, 0)
                                                        or (flags[1], vals[1]) == (1, 1))),
                               int((other[1], flags[2], vals[2]) == (0, 1, 2))], "flag polarity")
                hist[tuple(wins)] += 1
    check((sum(hist.values()), hist[1, 1]) == (864, 11), "two separate groups")
    check(hist == {(0, 0): 671, (1, 0): 121, (0, 1): 61, (1, 1): 11}, "flag histogram")
    return tuple(sorted(counts.items())), tuple(sorted(hist.items()))


def revisits():
    # Four rounds. Round four revisits hits of rounds one AND two, but not three.
    lines = [{1, 7}, {1, 2}, {2, 7}, {2, 3}, {3, 6}, {3, 5}, {7, 8}, {7, 9}]
    memory = set()
    history = []
    for x in (1, 2, 3, 7):
        available = {i for i, s in enumerate(lines) if not s & memory}
        selected = tuple(i for i in sorted(available) if x in lines[i])
        history.append(selected)
        memory.add(x)
    check(history == [(0, 1), (2, 3), (4, 5), (6, 7)], "all retained hits")
    # No common member, yet each short difference allows an averaging hit.
    path = [set(range(6))] + [set(range(6)) - {i, (i+1) % 6} for i in range(6)]
    absent = [path[0]-s for s in path[1:]]
    check((absent[0], absent[-1]) == ({0, 1}, {5, 0}), "oriented endpoints")
    check(([len(s) for s in absent], set.intersection(*path)) == ([2]*6, set()), "reintroductions")
    scores = [sum(i in s for s in path[1:]) for i in path[0]]
    check(scores == [4]*6, "averaged segment")
    # All prices in ten-thousandths of the b-exponent.
    order, high, second, sample, rare = 20020, 9900, 8400, 200, 1800
    qprune, rawprune = 9200, 9950
    size, match, length = 9990, 9785, 9980
    y = 10000+length
    slack = (10000-order+high+sample, 10000-order+second+rare,
             4000-sample-2*rare, 10000-8000-rare, size-sample-match,
             match-length+sample, size-sample-qprune,
             y+size-sample-(10000+second+order-qprune),
             y+10000-(10000+high+order-rawprune))
    check(slack == (80, 180, 200, 200, 5, 5, 590, 550, 10), "nonunit prices")
    return tuple(history), sum(scores), slack


def quotient():
    # Start with one prescribed direction. Three further slots are bought
    # only when the price is charged on dimension increase.
    units = [tuple(int(i == j) for i in range(5)) for j in range(5)]
    dims = []
    for p in (2, 3):
        common = (1, 1, 0, 0, 0)
        start = [common]
        new = start + [units[2]]
        pool = [common, units[2], (1, 1, 1, 0, 0), units[2], units[3], units[3]]
        def left(space):
            return [i for i, x in enumerate(pool) if rank(space+[x], p) != rank(space, p)]
        before, after = left(start), left(new)
        gained = len(before)-len(after)
        cost = rank(new, p)-rank(start, p)
        check((before, after) == ([1, 2, 3, 4, 5], [4, 5]), "ledger")
        check(2*cost < gained <= 2*rank(new, p), "incremental price")
        check(len(after) == 2*(rank(new+[units[3]], p)-rank(new, p)), "stopped equality")
        # Disjoint private edges 2,3 and a joint erasure at 4.
        pairs = [(a, b, c, d) for a, b, c, d in words(p, 4) if a == c]
        check(set(pairs) == {(x, y, x, z) for x, y, z in words(p, 3)}, "shared values")
        joined = [(a, a, b, d, e) for a, b, c, d in pairs for e in range(p)]
        check((len(set(joined)), rank(joined, p)) == (p**4, 4), "stitched dimension")
        delta = rank(joined+new, p)-rank(new, p)
        check((delta, units[4] in joined) == (2, True), "quotient still pays common erasures")
        dims.append(delta)
    hist = Counter()
    for mask in range(64):
        table = {(i, j) for i, j in product(range(2), range(3)) if mask >> (3*i+j) & 1}
        full = (len({i for i, j in table}) == 2, len({j for i, j in table}) == 3)
        hist[full] += 1
        for axis, count, other in ((0, 2, 3), (1, 3, 2)):
            worst = min(F(sum(w[axis] == v for w in table), other) for v in range(count))
            check((worst >= F(1, other)) == full[axis], "uniform opposite prime")
    check(hist == {(False, False): 13, (True, False): 24, (False, True): 2, (True, True): 25},
          "full projections")
    # Unsuccessful demands have empty charge sets. Slots carry their prime.
    sets = [{(1, 2), (2, 3)}, set(), {(1, 2), (2, 2)}, {(1, 2), (2, 3)}]
    loads = Counter(x for s in sets for x in s)
    off = sum(len(x & y) for i, x in enumerate(sets) for j, y in enumerate(sets) if i != j)
    mass, square = sum(loads.values()), sum(v*v for v in loads.values())
    check((len(sets), mass, square, off, mass+off) == (4, 6, 14, 8, 14), "collisions")
    return tuple(dims), tuple(sorted(hist.items())), (mass, square, off)


def main():
    values = []
    for test in (routing, cube, gap, replay, cores, crt, packing, revisits, quotient):
        result = test()
        values.append(result)
        print(test.__name__, result)
    print("PASS 59S", sha256(repr(values).encode()).hexdigest())


if __name__ == "__main__":
    main()
