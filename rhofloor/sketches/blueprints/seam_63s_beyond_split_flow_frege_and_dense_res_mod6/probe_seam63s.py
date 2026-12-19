"""Finite, exact counterchecks for Seam 63S. No repository dependencies."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def words(p, n):
    return product(range(p), repeat=n)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def rank(rows, p):
    pivots = {}
    for v in rows:
        v = tuple(x % p for x in v)
        for i in sorted(pivots):
            v = tuple((x - v[i] * y) % p for x, y in zip(v, pivots[i], strict=True))
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            inv = pow(v[i], -1, p)
            pivots[i] = tuple(x * inv % p for x in v)
    return len(pivots)


def section(x):
    return min(x, 2), max(0, x - 2), 0


def triangle(x, alpha, shift):
    # Two outgoing and one incoming edge. Layer one carries the unit.
    y = list(map(section, x))
    error = (x[0] - x[1] + x[2] - 1) % 5
    c = [(int(i == 1) - y[0][i] + y[1][i] - y[2][i] + alpha[i] * error) % 5
         for i in range(3)]
    z = ((shift + c[0]) % 5, (shift - c[2]) % 5, shift)
    return y, z


def flow_ok(record):
    x, alpha, shift, y, z = record
    exact = ((0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 1, 0), (2, 2, 0))
    if y != [exact[t] for t in x] or z[2] != shift:
        return False
    if any(t not in range(5) for t in z):
        return False
    totals = [sum(row) for row in y]
    error = dot((1, -1, 1), totals) - 1
    return all((dot((1, -1, 1), col) + z[i] - z[i-1] - int(i == 1)
                - alpha[i] * error) % 5 == 0 for i, col in enumerate(zip(*y)))


def flows():
    counts = [0] * 5
    for a, b in words(5, 2):
        alpha = (a, b, (1 - a - b) % 5)
        for x in words(5, 3):
            for shift in range(5):
                y, z = triangle(x, alpha, shift)
                need(flow_ok((x, alpha, shift, y, z)), "triangle boundary or section")
                counts[shift] += 1
        for slope in alpha:
            for off in range(5):
                vals = [(slope * t + off) % 5 for t in range(5)]
                need(len(set(vals)) == (5 if slope else 1), "affine visibility")
                if slope:
                    need(vals.count(4) == 1, "missing separating label")
    need(counts == [3125] * 5, "all triangle fibers")
    for a, u, edit, j in product(range(2), range(6), range(2), range(6)):
        old = (3 * a + 2 * u) % 6
        new = (old + edit) % 6
        x, z, y = old == j, old == (j-1) % 6, new == j
        need(x == (a == j % 2 and (2 * u - j) % 3 == 0), "pretest residue")
        need((edit or x or not y) and (edit or not x or y)
             and (not edit or not y or z) and (not edit or y or not z), "four clauses")
        need(y == (z if edit else x), "whole equivalence")
        if a == 0 and j == 1:
            need(not x, "killed odd test")
    return sum(counts)


def gaps():
    total = 0
    for v in range(1, 12):
        for u in range(1, v+1):
            for g in (1, 2):
                j = (u+1)//2
                fail = 0
                for points in combinations(range(1, v+1), u):
                    padded = (0,) + points + (v+1,)
                    ds = [y-x for x, y in zip(padded, padded[1:])]
                    good = [i for i in range(u) if min(ds[i:i+2]) > g]
                    if not good:
                        need(sum(x <= g for x in ds) >= j, "short gap cover")
                        fail += 1
                    for start in (0, 1):
                        bits = [start]
                        for pos in range(1, v+1):
                            bits.append(bits[-1] ^ int(pos in points))
                        need(bits == [(sum(t <= i for t in points)+start) % 2
                                      for i in range(v+1)], "prefix history")
                        if good:
                            need(min(bits.count(0), bits.count(1)) > g, "toggle dwell")
                    total += 1
                need(fail <= comb(u+1, j) * g**j * comb(v-j, u-j), "composition bound")
    need(total == 8166, "gap domain")
    cube = tuple(words(2, 3))
    masks = [7, 6, 4, 0, 2, 3, 7]
    walsh = [tuple((-1)**dot(cube[i], x) for x in cube) for i in masks]
    singles = [tuple(1 for x in cube)] + [tuple((-1)**x[i] for x in cube) for i in range(3)]
    need(rank(singles + walsh, 3) == 7, "outer quotient dimension")
    cells = 0
    for code in range(1, 256):
        cell = [x for i, x in enumerate(cube) if (code >> i) & 1]
        rows = [tuple(a ^ b for a, b in zip(x, cell[0])) for x in cell]
        dim = rank(rows, 2)
        kernel = [v for v in cube if len({dot(v, x) % 2 for x in cell}) == 1]
        need(len(kernel) == 2**(3-dim) and len(cell) <= 2**dim, "advice cell")
        cells += 1
    need(cells == 255, "all advice cells")
    return total, cells


def budget(h):
    m = h - 2
    g = [2**j - 1 for j in range(m+1)]
    weights = [2**(m-j) + (2**(m-j-1) if j < m else 0) for j in range(1, m+1)]
    s = 1 + Q(1, 1 + g[m] + g[m-1])
    return s, [v * (s-1) for v in g], weights


def budget_ok(item):
    s, u, weights = item
    m = len(weights)
    if m < 1 or len(u) != m+1 or u[0] != 0 or min(weights) <= 0:
        return False
    columns = [0] * (m+1)
    columns[m] = 1
    columns[m-1] += 1
    for j, y in enumerate(weights, 1):
        columns[j] -= y
        columns[j-1] += 2*y
        if s+2*u[j-1]-u[j] != 1:
            return False
    return (not any(columns[1:]) and s+u[-1]+u[-2] == 2
            and s*(1+sum(weights)) == 2+sum(weights))


def prices():
    for h in range(3, 43):
        need(budget_ok(budget(h)), "free stage columns")
    need([budget(h)[0] for h in (3, 4, 5)] == [Q(3, 2), Q(6, 5), Q(12, 11)], "bases")
    s, a = Q(19, 14), Q(1, 14)
    lhs = (3*s-a, s+6*a, -s+5*a, -s+2*a, -a)
    w = (Q(5, 14), 0, Q(1, 14), 0, 0)
    need(dot(w, (3, 1, -1, -1, 0)) == 1 and dot(w, (-1, 6, 5, 2, -1)) == 0,
         "LaneS free columns")
    need(dot(w, lhs) == s, "LaneS attained cost")
    need(tuple(y-x for x, y in zip(lhs, (4, 2, -1, -1, 0)))
         == (0, Q(3, 14), 0, Q(3, 14), Q(1, 14)), "LaneS five slacks")
    for d in (2, 10, 200):
        z0 = (d+1)*(d+2)+d+1
        k = 10**6*(z0+2*d+1)
        e = Q(1, 100*k*k)
        z = z0*e
        need(4*k*k*e == Q(1, 25), "exact short tree price")
        need(10*z < Q(1, 2), "inner scale")
        need(k*e/300 > 20*z and e/10 + 2*z < 4*z, "partner and collision prices")
        for i in range(d+1):
            mass = 1-(d+1-i)*(d+2)*e-d*e
            need(mass - (1-z) == (1+i*(d+2))*e, "winner margin")
            need(mass - (1-(d+2-i)*(d+2)*e) == 2*e, "core entropy margin")
    return 40


def supports(coef):
    return tuple(tuple((i, c % p) for i, c in enumerate(coef) if c % p)
                 for p in (2, 3))


def crt():
    count = 0
    truth = 0
    for arity in range(1, 5):
        for coef in words(6, arity):
            ss = supports(coef)
            for p, row in zip((2, 3), ss):
                ref = tuple((i, coef[i] % p) for i in range(arity)
                            if coef[i] in ({1, 3, 5} if p == 2 else {1, 2, 4, 5}))
                need(row == ref, "ordered prime coordinates")
            count += 1
            if arity == 3:
                for x in words(6, 3):
                    val = dot(coef, x)
                    residues = tuple(sum(c * x[i] for i, c in row) % p
                                     for p, row in zip((2, 3), ss))
                    need(residues == (val % 2, val % 3), "CRT evaluation")
                    truth += 1
    need((count, truth) == (1554, 46656), "all tuple lengths")
    census = [0] * 4
    for mask in range(64):
        accept = {i for i in range(6) if (mask >> i) & 1}
        bits = [any((i in accept) != ((i+step) % 6 in accept) for i in range(6))
                for step in (3, 2)]
        census[bits[0]+2*bits[1]] += 1
        pieces = {tuple(i % p for p, keep in zip((2, 3), bits) if keep) for i in accept}
        for v in range(6):
            key = tuple(v % p for p, keep in zip((2, 3), bits) if keep)
            need((key in pieces) == (v in accept), "essential projection only")
    need(census == [2, 2, 6, 54], "64 table census")
    return count, truth, census


def guards(p):
    # Original positions 0..95. Two independent inclusion bits per pair.
    # The first member of each block of four is fully sampled.
    records = []
    for i in range(96):
        h, t = divmod(i, 4)
        x, y = divmod(h, p)
        # For p=2 and 3 the light sum cycles evenly in each full block.
        records.append((i, t in (0, 1), t in (0, 2), x % p, y))
    return records


def winners(p, data, core):
    return {i for i, sx, sy, x, y in data if sx and sy and (core+x+y) % p == 0}


def bounds(mu, hits, omissions):
    return 2*hits >= mu and 8*omissions <= mu


def guard_checks():
    summary = []
    for p in (2, 3):
        data = guards(p)
        mu = Q(96, 4*p)
        for core in range(p):
            expected = {4*h for h in range(24) if (h//p + h % p) % p == -core % p}
            got = winners(p, data, core)
            need(got == expected and len(got) == mu, "original winners per core")
            for i in range(96):
                lost = len(got & {i})
                need(bounds(mu, len(got), lost), "one prelisted omission")
            need(not bounds(mu, len(got), len(got)), "adaptive omissions attack")
            summary.append(len(got))
        for u in range(5):
            # Exact positive and negative moments against a Bernoulli pattern.
            a = Q(1, 5**u)
            for t in (Q(1, 2), Q(2)):
                exact = sum(comb(4, j)*a**j*(1-a)**(4-j)*t**j for j in range(5))
                need(exact == (1+a*(t-1))**4, "moment")
            # exp(a/100) <= 1/(1-a/100)
            lower = 1-Q(48, 100)*a
            need((1-a/2)/(1-a/100) <= lower, "lower tail multiplier")
            need((1-lower)/a == Q(12, 25), "lower exponent")
            upper = 1+Q(103, 100)*a
            need((1+a)/(1-a/100) <= upper, "upper tail multiplier")
            need((upper-1)/a == Q(103, 100), "upper exponent")
    need(summary == [12, 12, 8, 8, 8], "both orientations")
    domain = set()
    for mu in range(1, 33):
        for h in range(mu+2):
            for lost in range(h+1):
                domain.add((mu, h, lost))
                need(bounds(mu, h, lost) == (h >= Q(mu, 2) and lost <= Q(mu, 8)),
                     "tight threshold")
    need(domain == {(m, h, j) for m, h, j in product(range(1, 33), range(34), range(34))
                    if j <= h <= m+1}, "threshold domain")
    return tuple(summary)


def omissions(start, paths):
    return set().union(*(start - path for path in paths))


def endpoint_check():
    whole = set(range(4))
    endpoints = [whole - {i} for i in whole]
    need(omissions(whole, endpoints) == whole, "early omissions persist")
    counts = [0, 0]
    for codes in product(range(8), repeat=4):
        live = {0, 1, 2}
        lines = [{i for i in live if (c >> i) & 1} for c in codes]
        frequent = [x for x in live if sum(x in y for y in lines) >= 2]
        if not frequent:
            counts[0] += 1
            need(any(omissions(live, pair) == live for pair in product(lines, repeat=2)),
                 "endpoint certificate")
        else:
            counts[1] += 1
    need(counts == [125, 3971], "all segment words")
    return counts


def project(x, free):
    return tuple(x[i] if i in free else 0 for i in range(len(x)))


def stitch(u, v, free, other, outside, tol):
    if sum(u[i] != v[i] for i in free & other) > tol:
        return None
    return tuple(a if i in free else b if i in other else outside[i]
                 for i, (a, b) in enumerate(zip(u, v, strict=True)))


def span(basis, p):
    return {tuple(dot(a, col) % p for col in zip(*basis)) for a in words(p, len(basis))}


def geometry():
    result = []
    for p in (2, 3):
        common = [(1, 1, 1, 1, 0, 0, 0), (0, 1, 0, 1, 1, 1, 0)]
        tag = (0, 0, 0, 0, 0, 0, 1)
        core = span(common, p)
        need(rank(core, p) == 2 and len(core) == p**2, "dense common span")
        need(min(sum(bool(v) for v in x) for x in core if any(x)) == 4,
             "dense code distance")
        slots = [x for x in sorted(core) if any(x)] * 3
        for i in range(3):
            for basis in combinations(sorted(core), i):
                in_space = [x for x in slots if rank((*basis, x), p) == rank(basis, p)]
                need(2*len(in_space) <= len(slots)*rank(basis, p), "stopped density")
        held = span([*common, tag], p)
        incoming = [tuple(x) for x in words(p, 7) if all(dot(x, b) % p == 0 for b in common)]
        fibers = [{x for x in incoming if x[-1] == value} for value in range(p)]
        need(all(len(a) == p**4 for a in fibers) and not set.intersection(*fibers),
             "incompatible but realizable")
        need(all(dot(x, y) % p == 0 for x in incoming for y in slots), "shared deaths")
        free = {0, 1, 2, 3, 4}
        other = {1, 2, 3, 4, 5}
        checks = 0
        stitched = set()
        for u, v, z in product(sorted(core), sorted(core), range(p)):
            outside = (0,)*6 + (z,)
            value = stitch(u, v, free, other, outside, 1)
            if sum(u[i] != v[i] for i in (1, 2, 3, 4)) >= 2:
                need(value is None, "intersection mismatch")
            else:
                need(value == (*u[:5], v[5], z), "oriented stitch")
                stitched.add(value)
            checks += 1
        need(stitched == held and rank(stitched, p) == 3, "shared erasure price")
        need(rank(held | core, p)-rank(core, p) == 1, "purchased quotient")
        q = len(fibers)
        diagonal = q * len(slots)
        off = sum(len(slots) for i, j in product(range(q), repeat=2) if i != j)
        need(diagonal**2 == len(slots) * (diagonal + off), "sharp ordered collision")
        result.append((len(slots), checks, off))
    need(result == [(9, 32, 18), (24, 243, 144)], "geometry totals")
    return result


def certificate_check():
    # Four overlapping prisms. A sampled site can erase several coordinates.
    prisms = ({0, 1, 2}, {1, 2, 3}, {3, 4, 5}, {4, 5, 6})
    universe = set(range(7))
    cases = 0
    for code in range(128):
        sample = {i for i in universe if code >> i & 1}
        remain = set().union(*(a for a in prisms if a.isdisjoint(sample)))
        for x in universe - remain:
            need(all(a & sample for a in prisms if x in a), "erasure requires all prisms")
        for p in (2, 3):
            # W is chosen after seeing which coordinates survive.
            held = (1,)*7
            all_rows = [(1, 1, 1, 0, 0, 0, 0), (0, 0, 1, 1, 1, 1, 1),
                        (1, 0, 1, 0, 1, 0, 1), (0, 1, 1, 1, 1, 0, 0)]
            chooser = min(all_rows, key=lambda row: (sum(project(row, remain)), row))
            difference = span((held, chooser), p)
            corrected = {}
            for row in all_rows:
                for lift in sorted(difference):
                    error = {i for i in remain if lift[i] != row[i]}
                    if len(error) <= 1:
                        corrected[row] = tuple(lift[i] if i in error else row[i]
                                               for i in range(7))
                        break
            base = [held]
            for lifted in corrected.values():
                old = [project(x, remain) for x in base]
                if rank([*old, project(lifted, remain)], p) > rank(old, p):
                    base.append(lifted)
            need(len(base) <= 2, "post-sample lift rank")
            for row in corrected:
                lifts = span(base, p)
                chosen = min(lifts, key=lambda x: (sum(x[i] != row[i] for i in remain), x))
                diff = {i for i in universe if row[i] != chosen[i]}
                need(len(diff & remain) <= 1, "sparse lift residual")
                marks = set()
                for i in diff - remain:
                    prism = next(a for a in prisms if i in a)
                    marks.add(min(sample & prism))
                need(marks <= sample and 27*len(marks) >= len(diff)-1, "certificate overlap")
            cases += 1
    need(cases == 256, "all sample patterns")
    # A threshold of two realized branches. Positive histories only.
    slots = ({0, 1}, {1, 2}, {0, 2}, {3, 4})
    rate = Q(1, 16)
    threshold = 2
    crossing = 3

    def tree(known, allowed, tilt):
        if len(known) >= crossing:
            return Q(1)
        total = Q(0)
        for row in slots:
            new = row - known
            if new and new <= allowed:
                total += Q(2, threshold) * tilt**len(new) * tree(known.union(row), allowed, tilt)
        return total

    expected = Q(0)
    for bits in words(2, 5):
        sample = {i for i, bit in enumerate(bits) if bit}
        weight = tree(set(), sample, Q(1))
        if sum(row <= sample for row in slots) >= threshold:
            need(weight >= 1, "terminal cover")
        expected += rate**len(sample)*(1-rate)**(5-len(sample))*weight
    tilted = tree(set(), set(range(5)), 4*rate)
    need(expected == tree(set(), set(range(5)), rate), "positive histories multiply")
    need(expected*4**crossing <= tilted < 1, "tilted certificate bound")
    need((expected, tilted) == (Q(51, 32768), Q(15, 128)), "exact tree weights")
    return cases, str(expected), str(tilted)


def data_checks():
    """Trusted witness, named obligations and one-coordinate corruptions."""
    x, alpha = (4, 1, 2), (2, 2, 2)
    y, z = triangle(x, alpha, 3)
    free, other = {0, 1, 2}, {1, 2, 3}
    u, v, outside = (1, 2, 0, 0, 0), (0, 2, 1, 2, 0), (0, 0, 0, 0, 1)
    w = {
        "lift": (x, alpha, 3, y, z),
        "prime2": supports((3, 1, 2, 4, 0, 5))[0],
        "prime3": supports((3, 1, 2, 4, 0, 5))[1],
        "stage": budget(4),
        "core2": winners(2, guards(2), 1),
        "core3": winners(3, guards(3), 2),
        "lower": (8, 4, 0), "upper": (8, 8, 1),
        "deleted": omissions({1, 2, 3}, [{2, 3}, {1, 3}]),
        "stitch": stitch(u, v, free, other, outside, 1),
        "pair": (3, 24, 144),
        "bound": (27, 1, 28),
    }
    checks = {
        "lift": lambda d: flow_ok(d["lift"]),
        "prime2": lambda d: d["prime2"] == ((0, 1), (1, 1), (5, 1)),
        "prime3": lambda d: d["prime3"] == ((1, 1), (2, 2), (3, 1), (5, 2)),
        "stage": lambda d: budget_ok(d["stage"]),
        "core2": lambda d: d["core2"] == {4*i for i in range(24) if (i//2+i) % 2 == 1},
        "core3": lambda d: d["core3"] == {4*i for i in range(24) if (i//3+i) % 3 == 1},
        "lower": lambda d: bounds(*d["lower"]),
        "upper": lambda d: bounds(*d["upper"]),
        "deleted": lambda d: d["deleted"] == {1, 2},
        "stitch": lambda d: d["stitch"] == (1, 2, 0, 2, 1),
        "pair": lambda d: d["pair"][2] == d["pair"][0]*(d["pair"][0]-1)*d["pair"][1],
        "bound": lambda d: 27*d["bound"][1] >= d["bound"][2]-1 == d["bound"][0],
    }
    mutations = {}

    def damage(name, key, value):
        item = deepcopy(w)
        item[key] = value
        mutations[name] = (key, item)

    damage("vertical charge", "lift", (x, alpha, 3, y, ((z[0]+1) % 5, *z[1:])))
    damage("erase odd", "prime2", w["prime2"][1:])
    damage("interchange weights", "prime3", ((1, 1), (2, 1), (3, 2), (5, 2)))
    damage("lose previous stage", "stage", (Q(6, 5), [0, Q(1, 5), Q(3, 5)], [2, 1]))
    damage("binary core change", "core2", winners(2, guards(2), 0))
    damage("ternary core change", "core3", winners(3, guards(3), 0))
    damage("miss lower", "lower", (8, 3, 0))
    damage("exceed upper", "upper", (8, 8, 2))
    damage("forget endpoint", "deleted", {2})
    damage("reverse seam", "stitch", (1, 2, 1, 2, 1))
    damage("omit erasure", "stitch", w["stitch"][:-1] + (0,))
    damage("unordered pair", "pair", (3, 24, 72))
    damage("reuse certificate", "bound", (27, 0, 28))
    for label in ("reverse seam", "omit erasure"):
        trial = mutations[label][1]["stitch"]
        need(sum(x != y for x, y in zip(trial, w["stitch"], strict=True)) == 1,
             "single damaged coordinate")
    return w, checks, mutations


def main():
    for test in (flows, gaps, prices, crt, guard_checks, endpoint_check, geometry,
                 certificate_check):
        print(test.__name__, test())
    witness, checks, mutations = data_checks()
    for label, predicate in checks.items():
        need(predicate(witness) is True, "witness " + label)
    for label, (key, item) in mutations.items():
        first = next((name for name, test in checks.items() if not test(item)), None)
        need(first == key, "mutation " + label)
    need((len(checks), len(mutations)) == (12, 13), "mutation census")
    print("PASS 63S", len(checks), len(mutations))


if __name__ == "__main__":
    main()
