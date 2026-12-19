#!/usr/bin/env python3
"""Finite checks for Seam 64S. Standard library only, exact arithmetic throughout."""
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb


def need(value, label):
    if not value:
        raise ValueError(label)


def words(p, n):
    return product(range(p), repeat=n)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def plus(x, y, p):
    return tuple((a+b) % p for a, b in zip(x, y, strict=True))


def span(rows, p):
    coords = list(zip(*rows, strict=True))
    return {tuple(dot(col, a) % p for col in coords) for a in words(p, len(rows))}


def rank(rows, p):
    basis = {}
    for row in rows:
        x = list(row)
        for j in range(len(x)):
            value = x[j]
            if not value:
                continue
            if j not in basis:
                scale = pow(value, -1, p)
                basis[j] = [(v*scale) % p for v in x]
                break
            x = [(v-value*u) % p for v, u in zip(x, basis[j], strict=True)]
    return len(basis)


def common(graph, subset):
    return set.intersection(*(graph[i] for i in subset))


def drc():
    # Right vertices really are (line, colored slot), not slot names.
    right = tuple(product(range(4), range(3)))
    graph = [{(y, x) for y, x in right if (2*y+x-i) % 7 < 5} for i in range(7)]
    triples = tuple(combinations(range(7), 3))
    bad = [t for t in triples if len(common(graph, t)) < 3]
    good_sum = bad_sum = best = 0
    for sample in product(right, repeat=2):
        kept = {i for i in range(7) if all(x in graph[i] for x in sample)}
        hits = [t for t in bad if kept.issuperset(t)]
        good_sum += len(kept)
        bad_sum += len(hits)
        target = len(kept)-len(hits)
        for t in hits:
            if kept.issuperset(t):
                kept.remove(t[0])
        need(len(kept) >= target, "delete one demand per bad set")
        need(all(len(common(graph, t)) >= 3 for t in combinations(kept, 3)),
             "all surviving triples")
        best = max(best, len(kept))
    need(good_sum == sum(len(row)**2 for row in graph), "demand first moment")
    need(bad_sum == sum(len(common(graph, t))**2 for t in bad), "bad first moment")
    need(0 < len(bad) < len(triples) and best >= 3, "nontrivial deletion")
    # Compare exponents in L, including the price of changing the pair per column.
    for a, z in product(range(2, 16), (3, 17, 127)):
        o, g = 16*a*8, 16*a*(8+1000*a*z)
        phi = 1000*a*a*z
        need(o < 200*a < 1000*a-1 and g < 40*phi < 50*phi < 60*phi, "rank slacks")
        need(1000*a*(10**6*a*(z+1)) > 300*200*phi, "tilt slack")
    return len(bad), good_sum, bad_sum, best


def project(row, domain):
    return tuple(a if i in domain else 0 for i, a in enumerate(row))


def distance(x, y, domain):
    return sum(x[i] != y[i] for i in domain)


def stitch(u, v, left, right, outside, tolerance):
    if distance(u, v, left & right) > tolerance:
        return None
    return tuple(x if i in left else y if i in right else z
                 for i, (x, y, z) in enumerate(zip(u, v, outside, strict=True)))


def stitch_spec(example):
    u, v, left, right, original, tolerance, result = example
    disagreement = {i for i in left if i in right and u[i] != v[i]}
    if len(disagreement) > tolerance:
        return result is None
    if result is None or len(result) != len(original):
        return False
    return (all(result[i] == u[i] for i in left)
            and all(result[i] == v[i] for i in right-left)
            and all(result[i] == original[i] for i in set(range(len(original)))-left-right))


def fiber_spec(p, fibers):
    # Require the exact indexing, not just an empty total intersection.
    return (len(fibers) == p and all(len(f) == p**2 for f in fibers)
            and all(all(len(x) == 4 and x[3] == i and sum(x[:3]) % p == 0 for x in f)
                    for i, f in enumerate(fibers))
            and all(u.isdisjoint(v) for u, v in combinations(fibers, 2)))


def tag_fibers(p):
    return [{(*x, t) for x in words(p, 3) if sum(x) % p == 0} for t in range(p)]


def geometry():
    tests = choices = 0
    for p in (2, 3):
        need(fiber_spec(p, tag_fibers(p)), "distinct fibers")
        for x, y in product(words(p, 3), repeat=2):
            need(len(span([x, y], p)) == p**rank([x, y], p), "rank by enumeration")
        domain = set(range(6))
        left, right = {0, 1, 2, 3}, {1, 2, 3, 4}
        for x, y, t, tol in product(words(p, 3), words(p, 3), range(p), range(4)):
            u = (t, *x, 0, 0)
            v = (0, *y, (t+1) % p, 0)
            outside = (1, 0, 0, 0, 0, t)
            args = (u, v, left, right, outside, tol)
            need(stitch_spec((*args, stitch(*args))), "all tolerances and private sites")
            tests += 1
        # Each row can independently choose any ordered pair, including a collision
        # of error positions in the intersection. Coordinate 5 is a held direction.
        regions = [domain-{i, 5} for i in range(3, 6)]
        held = (0, 0, 0, 0, 0, 1)
        lists = []
        for k in range(3):
            row = tuple(int(i == k or i >= 3) for i in range(6))
            approx = [project(plus(row, tuple(int(l == j) for l in range(6)), p), region)
                      for region, j in zip(regions, (4, 3, 4), strict=True)]
            options = [row]
            for i, j in permutations(range(3), 2):
                args = (approx[i], approx[j], regions[i], regions[j], row, 2)
                value = stitch(*args)
                need(stitch_spec((*args, value)) and value is not None, "valid choice")
                need(distance(row, value, domain) <= 2, "two error sets")
                options.append(value)
            lists.append(options)
        for rows in product(*lists):
            need(rank([held, *rows], p) == 4, "independent for all ordered selectors")
            choices += 1
    need(tests == 4*(2**7+3**7) and choices == 2*7**3, "geometry domains")
    return tests, choices


PRISMS = ({0, 1, 2}, {1, 2, 3}, {3, 4, 5}, {4, 5, 6})
SITES = set(range(7))


def all_lifts(row, space, remain, radius):
    result = set()
    for candidate in space:
        if distance(row, candidate, remain) <= radius:
            result.add(tuple(candidate[i] if i in remain else x for i, x in enumerate(row)))
    return result


def correction_spec(row, space, remain, radius, result):
    # Independent construction by enumerating the sparse errors, including zero.
    p = max(max(x) for x in space)+1
    possible = {project(x, remain) for x in space}
    candidates = set()
    for r in range(radius+1):
        for sites in combinations(sorted(remain), r):
            for delta in product(range(1, p), repeat=r):
                x = list(row)
                for i, d in zip(sites, delta, strict=True):
                    x[i] = (x[i]+d) % p
                if project(x, remain) in possible:
                    candidates.add(tuple(x))
    return result == candidates


def lifts():
    cases = successes = checks = 0
    rows = [(1, 1, 1, 0, 0, 0, 0), (0, 0, 1, 1, 1, 1, 1),
            (1, 0, 1, 0, 1, 0, 1), (0, 1, 1, 1, 1, 0, 0)]
    held = (1,)*7
    for bits, p in product(words(2, 7), (2, 3)):
        sample = {i for i in SITES if bits[i]}
        free = set().union(*(q for q in PRISMS if not q & sample))
        choose = min(rows, key=lambda x: (sum(x[i] for i in free), x))
        space = span([held, choose], p)
        for radius in (0, 1, 2):
            maps = {}
            for row in rows:
                corrected = all_lifts(row, space, free, radius)
                need(correction_spec(row, space, free, radius, corrected), "complete lift set")
                if corrected:
                    maps[row] = corrected
                successes += len(corrected)
            # Every corrected restriction outside the old span can serve as
            # the new basis. Run every possible such lift, without early exit.
            old = {project(x, free) for x in span([held], p)}
            bases = {x for group in maps.values() for x in group if project(x, free) not in old}
            for basis in sorted(bases) or [held]:
                trial = span([held, basis], p)
                image = {project(x, free) for x in trial}
                for row, group in maps.items():
                    need(all(project(x, free) in image for x in group), "all basis completions")
                    for x in trial:
                        delta = {i for i in SITES if x[i] != row[i]}
                        if len(delta & free) <= radius:
                            marks = {min(sample & q) for i in delta-free
                                     for q in PRISMS if i in q}
                            need(marks <= sample and 27*len(marks) >= len(delta)-radius,
                                 "overlapping certificates")
                            checks += 1
            cases += 1
    need(cases == 768, "sample and radius census")
    need((successes, checks) == (3563, 14909), "exact sparse witness census")
    return cases, successes, checks


def expansion(r, d, y, t):
    return y != t or (r+y) % 6 == (d+t) % 6


def pivot_chain(ys):
    # Both case expansions start at a Boolean pivot, as in (9).
    residues = [0, 1]
    lines = 0
    matches = []
    for i, y in enumerate(ys):
        prior = residues
        residues = [(v+y) % 6 for v in prior]
        context = any(ys[:i])
        for t in range(6):
            marks = [(d+t) % 6 for d in range(2)]
            need(marks[0] != marks[1], "disjoint shifted pivots")
            for d in range(2):
                premise = context or prior[d] == d
                output = context or y != t or residues[d] == marks[d]
                need(premise and output, "propagate on each Boolean pivot")
            lines += 2
            if t or i+1 == len(ys):
                if not context and y == t:
                    matches.append((i, t))
                lines += 1
    first = next((i for i, x in enumerate(ys) if x), len(ys)-1)
    need(matches == [(first, ys[first])], "unique discharged branch")
    table = set(range(6))
    for t in range(6):
        table &= set(range(6))-{t}
        need(len(table) == 5-t, "intersection table")
    return lines + 5*len(ys)


def path_sources(n):
    # Nonpath zero settings are fixed. A literal is (index, polarity).
    out = []
    for i in range(n):
        out.append([(5*i+a, True) for a in range(5)])
        for a in range(1, 5):
            out.append(([(5*(i-1), False)] if i else []) + [(5*i+a, False)])
    return [*out, [(5*(n-1), False)]]


def path_check(n):
    clauses = path_sources(n)
    essential = set()
    for bits in words(2, 5*n):
        failed = [j for j, clause in enumerate(clauses) if
                  all(bool(bits[i]) != sign for i, sign in clause)]
        need(failed, "path boundary consequence")
        if len(failed) == 1:
            essential.add(failed[0])
    need(essential == set(range(5*n+1)), "every path input needed")
    return len(essential)


def derivation():
    for r, y, t, d in product(range(6), range(6), range(6), range(2)):
        value = expansion(r, d, y, t)
        need(value == (y != t or (r-d+y-t) % 6 == 0), "marked expansion")
        need(r != d or value, "local implication")
        if y == t:
            need(not (value and expansion(r, 1-d, y, t)), "disjoint residuals")
    for values in words(6, 3):
        need(pivot_chain(values) == 67, "exact marked cost")
    return 6**3*2, 6**3, path_check(2)

def mixed(pin, pout, u, e):
    values = [int((u+j) % pin == e) for j in range(3)]
    return (values[0]-2*values[1]+values[2]) % pout


def group_ok(pin, pout, tags):
    if pin == pout == 2:
        return False  # This case has to be linearized.
    return all(any(mixed(pin, pout, u+j, e) for j in range(tags-1))
               for u, e in words(pin, 2))


def phase_norm(counts):
    # ζ^2=ζ-1 for ζ a primitive sixth root.
    x = counts[0]-counts[2]-counts[3]+counts[5]
    y = counts[1]+counts[2]-counts[4]-counts[5]
    return x*x+x*y+y*y


def prism_space():
    # Orient each triangle cyclically and links from first triangle to second.
    rows = set()
    for a, b, c, d in words(5, 4):
        left = (a, b, c)
        links = tuple((left[i-1]-left[i]) % 5 for i in range(3))
        right = tuple((d-left[i]) % 5 for i in range(3))
        need(all((right[i]-right[i-1]-links[i]) % 5 == 0 for i in range(3)),
             "second triangle boundary")
        rows.add((*left, *right, *links))
    need(len(rows) == 625, "prism dimension")
    for i in range(9):
        supports = [{j for j in range(9) if w[j]} for w in rows if w[i] == 1]
        need(any(a & b == {i} for a, b in combinations(supports, 2)), "isolating cycles")
    return rows


def private_game():
    need([group_ok(3, 2, t) for t in (2, 3)] == [False, True], "third surviving tag")
    need(mixed(3, 2, 0, 1) == 0, "middle baseline")
    for pin, exact in ((2, (2, -2)), (3, (1, -2, 1))):
        for u, e in words(pin, 2):
            for pout in (2, 3):
                need(mixed(pin, pout, u, e) == exact[(e-u) % pin] % pout, "signed derivative")
    need(group_ok(3, 3, 2) and group_ok(2, 3, 2), "other characteristics")
    for u, e, j in product(range(2), range(2), range(4)):
        need(int((u+j) % 2 == e) == (1+u+j-e) % 2, "binary scalar")
    rows = prism_space()
    need([sum(x[6] == j for x in rows) for j in range(5)] == [125]*5, "uniform link")
    tests = 0
    # The tag indicator is one on one of five equally likely link values.
    for pin, pout, m in ((2, 3, 2), (3, 2, 3), (3, 3, 3)):
        for u, e, c, coeff in product(range(pin), range(pin), range(1, pout), words(pout, m)):
            counts = [0]*6
            for bits in words(2, m):
                z = int((u+sum(bits)) % pin == e)
                phase = ((dot(coeff, bits)+c*z) % pout)*(6//pout)
                counts[phase] += 4**(m-sum(bits))
            need(sum(counts) == 5**m and phase_norm(counts) < 25**m, "private contraction")
            tests += 1
    # A one-group direction with a dependent third answer. Kernel value is
    # transported from a lower score. Enumerate the actual attainable fibers.
    for r, u, e in words(3, 3):
        tuples = set()
        for x, y, z in words(2, 3):
            term = int((u+x+y+z) % 3 == e)
            need(term == int((e-u) % 3 == sum((x, y, z)) % 3), "exact kernel input")
            tuples.add((x, term, x ^ term ^ (r % 2)))
        # Full projection is not required for a lone unsaturated group.
        need(all(sum((a, b, c)) % 2 == r % 2 for a, b, c in tuples), "kernel equation")
        summed = {plus(v, w, 2) for v in tuples for w in tuples}
        need(summed == {(a, b, a ^ b) for a, b in words(2, 2)}, "two-group saturation")
    need(tests == 630, "all prime and coefficient choices")
    return len(rows), tests


def prices(h):
    need(h >= 3, "depth at least three")
    m = h-2
    gs = [0]
    for _ in range(m):
        gs.append(2*gs[-1]+1)
    s = 1+Q(1, 1+gs[m]+gs[m-1])
    return s, tuple(g*(s-1) for g in gs)


def price_spec(h, data):
    s, u = data
    if h < 3 or len(u) != h-1 or u[0] != 0:
        return False
    return (all(s+2*x-y == 1 for x, y in zip(u[:-1], u[1:], strict=True))
            and s+u[-1]+u[-2] == 2 and u[-1] < 1)


def replay():
    for h in range(3, 43):
        need(not price_spec(h+1, prices(h)), "reject wrong depth with valid stage equations")
        need(price_spec(h, prices(h)), "all recurrence columns")
    need([prices(h)[0] for h in (3, 4, 5)] == [Q(3, 2), Q(6, 5), Q(12, 11)],
         "depth endpoints")
    checks = 0
    for q in (2, 3, 6):
        for u, e, j in product(range(q), range(2), range(q)):
            x, y, z = (u == j), ((u+e) % q == j), (u == (j-1) % q)
            clauses = (e or x or not y, e or not x or y, not e or not y or z,
                       not e or y or not z)
            need(all(clauses), "signed append clauses")
            need(y == ((x and not e) or (z and bool(e))), "append multiplexer")
            checks += 1
    need(checks == 98, "signed clause census")
    return 40, checks


def pair(j):
    return (j+1) % 5, j


def offset_checks():
    # The two lower rows share the baseline, even on all the reserved links.
    total = 0
    for j, labels, prefixes in product(range(5), words(5, 3), words(2, 2)):
        initial, appended = pair(j)
        purchase = sum(label == initial for label in labels) % 2
        actual = []
        shifted = []
        for i, bit in enumerate(prefixes):
            full = bit+sum((label == initial)+(label == appended) for label in labels)
            clean = bit+sum(label == appended for label in labels)
            actual.append(int(full % 2 == i))
            shifted.append(int(clean % 2 == (i-purchase) % 2))
        need(shifted == actual, "purchased binary contribution")
        for e, other in words(3, 2):
            paid = (shifted[0]+2*shifted[1]) % 3
            later = (actual[0]-actual[1]+other) % 3 == e
            need(later == (other == (e-paid) % 3), "purchase using shifted lower tests")
            total += 1
    need(total == 22500, "offset domain")
    return total


def visible():
    need([pair(j) for j in range(5)] == [(1, 0), (2, 1), (3, 2), (4, 3), (0, 4)],
         "baseline before append")
    for j, label in product(range(5), repeat=2):
        u, v = pair(j)
        need((int(label == u)+int(label == v)) % 2 == int((label-j) % 5 in (0, 1)),
             "two distinct monitored labels")
    gap_cases = 0
    for n in range(2, 10):
        for g in range(1, 4):
            for m in range(1, n+1):
                failures = 0
                for sites in combinations(range(1, n+1), m):
                    gaps = [b-a for a, b in zip((0, *sites), (*sites, n+1), strict=True)]
                    isolated = any(x > g and y > g for x, y in zip(gaps[:-1], gaps[1:], strict=True))
                    direct = any(all(abs(i-j) >= g+1 for j in (0, *sites, n+1) if j != i)
                                 for i in sites)
                    need(isolated == direct, "strict sentinel and internal gaps")
                    if not isolated:
                        need(2*sum(t <= g for t in gaps) >= m, "cover by short gaps")
                        failures += 1
                    gap_cases += 1
                k = (m+1)//2
                need(failures <= 2**(m+1)*g**k*comb(n-k, m-k), "gap enumeration")
    # One isolated toggle with C-spaced inspections, both possible baselines.
    prefix = 0
    for n, step, g in product(range(2, 16), range(1, 5), range(1, 7)):
        for i in range(g+1, n+1-g):
            for base in range(2):
                values = [base ^ int(t >= i) for t in range(0, n+1, step)]
                need(min(values.count(x) for x in range(2)) >= g//step-1, "subsampled toggle")
                prefix += 1
    cube = tuple(words(2, 3))
    for mask in range(1, 256):
        cell = [x for i, x in enumerate(cube) if mask >> i & 1]
        need(sum(2**cube.index(x) for x in cell) == mask, "exact advice cell")
        dim = rank([plus(x, cell[0], 2) for x in cell], 2)
        kernel = [a for a in cube if len({dot(x, a) % 2 for x in cell}) == 1]
        need(len(cell) <= 2**dim and len(kernel) == 2**(3-dim), "advice kernel")
    need((gap_cases, prefix) == (3036, 2008), "gap and cutoff domains")
    return gap_cases, prefix, 255


def data_checks():
    u, v = (1, 2, 1, 0, 0), (0, 0, 1, 2, 0)
    args = (u, v, {0, 1, 2}, {1, 2, 3}, (2, 0, 0, 0, 1), 1)
    row = (0, 1, 1, 1)
    space = span([(1, 1, 1, 1), (1, 0, 0, 0)], 3)
    lift = (row, space, {0, 1, 2}, 1)
    witness = {
        "incidences": drc(),
        "seam": (*args, stitch(*args)),
        "lift": (*lift, all_lifts(*lift)),
        "ternary": tag_fibers(3),
        "path": path_sources(2),
        "cost": pivot_chain(tuple(range(3))),
        "marks": tuple(expansion(1, 1, 2, t) for t in range(6)),
        "survive": (3, 2, 3),
        "norm": phase_norm([1, 2, 0, 1, 4, 3]),
        "price": prices(4),
        "order": pair(3),
    }
    checks = {
        "incidences": lambda w: w["incidences"] == (7, 516, 22, 4),
        "seam": lambda w: stitch_spec(w["seam"]),
        "lift": lambda w: correction_spec(*w["lift"]),
        "ternary": lambda w: fiber_spec(3, w["ternary"]),
        "path": lambda w: w["path"] == path_sources(2),
        "cost": lambda w: w["cost"] == 67,
        "marks": lambda w: w["marks"] == (True,)*6,
        "survive": lambda w: group_ok(*w["survive"]),
        "norm": lambda w: w["norm"] == 19,
        "price": lambda w: price_spec(4, w["price"]),
        "order": lambda w: w["order"] == (4, 3),
    }
    mutations = {}

    def damage(name, key, value):
        broken = deepcopy(witness)
        broken[key] = value
        mutations[name] = key, broken

    damage("count slots only", "incidences", (7, 516, 21, 4))
    for i, name in enumerate(("lose first private", "swap intersection", "corrupt agreement",
                              "lose second private", "lose common erasure")):
        altered = list(witness["seam"][-1])
        altered[i] = (altered[i]+1) % 3
        damage(name, "seam", (*args, tuple(altered)))
    damage("ignore radius", "seam", (*args[:-1], 0, witness["seam"][-1]))
    for i, item in enumerate(sorted(witness["lift"][-1])):
        damage("lose lift "+str(i), "lift", (*lift, witness["lift"][-1]-{item}))
    damage("duplicate ternary tag", "ternary", [witness["ternary"][i] for i in (0, 1, 1)])
    damage("omit last input", "path", witness["path"][:-1])
    damage("forget final branch", "cost", 66)
    damage("fail equal label", "marks", (True, True, False, True, True, True))
    damage("two retained ternary tags", "survive", (3, 2, 2))
    damage("root norm", "norm", 18)
    damage("lose previous stage", "price", (Q(6, 5), (0, Q(1, 5), Q(2, 5))))
    damage("reversed label pair", "order", (3, 4))
    return witness, checks, mutations


def main():
    tests = (drc, geometry, lifts, derivation, private_game, replay, offset_checks, visible)
    for test in tests:
        print(test.__name__, test())
    witness, checks, mutations = data_checks()
    for label, test in checks.items():
        need(test(witness) is True, label)
    for label, (target, broken) in mutations.items():
        failed = [key for key, test in checks.items() if not test(broken)]
        need(failed == [target], label)
    need((len(checks), len(mutations)) == (11, 18), "data audit census")
    print("PASS 64S", len(checks), len(mutations))


if __name__ == "__main__":
    main()
