#!/usr/bin/env python3
"""Seam 65S. Finite regressions and independent specifications, stdlib only."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations, product


def check(condition, tag):
    if not condition:
        raise ValueError(tag)


def words(p, n):
    return product(range(p), repeat=n)


def parity(x):
    return x.bit_count() % 2


def xor_sum(rows, a):
    s = 0
    for i, x in enumerate(rows):
        if a >> i & 1:
            s ^= x
    return s


def space(rows):
    out = {0}
    for x in rows:
        out |= {x ^ y for y in out}
    return out


def fibers(p):
    return tuple(frozenset((i, j, (-i-j) % p, t) for i, j in words(p, 2))
                 for t in range(p))


def fiber_spec(p, obj):
    # Enumerate the full domain independently, including its forbidden complement.
    if len(obj) != p:
        return False
    valid = [set() for _ in range(p)]
    for a, b, c, d in words(p, 4):
        if (a+b+c) % p == 0:
            valid[d].add((a, b, c, d))
    return all(len(f) == len(g) and set(f) == g for f, g in zip(obj, valid, strict=True))


COVER = ((0, 1, 2), (1, 2, 3), (3, 4, 5), (4, 5, 6))
INCIDENT = ((0,), (0, 1), (0, 1), (1, 2), (2, 3), (2, 3), (3,))


def erasure(sample, diff, radius):
    # Choose the first covering prism of a lost site, then its first positive.
    kept = {e for q in COVER if not sample.intersection(q) for e in q}
    if len(kept & diff) > radius:
        return None
    cert = []
    for i in sorted(diff-kept):
        j = next(j for j, q in enumerate(COVER) if i in q)
        cert.append((i, j, min(sample.intersection(COVER[j]))))
    return tuple(sorted(diff & kept)), tuple(cert), tuple(sorted({e for _, _, e in cert}))


def erasure_spec(sample, diff, radius, answer):
    positives = [tuple(i for i in sorted(sample) if j in INCIDENT[i]) for j in range(4)]
    lost = [i for i in sorted(diff) if all(positives[j] for j in INCIDENT[i])]
    keep = tuple(sorted(diff.difference(lost)))
    if len(keep) > radius:
        return answer is None
    if answer is None:
        return False
    triples = tuple((i, INCIDENT[i][0], positives[INCIDENT[i][0]][0]) for i in lost)
    marks = tuple(sorted({row[2] for row in triples}))
    return answer == (keep, triples, marks) and 27*len(marks) >= len(diff)-radius


def intersections(order):
    previous = set(range(6))
    result = []
    for t in order:
        previous &= set(range(6))-{t}
        result.append((t, tuple(sorted(previous))))
    return tuple(result)


def intersection_spec(order, obj):
    return sorted(order) == list(range(6)) and obj == tuple(
        (t, tuple(i for i in range(6) if i not in order[:k]))
        for k, t in enumerate(order, 1))


def old_regressions():
    for p in (2, 3, 6):
        check(fiber_spec(p, fibers(p)), "residue graph")
    checks = accepted = rows = positives = 0
    subsets = [set(i for i in range(7) if mask >> i & 1) for mask in range(128)]
    for sample, diff, r in product(subsets, subsets, range(3)):
        value = erasure(sample, diff, r)
        check(erasure_spec(sample, diff, r, value), "lost site and positive edge")
        checks += 1
        if value is not None:
            accepted += 1
            rows += len(value[1])
            positives += len(value[2])
    from itertools import permutations
    for order in permutations(range(6)):
        check(intersection_spec(order, intersections(order)), "six ordered tables")
    # Test implication and disjointness separately on every premise value.
    for r, y, t, d in product(range(6), range(6), range(6), range(2)):
        eq = (r+y) % 6 == (d+t) % 6
        check(eq == ((r-d) % 6 == (t-y) % 6), "shifted marked tests")
        check(r != d or y != t or eq, "premise propagation")
        check(not (eq and (r+y) % 6 == (1-d+t) % 6), "opposite outputs")
    return checks, accepted, rows, positives


def path_sources():
    # Path labels in stored orientations are 1 and -1, with a chord c.
    row = [tuple(range(1, 6))]
    row.extend((-11, -12, -13, -14, -a) for a in range(1, 6) if a != 2)
    row.append(tuple(range(6, 11)))
    row.extend((-2, -15, -16, -17, -a) for a in range(6, 11) if a != 10)
    row.append((-10, -11, -18, -19, -20))
    return tuple(row)


def path_spec(obj):
    outside = ((11, 12, 13, 14), (15, 16, 17), (11, 18, 19, 20))
    # Generate wrong tuples from signed flow, avoiding the generator's index tests.
    result = []
    for i in range(2):
        result.append(tuple(5*i+j+1 for j in range(5)))
        for j in range(5):
            out = (-1)**i*j
            if (out-i) % 5 != 1-i:
                result.append(((-2,) if i else ()) + tuple(-w for w in outside[i])
                              + (-(5*i+j+1),))
    result.append((-10,) + tuple(-w for w in outside[2]))
    return obj == tuple(result)


def path_exhaustion():
    clauses = path_sources()
    check(path_spec(clauses), "signed input manifest")
    sole = Counter()
    for bits in words(2, 10):
        x = (None, *bits, *(1,)*10)
        failed = tuple(i for i, c in enumerate(clauses)
                       if not any(x[abs(t)] == int(t > 0) for t in c))
        check(bool(failed), "external zero consequence")
        if len(failed) == 1:
            sole[failed[0]] += 1
    check(set(sole) == set(range(11)), "each of eleven necessary")
    return tuple(sole[i] for i in range(11))


def circulation(seed):
    a, b, c, d = seed
    left = (a, b, c)
    right = tuple((d-x) % 5 for x in left)
    links = tuple((left[i-1]-left[i]) % 5 for i in range(3))
    return (*left, *right, *links)


EDGES = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5))


def boundary(flow):
    v = [0]*6
    for (u, w), a in zip(EDGES, flow, strict=True):
        v[u] += a
        v[w] -= a
    return tuple(t % 5 for t in v)


def circulation_spec(seed, flow):
    return (len(flow) == 9 and all(x in range(5) for x in flow)
            and boundary(flow) == (0,)*6 and flow[:3] == seed[:3]
            and (flow[0]+flow[3]) % 5 == seed[3])


def phase_data(counts):
    a, b, c, d, e, f = counts
    x, y = a-c-d+f, b+c-e-f
    return x, y, x*x+x*y+y*y


def norm_spec(counts, data):
    # Real and imaginary coordinates in 1/2 and sqrt(3)/2 units.
    re = (2, 1, -1, -2, -1, 1)
    im = (0, 1, 1, 0, -1, -1)
    u = sum(a*b for a, b in zip(counts, re, strict=True))
    v = sum(a*b for a, b in zip(counts, im, strict=True))
    pair = sum(x*y*re[(i-j) % 6] for i, x in enumerate(counts) for j, y in enumerate(counts))
    return 2*data[0]+data[1] == u and data[1] == v and 2*data[2] == pair


def prism_checks():
    flows = set()
    for seed in words(5, 4):
        z = circulation(seed)
        check(circulation_spec(seed, z), "both triangles, oriented")
        flows.add(z)
    check(len(flows) == 625, "distinct circulations")
    for j in range(9):
        check(Counter(z[j] for z in flows) == dict.fromkeys(range(5), 125), "link marginals")
        supports = [set(i for i, c in enumerate(z) if c) for z in flows if z[j] == 1]
        check(len(supports) == 125 and all(j in a for a in supports), "unit at center")
        check(any(u & v == {j} for u, v in combinations(supports, 2)), "two cycles")
    for hist in words(3, 6):
        check(norm_spec(hist, phase_data(hist)), "phase coordinates and pair norm")
    cases = 0
    for pin, pout, m in ((2, 3, 2), (3, 2, 3), (3, 3, 3)):
        for u, e, c, coeff in product(range(pin), range(pin), range(1, pout), words(pout, m)):
            h = [0]*6
            for bits in words(2, m):
                t = int((sum(bits)+u) % pin == e)
                k = sum(a*x for a, x in zip(coeff, bits, strict=True))
                h[(k+c*t) % pout*(6//pout)] += 4**bits.count(0)
            brute = [0]*6
            for labels in words(5, m):
                score = sum(coeff[i] for i, v in enumerate(labels) if v == 0)
                if (e-u) % pin == labels.count(0) % pin:
                    score += c
                brute[(6*score//pout) % 6] += 1
            check(h == brute, "weighted character histogram")
            a = phase_data(h)
            check(norm_spec(brute, a) and a[2] < 25**m, "exact norm and strict gap")
            cases += 1
    check(cases == 630, "private group enumeration")
    return len(flows), cases


def prefixes(mask, n, step, base):
    t = base
    ans = [(0, t)]
    for j in range(1, n+1):
        t ^= (mask >> (j-1)) & 1
        if j % step == 0:
            ans.append((j, t))
    return tuple(ans)


def prefix_spec(mask, n, step, base, obj):
    return obj == tuple((i, base ^ parity(mask & ((1 << i)-1)))
                        for i in range(0, n+1, step))


def prefix_tests():
    count = 0
    for n, step, base in product(range(1, 10), range(1, 6), range(2)):
        for mask in range(1 << n):
            check(prefix_spec(mask, n, step, base, prefixes(mask, n, step, base)),
                  "every selected index and parity")
            count += 1
    return count


def five_rows(w):
    # Ten disjoint moving rectangles, one per three-prism group.
    totals = [0]*5
    for i in range(10):
        for offset in (0, 1, 2):
            key = (i+offset) % 5
            bit = (w >> i & 1) if offset == 0 else 0
            for u in ((key+bit) % 5, (key-bit) % 5, key):
                totals[u] ^= 1
    return tuple(totals)


def five_spec(w, data):
    labels = []
    for i in range(10):
        z = circulation((4, 0, 0, 0)) if w & (1 << i) else (0,)*9
        if z[6] != (w >> i) % 2:
            return False
        for j in range(3):
            labels.extend((i+j+(z[k] if not j else 0)) % 5 for k in (6, 7, 8))
    return data == tuple(labels.count(j) % 2 for j in range(5))


def cubes():
    tests = 0
    # Nonmatching horizontal labels are fixed. The order and selected
    # prefix vary independently of the bit used in the private group.
    fixed = (3, 0, 4, 1, 2, 1, 4, 3, 2)
    check("".join(map(str, fixed)) == "304121432", "fixed word manifest")
    for w in range(1024):
        rows = five_rows(w)
        check(five_spec(w, rows), "five common rows")
        for j in range(5):
            start = (j+1) % 5
            base = rows[start] ^ (fixed.count(start) % 2)
            for i in range(10):
                tagged = tuple((i+u) % 5 for u in ((w >> i & 1), 1, 2))
                actual = (base+fixed[:i].count(j)+tagged.count(j)) % 2
                predicted = (rows[start]+fixed.count(start)+sum(a == j for a in fixed[:i])
                             +int((i+1) % 5 == j)+int((i+2) % 5 == j)
                             +int((i+((w >> i) % 2)) % 5 == j)) % 2
                check(actual == predicted, "baseline 4 before 3, private residual")
                tests += 1
    # Tiny new prefix design. Change the subset by one toggle in Gray order.
    moves = tuple(1 << ((t & -t).bit_length()-1) for t in range(1, 1024))
    cols = [0]*10
    v = 0
    seen = {v}
    for i, m in enumerate(moves, 1):
        v ^= m
        check(v == i ^ (i >> 1), "Gray prefix")
        seen.add(v)
        for j in range(10):
            cols[j] |= ((v >> j) & 1) << i
    check(seen == set(range(1024)), "all supports")
    check({z.bit_count() for z in space(cols)-{0}} == {512}, "prefix distance")
    check(11*2**5 < 2**10, "five insufficient")
    return tests, len(seen), 512


def spans(m):
    pool = {frozenset({0})}
    for x in range(1, 1 << m):
        pool |= {frozenset(v | {u ^ x for u in v}) for v in pool}
    return pool


def mask_union(values):
    x = 0
    for v in values:
        x |= v
    return x


def capped_game():
    # Four constraints and one observation in a Boolean direct product.
    # Cost scale 2 and cap 6. Check the actual support of every subspace.
    rows = (7, 56, 448, 3584)
    basis = tuple(x | (1 << (12+i)) for i, x in enumerate(rows))
    subs = spans(4)
    check(len(subs) == 67, "all binary subspaces")
    for sub in subs:
        r = len(sub).bit_length()-1
        union = mask_union(xor_sum(basis, x) for x in sub)
        check(union.bit_count() == 4*mask_union(sub).bit_count(), "direct support")
        check(union.bit_count() >= min(4*r, 6), "initial capped expansion")
    full = (1 << 16)-1
    count = losses = 0
    # Delete groups greedily while projected support violates min(2r,6).
    # For each resulting residual image verify the truncated-clock test
    # directly by exhaustive ringing at retention 1/2.
    for extra in (1, 7, 4096, 9, 63, 8193, 36864, 65535):
        V = space((*basis, extra))
        free = full
        subspaces = spans(5)
        mapped = {frozenset(xor_sum((*basis, extra), u) for u in s) for s in subspaces}
        check(len(subspaces) == 374, "all five-dimensional subspaces")
        while True:
            bad = set()
            for s in mapped:
                residual = {x & free for x in s}
                d = len(residual).bit_length()-1
                touched = mask_union(residual)
                if touched.bit_count() < min(2*d, 6):
                    bad.add(touched)
            if not bad:
                break
            free &= ~min(bad)
        r = {x & free for x in V}
        lost = (full ^ free).bit_count()
        check(lost <= 1, "at most one lost site in this fixture")
        left = sum(1 << (16-x.bit_count()) for x in r)
        # Count by subsets on each side of a split. For each ringing set
        # test exactly which row indices survive in each half.
        vect = sorted(r)
        masks = []
        for offset in (0, 8):
            masks.append(Counter(sum(1 << k for k, x in enumerate(vect)
                                     if not ((x >> offset) & w)) for w in range(256)))
        right = sum((i & j).bit_count()*c*d for i, c in masks[0].items()
                    for j, d in masks[1].items())
        check(left == right, "clock partition function")
        losses += lost
        count += 1
    return count, losses


def virtual():
    # Binary gate feeding a mod-six test. Enumerate the enlarged and
    # original sample spaces separately and compare all answer statistics.
    actual = Counter()
    enlarged = Counter()
    for x, y, z in words(5, 3):
        u = int((x == 1) != (y == 2))
        t = (3*u+int(z == 3)+2*int(x == 0)) % 6
        actual[u, t, (2*int(t == 3)+u+int(y == 1)) % 3] += 1
        for b, a in product(range(2), range(6)):
            if (b+int(x == 1)+int(y == 2)) % 2:
                continue
            lifted = a-3*int(b == 1)-int(z == 3)-2*int(x == 0)
            check(lifted == a-sum((b, b, b, z == 3, x == 0, x == 0)), "signed lift")
            if lifted % 6:
                continue
            enlarged[b, a, (2*int(a == 3)+int(b == 1)+int(y == 1)) % 3] += 1
    check(actual == enlarged and sum(actual.values()) == 125, "graph equations")
    for q in (2, 3, 6):
        for u, e, j in product(range(q), range(2), range(q)):
            x, y, z = u == j, (u+e) % q == j, u == (j-1) % q
            for guess in (False, True):
                clauses = (e or x or not guess, e or not x or guess,
                           not e or not guess or z, not e or guess or not z)
                check(all(clauses) == (guess == y), "signed append both outputs")
                check(clauses.count(False) == int(guess != y), "unique failed clause")
    def sublinear(exponent):
        return exponent < 1

    check([sublinear(t) for t in (Q(15, 16), Q(1), Q(17, 16))] == [True, False, False],
          "strict scratch threshold")
    for h in range(3, 43):
        g = [2**i-1 for i in range(h-1)]
        s = 1+Q(1, 1+g[-1]+g[-2])
        u = [v*(s-1) for v in g]
        check(all(s+2*u[j-1]-u[j] == 1 for j in range(1, h-1)), "scan")
        check(s+u[-1]+u[-2] == 2 and sublinear(u[-1]), "segment")
    return len(actual), 98, 40


def aggregates(bits):
    return sum((1 << j)*x for j, x in enumerate(bits)) % 6


def aggregate_spec(table):
    weights = (1, 2, 4, 2, 4, 2, 4, 2)
    return table == tuple(sum(t for t, x in zip(weights, w, strict=True) if x) % 6
                          for w in words(2, 8))


def crt_probe():
    packed = tuple(aggregates(w) for w in words(2, 8))
    check(aggregate_spec(packed), "period after first bit")
    check(Counter(packed) == {0: 43, 1: 43, 2: 43, 3: 43, 4: 42, 5: 42}, "aggregate fibers")
    # Each pair of linear tests on three independent full CRT coordinates.
    cards = Counter()
    answers = tuple(words(6, 3))
    kernels = {}
    for v in answers:
        kernels[v] = sum(1 << i for i, w in enumerate(answers)
                         if sum(a*b for a, b in zip(v, w, strict=True)) % 6 == 0)
    for u, v in product(answers, repeat=2):
        n = (kernels[u] & kernels[v]).bit_count()
        expected = 1
        for p in (2, 3):
            r = 0
            if any(x % p for x in u+v):
                r = 1
            if any((u[i]*v[j]-u[j]*v[i]) % p for i, j in combinations(range(3), 2)):
                r = 2
            expected *= p**(3-r)
        check(n == expected, "CRT rank of adaptive zero path")
        cards[n] += 1
    return len(packed), sum(cards.values()), min(cards)


def viable(mask, path, height):
    size = 1 << (3-height)
    return bool(mask & (((1 << size)-1) << (path*size)))


def odds(mask, leaf):
    # Probability of a failed extension on the branch actually taken.
    ans = []
    prefix = 0
    for i in range(3):
        ans.append(Q(sum(not viable(mask, 2*prefix+b, i+1) for b in (0, 1)), 2))
        prefix = 2*prefix+((leaf >> (2-i)) & 1)
    return tuple(ans)


def odds_spec(mask, leaf, vector):
    target = []
    for size in (8, 4, 2):
        start = size*(leaf//size)
        children = {2*(j-start)//size for j in range(start, start+size) if mask >> j & 1}
        target.append(1-Q(len(children), 2))
    return vector == tuple(target)


def viability():
    checks = 0
    for mask in range(1, 256):
        mass = Q()
        for leaf in range(8):
            paid = odds(mask, leaf)
            check(odds_spec(mask, leaf, paid), "projection onto surviving branches")
            if mask >> leaf & 1:
                val = Q(1, 8)
                for p in paid:
                    val *= 1+p
                mass += val
                checks += 1
        check(0 < mass <= 1, "stopped exposure")
    # A toy closed cut tree. Different paths can require different blockers.
    # Proof edges point toward false. At a leaf check availability of a
    # single clause by direct falsification over all consistent completions.
    clauses = ((1, 2), (-1, 2), (2,), (1, -2), (-1, -2), (-2,), ())
    parents = ((), (), (0, 1), (), (), (3, 4), (2, 5))
    for w in words(2, 2):
        sat = [any(bool(w[abs(x)-1]) == (x > 0) for x in c) for c in clauses]
        for i, ps in enumerate(parents):
            if ps:
                check(sat[i] or not all(sat[j] for j in ps), "closed cut soundness")
    for state in product((None, 0, 1), repeat=2):
        pool = [w for w in words(2, 2) if all(a is None or a == b
                                              for a, b in zip(state, w, strict=True))]
        check(len(pool) == 2**state.count(None), "projection size")
        reached = {6}
        for i in reversed(range(7)):
            if i in reached:
                for j in parents[i]:
                    if any(all(bool(w[abs(x)-1]) != (x > 0) for x in clauses[j]) for w in pool):
                        reached.add(j)
        leaves = {3*y+x for x, y in pool}
        check(reached == {6} | leaves | {2+3*w[1] for w in pool}, "actual ancestor set")
    return checks, 9


def columns():
    # All two-dimensional subspaces in a four-dimensional common pool,
    # and the cost of one- and two-row batch projections on them.
    family = [s for s in spans(4) if len(s) == 4]
    total = 0
    for s in family:
        for u, v in product(range(16), repeat=2):
            probes = space([u, v])
            allowed = [w for w in range(16) if all(not parity(x & w) for x in s)]
            image = {(parity(u & w), parity(v & w)) for w in allowed}
            check(len(image)*len(s & probes) == len(probes), "projection obstruction")
            total += 1
    # Unordered demand triples with postselected sets of actual line-slot pairs.
    right = tuple(product(range(4), range(3)))
    neighbors = [{(y, x) for y, x in right if (2*y+x-i) % 7 < 5} for i in range(7)]
    triples = tuple(combinations(range(7), 3))
    common = {t: set.intersection(*(neighbors[i] for i in t)) for t in triples}
    bad = [t for t in triples if len(common[t]) < 3]
    left = gone = 0
    for x, y in product(right, repeat=2):
        kept = {i for i in range(7) if x in neighbors[i] and y in neighbors[i]}
        left += len(kept)
        gone += sum(kept.issuperset(t) for t in bad)
        for t in bad:
            if kept.issuperset(t):
                kept.remove(t[0])
        check(all(len(common[t]) >= 3 for t in combinations(kept, 3)), "all triples")
    check(left == sum(len(n)**2 for n in neighbors), "first moment")
    check(gone == sum(len(common[t])**2 for t in bad), "bad triples")
    return total, len(bad), left, gone


def reticulation():
    # Four levels of weight states, then five trees with four shared strips.
    # Each restriction forbids one sign of a specified state pivot.
    top = [(j, w) for j in range(4) for w in range(j+1)]
    below = [(4+w, u) for w in range(5) for u in (1, 2, 3)]
    cases = 0
    for used in range(3):
        for chosen in combinations(top+below, used):
            for sides in words(2, used):
                blocked = dict(zip(chosen, sides, strict=True))
                weights = {0}
                for j in range(4):
                    weights = {w+a for a in range(2) for w in weights
                               if blocked.get((j, w)) != a}
                    direct = {sum(word) for word in words(2, j+1)
                              if all(blocked.get((i, sum(word[:i]))) != v
                                     for i, v in enumerate(word))}
                    check(direct == weights, "merged weight states")
                check(len(weights) >= 5-used, "growth on untouched levels")
                reached = set()
                for w in weights:
                    for a, b in words(2, 2):
                        if blocked.get((4+w, 1)) == a:
                            continue
                        if blocked.get((4+w, 2+a)) != b:
                            reached.add(2*a+b)
                check(reached == set(range(4)), "all strips reached")
                cases += 1
    return cases


def data_checks():
    s, d, k = {1, 4}, set(range(7)), 1
    order = (3, 5, 0, 2, 4, 1)
    seed = (1, 0, 4, 2)
    h = (1, 2, 0, 1, 4, 3)
    a = (0b10010101, 8, 3, 1)
    w = {
        "fibers": fibers(3), "erasure": erasure(s, d, k), "tables": intersections(order),
        "path": path_sources(), "flow": circulation(seed), "phase": phase_data(h),
        "prefix": prefixes(*a), "old cube": five_rows(673),
        "weights": tuple(aggregates(bits) for bits in words(2, 8)),
        "exposure": odds(0b10000111, 2),
    }
    tests = {
        "fibers": lambda v: fiber_spec(3, v["fibers"]),
        "erasure": lambda v: erasure_spec(s, d, k, v["erasure"]),
        "tables": lambda v: intersection_spec(order, v["tables"]),
        "path": lambda v: path_spec(v["path"]),
        "flow": lambda v: circulation_spec(seed, v["flow"]),
        "phase": lambda v: norm_spec(h, v["phase"]),
        "prefix": lambda v: prefix_spec(*a, v["prefix"]),
        "old cube": lambda v: five_spec(673, v["old cube"]),
        "weights": lambda v: aggregate_spec(v["weights"]),
        "exposure": lambda v: odds_spec(0b10000111, 2, v["exposure"]),
    }
    mutations = {}

    def damage(label, key, value):
        z = deepcopy(w)
        z[key] = value
        mutations[label] = key, z

    def replace(row, i, x):
        return (*row[:i], x, *row[i+1:])

    f = w["fibers"]
    damage("duplicate tag", "fibers", (f[0], f[1], f[1]))
    damage("off-domain residue", "fibers",
           (f[0]-{(0, 0, 0, 0)} | {(3, 0, 0, 0)}, f[1], f[2]))
    replaced = mutations["off-domain residue"][1]["fibers"][0]
    check(len(replaced) == 9 and (3, 0, 0, 0) in replaced, "same-sized corrupted fiber")
    damage("swap distinct fibers", "fibers", (f[0], f[2], f[1]))
    keep, cert, pos = w["erasure"]
    damage("ignore lost site", "erasure", (keep, cert[1:], pos))
    damage("unrelated positive", "erasure", (keep, ((0, 0, 4), *cert[1:]), pos))
    damage("bill a repeat", "erasure", (keep, cert, (*pos, 4)))
    t = w["tables"]
    damage("equal cardinality swap", "tables", ((3, (0, 1, 2, 3, 5)), *t[1:]))
    damage("late order", "tables", replace(t, 5, (2, ())))
    path = w["path"]
    damage("lose chord", "path", replace(path, 1, path[1][1:]))
    damage("two path values exchanged", "path", (path[0], path[2], path[1], *path[3:]))
    damage("missing source", "path", path[:-1])
    z = w["flow"]
    damage("reverse links", "flow", z[:6]+tuple(-v % 5 for v in z[6:]))
    damage("preserve boundary change seed", "flow", circulation((1, 0, 4, 3)))
    x, y, n = w["phase"]
    damage("conjugate same norm", "phase", (x+y, -y, n))
    damage("smaller positive norm", "phase", (x, y, n-1))
    p = w["prefix"]
    damage("one-based first", "prefix", ((1, 1), *p[1:]))
    damage("wrong retained bit", "prefix", replace(p, 1, (3, p[1][1] ^ 1)))
    damage("unselected end", "prefix", (*p, (8, 1)))
    damage("matching baseline", "old cube", replace(w["old cube"], 4, 1-w["old cube"][4]))
    damage("base six overflow", "weights", replace(w["weights"], 1, 0))
    damage("wrong viable child", "exposure", (Q(1, 2), *w["exposure"][1:]))
    return w, tests, mutations


def main():
    manifest = (
        (old_regressions, (49152, 39574, 126854, 81158)),
        (path_exhaustion, (15, 15, 15, 15, 15, 1, 1, 1, 1, 1, 1)),
        (prism_checks, (625, 630)),
        (prefix_tests, 10220),
        (cubes, (51200, 1024, 512)),
        (capped_game, (8, 3)),
        (virtual, (14, 98, 40)),
        (crt_probe, (256, 46656, 6)),
        (viability, (1024, 9)),
        (columns, (8960, 7, 516, 22)),
        (reticulation, 1251),
    )
    for test, expected in manifest:
        value = test()
        check(value == expected, (test.__name__, value, expected))
        print(test.__name__, value)
    w, tests, mutants = data_checks()
    check(all(t(w) is True for t in tests.values()), "valid witnesses")
    for label, (key, obj) in mutants.items():
        check([k for k, t in tests.items() if t(obj) is False] == [key], label)
    check((len(tests), len(mutants)) == (10, 21), "audit size")
    print("PASS 65S", len(tests), len(mutants))


if __name__ == "__main__":
    main()

