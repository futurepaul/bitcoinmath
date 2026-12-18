"""Finite, deterministic checks for Seam 45Q. Run with or without -O."""

from fractions import Fraction as Fr
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, prod


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def union(items):
    result = 0
    for item in items:
        result |= item
    return result


def cube(n):
    one = (1 << (1 << n)) - 1
    return one, [one // ((1 << (1 << j)) + 1) << (1 << j) for j in range(n)]


def gf2_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            j = x.bit_length() - 1
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def rank_checks():
    # Diagonal Boolean operators on 64 points, restricted to two noninvariant
    # spaces. Ranks are computed from full evaluation columns over F_2.
    one, x = cube(6)

    def monomial(indices):
        item = one
        for i in indices:
            item &= x[i]
        return item

    words = [monomial(indices) for j in range(5)
             for indices in combinations(range(6), j)]
    small, large = words[:42], words
    require(gf2_rank(small) == 42 and gf2_rank(large) == 57, "word dimensions")
    require(gf2_rank(large + [monomial(range(5))]) == 58, "noninvariance")
    ratio = Fr(57, 42)

    @lru_cache(None)
    def rank(mask):
        return gf2_rank(mask & w for w in large)

    bits = [x[0], x[1] ^ x[4], one ^ x[2], x[3] ^ x[5]]
    support = union(bits)
    choices = [0]
    for bit in bits:
        choices += [v ^ bit for v in choices]
    require(len(set(choices)) == 16 and support != one, "independent tests")
    sums = []
    for f in [one, x[4] ^ x[3], (x[0] & x[2]) ^ x[5], x[3] | x[4]]:
        errors = {f & support: 1}
        for t in range(1, 4):
            updated = {}
            for mask, weight in errors.items():
                lower = gf2_rank(mask & w for w in small)
                require(rank(mask) <= ratio * lower, "rank comparison")
                total = 0
                for q in choices:
                    new = mask & (one ^ q)
                    total += rank(new)
                    updated[new] = updated.get(new, 0) + weight
                require(Fr(total, 16) <= (1 - 1 / (2 * ratio)) * rank(mask),
                        "conditional rank reduction")
            errors = updated
            expected = Fr(sum(rank(v) * w for v, w in errors.items()), 16 ** t)
            require(0 < expected <= (1 - 1 / (2 * ratio)) ** t * rank(f),
                    "weighted rank bound")
        sums.append(expected)
    print("rank W=42 Z=57, third-round expectations", *sums)

    def majority(bank):
        return union(monomial_on(bank, c)
                     for c in combinations(range(len(bank)), len(bank) // 2 + 1))

    def monomial_on(bank, indices):
        acc = one
        for j in indices:
            acc &= bank[j]
        return acc

    # An iid law with occasional affine errors. The universal pair bound
    # follows from probability of unequal polynomials, even after multiplying.
    truth = x[2] ^ x[5]
    law = [(truth, 510), (truth ^ x[0], 1), (truth ^ x[1], 1)]
    delta = Fr(512**2 - sum(w*w for _, w in law), 512**2)
    k, ell = 3, 5
    bound = 2**k * (4 * delta)**2
    require(0 < bound < 1, "nontrivial amplification bound")
    f = x[3] | x[4]
    total = 0
    for bank in product(law, repeat=k + ell):
        vals = [v for v, _ in bank]
        left, right = majority(vals[:k]), majority(vals[k:])
        total += rank(f & (left ^ right)) * prod(w for _, w in bank)
    actual = Fr(total, 512 ** (k + ell) * rank(f))
    require(0 < actual <= bound, "unequal-bank rank estimate")

    # A fixed pairing can have a single disagreement across opposite
    # majorities. Cross-bank resampling is essential in the rank proof.
    left, right = (one, one, 0), (one, 0, 0)
    require(majority(left) != majority(right) and
            sum(u != v for u, v in zip(left, right)) == 1, "fixed-pair pitfall")
    # The two laws may be different. Check all outcomes of two independent
    # banks for the exact cross-law rank expectation.
    other = [(truth, 511), (truth ^ x[4], 1)]
    pair_bound = 1 - Fr(510*511, 512**2)
    error = 0
    for c in product(law, repeat=3):
        for d in product(other, repeat=3):
            m1 = majority([u for u, _ in c])
            m2 = majority([u for u, _ in d])
            error += rank(f & (m1 ^ m2)) * prod(t for _, t in c+d)
    relative = Fr(error, 512**6 * rank(f))
    require(0 < relative <= 8*(4*pair_bound)**2 < 1, "independent banks")
    print("cross-law majority 3,3 relative rank", relative)
    # Finite pattern-cover calculation with an overcomplete set of rows.
    checked = 0
    for k, ell in [(1, 3), (3, 5), (5, 5)]:
        t = (k + 1) // 2
        matchings = [(a, b) for a in combinations(range(k), t)
                     for b in permutations(range(ell), t)]
        for pattern in product((0, 1), repeat=k+ell):
            if (sum(pattern[:k])*2 > k) == (sum(pattern[k:])*2 > ell):
                continue
            hits = sum(all(pattern[i] != pattern[k+j] for i, j in zip(a, b))
                       for a, b in matchings)
            require(4**t * hits * comb(k, t) >= len(matchings), "cover multiplicity")
            checked += 1
    bank = [truth, truth ^ x[0], truth ^ x[1], truth ^ x[2],
            truth ^ x[4], truth ^ x[5], truth ^ x[0] ^ x[5], truth ^ x[1] ^ x[2]]
    discrepancy = f & (majority(bank[:3]) ^ majority(bank[3:]))
    match_sum = 0
    for a in combinations(range(3), 2):
        for b in permutations(range(5), 2):
            match_sum += rank(f & (bank[a[0]] ^ bank[3+b[0]]) &
                              (bank[a[1]] ^ bank[3+b[1]]))
    require(0 < rank(discrepancy) * 20 <= 16 * match_sum, "rank cover")
    print("majority unequal 3,5 relative rank", actual, "bound", bound,
          "covered patterns", checked)

    # A concrete shared affine/OR formula. Verify the reference substitution
    # and both OR error conditions on a proper nonempty common kernel.
    def trial(children, masks):
        p = one
        telescoped = 0
        for mask in masks:
            q = 0
            for j, u in enumerate(children):
                if (mask >> j) & 1:
                    q ^= u
            telescoped ^= p & q
            p &= one ^ q
        require(telescoped == one ^ p, "telescoping")
        return one ^ p

    low = [trial(bits, masks) for masks in [(1, 2), (4, 8), (3, 12)]]
    canonical = majority(low)
    copied = [majority([b, low[(i+1) % 3], canonical]) for i, b in enumerate(low)]
    parents, refs, errors = [], [], union(bits) ^ canonical
    for i in range(3):
        children = [copied[i] ^ x[4], one ^ x[5], x[1]]
        parent = trial([low[i] ^ x[4], one ^ x[5], x[1]], [1 << i, 3])
        reference = trial(children, [1, 2, 4 ^ (i & 1)])
        parents.append(parent)
        refs.append(reference)
        errors |= copied[i] ^ canonical
        errors |= (one ^ reference) & union(children)
    errors |= majority(parents) ^ majority(refs)
    good = one ^ errors
    require(0 < good < one and 0 < rank(errors) < len(large), "proper kernel")
    require(good & (majority(parents) ^ ((canonical ^ x[4]) | (one ^ x[5]) | x[1]))
            == 0, "reference gluing")
    print("reference common kernel dimension", len(large)-rank(errors))


def degree_checks():
    # A compact family of OR dependencies. Two nodes at each level see
    # both previous nodes through affine gates, with repeated occurrences,
    # and revisit a bottom OR. The unfolded size is exponential. Test the
    # actual cost recursion and integer error bounds without rounded logs.
    height = 80
    gates = 2*height
    levels = []
    sizes, costs = {}, {}
    capped = uncapped = 0
    for j in range(height):
        layer = []
        for t in range(2):
            node = (j, t)
            occurrences = (levels[-1]*3 + [levels[0][0]]) if j else []
            frontier = sorted(set(occurrences))
            sizes[node] = 1 + sum(sizes[i] for i in frontier)
            base, loss = 1, Fr(0)
            for child in frontier:
                d = sizes[child]
                if gates*d < sizes[node]:
                    capped += 1
                else:
                    uncapped += 1
                numerator = min(gates*d, sizes[node])
                k = 10 + ((numerator-1)//d).bit_length()
                if k % 2 == 0:
                    k += 1
                require(d*2**(k-10) >= numerator and d*2**(k-10) < 4*numerator,
                        "odd upper rounding")
                base = max(base, k*costs[child])
                loss += Fr(1, 2**(6*k))
            require(loss + 2*Fr(3, 4)**128 < Fr(1, 2**16), "local error budget")
            costs[node] = 256*base
            layer.append(node)
        levels.append(layer)
    require(capped and uncapped and max(sizes.values()) > 2**height,
            "both allocation cases")
    # A conservative odd integer >= 128 ln(2M+2), using ln 2 < 1.
    ell = 128*(2*gates+2).bit_length()+1
    q = max(costs.values())
    a = 100*ell**3*q
    require(2*ell*(4*ell**2*q) <= a, "reference headroom")
    conditions = gates + ell*gates + ell*gates*gates
    require(0 < conditions * 3**ell < 4**ell, "strict global rank budget")
    print("degree levels", height, "capped", capped, "uncapped", uncapped,
          "reference cost bits", a.bit_length())


def definition_checks():
    one, bits = cube(10)
    inputs, fresh = bits[:6], bits[6:]
    clauses, built = [], []
    survivors = one
    for j, y in enumerate(fresh):
        # Construct anew from the *preceding free definition bit*, then
        # separately on the slice resulting from actual earlier choices.
        prev = fresh[j-1] if j else inputs[5]
        actual_prev = built[-1] if j else inputs[5]

        def children(z):
            return [(z & inputs[j]) ^ inputs[(j+2) % 6],
                    (one ^ z) & inputs[(j+1) % 6]]

        tests = children(prev)
        dynamic = union(children(actual_prev))
        changed = dynamic ^ union(children(one ^ actual_prev))
        require(changed & survivors, "real predecessor influence")
        built.append(dynamic)
        require((one ^ survivors) | (one ^ (dynamic ^ union(tests))) == one,
                "free vs specialized")
        clauses.append((one ^ y) | union(tests))
        clauses.extend(y | (one ^ bit) for bit in tests)
        survivors &= one ^ (y ^ dynamic)
        require(survivors.bit_count() == 1 << (9-j), "extension slice")
        require(0 < (dynamic & survivors).bit_count() < survivors.bit_count(),
                "both branches")
    models = one
    for clause in clauses:
        models &= clause
    require(survivors == models and models.bit_count() == 64, "full cube definitions")
    # Agreement of the vector selection rule with the same free clauses.
    selections = []
    for seed in (one, 1, 1 << 63, 0x5555555555555555):
        vec = seed
        values = []
        local_one, x = cube(6)
        for j in range(4):
            prev = (local_one if values[-1] else 0) if j else x[5]
            tests = [(prev & x[j]) ^ x[(j+2) % 6], (local_one ^ prev) & x[(j+1) % 6]]
            hit = next((v for v in tests if v & vec), None)
            values.append(int(hit is not None))
            if hit is not None:
                vec &= hit
        offset = sum(v << j for j, v in enumerate(values))
        require(vec and (vec << (64*offset)) & models == vec << (64*offset),
                "nonzero surviving vector")
        selections.append(offset)
    require(len(set(selections)) > 1, "varied slices")
    print("definitions 4, full cube 1024, models 64, selected slices", *selections)


def unit_derivations():
    # K4. Every truth bit below is a vector over all 2^18 Boolean assignments.
    # In particular the branch proof cannot silently assume valid trits.
    edges = list(combinations(range(4), 2))
    one, x = cube(18)
    edges_x = [x[3*i:3*i+3] for i in range(6)]
    local, tests, proof_steps = [], [], 0
    for a in edges_x:
        local.append([union(a)] + [one ^ (s & t) for s, t in combinations(a, 2)])
    stars = []
    for v in range(4):
        incident = [(i, 1 if v == e[0] else -1) for i, e in enumerate(edges) if v in e]
        beta = int(v == 0)
        ax = []
        for trits in product(range(3), repeat=3):
            if sum(t*sgn for t, (_, sgn) in zip(trits, incident)) % 3 != beta:
                ax.append(union(one ^ edges_x[i][t] for t, (i, _) in zip(trits, incident)))
        stars.append((incident, beta, ax))

    def prove_unit(indices, premises, failure):
        # Each leaf is either a tautology or a weakening of a real premise.
        # Bottom-up eliminate the branch bit with both parents, preserving
        # the target unit in the resolvent.
        nonlocal proof_steps
        target = one ^ failure
        excluded = [0]
        for i in indices:
            excluded = [v | lit for v in excluded for lit in (x[i], one ^ x[i])]
        layer = []
        for ex in excluded:
            line = ex | target
            if line != one:
                require(any((p & (one ^ line)) == 0 for p in premises), "leaf weakening")
            layer.append(line)
            proof_steps += 1
        for i in reversed(indices):
            nxt = []
            for j in range(0, len(layer), 2):
                left, right = layer[j:j+2]
                conclusion = left & right
                require(left == conclusion | x[i] and right == conclusion | (one ^ x[i]),
                        "branch parents")
                require((left & right) & (one ^ conclusion) == 0, "semantic resolution")
                nxt.append(conclusion)
                proof_steps += 1
            layer = nxt
        require(layer == [target] and 0 < target < one, "actual unit")
        tests.append(failure)

    for i, (a, b, c) in enumerate(edges_x):
        for failure in [one ^ a ^ b ^ c, a & b, b & c, a & c]:
            prove_unit(list(range(3*i, 3*i+3)), local[i], failure)

    # F4 basis 1, omega with omega^2=1+omega. Multiply bit-sliced values.
    def mul(z, w):
        a, b = z
        c, d = w
        return (a & c) ^ (b & d), (a & d) ^ (b & c) ^ (b & d)

    def form(i, sign):
        a, b, c = [edges_x[i][(sign*j) % 3] for j in range(3)]
        return a ^ c, b ^ c

    for inc, beta, star_ax in stars:
        left = form(*inc[0])
        right = (0, one) if beta else (one, 0)
        for idx, sign in inc[1:]:
            right = mul(right, form(idx, -sign))
        indices = [3*i+j for i, _ in inc for j in range(3)]
        premises = star_ax + [p for i, _ in inc for p in local[i]]
        for a, b in zip(left, right):
            prove_unit(indices, premises, a ^ b)
    line = union(tests)
    require(line == one, "initial semantic tautology on entire cube")
    for j, test in enumerate(tests):
        conclusion = union(tests[j+1:])
        require(line == test | conclusion and not (line & (one ^ test) & (one ^ conclusion)),
                "binary semantic deletion")
        line = conclusion
    require(line == 0, "refutation")
    print("K4 semantic contrast, cube", one.bit_count(), "units", len(tests),
          "branch lines", proof_steps, "final false")


def sum_tree_checks():
    # Test all OR/NOT/parity data triples for the upper bound at f=3.
    # Work on the full 18-bit cube, intersecting with validity precisely
    # when the template implication assumes validity.
    edges = list(combinations(range(4), 2))
    one, x = cube(18)
    valid = one
    leaves = {}
    for i, (u, v) in enumerate(edges):
        p, q, r = x[3*i:3*i+3]
        valid &= (p | q | r) & (one ^ ((p & q) | (q & r) | (p & r)))
        leaves[(u, i)] = (p, q, r)
        leaves[(v, i)] = (p, r, q)
    require(valid.bit_count() == 729, "one-hot domain")
    zero = (one, 0, 0)

    def gate(a, b, c):
        total = [0, 0, 0]
        for i, j, k in product(range(3), repeat=3):
            total[(i+j+k) % 3] ^= a[i] & b[j] & c[k]
        p, q, r = total
        require((valid & (p | q | r)) == valid and
                not valid & ((p & q) | (q & r) | (r & p)), "valid sum node")
        return tuple(total)

    def tree(seq):
        layer = [leaves.get(label, zero) for label in seq]
        result = [layer]
        while len(layer) > 1:
            layer = [gate(*layer[i:i+3]) for i in range(0, len(layer), 3)]
            result.append(layer)
        return result

    seq = sorted(leaves) + [None]*15
    target = [label for i, (u, v) in enumerate(edges)
              for label in [(u, i), (v, i), None]] + [None]*9
    old = tree(seq)
    for v in range(4):
        incident = [(i, 1 if a == v else -1) for i, (a, b) in enumerate(edges)
                    if v in (a, b)]
        charge = int(v == 0)
        local = valid
        for vals in product(range(3), repeat=3):
            if sum(t*s for t, (_, s) in zip(vals, incident)) % 3 != charge:
                local &= union(one ^ x[3*i+t] for t, (i, _) in zip(vals, incident))
        require((valid & old[1][v][charge]) == local and local.bit_count() == 243,
                "nonempty local star models")
    swaps = comparisons = 0
    for pos, wanted in enumerate(target):
        j = seq.index(wanted, pos)
        while j > pos:
            u, v = old[0][j-1:j+1]
            seq[j-1], seq[j] = seq[j], seq[j-1]
            new = tree(seq)
            for layer, (before, after) in enumerate(zip(old, new)):
                scale = 3**layer
                for node, (a, b) in enumerate(zip(before, after)):
                    sign = int((j-1)//scale == node) - int(j//scale == node)
                    if sign == 0:
                        ok = union(a[t] & b[t] for t in range(3))
                    else:
                        ok = union(a[t] & b[(t+sign*(l-k)) % 3] & u[k] & v[l]
                                   for t, k, l in product(range(3), repeat=3))
                    require((ok & valid) == valid, "swap propagation")
                    comparisons += 1
            swaps += 1
            old = new
            j -= 1
    require(seq == target and swaps > 0 and old[-1][0][0] & valid == valid,
            "edge-order root")
    print("sum tree 729 valid inputs, swaps", swaps, "comparisons", comparisons)


def transport_checks():
    b = 6
    edges = list(combinations(range(b), 2))
    m = len(edges)
    zero = (0,)*m

    def gradient(r):
        return tuple((r[i]-r[j]) % 3 for i, j in edges)

    def norm(r):
        return min((tuple((z-t) % 3 for z in r) for t in range(3)),
                   key=lambda v: (sum(x != 0 for x in v), v))

    def weight(z):
        return sum(x != 0 for x in z)

    def add(x, y, sign=1):
        return tuple((s + sign*t) % 3 for s, t in zip(x, y))

    def move(x, i):
        return x[:i] + ((x[i]+1) % 3,) + x[i+1:]

    shifts = [(gradient((0,)+r), (0,)+r) for r in product(range(3), repeat=b-1)]

    @lru_cache(None)
    def potential(z):
        best = min((weight(y), y, r) for g, r in shifts for y in [add(z, g, -1)])
        return best[1], norm(best[2])

    def step(z, i):
        y = move(z, i)
        return y, norm(add(potential(y)[1], potential(z)[1], -1))[0]

    stars = [[i for i, e in enumerate(edges) if v in e] for v in range(b)]
    labels = {zero}
    for positions in list(combinations(range(m), 2)) + stars:
        for values in product(range(3), repeat=len(positions)):
            z = [0]*m
            for i, value in zip(positions, values):
                z[i] = value
            labels.add(tuple(z))
    changed, transitions = 0, 0
    for z in sorted(labels):
        _, d = potential(z)
        require(weight(d) <= 1, "direct local support")
        changed += int(weight(d) != 0)
        for i in range(m):
            y = move(z, i)
            if y in labels:
                diff = add(potential(y)[1], d, -1)
                require(norm(diff) == diff, "telescoping increment")
                transitions += 1
    require(changed > 0, "nonconstant local potential")
    for z in [zero, move(zero, 0), move(move(zero, 4), 9)]:
        rep, d = potential(z)
        for g, r in shifts:
            other, dd = potential(add(z, g))
            require(rep == other and dd == norm(add(d, r)), "equivariance")

    # F4 addition is xor, omega^j encoded by 1,2,3. Fourier expansion of
    # each tuple projector accumulated separately in each gradient class.
    forbidden = 0
    concatenated = []
    for v, star in enumerate(stars):
        signs = [1 if edges[i][0] == v else -1 for i in star]
        beta = int(v == 0)
        star_word = [i for i, s in zip(star, signs) for _ in range(s % 3)]
        concatenated.extend(star_word)
        expansion = []
        for trits in product(range(3), repeat=len(star)):
            z, phase = zero, 0
            for i, count in zip(star, trits):
                for _ in range(count):
                    z, diff = step(z, i)
                    phase += diff
            rep, d = potential(z)
            require(phase % 3 == d[0], "word phase")
            expansion.append((trits, rep, phase))
        for vals in product(range(3), repeat=len(star)):
            coeff = {}
            for u, name, ph in expansion:
                term = (ph - sum(a*t for a, t in zip(vals, u))) % 3
                coeff[name] = coeff.get(name, 0) ^ (1, 2, 3)[term]
            bad = sum(t*s for t, s in zip(vals, signs)) % 3 != beta
            require(any(coeff.values()) != bad, "exact tuple projector")
            forbidden += int(bad)
    require(forbidden == 6*162, "forbidden trit count")

    # Replay the obstruction on actual invertible scalar transports.
    def phase_of(word):
        z, total = zero, 0
        for i in word:
            z, diff = step(z, i)
            total += diff
        rep, _ = potential(z)
        require(rep == zero, "closed walk")
        return total % 3

    require(phase_of(concatenated) == 1, "charged word")
    swaps, violations = 0, 0
    word = concatenated[:]
    for end in reversed(range(1, len(word))):
        for i in range(end):
            if word[i] > word[i+1]:
                old = phase_of(word)
                word[i], word[i+1] = word[i+1], word[i]
                swaps += 1
                violations += int(phase_of(word) != old)
    require(word == [i for i in range(m) for _ in range(3)], "sorted word")
    while word:
        old = phase_of(word)
        word = word[3:]
        violations += int(phase_of(word) != old)
    require(violations > 0 and swaps <= comb(3*m, 2), "global obstruction")
    print("K6 local labels", len(labels), "transitions", transitions, "forbidden", forbidden,
          "swaps", swaps, "broken global equalities", violations)


def growth_checks():
    # The nine coordinates form F_3^2. Enumerate predecessor sets with the
    # exact probabilities induced by a uniform permutation, without sampling.
    points = list(product(range(3), repeat=2))
    shifts = [z for z in points if sum(t != 0 for t in z) <= 1]
    n = len(points)

    def translate(i, z):
        return points.index(tuple((a+b) % 3 for a, b in zip(points[i], z)))

    def transport(row, z):
        return sum(1 << translate(i, z) for i in range(n) if row & (1 << i))

    def weights(rows):
        ranks = [gf2_rank(row & mask for row in rows) for mask in range(1 << n)]
        result = []
        for i in range(n):
            bit = 1 << i
            p = sum(Fr(ranks[mask | bit]-ranks[mask], n*comb(n-1, mask.bit_count()))
                    for mask in range(1 << n) if not mask & bit)
            result.append(p)
        require(sum(result) == gf2_rank(rows), "total pivot mass")
        return result

    rows = [(1 << 0) | (1 << 1), (1 << 0) | (1 << 3)]
    before = weights(rows)
    require(any(0 < p < 1 for p in before), "non-coordinate subspace")
    expanded = [transport(row, z) for row in rows for z in shifts]
    after = weights(expanded)
    lower = [Fr(0)]*n
    for i, p in enumerate(before):
        for z in shifts:
            j = translate(i, z)
            lower[j] = max(lower[j], p)
            require(after[j] >= p, "translated pivot")
    require(sum(before) < sum(lower) <= sum(after) < n, "proper weighted growth")
    print("pivot masses", sum(before), "neighborhood", sum(lower), "span", sum(after))


def matrix_product(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def powers(a, ell):
    result = [[[int(i == j) for i in range(len(a))] for j in range(len(a))]]
    for _ in range(ell):
        result.append(matrix_product(result[-1], a))
    return result


def routing_checks():
    # Lazy K12 bridges, using integer numerators throughout. Use the actual
    # transition probability in the profile to make the bounds strict.
    b, ell = 12, 11
    den = 2*(b-1)
    a = [[b-1 if i == j else 1 for j in range(b)] for i in range(b)]
    walk = powers(a, ell)
    half = (ell-1)//2
    for t in range(half, ell+1):
        require(all(den**t <= 2*b*v <= 4*den**t for row in walk[t] for v in row),
                "long half mixing")
    tight = Fr(0)
    cases = 0
    for edits in [[(0, 1)], [(0, 1), (2, 3)], [(0, 1), (0, 2), (1, 2)]]:
        avoid = [row[:] for row in a]
        for i, j in edits:
            avoid[i][j] = avoid[j][i] = 0
        untouched = powers(avoid, ell)[-1]
        profile = [sum(Fr(4*(walk[t][i][s]+walk[t][i][u]), den**(t+1))
                       for s, u in edits for t in range(half+1)) for i in range(b)]
        for i, j in combinations(range(b), 2):
            hit = 1 - Fr(untouched[i][j], walk[ell][i][j])
            bound = profile[i] + profile[j]
            require(0 < hit <= bound, "bridge variance fraction")
            if bound < 1:
                cases += 1
                tight = max(tight, hit/bound)
    require(cases > 0 and 0 < tight < 1, "nontrivial bridge bounds")
    print("bridge nonvacuous cases", cases, "maximum ratio", tight)


def perturbation_checks():
    # Two explicitly diagonalizable matrices. Their nontrivial top vectors
    # have rational unit length. The resolvent below uses the shifted eigenvalue.
    v, w = [Fr(3, 5), Fr(4, 5), Fr(0)], [Fr(4, 5), Fr(0), Fr(3, 5)]
    lam, mu = Fr(2), Fr(9, 4)
    idx = range(3)
    a = [[lam*v[i]*v[j] for j in idx] for i in idx]
    new = [[mu*w[i]*w[j] for j in idx] for i in idx]
    g = [[(int(i == j)-v[i]*v[j])/mu for j in idx] for i in idx]
    z = [sum((new[i][j]-a[i][j])*w[j] for j in idx) for i in idx]
    alpha = sum(v[i]*w[i] for i in idx)
    diff = [sum(g[i][j]*z[j] for j in idx) for i in idx]
    require(0 < alpha < 1 and w == [alpha*v[i]+diff[i] for i in idx],
            "exact projected equation")
    tensor = {(i, j, k): (i+1)*(j+1)*(k+1) + (i+j+k)**2
              for i, j, k in product(idx, repeat=3)}

    def contract(*vecs):
        return sum(t * prod(x[i] for x, i in zip(vecs, ijk)) for ijk, t in tensor.items())

    weights = [Fr(2, 3), Fr(1, 2), Fr(5, 4)]
    cost = sum(t*t/p for t, p in zip(z, weights))
    cols = list(zip(*g))
    expansion = 0
    for r in range(4):
        term = contract(*([diff]*r + [v]*(3-r)))
        weighted = sum(prod(weights[i] for i in multi) *
                       contract(*([cols[i] for i in multi] + [v]*(3-r)))**2
                       for multi in product(idx, repeat=r))
        require(0 < term**2 <= weighted * cost**r, "weighted tensor Cauchy")
        expansion += comb(3, r)*alpha**(3-r)*term
    require(expansion == contract(w, w, w), "multilinear expansion")

    # Exact Eisenstein pairs a+b*zeta. All three gauge phases and all
    # ordered triples in the raw trilinear form, before symmetrization.
    def rotate(pair, power):
        x, y = pair
        for _ in range(power % 3):
            x, y = -y, x-y
        return x, y

    checked = 0
    for charges in product(range(3), repeat=3):
        for i, j, k in product(idx, repeat=3):
            old = (1+i+3*j, 2+k-j)
            newval = rotate(old, -(charges[i]-charges[k])-(charges[j]-charges[k]))
            require(rotate(newval, charges[i]+charges[j]+charges[k]) == old, "tensor gauge")
            checked += 1
    print("resolvent overlap", alpha, "weighted tensor orders 1..3, gauge checks", checked)


if __name__ == "__main__":
    rank_checks()
    degree_checks()
    definition_checks()
    unit_derivations()
    sum_tree_checks()
    transport_checks()
    growth_checks()
    routing_checks()
    perturbation_checks()
    print("all seam45q exact checks passed")
