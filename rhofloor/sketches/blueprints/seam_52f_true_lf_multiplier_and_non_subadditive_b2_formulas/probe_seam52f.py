#!/usr/bin/env python3
"""Exact finite checks for Seam 52F. No external files, randomness or dependencies."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache, reduce
from itertools import combinations, product
from math import comb, prod
from operator import xor


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


def bits(n):
    return product(range(2), repeat=n)


def par(it):
    return reduce(xor, it, 0)


def gate(g, a, b):
    return (g >> (2*a + b)) & 1


# Mutation harness. Only a mismatch at the nominated mathematical check counts.
def exercise(test, faults):
    values = test("")
    for fault in faults.split():
        try:
            test(fault)
        except RuntimeError as e:
            if e.args != (fault,):
                raise
        else:
            raise RuntimeError("surviving fault " + fault)
    print(test.__name__, values, "mutants rejected", len(faults.split()))


def small_b2(k):
    # Closed under complementation, so the 10 essential gates on signed
    # operands generate exactly the same tables as AND, XOR and sign.
    full = (1 << (1 << k)) - 1
    by = [{0, full}, set()]
    for j in range(k):
        v = sum(((x >> j) & 1) << x for x in range(1 << k))
        by[1].update((v, v ^ full))
    best = {v: i for i, bucket in enumerate(by) for v in bucket}
    for s in range(2, 9):
        fresh = set()
        for a in range(1, 1 + s//2):
            for u, v in product(by[a], by[s-a]):
                for w in (u & v, u ^ v):
                    if w not in best:
                        fresh.update((w, w ^ full))
        by.append(fresh)
        best.update(dict.fromkeys(fresh, s))
        if len(best) == full + 1:
            break
    return best


# Formulas use 'x0' etc. for address data and 'p0' etc. for payload.
def val(t, x, p):
    if isinstance(t, str):
        return (x if t[0] == 'x' else p)[int(t[1:])]
    if isinstance(t, int):
        return t
    g, a, b = t
    return gate(g, val(a, x, p), val(b, x, p))


def mux(x, a, b):
    return (14, (2, x, a), (8, x, b))


def lookup(xs, leaves):
    if not xs:
        return leaves[0]
    j = len(leaves)//2
    return mux(xs[0], lookup(xs[1:], leaves[:j]), lookup(xs[1:], leaves[j:]))


def literal(table, n):
    return next(((j, table[0]) for j in range(n)
                 if all((table[i] ^ table[0]) == ((i >> j) & 1)
                        for i in range(1 << n))), None)


def dictionary(bad):
    best = small_b2(3)
    check(len(best) == 256 and best[0] == 0, "closure")
    widths = []
    for mask in (1, 67, 170):
        cols = [frozenset(i for i in range(8) if (mask >> (i ^ j)) & 1)
                for j in range(8)]
        anti = set(cols)
        check(all(not a < b for a, b in product(anti, repeat=2)), "nesting")
        periods = sum(c == cols[0] for c in cols)
        check(len(anti)*periods == (4 if bad == "coset" else 8), "coset")
        widths.append((len(anti), best[mask]))
    check(widths[0][0] == widths[1][0] and widths[0][1] < widths[1][1], "same_cost")
    estimate = [w for w, _ in widths] if bad == "same_cost" else [s for _, s in widths]
    check(estimate[0] < estimate[1], "same_cost")
    # Test all possibilities for the unary decorations on a real two-X-leaf
    # tree, including constants and deleted paths. Oracle is direct gate evaluation.
    trials = 0
    for g in range(16):
        for a, b, c in product(range(4), repeat=3):
            for x, y in bits(2):
                left = (a >> x) & 1
                right = (b >> y) & 1
                expected = (c >> gate(g, left, right)) & 1
                u = x if bad == "unary" else left
                v = gate(g, u, right)
                if bad == "orient":
                    v = gate(g, right, u)
                check(((c >> v) & 1) == expected, bad or "endpoint")
                trials += 1
    # Use all k+1 public tests to name projected payload variables, even signed.
    ps = ['p'+str(i) for i in range(4)]
    base = lookup(['x0', 'x1'], ps)
    trees = (base, (6, base, 'x0'), (6, base, (6, 'p0', 'p0')))
    for t in trees:
        names = set()
        for x in bits(2):
            table = tuple(val(t, x, tuple((i >> j) & 1 for j in range(4))) for i in range(16))
            j, sign = literal(table, 4)
            tests = [val(t, x, tuple((i >> h) & 1 for i in range(4))) for h in range(2)]
            anchor = 0 if bad == "anchor" else val(t, x, (0,)*4)
            check(sum((z ^ anchor) << h for h, z in enumerate(tests)) == j, "anchor")
            names.add(j)
            check(sign == anchor, "polarity")
        # Four independent payload bits require four bits of common summary.
        images = {tuple(val(t, x, p) for x in bits(2)) for p in bits(4)}
        check(len(images) == 1 << (len(names) - int(bad == "range")), "range")
    # The all-zero and two bit tests cannot themselves certify a projection.
    # Toggle exactly the all-one payload, outside all three test points.
    false = (6, 'p0', reduce(lambda a, b: (8, a, b), ps))
    table = tuple(val(false, (), tuple((i >> j) & 1 for j in range(4))) for i in range(16))
    tests = (0, 10, 12)
    guessed = all(table[i] == (i & 1) for i in tests)
    accepted = guessed if bad == "spurious" else literal(table, 4) is not None
    check(guessed and not accepted, "spurious")
    return widths, trials


def match(g, x):
    return tuple((g >> i) & 1 for i in x)


def collisions(bad):
    # Fixed predictor, shared table, t independent matrices. Enumerate joint
    # consistency, then independently compute all moments by summing over g.
    N, m, t = 4, 2, 3
    xs = tuple(product(range(N), repeat=m))
    predictors = (lambda x: (0, 0), lambda x: (x[1] & 1, x[0] >> 1))
    total = 0
    for tau in predictors:
        direct = sum(sum(match(g, x) == tau(x) for x in xs)**t for g in range(1 << N))
        count = 0
        for block in product(xs, repeat=t):
            pairs = [pair for x in block for pair in zip(x, tau(x))]
            req = dict(pairs)
            if bad == "conflict" or all(req[i] == b for i, b in pairs):
                count += Q(1 << N, 1 << (m*t if bad == "fresh" else len(req)))
        check(count == direct, bad or "moment")
        total += direct
    # Exact sequential enumeration of collision factors with live state d.
    paths = {0: 1}
    for j in range(6):
        nxt = Counter()
        for d, w in paths.items():
            nxt[d] += w*d*2
            nxt[d+1] += w*(N-d)
        bound = prod(N+i for i in range(j+1))
        check(sum(nxt.values()) <= (N**(j+1) if bad == "no_repeat" else bound), "no_repeat")
        paths = nxt
    # The all-zero guess succeeds on moderately imbalanced tables.
    n, rows = 64, 8
    enough = [a for a in range(n+1) if (2*a)**rows >= 2*n**rows]
    check(min(enough) == (34 if bad == "tail" else 35), "tail")
    # Every single-address-bit predictor, even with an arbitrary lookup on
    # that bit. Shared inner parity. Duplicating a row breaks the bound.
    toy = 150
    xs = list(product(range(8), repeat=2))
    for i, j, a, b in product(range(2), range(3), range(4), range(4)):
        def correct(x):
            v = match(toy, (x[0], x[0]) if bad == "duplicate" else x)
            guess = b if ((x[i] >> j) & 1) else a
            return guess == v[0]*2 + v[1]
        check(sum(map(correct, xs)) == 16, "duplicate")
    # The exponent t/2 covers the count at t=floor(N/(4m^2)).
    k = 32
    size = 1 << k
    t = size//(4*k*k)
    s = size//(1024*k**3)
    rate = 32*s*(k + k.bit_length())
    if bad == "overpay":
        rate *= 8
    check(k*k*t*t*2 <= t*size and 2*rate < t, "overpay")
    return total, sum(comb(n, a) for a in enough), s


def balanced(bad):
    # Two-point p=3/2 inequality at rational square inputs, and the
    # tensorized bilinear noise inequality on a small unbalanced event.
    for a, b in product(range(6), repeat=2):
        rho = 1 if bad == "noise" else Q(1, 2)
        left = Q(a*a+b*b, 2)**2 + rho*Q(a*a-b*b, 2)**2
        check(left**3 <= Q(a**3+b**3, 2)**4, "noise")
    for family in ((0,), (0, 1, 2, 4), (3, 5, 6, 9, 10, 12)):
        for flip in range(16):
            z = sum(prod(3+(1 if not ((g ^ h ^ flip) >> i) & 1 else -1)
                         for i in range(4)) for g, h in product(family, repeat=2))
            norm = Q(z, 3**4*len(family)**2)
            bound = Q(16, len(family))
            check(norm**2 <= (1 if bad == "deficiency" else bound), "deficiency")
    # Exact posterior likelihood and its p-th moment by independent replicas.
    N, m = 4, 3
    B = (3, 5, 9, 12) if bad != "bias" else (0, 5, 9, 12)
    domain = tuple(product(range(N), repeat=m))
    signs = {g: tuple(1-2*b for b in match(g, range(N))) for g in B}
    for g in B:
        check(sum(signs[g]) == 0, "bias")
    power = 3
    moments = []
    for c in bits(m):
        L = [Q((1 << m)*sum(match(g, x) == c for g in B), len(B)) for x in domain]
        check(sum(L) == len(domain), "balance")
        total = 0
        for gs in product(B, repeat=power):
            row_factors = []
            for b in c:
                r = 1
                for j in range(2, power+1):
                    for D in combinations(range(power), j):
                        sign = 1 if bad == "odd" else (-1)**(j*b)
                        if bad == "pairs" and j > 2:
                            continue
                        r += sign * Q(sum(prod(signs[gs[d]][i] for d in D)
                                          for i in range(N)), N)
                hit = sum(all((g >> i) & 1 == b for g in gs) for i in range(N))
                check(r == Q((1 << power)*hit, N), bad or "replica")
                row_factors.append(r)
            total += prod(row_factors)
        moment = sum(z**power for z in L)/len(domain)
        check(moment == Q(total, len(B)**power), "factorization")
        moments.append(moment)
    # Check the posterior change of measure, keeping every contribution
    # inside its own cell. RHS uses no search over sets of successful X.
    def tau(x):
        return (int(x[0] < 2), 0, 1)
    keys = set(map(tau, domain))
    scaled = Q((1 << m)*sum(match(g, x) == tau(x) for x in domain for g in B),
               len(domain)*len(B))
    weighted = 0
    bound = 0
    for c in keys:
        cell = [x for x in domain if tau(x) == c]
        L = {x: Q((1 << m)*sum(match(g, x) == c for g in B), len(B)) for x in domain}
        part = sum(L[x] for x in (domain if bad == "cell" else cell))
        if bad != "cell":
            check(part**power <= len(cell)**(power-1)*sum(v**power for v in L.values()), "cell_norm")
        weighted += part
        bound += sum(v**power for v in L.values())
    check(weighted == scaled*len(domain), "cell")
    check(scaled**power <= bound/len(domain), "sum_norm")
    # Use two disjoint cells with different likelihoods. Omitting the range
    # loss in the second Holder step fails even with equal cell probabilities.
    g = 3
    cs = [(0, 0, 0), (1, 1, 1)]
    masses = [Q(sum(match(g, x) == c for x in domain), len(domain)) for c in cs]
    left = sum(a**2 for a in masses)
    check(sum(masses)**2 <= left*(1 if bad == "holder" else len(cs)), "holder")
    # At m=2^(2k/5), old rate has negative surplus, new certified rate
    # positive. All powers are integer, without rounding a logarithm.
    k = 500
    m = 1 << 200
    D, p = 1 << (k-1), 10
    J = (1 << p)-p-1
    R = D//(J*m)
    s = R//(128*(m + 1 + k.bit_length()))
    if bad == "budget":
        s *= 8
    check((J*m)**2 <= D and R*J*m <= D and 64*s*(m+1+k.bit_length()) <= R, "budget")
    divisor = (1 << 60) * (1 << 20 if bad == "gain" else 48)
    check(m**3 > 2*D and s**(p-1) > 80 * divisor**p, "gain")
    # Restrict an unbalanced random truth table to four balanced rows.
    # Weight every possible retained subset by the conditional selection law.
    joint = Counter()
    for g in range(256):
        possible = [S for S in combinations(range(8), 4) if sum(match(g, S)) == 2]
        for S in possible:
            joint[S, match(g, S)] += Q(1, len(possible))
    check(len(joint) == 70*6 and len(set(joint.values())) == 1, "exchange")
    return tuple(str(z) for z in sorted(set(moments))), s.bit_length()-1


# Partition binary trees at heavy nodes. Nodes are addressed by 0/1 paths.
def partition(t, cap):
    nodes = {}
    def scan(u, a):
        nodes[a] = u
        if isinstance(u, tuple):
            scan(u[1], a+'0')
            scan(u[2], a+'1')
    scan(t, '')
    mass = {}
    for a in sorted(nodes, key=len, reverse=True):
        u = nodes[a]
        mass[a] = (mass[a+'0'] + mass[a+'1'] if isinstance(u, tuple)
                   else int(isinstance(u, str) and u.startswith('x')))
    heavy = {a for a in nodes if mass[a] > cap}
    cuts = {''}
    def start(a):
        cuts.add(a)
        if a not in heavy:
            return
        total = 0
        while True:
            kids = [a+b for b in '01' if a+b in heavy]
            if len(kids) != 1:
                cuts.add(a)
                for b in '01':
                    start(a+b)
                return
            fringe = mass[a]-mass[kids[0]]
            if total+fringe > cap:
                cuts.add(a)
                total = 0
            total += fringe
            a = kids[0]
    start('')
    parts = {}
    for a in cuts:
        def piece(b):
            if b in cuts and b != a:
                return [('hole', b)]
            u = nodes[b]
            if isinstance(u, tuple):
                return [('gate', b)] + piece(b+'0') + piece(b+'1')
            return [(u, b)]
        parts[a] = piece(a)
    return nodes, parts, mass['']


def cuts(bad):
    shape_count = pieces = 0
    @lru_cache(None)
    def trees(n):
        if n == 1:
            return ('x0',)
        return tuple((6, a, b) for j in range(1, n)
                     for a, b in product(trees(j), trees(n-j)))
    skew = 'p2'
    for i in range(64):
        skew = (6, skew, ('x0' if i % 3 else 'p0'))
    for t, cap in product(trees(8)+(skew,), range(1, 6)):
        nodes, parts, size = partition(t, cap)
        owned = []
        for part in parts.values():
            holes = sum(z == 'hole' for z, _ in part)
            weight = sum(z == 'x0' for z, _ in part)
            check(holes <= (1 if bad == "holes" else 2), "holes")
            check(weight <= cap - int(bad == "cap"), "cap")
            owned.extend(a for z, a in part if z != 'hole')
        check(Counter(owned) == Counter(nodes.keys()), "disjoint")
        check(len(parts)*cap <= (1 if bad == "fragment" else 12)*max(cap, size), "fragment")
        pieces += len(parts)
        shape_count += 1
    # Actual universal protocol. Alice sends her two g-outputs. Bob rejects
    # on equality, otherwise names the first unequal row, then ordinary KW.
    # Check on all pairs and reconstruct the AND/OR separator with reject p.
    xs = list(bits(4))
    def label(x):
        return 2*(x[0] | x[1]) + (x[2] | x[3])
    def protocol(A, B, phase=0, row=0):
        if phase == 0:
            group = sorted({label(x) for x in A})
            if len(group) > 1:
                return (14, *(protocol([x for x in A if (label(x) == group[0]) == b], B)
                              for b in range(2)))
            return protocol(A, B, 1)
        if phase == 1:
            def which(y):
                d = label(y) ^ label(A[0])
                return 0 if not d else (1 if d & 2 else 2)
            group = sorted({which(y) for y in B})
            if len(group) > 1:
                return (8, *(protocol(A, [y for y in B if (which(y) == group[0]) == b], 1)
                             for b in range(2)))
            if not group[0]:
                return 'p'+str(label(A[0]) ^ int(bad == "reject"))
            return protocol(A, B, 2, 2*(group[0]-1))
        alice = bool(A[0][row] | A[0][row+1])
        side = A if alice else B
        group = sorted({x[row] for x in side})
        if len(group) > 1:
            children = [[x for x in side if x[row] == b] for b in range(2)]
            return (14 if alice else 8, *(protocol(C if alice else A, B if alice else C, 2, row)
                                          for C in children))
        i = row + 1-group[0]
        check(all(x[i] != y[i] for x, y in product(A, B)), "raw")
        return 'x'+str(i) if alice else (6, 'x'+str(i), 1)
    f = protocol(xs, xs)
    for x, p in product(xs, bits(4)):
        check(val(f, x, p) == p[label(x)], "reject")
    return shape_count, pieces, len(xs)**2


def split(bad):
    # Formula in pieces. Row (local truth function, local payload indices,
    # child piece IDs). Internal cancellation is permitted within a piece.
    ps = tuple(range(4))
    assignments = list(bits(4))
    witnesses = conflicts = masked = 0
    for c in ps:
        examples = [
            [(lambda u, h: u[c], ps, ()),
             (lambda u, h: u[0] | h[0], (c,), (0,))],
            [(lambda u, h: par(u), ps, ()),
             (lambda u, h: u[c] ^ par(u) ^ h[0], ps, (0,))],
            [(lambda u, h: 1 ^ u[0], (c,), ()),
             (lambda u, h: u[0] ^ u[1], (c, c), ()),
             (lambda u, h: 1 ^ h[0] ^ h[1], (), (0, 1))],
            [(lambda u, h: u[0] & u[1], (c, (c+1) % 4), ()),
             (lambda u, h: u[0] & (1 ^ u[1]), (c, (c+1) % 4), ()),
             (lambda u, h: h[0] | h[1], (), (0, 1))]]
        for program in examples:
            ports = [(i, j) for i, (_, idx, _) in enumerate(program) for j in sorted(set(idx))]
            def run(v):
                out = []
                for i, (op, idx, child) in enumerate(program):
                    out.append(op([v[i, j] for j in idx], [out[k] for k in child]))
                return out
            for p in assignments:
                check(run({port: p[port[1]] for port in ports})[-1] == p[c], "selector")
            all_inputs = [dict(zip(ports, v)) for v in bits(len(ports))]
            directions = [set() for _ in ps]
            for v in all_inputs:
                for port in ports:
                    if not v[port]:
                        delta = run({**v, port: 1})[-1] - run(v)[-1]
                        if delta:
                            directions[port[1]].add(delta)
            D = {j for j in ps if len(directions[j]) == 2
                 and sum(t == j for _, t in ports) > 1}
            conflicts += len(D)
            if bad == "untie":
                D.clear()
            # Two sets per piece, with independent ports except c and D.
            choices = [[set(), set()] for _ in program]
            for v in all_inputs:
                for b in range(2):
                    if all(value == (b if j == c else 0)
                           for (_, j), value in v.items() if j == c or j in D):
                        for i, z in enumerate(run(v)):
                            choices[i][b].add(z)
            check(choices[-1] == [{0}, {1}], "untie")
            eligible = [i for i, (a, b) in enumerate(choices) if not a & b]
            i = eligible[-1 if bad == "deep" else 0]
            op, idx, child = program[i]
            fillings = [set.intersection(*choices[k]) for k in child]
            check(all(fillings), "deep")
            h = [min(s) for s in fillings]
            pins = (set(idx) & D) - {c}
            b = len(set(idx) & D)
            rate = Q(1, b+1)
            total = 0
            for live in assignments:
                if not live[c] or any(live[j] for j in pins):
                    continue
                col = [op([p[j] & live[j] for j in idx], h) for p in assignments]
                check(all((z ^ col[0]) == p[c] for z, p in zip(col, assignments)), "isolated")
                total += rate**sum(live) * (1-rate)**(4-sum(live))
            check(total >= (rate if bad == "retain" else rate/4), "retain")
            masked += bool(pins)
            witnesses += 1
    # Live representatives, repeated leaves, and all possible external fillings.
    counts = (1, 2, 4, 8)
    totals = []
    for reps in product(range(2), repeat=2):
        totals.append(sum(counts[2*i+r] for i, r in enumerate(reps)))
        for z in bits(2):
            data = [int(j == reps[i])*z[i] for i in range(2) for j in range(2)]
            check(tuple(par(data[i:i+2]) for i in (0, 2)) == z, "parity")
    check(sum(totals)*(3 if bad == "scale" else 2) == len(totals)*sum(counts), "scale")
    # The two banks at k=2 each realize all truth tables.
    for bank in range(2):
        images = set()
        for p in assignments:
            col = []
            for z in bits(2):
                data = [0]*4
                data[bank::2] = z
                addr = 2*par(data[:2]) + (0 if bad == "bank" else par(data[2:]))
                col.append(p[addr])
            images.add(tuple(col))
        check(len(images) == 16, "bank")
    # True selector over B2, a comb with copies of a payload mask in
    # different pieces, and the crossing count on each original edge.
    def load(t):
        def gather(u):
            if isinstance(u, tuple):
                return gather(u[1])+gather(u[2])
            return Counter([u]) if isinstance(u, str) and u.startswith("p") else Counter()
        full = gather(t)
        def visit(u):
            inside = gather(u)
            return max([len(inside & (full-inside))] +
                       ([visit(u[1]), visit(u[2])] if isinstance(u, tuple) else []))
        return visit(t)
    names = ["p"+str(i) for i in ps]
    f = lookup(["x0", "x1"], names)
    h = reduce(lambda a, b: (6, a, b), names)
    masked_tree = (6, (6, f, h), h)
    for x, p in product(bits(2), assignments):
        check(val(masked_tree, x, p) == val(f, x, p), "same_output")
    check(load(f) == 0 and load(masked_tree) == (0 if bad == "reuse" else 4), "reuse")
    # Real flat address formulas after restriction, k=m=3. The two-bit
    # subtree hits four indices, exceeding the hypothesized density 2/N.
    address = [(6, (6, 'x'+str(3*i), 'x'+str(3*i+1)), 'x'+str(3*i+2))
               for i in range(3)]
    for live in (1, 2):
        tree = lookup(address[:live], ['p'+str(i << (3-live)) for i in range(1 << live)])
        hits = 0
        # Evaluate on independent diagnostic payloads. This subtree is a
        # literal by construction for every X, so here decoding is exact.
        for x in bits(9):
            index = sum(par(x[3*i:3*i+3]) << (2-i) for i in range(3))
            name = sum(val(tree, x, tuple((j >> h) & 1 for j in range(8))) << h
                       for h in range(3))
            hits += (name == index)
        check(hits == 64*(2 if bad == "flat" else 1 << live), "flat")
    # A finite member beats the numerical n^2/log n benchmark even after
    # constants from all cuts, holes and sparse pins, with b=sqrt(N).
    k, size = 128, 1 << 128
    w = size//(k*k)
    s = size//(1024*k**3)
    b = 1 << (128 if bad == "width" else 64)
    lower = Q(w*s*size, 384*(1+3*b))
    check(lower*k > (3*size)**2, "width")
    return witnesses, conflicts, masked, totals


def barriers(bad):
    # Unique all-ones solution, with independent direct failure witnesses:
    # dropping any output creates two payloads with indistinguishable values.
    cases = hidden = 0
    for r in range(3, 9):
        for c in range(r):
            base = [(1 << j) | (1 << (r-1)) for j in range(r-1)]
            rows = base + [par(base) ^ (0 if bad == "sign" else (1 << c))]
            def code(x):
                return tuple((z & x).bit_count() & 1 for z in rows)
            images = [code(x) for x in range(1 << r)]
            check(all(par(y) == (x >> c) & 1 for x, y in enumerate(images)), "sign")
            check(len(set(images)) == 1 << r, "rank")
            for drop in range(r):
                keep = [j for j in range(r) if j != drop or bad == "proper"]
                missing = [i for i, y in enumerate(images) if all(not y[j] for j in keep)]
                check(any((x >> c) & 1 for x in missing), "proper")
                hidden += 1
            # Two complementary masks, one common restriction for every c.
            for active in range(1 << r):
                if not (active >> c) & 1:
                    continue
                masks = (active, active ^ (1 << c))
                found = (1 << c) in masks
                check(found == (active.bit_count() <= (2 if bad == "pin" else 1)), "pin")
            cases += 1
    # Local wiring with ALL 16 gates. Exhaust the interval lemma at a node:
    # if neither child separates, the parent cannot separate independently.
    intervals = ({0}, {1}, {0, 1})
    tests = 0
    for g in range(16):
        for a, b, c, d in product(intervals, repeat=4):
            if not a & b or not c & d:
                continue
            left = {gate(g, x, y) for x, y in product(a, c)}
            right = {gate(g, x, y) for x, y in product(b, d)}
            check(left & right, "product")
            tests += 1
    # An actual failure of independence at a boundary, using the same
    # free bit for both children. The marginals overlap yet XOR is definite.
    poss = []
    for c in (0, 1):
        poss.append({gate(6, x, c ^ y) for x, y in bits(2) if bad == "coupled" or x == y})
    check(poss == [{0}, {1}], "coupled")
    # Replay the LP certificates for surplus, description cost and entropy.
    for a in (Q(1, 4), Q(1, 3), Q(2, 5), Q(1, 2)):
        for cost in (1, 2):
            rows = ((1, -1, 0, 0), (0, 1, -1, -a), (0, 0, 1, 1-cost*a))
            x = (1-(cost+1)*a, 1-(cost+1)*a, 1-cost*a)
            weights = (1, 1, 0 if bad == "dual" else 1)
            check(all(sum(u*v for u, v in zip(row, x)) <= row[-1] for row in rows), "primal")
            price = tuple(sum(w*r[j] for r, w in zip(rows, weights)) for j in range(4))
            check(price == (1, 0, 0, x[0]), "dual")
    return cases, hidden, tests


if __name__ == "__main__":
    exercise(dictionary, "coset same_cost unary orient anchor range spurious")
    exercise(collisions, "fresh conflict no_repeat tail duplicate overpay")
    exercise(balanced, "noise deficiency bias odd pairs cell holder budget gain")
    exercise(cuts, "cap holes fragment reject")
    exercise(split, "untie deep retain scale bank reuse width flat")
    exercise(barriers, "sign proper pin coupled dual")
