"""Exact finite checks for Seam 84N. Run without arguments."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def equal(left, right):
    if left != right:
        raise ValueError((left, right))


def rank(rows, psd=False):
    a = [list(map(F, row)) for row in rows]
    n = len(a)
    pivot = 0
    for j in range(len(a[0])):
        i = next((i for i in range(pivot, n) if a[i][j]), None)
        if i is None:
            continue
        if psd:
            # Symmetric elimination with no permutations. A zero
            # diagonal must have zero residual column.
            equal(i, j)
            equal(a[i][j] > 0, True)
            pivot = j
        a[i], a[pivot] = a[pivot], a[i]
        for k in range(pivot + 1, n):
            multiple = a[k][j] / a[pivot][j]
            a[k] = [x - multiple*y for x, y in zip(a[k], a[pivot])]
        pivot += 1
    return sum(any(row) for row in a)


def oblique():
    def entry(i, j, a, b):
        t = a*i + j - b
        value = 1 + 8*t*(t-1)
        equal(value, 2*(2*t-1)**2 - 1)
        return value

    rows = range(1, 5)
    grid = [[entry(i, j, a, b) for a in range(4) for b in rows]
            for i in rows for j in rows]
    equal([min(row) for row in grid], [1]*16)
    return rank(grid), rank([row[:4] for row in grid[:4]])


def stationary():
    # Shift the common target's constant so u(0) is rational.
    r, u = 4, F(1, 3)
    scale = r*u**2 + F(3, 2)*u**4
    residual = scale - r*u**2
    c = r*residual
    equal(4*u*residual, 6*u**5)
    equal(2*r*residual - 2*c, 0)
    tangent = 1 / (2*r*u + 6*u**3)
    slopes = set()
    for signs in product((-1, 1), repeat=4):
        s = [(1, 1, 1, 1), (1, -1, 1, 1),
             signs[:2]+(1, 1), signs[2:]+(1, 1)]
        gram = [[sum(x*y for x, y in zip(a, b)) for a in s] for b in s]
        # H has diagonal 10000 and symmetric cross weights 1,10,100,1000.
        score = 10000*r*r + 2*sum(10**(2*i+j)*gram[i][j+2]
                                   for i in range(2) for j in range(2))
        slopes.add(-18*u**5*tangent*score)
        for row in s:
            h = [[8*u**2*x*y + (30*u**4 - 4*residual)*(i == j)
                  for i, x in enumerate(row)] for j, y in enumerate(row)]
            equal(rank(h, True), r)
    return len(slopes), scale, tangent


def slice_test(s, h, step, coefficient, eps):
    nodes = [1, (2*h+1)**2] + [(2*step*j+1)**2 for j in range(1, s+1)]
    weights = [prod(F(v, v-u) for v in nodes if v != u) for u in nodes]
    moments = [sum(t*x**j for t, x in zip(weights, nodes)) for j in range(s+2)]
    equal(moments, [1]+[0]*(s+1))
    f = [1+coefficient*F(u-1, 4) for u in nodes]
    signed = sum(t*y for t, y in zip(weights, f))
    absolute = sum(abs(t)*y for t, y in zip(weights, f))
    equal(signed, 1-F(coefficient, 4))
    endpoint = F(coefficient-4, coefficient+4)
    for u, value in zip(nodes, f):
        square = (1-endpoint)*coefficient*u/4
        equal(abs(square-value) <= endpoint*value, True)
    # Check the exact outer products and a rational damping envelope.
    for j in range(1, s+1):
        ratio = prod(F(s-i+1, s+i) for i in range(1, j+1))
        exact = prod(F(i*i, abs(i*i-j*j)) for i in range(1, s+1) if i != j)
        equal(exact, 2*ratio)
        equal(ratio*(1+F(j*j, 2*s)) <= 1, True)
    return signed, signed + eps*absolute < 0, (absolute+signed)/2 < 3


def moments():
    # Small independent central moment matrix. Signed slice evaluation
    # at 7/2 on all products of monomials of degree at most two.
    sets = [frozenset(c) for j in range(3) for c in combinations(range(7), j)]
    center = F(7, 2)
    power = [prod((center-i)/(7-i) for i in range(j)) for j in range(5)]
    mat = [[power[len(a | b)] for b in sets] for a in sets]
    # Move an independent degree-two block first.
    order = list(range(8, 29)) + list(range(8))
    return rank([[mat[i][j] for j in order] for i in order], True)


def cheb(x, n):
    a, b = F(1), x
    for _ in range(n):
        a, b = b, 2*x*b-a
    return a


def spectral():
    gamma, cap = F(1, 8), 2

    def phi(z):
        return 1 - 2*(z+gamma/2)/(cap+gamma/2)

    equal((phi(-gamma/2), phi(cap)), (1, -1))
    points = [-gamma] + [-gamma/2 + i*(cap+gamma/2)/32 for i in range(33)]
    filt = [cheb(phi(x), 32) for x in points]
    for x, y in zip(points, filt):
        equal(y, 2*cheb(phi(x), 16)**2-1)
    equal(max(map(abs, filt[1:])), 1)
    total = sum(x*x for x in filt)
    weighted = sum(x*y*y for x, y in zip(points, filt))
    return weighted < -gamma*total/4, 32*cap < gamma*total/8


def fourier():
    hits = sum(len(set(block).intersection(range(5))) > 2
               for block in combinations(range(16), 4))
    equal(hits, sum(comb(5, j)*comb(11, 4-j) for j in (3, 4)))
    equal(F(hits, comb(16, 4)) <= comb(5, 2)*F(4, 16)**2, True)
    return hits, F(11, 4), 3*F(11, 4)+1


def budgets():
    exponent = F(1, 32)
    active, ordered = F(21, 100), F(11, 4)
    return (F(5, 2)*active-F(1, 2), (F(7, 2)-exponent)*ordered-F(19, 2),
            F(9, 2)-F(1, 2)-active-ordered-1-exponent,
            (F(1, 2)-exponent)*32-9)


# Tiny ordered bank. Each test follows a lexicographic string of XOR
# digits, using overlapping lists. A charged digit is forced opposite
# the cutoff. The decoder knows batch positions, never global addresses.
BANK = (((0, 1), (2, 1), (3,)), ((2,), (3, 0), (1,)))


def execute_bank(bits, mask, cuts):
    current = list(bits)
    active = set(mask)
    records = []
    outcomes = []
    for tree, cut in zip(BANK, cuts):
        log = []
        passed = True
        for loc, target in zip(tree, cut):
            new = [(i, bits[j]) for i, j in enumerate(loc) if j in active]
            value = sum(bits[j] for j in loc) % 2
            if new:
                if value == target:
                    current[loc[new[0][0]]] ^= 1
                active.difference_update(loc)
                log.append(tuple(new))
            if value != target:
                passed = value > target
                break
        records.append(tuple(log))
        outcomes.append(passed)
        equal(passed, tuple(sum(bits[j] for j in loc) % 2 for loc in tree) >= cut)
    return tuple(current), frozenset(active), tuple(records), tuple(outcomes)


def decode_bank(image, cuts):
    frozen, active, records, _ = image
    current, mask = list(frozen), set(active)
    for tree, cut, log in zip(BANK, cuts, records):
        path = iter(zip(tree, cut))
        for batch in log:
            for loc, target in path:
                equal(active.isdisjoint(loc), True)
                if sum(current[j] for j in loc) % 2 != target:
                    break
            else:
                raise ValueError("missing charged node")
            for i, bit in batch:
                mask.add(loc[i])
                current[loc[i]] = bit
    return tuple(current), mask


def bank():
    counts = [0]*5
    for bits in product(range(2), repeat=4):
        for m in product(range(2), repeat=4):
            mask = {i for i, x in enumerate(m) if x}
            for cuts in product(product(range(2), repeat=3), repeat=2):
                encoded = execute_bank(bits, mask, cuts)
                equal(decode_bank(encoded, cuts), (bits, mask))
                counts[len(mask)-len(encoded[1])] += 1
    equal(sum(counts), 2**14)
    return tuple(counts)


def cube(dim):
    return [(v, v ^ (1 << j)) for v in range(1 << dim)
            for j in range(dim) if v < (v ^ (1 << j))]


def components(n, edges):
    labels = list(range(n))
    for a, b in edges:
        left, right = labels[a], labels[b]
        labels = [left if x == right else x for x in labels]
    return len(set(labels))


def cut_test():
    edges = cube(3)
    cuts = []
    for mask in range(1, 128):
        size = mask.bit_count()
        cut = sum(1 << j for j, (a, b) in enumerate(edges)
                  if ((mask >> a) ^ (mask >> b)) & 1)
        equal(cut.bit_count() >= min(size, 8-size), True)
        cuts.append(cut)
    trees = []
    total = 0
    for mask in range(4096):
        live = [edge for i, edge in enumerate(edges) if mask >> i & 1]
        count = components(8, live)
        upper = 8-len({v for u, v in live})
        equal(count <= upper, True)
        total += count
        if len(live) == 7 and count == 1:
            trees.append(mask)
    for cut in cuts:
        costs = [(cut & t).bit_count() for t in trees]
        equal(sum(costs)*12, len(trees)*7*cut.bit_count())
        equal(2*sum(3*x <= 4*cut.bit_count() for x in costs) >= len(trees), True)
    return len(cuts), len(trees), total


TERMS = (((0, 1), (1, 0), (2, 1)), ((2, 0), (3, 1), (4, 0)),
         ((5, 1), (1, 1)), ((3, 0), (4, 1)), ((0, 0), (5, 0)))


def encode_flags(data, path):
    state, frozen, batches = list(data), list(data), []
    while True:
        term = next((t for t in TERMS if all(state[j] in (None, x) for j, x in t)), ())
        batch = []
        for pos, (j, x) in enumerate(term):
            if state[j] is None:
                batch.append((pos, path[j]))
                frozen[j], state[j] = x, path[j]
        if not batch:
            return tuple(frozen), tuple(batches)
        batches.append(tuple(batch))


def decode_flags(frozen, batches):
    state, original = list(frozen), list(frozen)
    for batch in batches:
        term = next((t for t in TERMS if all(state[j] == x for j, x in t)), ())
        if not term:
            raise ValueError("missing satisfied term")
        for pos, answer in batch:
            j, _ = term[pos]
            original[j], state[j] = None, answer
    return tuple(original)


def flag_test():
    p = F(1, 512)
    ratio = p/(1-p)
    # Two bits per block. There are four equiprobable assignments
    # conditional on either the live or the fully fixed case.
    options = [(x, y) for x, y in product((0, 1, None), repeat=2)
               if (x, y) != (None, None)]
    depths = [0]*4
    for blocks in product(options, repeat=3):
        data = sum(blocks, ())
        hidden = [i for i, x in enumerate(data) if x is None]
        depth = 0
        for answers in product(range(2), repeat=len(hidden)):
            frozen, log = encode_flags(data, dict(zip(hidden, answers)))
            equal(decode_flags(frozen, log), data)
            u = sum(map(len, log))
            equal(frozen.count(None)+u, len(hidden))
            depth = max(depth, u)
        depths[depth] += 1

    def mass(d):
        return ((1-p)/4)**(3-d)*(p/4)**d

    for d in range(3):
        equal(mass(d+1), mass(d)*ratio)
    equal(sum(comb(3, i)*64*mass(i) for i in range(4)), 1)
    equal(12*ratio < F(1, 16), True)
    return tuple(depths)


def semantic():
    edges = cube(2)
    charges = [1, 0, 0, 0]
    hits = [0]*4
    for bits in product(range(2), repeat=8):
        counts = [sum(sum(bits[2*i:2*i+2]) for i, edge in enumerate(edges) if j in edge)
                  for j in range(4)]
        prefix = 2*sum(bits)
        for j in reversed(range(4)):
            equal(prefix, sum(counts[:j+1]))
            equal((prefix-sum(charges[:j+1])) % 2, 1)
            if counts[j] % 2 != charges[j]:
                hits[j] += 1
                break
            prefix -= counts[j]
        else:
            raise ValueError("no violated clause")
    return tuple(hits)


def parity_cost():
    # A mask on the square fixes one bit everywhere and hides
    # the second exactly on live edges. Toggle charge at vertex zero.
    edges = cube(2)
    result = []
    for mask in range(16):
        live = [i for i in range(4) if mask >> i & 1]
        comp = components(4, [edges[i] for i in live])
        feasible = set()
        for bits in product(range(2), repeat=8):
            if any(sum(bits[2*i]+bits[2*i+1] for i, e in enumerate(edges) if j in e) % 2
                   for j in range(4)):
                continue
            feasible.add(tuple(x for i, x in enumerate(bits)
                               if i % 2 == 0 or i//2 not in live))
        cost = F(len(feasible), 2**(8-len(live)))
        equal(cost, F(1, 2**(comp-1)))
        result.append(cost)
    return sum(result)


def data_checks():
    witness = {
        "rank": oblique(),
        "branches": stationary(),
        "fixed": slice_test(9, 10, 1200, 8, F(33, 100)),
        "growing": slice_test(36, 1, 7200, 8*36**2, 1-F(1000, 36**2)),
        "moments": moments(),
        "filter": spectral(),
        "tail": fourier(),
        "budgets": budgets(),
        "transcripts": bank(),
        "cuts": cut_test(),
        "flags": flag_test(),
        "prefix": semantic(),
        "parity": parity_cost(),
    }
    expected = {
        "rank": (6, 3),
        "branches": (16, F(25, 54), F(9, 26)),
        "fixed": (-1, True, True),
        "growing": (-2591, True, True),
        "moments": 21,
        "filter": (True, True),
        "tail": (115, F(11, 4), F(37, 4)),
        "budgets": (F(1, 40), F(5, 128), F(7, 800), 6),
        "transcripts": (1408, 4864, 6144, 3328, 640),
        "cuts": (127, 384, 10131),
        "flags": (185, 166, 121, 40),
        "prefix": (32, 32, 64, 128),
        "parity": F(73, 8),
    }
    equal(witness.keys(), expected.keys())
    obligations = {key: (lambda z, k=key: z[k] == expected[k]) for key in expected}
    damages = {
        "drop-feature": ("rank", (5, 3)),
        "merge-stationary": ("branches", (15, F(25, 54), F(9, 26))),
        "lose-margin": ("fixed", (-1, False, True)),
        "wrong-center": ("growing", (-2592, True, True)),
        "extra-kernel": ("moments", 20),
        "lose-gap": ("filter", (False, True)),
        "omit-factorial": ("tail", (115, F(15, 4), F(41, 4))),
        "spend-slack": ("budgets", (F(1, 40), F(5, 128), F(-1, 800), 6)),
        "shift-charge": ("transcripts", (1408, 4864, 6144, 3329, 639)),
        "drop-tree": ("cuts", (127, 383, 10131)),
        "skip-batch": ("flags", (185, 166, 122, 39)),
        "wrong-leaf": ("prefix", (32, 32, 65, 127)),
        "lose-equation": ("parity", F(74, 8)),
    }
    return witness, obligations, {label: (k, dict(witness, **{k: value}))
                                  for label, (k, value) in damages.items()}


def main():
    witness, obligations, _ = data_checks()
    for name, rule in obligations.items():
        if not rule(witness):
            raise ValueError((name, witness[name]))
    print("84N OK | 13 witnesses | 16384 bank paths | 512 flags | 384 trees | 256 assignments")


if __name__ == "__main__":
    main()
