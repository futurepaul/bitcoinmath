"""Exact finite checks of the Seam 17B constructions and their direct oracles."""
from functools import reduce
from itertools import combinations, product
from math import comb
from operator import xor
from random import Random
import resource


def dot(x, y):
    return (x & y).bit_count() & 1


def span(rows):
    values = [0]
    for v in rows:
        values.extend([x ^ v for x in values])
    return values


def pivots(rows):
    basis = {}
    for v in rows:
        while v:
            j = v.bit_length() - 1
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return basis


def random_basis(n, rng):
    rows = [1 << i for i in range(n)]
    for _ in range(12*n):
        a, b = rng.sample(range(n), 2)
        rows[a] ^= rows[b]
    rng.shuffle(rows)
    return rows


def tree(x, s, inverse=False):
    """Heap 1..2s+1. Nonroot node i has bit i-2. Forward returns the output."""
    y = x
    for i in range(s, 1, -1):
        source = x if inverse else y
        y ^= ((source >> (2*i-2) & 3) == 3) << (i-2)
    return y if inverse else int(y & 3 == 3)


def parents(node):
    while node > 1:
        node //= 2
        yield node


def tree_test():
    rng = Random(170201)
    # Four-leaf control. Four pivots are all the leaves. No boundary variables.
    assert sum(tree(x, 3) for x in range(64)) == 16
    assert all(reduce(xor, (tree(x ^ v, 3) for v in span([4, 8, 16, 32])))
               for x in range(64))
    tests = points = maximum = 0
    for s in (7, 12, 19, 31, 63, 127):
        n = 2*s
        for j in range(16):
            basis = random_basis(n, rng)
            cut = n//2 if j % 2 else max(4, n//5)
            left, right = (pivots(b) for b in (basis[:cut], basis[cut:]))
            for a, b in product(combinations(left, 2), combinations(right, 2)):
                nodes = {p+2 for p in a+b}
                if len({t//2 for t in nodes}) == 4 and all(nodes.isdisjoint(parents(t)) for t in nodes):
                    break
            else:
                # Below the dimension hypothesis a particular pivot list can miss.
                assert min(cut, n-cut) <= 12*(2*s+1).bit_length()+1
                continue
            vec = [left[p] for p in a] + [right[p] for p in b]
            anc = {i for t in nodes for i in parents(t)}
            boundary = {k for t in anc for k in (2*t, 2*t+1)} - nodes - anc
            # No sibling pair, so every strict ancestor sees a boundary factor.
            maxbit = sum(1 << (t-2) for t in boundary)
            y0 = rng.getrandbits(n) & ~maxbit
            directions = span(vec)
            flips = 0
            for w in span([1 << (t-2) for t in boundary]):
                x = tree(y0 ^ w, s, inverse=True)
                flips += reduce(xor, (tree(x ^ v, s) for v in directions))
            assert flips % 2 == 1, (s, nodes, boundary, flips)
            points += len(directions) << len(boundary)
            maximum = max(maximum, len(boundary))
            tests += 1
    print('tree boundary tests, max boundary, forward evaluations', tests, maximum, points)


def subspaces(n, d):
    """All subspaces as bitmaps of their vectors, generated via echelon bases."""
    for lead in combinations(range(n), d):
        free = [(i, j) for i, p in enumerate(lead) for j in range(p) if j not in lead]
        for code in range(1 << len(free)):
            rows = [1 << p for p in lead]
            for b, (i, j) in enumerate(free):
                rows[i] |= (code >> b & 1) << j
            yield rows, sum(1 << x for x in span(rows))


def cross_test():
    n = 6
    spaces = [list(subspaces(n, d)) for d in range(n+1)]
    assert [len(s) for s in spaces] == [1, 63, 651, 1395, 651, 63, 1]
    print('n=6 sweep: gates, min raw both-mixed (3+3, 4+2), '
          'max affine helper flat, max all-coset quadratic dimension')
    for h in (6, 9, 12, 18, 36):
        rng = Random(170210+h)
        gates = [(rng.getrandbits(n+i+1), rng.getrandbits(n+i+1)) for i in range(h)]
        pure = {space: sum(1 << i for i, (l, r) in enumerate(gates)
                           if (space >> (l & 63) | space >> (r & 63)) & 1)
                for level in spaces for _, space in level}
        # Subspaces here are dual coordinate spans. Zero is their only shared vector.
        minima = [h-max((pure[a] | pure[b]).bit_count()
                        for _, a in spaces[d] for _, b in spaces[n-d] if a & b == 1)
                  for d in (3, 2)]
        traces = []
        for x in range(1 << n):
            z = x | 1 << n
            for i, (l, r) in enumerate(gates):
                z |= (dot(z, l) & dot(z, r)) << (n+1+i)
            traces.append(z >> (n+1))
        # The extra terminal multiplies the XOR of all h helpers by x0.
        out = [(x & 1) & (t.bit_count() & 1) for x, t in enumerate(traces)]
        affine = quadratic = 0
        for d, level in enumerate(spaces):
            for rows, _ in level:
                if affine < d and any(all(traces[x] ^ traces[x ^ u] ^ traces[x ^ v]
                                          ^ traces[x ^ u ^ v] == 0
                                          for w in span(rows)
                                          for x in [x0 ^ w] for u, v in combinations(rows, 2))
                                      for x0 in range(1 << n)):
                    affine = d
                if quadratic < d and all(reduce(xor, (out[x ^ t] for t in span(triple))) == 0
                                         for triple in combinations(rows, 3)
                                         for x in range(1 << n)):
                    quadratic = d
        print(h, *minima, affine, quadratic)


def bucket_sum(rows, cols, b):
    """Signed parity inner products modulo 2^(2b+2). Small dense loops in place of FMM."""
    d = max(x.bit_length() for x, _ in rows + cols)
    assert len(rows) == len(cols) and len(rows) % (1 << b) == 0
    p = 2*b+2
    masks = [s for s in range(1 << d) if s.bit_count() < p]
    def make_blocks(items):
        return [[sum(t for x, t in items[i:i+(1 << b)] if x & s == s) for s in masks]
                for i in range(0, len(items), 1 << b)]
    result = 0
    for row, col in product(make_blocks(rows), make_blocks(cols)):
        v = sum((-2)**s.bit_count()*a*z for s, a, z in zip(masks, row, col))
        v = ((v + (1 << (p-1))) % (1 << p)) - (1 << (p-1))
        assert abs(v) <= 1 << (2*b)
        result += v
    return result


def rank_test():
    rng = Random(170203)
    for m in (3, 4, 5, 6):
        for b in (1, 2):
            a = [(x | rng.randrange(1 << m) << m, rng.choice((-1, 1)))
                 for x in range(1 << m)]
            z = [(rng.randrange(1 << m) | x << m, rng.choice((-1, 1)))
                 for x in range(1 << m)]
            assert bucket_sum(a, z, b) == sum(s*t*(1-2*dot(x, y)) for x, s in a for y, t in z)
    # A single guessed table with outer slices, arbitrary affine flats, and shifts.
    k, outer, rank = 4, 2, 4
    n = 2*k+outer
    u, v = (rng.choices(range(1 << rank), k=1 << (k+outer)) for _ in range(2))
    def coord(address):
        j = address >> (2*k) << k
        return j | (address & 15), j | (address >> k & 15)
    def witness(address):
        i, j = coord(address)
        return dot(u[i], v[j])
    calls = tiles = 0
    errors = set(Random(170208).sample(range(1 << n), 17))
    for d in range(5):
        for _ in range(5):
            checks = random_basis(n, rng)[:d]
            origin, delta = (rng.randrange(1 << n) for _ in range(2))
            direct = sum(1-2*(witness(x) ^ witness(x ^ delta)) for x in range(1 << n)
                         if all(dot(x ^ origin, t) == 0 for t in checks))
            total = 0
            for mask, c in product(span(checks), range(1 << outer)):
                rr, cc = [], []
                for i in range(1 << k):
                    a, z = i | (c << (2*k)), i << k
                    rr.append((u[coord(a)[0]] | u[coord(a ^ delta)[0]] << rank,
                               1-2*dot(a ^ origin, mask)))
                    cc.append((v[coord(a)[1] | i] | v[coord((a | z) ^ delta)[1]] << rank,
                               1-2*dot(z, mask)))
                total += bucket_sum(rr, cc, 1)
                calls += 1
            assert total == direct << d
            # Match the two sets of affine constraint labels before counting.
            def label(x):
                return tuple(dot(x, t) for t in checks)
            matched = area = 0
            for c in range(1 << outer):
                left, right = {}, {}
                for i in range(1 << k):
                    a = i | (c << (2*k))
                    z = (i << k) | (c << (2*k))
                    row = u[coord(a)[0]] | u[coord(a ^ delta)[0]] << rank
                    col = v[coord(z)[1]] | v[coord(z ^ delta)[1]] << rank
                    left.setdefault(label(a), []).append((row, 1))
                    right.setdefault(label(origin ^ (i << k)), []).append((col, 1))
                for key in left.keys() & right.keys():
                    small, large = sorted((left[key], right[key]), key=len)
                    size = len(small)
                    assert size >= 1 << (k-d) and len(large) % size == 0
                    area += size*len(large)
                    for start in range(0, len(large), size):
                        matched += bucket_sum(small, large[start:start+size], int(size >= 2))
                        tiles += 1
            assert area == 1 << (n-d) and matched == direct
            for x in errors ^ {e ^ delta for e in errors}:
                if label(x ^ origin) == (0,)*d:
                    matched -= 2*(1-2*(witness(x) ^ witness(x ^ delta)))
            corrected = sum(1-2*(witness(x) ^ witness(x ^ delta) ^ (x in errors)
                                 ^ ((x ^ delta) in errors)) for x in range(1 << n)
                            if label(x ^ origin) == (0,)*d)
            assert matched == corrected
    print('F,G tests, flat tests, ungrouped-key bucket calls, matched tiles', 8, 25, calls+8, tiles)


def evaluate(route, x):
    # 0 is a constant. The optional complement is separate from the source.
    return sum(((int(i > 0 and x >> (i-1) & 1)) ^ b) << j
               for j, (i, b) in enumerate(route))


def route_steps(route):
    """Compile an arbitrary signed projection, writing one cell at a time."""
    n = len(route)
    first = {}
    for j, (i, _) in enumerate(route):
        if i:
            first.setdefault(i, j)
    state = [(i+1, 0) for i in range(n)] + [(0, 0)]
    steps = [tuple(state)]
    def write(j, src, flip=0):
        i, b = (0, 0) if src is None else state[src]
        state[j] = i, b ^ flip
        steps.append(tuple(state))
    for i, j in first.items():
        k = state.index((i, 0))
        if k != j:
            write(n, j)
            write(j, k)
            write(k, n)
            write(n, None)
    for j, (i, _) in enumerate(route):
        if not i:
            write(j, None)
        elif first[i] != j:
            write(j, first[i])
    for j, (_, flip) in enumerate(route):
        if flip:
            write(j, j, 1)
    assert tuple(state) == route + ((0, 0),)
    return steps


def walk(start, end, edge, shift, port, flag):
    """Tagged vertices. The two data addresses differ in at most one pinned bit."""
    def ramp(v):
        nodes = [v]
        for i in range(edge.bit_length()):
            if edge >> i & 1:
                nodes.append(nodes[-1] ^ (1 << (port+i)))
        return nodes + [nodes[-1] ^ flag]
    path, other = ramp(start), ramp(end)
    middle = len(path)-1
    diff = start ^ end
    assert start >> shift != end >> shift and (diff & ((1 << shift)-1)).bit_count() <= 1
    while diff:
        bit = diff & -diff
        path.append(path[-1] ^ bit)
        diff ^= bit
    assert path[-1] == other[-1]
    path.extend(reversed(other[:-1]))
    return path, middle


def verifier_test():
    n = 3
    zero = (0, 0)
    for route in product(product(range(n+1), range(2)), repeat=n):
        steps = route_steps(route)
        assert all(sum(a != b for a, b in zip(u, v)) <= 1 for u, v in zip(steps, steps[1:]))
        for x in range(1 << n):
            assert evaluate(steps[0], x) == x and evaluate(steps[-1], x) == evaluate(route, x)
    paths = [((2, 0), (3, 0), (1, 0)), ((1, 0), (1, 0), (3, 1)),
             ((0, 1), (3, 1), (2, 0))]
    signs = [1, 0, 1, 0]
    # Stored named values are unsigned. Route endpoint is common proof tag 0.
    shift, next_id, edges, starts = n+1, 1, [], []
    for route in paths:
        states = route_steps(route)
        ids = list(range(next_id, next_id+len(states))) + [0]
        next_id += len(states)
        starts.append(ids[0])
        for u, v, old, new in zip(ids, ids[1:], states, states[1:]+[states[-1]]):
            edges.append((u, v, old, new, 2, 0))
    routes = len(edges)
    starts.append(next_id)
    identity = tuple((i+1, 0) for i in range(n)) + (zero,)
    for i, j, weight in ((0, 1, -1), (0, 3, 2), (1, 3, 2), (3, 2, -1)):
        edges.append((starts[i], starts[j], identity, identity, weight, signs[i] ^ signs[j]))
    port = shift + next_id.bit_length()
    flag = 1 << (port + (4*len(edges)).bit_length())
    ref = 2*flag
    tests, copies, query_ids = [], [], {}
    for x in range(1 << n):
        score = []
        for idx, (u, v, old, new, weight, parity) in enumerate(edges):
            a = evaluate(old, x) | u << shift
            b = evaluate(new, x) | v << shift
            changed = [i for i, (s, t) in enumerate(zip(old, new)) if s != t]
            pinned = sorted({q[0] for i in changed for q in (old[i], new[i]) if q[0]})
            branch = sum((x >> (i-1) & 1) << j for j, i in enumerate(pinned))
            assert len(pinned) <= 2
            edge = 4*idx+branch+1
            path, mid = walk(a, b, edge, shift, port, flag)
            copies.extend((p, a if j <= mid else b) for j, p in enumerate(path))
            for j, (p, q) in enumerate(zip(path, path[1:])):
                assert (p ^ q).bit_count() == 1
                key = (idx, branch, j)
                assert query_ids.setdefault(key, (p ^ q, p & (p ^ q))) == (p ^ q, p & (p ^ q))
                score.append((p, q, weight if j == mid else abs(weight), parity if j == mid else 0))
                score.append((p ^ ref, q ^ ref, abs(weight), 0))
        for t, sign, weight in zip(starts, signs, (-1, -1, 1, 3)):
            p = x | t << shift
            score.append((p, p ^ ref, weight, sign))
        tests.append(score)
    def penalty(u, v, w, z):
        return u*v-2*u*z-2*v*z+3*z+z*w
    def check(table, honest=False):
        influence_score = actual = 0
        for x, score in enumerate(tests):
            failures = [table[p] ^ table[p ^ ref] ^ s
                        for p, s in zip((evaluate(r, x) for r in paths), signs)]
            violation = int(all(failures))
            local = [table[x | t << shift] ^ table[(x | t << shift) ^ ref] ^ sign
                     for t, sign in zip(starts, signs)]
            bad = sum(a != b for a, b in zip(failures, local))
            expected = 2*penalty(*local) + 2*bad
            raw = sum(a*(table[p] ^ table[q] ^ s) for p, q, a, s in score)
            assert raw >= expected >= 2*violation
            if honest:
                assert raw == 2*violation
            actual += raw
            # Average both orientations of each **same** single-bit derivative.
            influence_score += sum(a*(table[p ^ t] ^ table[q ^ t] ^ s)
                                   for p, q, a, s in score for t in (0, p ^ q))
        assert 2*actual == influence_score
    for truth in range(1 << (1 << n)):
        values = {x: truth >> x & 1 for x in range(1 << n)}
        for x in range(1 << n):
            for i, route in enumerate(paths):
                values[x | starts[i] << shift] = values[evaluate(route, x)]
            values[x | starts[-1] << shift] = ((values[x | starts[0] << shift] ^ signs[0])
                                                & (values[x | starts[1] << shift] ^ signs[1]))
        # Fill hidden tags on the visited images. Alias conflicts would break completeness.
        for idx in range(routes):
            u, v, old, new, _, _ = edges[idx]
            for x in range(1 << n):
                p = evaluate(old, x) | u << shift
                q = evaluate(new, x) | v << shift
                assert values.setdefault(q, values[p]) == values[p]
        for p, a in copies:
            assert values.setdefault(p, values[a]) == values[a]
        values.update({p ^ ref: 0 for p in values})
        check(values, True)
    rng = Random(170204)
    keys = sorted({p for score in tests for a, b, _, _ in score for p in (a, b)})
    for _ in range(200):
        check({p: rng.getrandbits(1) for p in keys})
    for p in keys:
        values[p] ^= 1
        check(values)
        values[p] ^= 1
    print('projection maps, route edges, influence calls, proof positions, honest/corrupt tables',
          8**3, routes, 2*len(query_ids)+4, len(keys), 256, len(keys)+200)


def short_mask_test():
    """Group selected cubic violations by an adaptively found variable cover."""
    rng = Random(170205)
    maximum = 0
    for n in (10, 50, 100):
        m = 426*n//100
        for _ in range(16):
            terms = [(rng.sample(range(n), 3), rng.randrange(1 << n)) for _ in range(52*m//100)]
            # Conditional expectation, common denominator 512 for p = 3/8.
            def cost(part):
                total = 512*(len(part)-sum(part)) + 320*(n-len(part))
                for clause, _ in terms:
                    touched = [part[j] for j in clause if j < len(part)]
                    if all(touched):
                        total += 8**len(touched)*3**(3-len(touched))
                return total
            outside = []
            for j in range(n):
                outside.append(min((False, True), key=lambda b: cost(outside + [b])))
            for clause, _ in terms:
                if all(outside[j] for j in clause):
                    outside[clause[0]] = False
            groups = {}
            for clause, signs in terms:
                head = next(j for j in clause if not outside[j])
                pair = sum(1 << j for j in clause if j != head)
                groups.setdefault(head, []).append((pair, signs))
            bill = len(terms)+len(groups)
            assert 512*bill <= 512*len(terms)+cost([]) < 3*n*512
            maximum = max(maximum, bill)
            for _ in range(24):
                x = rng.getrandbits(n)
                direct = sum(all((x ^ s) >> j & 1 for j in clause) for clause, s in terms)
                result = 0
                for head, items in groups.items():
                    q = 0
                    for pair, signs in items:
                        y = int((x ^ signs) & pair == pair)
                        q ^= y
                        result ^= (signs >> head) & y
                    result ^= (x >> head) & q
                assert result == direct & 1
    print('short parity tests, sampled assignments, max bill at n=100', 48, 48*24, maximum)


def audit():
    print('LowMC: n, boxes, rounds, vector, equality, rounds in 3n/6n')
    for n, boxes, rounds in ((128, 10, 20), (192, 10, 30), (256, 10, 38),
                             (129, 43, 4), (192, 64, 4), (255, 85, 4)):
        cost = 3*boxes*rounds
        assert cost > 3*n and cost+n-1 <= 6*n
        print(n, boxes, rounds, cost, cost+n-1, n//boxes, 2*n//boxes)
    assert 3*426-1 == 1277 and 2*426 == 852
    # A small instance of the feature-width comparison.
    assert sum(comb(2048, j) for j in range(17)) < 1 << 170
    for u, v, w, z in product(range(2), repeat=4):
        e = u*v-2*u*z-2*v*z+3*z+z*w
        assert e >= u*v*w and (z != u*v or e == u*v*w)
        assert 2*e == -u-v+w+3*z-(u^v)+2*(u^z)+2*(v^z)-(z^w)


def main():
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (768 << 20, hard))
    audit()
    short_mask_test()
    tree_test()
    cross_test()
    rank_test()
    verifier_test()
    print('peak KiB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)


if __name__ == '__main__':
    main()
