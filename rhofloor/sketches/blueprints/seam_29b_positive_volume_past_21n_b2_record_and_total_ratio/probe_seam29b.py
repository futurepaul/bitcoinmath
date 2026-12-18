#!/usr/bin/env python3
"""Seam 29B. Exhaustive finite certificates and hostile control cases."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod

B, R, T = range(2), range(4), range(16)
I, X, Y = (1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 0)
E = ((-1, 0, 1, 1), (1, 0, 0, 0))


def mask(xs):
    return sum(x << i for i, x in enumerate(xs))


def bit(x, i):
    return (x >> i) & 1


def rank(rows):
    a = [list(map(F, r)) for r in rows]
    k = 0
    for j in range(len(a[0])):
        i = next((i for i in range(k, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        top = a[k][j]
        a[k] = [x / top for x in a[k]]
        for i in range(k + 1, len(a)):
            if a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[k])]
        k += 1
    return k


def subsets(n):
    return range(1 << n)


def bits(p):
    return [sum(bit(x, j) << i for j, i in enumerate(p)) for x in subsets(len(p))]


def cols(t, p):
    n = len(t).bit_length() - 1
    a = bits(p)
    return tuple(mask(t[u | v] for u in a) for v in bits([i for i in range(n) if i not in p]))


def flat_rank(t, p):
    return rank([[bit(c, i) for i in subsets(len(p))] for c in cols(t, p)])


# Width and pinning. A cut counts edges, vertex separation counts prefix vertices.
def layout(n, edges):
    adj = [0] * n
    for i, j in edges:
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    c = [sum(bit(s, i) != bit(s, j) for i, j in edges) for s in subsets(n)]
    v = [sum(bool(bit(s, i) and a & ~s) for i, a in enumerate(adj)) for s in subsets(n)]

    def best(cost):
        dp = [0]
        for s in range(1, 1 << n):
            dp.append(max(cost[s], min(dp[s ^ (1 << i)] for i in range(n) if bit(s, i))))
        # Reconstruct a minimizing order and separately count incident edges.
        s, order = (1 << n) - 1, []
        while s:
            i = min((i for i in range(n) if bit(s, i)), key=lambda i: dp[s ^ (1 << i)])
            order.append(i)
            s ^= 1 << i
        order.reverse()
        cuts = []
        for j in range(n + 1):
            left = set(order[:j])
            cuts.append([x if x in left else y for x, y in edges if (x in left) != (y in left)])
        assert max(len(u if cost is c else set(u)) for u in cuts) == dp[-1]
        return dp[-1]
    return best(c), best(v), min(c[s] for s in subsets(n) if s.bit_count() == n // 2)


def core(n, edges):
    # Actual multigraph pruning and suppression. An isolated cycle leaves no cubic vertices.
    live = set(range(n))
    edges = list(edges)
    while True:
        deg = Counter(x for e in edges for x in e)
        vertex = next((x for x in sorted(live) if deg[x] < 3), None)
        if vertex is None:
            assert all(deg[x] == 3 for x in live)
            return len(live)
        ends = [y if x == vertex else x for x, y in edges if vertex in (x, y)]
        edges = [e for e in edges if vertex not in e]
        live.remove(vertex)
        if len(ends) == 2:
            edges.append(tuple(ends))


def check_graphs():
    petersen = [(i, (i+1) % 5) for i in range(5)] + [(i, i+5) for i in range(5)]
    petersen += [(5+i, 5+(i+2) % 5) for i in range(5)]
    cube = [(i, i ^ (1 << j)) for i in range(8) for j in range(3) if not bit(i, j)]
    cases = [(4, list(combinations(R, 2))), (6, list(product(range(3), range(3, 6)))),
             (8, cube), (10, petersen)]
    widths, tests = [], 0
    for n, edges in cases:
        widths.append(layout(n, edges))
        for k in (1, 2, 3):
            for group in combinations(edges, k):
                remain = [e for e in edges if e not in group]
                if core(n, remain) != n - 2*k:
                    # A separated tree can make total core size strictly larger.
                    assert core(n, remain) > n - 2*k
                    continue
                subdiv = remain + [e for i, (a, b) in enumerate(group)
                                   for e in [(a, n+i), (n+i, b)]]
                assert core(n+k, subdiv) == n
                # Pinning a permutation slice contracts the chain without severing it.
                assert core(n, remain + list(group)) == n
                tests += 1
    assert widths == [(4, 3, 4), (5, 3, 5), (5, 4, 4), (6, 5, 5)], widths
    print("Cubic (cw,pw,bisection)", widths, "subdivisions", tests)
    # All binary slices. A rectangle rewires to two unary factors. All other
    # slices still represent a two-ended relation. Test joining in both contexts.
    rectangle = []
    for m in T:
        rows = [any(bit(m, 2*i+j) for j in B) for i in B]
        cols_ = [any(bit(m, 2*i+j) for i in B) for j in B]
        rect = all(bit(m, 2*i+j) == (rows[i] and cols_[j]) for i, j in product(B, repeat=2))
        if rect:
            rectangle.append(m)
        for l, r in product(T, repeat=2):
            for a, b in product(B, repeat=2):
                val = any(bit(l, 2*a+i) and bit(m, 2*i+j) and bit(r, 2*j+b)
                          for i, j in product(B, repeat=2))
                if rect:
                    assert val == (any(bit(l, 2*a+i) and rows[i] for i in B) and
                                   any(bit(r, 2*j+b) and cols_[j] for j in B))
                assert val == bool(bit(M[M[l][m]][r], 2*a+b))
    assert len(rectangle) == 10 and 6 not in rectangle and 9 not in rectangle
    resistant = [(a, b) for a, b in product(T, repeat=2)
                 if a not in rectangle and b not in rectangle and not a & b]
    assert resistant == [(6, 9), (9, 6)]


def gate_eval(n, gates, x):
    wires = [bit(x, i) for i in range(n)]
    for i, j, m in gates:
        wires.append(bit(m, 2*wires[i]+wires[j]))
    return wires[-1]


def specialize(n, gates, pins):
    # Each wire represented by a constant or a possibly complemented live node.
    w = [(None, pins[i]) if i in pins else (i, 0) for i in range(n)]
    out = []
    for u, v, m in gates:
        a, b = w[u], w[v]
        s = sorted({i for i, _ in (a, b) if i is not None})
        def reduce_cell(z):
            def read(pair):
                i, inv = pair
                return (0 if i is None else bit(z, len(s)-1-s.index(i))) ^ inv
            return bit(m, 2*read(a)+read(b))
        truth = [reduce_cell(z) for z in subsets(len(s))]
        if len(set(truth)) == 1:
            w.append((None, truth[0]))
        elif len(s) < 2 or truth[0:2] == truth[2:]:
            w.append((s[-1], truth[0]))
        elif truth[::2] == truth[1::2]:
            w.append((s[0], truth[0]))
        else:
            w.append((n+len(out), 0))
            out.append((*s, mask(truth)))
    node, inv = w[-1]
    live = set() if node is None else {node}
    for i in reversed(range(len(out))):
        if n+i in live:
            live.update(out[i][:2])
    for x in subsets(n):
        if all(bit(x, i) == val for i, val in pins.items()):
            z = 0 if node is None else bit(x, node) if node < n else gate_eval(n, out[:node-n+1], x)
            assert z ^ inv == gate_eval(n, gates, x)
    return sum(i >= n for i in live)


def elimination():
    count = 0
    for a, b, c in product(T, repeat=3):
        gates = [(0, 1, a), (0, 2, b), (3, 4, c)]
        for v in B:
            assert specialize(3, gates, {0: v}) <= 1
            count += 1
    bills = []
    for d in range(2, 8):
        n = d + 1
        # d distinct uses of x0 followed by an OR chain of all resulting bits.
        gates = [(0, i+1, 6) for i in range(d)]
        acc = n
        for i in range(1, d):
            gates.append((acc, n+i, 14))
            acc = n+len(gates)-1
        for v in B:
            assert len(gates) - specialize(n, gates, {0:v}) == d
        bills.append(d)
    # Adjacent XOR gates can both disappear under a shared affine substitution.
    for k in B:
        for x in subsets(3):
            a, b, c = (bit(x, j) for j in range(3))
            original = a | ((a ^ k) << 1) | (b << 2) | (c << 3)
            assert gate_eval(4, [(0,1,6), (4,2,6), (5,3,8)], original) == ((k ^ b) & c)
    for n in range(3, 10):
        # A path of n-2 ternary XOR checks with exterior free ends.
        g = [(i, i+1) for i in range(n-3)]
        assert layout(n-2, g)[0] <= 1 and core(n-2, g) == 0
        for x in subsets(n):
            hits = 0
            for y in subsets(n-3):
                word = [bit(x, 0)] + [bit(y, j) for j in range(n-3)] + [bit(x, n-1)]
                hits += all(word[j] ^ word[j+1] == bit(x, j+1) for j in range(n-2))
            assert hits == (x.bit_count() % 2 == 0)
    print("Pin tests", count, "sharp direct-use bills", bills)


def xor_release():
    # Two split sites on a 4-cycle. A trace contributes XORs of vertex labels.
    # The residual has both deterministic and ambiguous examples.
    graph = [(0, 1), (1, 2), (2, 3), (3, 0)]
    pairs = [(0, 2), (1, 3)]
    assert core(4, graph+pairs) == 4 and core(4, graph) == 0
    count = 0
    for k in range(64):
        tables = [((37+23*i)*(2*k+1)) % 255+1 for i in R]
        words = set()
        for x in subsets(2):
            for y in subsets(8):
                if all(bit(tables[i], 4*bit(y, (i-1)%4) + 2*bit(y, i) + bit(y, 4+i)) for i in R):
                    if all(bit(x, j) == bit(y, a+4) ^ bit(y, b+4)
                           for j, (a, b) in enumerate(pairs)):
                        words.add(x)
        generated = set()
        for y in subsets(4):
            choices = []
            for i in R:
                row = 4*bit(y, (i-1)%4) + 2*bit(y, i)
                choices.append([z << (i % 2) for z in B if bit(tables[i], row+z)])
            for a, b, c, d in product(*choices):
                generated.add(a ^ b ^ c ^ d)
        assert words == generated
        count += len(words)
    assert count > 20
    print("Split-site sums", count)


# The batch descent uses only one type of gate of growing arity.
def tag(tags, source, target):
    return int(sorted(tags) == list(range(len(tags))) and
               all(source[i] == target[j] for i, j in enumerate(tags)))


def tag_tests():
    # Reverse a stable tagged sort by using indices of original records as tags.
    total = 0
    for h in (1, 2):
        N = 1 << h
        for items in product(range(N), repeat=N):
            expected = tuple(sorted(range(N), key=items.__getitem__))
            ans = []
            for p in permutations(range(N)):
                ordered = tuple(items[i] for i in p)
                if all((ordered[i], p[i]) < (ordered[i+1], p[i+1]) for i in range(N-1)):
                    assert tag(p, ordered, items)
                    ans.append(p)
            assert ans == [expected]
        # Equality tags from two lists, including bad tags, duplicate payloads
        # and arbitrary unoccupied addresses.
        for tags in product(range(N), repeat=N):
            first = [i << (h+1) for i in tags] + [(N+i) << (h+1) for i in range(N)]
            gate = int(len(set(first)) == 2*N)
            assert gate == int(sorted(tags) == list(range(N)))
            if not gate:
                continue
            for a in product(range(N), repeat=N):
                low = [(j << (h+2)) | (x << 1) for j, x in zip(tags, a)]
                for b in product(range(N), repeat=N):
                    # Use the full product of selector sums, computing collisions
                    # separately since words with distinct first fields cannot collide.
                    count = 1
                    for i, y in enumerate(b):
                        dummy = (i << (h+2)) | (1 << (h+1))
                        test = (i << (h+2)) | (y << 1)
                        count *= (dummy not in low) - (test not in low)
                    if h == 1 or (a == (0, 1, 2, 3) and b[0] == 0):
                        raw = 0
                        for s in subsets(N):
                            last = [(i << (h+2)) | ((b[i] << 1) if bit(s, i) else 1 << (h+1))
                                    for i in range(N)]
                            if len(set(low+last)) == 2*N:
                                raw += (-1)**s.bit_count()
                        assert raw == count
                    assert count == tag(tags, a, b)
                    total += 1
    print("Tag equality and stable ties", total)


# Small field specialization and the histogram trick. The first ring is
# Q[sqrt(2)] and the second F_5[z]/(z^2-2). Pairs store coefficients in (1,z).
def arith(a, b, p, times=False):
    u, v = a
    x, y = b
    r, s = (u*x+2*v*y, u*y+v*x) if times else (u+x, v+y)
    return (r % p, s % p) if p else (r, s)


def multiply(seq, p):
    a = (1, 0)
    for b in seq:
        a = arith(a, b, p, True)
    return a


def compress_rows(keys, weights, p):
    # Sort records explicitly, delimit runs, then verify binary exponentiation
    # via independent carry-save counters on one-hot requests.
    ordered = sorted(keys)
    start = 0
    factors = []
    counts = []
    for k, v in enumerate(weights):
        j = start
        while j < len(keys) and ordered[j] == k:
            j += 1
        count = j-start
        counts.append(count)
        start = j
        bucket = [int(i == k) for i in keys]
        field = []
        while bucket:
            next_row = []
            while len(bucket) >= 3:
                x, y, z = bucket.pop(), bucket.pop(), bucket.pop()
                bucket.append(x ^ y ^ z)
                next_row.append((x & y) | (z & (x ^ y)))
            if len(bucket) == 2:
                x, y = bucket
                field.append(x ^ y)
                next_row.append(x & y)
            else:
                field.append(bucket[0])
            bucket = next_row
        assert mask(field) == count
        for b in field:
            if b:
                factors.append(v)
            v = arith(v, v, p, True)
    assert start == len(keys)
    return multiply(factors, p), counts


def field_tests():
    # An inconsistent reduction at 2 and a consistent one at 5.
    assert all(2*y % 2 != 1 for y in B)
    assert all(x*x % 5 != 2 for x in range(5))
    assert len({multiply(((x, y), (2, 3)), 5) for x, y in product(range(5), repeat=2)}) == 25
    # Coefficient columns 1,x,y,x^2,xy,y^2 for f1=x^2-2 and (1,x,y)f2 with f2=2y-1.
    a = [(-2,0,0,1,0,0), (-1,0,2,0,0,0), (0,-1,0,0,2,0), (0,0,-1,0,0,2)]
    assert rank(a) == 4 and rank(a+[(1,0,0,0,0,0)]) == 5
    def convert(t):
        return tuple(x.numerator*pow(x.denominator, -1, 5) % 5 for x in map(F, t))
    weights = [(1,0), (0,1), (F(1,2),0), (1,-1), (-1,0)]
    modular = list(map(convert, weights))
    total = 0
    for n in range(7):
        for ks in product(range(5), repeat=n):
            u = multiply((weights[k] for k in ks), 0)
            v = compress_rows(ks, weights, 0)[0]
            w = compress_rows(ks, modular, 5)[0]
            assert u == v and convert(u) == w
            total += 1
    # Replace an equality by a signed pair A,A^{-1} on each of three edges
    # of a cycle. Guess the scalar counts for the WHOLE product before
    # applying the prime-field projection. Do not project the local factors.
    for p in (0, 5):
        q = F(1,2) if not p else 3
        zero, one, z = (0,0), (1,0), (0,1)
        left = [one,z,z,(-1,0)]
        # left^2 = 3 I
        inv = F(1,3) if not p else 2
        right = [arith(x, (inv,0), p, True) for x in left]
        A = left + right + [(q,0), z]
        assert multiply([A[8], A[9], A[9]], p) == one
        for x in subsets(3):
            hist = Counter()
            direct = zero
            for r in subsets(3):
                ks = tuple(k for i in range(3) for k in
                           (2*bit(x,i)+bit(r,i), 4+2*bit(r,i)+bit(x,(i+1)%3)))
                direct = arith(direct, multiply((A[k] for k in ks), p), p)
                hist[tuple(ks.count(i) for i in range(len(A)))] += 1
            rebuilt = zero
            for exps, multiplicity in hist.items():
                seq = [i for i, e in enumerate(exps) for _ in range(e)]
                term = compress_rows(seq, A, p)[0]
                rebuilt = arith(rebuilt, arith((multiplicity,0), term, p, True), p)
            assert rebuilt == direct == (int(x in (0, 7)), 0)
    # The projection of z is zero although its square has projection two.
    assert multiply([(0,1)]*2, 5)[0] == 2
    print("Grouped scalar products", total, "cyclic contractions", 16)


def recurrence_tests():
    # Independent finite unfolding of the size recurrence in the report.
    tested = 0
    for log_h in (16, 32, 64):
        h = 1 << log_h
        for a_inv in (4, 8):
            r = F(1, 1 << (log_h//(2*a_inv)))
            floor = (1 << (log_h//(2*a_inv))) + 1
            for A in (2, 7, 11):
                log_n = h*A
                steps = (log_n * 2*a_inv + log_h-1)//log_h
                if h > (1 << 16):
                    # Compare logarithms of exact powers of two.
                    assert (steps-1)*(log_h//(2*a_inv)) < log_n <= steps*(log_h//(2*a_inv))
                    assert steps * (9*log_h) <= (2*a_inv*A+1)*9*h
                else:
                    # Unfold in blocks by binary composition.
                    def iterate(n):
                        if n == 0:
                            return F(1), F(0)
                        a, b = iterate(n//2)
                        a, b = a*a, b*(1+a)
                        if n % 2:
                            return r*a, r*b+floor
                        return a, b
                    a, b = iterate(steps)
                    assert a*(1 << log_n) <= 1 and a*(1 << log_n) > r
                    assert b*(1-r) == floor*(1-a) and b < 2*floor
                tested += 1
    print("Iteration budgets", tested)


# Signed cycles. Consecutive positions have low bit first in every flattening.
def multiply2(a, b):
    return tuple(a[i]*b[j]+a[i+1]*b[j+2] for i in (0,2) for j in B)


def signed(seq, terminal=E):
    states = [I]
    for b in seq:
        states.extend([multiply2(a, b) for a in states])
    return tuple(sum(x*y for x, y in zip(a, b)) for b in terminal for a in states)


def exhaustive_trace(seq):
    n = len(seq)+1
    out = []
    for x in subsets(n):
        ans = 0
        for y in subsets(n):
            a = E[bit(x,n-1)][2*bit(y,0)+bit(y,n-1)]
            for i, b in enumerate(seq):
                a *= (b if bit(x,i) else I)[2*bit(y,i)+bit(y,i+1)]
            ans += a
        out.append(ans)
    assert tuple(out) == signed(seq) and set(out) == {0,1}
    return tuple(out)


# Boolean support masks. Between its ends, a two-site path is a union
# of two rectangles in (first exterior, first end) x (second exterior, second end).
def bool_mul(a, b):
    return mask(int(any(bit(a,2*i+k) and bit(b,2*k+j) for k in B))
                for i, j in product(B, repeat=2))


M = [[bool_mul(a, b) for b in T] for a in T]


def canon(h):
    return min(tuple(M[M[s][x]][t] for x in h) for s, t in product((6,9), repeat=2))


def catalog():
    hs = {(M[a][c], M[b][c], M[a][d], M[b][d]) for a,b,c,d in product(T, repeat=4)}
    rectangles = {tuple(mask(bit(a, 2*x+i) & bit(b, 2*y+j) for i,j in product(B, repeat=2))
                        for y,x in product(B, repeat=2)) for a,b in product(T, repeat=2)}
    assert hs == {tuple(x | y for x, y in zip(a,b)) for a,b in product(rectangles, repeat=2)}
    g = sorted({canon(h) for h in hs})
    assert (len(rectangles), len(hs), len(g)) == (226,8776,2344)
    return {h: tuple(mask(int(bool(x & m)) for x in h) for m in T) for h in g}


D = catalog()


@lru_cache(None)
def candidates(c):
    return [h for h, d in D.items() if c.issubset(d)]


@lru_cache(None)
def chain(c):
    # Each element of c is a set of allowed three-bit masks for ONE outside input.
    # End order y - x - z. The masks have index x + 2z + 4y.
    need = {frozenset((v >> j) & 15 for v in w) for w in c for j in (0,4)}
    for h in candidates(frozenset(next(iter(x)) for x in need if len(x) == 1)):
        d = D[h]
        if any(x.isdisjoint(d) for x in need):
            continue
        options = [[d[j] for j in m] for m in M]
        for u,v in product(options, repeat=2):
            got = {a + (b << 4) for a,b in zip(u,v)}
            if all(not x.isdisjoint(got) for x in c):
                return True
    return False


def plain(c):
    return chain(frozenset(frozenset([v]) for v in c))


@lru_cache(None)
def four(c, restrict=None):
    # First two bits along a double arm, from center outwards. For each
    # opposite-end label, read off all possible near-end entries, keeping
    # each entry independently. This relaxation can only ADD solutions.
    pairs = frozenset((u >> j) & 15 for u in c for j in (0,4,8,12))
    answers = set()
    for h in candidates(pairs):
        if restrict is not None and h != restrict:
            continue
        d = D[h]
        for typ in B:
            def options(u, e):
                a = [{bit(m, e+2*z) for m in T if d[m] == ((u >> (4*xy)) & 15)}
                     for xy in R for z in B]
                if typ:
                    a = [a[i] for i in (0,2,1,3,4,6,5,7)]
                return frozenset(mask(v) for v in product(*a))
            allowed = frozenset(options(u,e) for u in c for e in B)
            if chain(allowed):
                answers.add((typ,h))
    return tuple(sorted(answers))


def check_positive_controls():
    # Actual positive kernels with known realizations. Include all singleton
    # end masks, so the checks cannot pass just by accepting constant data.
    def tr(a):
        return (a & 9) | (bit(a,1) << 2) | (bit(a,2) << 1)

    def path(a,b,d):
        return M[M[a][b]][d]
    tests = 0
    for k in range(30):
        s = [(1+(k*(2*i+1)+i*i+7*i) % 14, 1+(i+3*k*k+2*k*i) % 14) for i in range(5)]
        h = [M[s[0][bit(x,0)]][s[1][bit(x,1)]] for x in R]
        triple = {mask(bit(M[s[4][bit(i,2)]][h[i & 3]], e) for i in range(8)) for e in R}
        assert plain(triple)
        for typ in B:
            c = []
            for r in T:
                m = h[r & 3]
                u, v = s[2][bit(r,2)], s[3][bit(r,3)]
                if typ:
                    w = sum(path(tr(m),z,M[u][v]) << (4*i) for i,z in enumerate(s[4]))
                else:
                    w = mask(any(bit(m,2*a+e) and bit(u,2*b+i) and bit(v,2*d+j)
                                 and bit(s[4][a], 2*b+d) for a,b,d in product(B, repeat=3))
                             for e,i,j in product(B, repeat=3))
                c.append(w)
            columns = frozenset(mask(bit(w,j) for w in c) for j in range(8))
            assert (typ,canon(h)) in four(columns, canon(h))
            tests += 1
    print("Positive four-site controls", tests)


def fooling4(c):
    return any(all(not (bit(r[i], j) and bit(r[j], i)) for i,j in combinations(R,2))
               for r in product(*[[x for x in c if bit(x,k)] for k in R]))


def total_certificate():
    summary = []
    for n in range(5,9):
        t = exhaustive_trace(([X,Y]*4)[:n-1])
        triples = [s for s in permutations(range(n),3) if plain(frozenset(cols(t,s)))]
        summary.append((n, sum(t), len(triples)))
        if n == 7:
            f = t
    assert summary == [(5,14,0),(6,28,16),(7,48,0),(8,96,24)], summary
    assert mask(f) == 0xB2BB00B20000B20941440041F3FF41F6
    for j in range(7):
        assert {1,2}.issubset(cols(f,(j,)))
    for k in (1,2,3):
        for s in combinations(range(7), k):
            assert flat_rank(f,s) >= (3 if k == 2 else 2)
            if k == 2:
                assert fooling4(set(cols(f,s)))
    pure = {}
    for p in permutations(range(7),4):
        ok = four(frozenset(cols(f,p)))
        if ok:
            pure[p] = ok
    assert pure == {q: ((1,(6,1,8,2)),) for q in [(0,1,6,5),(6,5,0,1)]}, pure
    mixed = 0
    for s in permutations(range(7),3):
        for i in R:
            def extend(u,v):
                # Insert the independent forced bit at position i.
                return mask(int(bit(z,i) == v and
                                bit(u, (z & ((1 << i)-1)) | ((z >> (i+1)) << i))) for z in T)
            c = frozenset(extend(u,v) for u in cols(f,s) for v in B)
            assert not four(c)
            mixed += 1
    print("Signed (legs,ones,ordered chains)", summary, "pure survivors", pure, "mixed excluded", mixed)
    long_table = exhaustive_trace([X,Y]*4)
    spread = 0
    for selectors in product(B, repeat=4):
        for order in permutations(R):
            p = tuple(2*i + selectors[i] for i in order)
            assert not four(frozenset(cols(long_table,p)))
            spread += 1
    for j in R:
        p = [i for i in range(9) if i//2 != j]
        assert tuple(long_table[x] for x in bits(p)) == f
    print("Four distinct pairs", spread)
    # Full, unrelaxed check of the surviving four-site shape. The two
    # orientations of the exclusion force the map on each arm.
    def tr(a):
        return (a & 9) | (bit(a,1) << 2) | (bit(a,2) << 1)
    target = cols(f,(0,1,6,5))
    count = 0
    h = (6,1,8,2)
    for a,b in combinations_with_replacement(T,2):
        contrib = [mask(bit(M[tr(h[i%4])][M[r][h[i//4]]],j) for i in T)
                   for r in (a,b) for j in R]
        images = [0]
        for w in contrib:
            images += [x | w for x in images]
        ways = prod(images.count(x) for x in target)
        if ways:
            assert (a,b) == (1,8)
            count += ways
    assert count == 16
    print("Local double-double cofactor possibilities", count)


def residual_counts(t):
    n = len(t).bit_length()-1
    # Prefixes with equal residual functions must transition together.
    layer = {t}
    profile = [1]
    transitions = []
    for _ in range(n):
        table = {q: (q[::2], q[1::2]) for q in layer}
        transitions.append(table)
        layer = set(a for v in table.values() for a in v)
        profile.append(len(layer))
    for x in subsets(n):
        w = t
        for i, table in enumerate(transitions):
            w = table[w][bit(x,i)]
        assert w == (t[x],)
    return profile


def barriers():
    # Dot product modulo three with interleaved inputs has an exact three-state
    # update at pair boundaries. In Z[z]/(1+z+z^2) the character sum is integral.
    roots = [(1,0),(0,1),(-1,-1)]
    for m in range(1,7):
        for x in subsets(2*m):
            z = sum(bit(x,2*i)*bit(x,2*i+1) for i in range(m))
            vals = [roots[(j*z) % 3] for j in range(3)]
            assert (sum(a for a,b in vals),sum(b for a,b in vals)) == (3*int(z % 3 == 0),0)
            s = 0
            for i in range(m):
                s = (s+int(((x >> (2*i)) & 3) == 3)) % 3
            assert int(s == 0) == (not z % 3)
    # Determinant is not a Boolean indicator. The nonzero test is equality
    # of the two products complemented. Check both signs of rejection of raw det.
    assert {a*d-b*c for a,b,c,d in product(B,repeat=4)} == {-1,0,1}
    for a,b,c,d in product(B,repeat=4):
        assert ((a*d) ^ (b*c)) == (a*d-b*c != 0)
    # Exhaustive sign cancellation on a six-element finite monoid.
    states = {I}
    while True:
        larger = states | {multiply2(a,b) for a,b in product(states,[X,Y])}
        if states == larger:
            break
        states = larger
    assert len(states) == 6
    for a in states:
        assert all(sum(x*y for x,y in zip(a,b)) in B for b in E)
    for n in range(5,13):
        t = signed(([X,Y]*6)[:n-1])
        z = residual_counts(t)
        ranks = [flat_rank(t,tuple(range(k))) for k in range(1,n)]
        assert max(ranks) <= 4 and max(z) <= 6
        assert all(x <= 1 << r for x,r in zip(z[1:-1], ranks))
    # At a fixed rank the exponential upper bound on the number of rows is sharp.
    for k in range(1,5):
        r = 1 << k
        a = [[bit(x, j) for j in range(r)] for x in subsets(r)]
        assert rank(a) == r and len(set(map(tuple,a))) == 1 << r
    # A single cut can have exponential nonnegative rank in a disjoint forest.
    for n in range(1,7):
        mat = [[prod(int(bit(x,i) == bit(y,i)) for i in range(n))
                for x in subsets(n)] for y in subsets(n)]
        assert rank(mat) == 1 << n
    # Rank three over Q versus four fooling entries for the four-cycle matrix.
    row_masks = [3, 6, 12, 9]
    rows = [[bit(m,i) for i in R] for m in row_masks]
    assert rank(rows) == 3 and fooling4(row_masks)
    assert all(sum(r) == 2 for r in rows)
    print("Cycle states", sorted(states), "length 12 profile", z)


def layout_constants():
    def atan(q, n):
        return sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(n))
    def cosine(x, n):
        term = s = F(1)
        for j in range(1,n):
            term *= -x*x / ((2*j-1)*(2*j))
            s += term
        return s
    lo = 16*atan(5,12)-4*atan(239,13)
    hi = 16*atan(5,13)-4*atan(239,12)
    a, b = F(139822,10**6), F(139823,10**6)
    assert cosine(4*hi*a/3,10) > F(5,6) > cosine(4*lo*b/3,11)
    assert F(45759,10000) < 1 + 1/(2*b) < 1 + 1/(2*a) < F(45760,10000)
    assert 3+5/(2*b)+5*F(43,100) > 23 and 3+5/(2*a)+5*F(42,100) < 23
    # A nontrivial geometric saving must come from the released choices.
    print("Certified cubic coefficient between", a, "and", b)


def bitonic(xs, up=True):
    def merge(a):
        k = len(a)//2
        if not k:
            return a
        pairs = [sorted(z, reverse=not up) for z in zip(a[:k], a[k:])]
        return merge([x for x,y in pairs])+merge([y for x,y in pairs])
    if len(xs) <= 1:
        return xs
    k = len(xs)//2
    return merge(bitonic(xs[:k])+bitonic(xs[k:],False))


def sort_tests():
    for size in (2,4,8,16):
        for xs in product(B, repeat=size):
            assert bitonic(list(xs)) == sorted(xs)


def main():
    assert __debug__
    layout_constants()
    check_graphs()
    elimination()
    xor_release()
    sort_tests()
    tag_tests()
    field_tests()
    recurrence_tests()
    barriers()
    check_positive_controls()
    total_certificate()
    print("Seam 29B checks passed")


if __name__ == "__main__":
    main()
