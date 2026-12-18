"""Seam 31A. Exact integer and rational finite audits. No files or dependencies."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random
import os
import resource
import sys

if not __debug__:
    raise RuntimeError("assertions are required")


def guard():
    assert "error" in sys.warnoptions and sys.dont_write_bytecode
    assert os.sched_getaffinity(0) == {6} and os.nice(0) >= 10
    assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1048576 * 1024


def bit(x):
    return x.bit_count() & 1


def sign(x):
    return 1 - 2 * bit(x)


def low(n):
    return (1 << n) - 1


def cube(n):
    return range(1 << n)


def apply(rows, x):
    return sum(bit(r & x) << i for i, r in enumerate(rows))


def transpose(rows, n):
    return [sum(((r >> i) & 1) << j for j, r in enumerate(rows)) for i in range(n)]


def add(rows, mask):
    v = 0
    while mask:
        b = mask & -mask
        v ^= rows[b.bit_length() - 1]
        mask ^= b
    return v


def span(rows):
    for i in cube(len(rows)):
        yield add(rows, i)


def reduce_word(x, pivots):
    for h, r in sorted(pivots.items(), reverse=True):
        if x >> h & 1:
            x ^= r
    return x


def basis(rows):
    pivots = {}
    for r in rows:
        v = reduce_word(r, pivots)
        if v:
            pivots[v.bit_length()-1] = v
    return list(pivots.values())


def mod(rows):
    return {v.bit_length()-1: v for v in basis(rows)}


def rank(rows):
    return len(basis(rows))


def extend(rows, sources):
    out = []
    p = mod(rows)
    for x in sources:
        r = reduce_word(x, p)
        if r:
            out.append(x)
            p[r.bit_length()-1] = r
    return out


def fibre(rows, target=0):
    """image coefficients giving target, with a basis of relations."""
    p = {}
    kernel = []
    for i, v in enumerate(rows):
        w = 1 << i
        while v and v.bit_length() in p:
            a, b = p[v.bit_length()]
            v, w = v ^ a, w ^ b
        if v:
            p[v.bit_length()] = v, w
        else:
            kernel.append(w)
    w = 0
    while target:
        if target.bit_length() not in p:
            return None, kernel
        a, b = p[target.bit_length()]
        target, w = target ^ a, w ^ b
    return w, kernel


def intersect(a, b):
    a, b = basis(a), basis(b)
    return [add(a, v & low(len(a))) for v in fibre(a+b)[1]]


def dual_coords(rows, n):
    cols = transpose(rows, n)
    ans = [fibre(cols, 1 << i)[0] for i in range(len(rows))]
    assert all(apply(rows, v) == 1 << i for i, v in enumerate(ans))
    return ans


def walsh(values):
    a = list(values)
    k = 1
    while k < len(a):
        for i in range(0, len(a), 2*k):
            for j in range(i, i+k):
                a[j], a[j+k] = a[j]+a[j+k], a[j]-a[j+k]
        k *= 2
    assert k == len(a)
    return a


# A program has two packed rows per gate. Raw coefficients and trace
# coefficients are separate. Each copy has an independent offset word.
def trace(u, E):
    z = 0
    for i in range(0, len(E), 2):
        a = ((u >> i) & 1) ^ bit(z & E[i])
        b = ((u >> (i+1)) & 1) ^ bit(z & E[i+1])
        z |= (a & b) << (i//2)
    return z


def direct(n, rows, E, c, out):
    total = 0
    for x in cube(n):
        u = apply(rows, x)
        total += sign((trace(u ^ c[0], E) & out[0]) ^ (trace(u ^ c[1], E) & out[1]))
    return total


def multiplier(p, E, c, out):
    t = out ^ add(E, p)
    a = 0
    for i in range(len(E)//2):
        q = (p >> (2*i)) & 3
        if not (t >> i & 1) and q:
            return Q(0)
        a ^= int(q == 3)
    return Q(sign(a ^ (p & c)), 1 << t.bit_count())


def paired_dual(rows, E, c, out):
    _, kernel = fibre(rows+rows)
    l = len(rows)
    assert len(kernel) == 2*l - rank(rows)
    return sum((multiplier(p & low(l), E, c[0], out[0]) *
                multiplier(p >> l, E, c[1], out[1]) for p in span(kernel)), Q(0))


def sweep(n, raw, E, c, left, right):
    """Causal replacement with all bypass rows already pinned."""
    p = len(E)//2
    code = mod(transpose(raw, n))
    synd = [reduce_word(1 << i, code) for i in range(2*p)]
    states = {(v, 0, 0): right(v) for v in cube(p)}
    busy = 0
    for j in range(p):
        i = 2*j
        future = mod(synd[i+2:])
        col = apply(E, 1 << j) & ~low(i+2)
        nxt = defaultdict(int)
        for (v, h, r), weight in states.items():
            if not weight:
                continue
            a = apply(E[i:i+2], v & low(j)) ^ (c[0] >> i & 3)
            b = ((r ^ c[1]) >> i) & 3
            for u in range(4):
                hh = h ^ add(synd[i:i+2], u)
                if reduce_word(hh, future):
                    continue
                y = int((b ^ u) == 3)
                if (v >> j & 1) != y:
                    continue
                x = int((a ^ u) == 3)
                vv = v ^ ((x ^ y) << j)
                rr = (r & ~low(i+2)) ^ (col if y else 0)
                nxt[vv, hh, rr] += weight
        states = nxt
        w = rank(raw[:i+2]) + rank(raw[i+2:]) - len(code)
        f = rank(e & low(j+1) for e in E[i+2:])
        busy |= int(w > 0 and f > 0)
        assert len(states) <= (1 << (p+w+f))
        assert len(states) <= (3**(j+1) << (p+w-j-1))
        assert len(states)**13 <= 1 << (13*(p+w)+6*p)
    assert all(h == r == 0 for v, h, r in states)
    return sum(left(v)*a for (v, h, r), a in states.items()) << (n-len(code)), busy


def continuations(p, E, c, out):
    # The extra last slot of each interface is the prefix readout sign.
    last = len(E)-2*p
    rest = [v >> p for v in E[2*p:]]

    def value(k, w):
        z = trace((w & low(last)) ^ (c[k] >> (2*p)), rest)
        return sign((w >> last) ^ (z & (out[k] >> p)))
    return value


def pin_all(n, rows, E, c, out, p):
    B = basis(rows[2*p:])
    full = B + extend(B, [1 << i for i in range(n)])
    coords = dual_coords(full, n)
    raw = [apply(coords[len(B):], v) for v in rows[:2*p]]
    total, busy = 0, 0
    for x in span(coords[:len(B)]):
        offset = apply(rows, x)
        cc = [v ^ offset for v in c]
        def run(k, z):
            return sign(trace_with_prefix(p, E, cc[k], z) & out[k])
        y, b = sweep(n-len(B), raw, E[:2*p], cc,
                     lambda z: run(0, z), lambda z: run(1, z))
        total += y
        busy |= b
    return total, busy


def trace_with_prefix(p, E, c, z):
    inp = (c >> (2*p)) ^ apply(E[2*p:], z)
    return z | (trace(inp, [v >> p for v in E[2*p:]]) << p)


def private_join(n, rows, E, c, out, p):
    """Stream cosets of the common private and trace subspace."""
    assert out[0] == out[1]
    A, B = basis(rows[:2*p]), basis(rows[2*p:])
    H = intersect(A, B)
    a, h, q = len(A), len(H), len(B)-len(H)
    inputs = H + extend(H, A) + extend(H, B)
    cols = dual_coords(inputs, n)
    suffix = rows[2*p:] + [0]
    S = [apply(suffix, x) for x in cols[:h]]
    V = [apply(suffix, x) for x in cols[a:]]
    tr = [v & low(p) for v in E[2*p:]] + [out[0] & low(p)]
    D = basis(transpose(tr, p))
    J = intersect(V, D)
    Y = extend(V, S+D)
    T = extend(J, D)
    Z = extend(J, V)
    e, j, L = len(J), len(D), len(Y)
    assert len(T) == j-e and len(Z) == q-e
    assert rank(V) == q and rank(V+S) == h+q
    table = Counter()
    for x in span(cols[:a]):
        u = apply(rows[:2*p], x)
        f, g = [apply(tr, trace(u ^ cc, E[:2*p])) for cc in c]
        w = apply(suffix, x) ^ f
        iw = fibre(V+Y, w)[0] >> q
        it = fibre(J+T, f ^ g)[0]
        table[iw, it >> e, it & low(e)] += 1
    value = continuations(p, E, c, out)
    total, calls = 0, 0
    for i, w in enumerate(span(Y)):
        for t, d in enumerate(span(T)):
            for z in span(Z):
                left = walsh(value(0, w ^ z ^ v) for v in span(J))
                right = walsh(value(1, w ^ z ^ d ^ v) for v in span(J))
                corr = walsh(x*y for x, y in zip(left, right))
                assert all(v % (1 << e) == 0 for v in corr)
                total += sum(table[i, t, r]*(v >> e) for r, v in enumerate(corr))
                calls += 1 << e
    assert calls == 1 << (q+L+j-e)
    return total << (n-a-q), (a, h, q, j, e, L)


def mixed_dual(n, rows, E, c, out, p):
    """Hold common and prefix coordinates. Fourier-sum suffix-only bits first."""
    A, B = basis(rows[:2*p]), basis(rows[2*p:])
    V = extend(A, B)
    cols = dual_coords(A+V, n)
    raw = [apply(cols[len(A):], r) for r in rows[2*p:]]
    assert rank(raw) == len(V)
    total = Q(0)
    for x in span(cols[:len(A)]):
        offsets = []
        phase = 0
        for b in range(2):
            u = apply(rows, x) ^ c[b]
            z = trace(u, E[:2*p])
            phase ^= z & out[b]
            offsets.append((u >> (2*p)) ^ apply(E[2*p:], z))
        total += sign(phase)*paired_dual(raw, [v >> p for v in E[2*p:]],
                                         offsets, [v >> p for v in out])
    return total * (1 << (n-len(A)))


# Affine forms below use bit zero as their constant.
def restrict(free, tests):
    subs = []
    for t in tests:
        for b, r in subs:
            if t & b:
                t ^= r
        b = t & free
        if not b:
            if t:
                return None, None
            continue
        b &= -b
        subs.append((b, t))
        free ^= b

    def sub(u):
        for b, r in subs:
            if u & b:
                u ^= r
        return u
    return free, sub


def gauss(free, phase):
    weight = 1
    while free:
        b = free & -free
        free ^= b
        coeff, rest = 0, []
        for a, d in phase:
            if a & b:
                coeff ^= d & ~b
                if d & b:
                    coeff ^= 1
            if d & b:
                coeff ^= a & ~b
            rest.append((a & ~b, d & ~b))
        free, sub = restrict(free, [coeff])
        if free is None:
            return 0
        phase = [(sub(a), sub(d)) for a, d in rest]
        weight *= 2
    return weight * sign(sum(a*d for a, d in phase) & 1)


def unary(free, phase, weights):
    if len(weights) < 5:
        total = 0
        for b in cube(len(weights)):
            f, sub = restrict(free, [u ^ ((b >> i) & 1) for i, u in enumerate(weights)])
            if f is not None:
                total += (gauss(f, [(sub(a), sub(d)) for a, d in phase])
                          << (len(weights)-b.bit_count()))
        return total
    first, rest = weights[:5], weights[5:]
    p = add(first, 31)
    q = list(combinations(first+[p], 2))
    a = 5*unary(free, phase, rest+[1 ^ p])-3*unary(free, phase+q, rest+[1 ^ p])
    f, sub = restrict(free, [v ^ first[0] for v in first[1:]])
    if f is not None:
        a += 15*unary(f, [(sub(x), sub(y)) for x, y in phase+[(1, first[0])]],
                      list(map(sub, rest+[first[0]])))
    return a


def triples(free, phase, pending, weights):
    if not pending:
        if 5*free.bit_count() <= 2*len(weights):
            axes = [1 << i for i in range(free.bit_length()) if free >> i & 1]
            total = 0
            for v in span(axes):
                x = v | 1
                phase_bit = sum(bit(a & x)*bit(b & x) for a, b in phase) & 1
                total += sign(phase_bit) << sum(1-bit(a & x) for a in weights)
            return total
        return unary(free, phase, weights)
    l, a, b = pending[-1]
    tail = pending[:-1]
    if l == 1:
        return triples(free, phase, tail, weights)
    if l and all(v in (0, l) for v in (a, b)):
        return triples(free, phase, tail, weights+[l])
    total = 0
    for tests, scale in [([l, a, b], 2), ([l ^ 1], 1)]:
        f, sub = restrict(free, tests)
        if f is None:
            continue
        total += scale*triples(f, [(sub(x), sub(y)) for x, y in phase],
                               [tuple(map(sub, v)) for v in tail], list(map(sub, weights)))
    return total


def single(n, rows, E, c, out, extra=0, force=False):
    """Mean of one sign with an additional raw character."""
    p, K = fibre(rows, extra)
    if p is None:
        return Q(0)
    r = len(rows)-len(K)
    if not force and 25*r <= 2*len(rows)+15*len(K):
        X = dual_coords(basis(rows), n)
        return Q(sum(sign((x & extra) ^ (trace(apply(rows, x) ^ c, E) & out))
                     for x in span(X)), 1 << r)
    f = transpose([p]+K, len(rows))
    s = len(rows)//2
    phase = [(1, add(f, c))]
    pending = []
    for i, v in enumerate(transpose(E, s)):
        a, b = f[2*i:2*i+2]
        phase.append((a, b))
        pending.append((add(f, v) ^ (out >> i & 1), a, b))
    return Q(triples(low(len(K)) << 1, phase, pending, []), 1 << s)


def peel(n, rows, E, c, out, extra):
    """Sum a paired prefix by affine branching, including multiplicity."""
    def visit(free, raw, z0, z1):
        j = len(z0)
        if 2*j == len(rows):
            v = add(raw, extra) ^ add(z0, out[0]) ^ add(z1, out[1])
            return 0 if v >= 2 else sign(v) << free.bit_count()
        def local(i, z, k):
            return add(raw, rows[i]) ^ add(z, E[i]) ^ (c[k] >> i & 1)
        i = 2*j
        a, b = local(i, z0, 0), local(i+1, z0, 0)
        u, v = a ^ local(i, z1, 1), b ^ local(i+1, z1, 1)
        assert u < 2 and v < 2
        t = (v*a ^ u*b ^ u*v) if u or v else a
        total = 0
        for value in (0, 1):
            f, sub = restrict(free, [t ^ value])
            if f is None:
                continue
            base = sub(a if u else b)*value
            delta = value if u or v else 0
            total += visit(f, list(map(sub, raw)), list(map(sub, z0))+[base],
                           list(map(sub, z1))+[base ^ delta])
        return total
    return Q(visit(low(n) << 1, [2 << i for i in range(n)], [], []), 1 << n)


def solve_gram(G, y):
    a = [list(map(Q, row))+[Q(t)] for row, t in zip(G, y)]
    n = len(a)
    pivots = []
    for j in range(n):
        i = len(pivots)
        k = next((k for k in range(i, n) if a[k][j]), None)
        if k is None:
            continue
        a[k], a[i] = a[i], a[k]
        a[i] = [v/a[i][j] for v in a[i]]
        for k in range(n):
            if k != i:
                a[k] = [x-a[k][j]*v for x, v in zip(a[k], a[i])]
        pivots.append(j)
    assert not any(row[-1] for row in a[len(pivots):])
    result = [Q(0)]*n
    for i, j in enumerate(pivots):
        result[j] = a[i][-1]
    assert all(sum(x*t for x, t in zip(result, row)) == v for row, v in zip(G, y))
    return result


def project(n, rows, E, c, out, p, sets):
    R, T = rows[:2*p], E[:2*p]
    coeffs, err = [], []
    for k, S in enumerate(sets):
        assert all(z < 1 << p for a, z in S)
        G = [[single(n, R, T, c[k] & low(2*p), z ^ w, a ^ b) for b, w in S]
             for a, z in S]
        y = [single(n, rows, E, c[k], z ^ out[k], a) for a, z in S]
        co = solve_gram(G, y)
        coeffs.append(co)
        err.append(1 - sum(u*v for u, v in zip(co, y)))
    v = sum((u*v*peel(n, R, T, c, (z, w), a ^ b)
             for (a, z), u in zip(sets[0], coeffs[0])
             for (b, w), v in zip(sets[1], coeffs[1])), Q(0))
    # Independent finite oracle for the projection, errors and paired sum.
    errors = [Q(0), Q(0)]
    truth = prediction = 0
    for x in cube(n):
        y, preds = [], []
        for k, S in enumerate(sets):
            z = trace(apply(rows, x) ^ c[k], E)
            y.append(sign(z & out[k]))
            preds.append(sum(w*sign((a & x) ^ (b & z))
                             for (a, b), w in zip(S, coeffs[k])))
            errors[k] += (preds[k]-y[k])**2
        truth += y[0]*y[1]
        prediction += preds[0]*preds[1]
    assert errors == [e*(1 << n) for e in err]
    assert prediction == v*(1 << n)
    delta = abs(v-Q(truth, 1 << n))
    assert delta**2 <= 2*sum(err)
    return err, delta


def stream(n, rows, E, c, out, stop=None):
    """Full forward DP. Two affine contributions to all future slots.
    Discarding whole nonnegative states uses exact completion counts.
    """
    code = mod(transpose(rows, n))
    cols = [reduce_word(1 << i, code) for i in range(len(rows))]
    zcols = transpose(E, len(E)//2)
    states = {(0, 0, 0, 0): 1}
    lost = 0
    peaks = [1]
    for j, col in enumerate(zcols):
        i = 2*j
        nxt = Counter()
        after = mod(cols[i+2:])
        mask = ~low(i+2)
        for (h, l, r, val), count in states.items():
            for u in range(4):
                hh = h ^ add(cols[i:i+2], u)
                if reduce_word(hh, after):
                    continue
                a = int((u ^ (((c[0] ^ l) >> i) & 3)) == 3)
                b = int((u ^ (((c[1] ^ r) >> i) & 3)) == 3)
                v = val ^ (a & (out[0] >> j)) ^ (b & (out[1] >> j))
                nxt[hh, mask & (l ^ a*col), mask & (r ^ b*col), v] += count
        states = nxt
        mult = 1 << (n-rank(rows[:i+2]))
        assert mult*sum(states.values()) + lost == 1 << n
        peaks.append(len(states))
        w = rank(rows[:i+2])+rank(rows[i+2:])-len(code)
        f = rank(v & low(j+1) for v in E[i+2:])
        assert len(states) <= 2 << (w+2*f)
        assert len(states) <= 2*3**(j+1)*(1 << w)
        if stop and j+1 == stop[0]:
            for key in sorted(states, key=lambda v: (-states[v], v))[stop[1]:]:
                lost += states.pop(key)*mult
    assert all(h == l == r == 0 for h, l, r, v in states)
    num = sum(sign(v)*ct for (_, _, _, v), ct in states.items()) << (n-len(code))
    return num, lost, peaks


def check_rates():
    assert Q(99, 100)-Q(45, 52) == Q(81, 650)
    assert Q(95, 100)-Q(45, 52) == Q(11, 130)
    assert Q(99, 100)*Q(101, 100) < 1 and Q(95, 100)*Q(21, 20) < 1
    assert 3**5 < 2**8
    # The recurrence uses 2^(-3/5) < 66/100 and the five-to-one identity.
    assert 66**5*8 > 100**5
    assert (66*166)**25 < 2**4*100**50 and 3**5 < 2**8
    assert Q(3, 5)*(2-Q(17, 20))+Q(4, 25) == Q(17, 20)
    assert max(Q(17, 20)+Q(9, 100), Q(3, 4)+Q(18, 100), Q(45, 100)) < Q(95, 100)
    for a in cube(5):
        b = a | (bit(a) << 5)
        left = 1 << (5-a.bit_count())
        eq = 15*int(a in (0, 31))*sign(a)*(2-(a & 1))
        assert left == (1+bit(a))*(5-3*sign(comb(b.bit_count(), 2) & 1))+eq
    # Finite exhaustive game for rank-only bounds (including the prefix
    # and at least b bits for a dense private correlation table).
    count = 0
    for s in range(2, 12):
        for n in range(1, 2*s+1):
            worst = []
            for p in range(s+1):
                m = s-p
                best = Q(0)
                for a in range(min(2*p, n)+1):
                    for q in range(min(2*m, n-a)+1):
                        for h in range(min(a, 2*m-q)+1):
                            b, R = h+q, a+q
                            price = min(R, s, Q(45*p, 13)+2*b-R, a+4*m-q,
                                        4*s-R, max(a, b))
                            assert price >= 0
                            best = max(best, price)
                            count += 1
                worst.append(best)
            assert min(worst) == min(n, s)
    print("rank games", count)


def check_pins(rng):
    attempts = 0
    # Compare every gap before/after pinning the bypass on one side or the other.
    for n in range(3, 9):
        for _ in range(12):
            A = [rng.getrandbits(n) for _ in range(10)]
            B = basis([rng.getrandbits(n) for _ in range(n-1)])
            for part in product(range(3), repeat=len(B)):
                x, y, z = [[v for v, k in zip(B, part) if k == i] for i in range(3)]
                for j in range(0, 11, 2):
                    before = rank(A[:j]+x+y)+rank(A[j:]+x+z)-rank(A+B)-len(x)
                    after = rank(A[:j]+B)+rank(A[j:]+B)-rank(A+B)-len(B)
                    assert 0 <= after <= before
                    attempts += 1
    print("gap comparisons", attempts)


def check_solvers():
    rng = Random(31001)
    count = Counter()
    for n in range(3, 9):
        for s in range(2, 8):
            for t in range(4):
                raw = [rng.getrandbits(n-(t == 0)) for i in range(2*s)]
                E = [rng.getrandbits(i//2) for i in range(2*s)]
                v = rng.getrandbits(2*s)
                c = [v, v ^ (rng.getrandbits(2*s) if t & 1 else apply(raw, rng.randrange(1, 1 << n)))]
                out = [rng.randrange(1, 1 << s)]*2
                p = (s+t+n) % (s+1)
                true = direct(n, raw, E, c, out)
                count["programs"] += 1
                count["vary"] += abs(true) != 1 << n
                count["deficient"] += rank(raw) < n
                a, f = pin_all(n, raw, E, c, out, p)
                assert a == true
                count["joint widths"] += f
                joined, (r, h, q, j, e, L) = private_join(n, raw, E, c, out, p)
                count["private"] += q > 0
                count["exchange"] += e > 0
                count["shared"] += h > 0
                assert joined == true and L >= h
                if 4*(s-p)-q+r <= 13:
                    assert mixed_dual(n, raw, E, c, out, p) == true
                    count["mixed"] += 1
                if 4*s-rank(raw) <= 12:
                    assert paired_dual(raw, E, c, out)*(1 << n) == true
                    count["full dual"] += 1
                assert stream(n, raw, E, c, out)[0] == true
                approx, loss, _ = stream(n, raw, E, c, out, (max(1, p), 3))
                assert abs(approx-true) <= loss
                count["discarded"] += int(loss > 0)
                assert peel(n, raw, E, c, out, 0)*(1 << n) == true
                mask = add(raw, rng.getrandbits(2*s)) if t else rng.getrandbits(n)
                single_true = sum(sign((x & mask) ^ (trace(apply(raw, x) ^ v, E) & out[0]))
                                  for x in cube(n))
                for force in (True, False):
                    assert single(n, raw, E, v, out[0], mask, force)*(1 << n) == single_true
                if t == 0 or s == 3:
                    sets = [[(rng.getrandbits(n), rng.getrandbits(p)) for _ in range(3)]
                            for k in range(2)]
                    if s == 3 and t == 1:
                        p = s
                        sets = [[(0, 0), (0, out[k]), (0, out[k])] for k in range(2)]
                    err, diff = project(n, raw, E, c, out, p, sets)
                    count["fits"] += 1
                    count["certified"] += 72*sum(err) <= 1
                    count["bad fits"] += diff > Q(1, 6)
    for n in (4, 6, 8):
        for i in range(12):
            phase = [(rng.getrandbits(n+1), rng.getrandbits(n+1)) for _ in range(11)]
            w = [rng.getrandbits(n+1) for _ in range(5+i % 6)]
            def score(x):
                arg = (x << 1) | 1
                q = sum(bit(a & arg)*bit(b & arg) for a, b in phase)
                return sign(q & 1) << sum(1-bit(a & arg) for a in w)
            assert unary(2*low(n), phase, w) == sum(map(score, cube(n)))
    assert all(count[v] for v in ["vary", "joint widths", "exchange", "mixed", "bad fits"])
    print("counters", dict(count))


def large_profile():
    # Coordinates on the common, prefix-only and suffix-only spaces, in that order.
    A = [1 << i for i in range(60)]
    B = A[:20]+[1 << i for i in range(60, 100)]
    D = B[5:10]+B[20:55]
    J = intersect(B[20:], D)
    assert (rank(A), rank(B), rank(intersect(A, B)), rank(A+B)) == (60, 60, 20, 100)
    assert (rank(D), rank(J), rank(B+D)-40) == (40, 35, 20)
    assert max(60, 40+20+rank(D)-rank(J)) == 65
    rng = Random(315)
    for _ in range(512):
        u, v = rng.getrandbits(20), rng.getrandbits(40)
        pre = (v & (v >> 10)) & low(10)
        active = (u | (u << 20)) ^ (pre << 5)
        z, zp = active & v, (active ^ low(40)) & v
        y = u ^ ((z & low(5)) << 5)
        delta = z ^ zp
        assert delta == v and (y ^ ((y & delta & low(5)) << 5)) == u


def check_join():
    # A 10-product test with three genuine private transform axes.
    n, p = 10, 5
    r = [1 << i for i in range(6)]+[3, 5, 10, 12]
    r += [1 << i for i in range(4, 10)]+[0]*4
    E = [0, 0, 1, 0, 2, 1, 4, 0, 8, 3]+[16, 0, 1, 2, 4, 0, 0, 0, 0, 0]
    for i in range(p+1, 10):
        E[2*i] |= 1 << (i-1)
    E[17], E[19] = 1 << 5, 1 << 6
    c, out = [0, apply(r, 117)], [992]*2
    total, data = private_join(n, r, E, c, out, p)
    assert data == (6, 2, 4, 4, 3, 2)
    assert total == direct(n, r, E, c, out) == pin_all(n, r, E, c, out, p)[0]
    assert total == 132
    print("streaming join", data, total)



def positive_projection():
    n = 12
    rows = [1, 2, 4, 8]
    E = [0]*4
    for i in range(4, n):
        E.extend([1 << (i-3), 0])
        rows.extend([0, 1 << i])
    out = (1 << 9) | 1
    errs, diff = project(n, rows, E, [0, apply(rows, 4)], [out]*2, 1, [[(0, 1)]]*2)
    assert errs == [1-Q(511, 512)**2]*2 and 72*sum(errs) <= 1
    assert diff == Q(1, 1 << 18)
    print("nonexact projection", errs[0], diff)


def hard(m, d, code=None):
    """Zero-based masks. Operands are (raw, trace, constant)."""
    assert m % 2 == 0 and 4 <= d <= m
    n = 2*m+3
    raw, E, constants = [], [], []
    x = [1 << i for i in range(m)]
    y = [v << m for v in x]
    t, b, k = [1 << (2*m+i) for i in range(3)]

    def gate(a, u, r, v, c=0, e=0):
        assert (u | v) < 1 << (len(E)//2)
        raw.extend([a, r])
        E.extend([u, v])
        constants.extend([c, e])
        return 1 << (len(E)//2-1)

    for i in range(m):
        gate(x[i] ^ t, 0, y[i], 0)
    bk = gate(b, 0, k, 0)
    G = gate(0, bk, 0, low(m))
    P = [0]+[sum(1 << i for i in range(j+1) if i == j or (i+j) % 2)
             for j in range(m-1)]
    assert rank(P) == m-1
    w = 0
    for i in range(m):
        w ^= gate(x[i], P[i] ^ G, y[i-1] ^ t, 0)
    u = sum(y[:m-1:2])
    v = sum(y[1:m-1:2])
    cross = gate(u, 0, v, 0)
    # Reduce triples by sum and complemented carry. They increase
    # the target by one modulo three at each step.
    data = [(mask, 0, 0) for mask in (y[:d] if code is None else [v << m for v in code])]
    residue = 0
    while len(data) > 2:
        a, l, c = data[:3]
        def plus(h, j):
            return tuple(f ^ g for f, g in zip(h, j))
        f, g = plus(a, c), plus(l, c)
        carry = gate(f[0], f[1], g[0], g[1], f[2], g[2])
        data = data[3:]+[plus(plus(a, l), c), plus(c, (0, carry, 1))]
        residue = (residue+1) % 3
    f, g = data
    if residue == 1:
        a, j, cc = plus(f, g)
        mod3 = (a, j, cc)
    else:
        inv = int(residue == 0)
        mod3 = (0, gate(f[0], f[1], g[0], g[1], f[2] ^ inv, g[2] ^ inv), 0)
    a, j, cc = mod3
    term = gate(b, 0, a, j, 1, cc)
    corr = gate(t, 0, low(m) ^ u ^ v, add(P, low(m)) ^ cross ^ term)
    c = sum(v << i for i, v in enumerate(constants))
    assert len(raw)//2 == 2*m+d+4-int(residue == 1)
    assert rank(raw) == n
    return n, raw, E, [c, c ^ apply(raw, t)], w ^ corr, P, w


def check_ideals(m, d):
    n, rows, E, c, out, P, w = hard(m, d)
    s = len(rows)//2
    tested = 0
    for I in cube(s):
        if any(I >> i & 1 and (E[2*i] | E[2*i+1]) & ~I for i in range(s)):
            continue
        tested += 1
        A, B = [], []
        for i in range(s):
            (A if I >> i & 1 else B).extend(rows[2*i:2*i+2])
        assert not I & w or I & low(m) == low(m)
        assert max(rank(A), rank(B)) >= 2*m
        assert min(n, Q(45*I.bit_count(), 13)+2*rank(B)-n) >= 2*m-3
        if I & low(m) == low(m) and not I & w:
            assert rank(A)+rank(B)-n >= 2*m-3
    return tested


def hard_check(m, d):
    n, rows, E, c, out, P, w = hard(m, d)
    t = 1 << (2*m)
    signs, counts, masses = [], Counter(), Counter()
    read = []
    peak, mismatch = 0, 0
    for flags in range(4):
        b, k = flags & 1, flags >> 1
        law = Counter()
        side = [[], []]
        for y in cube(m):
            target = (b*k*bit(y)) ^ ((1-b)*int((y & low(d)).bit_count() % 3 == 0))
            for x in cube(m):
                u = x | (y << m) | (flags << (2*m+1))
                a = apply(rows, u)
                z, zp = [trace(a ^ v, E) for v in c]
                D = z ^ zp
                law[(D & low(m)) | ((D & w) >> 2)] += 1
                assert D & low(m) == y
                assert bit(D & out) == target
                mismatch += target
                counts[b, k, target] += 1
                for i, v in enumerate([z, zp]):
                    side[i].append(sign(out & v))
                    # Check the closed form, independently of the derivative.
                    base = (x ^ (low(m) if i else 0)) & y
                    Y = ((y << 1) & low(m)) | (y >> (m-1))
                    ys = y & low(m-1)
                    ev = sum(1 << j for j in range(0, m-1, 2))
                    h = bit(ys) ^ (bit(ys & ev)*bit(ys & ~ev))
                    assert bit(Y & apply(P, y)) == h
                    slope = Y ^ (y & (add(P, Y) ^ (b*k*bit(y)*low(m))))
                    assert bit(v & out) == (bit(x & slope) ^ (i*target))
                    W = (x ^ apply(P, base) ^ (low(m)*b*k*bit(base))) & (Y ^ (i*low(m)))
                    assert (v & w) >> (m+2) == W
                    assert bit(W) ^ (i*(bit(x) ^ bit(apply(P, base)) ^ h ^
                                        ((1-b)*int((y & low(d)).bit_count() % 3 == 0)))) == bit(v & out)
        assert max(law.values()) <= 2
        masses[len(law)] += 1
        for a in side:
            vals = walsh(a)
            assert max(map(abs, vals)) <= 4 << m
            peak = max(peak, max(map(abs, vals)))
            signs.extend(a)
        read.append(side)
    assert len(signs) == 1 << n
    full = walsh(signs)
    assert sum(x*x for x in full) == 1 << (2*n)
    assert max(map(abs, full)) <= 4 << (n-m)
    mean = 1-Q(2*mismatch, 1 << (n-1))
    assert Q(sum(sign(i & t)*v*v for i, v in enumerate(full)), 1 << (2*n)) == mean
    prob = Q(sum(comb(d, j) for j in range(0, d+1, 3)), 1 << d)
    assert mean == Q(3, 4)-prob and mean > Q(1, 3) and (1-mean)/2 > Q(1, 6)
    # Every transverse choice t=L(x,y) on the small example, with offset
    # absorbed by exchanging the two sides. A section has both orientation signs.
    sections = 0
    if m == 4:
        for left, right in read:
            for L in cube(2*m):
                pair = [[right[i] if bit(i & L) ^ j else left[i] for i in cube(2*m)]
                        for j in range(2)]
                assert Q(sum(a*b for a, b in zip(*pair)), 1 << (2*m)) == mean_for(left, right)
                assert max(abs(v) for a in pair for v in walsh(a)) <= 8 << m
                sections += 1
        # Work directly on a fixed transversal and flags. All 2^(2m) syndromes at m.
        a = [v & low(2*m) for v in rows]
        for flags in range(4):
            cc = [v ^ apply(rows, flags << (2*m+1)) for v in c]
            exact, _, peaks = stream(2*m, a, E, cc, [out]*2)
            assert peaks[m] == 1 << (2*m)
            assert exact == mean_for(*read[flags])*(1 << (2*m))
            _, lost, _ = stream(2*m, a, E, cc, [out]*2, (m, 23))
            assert lost == (1 << (2*m))-23
    print("family", (n, len(rows)//2), "mean", mean, "fixed flag support", dict(masses),
          "peak section coefficient", Q(peak, 1 << (2*m)), "sections", sections)
    return rows, E


def mean_for(a, b):
    return Q(sum(x*y for x, y in zip(a, b)), len(a))


def dictionary(m):
    _, _, _, _, _, P, _ = hard(m, 4)
    tests, peak = 0, Q(0)
    # All subsets of w kept in the residual, every possible diagonal
    # modification by z, and both toggle and global barrier coefficients.
    for W in cube(m):
        missing = m-W.bit_count()
        for diag in cube(m):
            for t, bar in product(range(2), repeat=2):
                slope = Counter()
                for y in cube(m):
                    Y = ((y << 1) & low(m)) | (y >> (m-1))
                    a = W & (Y ^ (t*low(m)))
                    slope[a ^ (y & (diag ^ add(P, a) ^ (bar*bit(a)*low(m))))] += 1
                size = max(slope.values())
                assert size <= 1 << (missing+2)
                peak = max(peak, Q(size, 1 << missing))
                tests += 1
    print("dictionary slope tables", tests, "maximum ratio", peak)


def check_bent():
    for m in range(3, 7):
        a = [sign(x & y) for y in cube(m) for x in cube(m)]
        v = walsh(a)
        assert set(x*x for x in v) == {1 << (2*m)}
        for kept in [0, 1, 37, 1 << (2*m)]:
            assert 1-Q(sum(x*x for x in v[:kept]), 1 << (4*m)) == 1-Q(kept, 1 << (2*m))
        # Repeated equal quadratic signs. Even repetition is identically one.
        if m % 2 == 0:
            vals = [multiplier(p, [0]*(2*m), 0, low(m)) for p in
                    span(fibre([1, 2]*m)[1])]
            assert sum(vals) == 1 and sum(map(abs, vals)) == 1 << (m-2)
        # Positive groups of identical total mass, one for every outer mask.
        for p in cube(m):
            total = sum(sign(p & q) * (1 << p.bit_count())
                        for q in cube(m) if not (p & q))
            assert total == 1 << m
    print("bent, cancellation and positive group checks passed")


def mul(a, b):
    # Binary coordinates of F_4, with X^2=X+1.
    return (a if b & 1 else 0) ^ ([0, 2, 3, 1][a] if b & 2 else 0)


def rank4(rows):
    piv = {}
    for row in rows:
        v = row[:]
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in piv:
                piv[i] = [mul(a, [0, 1, 3, 2][v[i]]) for a in v]
                break
            v = [a ^ mul(b, v[i]) for a, b in zip(v, piv[i])]
    return len(piv)


def mod3_audit():
    for n in (3, 5, 7):
        g = [[1, 2, 3][x.bit_count() % 3] for x in cube(n)]
        a = [int(x.bit_count() % 3 == 0) for x in cube(n)]
        b = [int((x.bit_count()+1) % 3 == 0) for x in cube(n)]
        assert g == [u ^ mul(3, v) ^ mul(2, 1 ^ u ^ v) for u, v in zip(a, b)]
        small = [[int(x & i == i) for x in cube(n)] for i in cube(n)
                 if i.bit_count() <= n//2]
        assert rank4(small+[[mul(v, w) for v, w in zip(g, r)] for r in small]) == 1 << n
        if n == 3:
            best = max(sum((b ^ add(a, x)) == g[x] for x in cube(n))
                       for a in product(range(4), repeat=n) for b in range(4))
            assert best <= sum(comb(n, i) for i in range(n//2+2))
    for d in range(4, 205):
        z = sum(comb(d, j) for j in range(0, d+1, 3))
        assert abs(3*z-(1 << d)) <= 2 and Q(1, 4) <= Q(z, 1 << d) < Q(5, 12)
    print("F4 ranks and residue bounds passed")


def unit_check():
    rng = Random(313)
    total = 0
    for n in (3, 5, 7):
        r = [rng.getrandbits(n) for _ in range(14)]
        E = [rng.getrandbits(i//2) for i in range(14)]
        for delta in range(1, 1 << n):
            cols = [delta]+extend([delta], [1 << i for i in range(n)])
            transformed = [apply(cols, u) for u in r]
            assert apply(r, delta) == apply(transformed, 1)
            for p in range(8):
                for sl in [slice(2*p), slice(2*p, None)]:
                    assert rank(r[sl]) == rank(transformed[sl])
                    assert rank([v >> 1 for v in transformed[sl]]) >= rank(r[sl])-1
            x = direct(n, r, E, [0, apply(r, delta)], [127]*2)
            y = direct(n-1, [v >> 1 for v in transformed], E, [0, apply(r, delta)], [127]*2)
            assert x == 2*y
            total += 1
    print("unit shifts", total)



def distant(m, d):
    assert 3*d <= m
    rad = m//8
    assert (sum(comb(m, j) for j in range(rad+1)) << (d-1)) < 1 << m
    rows = []
    for _ in range(d):
        w = 0
        for j in range(1, m+1):
            left = m-j
            def mass(x):
                return sum(sum(comb(left, i) for i in range(rad+1-((v ^ x) & low(j)).bit_count()))
                           for v in span(rows))
            if mass(w) >= 1 << left:
                w |= 1 << (j-1)
            assert mass(w) < 1 << left
        rows.append(w)
    assert rank(rows) == d and min(v.bit_count() for v in span(rows) if v) > rad
    return rows


def density():
    assert 8**24 < (2**16)*(7**21)
    for m, d in [(16, 5), (24, 8)]:
        code = distant(m, d)
        assert all(apply(code, add(dual_coords(code, m), v)) == v for v in cube(d))
        n, raw, E, c, out, P, W = hard(m, d, code)
        rng = Random(m)
        for _ in range(256):
            u = rng.getrandbits(n) & ~(1 << (2*m))
            base = apply(raw, u)
            y = (u >> m) & low(m)
            b, k = u >> (2*m+1) & 1, u >> (2*m+2)
            expected = b*k*bit(y) ^ ((1-b)*int(apply(code, y).bit_count() % 3 == 0))
            assert bit((trace(base ^ c[0], E) ^ trace(base ^ c[1], E)) & out) == expected
        if m == 16:
            a = walsh(sign(int(apply(code, y).bit_count() % 3 == 0)) for y in cube(m))
            assert all(not v for i, v in enumerate(a) if 0 < i.bit_count() <= m//8)
            assert sum(v*v for v in a[1:]) > 3 << (2*m-2)
    m, d = 198, 4
    code = distant(m, d)
    n, raw, E, c, out, P, W = hard(m, d, code)
    assert n+1 == 400 and len(raw) == 808 and rank(P) == 197
    assert rank(raw[:2*m]) == rank(raw[2*(m+2):2*(2*m+2)]) == 396
    assert Q(100, 101) > Q(99, 100)
    print("coded MOD3 and density check", (n+1, len(raw)//2), "minimum row-space weight",
          min(v.bit_count() for v in span(code) if v))


if __name__ == "__main__":
    guard()
    check_rates()
    check_pins(Random(314))
    check_solvers()
    large_profile()
    check_join()
    positive_projection()
    check_bent()
    mod3_audit()
    unit_check()
    print("all ideals", check_ideals(4, 4))
    dictionary(4)
    hard_check(4, 4)
    hard_check(6, 6)
    density()
    print("OK")
