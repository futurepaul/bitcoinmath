"""Stage 1, Seam 30A. Exact finite audits. Run with the limits in the report."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import os
from random import Random
import resource
import sys


def check(ok, tag="check failed"):
    if not ok:
        raise RuntimeError(tag)


def guard():
    check(__debug__ and sys.flags.optimize == 0, "use unoptimized Python")
    check("error" in sys.warnoptions and sys.dont_write_bytecode, "use -W error -B")
    check(os.sched_getaffinity(0) == {6}, "pin to CPU 6")
    check(os.nice(0) >= 10, "use nice -n 10")
    check(resource.getrlimit(resource.RLIMIT_AS)[0] == 1048576 * 1024, "ulimit -v 1048576")


def bit(x):
    return x.bit_count() & 1


def sg(x):
    return 1-2*bit(x)


def apply(rows, x):
    return sum(bit(r & x) << i for i, r in enumerate(rows))


def transpose(rows, n):
    return [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(n)]


def reduce_vec(v, base):
    for i in sorted(base, reverse=True):
        if v >> i & 1:
            v ^= base[i]
    return v


def basis(rows):
    base = {}
    for v in rows:
        v = reduce_vec(v, base)
        if v:
            base[v.bit_length()-1] = v
    return base


def rank(rows):
    return len(basis(rows))


def span(rows):
    a = [0]
    for r in rows:
        a += [x ^ r for x in a]
    return a


def walsh(a):
    a = list(a)
    step = 1
    while step < len(a):
        for i in range(0, len(a), 2*step):
            for j in range(i, i+step):
                x, y = a[j], a[j+step]
                a[j], a[j+step] = x+y, x-y
        step *= 2
    check(step == len(a))
    return a


def evaluate(n, gates, x, error=0):
    w = x | (1 << n)
    slots = []
    for i, (a, b) in enumerate(gates):
        u, v = bit(a & w), bit(b & w)
        slots.append(u+2*v)
        w |= ((u*v) ^ (error >> i & 1)) << (n+1+i)
    return slots, w


# Cut with b products and r raw bypass bits. Raw rows are homogeneous.
# c0,c1 are packed constants, E is the list of feedback masks in operand order.
def cut_sum(n, b, raw, E, c0, c1, left, right):
    K = len(raw)-b
    R = rank(raw)
    check(len(E) == 2*b and all(e < 1 << (i//2) for i, e in enumerate(E)))
    columns = transpose(raw, n)
    code = basis(columns)
    syn = [reduce_vec(1 << i, code) for i in range(len(raw))]
    # The vector index is low processed outputs on side 0, high pending outputs on side 1.
    tab = {(z, 0, 0): right(z) for z in range(1 << K)}
    profiles = []
    for j in range(K):
        pos, d = (2*j, 2) if j < b else (b+j, 1)
        suffix = basis(syn[pos+d:])
        allowed = []
        for u in range(1 << d):
            v = u << pos
            sy = reduce_vec(v, code)
            allowed.append((u, sy))
        nxt = defaultdict(int)
        lo = (1 << j)-1
        for (index, parity, carry), value in tab.items():
            if not value:
                continue
            prior = index & lo
            for u, sy in allowed:
                p = parity ^ sy
                if reduce_vec(p, suffix):
                    continue
                v0 = u ^ ((c0 >> pos) & ((1 << d)-1))
                v1 = u ^ (((c1 ^ carry) >> pos) & ((1 << d)-1))
                if j < b:
                    v0 ^= apply(E[pos:pos+2], prior)
                    v0, v1 = int(v0 == 3), int(v1 == 3)
                if v1 != (index >> j & 1):
                    continue
                dest = (index & ~(1 << j)) | (v0 << j)
                nc = carry
                if j < b:
                    if v1:
                        nc ^= apply(E, 1 << j)
                    nc &= -(1 << (pos+2))
                nxt[dest, p, nc] += value
        tab = nxt
        i = pos+d
        w = rank(syn[:i])+len(suffix)-len(syn)+R
        f = rank(e & ((1 << (j+1))-1) for e in E[i:])
        check(w >= 0 and len(tab) <= (1 << (K+w+f)))
        t = min(j+1, b)
        check(len(tab) <= (3**t << (K+w-t)))
        check((len(tab)**13) <= 1 << (13*(K+w)+6*b))
        profiles.append((w, f))
    check(all(p == c == 0 for z, p, c in tab))
    return sum(left(z)*v for (z, p, c), v in tab.items()) << (n-R), profiles


def cuts():
    rng = Random(30001)
    counts = Counter()
    for b in range(1, 8):
        for r in range(3):
            for trial in range(6):
                width = 2*b+r
                n = max(1, min(10, width+1-trial % 4))
                raw = [rng.getrandbits(n) for _ in range(width)]
                E = [rng.getrandbits(i//2) for i in range(2*b)]
                c0 = rng.getrandbits(width)
                c1 = c0 ^ (apply(raw, rng.randrange(1, 1 << n)) if trial % 2
                           else rng.getrandbits(width))
                K = b+r
                # A genuinely nonlinear continuation, with a raw bypass if r>0.
                h = b+2
                suffix = [tuple(rng.getrandbits(K+i+1) for _ in range(2)) for i in range(h)]
                output = (1 << (K+h)) | rng.getrandbits(K+h)
                def read(z):
                    return sg(evaluate(K, suffix, z)[1] & output)

                def direct(x, c):
                    u = apply(raw, x) ^ c
                    z = 0
                    for i in range(b):
                        a = (u >> (2*i) & 3) ^ apply(E[2*i:2*i+2], z)
                        z |= (a == 3) << i
                    return read(z | ((u >> (2*b)) << b))

                ans, prof = cut_sum(n, b, raw, E, c0, c1, read, read)
                check(ans == sum(direct(x, c0)*direct(x, c1) for x in range(1 << n)))
                counts["constant product" if abs(ans) == 1 << n else "varying product"] += 1
                counts["both widths positive"] += any(a*b1 for a, b1 in prof)
                counts["rank defect"] += rank(raw) < n
                for w, f in prof:
                    check(w <= width-rank(raw) and 3*f <= 2*b)
    check(len(counts) == 4 and min(counts.values()) > 0)
    print("cut sweep", dict(counts))


def restrictions():
    # Dense raw parity tests across arbitrary paired nonlinear two-bit block maps.
    rng = Random(30010)
    sizes = Counter()
    for d in range(4):
        for _ in range(10):
            blocks = 3
            H = list(basis(rng.getrandbits(9) for j in range(d)).values())
            u = rng.getrandbits(len(H))
            inputs = [rng.getrandbits(3) for j in range(blocks)]
            gates = [[rng.getrandbits(2) for j in range(8)] for i in range(blocks)]
            left, right = [[sg(rng.getrandbits(1)) for j in range(64)] for _ in range(2)]
            exact = 0
            for x in range(512):
                if apply(H, x) != u:
                    continue
                a = b = 0
                for j in range(blocks):
                    w = x >> (3*j) & 7
                    a |= gates[j][w] << (2*j)
                    b |= gates[j][w ^ inputs[j]] << (2*j)
                exact += left[a]*right[b]
            total = 0
            for h in range(1 << len(H)):
                tab = right.copy()
                for j in range(blocks):
                    temp = [0]*64
                    for w in range(8):
                        a, b = gates[j][w], gates[j][w ^ inputs[j]]
                        sign = sg(h & apply(H, w << (3*j)))
                        for i in range(64):
                            if i >> (2*j) & 3 == b:
                                temp[i ^ ((a ^ b) << (2*j))] += tab[i]*sign
                    tab = temp
                total += sg(h & u)*sum(a*b for a, b in zip(left, tab))
            check(total == exact << len(H))
            sizes["restricted" if H else "free"] += 1
            sizes["constant" if abs(exact) == 1 << (9-len(H)) else "varying"] += 1
    check(sizes["restricted"] and sizes["varying"])
    print("signed block contractions", dict(sizes))


def peeling():
    # Model all affine operand pairs on three bits and both constant changes.
    cases = Counter()
    for A, B, alpha, beta in product(range(16), range(16), range(2), range(2)):
        S = [[], []]
        for x in range(8):
            a, b = bit(A & (x | 8)), bit(B & (x | 8))
            branch = beta*a ^ alpha*b if alpha or beta else a
            S[branch].append((x, a*b, (a ^ alpha)*(b ^ beta)))
        for leaf in S:
            if not leaf:
                cases["empty"] += 1
                continue
            check(len({a ^ b for x, a, b in leaf}) == 1)
            check(any(all(bit(m & (x | 8)) == a for x, a, b in leaf) for m in range(16)))
            cases["proper" if len(leaf) < 8 else "whole"] += 1
    check(min(cases.values()) > 0 and len(cases) == 3)
    print("peeling branches", dict(cases))


def dense_cut():
    # Arbitrary-depth prefix, independent raw slots, nonzero propagation in every gap.
    rng = Random(30008)
    n, b = 20, 10
    raw = [1 << i for i in range(n)]
    for j in range(240):
        v, w = rng.sample(range(n), 2)
        raw[v] ^= raw[w]
    check(rank(raw) == n)
    E = [0, 0]
    for j in range(1, b):
        E.extend([rng.getrandbits(j) | (1 << (j-1)), rng.getrandbits(j)])
    c = rng.getrandbits(n)
    delta = rng.getrandbits(n)
    other = c ^ apply(raw, delta)
    rest = [(rng.getrandbits(j+1) | (1 << j), rng.getrandbits(j+1)) for j in range(b, 21)]
    readout = rng.getrandbits(21) | (1 << 21)
    def read(z):
        return sg(readout & evaluate(b, rest, z)[1])

    ans, prof = cut_sum(n, b, raw, E, c, other, read, read)
    # Independent bit-sliced evaluation on all 2^20 seeds.
    all_bits = (1 << (1 << n))-1
    patterns = [(all_bits // ((1 << (1 << j))+1)) << (1 << j) for j in range(n)]
    def lin(w, row):
        val = 0
        while row:
            v = row & -row
            val ^= w[v.bit_length()-1]
            row ^= v
        return val
    def signal(flips):
        z = []
        for i in range(b):
            pair = [lin(patterns, raw[j]) ^ lin(z, E[j]) ^ (all_bits*(flips >> j & 1))
                    for j in (2*i, 2*i+1)]
            z.append(pair[0] & pair[1])
        z.append(all_bits)
        for u, v in rest:
            z.append(lin(z, u) & lin(z, v))
        return lin(z, readout)
    check(ans == (1 << n)-2*(signal(c) ^ signal(other)).bit_count())
    check(abs(ans) < 1 << n and all(v > 0 for w, v in prof[:-1]))
    # A different full-rank chain, with any last N raw slots a basis.
    rows = [raw[i % n] for i in range(42)]
    check(min(i+rank(rows[2*i:]) for i in range(22)) == n)
    print("dense cut 21/20 mean, widths", F(ans, 1 << n), prof)


def spread(x, widths):
    mask = 0
    lo = 0
    for j, d in enumerate(widths):
        if x >> j & 1:
            mask |= ((1 << d)-1) << lo
        lo += d
    return mask


def zeta_means(widths, value):
    # No truth table. Generate z one at a time, update one support bucket.
    m = len(widths)
    masks = [spread(1 << i, widths) for i in range(m)]
    sums = [0]*(1 << m)
    for z in range(1 << sum(widths)):
        bucket = sum(int(bool(z & a)) << j for j, a in enumerate(masks))
        sums[bucket] += value(z)
    for j in range(m):
        for i in range(1 << m):
            if i >> j & 1:
                sums[i] += sums[i ^ (1 << j)]
    return [F(v, 1 << spread(i, widths).bit_count()) for i, v in enumerate(sums)]


def clean_pair(widths, f, g):
    a, b = zeta_means(widths, f), zeta_means(widths, g)
    return sum(u*v for u, v in zip(a, reversed(b))) / len(a)


def overlap_pair(widths, f, g):
    # Replace right z' by its bitwise complement. Each matrix = I + 2^d e0 e_last^T.
    # Component {0,last} or singleton {j}. Mixed radix enumeration, O(2^m) storage.
    n = sum(widths)
    shifts = [sum(widths[:j]) for j in range(len(widths))]
    maxima = [(1 << d)-1 for d in widths]
    total = work = peak = 0
    tuples = 1
    for radix in maxima:
        tuples *= radix
    # product(*ranges) would materialize the local alphabets for a very wide group.
    for index in range(tuples):
        comp = []
        for radix in maxima:
            index, v = divmod(index, radix)
            comp.append(v)
        start = sum(x << i for x, i in zip(comp, shifts))
        axes = [i for i, u in enumerate(comp) if not u]
        loc = span(maxima[j] << shifts[j] for j in axes)
        arr = [g((1 << n)-1 ^ start ^ x) for x in loc]
        for a, j in enumerate(axes):
            for i in range(len(arr)):
                if not i >> a & 1:
                    arr[i] += arr[i ^ (1 << a)] << widths[j]
        total += sum(f(start ^ x)*v for x, v in zip(loc, arr))
        work += len(loc)
        peak = max(peak, len(loc))
    check(peak == (1 << len(widths)) and work == 1 << n)
    return F(total, 1 << (n+len(widths)))


def streaming():
    rng = Random(30002)
    varying = trivial = 0
    for widths in ([1], [1, 1], [2], [2, 1], [1, 3, 2], [3, 2, 3], [4, 1, 1, 1]):
        n, m = sum(widths), len(widths)
        for i in range(5):
            seeds = [rng.getrandbits(n) for _ in range(6)]
            def f(z):
                return sg((bit(z & seeds[0])*bit(z & seeds[1])) ^ bit(z & seeds[2]))
            def g(z):
                return sg((bit(z & seeds[3])*bit(z & seeds[4])) ^ bit(z & seeds[5]))
            old = new = 0
            for x in range(1 << m):
                a = spread(x, widths)
                for y in range(1 << n):
                    old += f(a & y)*g(~a & y)
                    new += f(a & y)*g(a & ~y)
            for s, alg in ((old, clean_pair), (new, overlap_pair)):
                check(alg(widths, f, g) == F(s, 1 << (n+m)))
                varying += abs(s) < 1 << (n+m)
                trivial += abs(s) == 1 << (n+m)
    check(varying > 0 and trivial > 0)
    print("two streaming transforms, varying/constant", varying, trivial)


def qrank(matrix):
    pivots = {}
    for row in matrix:
        a = list(map(F, row))
        for j in range(len(a)):
            if not a[j]:
                continue
            if j in pivots:
                a = [x-a[j]*y for x, y in zip(a, pivots[j])]
            else:
                pivots[j] = [x/a[j] for x in a]
                break
    return len(pivots)


def trace_family(widths, B, L):
    n, m = sum(widths), len(widths)
    N = n+m+2
    tag, flag = 1 << (N-2), 1 << (N-1)
    gates = []

    def mul(a, b):
        gates.append((a, b))
        return 1 << (N+len(gates))

    j = 0
    for i, d in enumerate(widths):
        for _ in range(d):
            mul(1 << (n+i), (1 << j) ^ tag)
            j += 1
    forms = [r << (N+1) for r in transpose(L, n)]
    for i in range(2, n+1):
        r = 0
        for j in range(i-1):
            if B[i] >> j & 1:
                r ^= forms[j]
        term = mul(forms[i-1], r)
        if i < n:
            forms[i] ^= term
    switch = mul(tag, flag)
    mul((1 << N) ^ switch, term)
    check(len(gates) == 2*n+1 and rank(L) == n)
    check(rank(r & ((1 << N)-1) for g in gates for r in g) == N)
    return gates


def core(n, B, x):
    w = x & 3
    for i in range(2, n+1):
        w |= (((x >> i & 1) ^ ((w >> (i-1) & 1)*bit(w & B[i]))) << i)
    return w >> n


def small_errors():
    n, m, N = 4, 3, 9
    widths = [2, 1, 1]
    L, B = [3, 7, 13, 8], [0, 0, 1, 2, 7]
    T = transpose(L, n)
    gates = trace_family(widths, B, L)
    H = []
    avg, pair = [], []
    for u in range(1 << n):
        vals = [sg(core(n, B, apply(T, z) ^ u)) for z in range(1 << n)]
        avg.append(sum(zeta_means(widths, vals.__getitem__)) / (1 << m))
        pair.append(overlap_pair(widths, vals.__getitem__, vals.__getitem__))
    for e in range(1 << len(gates)):
        v = [sg(evaluate(N, gates, x, e)[1] >> (N+len(gates))) for x in range(1 << N)]
        exact = F(sum(a*v[i ^ (1 << (N-2))] for i, a in enumerate(v)), 1 << N)
        H.append(exact)
        u = apply(T, e) ^ ((e >> n & 3) << 2)
        check(2*exact == sg(e & 64)*avg[u] + (1 if e & 128 else pair[u]))
    G = walsh(H)
    expected = [0]*len(H)
    for d, a in enumerate(walsh(avg)):
        word = apply(L, d) | ((d >> 2) << n)
        expected[word | 64] = 16*a
        p = walsh(pair)[d]
        expected[word] = 8*(p + 16*(not d))
        expected[word | 128] = 8*(p - 16*(not d))
    check(G == expected and abs(H[0]) < 1)
    print("error table, nonzero groups, clean mean", len(H), sum(bool(x) for x in G), H[0])


def hostile():
    widths = [2, 2]+[1]*6
    n, m, N = 10, 8, 20
    B = [0, 0, 1, 2, 1, 8, 2, 13, 88, 127, 241]
    L = [304, 922, 310, 888, 11, 205, 680, 960, 795, 218]
    T = transpose(L, n)
    gates = trace_family(widths, B, L)
    for d in range(1, 6):
        size = 1 << d
        counts = [[0]*size for _ in range(size)]
        for x, y in product((0, size-1), range(size)):
            counts[x & y][x & ~y] += 1
        check(qrank(counts) == size)
        check(all(v == (size*(i == j == 0)+(i+j == size-1))
                  for i, row in enumerate(counts) for j, v in enumerate(row)))
    def f(z):
        return sg(core(n, B, apply(T, z)))

    A = sum(zeta_means(widths, f)) / (1 << m)
    P = overlap_pair(widths, f, f)
    old = clean_pair(widths, f, f)
    check((old+A)/2 == F(33217, 65536) and P != old and abs(P) < 1)
    # Independent exhaustive oracle. These arrays are not used in either streaming algorithm.
    vals = [f(z) for z in range(1 << n)]
    sums = [0, 0, 0]
    for x in range(1 << m):
        a = spread(x, widths)
        for y in range(1 << n):
            p = vals[a & y]
            sums[0] += p
            sums[1] += p*vals[a & ~y]
            sums[2] += p*vals[~a & y]
    check(sums == [v*(1 << (n+m)) for v in (A, P, old)])
    rng = Random(30003)
    for _ in range(1000):
        raw, e = rng.getrandbits(N), rng.getrandbits(21)
        x, y = (raw >> n) & 255, raw & 1023
        t, a = raw >> 18 & 1, raw >> 19
        z = spread(x, widths) & (y ^ (1023*t))
        u = apply(T, z ^ (e & 1023)) ^ ((e >> 10 & 255) << 2)
        v = (core(n, B, u) ^ (e >> 18 & 1)) * (1 ^ (t*a) ^ (e >> 19 & 1))
        check((v ^ (e >> 20)) == evaluate(N, gates, raw, e)[1] >> (N+len(gates)))
    spec = walsh([sg(core(n, B, x)) for x in range(1 << n)])
    check(all(a % 32 == 0 for a in spec))
    rows = [0]*1024
    full = set()
    for d, val in enumerate(spec):
        p = apply(L, d)
        groups = sum(bool(p & spread(1 << i, widths)) for i in range(m))
        rows[p] = (val // 32) << (m-groups)
        act = [i for i in range(2, n+1) if i == n or d >> i & 1]
        other = 1023 ^ sum(1 << (i-1) for i in act)
        if len(act) == 5 and rank(B[i] & other for i in act) == 5:
            full.add(p)
            check(abs(val) == 32)
    many = cancel = cert = 0
    for i in range(128):
        entries = [rows[i | (v << 7)] for v in range(8)]
        if i | (7 << 7) not in full:
            continue
        cert += 1
        many += sum((i | (v << 7)) in full for v in range(8)) >= 2
        cancel += abs(sum(entries)) < sum(map(abs, entries))
        check(all(sum(sg(s & (1 << j))*x for j, x in enumerate(entries)) for s in range(256)))
    check((len(full), cert, many, cancel) == (32, 4, 1, 2))
    columns = L + [1 << i for i in range(2, n)]
    def gap(S):
        return rank(columns[i] for i in S)+rank(r for j, r in enumerate(columns) if j not in S)-n
    low = min(gap({0, *v}) for v in combinations(range(1, 18), 8))
    check(low == 4 and comb(17, 8) == 24310)
    print("hostile 21/20 A, B, H, old H, min split excess", A, P, (A+P)/2, (A+old)/2, low)


def chains():
    # Switches each occur in one AND. The last increment closes an affine parity.
    for k in range(2, 8):
        hist = []
        for cheat in (0, 1):
            table = []
            for seed in range(1 << k):
                diff = (seed >> 1) | ((bit(seed >> 1) ^ cheat) << (k-1))
                chain = [seed & 1]
                for i in range(k):
                    chain.append(chain[-1] ^ (diff >> i & 1))
                check((chain[0] ^ chain[-1]) == cheat)
                table.append((diff, sum(v << j for j, v in enumerate(chain))))
            hist.append(table)
            check(sum(d.bit_count() for d, _ in table) == k*(1 << (k-1)))
        for coord in (0, 1):
            for mask in range(1 << (k+coord)):
                a, b = [Counter(row[coord] & mask for row in rows) for rows in hist]
                detects = mask == (1 << k)-1 if not coord else (mask & (1 | 1 << k)) == (1 | 1 << k)
                check((a != b) == detects)
    for u, v, w, z in product(range(2), repeat=4):
        check(charge(u, v, w, z) >= u*v*w)
        if z == u*v:
            check(charge(u, v, w, z) == u*v*w)
        check(2*u*v == u+v-(u ^ v))
    print("paths 2..7 all marginal masks, scalar clause patterns checked")


def references():
    # Hybrid switch circuits with a common nonlinear tail. Recompress all differences
    # as independent functions, verify adjacent relations and a binary XOR tree.
    rng = Random(30009)
    nonzero = zero = altered = 0
    for trial in range(50):
        n, k = 6, 5
        gates = [tuple(rng.getrandbits(n+1+i) for _ in range(2)) for i in range(k)]
        X = list(range(1 << n))
        if trial == 0:
            gates = [(1 << i, 32) for i in range(4)]+[(1 | (15 << (n+1)), 2)]
        paths = []
        for j in range(k+1):
            circuit = [(a ^ ((i < j and (trial != 0 or i < 4)) << n), b) for i, (a, b) in enumerate(gates)]
            paths.append([evaluate(n, circuit, x)[1] >> (n+k) for x in X])
        def tab_xor(a, b):
            return [x ^ y for x, y in zip(a, b)]
        def check_node(a, b, c):
            return sum(tab_xor(tab_xor(a, b), c)) == 0
        nodes = []
        for a, b in zip(paths, paths[1:]):
            child = tab_xor(a, b)
            check(check_node(a, b, child))
            bad = child.copy()
            bad[rng.randrange(len(X))] ^= 1
            check(not check_node(a, b, bad))
            altered += 1
            nodes.append(child)
        root = tab_xor(paths[0], paths[-1])
        check(sum(root) <= sum(map(sum, nodes)))
        while len(nodes) > 1:
            a, b = nodes.pop(), nodes.pop()
            c = tab_xor(a, b)
            check(check_node(a, b, c))
            nodes.insert(0, c)
        check(nodes[0] == root)
        nonzero += any(root)
        zero += not any(root)
    check(nonzero and zero)
    print("reference DAGs nonzero/zero roots, rejected mutations", nonzero, zero, altered)


def charge(u, v, w, z):
    return u*v-2*u*z-2*v*z+3*z+z*w


def permute(x, D):
    for i in range(D):
        x ^= int(x >> i & 3 == 3) << (i+2)
    return x


def syntax(B, D, cheat):
    # Two extra tag inputs a,b. The cheat changes only one constant.
    N, gates = 4*B+2, []
    a, b, one = 1 << (N-2), 1 << (N-1), 1 << N
    def mul(p, q):
        gates.append((p, q))
        return 1 << (N+len(gates))

    X, Y, S, T = [[1 << (k*B+i) for i in range(B)] for k in range(4)]
    for arr in (X, S):
        for i in range(D):
            arr[i+2] ^= mul(arr[i], arr[i+1])
    P = 0
    for x, y in zip(X, Y):
        P ^= mul(x, mul(a, y))
    c = mul(b, one ^ a ^ P)
    T[0] ^= mul(one ^ a, b ^ (one if not cheat else 0))
    Q = 0
    for s, t in zip(S, T):
        Q ^= mul(s, mul(c, t))
    output = Q ^ mul(one ^ b, P)
    check(len(gates) == 4*B+2*D+3)
    return N, gates, output


def clauses():
    B, D = 3, 1
    k = 1 << B
    circuits = [syntax(B, D, i) for i in range(2)]
    N, gates, out = circuits[0]
    check(out == circuits[1][2])
    check([p ^ q for g, h in zip(gates, circuits[1][1]) for p, q in zip(g, h) if p != q] == [1 << N])
    check(sorted(permute(x, D) for x in range(k)) == list(range(k)))
    hist = [Counter(), Counter()]
    truth, penalties = Counter(), Counter()
    loc = {}
    for x, y, s, t in product(range(k), repeat=4):
        seed = x | y << B | s << (2*B) | t << (3*B)
        X, S = permute(x, D), permute(s, D)
        u, v = bit(X & y), bit(S & t)
        truth[u, v] += 1
        for cheat, (_, g, result) in enumerate(circuits):
            val = []
            for tag in range(4):
                trace = evaluate(N, g, seed | tag << (4*B))[1]
                val.append(bit(trace & result))
                hist[cheat][tag, val[-1]] += 1
                # Entire tagged traces at X,S and fixed y (A) or t (B).
                if not cheat and (tag == 2 or not u):
                    key = (x, s, t if tag == 2 else y, tag)
                    test = trace >> (N+1)
                    check(loc.setdefault(key, test) == test)
            _, a, b, z = val
            check(val == [0, u, v ^ (cheat & S & 1), u*v])
            pen = charge(a, b, 1 ^ z, z)
            check(pen == (cheat & u & S & 1))
            penalties[cheat, pen] += 1
    check(hist[0] == hist[1] and min(truth.values()) > 0 and len(truth) == 4)
    rate = F(penalties[1, 1], k**4)
    check(rate == F(k-1, 4*k) and 3*rate > F(1, 2))
    for h in range(B+1):
        for q in range(B-h+1):
            err = 0
            for x, y, s, t in product(range(k), repeat=4):
                u = bit(permute(x, D) & y)
                v = bit(permute(s, D) & t)
                guess = (1 ^ u*v) if u else bit(permute(s, D) & t & ((1 << (h+q))-1))
                err += guess != (u ^ v)
            check(F(err, k**4) == F(k+1, 4*k)*(1-F(1 << (h+q), k)))
    print("tagged clause patterns", sorted(truth.items()), "cheat penalty", rate)


def projections():
    # Exact fiber optimum for arbitrary functions of the left word and the projected right.
    spaces, n = {frozenset([0])}, 4
    for j in range(n):
        for U in list(spaces):
            for v in range(1, 1 << n):
                spaces.add(U.union(x ^ v for x in U))
    check(len(spaces) == 67)
    tight = proper = 0
    for U in spaces:
        rows = list(basis(sorted(U)).values())
        for a in range(1 << n):
            mass = 0
            for x in range(1 << n):
                Freq = permute(x, 2)
                signed = Counter()
                for y in range(1 << n):
                    signed[apply(rows, y)] += sg(y & (a ^ Freq))
                best = sum(abs(t) for t in signed.values())
                check(best == (1 << n)*int((Freq ^ a) in U))
                mass += best
            check(mass == len(U)*(1 << n))
            tight += 1
            proper += 1 < len(U) < 1 << n
    print("all subspaces and cosets, nontrivial", tight, proper)


def leaf_tests():
    # Check the two inequalities on actual cells, including nonlinear extra products.
    rng = Random(30004)
    B, size = 2, 4
    assignments = list(product(range(size), repeat=4))
    used = [0, 0]
    positive = [0, 0]
    for case in range(2):
        for trial in range(180):
            q, h = trial % 2, (trial//2) % 2
            r = B+q if not case else q
            masks = [rng.getrandbits(4 if not case else 2) for _ in range(r)]
            # Include Z in the first case and the gated V terms in the second.
            funcs = [rng.getrandbits(1 << (4+r+2*case)) for _ in range(3)]
            prod_masks = [(rng.getrandbits(13+j), rng.getrandbits(13+j)) for j in range(h)]
            test, guess = (rng.getrandbits(13+h) for _ in range(2))
            signed, m = 0, 0
            for x, y, s, t in assignments:
                u, v = bit(x & y), bit(s & t)
                raw = x | s << 2 | y << 4 | t << 6
                inp = x | s << 2 | apply(masks, t if case else y | t << 2) << 4
                if case:
                    inp |= y << (4+r)
                feats = sum((fn >> inp & 1) << i for i, fn in enumerate(funcs))
                extra = (u*bit(t & s & 1)) if case else u*v
                word = raw | 256 | feats << 9 | extra << 12
                for j, (a, b) in enumerate(prod_masks):
                    word |= (bit(word & a)*bit(word & b)) << (13+j)
                if bit(word & test) or bit(word & guess):
                    continue
                signed += int(not u and not v)-int(bool(u ^ v))
                m += 1
            check(signed*(1 << B) <= (1 << (h+q))*len(assignments))
            used[case] += 0 < m < len(assignments)
            positive[case] += signed > 0
    check(min(used+positive) > 0)
    print("mixed and gated nontrivial cells, positive deficits", used, positive)


# M[i][j] is a two-bit column from earlier product j into the two operands at i.
def orth(a):
    return ((a & 1) << 1) | (a >> 1)


def columns_of(gates, n, t):
    return [[((a >> (n+1+t+j)) & 1) + 2*((b >> (n+1+t+j)) & 1)
             for j in range(i)] for i, (a, b) in enumerate(gates[t:])]


def charged(M, diff):
    # First mark every product needed to make the simultaneous controls affine.
    force = set()
    for row, w in zip(M, diff):
        force.update(i for i, col in enumerate(row) if bit(orth(w) & col))
    for i in reversed(range(len(M))):
        if i in force:
            force.update(j for j, col in enumerate(M[i]) if col)
    return force | {i for i, w in enumerate(diff) if w}


def reachable(M):
    sets = []
    for i in range(len(M)):
        R = {i}
        for j in range(i+1, len(M)):
            if any(M[j][v] for v in R):
                R.add(j)
        sets.append(R)
    return sets


def ranks_by_slot(M):
    return [[2 if i == j else rank(M[j][v] for v in R if v < j)
             for j in range(len(M))] for i, R in enumerate(reachable(M))]


def subspace_savings(M, diff):
    return sum(not diff[i] and all(not bit(col & orth(diff[j]))
                                   for j, row in enumerate(M) for v, col in enumerate(row) if v in R)
               for i, R in enumerate(reachable(M)))


def A(k):
    return F((k+3)**2, 4*(k*k+3))


def B1(k):
    return F(k*k+2*k+5, 2*(k*k+3))


def product_bound(M, ks):
    ans = 0
    for degs in ranks_by_slot(M):
        factor = F(1)
        for k, d in zip(ks, degs):
            factor *= (1, B1(k), A(k))[d]
        ans += factor
    return ans


def check_code(M, ks):
    d = len(M)
    size = 4**d
    h, weights = [], []
    for word in range(size):
        diff = [word >> (2*i) & 3 for i in range(d)]
        saved = subspace_savings(M, diff)
        check(saved == d-len(charged(M, diff)))
        h.append(saved)
        weight = 1
        for k, x in zip(ks, diff):
            weight *= 1 if x else k
        weights.append(weight)
    K = walsh(h)
    check(min(K) >= 0 and sum(K) == d*size)
    # Direct matrix Rayleigh quotient without any factorization.
    num = sum(weights[i]*weights[j]*K[i ^ j] for i in range(size) for j in range(size))
    den = size*sum(x*x for x in weights)
    check(F(num, den) == product_bound(M, ks))
    # A finite truncated nonnegative eigenvalue certificate using min(Tg/g).
    g = [7]+[int(sum(bool(i >> (2*j) & 3) for j in range(d)) == 1) for i in range(1, size)]
    tg = [sum(K[i ^ j]*x for j, x in enumerate(g)) for i in range(size)]
    lo = min(F(x, y) for x, y in zip(tg, g) if y)
    check(lo > K[0])
    theta = (lo+K[0])/2
    freq = [(size*a-theta)*v*v for a, v in zip(h, walsh(g))]
    check(min(walsh(freq)) >= 0 and walsh(freq)[0] > 0)
    return Counter(d-x for x in h)


def codes():
    kinds = Counter()
    for x, y, z in product(range(4), repeat=3):
        kinds[tuple(sorted(check_code([[], [x], [y, z]], [30, 8, 8]).items()))] += 1
    for x in (1, 2, 3):
        check(check_code([[], [x]], [16, 16]) == {0: 1, 1: 4, 2: 11})
    star = check_code([[], [1], [2, 0]], [30, 8, 8])
    triangle = check_code([[], [1], [1, 2]], [30, 8, 8])
    shared = [[], [0], [1, 2], [2, 3, 0]]
    check_code(shared, [30, 30, 8, 8])
    check(product_bound(shared, [30, 30, 8, 8]) == 2*A(8)+2*A(30)*B1(8)**2)
    print("64 triple masks, histograms", len(kinds), "fork", sorted(star.items()),
          "triangle", sorted(triangle.items()))


def pins():
    rng = Random(30005)
    counts = Counter()
    for case in range(32):
        n, t = 8, 1
        gates = [(1, 2)]
        if case % 3 == 0:
            matrix = [[], [0], [1, 2], [2, 1, 0]]
        elif case % 3 == 1:
            matrix = [[], [3], [1, 2], [0, 0, 1]]
        else:
            matrix = [[rng.randrange(4) for _ in range(i)] for i in range(4)]
        for row in matrix:
            masks = transpose(row, 2)
            gates.append(tuple((a << (n+1+t)) | rng.getrandbits(n+1+t) for a in masks))
        # An unrestricted last gate, held fixed in the label.
        gates.append((rng.getrandbits(n+6), rng.getrandbits(n+6)))
        M = columns_of(gates, n, t)
        check(M[:-1] == matrix)
        raw = range(1 << n)
        obs = [evaluate(n, gates, x) for x in raw]
        labels = [u[-1] for u, w in obs]
        L = rank(a & ~(1 << n) for a in gates[-1])
        check(len(set(labels)) <= 1 << L)
        for _ in range(400):
            x, y = rng.sample(raw, 2)
            if labels[x] != labels[y]:
                continue
            diff = [a ^ b for a, b in zip(obs[x][0], obs[y][0])]
            w = diff[t:]
            P = charged(M, w)
            check(len(P) == len(M)-subspace_savings(M, w))
            counts["varying" if any(w) else "equal"] += 1
            counts["extra pins"] += len(P)-sum(map(bool, w))
            counts["savings"] += len(matrix)-len(P)
            S = list(raw)
            for i in [0]+[j+t for j in sorted(P)]:
                mask = orth(diff[i]) or 1
                S = [z for z in S if not bit((obs[z][0][i] ^ obs[x][0][i]) & mask)]
            check(x in S and y in S and len(S) >= 1 << (n-t-len(P)))
            check(len(S) == 1 << rank(z ^ x for z in S))
            target = obs[x][1] ^ obs[y][1]
            check(all(obs[z][1] ^ obs[z ^ x ^ y][1] == target for z in S))
    check(len(counts) == 4 and min(counts.values()) > 0)
    print("anchor collisions", dict(counts))


def dense():
    # Exact 3N/2. Make the entire prefix invariant along the two repeated raw masks.
    n = 10
    rng = Random(30006)
    for trial in range(1, 100):
        gates = []
        even = sum(1 << i for i in range(0, n, 2))
        for i in range(n):
            masks = []
            for _ in range(2):
                u = rng.getrandbits(n+1+i)
                u ^= bit(u & even) | (bit(u & (even << 1)) << 1)
                masks.append(u | ((1 << (n+i)) if i else 0))
            gates.append(tuple(masks))
        P = [(rng.getrandbits(n-2) | (1 << (n-2+i))) << (n+1) for i in range(2)]
        for i in range(n//2):
            gates.append((P[0] ^ (1 << (2*i)), P[1] ^ (2 << (2*i))))
        tab = [evaluate(n, gates, x) for x in range(1 << n)]
        if all(len({u[i] for u, _ in tab}) == 4 for i in range(len(gates))):
            break
    else:
        raise RuntimeError("dense example not found")
    check(len({tuple(u[n:]) for u, _ in tab}) == 1 << n)
    check(rank(r & 1023 for g in gates for r in g) == n)
    check(2*len(gates) == 3*n)
    # k=2. A nonzero coding change forces a prefix of length at least n-1.
    totals = stress(n, gates, tab, n, n, n//2)
    print("dense 3/2 trial and all-cut certificates", trial, totals)


def stress(n, gates, tab, L, start, b):
    check(len({tuple(u[start:start+b]) for u, _ in tab}) == 1 << n)
    for t in range(n-1):
        M = columns_of(gates, n, t)
        check([j for j, row in enumerate(M) if not any(row)] == [0])
        check(all(any(col for col in row[1:]) for row in M[2:]))
        for j in range(start-t, start+b-t):
            for w in (1, 2, 3):
                diff = [0]*len(M)
                diff[j] = w
                charged_set = charged(M, diff)
                check(set(range(L-1-t)) <= charged_set)
                check(len(charged_set) > n-2-t)
    return (n-1)*3*b


def layered():
    # A small realization with dense, growth, compression, coding, pattern and triple stages.
    n, L, h, b = 8, 10, 2, 6
    rng = Random(30007)
    for trial in range(1, 2000):
        gates = []
        for i in range(L):
            gates.append(tuple(rng.getrandbits(n+1+i) | ((1 << (n+i)) if i else 0)
                               for _ in range(2)))
        gates.append(tuple(rng.getrandbits(n+1+L) for _ in range(2)))
        comp = [rng.getrandbits(L+1) << (n+1) for _ in range(h)]
        if rank((w >> (n+L-1)) & 3 for w in comp) != 2:
            continue
        E = [1 << i for i in range(n+1)]+comp
        def fill(bank, mask):
            a = 0
            for i, row in enumerate(bank):
                if mask >> i & 1:
                    a ^= row
            return a
        cols = [rng.getrandbits(len(E)) for _ in range(2*b)]
        coding = [fill(E, v) for v in cols]
        if any(rank((v >> (n+L-1)) & 3 for v in coding[i:i+2]) != 2
               for i in range(0, 2*b, 2)):
            continue
        if rank(c & ~(1 << n) for c in cols) != n+h:
            continue
        start = len(gates)
        gates += list(zip(coding[::2], coding[1::2]))
        H = E + [1 << (n+1+i) for i in range(start, start+b)]
        gates.append(tuple(fill(H, rng.getrandbits(len(H))) for _ in range(2)))
        H.append(1 << (n+len(gates)))
        gates.append(tuple(fill(H, rng.getrandbits(len(H))) for _ in range(2)))
        gates.append((1 << (n+len(gates)), fill(H, rng.getrandbits(len(H)))))
        tab = [evaluate(n, gates, x) for x in range(1 << n)]
        if all(len({u[i] for u, _ in tab}) == 4 for i in range(len(gates))):
            break
    else:
        raise RuntimeError("layered example not found")
    print("layered trial, gates, all-cut certificates", trial, len(gates),
          stress(n, gates, tab, L, start, b))


def greedy():
    # Finite covering bound at the old distance fraction, including a forced parent.
    check(50**50 * 3**33 < 2**99 * 33**33 * 17**17)
    check(F(3, 2)+F(9, 10)*(F(34, 100)-F(1, 100)) == F(1797, 1000))
    for e in range(2, 6):
        b = (33*e)//50
        M = [[]]+[[1]+[0]*(i-1) for i in range(1, e)]
        ball = []
        for x in range(4**e):
            w = [(x >> (2*i)) & 3 for i in range(e)]
            c = len(charged(M, w))
            check(c >= sum(map(bool, w)))
            if c <= b:
                ball.append(x)
        check(len(ball) <= sum(comb(e, i)*3**i for i in range(b+1)))
        remaining = set(range(4**e))
        code = []
        while remaining:
            x = min(remaining)
            code.append(x)
            remaining.difference_update(x ^ u for u in ball)
        check(len(code)*len(ball) >= 4**e)
        check(all((a ^ b1) not in ball for a, b1 in combinations(code, 2)))


def rates():
    for gaps in (1, 2, 3):
        miss = sum(all(not (a and b) for a, b in zip(cols[::2], cols[1::2]))
                   for cols in product(range(4), repeat=2*gaps))
        check(miss == 7**gaps and F(7, 16)**4 < F(1, 4))
    # Entropy of normalized squared entries (k,1,1,1), by exponentiation.
    for k, r in [(7, 41), (8, 34), (16, 11), (30, 4)]:
        m = k*k
        check((m+3)**(100*(m+3)) < (m**(100*m) << (r*(m+3))))
        check(A(k) >= B1(k)**2)
    check(B1(30) >= B1(8)**2)
    for e, d, goal in [(600, 25, F(1671, 1000)), (900, 40, F(3513, 2000))]:
        check(A(16)*(e-d+d*B1(16)) > F(34*e, 100))
        check(F(3, 2)+F(285*e, 1000000) == goal)
    for d, roots, cost, goal in [(2, 494, 2021, F(902893, 500000)),
                                 (4, 315, 3170, F(37119, 20000))]:
        h = d*A(8)+A(30)*B1(8)**(d+1)
        c, p = F(cost, 1000), F(roots, 1000)
        rate = F(d*34+4, 100)
        check(h > d+1-c > d*A(8))
        check(c*p < 1 and F(3, 2)+p*(d+1-c-rate/2) == goal)
        check(1-c*p+(d+1)*p < goal)
    check(A(7) > F(48, 100) and F(52, 100)*F(185, 100)+F(3, 100) < 1)
    check(F(3, 2)+F(185, 100)*F(275, 1000) == F(200875, 100000))
    # Density, hierarchy and Fourier exponent margins.
    gamma = F(23210, 28371)
    check(gamma*F(13, 10) > 1 > gamma*F(61, 50))
    check(F(19, 20) < F(20, 21))
    check(3**5 < 2**8 and F(45, 52)*F(11, 10) < 1)
    check(F(45, 52)*F(23, 20) < 1 and F(45, 52)+F(1, 25) < F(10, 11))
    check(F(45, 26)*F(52, 100) < F(10, 11))
    check(F(45, 52)+F(1, 12) < F(19, 20))
    check(F(4*10+2, 4*10) == F(21, 20))
    check(F(6, 13) == 2*(1-F(10, 13)) == F(3, 5)*F(10, 13))
    print("rates and strict clock margins verified")


def main():
    guard()
    rates()
    greedy()
    cuts()
    dense_cut()
    restrictions()
    peeling()
    streaming()
    small_errors()
    hostile()
    chains()
    references()
    clauses()
    projections()
    leaf_tests()
    codes()
    pins()
    dense()
    layered()
    print("all exact checks passed")


if __name__ == "__main__":
    main()
