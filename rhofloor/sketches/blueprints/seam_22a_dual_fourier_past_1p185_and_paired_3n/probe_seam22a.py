"""Seam 22A. Exact integer tests. Run under the resource wrapper in the report."""
import itertools as it
import math
import os
import random
import resource
import sys
from collections import Counter
from functools import reduce
from operator import xor

assert __debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions
assert os.sched_getaffinity(0) == {4} and os.nice(0) == 10
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1024**3
R = random.Random(220428)
S = Counter()


def bits(a):
    while a:
        yield a & -a
        a &= a - 1


def add(seq):
    return reduce(xor, seq, 0)


def e(i):
    return 2 << i  # constant bit is bit zero


def val(a, x):
    return ((1 | x << 1) & a).bit_count() & 1


def sub(a, forms):
    return add(forms[b.bit_length()-1] for b in bits(a))


def basis(rows):
    piv = {}
    for i, r in enumerate(rows):
        while r:
            b = r & -r
            if b not in piv:
                piv[b] = r
                yield i
                break
            r ^= piv[b]


def rank(rows):
    return len(list(basis(rows)))


def space(n, eq):
    """Solve affine zeros by high pivot, then map old coordinates to free ones."""
    piv = {}
    for a in eq:
        while a > 1:
            j = a.bit_length()-2
            if j not in piv:
                piv[j] = a ^ e(j)
                break
            a ^= piv[j] ^ e(j)
        else:
            if a:
                return None
    f = [1]
    k = 0
    for j in range(n):
        if j in piv:
            f.append(sub(piv[j], f))
        else:
            f.append(e(k))
            k += 1
    return k, f


def points(flat):
    if flat is not None:
        k, f = flat
        for x in range(1 << k):
            yield sum(val(a, x) << i for i, a in enumerate(f[1:]))


def div(a, b):
    assert a % b == 0
    return a // b


def checkbound(count, exponent, den=2000):
    assert exponent >= 0 and count ** den <= 1 << exponent, (count, exponent, den)


def push(n, m, lin, pairs, equations=()):
    """Sum out n low variables, retaining m high ones. Indicator via multipliers."""
    d = n + m + len(equations)
    adj = [0]*d
    for a, b in it.chain(pairs, ((e(n+m+i), a) for i, a in enumerate(equations))):
        lin ^= (b if a & 1 else 0) ^ (a if b & 1 else 0) ^ (a & b)
        a &= ~1
        b &= ~1
        for p in bits(a):
            adj[p.bit_length()-2] ^= b
        for p in bits(b):
            adj[p.bit_length()-2] ^= a
    ext = ((1 << m)-1) << (n+1)
    live = ((1 << d)-1) << 1
    power = -len(equations)
    eq = []
    while live & ~ext:
        u = (live & ~ext) & -(live & ~ext)
        a = adj[u.bit_length()-2] & live
        v = (a & ~ext) & -(a & ~ext)
        if not v:
            eq.append(a ^ int(bool(lin & u)))
            live ^= u
        else:
            live ^= u | v
            a &= live
            b = adj[v.bit_length()-2] & live
            ca, cb = bool(lin & u), bool(lin & v)
            lin ^= (b if ca else 0) ^ (a if cb else 0) ^ (a & b) ^ int(ca and cb)
            for p in bits(a):
                adj[p.bit_length()-2] ^= b
            for p in bits(b):
                adj[p.bit_length()-2] ^= a
        power += 1
    def back(a):
        return ((a & ext) >> n) ^ (a & 1)
    prod = [(u >> n, v >> n) for u in bits(ext)
            for v in bits(adj[u.bit_length()-2] & ext) if v > u]
    return power, [back(a) for a in eq], back(lin), prod


def gauss(n, lin, pairs, eq=()):
    flat = space(n, eq)
    if flat is None:
        return 0
    k, f = flat
    power, tests, c, _ = push(k, 0, sub(lin, f), [(sub(a, f), sub(b, f)) for a, b in pairs])
    return 0 if any(tests) else (-1)**c << power


def qvalue(x, lin, pairs):
    return (-1)**(val(lin, x) ^ add(val(a, x)*val(b, x) for a, b in pairs))


def catco(r):
    even, alt = (r**4+r*r)//2, (r*r-r**4)//2
    return even, alt, r**6-r*r, 1-r**4


def weighted(n, eq, lin, pairs, binary, unary):
    """Product f(l,c), f=2,0,1,1, and unary ratios 2 or 3. Return sum and work."""
    flat = space(n, eq)
    if flat is None:
        return 0, 0
    k, f = flat
    lin = sub(lin, f)
    def repl(seq):
        return [(sub(a, f), sub(b, f)) for a, b in seq]
    pairs = repl(pairs)
    binary = repl(binary)
    unary = [(sub(a, f), r) for a, r in unary]
    todo, forced, mul = [], [], 1
    for l, c in binary:
        if l == 0:
            mul *= 2
            if c:
                forced.append(c)
        elif l != 1:
            if c in (0, l):
                unary.append((l, 2))
            elif c in (1, l ^ 1):
                forced.append(l ^ 1)
            else:
                todo.append((l, c))
    if forced:
        ans, cost = weighted(k, forced, lin, pairs, todo, unary)
    elif todo:
        l, c = todo.pop()
        a, ca = weighted(k, [l, c], lin, pairs, todo, unary)
        b, cb = weighted(k, [l ^ 1], lin, pairs, todo, unary)
        ans, cost = 2*a+b, ca+cb
        S['rank2 dual'] += 1
    else:
        return terminal(k, lin, pairs, unary, mul)
    checkbound(cost, 1056*k + 465*(len(todo)+len(unary)+(0 if forced else 1)))
    return ans*mul, cost


def terminal(k, lin, pairs, unary, mul=1):
    m = len(unary)
    chosen = []
    for r in (2, 3):
        idx = [i for i, (_, v) in enumerate(unary) if v == r]
        chosen = [idx[j] for j in basis(unary[i][0] >> 1 for i in idx)][:5]
        if len(chosen) == 5:
            break
    if len(chosen) < 5:
        idx = list(basis(a >> 1 for a, _ in unary))
        assert len(idx) <= 8
        ans = 0
        for x in range(1 << len(idx)):
            eq = [unary[i][0] ^ (x >> j & 1) for j, i in enumerate(idx)]
            _, f = space(k, eq)
            assert all(sub(a, f) < 2 for a, _ in unary)
            ans += gauss(k, lin, pairs, eq)*math.prod(r for a, r in unary if not sub(a, f))
        return ans*mul, 1
    if 900*k <= 443*m:
        S['weighted enumeration'] += 1
        return mul*sum(qvalue(x, lin, pairs)*math.prod(r for a, r in unary if not val(a, x))
                       for x in range(1 << k)), 1 << k
    block = [unary[i][0] for i in chosen]
    block.append(add(block))
    left = [v for i, v in enumerate(unary) if i not in chosen] + [(block[-1] ^ 1, r)]
    ans = cost = 0
    for j, coef in enumerate(catco(r)):
        eq = [] if j < 2 else [a ^ (j-2) for a in block[:5]]
        d, f = space(k, eq)
        assert d == k-(5 if j >= 2 else 0)
        prod = pairs + (list(it.combinations(block, 2)) if j == 1 else [])
        a, ca = terminal(d, sub(lin, f), [(sub(u, f), sub(v, f)) for u, v in prod],
                         [(sub(u, f), v) for u, v in left])
        ans += a*coef
        cost += ca
    S['five independent'] += 1
    checkbound(cost, 100*k+443*m, 1000)
    return div(ans, r)*mul, cost


def reciprocal(k, lin, pairs, binary, unary, how=None):
    b, u = len(binary), len(unary)
    rows = [a for p in binary for a in p] + unary
    m = b+u
    f = len(pairs)
    d = len(rows)
    t = rank(a >> 1 for a in rows)
    if how is None:
        how = 'direct' if k <= m+f else ('image' if t <= m+f else 'back')
    S[how] += 1
    if how == 'direct':
        ans, cost = weighted(k, [], lin, pairs, binary, [(a, 2) for a in unary])
    else:
        y = [e(k+i) for i in range(d)]
        if how == 'back':
            power, eq, l, prod = push(k, d, lin, pairs + list(zip(rows, y)))
            power -= m
            bi = [(e(i+1), e(i)) for i in range(0, 2*b, 2)]
            un = [(e(i), 3) for i in range(2*b, d)]
        else:
            power, eq, l, prod = push(k, d, lin, pairs, [a ^ w for a, w in zip(rows, y)])
            bi = [(e(i), e(i+1)) for i in range(0, 2*b, 2)]
            un = [(e(i), 2) for i in range(2*b, d)]
        flat = space(d, eq)
        if flat:
            assert flat[0] <= (t if how == 'image' else min(d, d-t+2*f))
        ans, cost = weighted(d, eq, l, prod, bi, un)
        ans = div(ans << max(0, power), 1 << max(0, -power))
    return ans, cost


def dual(n, triples, out):
    s = len(triples)
    cols = [a for row in triples for a in row]
    dim = rank(a >> 1 for a in cols)
    eq = [(out >> (i+1) & 1) ^ add(e(j) for j, a in enumerate(cols) if a & e(i))
          for i in range(n)]
    lin = (out & 1) ^ add(e(i) for i, a in enumerate(cols) if a & 1)
    def walk(nvar, eq, l, tri, prod):
        flat = space(nvar, eq)
        if flat is None:
            return 0, 0
        k, f = flat
        l = sub(l, f)
        prod = [(sub(a, f), sub(b, f)) for a, b in prod]
        fixed = len(prod)
        todo, zero, forced = [], 0, []
        for row in tri:
            h, a, b = (sub(v, f) for v in row)
            if h == 0:
                forced.extend(v for v in (a, b) if v)
                zero += 1
            elif h == 1:
                prod.append((a, b))
            else:
                todo.append((h, a, b))
        bound = 766*k + 290*(fixed+len(tri)) + 465*len(tri)
        if forced:
            ans, cost = walk(k, forced, l, todo, prod)
        else:
            j = next((i for i, row in enumerate(todo)
                      if rank(v >> 1 for v in row) == 3), None)
            if j is not None:
                h, a, b = todo.pop(j)
                x, cx = walk(k, [h, a, b], l, todo, prod)
                y, cy = walk(k, [h ^ 1], l, todo, prod+[(a, b)])
                ans, cost = 2*x+y, cx+cy
                S['rank3 dual'] += 1
            else:
                lin_here = l
                binary, unary = [], []
                for h, a, b in todo:
                    c = next((v for v in (a, b) if v not in (0, 1, h, h ^ 1)), 0)
                    if any(v not in (0, h, c, h ^ c) for v in (a, b)):
                        forced.append(h ^ 1)
                        break
                    if c:
                        binary.append((h, c))
                    else:
                        unary.append(h)
                    # On support h*c=c. At h=1,c=0 or c=1, interpolate a*b.
                    ones = int(a in (h, h ^ c) and b in (h, h ^ c))
                    if ones:
                        l ^= h
                    if c and (ones ^ int(a in (h, c) and b in (h, c))):
                        l ^= c
                if forced:
                    ans, cost = walk(k, forced, lin_here, todo, prod)
                else:
                    ans, cost = reciprocal(k, l, prod, binary, unary)
        checkbound(cost, bound)
        return ans << zero, cost
    value, cost = walk(3*s, eq, lin, [tuple(e(3*i+j) for j in range(3)) for i in range(s)], [])
    checkbound(cost, 3053*s-766*dim)
    return div(value << n, 1 << (2*s)), cost


def cyclic(n, triples):
    """Count arbitrary joint systems z=a*b. No triangularity."""
    u = len(triples)
    d = rank(a >> 1 for row in triples for a in row)
    if 2*d >= 3*u:
        S['cyclic dual'] += 1
        ans, cost = dual(n, triples, 0)
    else:
        S['cyclic primal'] += 1
        def rec(k, eq, tri, cheap=False):
            flat = space(k, eq)
            if not flat:
                return 0, 0
            k, f = flat
            tri = [tuple(sub(v, f) for v in row) for row in tri]
            ranks = [rank(a >> 1 for a in row) for row in tri]
            j = next((i for i, v in enumerate(ranks) if v == 3), None)
            if j is not None:
                z, a, b = tri.pop(j)
                x, cx = rec(k, [a, z], tri)
                y, cy = rec(k, [a ^ 1, b ^ z], tri)
                return x+y, cx+cy
            # Expand local images of size <=4, project affine solutions, keep 3-point sets.
            forced, keep = [], []
            for row in tri:
                ij = list(basis(a >> 1 for a in row))
                base = [row[i] for i in ij]
                bad = []
                for t in range(1 << len(base)):
                    test = [a ^ (t >> i & 1) for i, a in enumerate(base)]
                    _, g = space(k, test)
                    z, a, b = (sub(v, g) for v in row)
                    if z != a*b:
                        bad.append(t)
                if len(bad) == 1 and len(base) == 2:
                    a, b = base
                    keep.append((0, a ^ 1 ^ (bad[0] & 1), b ^ 1 ^ (bad[0] >> 1)))
                elif bad:
                    good = set(range(1 << len(base)))-set(bad)
                    if not good:
                        return 0, 0
                    for mask in range(1, 1 << len(base)):
                        par = {(v & mask).bit_count() % 2 for v in good}
                        if len(par) == 1:
                            forced.append(add(a for i, a in enumerate(base) if mask >> i & 1)
                                          ^ par.pop())
            if forced:
                return rec(k, forced, keep, cheap)
            if not keep:
                return 1 << k, 1
            D = rank(a >> 1 for row in keep for a in row)
            t = len(keep)
            if not cheap and 20*t-10*D <= 7*D:
                # Fourier of [ab=0] is (3,1,1,-1) / 4.
                cols = [v for _, a, b in keep for v in (a, b)]
                eq = [add(e(i) for i, v in enumerate(cols) if v & e(j)) for j in range(k)]
                domain = space(2*t, eq)
                ans = 0
                for w in points(domain):
                    term = (-1)**add((w >> i & 1)*(v & 1) for i, v in enumerate(cols))
                    ans += term*math.prod((3, 1, 1, -1)[w >> (2*i) & 3] for i in range(t))
                S['cyclic reciprocal'] += 1
                return div(ans << k, 1 << (2*t)), 1 << (2*t-D)
            _, a, b = keep.pop()
            x, cx = rec(k, [a], keep, True)
            y, cy = rec(k, [a ^ 1, b], keep, True)
            S['cyclic fibonacci'] += 1
            checkbound(cx+cy, 7*D, 10)
            return x+y, cx+cy
        ans, cost = rec(n, [], triples)
    checkbound(cost, 23*u, 24)
    return ans, cost


# Circuit syntax. Rows are masks on x followed by previous z, low constant.
# The other copy flips the constant if its corresponding delta bit is set.
def evaluate(n, gates, out, x, flips=0):
    for i, (a, b) in enumerate(gates):
        u = val(a, x) ^ (flips >> (2*i) & 1)
        v = val(b, x) ^ (flips >> (2*i+1) & 1)
        x |= u*v << (n+i)
    return val(out, x) ^ (flips >> (2*len(gates)) & 1)


def split(n, gates):
    return [tuple((v & (e(n)-1), v >> (n+1)) for v in pair) for pair in gates]


def single(n, gates, out):
    s = len(gates)
    r = rank((a >> 1) & ((1 << n)-1) for row in gates for a in row)
    ans, cost = dual(n+s, [(e(n+i), a, b) for i, (a, b) in enumerate(gates)], out)
    if 2766*r <= 2287*s:
        flat = space(n, [a & (e(n)-2) for pair in gates for a in pair])
        if any(val(out & (e(n)-2), x) for x in points(flat)):
            assert ans == 0
        else:
            # Pick independent input columns to realize all operand images exactly once.
            cols = [sum(bool(a & e(j)) << i for i, a in enumerate(it.chain(*gates)))
                    for j in range(n)]
            idx = list(basis(cols))
            assert len(idx) == r
            primal = sum((-1)**evaluate(n, gates, out,
                         sum((x >> i & 1) << j for i, j in enumerate(idx)))
                         for x in range(1 << r))
            assert primal << (n-r) == ans
        cost = 1 << r
        S['primal dispatch'] += 1
    checkbound(cost, 2287*s, 2766)
    return ans


def forward(n, gates, flips, stop, visit, allowed=()):
    """Pin one affine form per prefix gate. Store values in original x coordinates."""
    def walk(i, f, d, eq):
        if not space(n, eq):
            return
        if i == stop:
            visit(f, d, eq)
            return
        a, b = gates[i]
        alpha = ((a >> (n+1) & d).bit_count() & 1) ^ (flips >> (2*i) & 1)
        beta = ((b >> (n+1) & d).bit_count() & 1) ^ (flips >> (2*i+1) & 1)
        a, b = sub(a, f), sub(b, f)
        if alpha | beta:
            probe = beta*a ^ alpha*b ^ alpha*beta
            wire = a if alpha else b
            for t in (0, 1):
                walk(i+1, f+[wire*t], d | t << i, eq+[probe ^ t])
        else:
            for t in (0, 1):
                walk(i+1, f+[b*t], d, eq+[a ^ t])
    walk(0, [1]+[e(j) for j in range(n)], 0, list(allowed))


def baseline(n, gates, flips, out):
    ans = cost = 0
    def leaf(f, d, eq):
        nonlocal ans, cost
        cost += 1
        ans += (-1)**(val((out >> n) & ~1, d) ^ (flips >> (2*len(gates)) & 1)) << space(n, eq)[0]
    forward(n, gates, flips, len(gates), leaf)
    assert cost <= 1 << len(gates)
    return ans


def dsolve(n, gates, flips, out, cond=(), record=False):
    """All valid difference strings consistent with affine conditions on d."""
    s = len(gates)
    ans = cost = mass = survivors = 0
    nodes = [0]*(s+1)
    def walk(i, d, eq, left, deq):
        nonlocal ans, cost, mass, survivors
        if cond and space(s, list(cond)+deq) is None:
            return
        nodes[i] += 1
        if i == s:
            mass += 1 << len(left)
            survivors += 1
            flat = space(n+s, eq)
            if flat:
                k, f = flat
                v, c = cyclic(k, [tuple(sub(a, f) for a in row) for row in left])
                cost += c
                ans += (-1)**(val((out >> n) & ~1, d) ^ (flips >> (2*s) & 1))*v
            return
        a, b = gates[i]
        h = flips >> (2*i)
        u = (h ^ ((a >> (n+1)) & d).bit_count()) & 1
        v = ((h >> 1) ^ ((b >> (n+1)) & d).bit_count()) & 1
        z = e(n+i)
        if u | v:
            w = a if u else b
            for bit in (0, 1):
                extra = [v*a ^ u*b ^ u*v ^ bit, z ^ bit*w]
                walk(i+1, d | (bit << i), eq+extra, left, deq+[e(i) ^ bit])
        else:
            walk(i+1, d, eq, left+[(z, a, b)], deq+[e(i)])
    walk(0, 0, [], [], [])
    if not cond:
        assert mass == 1 << s
    assert cost**24 <= mass**23 * survivors
    if record:
        return ans, cost, nodes
    return ans


def check_core():
    for j in range(240):
        k = R.randrange(1, 8)
        def rand():
            return R.getrandbits(k+1)
        pairs = [(rand(), rand()) for _ in range(R.randrange(5))]
        lin = rand()
        bi = [(rand(), rand()) for _ in range(R.randrange(6))]
        un = [rand() for _ in range(R.randrange(8))]
        direct = sum(qvalue(x, lin, pairs)*math.prod(1 if val(a, x) else 2-2*val(b, x)
                     for a, b in bi)*math.prod(2-val(a, x) for a in un) for x in range(1 << k))
        for how in ('image', 'back', 'direct'):
            assert reciprocal(k, lin, pairs, bi, un, how)[0] == direct
        tri = [(rand(), rand(), rand()) for _ in range(R.randrange(1, 8))]
        brute = sum(all(val(z, x) == val(a, x)*val(b, x) for z, a, b in tri) for x in range(1 << k))
        assert cyclic(k, tri)[0] == dual(k, tri, 0)[0] == brute
    for i in range(8):
        k = 7+i % 4
        u = [(e(j), 2+i%2) for j in range(k)] + [(R.getrandbits(k+1), 2+i%2) for _ in range(i)]
        prod = [(e(j-1), e(j)) for j in range(1, k)]
        assert terminal(k, 1, prod, u)[0] == sum(qvalue(x, 1, prod)*math.prod(
            r for a, r in u if not val(a, x)) for x in range(1 << k))
    print('core', S, flush=True)


def patterns(m, cap):
    for i in range(min(m, cap)+1):
        for pos in it.combinations(range(m), i):
            yield sum(1 << j for j in pos)


def transpose(rows, n):
    return [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(n)]


def masks(rows, base, w, tau):
    """Enumerate exactly the p with fewer than tau simultaneous zeros."""
    m = len(rows)
    cols = transpose(rows, m)
    def t(p):
        return base ^ add(rows[v.bit_length()-1] for v in bits(p))
    idx = list(basis(cols))
    r = len(idx)
    assert 1 <= w <= r and 1 <= tau <= w
    tally = 0
    for rare in patterns(r, w-1):
        flat = space(m, [cols[j] << 1 ^ ((base >> j ^ rare >> i ^ 1) & 1)
                         for i, j in enumerate(idx)])
        assert flat and flat[0] == m-r
        for p in points(flat):
            tally += 1
            if m-t(p).bit_count() < w and m-(p | t(p)).bit_count() < tau:
                yield p
    assert tally == sum(math.comb(r, j) for j in range(w)) << (m-r)
    tally = 0
    for rare in patterns(w, tau-1):
        for free in range(1 << (m-w)):
            tally += 1
            p, flags, used, z = 0, base, 0, 0
            for i in reversed(range(m)):
                if not (flags >> i & 1) and z < w:
                    v = 1 ^ (rare >> z & 1)
                    z += 1
                else:
                    if used >= m-w:
                        break
                    v = free >> used & 1
                    used += 1
                if v:
                    p ^= 1 << i
                    flags ^= rows[i]
            else:
                assert z == w and used == m-w and flags == t(p)
                if m-(p | flags).bit_count() < tau:
                    yield p
    assert tally == sum(math.comb(w, j) for j in range(tau)) << (m-w)


def char_guess(forms, mask=0, fixed=0):
    for high in range(1 << (len(forms)-fixed)):
        bits0 = (high << fixed) | mask
        for w in range(1 << len(forms)):
            yield bits0, add(v for i, v in enumerate(forms) if w >> i & 1) ^ (
                (w & bits0).bit_count() & 1)


def two_guess(forms, shift=0, fixed=0):
    for b0, c0 in char_guess(forms):
        for b1, c1 in char_guess(forms, (b0 ^ shift) & ((1 << fixed)-1), fixed):
            yield b0, b1, c0, c1


def coordinates(rows):
    d = rank(rows)
    # Dictionary used for small stress cases. Elimination suffices in the algorithm.
    idx = list(basis(rows))
    return [rows[i] for i in idx], {add(rows[j] for i, j in enumerate(idx) if w >> i & 1): w
                                    for w in range(1 << d)}


def linear(n, gates, flips, o0, o1, cut=None, force=None, tau=None):
    """Trace-linear case. Gates have raw A. If delta A=0 the gate is identical and raw."""
    s = len(gates)
    if not s:
        return gauss(n, o0 ^ o1, [])
    cut = s-(7*s//8) if cut is None else cut
    m = s-cut
    raw = e(n)-1
    for i, (a, b) in enumerate(gates):
        assert a <= raw
        if not (flips >> (2*i) & 1):
            assert b <= raw and not (flips >> (2*i+1) & 1)
    low = e(n+cut)-1
    rows = [b >> (n+cut+1) for a, b in gates[cut:]]
    r = rank(rows)
    kind = force or ('rank' if 5*r <= s else 'split')
    base = (o0 ^ o1) >> (n+cut+1)
    tau = tau or max(1, (s+79)//80)
    w = min(r, max(tau, (s+15)//16))
    total = hi = lo = costhi = costlo = 0
    if kind == 'split':
        choices = list(masks(rows, base, w, tau))
        true = {p for p in range(1 << m) if
                m-(p | (base ^ add(rows[i] for i in range(m) if p >> i & 1))).bit_count() < tau}
        assert len(choices) == len(true) and set(choices) == true
        S['p tested'] += 1
        def reverse(i, l, u, eq, skipped):
            nonlocal costhi, hi
            if skipped + i+1-cut < tau:
                return
            if i < cut:
                costhi += 1
                def count(f, d, test):
                    nonlocal hi
                    hi += gauss(n, sub(l ^ u, f) ^ (((u >> (n+1)) & d).bit_count() & 1), [], test)
                forward(n, gates, flips, cut, count, eq)
                return
            bit = e(n+i)
            a, b = gates[i]
            alpha, beta = flips >> (2*i) & 1, flips >> (2*i+1) & 1
            h, j = int(bool(l & bit)), int(bool(u & bit))
            l &= bit-1
            u &= bit-1
            if (not (h | j)) or (h == j and not alpha):
                reverse(i-1, l, u, eq, skipped+1)
            else:
                for v in (0, 1):
                    reverse(i-1, l ^ h*v*b, u ^ j*(v ^ alpha)*(b ^ beta), eq+[a ^ v], skipped)
        reverse(s-1, o0, o1, [], 0)
        assert costhi <= 1 << (m-tau)
        S['reverse high leaves'] += costhi

    def prefix(f, d, eq):
        nonlocal total, costlo, lo
        start = sub((o0 ^ o1) & low, f) ^ (((o1 >> (n+1)) & d).bit_count() & 1)
        suffix = []
        for i in range(cut, s):
            a, b = gates[i]
            u = flips >> (2*i) & 1
            v = ((flips >> (2*i+1)) ^ ((b >> (n+1)) & d).bit_count()) & 1
            suffix.append((a, sub(b & low, f), u, v))
        if kind == 'rank':
            basis_rows, table = coordinates(rows)
            for z0, z1, c0, c1 in two_guess([v << 1 for v in basis_rows]):
                h0, h1 = c0 ^ (o0 >> (n+cut) & ~1), c1 ^ (o1 >> (n+cut) & ~1)
                prod = []
                for i, (a, b, u, v) in enumerate(suffix):
                    if h0 & e(i):
                        prod.append((a, b ^ val(table[rows[i]] << 1, z0)))
                    if h1 & e(i):
                        prod.append((a ^ u, b ^ v ^ val(table[rows[i]] << 1, z1)))
                total += gauss(n, start ^ ((h0 ^ h1) & 1), prod, eq)
                costlo += 1
        else:
            for p in choices:
                costlo += 1
                sign, tests = start, list(eq)
                t = base
                h = [(o1 >> (n+cut+1+i)) & 1 for i in range(m)]
                for i in reversed(range(m)):
                    a, b, alpha, beta = suffix[i]
                    u, v = t >> i & 1, p >> i & 1
                    if alpha:
                        tests.append(v ^ h[i] ^ a*u)
                        y = h[i]*v if u else v*(a ^ 1)
                    else:
                        tests.append(v ^ u*a)
                        y = 0
                    sign ^= v*b ^ beta*y
                    t ^= v*rows[i]
                    for bit in bits(rows[i]):
                        h[bit.bit_length()-1] ^= y
                lo += gauss(n, sign, [], tests)
    forward(n, gates, flips, cut, prefix)
    if kind == 'rank':
        assert costlo <= 1 << (cut+4*r)
        S['rank guesses'] += costlo
        return div(total, 1 << (2*r))
    assert costlo <= len(choices) << cut
    S['p sums'] += costlo
    return lo+hi


def pairing(n, gates, flips, out, mode='auto'):
    s = len(gates)
    parts = split(n, gates)
    H = []
    for (_, a), (_, b) in parts:
        if rank(H+[a, b]) == len(H)+2:
            H.extend((a, b))
    g = len(H)//2
    if (mode == 'auto' and 2048*g >= s) or mode == 'high':
        ans, cost, nodes = dsolve(n, gates, flips, out, record=True)
        checkbound(cost, 256*s-g, 256)
        return ans
    _, lookup = coordinates(H)
    oriented = []
    for i, ((a, A), (b, B)) in enumerate(parts):
        u, v = flips >> (2*i) & 1, flips >> (2*i+1) & 1
        if A in lookup:
            oriented.append((a, A, u, b, B, v))
        elif B in lookup:
            oriented.append((b, B, v, a, A, u))
        else:
            assert A ^ B in lookup
            oriented.append((a ^ b ^ 1, A ^ B, u ^ v, b, B, v))
            S['shear'] += 1
    answer = 0
    visits = [0]*(s+1)
    for shift in range(1 << len(H)):
        labels = [u ^ val(lookup[A] << 1, shift) for a, A, u, b, B, v in oriented]
        combo = H+[row[4] for row, bit in zip(oriented, labels) if not bit]
        big, dic = coordinates(combo)
        j = len(big)-len(H)
        if (mode == 'auto' and 512*j >= s) or (mode == 'middle' and j):
            cond = [(a << 1) ^ ((shift >> i) & 1) for i, a in enumerate(H)]
            ans, _, nodes = dsolve(n, gates, flips, out, cond, True)
            visits = [a+b for a, b in zip(visits, nodes)]
            answer += ans
            S['conditional d'] += 1
            continue
        vtotal = 0
        h = len(big)
        for z, zz, c, cc in two_guess([v << (n+1) for v in big], shift, len(H)):
            assert (z ^ zz) & ((1 << len(H))-1) == shift
            new, mask = [], 0
            for i, (a, A, u, b, B, v) in enumerate(oriented):
                w = z ^ zz
                a ^= val(dic[A] << 1, z)
                al = u ^ val(dic[A] << 1, w)
                assert al == labels[i]
                if al:
                    b ^= B << (n+1)
                else:
                    b ^= val(dic[B] << 1, z)
                    v ^= val(dic[B] << 1, w)
                    if v:
                        a, b = b, a
                        al, v = 1, 0
                mask |= (al+2*v) << (2*i)
                new.append((a, b))
            vtotal += linear(n, new, mask, out ^ c, out ^ cc ^ (flips >> (2*s) & 1))
        answer += div(vtotal, 1 << (2*h))
        S['substituted H'] += 1
    if mode == 'auto':
        assert max(visits) ** 2048 <= 1 << (2048*s-s//4)
    return answer


def brute(n, gates, flips, o, p):
    return sum((-1)**(evaluate(n, gates, o, x) ^ evaluate(n, gates, p, x, flips))
               for x in range(1 << n))


def linear_tests():
    for j in range(480):
        n = R.randint(2, 7)
        s = R.randint(3, 10)
        gates, flips = [], 0
        for i in range(s):
            a = R.getrandbits(n+1)
            if R.randrange(5):
                b = R.getrandbits(n+i+1)
                flips |= R.choice([1, 3]) << (2*i)
            else:
                b = R.getrandbits(n+1)
            gates.append((a, b))
        out, other = R.getrandbits(n+s+1), R.getrandbits(n+s+1)
        true = brute(n, gates, flips, out, other)
        cut = R.randrange(s-1)
        r = rank(b >> (n+cut+1) for a, b in gates[cut:])
        if r:
            got = linear(n, gates, flips, out, other, cut, 'split', min(r, 1+j%3))
            assert got == true, (j, got, true, gates, flips, out, other)
        if r <= 2 and cut <= 4:
            assert linear(n, gates, flips, out, other, cut, 'rank') == true
    print('linear', S, flush=True)


def circuits():
    counts = Counter()
    def test(n, gates, out, flips, special=None):
        s = len(gates)
        total = sum((-1)**evaluate(n, gates, out, x) for x in range(1 << n))
        paired = brute(n, gates, flips, out, out)
        assert single(n, gates, out) == total
        assert baseline(n, gates, flips, out) == paired
        assert pairing(n, gates, flips, out) == paired, (n, gates, flips, out)
        if special:
            assert pairing(n, gates, flips, out, special) == paired
        counts[s] += 1

    for a, b, o, f in it.product(range(8), range(8), range(16), range(4)):
        test(2, [(a, b)], o, f)
    print('complete one-gate', counts, flush=True)
    for j in range(64):
        n, s = 3, 4
        gates = [(R.getrandbits(n+1), R.getrandbits(n+1)) for _ in range(s)]
        if j % 2:
            gates[-1] = (e(n) ^ R.getrandbits(n+1), e(n+1) ^ R.getrandbits(n+1))
        else:
            gates[-1] = (R.getrandbits(n+1), e(n) ^ R.getrandbits(n+1))
        test(n, gates, R.getrandbits(n+s+1), R.getrandbits(2*s+1),
             'low' if j % 3 else 'middle')
    for n, s, howmany in [(3, 3, 400), (5, 5, 520), (6, 7, 460), (8, 8, 400),
                          (8, 9, 240), (10, 10, 120), (10, 12, 36), (11, 13, 12)]:
        for j in range(howmany):
            gates = []
            for i in range(s):
                a = R.getrandbits(n+i+1)
                b = R.getrandbits(n+i+1)
                if j % 6 == 0:
                    a = R.getrandbits(n+1)
                    b = R.getrandbits(n+1) ^ (e(n+i-1) if i else 0)
                if j % 6 == 1 and i:
                    a |= e(n+i-1)
                    b |= e(n+i-1)
                if j % 6 == 2 and i:
                    a = R.getrandbits(n+1) ^ (e(n+i)-e(n))
                    b = e(n+i-1) ^ R.getrandbits(n+1)
                if j % 6 == 3:
                    depth = i*3//s
                    limit = n+(depth*s+2)//3
                    a, b = R.getrandbits(limit+1), R.getrandbits(limit+1)
                gates.append((a, b))
            out = R.getrandbits(n+s+1) | e(n+s-1)
            if j % 4:
                flips = R.getrandbits(2*s+1)
            else:
                delta = R.randrange(1, 1 << n)
                flips = sum(val(a & ~1, delta) << i
                            for i, a in enumerate(list(it.chain(*gates))+[out]))
                assert all(evaluate(n, gates, out, x, flips) == evaluate(n, gates, out, x ^ delta)
                           for x in range(1 << n))
            test(n, gates, out, flips)
        print('circuits through', s, sum(counts.values()), flush=True)
    print('circuits', counts, S, flush=True)


def inequalities():
    den = 10**7
    a, x, fib, rt = 6935155, 7668414, 6155723, 7071068
    for p, num in [(1056, a), (766, x), (1400, fib), (1000, rt)]:
        assert (num-1)**2000 << p < den**2000 <= num**2000 << p
    assert (a*(den+a))**2000 < den**4000 << 465
    assert (x*(den*den+x*a))**2000 < den**6000 << 465
    assert (2*den+2*rt)**1000 < den**1000 << (4*443)
    assert 443*944*2000 < 465*900*2000  # .443*(1-a)/.9 < b
    assert fib*(den+fib) < den**2
    assert 2287*762 < 643*2766
    assert (2*3053-3*766)*24 < 23*4000
    assert 7**16 << 3 < 8**16
    assert (3**4 << 1) < 4**4
    assert 16**160 < ((5**5*11**11)**10 << 144)
    assert 5**20 < (4**16 << 15)
    assert 4*3*80 < 1024
    for r in [2, 3]:
        A, B, C, D = catco(r)
        for y in range(32):
            w = y.bit_count()
            h = w+w%2
            assert r**(5-w)*r == (A+B*(-1)**math.comb(h, 2)+C*(h == 0)+D*(h == 6))*r**(w%2)
    for s in range(1, 4097):
        g, h, j = (s+2047)//2048, 2*((s-1)//2048), (s+511)//512
        assert 2048*g >= s and 1024*h < s and 512*j >= s
        cut, w, tau, r = s-7*s//8, (s+15)//16, (s+79)//80, s//5+1
        assert w <= r and tau <= w and 16*(w-1) < s and 5*(tau-1) < w
        assert 80*cut >= s and 80*(cut+4*(s//5)) <= 79*s+80
        assert 4*(h+(s-1)//512)*1024 < 12*s
    print('power checks passed', flush=True)


def obstructions():
    # Local rank and support table for the branch-hard identity.
    hist = Counter()
    for a, b in it.product(range(2), repeat=2):
        l = 1 ^ a
        if l or b == 0:
            hist[l] += (-1)**(a*b) << (1-l)
    assert hist == {0: 2, 1: 2}
    for m in range(1, 8):
        n = 2*m
        tri = []
        out = 0
        for j in range(m):
            x, y = e(2*j), e(2*j+1)
            z, w = e(n+2*j), e(n+2*j+1)
            tri.extend([(z, x, y), (w, z, x)])
            out |= z | w
        value, cost = dual(n+2*m, tri, out)
        assert value == 1 << n and cost == 1 << m
    # Two bases for the same bilinear form, no identical operand pairs.
    for m in range(3, 7):
        for x in range(1 << m):
            for y in range(1 << m):
                # upper bidiagonal U, inverse transpose is prefix sum
                a, b = x ^ (x >> 1), 0
                for j in range(m):
                    b |= ((y & ((2 << j)-1)).bit_count() % 2) << j
                assert ((x & y).bit_count() ^ (a & b).bit_count()) & 1 == 0
    # g1=t*x1 and gi=g_{i-1}*xi. Its difference has exact degree i.
    for i in range(1, 12):
        gates = [(0, e(0))]+[(e(i+j-1), e(j)) for j in range(1, i)]
        out = e(2*i-1)
        for x in range(1 << i):
            assert evaluate(i, gates, out, x, 1) == (x+1 == 1 << i)
    for y in range(1 << 6):
        for d in range(1 << 6):
            a = [y >> i & 1 for i in range(6)]
            b = [(y ^ d) >> i & 1 for i in range(6)]
            for i in range(0, 6, 2):
                x, z, u, v = a[i], a[i+1], b[i], b[i+1]
                assert x*z ^ u*v == x*(z ^ v) ^ z*(x ^ u) ^ (x ^ u)*(z ^ v)
    # Gate gadget, false-literal score and selector inequality.
    for a, b, c, z in it.product(range(2), repeat=4):
        penalty = a*b-2*a*z-2*b*z+3*z+z*c
        assert penalty >= a*b*c and (z != a*b or penalty == a*b*c)
        assert 2*penalty == -a-b+c+3*z-(a ^ b)+2*(a ^ z)+2*(b ^ z)-(z ^ c)
    # Require two distinct copies of f=xy, and a clause (u or !v or !v).
    for x, y, u, v, choose in it.product(range(2), repeat=5):
        bad = (u != x*y)+(v != x*y)+(not (u if choose else 1-v))
        assert bad >= (choose != x*y)
    # Black-box gap. Keep any transcript of fewer than half the entries.
    for mask in range(1 << 12):
        if mask.bit_count() < 6:
            completion = mask ^ 4095
            assert mask & completion == 0 and completion.bit_count() >= 6
    print('dual mass, nonlinear differences, penalty and certificate obstructions passed')


def f4rank(rows):
    # Coefficients on a row are two bitsets for the basis 1,w, with w^2=w+1.
    piv = {}
    for a, b in rows:
        while a | b:
            p = (a | b) & -(a | b)
            if b & p:
                a, b = (b, a ^ b) if a & p else (a ^ b, a)
            if p not in piv:
                piv[p] = (a, b)
                break
            u, v = piv[p]
            a ^= u
            b ^= v
    return len(piv)


def directions():
    for d in [1, 3, 5, 7, 9]:
        rows = []
        for mask in range(1 << d):
            if 2*mask.bit_count() >= d:
                continue
            u = v = mono = 0
            for x in range(1 << d):
                if x & mask == mask:
                    mono |= 1 << x
                    if x.bit_count() % 3 != 1:
                        u |= 1 << x
                    if x.bit_count() % 3 != 0:
                        v |= 1 << x
            rows.extend([(mono, 0), (u, v)])
        assert f4rank(rows) == 1 << d
    tests = 0
    for h in range(5, 13):
        for j in range(400):
            a, b, c, d = (R.getrandbits(h) for _ in range(4))
            if (a ^ b).bit_count() < 3 or (c ^ d).bit_count() < 3:
                continue
            I = (a ^ c) & ~(a ^ b) & ~(c ^ d)
            if not I:
                continue
            def wt(v, t):
                return (v ^ t).bit_count() % 3
            z = next(x for x in range(1 << h) if not x & I and wt(a, x) != wt(b, x)
                     and wt(c, x) != wt(d, x))
            # Choose the information coordinates so a has zeros and c ones on I.
            for y in range(1 << I.bit_count()):
                t = z ^ (a & I) ^ sum(p for k, p in enumerate(bits(I)) if y >> k & 1)
                tail = R.randrange(3)
                def recover(j, k):
                    diff = (wt(k, z)-wt(j, z)) % 3
                    hits = ((wt(j, t)+tail) % 3 == 0, (wt(k, t)+tail) % 3 == 0)
                    return next(v for v in range(3) if ((v == 0), ((v+diff) % 3 == 0)) == hits)
                assert (recover(a, b)-recover(c, d)-wt(a & ~I, z)+wt(c & ~I, z)
                        + I.bit_count()-2*y.bit_count()) % 3 == 0
                tests += 1
    for m in range(1, 8):
        leaves = Counter()
        for x in range(1 << (2*m)):
            label = tuple((x >> (2*j) & 3) for j in range(m))
            key = tuple(v if v in (0, 3) else 1 for v in label)
            assert sum({0: 0, 1: 1, 3: 2}[u] for u in key) == x.bit_count()
            leaves[key] += 1
        assert len(leaves) == 3**m and all(v == 1 << k.count(1) for k, v in leaves.items())
    print('adaptive recovery values', tests)



def extras():
    for j in [1, 2, 5]:
        s, r = 2766*j, 2287*j
        assert 2287*s == 2766*r
        assert rank(e(i % r) for i in range(s)) == r
    # Individual contribution masses of repeated output products.
    for m in (2, 4, 6, 8):
        total = 0
        terms = 0
        for w in range(1 << (2*m)):
            a, b = w >> m, w & ((1 << m)-1)
            if not (a.bit_count() % 2 or b.bit_count() % 2):
                total += (-1)**(a & b).bit_count()
                terms += 1
        assert terms == 1 << (2*m-2) and total == 1 << m
    # The greedy share test on the fan-out-one family. Track truth-table spans.
    for s in range(2, 7):
        n = 2*s
        raw = [sum(1 << x for x in range(1 << n) if x >> i & 1) for i in range(n)]
        wires = [*raw, (1 << (1 << n))-1]
        z, zz = raw[0] & raw[1], (raw[0] ^ wires[-1]) & raw[1]
        wires.append(z)
        assert rank(wires+[zz]) == rank(wires)
        wires.append(zz)
        for i in range(1, s):
            z = (z ^ raw[2*i]) & raw[2*i+1]
            zz = (zz ^ raw[2*i]) & raw[2*i+1]
            wires.append(z)
            assert rank(wires+[zz]) > rank(wires)
            wires.append(zz)
    # Deep xor of identical traces, opposite branches, and dense changes.
    for s in range(2, 13):
        n = s
        gates = [(e(i) ^ (e(n+i-1) if i else 0), e((i+1) % n)) for i in range(s)]
        out = e(n+s-1)
        for shift in (0, 1, (1 << (2*s))-1):
            true = brute(n, gates, shift, out, out)
            assert pairing(n, gates, shift, out) == true
        # Every subset of a path's active delta rows has a triangular index set.
        raw = [(R.getrandbits(i), R.getrandbits(i)) for i in range(s)]
        h = R.getrandbits(2*s)
        g = []
        for a, b in raw:
            if rank(g+[a, b]) == len(g)+2:
                g.extend((a, b))
        moment = mass = 0
        for d in range(1 << s):
            skip = sum((not (((a & d).bit_count() ^ (h >> (2*i))) & 1)
                        and not (((b & d).bit_count() ^ (h >> (2*i+1))) & 1)) << i
                       for i, (a, b) in enumerate(raw))
            moment += 1 << (s-skip.bit_count())
            if not (skip & d):
                mass += 1 << skip.bit_count()
        assert mass == 1 << s and moment*8**(len(g)//2) <= 7**(len(g)//2) << (2*s)
    # All triangular four-gate suffix matrices, output-mask differences, skip thresholds.
    streams = 0
    for p in range(64):
        rows = [0, p & 1, p >> 1 & 3, p >> 3]
        r = rank(rows)
        for o in range(16):
            for w in range(1, r+1):
                for cap in range(1, w+1):
                    expected = [v for v in range(16) if 4-(v | (o ^ add(
                        rows[i] for i in range(4) if v >> i & 1))).bit_count() < cap]
                    assert sorted(masks(rows, o, w, cap)) == expected
                    streams += 1
    print('additional streams checked', streams, flush=True)


def depth_two(n, gates, flips, out, first):
    # Both operand differences of the second layer are affine.
    diff = [0]*(n+1)
    for i, (a, b) in enumerate(gates[:first]):
        u, v = flips >> (2*i) & 1, flips >> (2*i+1) & 1
        diff.append(a*v ^ b*u ^ u*v)
    forms = [sub(a, diff) ^ (flips >> j & 1) for j, a in
             enumerate(it.chain(*gates[first:]), 2*first)]
    idx = list(basis(a >> 1 for a in forms))
    total = 0
    for t in range(1 << len(idx)):
        eq = [forms[i] ^ (t >> j & 1) for j, i in enumerate(idx)]
        _, f = space(n, eq)
        phase = out & (e(n+first)-1)
        raw = (flips >> (2*len(gates))) ^ sub(phase, diff)
        for i in range(first, len(gates)):
            if out & e(n+i):
                a, b = gates[i]
                u, v = (sub(forms[j], f) for j in [2*(i-first), 2*(i-first)+1])
                assert u < 2 and v < 2
                raw ^= v*a ^ u*b ^ u*v
        pairs = [gates[i] for i in range(first) if raw & e(n+i)]
        total += gauss(n, raw & (e(n)-1), pairs, eq)
    return total


def suffix_expansion(n, gates, flips, out, first):
    q = len(gates)-first
    terms = []
    for flip in [0, flips]:
        choices = []
        for w in range(1 << (2*q)):
            l = out ^ (flip >> (2*len(gates)))
            coef = 1
            for i in reversed(range(first, len(gates))):
                a, b = gates[i]
                u, v = w >> (2*(i-first)) & 1, w >> (2*(i-first)+1) & 1
                if l & e(n+i):
                    coef *= (-1)**(u*v)
                elif u | v:
                    coef = 0
                    break
                else:
                    coef *= 2
                l ^= u*(a ^ (flip >> (2*i) & 1)) ^ v*(b ^ (flip >> (2*i+1) & 1))
            if coef:
                pairs = [(a ^ (flip >> (2*i) & 1), b ^ (flip >> (2*i+1) & 1))
                         for i, (a, b) in enumerate(gates[:first]) if l & e(n+i)]
                choices.append((coef, l & (e(n)-1), pairs))
        terms.append(choices)
    total = sum(a*b*gauss(n, l ^ k, u+v) for (a, l, u), (b, k, v) in it.product(*terms))
    return div(total, 1 << (2*q))


def depth_tests():
    count = 0
    for a, b, u, v, f in it.product(range(4), range(4), range(8), range(8), range(16)):
        gates = [(a, b), (u, v)]
        out = e(2)
        assert single(1, gates, out) == sum((-1)**evaluate(1, gates, out, x) for x in (0, 1))
        pair = brute(1, gates, f, out, out)
        assert pairing(1, gates, f, out) == depth_two(1, gates, f, out, 1) == pair
        count += 1
    print('complete two-gate, last output', count, flush=True)
    for j in range(120):
        n, p = R.randrange(3, 10), R.randrange(1, 6)
        q = 2+j%2
        gates = [(R.getrandbits(n+1), R.getrandbits(n+1)) for _ in range(p)]
        for i in range(q):
            k = n+p+1+(i if j % 4 < 2 and i == q-1 else 0)
            gates.append((R.getrandbits(k), R.getrandbits(k)))
        f, out = R.getrandbits(2*(p+q)+1), R.getrandbits(n+p+q+1)
        pair = brute(n, gates, f, out, out)
        assert suffix_expansion(n, gates, f, out, p) == pair
        if j % 4 >= 2:
            assert depth_two(n, gates, f, out, p) == pair
    print('depth specializations passed')


if __name__ == '__main__':
    inequalities()
    check_core()
    linear_tests()
    circuits()
    obstructions()
    directions()
    extras()
    depth_tests()
    print('PASS', resource.getrusage(resource.RUSAGE_SELF))
