"""Seam 25A. Linear algebra, dual/cyclic kernels and exposure adapted from 24A."""
from fractions import Fraction as F
import warnings
import itertools as it
import math
import os
import random
import resource
import sys
from collections import Counter
from functools import reduce, lru_cache
from operator import xor

if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
    raise RuntimeError("Require assertions, -W error and -B")
assert warnings.filters[0][0] == "error"
assert __debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions
assert len(os.sched_getaffinity(0)) == 1 and os.nice(0) == 10
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1024**3
R = random.Random(250426)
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


@lru_cache(maxsize=4096)
def checkbound(count, exponent, den=20000):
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
    checkbound(cost, 11451*k + 3388*(len(todo)+len(unary)+(0 if forced else 1)))
    return ans*mul, cost


def terminal(k, lin, pairs, unary, mul=1, method=None):
    """Three terms for five weights, including all-equal correction with sign."""
    m = len(unary)
    if method is None:
        method = 'enum' if (8549*k <= 3388*m) else 'cat'
    if method == 'enum':
        S['enumerate weights'] += 1
        return mul*sum(qvalue(x, lin, pairs)*math.prod(r for a, r in unary if not val(a, x))
                       for x in range(1 << k)), 1 << k
    for r in (2, 3):
        ix = [i for i, (_, j) in enumerate(unary) if j == r][:5]
        if len(ix) == 5:
            break
    if len(ix) < 5:
        assert m <= 8
        ans = 0
        for x in range(1 << m):
            eq = [a ^ (x >> i & 1) for i, (a, _) in enumerate(unary)]
            ans += gauss(k, lin, pairs, eq)*math.prod(j for i, (_, j) in enumerate(unary)
                                                       if not (x >> i & 1))
        return ans*mul, 1
    block = [unary[i][0] for i in ix]
    parity = add(block)
    left = [v for i, v in enumerate(unary) if i not in ix]
    ans = cost = 0
    for j, coef in enumerate(((r**3+r)//2, (r-r**3)//2, r**4-1)):
        eq = [b ^ block[0] for b in block[1:]] if j == 2 else []
        flat = space(k, eq)
        if flat is None:
            continue
        d, f = flat
        prod = pairs + (list(it.combinations(block+[parity], 2)) if j == 1 else [])
        bit = block[0] if j == 2 else parity ^ 1
        v, c = terminal(d, sub(lin ^ (block[0] if j == 2 else 0), f),
                        [(sub(a, f), sub(b, f)) for a, b in prod],
                        [(sub(a, f), z) for a, z in left+[(bit, r)]], method='cat')
        ans += coef*v
        cost += c
    S['three terms'] += 1
    assert cost <= 3**(m//4)
    return ans*mul, cost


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
        bound = 8371*k + 3080*(fixed+len(tri)) + 3388*len(tri)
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
    checkbound(cost, 31581*s-8371*dim)
    return div(value << n, 1 << (2*s)), cost


def cyclic(n, triples):
    """Count arbitrary joint systems z=a*b. No triangularity."""
    u = len(triples)
    d = rank(a >> 1 for row in triples for a in row)
    if 250*d >= 399*u:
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
            if not cheap and 8000*t-4000*D <= 2777*D:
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
            checkbound(cx+cy, 2777*D, 4000)
            return x+y, cx+cy
        ans, cost = rec(n, [], triples)
    checkbound(cost, 18221*u, 20000)
    return ans, cost


# Circuit syntax. Rows are masks on x followed by previous z, low constant.
# The other copy flips the constant if its corresponding delta bit is set.
def evaluate(n, gates, out, x, flips=0):
    for i, (a, b) in enumerate(gates):
        u = val(a, x) ^ (flips >> (2*i) & 1)
        v = val(b, x) ^ (flips >> (2*i+1) & 1)
        x |= u*v << (n+i)
    return val(out, x) ^ (flips >> (2*len(gates)) & 1)


def single(n, gates, out):
    s = len(gates)
    r = rank((a >> 1) & ((1 << n)-1) for row in gates for a in row)
    ans, cost = dual(n+s, [(e(n+i), a, b) for i, (a, b) in enumerate(gates)], out)
    if 28371*r <= 23210*s:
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
    checkbound(cost, 23210*s, 28371)
    return ans


def transpose(rows, n):
    return [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(n)]


def signed_brute(n, gates, flips, o, v):
    return sum((-1)**(evaluate(n, gates, o, x) ^ evaluate(n, gates, v, x, flips))
               for x in range(1 << n))


def spanvec(v, rows):
    return add(rows[i.bit_length()-1] for i in bits(v))


def reduce_row(a, rows):
    """Coordinates of a, or None outside span."""
    piv = {}
    for j, v in enumerate(rows):
        c = 1 << j
        while v:
            bit = v & -v
            if bit not in piv:
                piv[bit] = v, c
                break
            w, h = piv[bit]
            v ^= w
            c ^= h
    out = 0
    while a:
        bit = a & -a
        if bit not in piv:
            return None
        w, h = piv[bit]
        a ^= w
        out ^= h
    return out


def gate_step(n, gates, flips, i, tests, dead):
    """Each test stores (trace row, value, was fresh). Lazily expose d."""
    a, b = gates[i]
    u, v = flips >> (2*i) & 1, flips >> (2*i+1) & 1
    rows = [h for h, bit, fresh in tests] + [1 << j for j in dead]
    p, q = a >> (n+1), b >> (n+1)
    if reduce_row(p, rows) is None:
        if reduce_row(q, rows) is not None:
            a, b, u, v = b, a, v, u
        elif reduce_row(p ^ q, rows) is not None:
            a, u = a ^ b ^ 1, u ^ v
            S['shear'] += 1

    def read(form, prev):
        h = form >> (n+1)
        key = [w for w, _, _ in prev]
        vals = sum(z << j for j, (_, z, _) in enumerate(prev))
        w = reduce_row(h, key)
        if w is not None:
            yield (w & vals).bit_count() & 1, prev
        else:
            w = reduce_row(h, key+[1 << j for j in dead])
            if w is None:
                for z in (0, 1):
                    yield z, prev+[(h, z, True)]
            else:
                z = (w & vals).bit_count() & 1
                S['dependent test'] += 1
                yield z, prev+[(h, z, False)]

    for x, mid in read(a, tests):
        if u ^ x:
            yield mid, dead, (a, b, v)
        else:
            for y, new in read(b, mid):
                if v ^ y:
                    yield new, dead, (b, a, u)
                else:
                    yield new, dead+[i], (a, b, None)


EPS, NU, MU = F(4857, 100000), F(1483, 1000), F(1237, 200000)
DEL, SAVE = F(1779, 20000), 1-2*EPS
B0 = F(2777, 4000)
B, Z, T = [F(x, 10**6) for x in (1010702, 940762, 996137)]


def reverse(n, prog, flips, o, w, common, target, penalties, mode=None):
    """Unnormalized double-character sum. Indices in full trace order."""
    m, f = len(prog), len(common)
    assert f == len(penalties)
    raw = e(n)-1
    rows = [v >> (n+1) for _, v in prog]
    live = sum(bool(r) << i for i, r in enumerate(rows))
    l = live.bit_count()
    dead = m-l
    base = (o ^ w) >> (n+1)
    c1 = w >> (n+1)
    init = ((o ^ w) & raw) ^ (flips >> (2*m) & 1)
    cols = transpose(common, m)
    allrows = rows + list(common)
    # First choose information coordinates in live, then complete on the dead.
    I, J = [], []
    C = transpose(allrows, m)
    order = sorted(range(m), key=lambda i: not (live >> i & 1))
    for j in basis(C[i] for i in order):
        i = order[j]
        (I if live >> i & 1 else J).append(i)
    q = len(I)
    assert rank(r & live for r in allrows) == q and q+len(J) == rank(allrows)
    full = [allrows[i] for i in basis(allrows)]
    proj = [allrows[i] & live for i in basis(r & live for r in allrows)]
    a, L = (F(13, 4), F(5871, 10000)) if f else (F(18, 5), F(5522, 10000))
    X = l+(1+B0)*f
    Y = q+len(J)+q*L
    cut = math.ceil((X-Y)/((1+a)*(1-B0))) if 2*q+len(J) <= l+f else 0
    if mode:
        cut = l+1 if mode == 'guess' else 0
    total = tries = 0
    # Guess the sum mask and only the live part of side one. Both characters stay symbolic.
    if cut > 0:
        info = I+J
        tc = transpose(full, m)
        for j in range(min(q+1, cut)):
            for zeros in it.combinations(I, j):
                for rest in range(1 << len(J)):
                    v = sum(1 << i for i in I if i not in zeros)
                    v ^= spanvec(rest, [1 << i for i in J])
                    flat = space(len(info), [(tc[i] << 1) ^ ((base ^ v) >> i & 1) for i in info])
                    assert flat is not None and flat[0] == 0
                    t = base ^ spanvec(next(points(flat)), full)
                    tries += 1
                    if l-(t & live).bit_count() >= cut:
                        continue
                    for k in range(1 << q):
                        tries += 1
                        lam = c1 ^ spanvec(k, proj)
                        eq = [(t ^ base) >> i & 1 ^ (cols[i] << (n+1)) for i in range(m)]
                        rhs = [((c1 >> i) & 1) ^ (cols[i] << (n+f+1)) for i in range(m)]
                        lin = init ^ (target << (n+f+1))
                        prod = [(e(n+i), b) for i, b in enumerate(penalties)]
                        for i, (A, D) in reversed(list(enumerate(prog))):
                            alpha, beta = (flips >> (2*i) & 1), (flips >> (2*i+1) & 1)
                            h = (lam >> i & 1) if rows[i] else rhs[i]
                            p = (t >> i & 1)*A ^ alpha*h
                            prod.extend([(p, D & raw), (beta*h, A ^ alpha)])
                            if rows[i]:
                                assert alpha
                                eq.append(rhs[i] ^ h)
                                for bit in bits(rows[i]):
                                    pos = bit.bit_length()-1
                                    eq[pos] ^= p
                                    rhs[pos] ^= h*(A ^ 1)
                        total += gauss(n+2*f, lin, prod, eq)
    S['mask trials'] += tries
    if cut > l:
        return total

    visits = Counter()
    def visit(i, t, lam, eq, lin, prod, z, rem):
        if z+rem < cut:
            S['pruned'] += 1
            return 0
        flat = space(n+f, eq)
        if flat is None:
            return 0
        visits[i] += 1
        if i < 0:
            return gauss(n+f, lin, prod, eq)
        A, D = prog[i]
        alpha, beta = (flips >> (2*i) & 1), (flips >> (2*i+1) & 1)
        u = t >> i & 1
        p = u*A ^ alpha*lam[i]
        if not rows[i]:
            S['skipped rows'] += 1
            return visit(i-1, t, lam, eq, lin, prod+[(p, D), (beta*lam[i], A ^ alpha)], z, rem)
        assert alpha
        fixed = sub(p, flat[1])
        acc = 0
        for b in ([fixed] if fixed < 2 else (0, 1)):
            v = b*(A ^ 1)
            new = lam[:]
            for bit in bits(rows[i]):
                new[bit.bit_length()-1] ^= v
            acc += visit(i-1, t ^ b*rows[i], new, eq+[p ^ b],
                         lin ^ b*(D & raw) ^ beta*v, prod, z+1-u, rem-1)
        return acc
    for h in range(1 << f):
        lin = init ^ (target << (n+1)) ^ spanvec(h, penalties)
        lam = [(c1 >> i & 1) ^ (cols[i] << (n+1)) for i in range(m)]
        total += visit(m-1, base ^ spanvec(h, common), lam, [], lin, [], 0, l)
    S['both streams'] += bool(tries and visits)
    if mode is None:
        # Constant slack for the ceiling and the failed-pattern loop.
        budget = (1-EPS)*m+NU*f-SAVE*dead
        if not f:
            budget = min(budget, (1-F(2239, 46000))*m)
        assert max(tries, max(visits.values(), default=0)) <= 2**(math.ceil(budget)+3)
    return total


def low(n, tests, rows, dead, out0, out1, last):
    """First eliminate the inactive positions. Only fresh common values survive."""
    fresh = [(h, z) for h, z, f in tests if f]
    key = [h for h, _ in fresh]
    target = sum(z << j for j, (_, z) in enumerate(fresh))
    f = len(key)
    k, mask = n+f, e(n)-1
    common = []
    for row in key:
        common.append(sum(((row >> i) & 1) << (i-sum(j < i for j in dead))
                          for i in range(len(rows)) if i not in dead))
    S['folded'] += f
    S['inactive substituted'] += len(dead)
    S['b avoided'] += len(tests)-f

    def visit(i, old, killed, eq, prog, flags):
        def full(form):
            return (form & mask) ^ spanvec(form >> (n+1), old)

        def raw(form):
            rep = reduce_row(form >> (n+1), key+[1 << j for j in killed])
            assert rep is not None
            return ((form & mask) ^ ((rep & ((1 << f)-1)) << (n+1)) ^
                    spanvec(rep >> f, [old[j] for j in killed]))

        if i < len(rows):
            a, b, v = rows[i]
            x = raw(a)
            if v is None:
                y = raw(b)
                return sum(visit(i+1, old+[bit*y], killed+[i], eq+[x ^ bit], prog, flags)
                           for bit in (0, 1))
            bit = e(k+len(prog))
            rep = reduce_row(b >> (n+1), key+[1 << j for j in killed])
            y = full(b)
            if rep is not None:
                y = raw(b)
                v ^= (rep & target).bit_count() & 1
            return visit(i+1, old+[bit], killed, eq, prog+[(x, y)],
                         flags ^ ((1+2*v) << (2*len(prog))))
        flat = space(k, eq)
        if not flat:
            return 0
        d, forms = flat
        forms.extend(e(d+j) for j in range(len(prog)))
        new = [(sub(a, forms), sub(b, forms)) for a, b in prog]
        a, b = sub(full(out0), forms), sub(full(out1), forms)
        penalties = [sub(e(n+j) ^ spanvec(key[j], old), forms) & (e(d)-1) for j in range(f)]
        total = reverse(d, new, flags ^ (last << (2*len(new))), a, b, common, target, penalties)
        return div(total, 1 << (2*f))

    return visit(0, [], [], [], [], 0)


def high_leaf(n, gates, flips, o0, o1, d, dead):
    tri, eq = [], []
    for i, (a, b) in enumerate(gates):
        u = (flips >> (2*i) ^ ((a >> (n+1)) & d).bit_count()) & 1
        v = (flips >> (2*i+1) ^ ((b >> (n+1)) & d).bit_count()) & 1
        x = d >> i & 1
        z = e(n+i)
        assert (i in dead) == (u == v == 0)
        if u | v:
            eq.extend((v*a ^ u*b ^ u*v ^ x, z ^ x*(a if u else b)))
        else:
            assert not x
            tri.append((z, a, b))
    phase = (o0 ^ o1) ^ (((o1 >> (n+1)) & d).bit_count() & 1) ^ (flips >> (2*len(gates)))
    ans = 0
    for y in ([phase] if phase < 2 else (0, 1)):
        flat = space(n+len(gates), eq+[phase ^ y])
        if not flat:
            continue
        k, forms = flat
        num, _ = cyclic(k, [tuple(sub(v, forms) for v in row) for row in tri])
        ans += (-1)**y*num
        S['cyclic leaves'] += 1
    return ans


def paired(n, gates, flips, o0, o1, audit=False):
    s = len(gates)
    floor = []
    def walk(i, tests, dead, rows):
        fresh = [(h, w) for h, w, b in tests if b]
        f, u = len(fresh), len(dead)
        assert len(tests)-f <= u
        assert rank([h for h, _, _ in tests]+[1 << j for j in dead]) == f+u <= i
        if i < s:
            return sum(walk(i+1, t, z, rows+[r]) for t, z, r in
                       gate_step(n, gates, flips, i, tests, dead))
        known = [h for h, _ in fresh]
        roots = sum(v is not None and reduce_row(b >> (n+1), known+[1 << j for j in dead if j < i])
                    is not None for i, (_, b, v) in enumerate(rows))
        use_low = EPS*(s-u)+SAVE*roots >= (1+NU)*f+DEL*u
        S['low' if use_low else 'high'] += 1
        a = b = None
        if use_low or audit:
            a = low(n, tests, rows, dead, o0, o1, flips >> (2*s))
        if not use_low or audit:
            flat = space(s, [(h << 1) ^ w for h, w in fresh]+[e(j) for j in dead])
            assert flat is not None and flat[0] == s-u-f
            b = sum(high_leaf(n, gates, flips, o0, o1, d, dead) for d in points(flat))
        if audit:
            assert a == b, (gates, flips, o0, o1, tests, dead, a, b)
            floor.append((f, u))
        return a if use_low else b
    ans = walk(0, [], [], [])
    if audit:
        assert sum(1 << (s-f) for f, _ in floor) == 1 << s
        S['per-history audits'] += 1
    return ans


def certificates():
    def upper(num, den, ceil, base=10**9):
        assert (ceil-1)**den << num < base**den <= ceil**den << num
        return F(ceil, base)
    a = upper(11451, 20000, 672427206)
    x = upper(8371, 20000, 748176212)
    assert (a+a*a)**20000 < 1 << 3388
    assert (x*(1+x*a))**20000 < 1 << 3388
    assert 3**8549 < 1 << (4*3388)
    fib = upper(2777, 4000, 618030525)
    assert fib+fib*fib < 1
    assert F(2777, 4000)*(1+2*F(1101, 5000)) <= 1
    assert 1101*399+2798*250 < 18221*250//4
    assert (31581*250-8371*399) < 18221*250
    assert F(23210, 28371) < F(2321, 2837)
    phi = F(161804, 100000)
    assert 1+1/phi < phi and phi**4000 < 1 << 2777
    for a, y, L, eff in [(F(13, 4), F(50220, 100000), F(5871, 10000), EPS),
                          (F(18, 5), F(46630, 100000), F(5522, 10000), F(2239, 46000))]:
        assert (phi/2)**a.numerator < y**a.denominator
        t = a*(1-B0)
        assert y**t.denominator * 2**t.numerator > 1
        assert (1+y)**L.denominator < 1 << L.numerator
        assert (1-L)/(2*(1+a)) >= eff
    assert 1-EPS+B0*F(13, 17) < NU
    assert F(2239, 46000) > F(73, 1500)
    for exp, hi, u in [(MU*(1+NU), F(61, 3972), B), (-DEL+MU*(DEL+EPS), -F(305, 3462), Z),
                       (-SAVE*MU, -F(12, 2149), T)]:
        assert exp < hi and u**hi.denominator > F(2)**hi.numerator
    assert B/2+B*B*(Z+T)/4 < 1 and B*(1+Z)/2 < 1 and Z < T < 1
    assert 1-MU*EPS == F(19993991891, 20000000000) < F(149959339, 150000000)
    assert (1-F(18, 100))*28371 > 23210 and F(18, 100)*5 < 1
    assert 1/(1-EPS*MU) == F(20000000000, 19993991891)
    assert F(43761, 46000) < F(1427, 1500)
    assert 63+96+24+144 < 512 and F(2*5, 6) == F(5, 3)
    assert F(1, 4)*F(3, 4)**3 > F(1, 2)**4
    assert max(F(23210, 28371)+F(3, 30), F(23210, 28371)*F(4, 5)+F(4, 30)) < F(92, 100)
    for l, b, f in it.product(range(8), repeat=3):
        a, L = (F(13, 4), F(5871, 10000)) if f else (F(18, 5), F(5522, 10000))
        ep = EPS if f else F(2239, 46000)
        X = l+(1+B0)*f
        for j, q in it.product(range(b+1), range(l+1)):
            Y = q+j+q*L
            V = l+f-q+q*L
            assert (Y <= V) == (2*q+j <= l+f)
            assert (a*X+min(Y, V))/(1+a) <= (1-ep)*l+ep*b+NU*f
            if Y <= V:
                M = math.ceil((X-Y)/((1+a)*(1-B0)))
                assert M >= 0 and max(Y+a*(1-B0)*M, X-(1-B0)*M) <= (a*X+Y)/(1+a)+2
    print('certificates passed', flush=True)


def core_tests():
    for r in (2, 3):
        for x in range(32):
            forms = [(x >> i & 1, r) for i in range(5)]
            assert terminal(0, 0, [], forms, method='cat')[0] == r**(5-x.bit_count())
    for i in range(320):
        k = R.randrange(1, 8)
        def form():
            return R.getrandbits(k+1)
        l = form()
        pairs = [(form(), form()) for _ in range(i % 5)]
        bi = [(form(), form()) for _ in range(i % 7)]
        un = [form() for _ in range(i % 10)]
        direct = sum(qvalue(x, l, pairs)*math.prod(1 if val(a, x) else 2-2*val(b, x)
                     for a, b in bi)*math.prod(2-val(a, x) for a in un) for x in range(1 << k))
        for how in ('direct', 'image', 'back'):
            assert reciprocal(k, l, pairs, bi, un, how)[0] == direct
        weights = [(form(), R.choice((2, 3))) for _ in range(i % 14)]
        assert terminal(k, l, pairs, weights, method='cat')[0] == terminal(
            k, l, pairs, weights, method='enum')[0]
    for i in range(1200):
        k, m = R.randrange(1, 10), R.randrange(1, 9)
        tri = [(R.getrandbits(k+1), R.getrandbits(k+1), R.getrandbits(k+1)) for _ in range(m)]
        if i % 4 == 0:
            tri = [(0, a, b) for _, a, b in tri]
        if i % 4 == 1:
            tri = [(a ^ b if j % 2 else a, a, b) for j, (_, a, b) in enumerate(tri)]
        if i % 7 == 0:
            tri[-1] = tri[0]
        expected = sum(all(val(z, x) == val(a, x)*val(b, x) for z, a, b in tri)
                       for x in range(1 << k))
        assert cyclic(k, tri)[0] == dual(k, tri, 0)[0] == expected
    print('cyclic and Gaussian checks', S, flush=True)


def check_reverse_moment(s, rows, base, ref, g=0):
    total = 0
    assert sum(ref.values()) == 1 << (s+g)
    for p, mult in ref.items():
        t = base ^ spanvec(p, rows)
        h, u = s-t.bit_count(), s-(t | p).bit_count()
        free = mult.bit_length()-1-g
        assert mult == 1 << (free+g) and 0 <= free <= h and u <= free+g
        b = h-free+u
        total += (1 << h)*100000**b*161804**(s+g-b)
    assert total <= (1 << s)*161804**(s+g)


def raw_tests():
    for i in range(1100):
        n, s = R.randrange(6), R.randrange(8)
        g = 0 if i % 3 == 0 else R.randrange(1, 4)
        common = [R.getrandbits(s) for _ in range(g)]
        if i % 4 == 0 and g:
            common[-1] = common[0]
        target = R.getrandbits(g)
        penalties = [R.getrandbits(n+1) for _ in range(g)]
        gates, flips = [], R.getrandbits(1) << (2*s)
        for j in range(s):
            row = R.getrandbits(j) if i % 5 else 0
            alpha = 1 if row else R.getrandbits(1)
            flips ^= (alpha+2*R.getrandbits(1)) << (2*j)
            gates.append((R.getrandbits(n+1), R.getrandbits(n+1) ^ (row << (n+1))))
        o, w = R.getrandbits(s+n+1), R.getrandbits(s+n+1)
        reference = 0
        for a, h in it.product(range(1 << g), repeat=2):
            b = o ^ spanvec(a, penalties) ^ (spanvec(h ^ a, common) << (n+1))
            c = w ^ (spanvec(h, common) << (n+1))
            reference += (-1)**((h & target).bit_count() & 1)*signed_brute(n, gates, flips, b, c)
        args = n, gates, flips, o, w, common, target, penalties
        assert reverse(*args) == reverse(*args, mode='scan') == reference
        if rank([v >> (n+1) for _, v in gates]+common) <= 5:
            assert reverse(*args, mode='guess') == reference
            S['complete joint guess'] += 1
    for code in range(64):
        rows = [(code >> (i*(i-1)//2)) & ((1 << i)-1) for i in range(4)]
        for base, g in it.product(range(16), range(2)):
            # Project away ALL dead positions, compare every prefix fiber.
            live = [i for i, r in enumerate(rows) if r]
            small = [sum((rows[i] >> j & 1) << k for k, j in enumerate(live)) for i in live]
            b = sum((base >> j & 1) << k for k, j in enumerate(live))
            for m in range(len(live)+1):
                suffix = [v >> (len(live)-m) for v in small[len(live)-m:]]
                ref = Counter()
                for mask in range(1 << (m+g)):
                    h = (mask >> m)*(b ^ 7)
                    x, y, p = (b >> (len(live)-m)) ^ h, h, 0
                    for j in reversed(range(m)):
                        u = (mask >> j & 1)*(x >> j & 1)
                        v = (1 ^ (mask >> j & 1))*(y >> j & 1)
                        x ^= u*suffix[j]
                        y ^= v*suffix[j]
                        p |= (u ^ v) << j
                    ref[p] += 1
                check_reverse_moment(m, suffix, b >> (len(live)-m), ref, g)
    for k in range(1, 6):
        prog = [(e(i), 0) for i in range(k)]+[(e(i), e(k+i)) for i in range(k)]
        before = S['skipped rows']
        flags = sum(1 << (2*j) for j in range(2*k))
        assert reverse(k, prog, flags, 0, 0, [], 0, [], 'scan') == 1 << k
        assert S['skipped rows']-before <= k*(1 << k)
    print('joint masks passed', S, flush=True)


def circuit_tests():
    def verify(n, gates, flips, out, label, other=None, audit=False):
        if other is None:
            other = out
        b = signed_brute(n, gates, flips, out, other)
        assert paired(n, gates, flips, out, other, audit) == b, (n, gates, flips, out, other)
        S[label] += 1
    verify(0, [], 0, 0, 'empty', audit=True)
    for a, b, o in it.product(range(8), range(8), range(16)):
        gates = [(a, b)]
        assert single(2, gates, o) == sum((-1)**evaluate(2, gates, o, x) for x in range(4))
        for flips in range(4):
            verify(2, gates, flips, o, 'all one', audit=True)
    for a, b, c, d in it.product(range(4), range(4), range(8), range(8)):
        for flags in range(16):
            verify(1, [(a, b), (c, d)], flags, e(2), 'all two', audit=True)
    for i in range(1300):
        n, s = R.randrange(1, 8), R.randrange(3, 10)
        if i < 900:
            s = min(s, 6)
        gates = []
        for j in range(s):
            a, b = R.getrandbits(n+j+1), R.getrandbits(n+j+1)
            if i % 6 == 0:
                a = (a & (e(n)-1)) ^ ((e(n+j)-e(n)) if j else 0)
            elif i % 6 == 1 and j:
                a, b = (a & (e(n)-1)) ^ e(n+j-1), b & (e(n)-1)
            elif i % 6 == 2 and j:
                a, b = gates[R.randrange(j)]
            elif i % 6 == 3:
                b = (b & (e(n)-1)) ^ (a & -e(n))
            gates.append((a, b))
        o = R.getrandbits(n+s+1)
        assert single(n, gates, o) == sum((-1)**evaluate(n, gates, o, x) for x in range(1 << n))
        flips = R.getrandbits(2*s+1)
        if i % 3 == 0:
            h = R.getrandbits(n)
            flips = sum(((a & (h << 1)).bit_count() & 1) << j
                        for j, a in enumerate(list(it.chain(*gates))+[o]))
            assert all(evaluate(n, gates, o, x, flips) == evaluate(n, gates, o, x ^ h)
                       for x in range(1 << n))
        other = R.getrandbits(n+s+1) if i % 3 == 1 else o
        verify(n, gates, flips, o, 'random', other, i < 900)
    print('circuits', S, flush=True)

def moment_tests():
    for _ in range(900):
        s = R.randrange(11)
        gates = [(R.getrandbits(i) << 2, R.getrandbits(i) << 2) for i in range(s)]
        flips = R.getrandbits(2*s)
        states = [([], [], 0)]
        for i in range(s):
            nxt = []
            for a, b, r in states:
                for t, u, (_, y, v) in gate_step(1, gates, flips, i, a, b):
                    w = [h for h, _, fresh in t if fresh]+[1 << j for j in u]
                    hit = v is not None and reduce_row(y >> 2, w) is not None
                    nxt.append((t, u, r+hit))
            states = nxt
            mass = potential = 0
            for t, u, r in states:
                f = sum(z for _, _, z in t)
                assert len(t)-f <= len(u)
                assert rank([a for a, _, _ in t]+[1 << j for j in u]) == f+len(u)
                mass += F(1, 1 << f)
                potential += (B/2)**f*Z**len(u)*T**r
            assert mass == 1 and potential <= 1
    print('exposure potentials passed', flush=True)


def wires(n, prog, x):
    for i, (a, b) in enumerate(prog):
        x |= val(a, x)*val(b, x) << (n+i)
    return x


def degree(values):
    coeffs = values[:]
    n = len(values).bit_length()-1
    for i in range(n):
        b = 1 << i
        for j in range(len(values)):
            if j & b:
                coeffs[j] ^= coeffs[j ^ b]
    return max((j.bit_count() for j, c in enumerate(coeffs) if c), default=0)


def forest(n, prog, K, correction=None):
    """Simulate formal flat, preserving its actual graph points. Tables are test-only."""
    s = len(prog)
    trace = [[x >> (n+1) for x in pair] for pair in prog]
    fix = correction or [(0, 0)]*s
    rows = list(it.chain(*fix))
    aux = [rows[j] for j in basis(rows)]
    r = len(aux)
    real = {x ^ (sum(((wires(n, prog, x) >> n) & u).bit_count() % 2 << j
                     for j, u in enumerate(aux)) << n): wires(n, prog, x) >> n
            for x in range(1 << n)}
    N = n+r
    def ids(x):
        return [b.bit_length()-1 for b in bits(x)]
    rem = [[a ^ b for a, b in zip(pair, subrow)] for pair, subrow in zip(trace, fix)]
    fan = Counter(j for x in it.chain(*rem) for j in ids(x))
    shared = {j for j, v in fan.items() if v > 1}
    assert not r or not shared
    eq, carry, children, excess, table, forms = [], [], [], [], [], []
    charged, tax = set(), 0
    domain = list(range(1 << N))
    def cur():
        return list(points(space(N, eq)))
    def pin(t, w):
        d, f = space(N, eq)
        a = [t[x] for x in points((d, f))]
        assert degree(a) <= 1
        h = a[0] ^ t[w]
        for k in range(d):
            if a[0] ^ a[1 << k]:
                h ^= e(f.index(e(k))-1)
        eq.append(h)
        assert w in cur()
    def collapse(i, sealing):
        nonlocal tax
        L, H = [set().union(*(carry[j] for j in side)) for side in children[i]]
        assert not (L & H or (L | H | {i}) & charged)
        M = L | H | {i}
        if not sealing and len(M) <= K:
            return M
        idx = int(len(L) > len(H))
        if idx:
            L, H = H, L
        a, b = forms[i][idx], forms[i][1-idx]
        w = next((x for x in cur() if x in real and not a[x]), None)
        if w is None:
            S['seal bypass' if sealing else 'ordinary bypass'] += 1
            if not sealing:
                if any(not a[x] for x in cur()):
                    S['only on graph'] += 1
                table[i] = b
                return H
            for j in children[i][1-idx]:
                seal(j)
        else:
            for j in sorted(L):
                pin(forms[j][0], w)
                assert degree([table[j][x] for x in cur()]) <= 1
            pin(a, w)
            charged.update(M)
            assert 2*(1+len(L)) <= len(M)+1
            if not sealing:
                assert len(M) >= K+1
                tax += len(M) % 2
        return set()
    def seal(i):
        # Only used in the ordinary (no formal auxiliaries) pass.
        assert not r
        if i in bypass:
            for j in children[i][bypass[i]]:
                seal(j)
        elif carry[i]:
            collapse(i, True)
        assert degree([table[i][x] for x in cur()]) <= 1
    bypass = {}
    for i, pair in enumerate(prog):
        children.append([[j for j in ids(x) if j not in shared] for x in rem[i]])
        excess.append(max([1]+[sum(excess[j] for j in part)-1 for part in children[i]]))
        forms.append([])
        for a, row, u in zip(pair, rem[i], fix[i]):
            c = reduce_row(u, aux)
            assert all(aux[j] < 1 << i for j in ids(c))
            forms[i].append([val(a & (e(n)-1), x) ^ ((x >> n) & c).bit_count() % 2 ^
                             add(table[j][x] for j in ids(row)) for x in domain])
        A, D = forms[i]
        table.append([a*b for a, b in zip(A, D)])
        carry.append(collapse(i, i in shared))
        if table[i] is A or table[i] is D:
            bypass[i] = int(table[i] is D)
        assert degree([table[i][x] for x in cur()]) <= (1 if i in shared else K+1)
    vals = cur()
    cost = sum(excess[i] for i in shared)
    assert tax*(K+1+K%2) <= s and 2*len(eq) <= s+cost+tax
    assert all(degree([row[x] for x in vals]) <= K+1 for row in table)
    graph = {}
    for x in vals:
        z = sum(t[x] << i for i, t in enumerate(table))
        if all((u & z).bit_count() % 2 == x >> (n+j) & 1 for j, u in enumerate(aux)):
            graph[x] = z
    assert graph and graph == {x: real[x] for x in vals if x in real}
    S['forests'] += 1
    return cost, len(eq)


def structure():
    # A forced one, a sum of four disjoint quadratics, then two users.
    fan = [(e(2*j), e(2*j+1)) for j in range(4)]+[(1, 15 << 9), (e(12), 1), (e(12), 0)]
    assert forest(8, fan, 8) == (3, 4)
    assert forest(0, [], 1) == (0, 0)
    # Formal bit equals a constant product, the smaller operand only equals one on graph.
    forest(2, [(1, 1), (e(0), e(1)), (e(2), e(3))], 1, [(0, 0), (0, 0), (1, 0)])
    for j in range(1200):
        n, s, K = R.randrange(6), R.randrange(1, 9), R.randrange(1, 5)
        p, cut = [], []
        available = 0
        for i in range(s):
            row, correction = [], []
            for _ in range(2):
                g = R.getrandbits(i)
                h = R.getrandbits(i) & available
                available ^= h
                v = g if j % 2 else h
                row.append(R.getrandbits(n+1) ^ (v << (n+1)))
                correction.append(v ^ h)
            p.append(row)
            cut.append(correction)
            available |= 1 << i
        forest(n, p, K)
        if rank(it.chain(*cut)) <= 5:
            forest(n, p, K, cut)
    assert S['only on graph'] and S['seal bypass']
    # Warning extension costs for a family of equations, and parity on small cubes.
    for d in range(1, 9):
        for _ in range(35):
            deg = [R.randrange(1, 4) for _ in range(R.randrange(4))]
            if sum(deg) >= d:
                continue
            polys = [[b for b in range(1, 1 << d) if b.bit_count() <= u and R.randrange(2)] for u in deg]
            zeros = [x for x in range(1 << d) if not any(add(int(b & x == b) for b in p) for p in polys)]
            assert len(zeros) >= 2 and len(zeros) % 2 == 0
    for i, D in it.product(range(7), range(1, 7)):
        degrees = sum(D-x.bit_count() for x in range(1 << i) if x.bit_count() < D)
        assert degrees == sum((D-j)*math.comb(i, j) for j in range(D))
    # Nonzero quadratic forms times a variable, cubic kernel. Also check wedge fibers.
    for d in range(2, 6):
        pairs = list(it.combinations(range(d), 2))
        wedge = Counter(sum((((a >> i & b >> j) ^ (a >> j & b >> i)) & 1) << k
                            for k, (i, j) in enumerate(pairs))
                        for a, b in it.product(range(1 << d), repeat=2))
        assert wedge[0] == 3*(1 << d)-2 and all(v == 6 for x, v in wedge.items() if x)
        for q in range(1, 1 << len(pairs)):
            cubic = [add(1 << ((1 << i)+(1 << j)+(1 << k)) for h, (i, j) in enumerate(pairs)
                         if (q >> h & 1) and k not in (i, j)) for k in range(d)]
            assert rank(cubic) >= d-2
    # Every four-gate block on a fixed three-flat, modulo fresh affine shifts.
    d = 3
    masks = [sum(val(a, x) << x for x in range(8)) for a in range(16)]
    hist = Counter()
    for a, b in it.product(masks, repeat=2):
        g = a & b
        hist[min(g ^ h for h in masks)] += 1
    good = 0
    for a, b in it.product(hist, repeat=2):
        for u, v in it.product(masks, repeat=2):
            z = (a ^ u) & (b ^ v)
            if z.bit_count() % 2:
                continue
            count = sum((((z ^ c) & (a ^ b ^ f)).bit_count() % 2 == 0) for c, f in it.product(masks, repeat=2))
            good += hist[a]*hist[b]*count
    assert 0 < good < len(masks)**8 and good*2**(3*d) <= 512*len(masks)**8
    for d in range(8, 60):
        N = d*d
        blocks = ((d+1)*N)//(3*d-9)+1
        assert (d+1)*N+(9-3*d)*blocks < 0
    print('structural checks', S, flush=True)


def capp():
    for i in range(160):
        n, s = R.randrange(5), R.randrange(6)
        prog = [(R.getrandbits(n+j+1), R.getrandbits(n+j+1)) for j in range(s)]
        y = R.getrandbits(n+s+1)
        dx = R.getrandbits(n)
        k, d = R.randrange(s+1), R.randrange(4)
        obs = [R.getrandbits(n+k+1) for _ in range(d)]
        A = [R.getrandbits(n+k+1) for _ in range(1)]  # one repeat in alternate cases
        if i % 2 and d:
            obs = A*d
        def label(x):
            return sum(val(a, wires(n, prog, x)) << j for j, a in enumerate(obs))
        truth = [evaluate(n, prog, y, x) for x in range(1 << n)]
        def masses(p, L, tests):
            # Eliminate affine constraints on the input and trace graph.
            flat = space(n+len(p), tests)
            if not flat:
                return 0
            h, forms = flat
            return dual(h, [(sub(e(n+j), forms), sub(a, forms), sub(b, forms))
                            for j, (a, b) in enumerate(p)], sub(L, forms))[0]
        def shift(a):
            return a ^ ((a & (dx << 1)).bit_count() & 1)
        cnt = Counter((label(x), truth[x]) for x in range(1 << n))
        # Inverse Walsh transform of joint label/output counts.
        sums = [single(n, prog, spanvec(h, obs) ^ y) for h in range(1 << d)]
        for j in range(d):
            for z in range(1 << d):
                u = z ^ (1 << j)
                if z < u:
                    sums[z], sums[u] = sums[z]+sums[u], sums[z]-sums[u]
        guess, bad = [], 0
        for z in range(1 << d):
            eq = [a ^ (z >> j & 1) for j, a in enumerate(obs)]
            diff = masses(prog, y, eq)
            assert diff == cnt[z, 0]-cnt[z, 1] == div(sums[z], 1 << d)
            guess.append(int(diff < 0))
            bad += min(cnt[z, 0], cnt[z, 1])
        def copy(a):
            return (shift(a) & (e(n)-1)) ^ ((a >> (n+1)) << (n+k+1))
        both = prog[:k]+[(copy(a), copy(b)) for a, b in prog[:k]]
        err = 0
        for z, w in it.product(range(1 << d), repeat=2):
            event = [a ^ (z >> j & 1) for j, a in enumerate(obs)]
            event += [copy(a) ^ (w >> j & 1) for j, a in enumerate(obs)]
            joint = masses(both, 0, event)
            assert joint == sum(label(x) == z and label(x ^ dx) == w for x in range(1 << n))
            err += (guess[z] ^ guess[w])*joint
        exact = sum(b ^ truth[x ^ dx] for x, b in enumerate(truth))
        assert abs(err-exact) <= 2*bad
    assert max(F(23210, 28371)+F(1, 10), F(23210, 28371)*F(4, 5)+F(1, 5)) < F(92, 100)
    for k in range(2, 5):
        p = math.prod(1-F(1, 2**j) for j in range(1, k+1))
        assert F(1, 4) <= p <= F(3, 8)
        full = (1 << k)-1
        invertible = 0
        for hs in it.product(range(1 << k), repeat=k):
            det = rank(hs) == k
            invertible += det
            assert det == add(int(spanvec(z, hs) == full) for z in range(1 << k))
        assert p == F(invertible, 1 << (k*k))
    for k in (2, 3):
        N = k+1
        low = [a for a in range(1 << N) if a.bit_count() < k]
        p = math.prod(1-F(1, 2**j) for j in range(1, k+1))
        for choice in range(1 << len(low)):
            sign = 0
            for x in range(1 << N):
                z = (x >> k) ^ int((x & (1 << k)-1) == (1 << k)-1)
                q = add(int(x & mask == mask) for j, mask in enumerate(low) if choice >> j & 1)
                sign += (-1)**(z ^ q)
            assert F(sign, 1 << N)**(1 << k) <= 1-2*p
    assert 2*F(1, 2) == 1  # sharp constant predictor error on the toggle itself
    # Walsh support for hidden translations, including the rank-zero boundary.
    for b, h in it.product(range(4), range(3)):
        N = 2*b+h+1
        for y in range(1 << (h+1)):
            for u in range(1 << N):
                if b == 3 and h and u % 5:
                    continue
                z = u ^ (y << (2*b))
                W = sum((-1)**(((x & (x >> b) & ((1 << b)-1)).bit_count()+(x & z).bit_count()) % 2)
                        for x in range(1 << N))
                assert abs(W) == int(z >> (2*b) == 0) << (N-b)
    print('additive tests passed', flush=True)


def total_sq(n, terms, pins):
    return sum(a*b*len(list(points(space(n, pins+u+v)))) for a, u in terms for b, v in terms)


def aggregate():
    for _ in range(170):
        n = R.randrange(1, 7)
        # delta is the low bit in the word. Each row is a weighted subspace condition.
        terms = [(R.randrange(-3, 4), [R.getrandbits(n+1) for _ in range(R.randrange(4))])
                 for j in range(R.randrange(6))]
        if terms:
            a, v = terms[0]
            terms.append((-a, v))
        def weight(x):
            return sum(a for a, eq in terms if not any(val(u, x) for u in eq))
        def find(pins):
            if not total_sq(n, terms, pins):
                return set()
            j = len(pins)
            if j == n:
                return set(points(space(n, pins)))
            return find(pins+[e(j)]) | find(pins+[1 ^ e(j)])
        W = [weight(x) for x in range(1 << n)]
        assert find([]) == {i for i, v in enumerate(W) if v}
        # Shift-channel filter by characters. Rows of H separate the shifts.
        shifts = sorted({1} | {R.randrange(1, 2 << n) for _ in range(5)})
        H = []
        while len({tuple((d & m).bit_count() % 2 for m in H) for d in shifts}) < len(shifts):
            H.append(1 << len(H))
        V = [R.choice((-1, 1)) for _ in range(2 << n)]
        if n <= 4:
            # Actual rational rank, with all channels included.
            rows = [[F((W[x >> 1] if x ^ y == 1 else 1) if x ^ y in shifts else 0)
                     for y in range(2 << n)] for x in range(2 << n)]
            piv = {}
            for row in rows:
                while any(row):
                    i = next(j for j, a in enumerate(row) if a)
                    if i not in piv:
                        piv[i] = [v/row[i] for v in row]
                        break
                    row = [a-row[i]*b for a, b in zip(row, piv[i])]
            assert len(piv) <= sum(any(row) for row in rows) <= len(shifts)*len(piv)
        def score(vals):
            return sum((W[x >> 1] if d == 1 else 1)*vals[x]*vals[x ^ d]
                       for x in range(2 << n) for d in shifts)
        def iso(vals):
            return div(sum((-1)**(m & 1)*score([v*(-1)**((m & x).bit_count() % 2)
                                                for x, v in enumerate(vals)])
                           for m in (spanvec(j, H) for j in range(1 << len(H)))), 2 << len(H))
        assert iso(V) == sum(w*V[2*j]*V[2*j+1] for j, w in enumerate(W))
        def squared(vals):
            return sum(a*div(iso(vals)-iso([v*(-1 if (x & 1 and not any(val(u, x >> 1)
                                  for u in eq)) else 1) for x, v in enumerate(vals)]), 2)
                       for a, eq in terms)
        D = [w*w for w in W]
        assert squared(V) == sum(w*V[2*j]*V[2*j+1] for j, w in enumerate(D))
        mean = F(sum(D), len(D))
        if not mean:
            continue
        old = [0]*len(W)
        for j in range(1, 6):
            def energy(t):
                return sum((x+D[y ^ t]-j*mean)**2 for y, x in enumerate(old))
            t = min(range(len(D)), key=energy)
            old = [x+D[y ^ t] for y, x in enumerate(old)]
            assert sum((x-j*mean)**2 for x in old) <= j*sum((w-mean)**2 for w in D)
    print('aggregate tests passed', flush=True)


def verifier():
    for _ in range(210):
        n, m = R.randrange(5), R.randrange(1, 5)
        word = [R.randrange(2) for _ in range(1 << m)]
        def address():
            return [R.getrandbits(n+1) for _ in range(m)]
        def run(A, x):
            return sum(val(v, x) << i for i, v in enumerate(A))
        A, D = address(), address()
        def span(rows):
            return {spanvec(i, rows) >> 1 for i in range(1 << len(rows))}
        U = span(A) & span(D)
        shared = list(U)
        common = [2*shared[i] for i in basis(shared)]
        h = len(common)
        assert h == rank(x >> 1 for x in A)+rank(x >> 1 for x in D)-rank(x >> 1 for x in A+D)
        sig = [set() for _ in word]
        joint = Counter()
        for x in range(1 << n):
            a, b, u = run(A, x), run(D, x), run(common, x)
            sig[a].add((0, u))
            sig[b].add((1, u))
            joint[u, a, b] += 1
        sides = [[{j for j, lst in enumerate(sig) if (i, u) in lst} for u in range(1 << h)] for i in range(2)]
        def rec(V):
            return tuple((len(X), sum(V[j] for j in X), sum(V[j] for j in X if j & 1))
                         for side in sides for X in side)
        def ans(V):
            return sum(F(v*(-1)**(V[a] ^ V[b]), 1 << n) for (u, a, b), v in joint.items())
        fact = 0
        for u, (P, Q) in enumerate(zip(*sides)):
            for a, b in it.product(P, Q):
                assert joint[u, a, b]*len(P)*len(Q) == 1 << (n-h)
            fact += F(sum((-1)**word[j] for j in P)*sum((-1)**word[j] for j in Q), len(P)*len(Q))
        assert ans(word) == fact/(1 << h)
        other = word[:]
        R.shuffle(other)
        merged = [other[j] if j & 1 else word[j] for j in range(1 << m)]
        if rec(other) == rec(word):
            assert ans(merged) == ans(word)
        # Partition by marginal memberships, then realize any chosen cell counts.
        for i in range(2, 5):
            G = address()
            for x in range(1 << n):
                sig[run(G, x)].add((i, 0))
        sizes = Counter(tuple(sorted(z)) for z in sig)
        counts = Counter(tuple(sorted(sig[j])) for j, v in enumerate(word) if v)
        copy = []
        for z in sig:
            k = tuple(sorted(z))
            copy.append(int(counts[k] > 0))
            counts[k] -= copy[-1]
        assert ans(copy) == ans(word) and all(v == 0 for v in counts.values())
        subsets = {tuple(t) for z in sig for j in range(len(z)+1) for t in it.combinations(sorted(z), j)}
        diff = {}
        for z in sorted(subsets, key=len, reverse=True):
            diff[z] = sum(set(z) <= t for t in sig)-sum(v for t, v in diff.items() if set(z) < set(t))
        assert sizes == +Counter(diff)
        # Detect contradictory prescriptions on two affine images by the quotient of their directions.
        a0, b0 = run(A, 0), run(D, 0)
        U, V = [{run(G, x) ^ run(G, 0) for x in range(1 << n)} for G in (A, D)]
        assert bool({a0 ^ x for x in U} & {b0 ^ x for x in V}) == (a0 ^ b0 in {a ^ b for a in U for b in V})
    # Two trusted copies of any table versus all splices. A code of distance > M/4.
    for r in range(4):
        M = 1 << r
        C = []
        for x in range(1 << M):
            if all((x ^ y).bit_count() > M//4 for y in C):
                C.append(x)
            assert (x | (x << M)) >> M == x
            # With a trusted shared syndrome a splice preserves exactly that constraint.
            mask = (1 << (M//2))-1
            assert all(((x ^ y) & mask == 0) == ((x & mask) == (y & mask)) for y in C)
        assert len(C)*sum(math.comb(M, j) for j in range(M//4+1)) >= 1 << M
        assert all((x == y) == ((x | y << M) == (x | x << M)) for x, y in it.product(C, repeat=2))
    for u, v, w, z in it.product(range(2), repeat=4):
        p = u*v-2*u*z-2*v*z+3*z+z*w
        assert p >= u*v*w and (z != u*v or p == u*v*w)
        assert 2*u*v == u+v-(u ^ v)
        assert ((u ^ v)+(w ^ z)) >= ((u ^ w) ^ (v ^ z))
    print('verifier tests passed', flush=True)


def local_checks():
    # Local nonnegative penalties with an independent set of large slots.
    for _ in range(300):
        N, n = R.randrange(1, 4), R.randrange(1, 5)
        width = R.randrange(1, 4)
        small = [[R.getrandbits(n+1) for j in range(N)] for _ in range(width)]
        big = [[R.getrandbits(n+1) for j in range(N)] for _ in range(2)]
        def run(A, x):
            return sum(val(a, x) << j for j, a in enumerate(A))
        def image(A):
            return {run(A, x) for x in range(1 << n)}
        labeled = set.union(*(image(A) for A in small))
        V = {j: R.randrange(2) for j in labeled}
        def context(x):
            return tuple(run(A, x) for A in small)
        def low(c):
            return sum(V[y] for y in c)
        bias = [R.randrange(width+1) for A in big]
        def coeff(c, j):
            return low(c)-bias[j]
        offset = R.randrange(2)
        # Per large bit, bias*(1-bit) + low(c)*bit is nonnegative.
        def base(c):
            return sum(bias)+offset
        def local(c, bits):
            return base(c)+sum(coeff(c, j)*b for j, b in enumerate(bits))
        minimum = 0
        forced = [set(), set()]
        for c in {context(x) for x in range(1 << n)}:
            eq = [a ^ (y >> j & 1) for A, y in zip(small, c) for j, a in enumerate(A)]
            flat = space(n, eq)
            assert flat and set(points(flat)) == {x for x in range(1 << n) if context(x) == c}
            best = base(c)+sum(min(0, coeff(c, j)) for j in range(2))
            assert best == min(local(c, b) for b in it.product(range(2), repeat=2)) >= 0
            minimum += best << flat[0]
            for j, A in enumerate(big):
                if coeff(c, j):
                    forced[int(coeff(c, j) < 0)].update(run(A, x) for x in points(flat))
        for j, v in V.items():
            forced[v].add(j)
        possible = not forced[0] & forced[1]
        def total(w):
            return sum(local(context(x), [(w >> run(A, x)) & 1 for A in big]) for x in range(1 << n))
        oracle = min(total(w) for w in range(1 << (1 << N)) if all(w >> j & 1 == v for j, v in V.items()))
        assert (oracle == minimum) == possible and (oracle == 0) == (possible and not minimum)
        S['local YES' if not oracle else 'local NO'] += 1
    assert S['local YES'] and S['local NO']
    # Build a separating binary hash one row at a time.
    for n in range(1, 9):
        shifts = sorted({R.getrandbits(n) for j in range(25)})
        collisions = [a ^ b for a, b in it.combinations(shifts, 2)]
        width = 0
        while collisions:
            def potential(mask, j):
                return sum(F(1, 2) if z >> j else int(not ((z & mask).bit_count() % 2))
                           for z in collisions)
            chosen = 0
            for j in range(n):
                new = min((chosen, chosen | 1 << j), key=lambda v: potential(v, j+1))
                assert potential(new, j+1) <= potential(chosen, j)
                chosen = new
            collisions = [z for z in collisions if not ((z & chosen).bit_count() % 2)]
            width += 1
            assert len(collisions) << width <= math.comb(len(shifts), 2)
        assert 1 << width <= max(1, 2*math.comb(len(shifts), 2))
    print('local checks passed', S['local YES'], S['local NO'], flush=True)


if __name__ == '__main__':
    certificates()
    structure()
    capp()
    aggregate()
    verifier()
    core_tests()
    raw_tests()
    circuit_tests()
    moment_tests()
    local_checks()
    assert S['both streams'] and S['pruned'] and S['skipped rows']
    print('PASS', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, 'KiB')
