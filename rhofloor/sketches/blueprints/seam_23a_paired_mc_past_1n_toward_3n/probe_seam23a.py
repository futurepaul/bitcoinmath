"""Seam 23A, including Gaussian and Fourier routines adapted from 22A."""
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
assert len(os.sched_getaffinity(0)) == 1 and os.nice(0) == 10
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1024**3
R = random.Random(230428)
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
    checkbound(cost, 1145*k + 339*(len(todo)+len(unary)+(0 if forced else 1)))
    return ans*mul, cost


def terminal(k, lin, pairs, unary, mul=1, method=None):
    """Three terms for five weights, including all-equal correction with sign."""
    m = len(unary)
    if method is None:
        method = 'enum' if (855*k <= 339*m) else 'cat'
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
        bound = 837*k + 308*(fixed+len(tri)) + 339*len(tri)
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
    checkbound(cost, 3158*s-837*dim)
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
            if not cheap and 1250*t-625*D <= 434*D:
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
            checkbound(cx+cy, 434*D, 625)
            return x+y, cx+cy
        ans, cost = rec(n, [], triples)
    checkbound(cost, 1139*u, 1250)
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
    if 2837*r <= 2321*s:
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
    checkbound(cost, 2321*s, 2837)
    return ans



def transpose(rows, n):
    return [sum(((r >> j) & 1) << i for i, r in enumerate(rows)) for j in range(n)]


def signed_brute(n, gates, flips, o, v):
    return sum((-1)**(evaluate(n, gates, o, x) ^ evaluate(n, gates, v, x, flips))
               for x in range(1 << n))


def reverse(n, gates, flips, o0, o1, mode=None, audit=False):
    """One raw operand, first operand flipped or both raw identical."""
    s = len(gates)
    raw = e(n)-1
    masks = [b >> (n+1) for a, b in gates]
    r = rank(masks)
    for i, (a, b) in enumerate(gates):
        assert a <= raw
        assert flips >> (2*i) & 1 or (b <= raw and not (flips >> (2*i+1) & 1))
    c0, c1 = o0 >> (n+1), o1 >> (n+1)
    phase = ((o0 ^ o1) & raw) ^ (flips >> (2*s) & 1)
    cols = transpose(masks, s)
    if mode is None:
        mode = 'rank' if 20973*r <= 10000*s else 'symbolic'
    S['reverse '+mode] += 1
    if mode == 'rank':
        bas = [masks[j] for j in basis(masks)]
        ans = 0
        for h, k in it.product(range(1 << r), repeat=2):
            eq, pairs = [], []
            for j, c, w in ((0, c0, h), (1, c1, k)):
                change = add(a for i, a in enumerate(bas) if w >> i & 1)
                lam = change ^ c
                p = []
                for i, (a, b) in enumerate(gates):
                    multiplier = (a ^ (flips >> (2*i) & j)) * (lam >> i & 1)
                    p.append(multiplier)
                    pairs.append((multiplier, (b & raw) ^ (flips >> (2*i+1) & j)))
                eq.extend((change >> t & 1) ^ add(p[i] for i in range(s) if col >> i & 1)
                          for t, col in enumerate(cols))
            ans += gauss(n, phase, pairs, eq)
        return ans

    seen = {}
    def visit(i, t, lam, eq, acc, p, u):
        flat = space(n, eq)
        if flat is None:
            return 0
        if i < 0:
            assert p not in seen
            seen[p] = u
            return gauss(n, acc, [], eq)
        a, b = gates[i]
        alpha, beta = flips >> (2*i) & 1, flips >> (2*i+1) & 1
        tau, w = t >> i & 1, lam[i]
        test = tau*a ^ alpha*w
        ans = 0
        pinned = sub(test, flat[1])
        for bit in ([pinned] if pinned < 2 else (0, 1)):
            v = bit*(w if tau else a ^ 1) if alpha else 0
            new = lam[:i]
            for pos in bits(masks[i]):
                new[pos.bit_length()-1] ^= v
            ans += visit(i-1, t ^ bit*masks[i], new, eq+[test ^ bit],
                         acc ^ bit*(b & raw) ^ beta*v, p | bit << i, u+(tau == bit == 0))
        return ans
    ans = visit(s-1, c0 ^ c1, [c1 >> i & 1 for i in range(s)], [], phase, 0, 0)
    assert sum(1 << u for u in seen.values()) <= 1 << s
    checkbound(len(seen), 10000*s-973*r, 10000)
    if audit:
        ref = Counter()
        for independent in range(1 << s):
            l, w, p = c0, c1, 0
            for i in reversed(range(s)):
                x = (independent >> i & 1)*(l >> i & 1)
                y = ((independent >> i ^ flips >> (2*i)) & 1)*(w >> i & 1)
                p |= (x ^ y) << i
                l ^= x*masks[i]
                w ^= y*masks[i]
            ref[p] += 1
        assert all(ref[p] >= 1 << u for p, u in seen.items())
        check_reverse_moment(s, masks, c0 ^ c1, ref)
        for p, u in seen.items():
            t = c0 ^ c1 ^ add(masks[j] for j in range(s) if p >> j & 1)
            assert u == s-(t | p).bit_count()
    return ans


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


def charges(tests):
    return sum(1+2*f for _, _, f in tests)


def low(n, tests, rows, out, last):
    """Use independent common variables for tested rows and only q+f characters."""
    key = [h for h, _, _ in tests]
    q = len(key)
    m = n+q
    def raw(form):
        vec = reduce_row(form >> (n+1), key)
        assert vec is not None
        return (form & (e(n)-1)) ^ (vec << (n+1))
    def shift(form):
        return (form & (e(n)-1)) ^ ((form >> (n+1)) << (m+1))
    gates, flips = [], last << (2*len(rows))
    for i, (a, b, v) in enumerate(rows):
        gates.append((raw(a), raw(b) if v is None else shift(b)))
        if v is not None:
            flips |= (1+2*v) << (2*i)
    eq = [(e(n+j) ^ (h << (m+1)), 0) for j, h in enumerate(key)]
    eq += [((h << (m+1)) ^ z, h << (m+1)) for h, z, f in tests if f]
    total = 0
    for mask in range(1 << len(eq)):
        o = w = shift(out)
        for pos in bits(mask):
            a, b = eq[pos.bit_length()-1]
            o ^= a
            w ^= b
        total += reverse(m, gates, flips, o, w)
    S['compressed branches'] += 1
    return div(total, 1 << len(eq))


def high_leaf(n, gates, flips, out, d, dead):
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
    flat = space(n+len(gates), eq)
    if flat is None:
        return 0
    k, f = flat
    num, _ = cyclic(k, [tuple(sub(v, f) for v in row) for row in tri])
    S['cyclic leaves'] += 1
    return (-1)**(((out >> (n+1)) & d).bit_count() ^ (flips >> (2*len(gates))))*num


def paired(n, gates, flips, out, threshold=None, audit=False):
    s = len(gates)
    if threshold is None:
        threshold = (97300000*s+2106926606)//2106926607
    def normal(tests, dead):
        q, f = len(tests), sum(f for _, _, f in tests)
        assert q-f <= len(dead)
        assert rank([h for h, _, _ in tests]+[1 << j for j in dead]) == f+len(dead)
        return f
    def light(i, tests, dead, rows):
        normal(tests, dead)
        if charges(tests) >= threshold:
            return 0
        if i == s:
            return low(n, tests, rows, out, flips >> (2*s))
        return sum(light(i+1, t, u, rows+[r])
                   for t, u, r in gate_step(n, gates, flips, i, tests, dead))

    visited = [0]*(s+1)
    def heavy(i, tests, dead, d):
        if charges(tests)+6*(s-i) < threshold:
            S['pruned'] += 1
            return 0
        visited[i] += 1
        if i == s:
            return high_leaf(n, gates, flips, out, d, dead)
        choices = [(t, u) for t, u, _ in gate_step(n, gates, flips, i, tests, dead)
                   if all((h & d).bit_count() % 2 == v for h, v, _ in t[len(tests):])]
        assert len(choices) == 1
        t, u = choices[0]
        return sum(heavy(i+1, t, u, d | x << i) for x in range(1 if i in u else 2))
    ans = light(0, [], [], []) + heavy(0, [], [], 0)
    if audit:
        assert max(visited)**100000 <= 1 << max(0, 100000*s-459*threshold)
        for x in range(1 << n):
            t, dead, d, wire = [], [], 0, x
            for i, (a, b) in enumerate(gates):
                t, dead, _ = next((h, z, r) for h, z, r in gate_step(n, gates, flips, i, t, dead)
                                  if all((v & d).bit_count() % 2 == w for v, w, _ in h))
                y = val(a, wire)*val(b, wire)
                other = wire ^ d << n
                y1 = (val(a, other) ^ (flips >> (2*i) & 1))*(
                    val(b, other) ^ (flips >> (2*i+1) & 1))
                wire |= y << (n+i)
                d |= (y ^ y1) << i
                assert i not in dead or y == y1
        S['trace audits'] += 1
    return ans


def certificates():
    from fractions import Fraction as F
    def upper(num, den, ceil, base=10**8):
        assert (ceil-1)**den << num < base**den <= ceil**den << num
        return F(ceil, base)
    a = upper(1145, 2000, 67245052)
    x = upper(837, 2000, 74820215)
    assert (a+a*a)**2000 < 1 << 339
    assert (x*(1+x*a))**2000 < 1 << 339
    assert 3**855 < 1 << (4*339)
    fib = upper(434, 625, 61796628)
    assert fib+fib*fib < 1
    assert 434*36 <= 625*25
    assert 28*250+11*399 < 50*1139*250//1250
    assert (3158*250-837*399)*1250 < 1139*250*2000
    phi = F(161804, 100000)
    assert 1+1/phi < phi
    h = F(47628, 100000)
    assert (phi/2)**7 < h*h and ((1+h)/2)**20000 * (1 << (973*9)) < 1
    # Positive exponential estimates verified on a common denominator.
    b = F(1009591, 10**6)
    z = F(943301, 10**6)
    assert b**100000 > 1 << 1377 and z**100000 * (1 << 8421) > 1
    assert b/2 + b*b*(1+z)/4 < 1 and b*(1+z)/2 < 1
    assert F(459, 100000)*6 < 1
    assert F(973, 20973)-F(97300000, 2106926607) == F(446607, 2106926607)
    assert F(97300000, 2106926607)*F(459, 100000) == F(446607, 2106926607)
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
    for i in range(3100):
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


def raw_tests():
    for i in range(2400):
        n, s = R.randrange(1, 8), R.randrange(1, 10)
        gates, flips = [], 0
        for j in range(s):
            raw = R.getrandbits(n+1)
            row = R.getrandbits(j)
            if i % 5 == 0:
                row = (1 << j)-1
            if i % 5 == 1 and j:
                row = 1 << (j-1)
            if R.randrange(4):
                flips |= (1+2*R.getrandbits(1)) << (2*j)
            else:
                row = 0
            gates.append((raw, R.getrandbits(n+1) ^ (row << (n+1))))
        o, w = R.getrandbits(s+n+1), R.getrandbits(s+n+1)
        flips |= R.getrandbits(1) << (2*s)
        b = signed_brute(n, gates, flips, o, w)
        assert reverse(n, gates, flips, o, w, 'symbolic', True) == b
        if rank(v >> (n+1) for _, v in gates) <= 4:
            assert reverse(n, gates, flips, o, w, 'rank') == b
    print('one raw operand checks', S, flush=True)


def circuit_tests():
    def verify(n, gates, flips, out, label, threshold=None):
        b = signed_brute(n, gates, flips, out, out)
        assert paired(n, gates, flips, out) == b, (n, gates, flips, out)
        if threshold is not None:
            assert paired(n, gates, flips, out, threshold, True) == b
            assert paired(n, gates, flips, out, 0) == b
        S[label] += 1
    for a, b, o in it.product(range(8), range(8), range(16)):
        gates = [(a, b)]
        assert single(2, gates, o) == sum((-1)**evaluate(2, gates, o, x) for x in range(4))
        for flips in range(4):
            verify(2, gates, flips, o, 'all one')
    for a, b, c, d in it.product(range(4), range(4), range(8), range(8)):
        for flags in range(16):
            verify(1, [(a, b), (c, d)], flags, e(2), 'all two')
    for i in range(2500):
        n, s = R.randrange(1, 8), R.randrange(3, 10)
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
        verify(n, gates, flips, o, 'random', R.randrange(2, 10) if i < 360 else None)
    print('circuits', S, flush=True)


def check_reverse_moment(s, rows, base, ref):
    # Formal independent A inputs. Count uniform preimages and charged leaves.
    total = 0
    for p, mult in ref.items():
        t = base ^ add(rows[j] for j in range(s) if p >> j & 1)
        h, u = s-t.bit_count(), s-(t | p).bit_count()
        f = mult.bit_length()-1
        assert mult == 1 << f and u <= f <= h
        # (2/phi)^h phi^(f-u), with common denominator 161804^s.
        b = h-f+u
        total += (1 << h)*100000**b*161804**(s-b)
    assert total <= 323608**s


def moment_tests():
    for code in range(64):
        rows = [(code >> (i*(i-1)//2)) & ((1 << i)-1) for i in range(4)]
        for base in range(16):
            counts = Counter()
            for x in range(16):
                l, w, p = base, 0, 0
                for i in reversed(range(4)):
                    a, b = (x & l) >> i & 1, (~x & w) >> i & 1
                    p |= (a ^ b) << i
                    l ^= rows[i]*a
                    w ^= rows[i]*b
                counts[p] += 1
            check_reverse_moment(4, rows, base, counts)
    for _ in range(900):
        n = 1
        s = R.randrange(2, 10)
        gates = [(R.getrandbits(i) << 2, R.getrandbits(i) << 2) for i in range(s)]
        flips = R.getrandbits(2*s)
        states = [([], [])]
        for i in range(s):
            states = [(t, u) for a, b in states for t, u, _ in gate_step(n, gates, flips, i, a, b)]
            mass = potential = 0
            top = 6*(i+1)
            for t, u in states:
                f = sum(z for _, _, z in t)
                dep = len(t)-f
                assert dep <= len(u)
                assert rank([a for a, _, _ in t]+[1 << j for j in u]) == f+len(u)
                mass += 1 << (i+1-f)
                # Rational overestimates of 2^(3 lambda) and 2^(-delta+lambda).
                potential += (1 << (i+1-f))*1009591**f*943301**len(u)*10**(top-6*f) * (
                    10**(top-6*len(u)))
            assert mass == 1 << (i+1) and potential <= mass*10**(2*top)
    print('formal and lazy exposure moments passed', flush=True)


def obstruction_tests():
    for u, v, w in it.product(range(2), repeat=3):
        for z in range(2):
            cost = u*v-2*u*z-2*v*z+3*z+z*w
            assert cost >= u*v*w and (z != u*v or cost == u*v*w)
            assert 2*cost == -u-v+w+3*z-(u ^ v)+2*(u ^ z)+2*(v ^ z)-(z ^ w)
    # All restrictions on a two-bit slice, including points and the empty set.
    flats = {tuple(points(space(2, eq))) for eq in it.product(range(8), repeat=2)}
    for a, b in it.product(flats, repeat=2):
        for ca, cb in it.product(range(-2, 3), repeat=2):
            vals = [ca*int(i in a)+cb*int(i in b) for i in range(4)]
            assert sum(min(0, v) for v in vals) == min(
                sum(v for i, v in enumerate(vals) if x >> i & 1) for x in range(16))
    # Adaptive queries mixing both tags and a completely free auxiliary slice.
    for _ in range(120):
        queries = [[], []]
        for j in range(2):
            queries[j] = [R.choice(tuple(flats)) for _ in range(4)]
        def transcript(a, b, aux):
            replies, second = [], []
            for j in range(2):
                branch = sum(replies) % 4
                query = queries[j][branch]
                part = sum(b >> i & 1 for i in query)
                replies.append(part + sum((a >> i & 1)+(aux >> i & 1) for i in query))
                second.append(part)
            return tuple(replies), tuple(second)
        groups = {}
        for a in range(16):
            aux = R.randrange(16)
            sig = transcript(a, a, aux)
            for b in groups.get(sig, []):
                assert transcript(a, b, aux)[0] == sig[0]
                S['splices'] += 1
            groups.setdefault(sig, []).append(a)
    assert S['splices'] > 0
    # A single flat character uncorrelated with every high-dimensional query.
    for n in range(2, 7):
        for _ in range(40):
            flats = [list(points(space(n, [R.randrange(2 << n)]))) for _ in range(2)]
            flats = [s for s in flats if len(s) >= 4]
            assert any(all(sum((-1)**((x & h).bit_count()) for x in s) == 0 for s in flats)
                       for h in range(1, 1 << n))
    print('obstruction checks passed, splices', S['splices'], flush=True)


def truth(x, clause):
    return any((x >> i & 1) ^ sign for i, sign in clause)


def compile_groups(n, clauses, heads):
    groups = {}
    gates = []
    def product(a, b):
        gates.append((a, b))
        return e(n+len(gates)-1)
    def chain(forms):
        return reduce(product, forms)
    for clause, idx in zip(clauses, heads):
        head, sign = clause[idx]
        rest = [e(i) ^ z ^ 1 for j, (i, z) in enumerate(clause) if j != idx]
        groups.setdefault(head, [[], []])[sign].append(1 ^ chain(rest))
    parts = []
    for i, pair in groups.items():
        u, v = [chain(g) if g else 1 for g in pair]
        parts.append(u ^ product(e(i), u ^ v))
    out = chain(parts)
    both = sum(bool(a and b) for a, b in groups.values())
    assert len(gates) == sum(len(c)-1 for c in clauses)+len(groups)-both-1
    return gates, out


def ppz_check(n, clauses, sols):
    # Success weights for a uniform random ordering on isolated solutions.
    for perm in it.permutations(range(n)):
        mass = 0
        for x in sols:
            fixed = 0
            for j in perm:
                if any(any(i == j for i, _ in c) and all(i == j or (
                        (x >> i & 1) == v and perm.index(i) < perm.index(j)) for i, v in c)
                       for c in clauses):
                    fixed += 1
            mass += 1 << fixed
        assert mass <= 1 << n


def packing_tests():
    assert (8192+15)**(3*112) < 2*8192**(3*112)
    for k in (2, 3, 4):
        for _ in range(200):
            n = R.randrange(k, 9)
            clauses = [[(i, R.randrange(2)) for i in R.sample(range(n), k)]
                       for j in range(R.randrange(1, 13))]
            heads = [R.randrange(k) for c in clauses]
            gates, out = compile_groups(n, clauses, heads)
            cols = [sum(1 << i for i, _ in c) for c in clauses]
            cover = min(x.bit_count() for x in range(1 << n) if all(v & x for v in cols))
            for p in range(11):
                assert 10**k*cover <= n*(10-p)*10**(k-1)+len(clauses)*p**k
            count = 0
            for x in range(1 << n):
                sat = all(truth(x, c) for c in clauses)
                assert sat == evaluate(n, gates, out, x)
                count += sat
            # t F on the extra top variable, after shifting all gate occurrences up.
            def lift(v):
                return (v & (e(n)-1)) ^ ((v & -e(n)) << 1)
            big = [(lift(a), lift(b)) for a, b in gates]+[(e(n), lift(out))]
            assert signed_brute(n+1, big, 1 << (2*len(gates)), e(n+len(big)), e(n+len(big))) == (
                (1 << (n+1))-4*count)
            assert min(sum((sum(not truth(x, c) for c in clauses)-1)*(y >> x & 1)
                           for x in range(1 << n)) for y in
                       [sum(all(truth(x, c) for c in clauses) << x for x in range(1 << n)),
                        0]) == -count
    # Every subset of all 3-variable monotone triples, all inputs.
    tri = list(it.combinations(range(5), 3))
    tables = {sum(all(any(x >> i & 1 for i in t) for j, t in enumerate(tri) if mask >> j & 1)
                  << x for x in range(32)) for mask in range(1 << len(tri))}
    assert len(tables) == 1 << len(tri)
    # Every CNF on three variables with <=3 distinct non-tautological nonempty clauses.
    clauses = [tuple((i, a) for i, a in enumerate(row) if a < 2)
               for row in it.product(range(3), repeat=3) if min(row) < 2]
    for size in range(4):
        for cs in it.combinations(clauses, size):
            sols = [x for x in range(8) if all(truth(x, c) for c in cs)]
            isolated = [x for x in sols if all(x ^ (1 << i) not in sols for i in range(3))]
            assert len(isolated) <= 2
            if isolated:
                ppz_check(3, cs, isolated)
    for k in range(2, 9):
        pieces = Counter()
        for x in range(1 << k):
            if x.bit_count() % 2 == 0:
                pieces[tuple(((x >> i) & 3).bit_count() % 2 for i in range(0, k, 2))] += 1
        assert set(pieces.values()) == {1 << (k//2)}
        assert len(pieces) == 1 << ((k-1)//2)
    print('packing and isolation checks passed', flush=True)


def interface_tests():
    for n in range(5):
        for out in range(1 << (n+1)):
            assert single(n, [], out) == sum((-1)**val(out, x) for x in range(1 << n))
            for flip in range(2):
                assert paired(n, [], flip, out) == (-1)**flip << n
    for i in range(320):
        n, s = R.randrange(2, 9), R.randrange(7)
        eq = [R.getrandbits(n+1) for _ in range(i % 5)]
        tri = [tuple(R.getrandbits(n+1) for _ in range(3)) for _ in range(s)]
        flat = space(n, eq)
        expected = sum(all(not val(a, x) for a in eq) and
                       all(val(z, x) == val(a, x)*val(b, x) for z, a, b in tri)
                       for x in range(1 << n))
        if flat is None:
            assert not expected
        else:
            d, f = flat
            assert cyclic(d, [tuple(sub(a, f) for a in row) for row in tri])[0] == expected
    for a, b, c in it.product(range(2), repeat=3):
        assert a+b+c == (a ^ b ^ c)+2*(c ^ ((a ^ c)*(b ^ c)))
        assert sum((z == a*b) for z in range(2)) == 1
        for z in range(2):
            assert (z == a*b) == bool((not z or a) and (not z or b) and (z or not a or not b))
    for m in range(1, 11):
        L = m.bit_length()
        for h in range(1, m+1):
            v = m
            bill = 0
            constant = (1 << L)-h
            for i in range(L):
                v = (v+((constant >> i) & 1))//2
                bill += v
            assert bill <= m+L and v <= 1
            for x in range(1 << m):
                row = [(x >> i) & 1 for i in range(m)]
                cost = 0
                for i in range(L):
                    if (constant >> i) & 1:
                        row.append(1)
                    carries = []
                    while len(row) >= 2:
                        a, b = row.pop(), row.pop()
                        c = row.pop() if row else 0
                        row.append(a ^ b ^ c)
                        carries.append(c ^ ((a ^ c)*(b ^ c)))
                    cost += len(carries)
                    row = carries
                assert cost == bill and sum(row) == (x.bit_count() >= h)
    # Check a constant directional derivative exists on three bits
    # for each product of two affine bits. Affine readouts add a constant derivative.
    for a, b in it.product(range(16), repeat=2):
        table = [val(a, x)*val(b, x) for x in range(8)]
        assert any(len({table[x] ^ table[x ^ h] for x in range(8)}) == 1 for h in range(1, 8))
    # Rational powers for the two Holder optima, using D(q||p)-q.
    for d, lo, hi in ((4, 1017, 1018), (2, 2270, 2271)):
        def above(j):
            return ((j*d)**j*((10000-j)*d)**(10000-j) >
                    (1 << j)*10000**10000*(d-1)**(10000-j))
        assert above(lo) and not above(hi)
    assert 3**3 * 2**4 > 4**4
    print('interfaces, boundary cases and carry tests passed', flush=True)


if __name__ == '__main__':
    certificates()
    core_tests()
    raw_tests()
    circuit_tests()
    moment_tests()
    obstruction_tests()
    packing_tests()
    interface_tests()
    print('PASS', resource.getrusage(resource.RUSAGE_SELF), flush=True)
