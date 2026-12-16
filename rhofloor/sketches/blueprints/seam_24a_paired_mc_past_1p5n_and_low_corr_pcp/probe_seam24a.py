"""Seam 24A. Gaussian, dual and test-row primitives adapted from Seam 23A."""
import itertools as it
import math
import os
import random
import resource
import sys
from collections import Counter
from functools import reduce, lru_cache
from operator import xor

assert __debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions
assert len(os.sched_getaffinity(0)) == 1 and os.nice(0) == 10
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1024**3
R = random.Random(240426)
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


def reverse(n, gates, flips, o0, o1, common=(), target=0, mode=None, audit=False):
    """Sum over shared readout characters. No normalization here."""
    s, g, raw = len(gates), len(common), e(n)-1
    rows = [b >> (n+1) for _, b in gates]
    for i, (a, b) in enumerate(gates):
        assert a <= raw and (flips >> (2*i) & 1 or
                             (b <= raw and not (flips >> (2*i+1) & 1)))
    bas = [rows[i] for i in basis(rows)]
    r = len(bas)
    c0, c1 = o0 >> (n+1), o1 >> (n+1)
    base = c0 ^ c1
    phase = ((o0 ^ o1) & raw) ^ (flips >> (2*s) & 1)
    # Strict small-zero region. A negative or zero threshold means all symbolic.
    num, den = 2*(4000*s-1223*g-6248*r), 9*1223
    cut = (num+den-1)//den if 2*r+g <= s else 0
    if mode == 'rank':
        cut = s+1
    if mode == 'scan':
        cut = 0
    total = calls = 0
    if cut:
        piv = list(basis(transpose(bas, s)))
        assert len(piv) == r
        cols = transpose(rows, s)
        for j in range(min(cut, r+1)):
            for zeros in it.combinations(piv, j):
                domain = space(r, [(col << 1) ^ (base >> i & 1) ^ int(i not in zeros)
                                   for i, col in enumerate(transpose(bas, s)) if i in piv])
                assert domain is not None and domain[0] == 0
                tau = base ^ spanvec(next(points(domain)), bas)
                if s-tau.bit_count() >= cut:
                    continue
                for h, b in it.product(range(1 << g), range(1 << r)):
                    calls += 1
                    w = spanvec(h, common)
                    shift = spanvec(b, bas)
                    lam1 = c1 ^ w ^ shift
                    eq, prod = [], []
                    for side, lam, diff in ((1, lam1, shift), (0, lam1 ^ tau, shift ^ base ^ tau)):
                        vec = []
                        for i, (a, v) in enumerate(gates):
                            u = (a ^ (side & (flips >> (2*i)))) * ((lam >> i) & 1)
                            vec.append(u)
                            prod.append((u, (v & raw) ^ (side & (flips >> (2*i+1)))))
                        eq.extend((diff >> i & 1) ^ spanvec(col, vec)
                                  for i, col in enumerate(cols))
                    total += gauss(n, phase ^ ((target & h).bit_count() & 1), prod, eq)
    S['small-zero guesses'] += calls
    if cut > s:
        return total

    seen = {}
    visits = Counter()

    def visit(i, t, lam, eq, acc, p, z):
        if z+i+1 < cut:
            S['reverse pruned'] += 1
            return 0
        flat = space(n+g, eq)
        if flat is None:
            return 0
        visits[i] += 1
        if i < 0:
            assert p not in seen
            seen[p] = (z, flat[0])
            return gauss(n+g, acc, [], eq)
        a, b = gates[i]
        alpha, beta = flips >> (2*i) & 1, flips >> (2*i+1) & 1
        tau, w = t >> i & 1, lam[i]
        test = tau*a ^ alpha*w
        ans = 0
        pinned = sub(test, flat[1])
        for bit in ([pinned] if pinned < 2 else (0, 1)):
            v = bit*(a ^ 1) if alpha else 0
            new = lam[:i]
            for pos in bits(rows[i]):
                new[pos.bit_length()-1] ^= v
            ans += visit(i-1, t ^ bit*rows[i], new, eq+[test ^ bit],
                         acc ^ bit*(b & raw) ^ beta*v, p | bit << i, z+1-tau)
        return ans

    init = [(c1 >> i & 1) ^ (col << (n+1)) for i, col in enumerate(transpose(common, s))]
    total += visit(s-1, base, init, [], phase ^ (target << (n+1)), 0, 0)
    S['scan leaves'] += len(seen)
    S['both streams'] += int(bool(calls and seen))
    if mode is None:
        for amount in (calls, max(visits.values(), default=0)):
            checkbound(amount, 2854*s+1767*g, 3000)
    if audit:
        ref = Counter()
        for h in range(1 << g):
            w = spanvec(h, common)
            for independent in range(1 << s):
                l, u, p = c0 ^ w, c1 ^ w, 0
                for i in reversed(range(s)):
                    a = independent >> i & 1
                    x = a*(l >> i & 1)
                    y = (a ^ (flips >> (2*i) & 1))*(u >> i & 1)
                    p |= (x ^ y) << i
                    l ^= x*rows[i]
                    u ^= y*rows[i]
                ref[p] += 1
        check_reverse_moment(s, rows, base, ref, g)
        for p, (z, _) in seen.items():
            assert p in ref and z == s-(base ^ spanvec(p, rows)).bit_count() and z >= cut
        if all(a == e(i) for i, (a, _) in enumerate(gates)) and n == s:
            assert {p: 1 << h for p, (_, h) in seen.items()} == {
                p: count for p, count in ref.items() if s-(base ^ spanvec(p, rows)).bit_count() >= cut}
    return total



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
            return visit(i+1, old+[bit], killed, eq, prog+[(x, full(b))],
                         flags ^ ((1+2*v) << (2*len(prog))))
        flat = space(k, eq)
        if not flat:
            return 0
        d, forms = flat
        forms.extend(e(d+j) for j in range(len(prog)))
        new = [(sub(a, forms), sub(b, forms)) for a, b in prog]
        a, b = sub(full(out0), forms), sub(full(out1), forms)
        total = 0
        for h in range(1 << f):
            penalty = add((e(n+j) ^ spanvec(key[j], old)) for j in range(f) if h >> j & 1)
            total += reverse(d, new, flags ^ (last << (2*len(new))),
                             a ^ sub(penalty, forms), b, common, target)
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
        use_low = 2920*(s-u) >= 155340*f + 5337*u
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
    from fractions import Fraction as F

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
    w = F(47628, 100000)
    assert (phi/2)**7 < w*w and (1+w)**500 < 1 << 281
    eps, mu, d = F(73, 1500), F(557, 100000), F(1779, 20000)
    assert (1-F(281, 500))/9 == eps
    assert eps+F(7, 9)*F(2777, 4000) < F(589, 1000)
    assert mu*F(2589, 1000) < F(61, 4230)
    assert d-mu*(d+eps) > F(50, 567)
    b, z = F(10100459, 10**7), F(9407066, 10**7)
    assert b**4230 > 1 << 61 and z**567 * (1 << 50) > 1
    assert b/2 + b*b*(1+z)/4 < 1 and b*(1+z)/2 < 1
    assert eps*mu == F(40661, 150000000)
    assert F(40661, 150000000) > F(446607, 2106926607)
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
    for i in range(3400):
        n, s = R.randrange(1, 8), R.randrange(1, 10)
        g = 0 if i < 1300 else R.randrange(1, 4)
        common = [R.getrandbits(s) for _ in range(g)]
        if i % 4 == 0 and g:
            common[-1] = common[0]
        target = R.getrandbits(g)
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
        reference = 0
        for h in range(1 << g):
            change = spanvec(h, common) << (n+1)
            reference += (-1)**((h & target).bit_count() & 1)*signed_brute(
                n, gates, flips, o ^ change, w ^ change)
        args = n, gates, flips, o, w, common, target
        assert reverse(*args, audit=True) == reverse(*args, mode='scan') == reference
        if 2*rank(v >> (n+1) for _, v in gates)+g <= 8:
            assert reverse(*args, mode='rank') == reference
            S['full rank reference'] += 1
    for code in range(64):
        rows = [(code >> (i*(i-1)//2)) & ((1 << i)-1) for i in range(4)]
        prog = [(e(i), rows[i] << 5) for i in range(4)]
        for base in range(16):
            for common in ([], [base ^ 7]):
                assert reverse(4, prog, 85, base << 5, 0, common, audit=True) == 16 << len(common)
    print('raw tests', S, flush=True)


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
    for i in range(3300):
        n, s = R.randrange(1, 8), R.randrange(3, 10)
        if i < 2100:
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
        verify(n, gates, flips, o, 'random', other, i < 2100)
    print('circuits', S, flush=True)


def moment_tests():
    for _ in range(1200):
        n = 1
        s = R.randrange(2, 11)
        gates = [(R.getrandbits(i) << 2, R.getrandbits(i) << 2) for i in range(s)]
        flips = R.getrandbits(2*s)
        states = [([], [])]
        for i in range(s):
            states = [(t, u) for a, b in states for t, u, _ in gate_step(n, gates, flips, i, a, b)]
            mass = potential = 0
            for t, u in states:
                f = sum(z for _, _, z in t)
                assert len(t)-f <= len(u)
                assert rank([a for a, _, _ in t]+[1 << j for j in u]) == f+len(u)
                mass += 1 << (i+1-f)
                potential += (1 << (i+1-f))*10100459**f*9407066**len(u)*10**(7*(i+1-f-len(u)))
            assert mass == 1 << (i+1) and potential <= mass*10**(7*(i+1))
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


def keep_points(n, prog, todo, eq, x, y):
    """Obtain raw affine equations even with pins made later than some outputs."""
    d, forms = space(n, eq)
    sample = list(points((d, forms)))
    assert x in sample and y in sample
    X, Y = wires(n, prog, x), wires(n, prog, y)
    for j in sorted(todo):
        a, b = prog[j]
        h = next(t for t in (a, b, a ^ b) if val(t, X) == val(t, Y))
        table = [val(h, wires(n, prog, z)) for z in sample]
        assert degree(table) <= 1
        # Identify the free original coordinates in this parametrization.
        pin = table[0] ^ val(h, X)
        for k in range(d):
            if table[0] ^ table[1 << k]:
                pin ^= e(forms.index(e(k))-1)
        eq.append(pin)
        d, forms = space(n, eq)
        sample = list(points((d, forms)))
        assert x in sample and y in sample
        assert degree([wires(n, prog, z) >> (n+j) & 1 for z in sample]) <= 1


def separator(n, prog, bound):
    s = len(prog)
    def support(a):
        return {b.bit_length()-1 for b in bits(a >> (n+1))}
    fan = Counter(j for a in it.chain(*prog) for j in support(a))
    cone = {j for j, count in fan.items() if count >= 2}
    for i in reversed(range(s)):
        if i in cone:
            a, b = prog[i]
            cone.update(support(a) | support(b))
    eq = []
    keep_points(n, prog, cone, eq, 0, 0)
    carry, paid, count = [], set(), 0
    for i, (a, b) in enumerate(prog):
        if i in cone:
            carry.append(set())
            continue
        left, right = [set().union(*(carry[j] for j in support(t))) for t in (a, b)]
        assert not (left & right or (left | right) & paid)
        both = left | right | {i}
        if len(both) <= bound:
            carry.append(both)
            continue
        if len(left) > len(right):
            a, b, left, right = b, a, right, left
        flat = space(n, eq)
        x = next((z for z in points(flat) if not val(a, wires(n, prog, z))), None)
        if x is None:
            carry.append(right)
            S['bypassed'] += 1
            continue
        keep_points(n, prog, left, eq, x, x)
        d, forms = space(n, eq)
        table = [val(a, wires(n, prog, z)) for z in points((d, forms))]
        assert degree(table) <= 1
        pin = table[0]
        for k in range(d):
            if table[0] ^ table[1 << k]:
                pin ^= e(forms.index(e(k))-1)
        eq.append(pin)
        assert any(z == x for z in points(space(n, eq)))
        paid.update(both)
        count += 1
        carry.append(set())
    d, forms = space(n, eq)
    assert len(eq) <= len(cone)+(s-len(cone)+count)//2
    assert count*(bound+1) <= s-len(cone)
    traces = [wires(n, prog, z) >> n for z in points((d, forms))]
    assert all(degree([z >> i & 1 for z in traces]) <= bound+1 for i in range(s))
    S['separator flats'] += 1


def structural_tests():
    for t in range(2300):
        n, s = R.randrange(2, 8), R.randrange(1, 12)
        prog = [[R.getrandbits(n+1), R.getrandbits(n+1)] for _ in range(s)]
        for j in range(s-1):
            h = R.randrange(j+1, s) if t % 5 else j+1
            prog[h][R.randrange(2)] ^= e(n+j)
            if t % 4 == 1:
                prog[R.randrange(j+1, s)][R.randrange(2)] |= e(n+j)
            if t % 5 == 0:
                prog[h][1 if prog[h][0] & e(n+j) else 0] = 1
        separator(n, prog, 1+t % 4)
        x, y = R.sample(range(1 << n), 2)
        eq = []
        keep_points(n, prog, range(s), eq, x, y)
        assert space(n, eq)[0] >= n-s
        if t < 350:
            j = (n-1)//2
            if j > s:
                continue
            mask = e(n+s-j)-1
            tags = [a & mask for a in it.chain(*prog[s-j:])]
            word = R.getrandbits(n+s+1)
            seen = {}
            for x in range(1 << n):
                key = tuple(val(a, wires(n, prog, x)) for a in tags)
                if key in seen:
                    y = seen[key]
                    break
                seen[key] = x
            assert x != y
            eq = []
            keep_points(n, prog, range(s-j), eq, x, y)
            assert len({evaluate(n, prog, word, z) ^ evaluate(n, prog, word, z ^ x ^ y)
                        for z in points(space(n, eq))}) == 1
            S['collisions'] += 1
    # Flat pin failure, quadratic precursor, and tightness when two raw bits are added.
    assert degree([val(e(0), x)*val(e(1), x) for x in range(4)]) == 2
    assert degree([evaluate(3, [(2, 4), (16, 8)], 32, x) for x in range(8)]) == 3
    for n in range(4, 11, 2):
        pref = [(4, 8)] + [(e(n+i-1) ^ 4, 8) for i in range(1, n)]
        inp = [e(0) ^ e(n+len(pref)-1)] + [e(i) for i in range(1, n)]
        assert len({tuple(val(a, wires(n, pref, x)) for a in inp)
                    for x in range(1 << n)}) == 1 << n
    # Enumerate exterior products, and linear multipliers preserving low degree.
    for n in range(2, 6):
        pairs = list(it.combinations(range(n), 2))
        hist = Counter()
        for a, b in it.product(range(1 << n), repeat=2):
            h = sum((((a >> i & b >> j) ^ (a >> j & b >> i)) & 1) << k
                    for k, (i, j) in enumerate(pairs))
            hist[h] += 1
        assert hist[0] == 3*(1 << n)-2 and all(hist[h] == 6 for h in hist if h)
        for h in range(1, 1 << len(pairs)):
            partners = 0
            for a in range(1 << n):
                def bit(i, j):
                    return h >> pairs.index((i, j)) & 1
                partners += not any(((a >> i & bit(j, k)) ^ (a >> j & bit(i, k)) ^
                                     (a >> k & bit(i, j))) for i, j, k in it.combinations(range(n), 3))
            assert partners <= 4
    # One explicit numerical instance of the union bound.
    n, k, t = 4096, 64, 5000
    assert (k+1)*n + t < (k-6)*(t-k)
    for n in range(4, 10):
        for j in range(1, n//2+1):
            if 2*j == n:
                continue
            # A nonzero common zero by parity when the degree bill is below n.
            for _ in range(20):
                poly = [R.sample(range(1, 1 << n), 6) for _ in range(j)]
                zeros = [x for x in range(1 << n) if all(
                    not add(int((a & x) == a) for a in row if a.bit_count() <= 2) for row in poly)]
                assert len(zeros) % 2 == 0 and len(zeros) >= 2
    print('structural checks', S['separator flats'], S['bypassed'], S['collisions'], flush=True)



def separate(n, prog, out):
    """Append a vanishing test, preserving the trace on the zero section."""
    s = len(prog)
    ell = (4*s+10).bit_length()+2
    width = n+ell
    forbid = {1, 2, 3} | {1 << j for j in range(ell)}
    def new():
        return next(w for w in range(1, 1 << ell) if w not in forbid)
    def lift(a):
        return (a & (e(n)-1)) ^ ((a >> (n+1)) << (width+1))
    gates = []
    for a, b in prog:
        u = new()
        forbid.add(u)
        v = next(w for w in range(1, 1 << ell) if w not in forbid and w ^ u not in forbid)
        forbid.update([v, u ^ v])
        gates.append((lift(a) ^ (u << (n+1)), lift(b) ^ (v << (n+1))))
    x = 1 ^ e(n)
    for j in range(1, ell):
        gates.append((x, 1 ^ e(n+j)))
        x = e(width+len(gates)-1)
    gates.append((x, lift(out) ^ (new() << (n+1))))
    lines = [v >> 1 for a, b in gates for v in (a, b, a ^ b)]
    assert all(lines) and len(set(lines)) == 3*len(gates)
    return width, gates, e(width+len(gates)-1)


def separation_tests():
    for i in range(2200):
        n, s = R.randrange(1, 5), R.randrange(1, 8)
        prog = [(R.getrandbits(n+j+1), R.getrandbits(n+j+1)) for j in range(s)]
        if i % 2:
            prog = [(a, e(0)) for a, _ in prog]
        out = R.getrandbits(n+s+1)
        k, new, final = separate(n, prog, out)
        h = R.getrandbits(n)
        old = [evaluate(n, prog, out, x) for x in range(1 << n)]
        table = [evaluate(k, new, final, x) for x in range(1 << k)]
        assert table[:1 << n] == old and not any(table[1 << n:])
        assert sum(a ^ table[j ^ h] for j, a in enumerate(table)) == sum(
            a ^ old[j ^ h] for j, a in enumerate(old))
    print('distinct-operand embeddings passed', flush=True)


def verifier_tests():
    for u, v, w in it.product(range(2), repeat=3):
        scores = [u*v-2*u*z-2*v*z+3*z+z*w for z in (0, 1)]
        assert min(scores) == scores[u*v] == u*v*w
    for i in range(2300):
        n = R.randrange(1, 8)
        k = R.randrange(1, 7)
        def sample():
            return [R.getrandbits(n+1) for _ in range(k)]
        left, right = sample(), sample()
        if i % 3 == 0:
            right = [a ^ R.getrandbits(1) for a in left]
        def span(forms):
            return {spanvec(v, forms) >> 1 for v in range(1 << k)}
        common = span(left) & span(right)
        basis_rows = sorted(common)
        rows = [basis_rows[j] for j in basis(basis_rows)]
        assert len(rows) == rank(a >> 1 for a in left)+rank(a >> 1 for a in right)-rank(
            a >> 1 for a in left+right)
        def addr(forms, x):
            return sum(val(a, x) << j for j, a in enumerate(forms))
        tables = [[R.getrandbits(1) for _ in range(1 << k)] for _ in range(2)]
        def signs(x):
            return [(-1)**tables[j][addr(forms, x)] for j, forms in enumerate((left, right))]
        groups = [[] for _ in range(1 << len(rows))]
        for x in range(1 << n):
            groups[addr([a << 1 for a in rows], x)].append(x)
        for group in groups:
            l, r = zip(*(signs(x) for x in group))
            assert sum(l)*sum(r) == len(group)*sum(a*b for a, b in zip(l, r))
            obs = Counter((addr(left, x), addr(right, x)) for x in group)
            assert len(set(obs.values())) == 1
            assert len(obs) == len({u for u, v in obs})*len({v for u, v in obs})
    # Full affine-coset translation with an arbitrary circuit on the quotient.
    for _ in range(2000):
        n, k = R.randrange(1, 7), R.randrange(1, 7)
        rows = [R.getrandbits(n) for _ in range(k)]
        delta = R.randrange(1, 1 << k)
        base = R.getrandbits(k)
        cols = transpose(rows, n)
        inside = reduce_row(delta, cols) is not None
        piv = [delta]
        for v in cols:
            if reduce_row(v, piv) is None:
                piv.append(v)
        r = len(piv)-1
        assert r == rank(rows)-int(inside)
        decoded = [next(points(space(k, [(v << 1) ^ int(i == j) for j, v in enumerate(piv)])))
                   for i in range(len(piv))]
        prog = [(R.getrandbits(r+2+j), R.getrandbits(r+2+j)) for j in range(4)]
        out = R.getrandbits(r+6)
        def C(x):
            address = sum((((x ^ base) & w).bit_count() & 1) << j for j, w in enumerate(decoded))
            return evaluate(r+1, prog, out, address)
        old = sum(evaluate(r+1, prog, out, 2*x) ^ evaluate(r+1, prog, out, 2*x+1)
                  for x in range(1 << r))
        lifted = [base ^ spanvec(x, cols) for x in range(1 << n)]
        assert sum(C(x) ^ C(x ^ delta) for x in lifted) == old << (n-r)
    for r in range(1, 4):
        m = 1 << r
        for h in range(r+1):
            seen = {}
            for word in range(1 << m):
                record = tuple(sum(word >> j & 1 for j in range(i, m, 1 << h))
                               for i in range(1 << h))
                if record in seen:
                    other = seen[record]
                    assert other != word and h < r
                    # Any product of the two block sums survives a splice.
                    assert sum(v*v for v in record) == sum(sum(other >> j & 1 for j in range(
                        i, m, 1 << h))*v for i, v in enumerate(record))
                seen[record] = word
            assert (len(seen) == 1 << m) == (h == r)
    print('query geometry and splicing passed', flush=True)


def envelope_tests():
    from fractions import Fraction as F
    b, z = F(1010063, 10**6), F(940707, 10**6)
    assert F(9, 623) < F(2589, 1000)*F(558, 100000)
    assert -F(147, 1667) < -F(1779, 20000)+F(558, 100000)*(F(1779, 20000)+F(73, 1500))
    assert b**623 < 1 << 9 and z**1667*(1 << 147) < 1
    assert b/2+b*b*(1+z)/4 > 1
    # Independent raw sources, followed by tests on disjoint pairs.
    for r in range(1, 6):
        n = 1
        gates = [(2, 2)]*(2*r)+[(e(n+2*i), e(n+2*i+1)) for i in range(r)]
        flips = sum(1 << (2*i) for i in range(2*r))
        seq = [([], [])]
        for i in range(3*r):
            seq = [(t, u) for a, v in seq for t, u, _ in gate_step(n, gates, flips, i, a, v)]
        freq = Counter((len(t), len(u)) for t, u in seq)
        assert freq == Counter((r+v.count(1)+v.count(2), v.count(2))
                               for v in it.product(range(3), repeat=r))
    # Entropy checks for the two accounting obstructions.
    assert (5**5)**100 > (2**2*3**3)**100 << 485
    assert (3**3)**500 > (2**2)**500 << 1377
    assert (10**10)**100 > (3**3*7**7)**100 << 880
    assert (10**10)**100 < (3**3*7**7)**100 << 882
    assert 1618**100 > (1000**100 << 69) and 1618**2 < 1000*(1618+1000)
    assert 1-F(11, 25)*(1/F(69, 100)-1)/2 > F(9, 10)
    assert F(33, 100)*F(918, 1000)+F(89, 140)*F(97, 100) > F(9, 10)
    assert F(33, 100)+F(89, 140) < 1
    assert F(882, 1000)+F(31, 100)*F(3, 10) < 1
    for r in range(10, 301, 10):
        assert math.comb(r, 3*r//10)**100*2**(93*r//10) < 2**(100*r)
    # All values of fresh checks can actually occur on a single instance.
    for r in range(1, 7):
        gates = [(0, e(i)) for i in range(2*r)]
        gates.extend((e(2*r+2*j), e(2*r+2*j+1)) for j in range(r))
        flips = sum(1 << (2*i) for i in range(2*r))
        assert len({sum(evaluate(2*r, gates, e(2*r+i), x, flips) << i
                         for i in range(2*r)) for x in range(1 << (2*r))}) == 1 << (2*r)
    print('envelope obstructions passed', flush=True)


def long_scan_tests():
    # Force positive fresh rank on the low route without overriding dispatch.
    for trial in range(40):
        n, s = 3, 60
        gates, flips = [], 0
        for i in range(s-1):
            mask = R.getrandbits(i) | ((1 << (i-1)) if i else 0)
            gates.append((R.getrandbits(n+1), (mask << (n+1)) ^ R.getrandbits(n+1)))
            flips |= (1+2*R.getrandbits(1)) << (2*i)
        gates.append((e(0), e(n+s-2) ^ R.getrandbits(n+1)))
        out = R.getrandbits(n+s+1)
        before = S['low']
        assert paired(n, gates, flips, out, out) == signed_brute(n, gates, flips, out, out)
        assert S['low'] == before+2
    # Degree and dimension of small evaluation codes by full enumeration.
    for n in range(1, 5):
        for d in range(n+1):
            masks = [m for m in range(1 << n) if m.bit_count() <= d]
            words = [sum(int(x & m == m) << x for x in range(1 << n)) for m in masks]
            assert rank(words) == sum(math.comb(n, j) for j in range(d+1))
    print('long scans and evaluation spaces passed', flush=True)


if __name__ == '__main__':
    certificates()
    envelope_tests()
    structural_tests()
    verifier_tests()
    separation_tests()
    core_tests()
    raw_tests()
    circuit_tests()
    moment_tests()
    long_scan_tests()
    print('user CPU seconds', resource.getrusage(resource.RUSAGE_SELF).ru_utime,
          'peak KiB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
