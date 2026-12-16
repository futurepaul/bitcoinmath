"""Seam 26A. Linear algebra, mask sums and exposure adapted from the Seam 25A probe."""
from fractions import Fraction as F
import warnings
import itertools as it
import math
import os
import random
import resource
import sys
from collections import Counter
from functools import reduce
from operator import xor

if not __debug__ or not sys.dont_write_bytecode or "error" not in sys.warnoptions:
    raise RuntimeError("Require assertions, -W error and -B")
assert warnings.filters[0][0] == "error"
assert __debug__ and sys.dont_write_bytecode and "error" in sys.warnoptions
assert len(os.sched_getaffinity(0)) == 1 and os.nice(0) >= 10
assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1024**3
R = random.Random(260426)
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



def cyclic(n, triples):
    """Independent unoptimized dual oracle for the inherited cyclic primitive."""
    m = len(triples)
    rows = list(it.chain(*triples))
    eq = [add(e(i) for i, v in enumerate(rows) if v & e(j)) for j in range(n)]
    flat = space(3*m, eq)
    assert flat[0] == 3*m-rank(v >> 1 for v in rows)
    total = 0
    for w in points(flat):
        term = (-1)**add((w >> i & 1)*(v & 1) for i, v in enumerate(rows))
        for i in range(m):
            z = (w >> (3*i)) & 7
            term *= (2, 1, 0, 1, 0, 1, 0, -1)[z]
        total += term
    count = div(total << n, 1 << (2*m))
    assert count == sum(all(val(z, x) == val(a, x)*val(b, x) for z, a, b in triples)
                        for x in range(1 << n))
    return count, flat[0]


def evaluate(n, gates, out, x, flips=0):
    for i, (a, b) in enumerate(gates):
        u = val(a, x) ^ (flips >> (2*i) & 1)
        v = val(b, x) ^ (flips >> (2*i+1) & 1)
        x |= u*v << (n+i)
    return val(out, x) ^ (flips >> (2*len(gates)) & 1)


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

EPS, NU, MU = F(48547, 10**6), F(148041, 10**5), F(6193, 10**6)
DEL, SAVE = F(1779, 20000), 1-2*EPS
B0, A0, L1, L2 = F(2777, 4000), F(16, 5), F(5922, 10000), F(3307, 10000)
B, Z, T = [F(x, 10**7) for x in (10107046, 9407620, 9961318)]


def exchange(cols, live, I):
    """J0 extends both ends of a disjoint independent pair to information sets."""
    extra = [j for j in range(len(cols)) if live >> j & 1 and j not in I]
    second = [extra[i] for i in basis(cols[j] for j in extra)]
    order = second+I
    common = [order[i] for i in basis(cols[j] for j in order) if i >= len(second)]
    first = [i for i in I if i not in common]
    assert len(first) == len(second)
    assert rank(cols[j] for j in common+second) == len(I)
    assert len(set(first+second+common)) == len(I)+len(second)
    return common, first, second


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

    c, first, second = exchange(C, live, I)
    r = len(first)
    g = rank(v & live for v in common)
    S['exchange rank'] += r
    S['irrelevant characters'] += f-g
    X = l+f+B0*g
    Y = q+len(J)+len(c)*L1+r*L2
    V = l+f-q+len(c)*L1+r*L2
    budget = (A0*X+min(Y, V))/(1+A0)
    assert budget <= (1-EPS)*m+NU*f-SAVE*dead-A0*B0*(f-g)/(1+A0)-(L1-L2)*r/(1+A0)
    cut = math.ceil((X-Y)/((1+A0)*(1-B0))) if Y <= V else 0
    if mode:
        cut = l+1 if mode == 'guess' else 0
    total = tries = 0
    tc = transpose(full, m)
    tried = set()  # diagnostic only
    for side, wing in enumerate((first, second)):
        info = c+wing+J
        for i, j in it.product(range(len(c)+1), range(r+1)):
            if i+2*j >= cut:
                continue
            for z, w0 in it.product(it.combinations(c, i), it.combinations(wing, j)):
                for rest in range(1 << len(J)):
                    v = sum(1 << pos for pos in c+wing if pos not in z+w0)
                    v ^= spanvec(rest, [1 << i for i in J])
                    flat = space(len(info), [(tc[i] << 1) ^ ((base ^ v) >> i & 1) for i in info])
                    assert flat is not None and flat[0] == 0
                    t = base ^ spanvec(next(points(flat)), full)
                    tries += 1

                    if side and sum(1-(t >> h & 1) for h in c+first+first) < cut:
                        S['duplicate'] += 1
                        continue
                    assert t not in tried
                    tried.add(t)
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

    expected = {base ^ spanvec(j, full) for j in range(1 << len(full))}
    assert {t for t in expected if l-(t & live).bit_count() < cut} <= tried <= expected
    if cut:
        assert tries <= 4*(1 << math.ceil(Y+A0*(1-B0)*cut))
    else:
        assert not tries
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

    if cut <= l:
        for h in range(1 << f):
            lin = init ^ (target << (n+1)) ^ spanvec(h, penalties)
            lam = [(c1 >> i & 1) ^ (cols[i] << (n+1)) for i in range(m)]
            total += visit(m-1, base ^ spanvec(h, common), lam, [], lin, [], 0, l)
    S['both streams'] += bool(tries and visits)
    if mode is None:

        assert max(tries, max(visits.values(), default=0)) <= 1 << (math.ceil(budget)+4)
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
    assert F(23210, 28371)*(20000+8371) == 31581-8371
    phi = F(161804, 100000)
    assert 1+1/phi < phi and phi**4000 < 1 << 2777
    y = F(507543, 1000000)
    t = A0*(1-B0)
    assert t == F(1223, 1250) and y**1250*(1 << 1223) > 1
    for w, L in [(y, L1), (y*y, L2)]:
        assert (1+w)**L.denominator < 1 << L.numerator
    assert (1-L1)/(2*(1+A0)) >= EPS and 1-EPS+B0*A0/(1+A0) < NU
    assert (L1-L2)/(1+A0) > F(62, 1000)
    assert 0 < EPS < F(1, 2) and 0 < DEL < 1 and 0 < MU < 1 and t < 1
    for exp, hi, u in [(MU*(1+NU), F(71, 4622), B), (-DEL+MU*(DEL+EPS), -F(265, 3008), Z),
                       (-SAVE*MU, -F(25, 4471), T)]:
        assert exp < hi and u**hi.denominator > F(2)**hi.numerator
    assert B/2+B*B*(Z+T)/4 < 1 and B*(1+Z)/2 < 1 and Z < T < 1
    gamma = 1-MU*EPS
    assert gamma == F(999699348429, 10**12) < F(19993991891, 20000000000)
    assert 1/gamma > F(100030074, 10**8)
    for l, b, f in it.product(range(6), repeat=3):
        for q, j in it.product(range(l+1), range(b+1)):
            for r, g in it.product(range(min(q, l-q)+1), range(min(f, q)+1)):
                X = l+f+B0*g
                H = (q-r)*L1+r*L2
                Y, V = q+j+H, l+f-q+H
                bill = (A0*X+min(Y, V))/(1+A0)
                assert (Y <= V) == (2*q+j <= l+f)
                assert bill <= (1-EPS)*l+EPS*b+NU*f-(A0*B0*(f-g)+(L1-L2)*r)/(1+A0)
                if Y <= V:
                    M = math.ceil((X-Y)/((1+A0)*(1-B0)))
                    assert M >= 0 and max(Y+A0*(1-B0)*M, X-(1-B0)*M) <= bill+1
    for i in range(400):
        n, m = R.randrange(7), R.randrange(5)
        cyclic(n, [tuple(R.getrandbits(n+1) for _ in range(3)) for _ in range(m)])
    print('certificates and independent dual checks passed', flush=True)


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
        for flips in range(4):
            verify(2, gates, flips, o, 'all one', audit=True)
    for a, b, c, d in it.product(range(4), range(4), range(8), range(8)):
        for flags in range(16):
            verify(1, [(a, b), (c, d)], flags, e(2), 'all two', audit=True)
    for i in range(1100):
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
        flips = R.getrandbits(2*s+1)
        if i % 3 == 0:
            h = R.getrandbits(n)
            flips = sum(((a & (h << 1)).bit_count() & 1) << j
                        for j, a in enumerate(list(it.chain(*gates))+[o]))
            assert all(evaluate(n, gates, o, x, flips) == evaluate(n, gates, o, x ^ h)
                       for x in range(1 << n))
        other = R.getrandbits(n+s+1) if i % 3 == 1 else o
        verify(n, gates, flips, o, 'random', other, True)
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


def ids(x):
    return [b.bit_length()-1 for b in bits(x)]


def structural(n, prog, K, stop, seals, controls):
    """Initial subprogram [0,stop), then linearized gates and unpinned gates."""
    masks = [[v >> (n+1) for v in row] for row in prog]
    children = [[[j for j in ids(r) if j not in seals] for r in pair] for pair in masks[:stop]]
    fan = Counter(it.chain.from_iterable(it.chain.from_iterable(children)))
    assert max(fan.values(), default=0) <= 1
    carry, sizes, excess, bypass, eq = [], [], [], {}, []
    tax = 0
    data = [wires(n, prog, x) for x in range(1 << n)]
    def cur():
        return list(points(space(n, eq)))
    def deg(v):
        return degree([val(v, data[x]) for x in cur()])
    def pin(v, w):
        d, f = space(n, eq)
        a = [val(v, data[x]) for x in points((d, f))]
        assert degree(a) <= 1
        h = a[0] ^ val(v, data[w])
        for k in range(d):
            if a[0] ^ a[1 << k]:
                h ^= e(f.index(e(k))-1)
        eq.append(h)
        assert w in cur()
    def seal(i):
        if i in bypass:
            for j in children[i][bypass[i]]:
                seal(j)
        elif carry[i]:
            collapse(i, True)
        assert deg(e(n+i)) <= 1
    def collapse(i, sealing):
        nonlocal tax
        left, right = [set().union(*(carry[j] for j in part)) for part in children[i]]
        assert not left & right
        M = left | right | {i}
        if not sealing and len(M) <= K:
            return M
        k = int(len(left) > len(right))
        side = right if k else left
        a = prog[i][k]
        w = next((x for x in cur() if not val(a, data[x])), None)
        if w is None:
            S['seal bypass' if sealing else 'ordinary bypass'] += 1
            if not sealing:
                bypass[i] = 1-k
                return left if k else right
            for j in children[i][1-k]:
                seal(j)
        else:
            for j in sorted(side):
                pin(prog[j][0], w)
                assert deg(e(n+j)) <= 1
            pin(a, w)
            assert deg(e(n+i)) == 0
            if not sealing:
                assert len(M) > K
                tax += len(M) % 2
        return set()
    for i in range(stop):
        sizes.append(1+sum(sizes[j] for part in children[i] for j in part))
        def credit(part):
            return sum(sizes[j] for j in part if sizes[j] <= K)
        v = max([1]+[sum(excess[j] for j in a)-1-credit(b) for a, b in
                     (children[i], children[i][::-1])])
        if sizes[i] <= K:
            v -= (v-sizes[i]) % 2
        excess.append(v)
        carry.append(collapse(i, i in seals))
        assert deg(e(n+i)) <= (1 if i in seals else K+1)
    J = sum(excess[i] for i in seals)
    assert tax*(K+1+K%2) <= stop and 2*len(eq) <= stop+J+tax
    before = space(n, eq)[0]
    pivots = []
    levels = [0]*stop
    for i in range(stop, len(prog)):
        a, b = prog[i]
        h = max([0]+[levels[j] for row in masks[i] for j in ids(row)])
        if i in controls:
            v = controls[i]
            assert v in (a, b, a ^ b) and set(ids(v >> (n+1))) <= seals
            pivots.append(v >> 1)
            pin(v, cur()[0])
            assert deg(v) == 0
            S['controlled'] += 1
        else:
            h += 1
        levels.append(h)
        assert deg(e(n+i)) <= (K+1)*(1 << h)
    assert before-space(n, eq)[0] <= rank(pivots)
    S['structural'] += 1
    return J, rank(pivots), n-space(n, eq)[0]


def structure():
    for i in range(700):
        n, s = R.randrange(7), R.randrange(14)
        g = [tuple(R.getrandbits(n+j+1) for _ in range(2)) for j in range(s)]
        if i % 2:
            g = [(R.choice([1, a]), b) for a, b in g]
        uses = Counter(j for a in it.chain(*g) for j in ids(a >> (n+1)))
        seals = {j for j in uses if uses[j] >= 2}
        choices, ext = {}, []
        for j in range(R.randrange(6)):
            v = R.getrandbits(n+s+j+1)
            if R.randrange(4):
                t = R.getrandbits(n+1) ^ add(e(n+x) for x in seals if R.randrange(2))
                choices[s+j] = t
                ext.append(R.choice([(t, v), (v, t), (v, v ^ t)]))
            else:
                ext.append((v, R.getrandbits(n+s+j+1)))
        structural(n, g+ext, R.randrange(1, 6), s, seals, choices)
    for w in range(3, 13):
        leaves = [(e(j % 5), e((j+1) % 5)) for j in range(2*w)]
        a, b = [add(e(5+j) for j in group) for group in (range(w), range(w, 2*w))]
        j, _, _ = structural(5, leaves+[(a, b)], 1, 2*w+1, {2*w}, {})
        assert j == 1 < w-1
        chain = leaves[:w]+[(1, a)]
        for k in range(w+1, 2*w+1):
            chain.append((1, e(5+k-1) ^ (e(5+k-2) if k > w+1 else 0)))
        controls = {i: 1 for i in range(w, 2*w+1)}
        assert structural(5, chain, 1, w, set(), controls) == (0, 0, 0)
    for b in range(2, 5):
        q = [(e(i), e(b+i)) for i in range(b)]
        z = add(e(2*b+j) for j in range(b))
        assert structural(2*b, q+[(1, z)], 1, b+1, {b}, {}) == (b-1, 0, b)
        assert rank([1 << ((i+b) % (2*b)) for i in range(2*b)]) == 2*b
    assert S['seal bypass'] and S['ordinary bypass'] and S['controlled']
    print('structural restrictions', S['structural'], flush=True)


def multiply(a, b):
    return add(1 << (i | j) for i in ids(a) for j in ids(b))


def truncation(a, d, j):
    assert a.bit_length() <= 1 << d
    return add(1 << i for i in ids(a) if i.bit_count() > j)


def dense_bound():
    # Distribution of the top quadratic part, including collisions.
    for d in range(1, 6):
        one = Counter()
        linear = [add(1 << (1 << j) for j in ids(i)) for i in range(1 << d)]
        for a, b in it.product(linear, repeat=2):
            one[truncation(multiply(a, b), d, 1)] += 1
        dist = Counter({0: 1})
        for b in range(1, 4):
            nxt = Counter()
            for i, j in it.product(dist, one):
                nxt[i ^ j] += dist[i]*one[j]
            dist = nxt
            assert sum(dist.values()) == 1 << (2*b*d)
            assert max(dist.values()) == dist[0] <= 1 << (b*d+4*b*b)
            if d <= 4:
                for w in range(1 << math.comb(d, 2)):
                    mask = sum(1 << k for i, k in enumerate(j for j in range(1 << d)
                               if j.bit_count() == 2) if w >> i & 1)
                    assert sum((-1)**((mask & z).bit_count() % 2)*t for z, t in dist.items()) >= 0
    for j in range(1, 5):
        for case in range(45):
            d = j+3
            q = (1 << j)-1
            a = 1 << q
            for k in range(1 << d):
                if k.bit_count() <= j and k != q and R.randrange(2):
                    a ^= 1 << k
            # Elementary shear kills the parts replacing one pivot coordinate.
            images = [1 << (1 << i) for i in range(d)]
            for i, h in it.product(range(j), range(j, d)):
                if a >> (q ^ (1 << i) ^ (1 << h)) & 1:
                    images[i] ^= images[h]
            new = add(reduce(multiply, (images[i] for i in ids(k)), 1) for k in ids(a))
            assert new >> q & 1
            assert all(not (new >> (q ^ (1 << i) ^ (1 << h)) & 1)
                       for i, h in it.product(range(j), range(j, d)))
            for _ in range(4):
                gram = add(1 << i for i in range(1 << d) if i.bit_count() == 2 and R.randrange(2))
                top = multiply(new, gram)
                inside = add(1 << i for i in ids(gram) if i <= q)
                known = multiply(new, inside)
                for u, v in it.combinations(range(j, d), 2):
                    z = (1 << u) | (1 << v)
                    assert ((top ^ known) >> (z | q) ^ gram >> z) & 1 == 0
            assert rank(truncation(multiply(a, 1 << (1 << i)), d, j) for i in range(d)) >= d-j
    for D, b, d in it.product(range(2, 8), range(5), (1000, 2000)):
        n = d**3
        C = 8*b*b+(b+1)*D+D+4
        h = (b+1)*d
        X = D*h
        t = X+((d+1)*n+X)//(h-C-1)+1
        assert h > C+1 and t > X and (d+1)*n+t+(C-h)*(t-X) < 0
        assert (2*b+1)*t+t == 2*(b+1)*t
        assert (b+1)*(t-1) >= n-d
    print('filtered-degree and Gram audits passed', flush=True)


def walsh(a):
    b = a[:]
    for i in range(len(a).bit_length()-1):
        for j in range(len(a)):
            if not j & (1 << i):
                k = j | (1 << i)
                b[j], b[k] = b[j]+b[k], b[j]-b[k]
    return b


def interval(left, right, labels, d, xors):
    assert len(left) == len(labels) == len(right)
    ell = 0
    hi = 0
    exact = 0
    n = len(labels)
    counts = [Counter(labels)]
    counts.extend(Counter(h for h, b in zip(labels, a) if b) for a in (left, right))
    for hist in counts:
        freq = [sum((-1)**((mask & h).bit_count() & 1)*v for h, v in hist.items())
                for mask in range(1 << d)]
        assert walsh(freq) == [hist[h] << d for h in range(1 << d)]
    cost = 0
    for h in range(1 << d):
        m, a, b = [c[h] for c in counts]
        if xors[h]:
            b = m-b
        lo = abs(a-b)
        up = min(a+b, 2*m-a-b)
        err = min(a, m-a, b, m-b)
        assert up-lo == 2*err
        v = sum(left[i] ^ right[i] ^ xors[h] for i in range(n) if labels[i] == h)
        assert lo <= v <= up and (v-lo) % 2 == 0
        ell += lo
        hi += up
        exact += v
        cost += err
    assert hi-ell == 2*cost and abs(ell+hi-2*exact) <= 2*cost
    return F(ell, n), F(hi, n)


def capp():
    g = F(23210, 28371)
    assert g*F(11, 10)+2*F(1, 25) < F(981, 1000)
    for m in range(9):
        for a, b in it.product(range(m+1), repeat=2):
            vals = {(x ^ ((1 << a)-1)).bit_count() for x in range(1 << m) if x.bit_count() == b}
            assert vals == set(range(abs(a-b), min(a+b, 2*m-a-b)+1, 2))
    for _ in range(240):
        n, d = R.randrange(6), R.randrange(5)
        gates = [tuple(R.getrandbits(n+1+i+1) for _ in range(2)) for i in range(6)]
        f, h = R.getrandbits(n+8), R.getrandbits(n+8)
        rows = [R.getrandbits(n+8) for _ in range(d)]
        words = [[wires(n+1, gates, (x << 1) ^ j) for x in range(1 << n)] for j in range(2)]
        labels = [sum(val(r, x) << j for j, r in enumerate(rows)) for x in words[0]]
        actual = [[val(f, x) for x in table] for table in words]
        left = [a ^ val(h, x) for a, x in zip(actual[0], words[0])]
        # Make the two dephasers differ by a known label function.
        dif = [R.randrange(2) for _ in range(1 << d)]
        right = [b ^ val(h, x) ^ dif[u] for b, x, u in zip(actual[1], words[0], labels)]
        lo, hi = interval(left, right, labels, d, dif)
        assert lo <= F(sum(a ^ b for a, b in zip(*actual)), 1 << n) <= hi
    assert interval([0, 0, 0, 1], [0, 1, 0, 0], [0, 0, 1, 1], 1, [0, 0]) == (F(1, 2),)*2
    for b in range(1, 6):
        dot = lambda x: ((x >> b) & x).bit_count() % 2
        xs = list(range(1 << (2*b)))
        assert all(abs(w) == 1 << b for w in walsh([(-1)**dot(x) for x in xs]))
        for k in range(b+1):
            for t in range(b-k+1):
                label = [(x >> k & ((1 << t)-1)) ^ ((x >> (b+k) & ((1 << t)-1)) << t) for x in xs]
                v = [dot(x) ^ (((x >> b) & x & ((1 << k)-1)).bit_count() & 1) for x in xs]
                lo, hi = interval(v, v, label, 2*t, [0]*(1 << (2*t)))
                assert lo == 0 and hi == 1-F(2)**(k+t-b)
        for _ in range(25):
            k, d = R.randrange(b+1), R.randrange(5)
            gates = [tuple(R.getrandbits(2*b+j+1) for _ in range(2)) for j in range(k)]
            f = R.getrandbits(2*b+k+1)
            forms = [R.getrandbits(2*b+k+1) for _ in range(d)]
            cnt = Counter()
            for x in xs:
                y = wires(2*b, gates, x)
                cnt[sum(val(a, y) << i for i, a in enumerate(forms))] += (-1)**(dot(x) ^ val(f, y))
            assert F(sum(map(abs, cnt.values())), len(xs))**2 <= F(2)**(2*k+d-2*b)
    print('additive intervals and sharp bias tests passed', flush=True)


def margins(V, a, b):
    assert len(V) % (a*b) == 0
    return tuple(sum(V[z+i*b:z+(i+1)*b]) for z in range(0, len(V), a*b) for i in range(a)), tuple(
        sum(V[z+j:z+a*b:b]) for z in range(0, len(V), a*b) for j in range(b))


def graphic(r, c):
    return (all(0 <= i <= len(c) for i in r) and all(0 <= j <= len(r) for j in c)
            and sum(r) == sum(c) and all(sum(sorted(r, reverse=True)[:k]) <=
            sum(min(k, j) for j in c) for k in range(len(r)+1)))


def sparse(V, a, b):
    r, c = margins(V, a, b)
    W = [0]*len(V)
    for k in range(len(V)//(a*b)):
        z = k*a*b
        for i in range(1, a):
            W[z+i*b] = r[a*k+i]
        for j in range(1, b):
            W[z+j] = c[b*k+j]
        W[z] = r[a*k]-sum(W[z+1:z+b])
    assert margins(W, a, b) == (r, c)
    return W


def project(V, a, b):
    r, c = margins(V, a, b)
    return [F(r[x//b], b)+F(c[x//(a*b)*b+x % b], a)-
            F(sum(V[z:z+a*b]), a*b) for x in range(len(V)) for z in [x//(a*b)*(a*b)]]


def matrix_project(M, a, b):
    return list(map(list, zip(*(project(col, a, b) for col in zip(*(project(row, a, b) for row in M))))))


def complete(M, b):
    A = [list(r) for r in M]
    for i, row in enumerate(A):
        row[i] = row[i ^ 1]+row[i ^ b]-row[i ^ 1 ^ b]
    return A


def functional(M, L, A, V):
    return (sum(L[i]*x for i, x in enumerate(V))+sum(x*y*A[i][j] for i, x in enumerate(V)
            for j, y in enumerate(V))+sum(r[i]-A[i][i] for i, r in enumerate(M)))


def grid_audit():
    for a, b in ((2, 2), (2, 3), (3, 3), (3, 4)):
        real = {margins(v, a, b) for v in it.product(range(2), repeat=a*b)}
        for r, c in it.product(it.product(range(b+1), repeat=a), it.product(range(a+1), repeat=b)):
            assert ((r, c) in real) == graphic(r, c)
    for case in range(95):
        a, b = (2, 2) if case % 3 == 0 else (2, 4)
        n = 8
        mat = [[R.randrange(-2, 3) for _ in range(n)] for _ in range(n)]
        M = [[mat[i][j]+mat[j][i] for j in range(n)] for i in range(n)]
        L = [R.randrange(-2, 3) for _ in range(n)]
        if case % 2:
            M, L = matrix_project(M, a, b), project(L, a, b)
            for i in range(n):
                M[i][i] += i-3
        A = complete(M, b)
        H, G = matrix_project(A, a, b), project(L, a, b)
        exact = A == H and L == G
        assert exact == (all(project(row, a, b) == row for row in A) and G == L)
        norm = n*sum((x-y)**2 for x, y in zip(L, G))
        norm2 = n*n*sum((x-y)**2 for row, v in zip(A, H) for x, y in zip(row, v))
        distinct = {}
        invariant = True
        for V in it.product((1, -1), repeat=n):
            key = margins(V, a, b)
            value = functional(M, L, M, V)
            invariant &= distinct.setdefault(key, value) == value
            assert value == functional(M, L, A, V)
            W = sparse(V, a, b)
            # Keep the constant of A even when H has a different diagonal.
            pred = functional(A, G, H, W)-sum(A[i][i]-H[i][i] for i in range(n))
            pred += sum(M[i][i]-A[i][i] for i in range(n))
            assert (pred-value)**2 <= 2*(norm+norm2)
            if exact:
                assert pred == value
        assert invariant == exact
        S['invariant' if exact else 'sensitive'] += 1
    assert min(S['invariant'], S['sensitive']) > 0
    print('grid necessity, sufficiency and projection checks', S['invariant'], S['sensitive'], flush=True)


def histogram(values):
    out = Counter()
    for x in values:
        out[x] += 1
    return out


def affine_pair_tests():
    # Independent seeds can be singular. Compute on a sparse signed vector, including zero rows.
    for i in range(300):
        r, m = R.randrange(7), R.randrange(5)
        a, b = [[R.getrandbits(r+1) for _ in range(m)] for _ in range(2)]
        x, y = [[sum(val(v, t) << j for j, v in enumerate(row)) for t in range(1 << r)]
                for row in (a, b)]
        common = set(spanvec(k, a) >> 1 for k in range(1 << m)) & set(
            spanvec(k, b) >> 1 for k in range(1 << m))
        co = sorted(common)
        basis0 = [co[j] for j in basis(co)]
        h = len(basis0)
        assert 1 << h == len(common)
        assert h == rank(v >> 1 for v in a)+rank(v >> 1 for v in b)-rank(v >> 1 for v in a+b)
        V = [R.randrange(-5, 6) if R.randrange(3) == 0 else 0 for _ in range(1 << m)]
        if m >= 2 and i % 2:
            V = sparse([R.choice((-1, 1)) for _ in range(1 << m)], 2, 2)
        records = []
        for row, image in ((a, x), (b, y)):
            nums = Counter()
            labels = {}
            for t, p in enumerate(image):
                label = sum(((t & v).bit_count() % 2) << j for j, v in enumerate(basis0))
                assert labels.setdefault(p, label) == label
            assert len(set(histogram(labels.values()).values())) == 1
            for p in labels:
                if V[p]:
                    nums[labels[p]] += V[p]
            records.append(nums)
        A, B1 = records
        got = sum(A[z]*B1[z] for z in A.keys() & B1.keys())
        assert F(got << h, len(set(x))*len(set(y))) == F(sum(V[p]*V[q] for p, q in zip(x, y)), len(x))
        joint = histogram(zip(x, y))
        assert len(set(joint.values())) == 1
        assert len(joint) == 1 << rank(v >> 1 for v in a+b)
        assert all(joint[p, q] == F((1 << (r+h)), len(set(x))*len(set(y))) *
                   (not any(((t ^ t1) & v).bit_count() % 2 for v in basis0))
                   for p, t in {v: j for j, v in enumerate(x)}.items()
                   for q, t1 in {v: j for j, v in enumerate(y)}.items())
    for m in range(2, 8):
        rows = [x for x in range(1 << m) if 1 <= x.bit_count() <= 2]
        for u, v in it.permutations(range(1, 1 << m), 2):
            visible = [w for w in range(1 << m) if (w & u).bit_count() % 2 and (w & v).bit_count() % 2]
            assert len(visible) == 1 << (m-2) and set(visible) & set(rows)
            if m >= 7:
                assert set(visible)-set(rows)
                S['quadratic escape'] += 1
        assert len(rows) == m*(m+1)//2
    # Two independent packs of full-overlap Walsh observables, no common invisible direction.
    for m in range(2, 6):
        n = 1 << m
        b = 1 << (m//2)
        a = n//b
        basis1 = [[(-1)**((x & (1 << j)).bit_count()) for x in range(n)] for j in range(m)]
        assert all(project(v, a, b) == v for v in basis1)
        assert len({tuple(v[x] for v in basis1) for x in range(n)}) == n
        M = [[sum(w[i]*w[j] for w in basis1) for i in range(n)] for j in range(n)]
        assert matrix_project(M, a, b) == M
    assert F(83, 100)*28371 > F(101, 100)*23210
    assert F(28371, 23210) > F(122, 100)
    print('affine fibers, visibility and signed examples passed', flush=True)


def local_identities():
    for j in (2, 3):
        for y in it.product(range(2), repeat=5):
            u = sum(y) % 2
            t = sum(y)+u
            w = lambda x: j if x == 0 else 1
            r = w(1-u)*(j**3+j+(j-j**3)*(-1)**math.comb(t, 2))
            r += 2*(j**4-1)*(len(set(y)) == 1)*(-1)**y[0]*w(y[0])
            assert r == 2*math.prod(map(w, y))
    assert walsh([2, 1]) == [3, 1] and walsh([2, 0, 1, 1]) == [4, 2, 0, 2]
    assert walsh([1, 1, 1, 0]) == [3, 1, 1, -1]
    assert walsh([int(i & 1 == (i >> 1 & 1)*(i >> 2)) for i in range(8)]) == [4, 2, 0, 2, 0, 2, 0, -2]
    for a, b, u, v in it.product(range(2), repeat=4):
        assert a*b == (a ^ b ^ 1)*b
        assert 2*a*b == a+b-(a ^ b)
        d = a*b ^ (a ^ u)*(b ^ v)
        assert d == v*a ^ u*b ^ u*v
        if u or v:
            assert a*b == d*(a if u else b)
        assert sum((-1)**(x*y+x*u+y*v) for x, y in it.product(range(2), repeat=2)) == 2*(-1)**(u*v)
        z = a*b-2*a*v-2*b*v+3*v+v*u
        assert z >= a*b*u and (v != a*b or z == a*b*u)
    for dim in range(8):
        for _ in range(25):
            # Common zeros of a list of total degree strictly below ambient dimension.
            n = dim+1
            degrees = [1]*dim
            if dim > 1:
                degrees = [2]+degrees[2:]
            polys = [[i for i in range(1, 1 << n) if i.bit_count() <= d and R.randrange(2)] for d in degrees]
            zeros = sum(all(not (sum(x & i == i for i in p) % 2) for p in polys) for x in range(1 << n))
            assert zeros >= 2 and zeros % 2 == 0
    print('local identities, parity and routing charges passed', flush=True)


def sharp_controls():
    for b in range(1, 6):
        ways = [1]+[0]*b
        for d in range(1, 36):
            # Extend a mutually orthogonal list within or outside its existing span.
            ways = [(ways[r] << r)+(ways[r-1]*((1 << (2*b-r+1))-(1 << (r-1))) if r else 0)
                    for r in range(b+1)]
            assert 0 < sum(ways) <= 1 << (4*b*b+b*d)
            if d > 4*b:
                assert sum(ways) < 1 << (2*b*d)
        d, n = 100, 10000
        r = (d+1)*n//(b*d-4*b*b)+1
        assert (d+1)*n+(4*b*b-b*d)*r < 0 and b*r > n-d
        t = 4
        chain = [(e(i % 3), e((i+1) % 3)) for i in range(t*b)]
        chain.extend((1, sum(e(3+j) for j in range(i*b, (i+1)*b))) for i in range(t))
        init = len(chain)
        for j in range(2*t):
            old = e(3+len(chain)-1) if j else 0
            chain.append((e(j % 3), old ^ e(3+t*b+j//2)))
        fan = Counter(j for v in it.chain(*chain) for j in ids(v >> 4))
        assert max(fan.values()) == 2 and sum(v == 2 for v in fan.values()) == t
        J, a, c = structural(3, chain, 1, t*b, set(), {i: chain[i][0] for i in range(t*b, init+2*t)})
        assert J == 0 and c <= a <= t and t*b+J+2*a <= len(chain)+t
        balanced = []
        for j in range(t):
            prev = e(3+len(balanced)-1) if j else 0
            sides = []
            for i in range(2):
                sides.append(prev ^ sum(e(3+len(balanced)+h) for h in range(b)))
                balanced += [(e(i), e(2))]*b
            balanced.append(tuple(sides))
        roots = set(range(2*b, len(balanced)-1, 2*b+1))
        assert structural(3, balanced, 1, len(balanced), roots, {})[0] == t-1
        assert F(2*(2*3+1), 2*3+2) == F(7, 4)
        even = []
        for i in range(b):
            even.extend([(e(0), e(1)), (e(2), e(3+2*i))])
        even.append((1, sum(e(4+2*i) for i in range(b))))
        assert structural(3, even, 2, len(even), {2*b}, {})[0] == 1
    for n in range(2, 8):
        # The last prefix output ignores the low bit, so the exposed map is injective.
        tail = [R.getrandbits(1) for _ in range(1 << (n-1))]
        assert len({x ^ tail[x >> 1] for x in range(1 << n)}) == 1 << n
    for r in range(1, 6):
        rows = [0]+[1]*(2*r)+[3 << (1+2*i) for i in range(r)]
        cols = transpose(rows, len(rows))
        live = (1 << len(rows))-2
        I = [i+1 for i in basis(cols[1:])]
        assert len(I) == r and len(exchange(cols, live, I)[1]) == r
        n = len(rows)
        chain = [0]+[1 << j for j in range(n-1)]
        cols = transpose(chain, n)
        assert not exchange(cols, live, list(range(1, n-1)))[1]
    print('graph equation thresholds and extremal shapes passed', flush=True)


def signed_lists():
    # Affine lists as equations. Compute norm via intersections, average via translations.
    for t in range(85):
        n = 3
        rows = [[R.getrandbits(n+1) for _ in range(R.randrange(4))] for _ in range(4)]
        weights = [F(R.randrange(-4, 5), R.randrange(1, 5)) for _ in rows]
        def vector(terms):
            return [sum((v for v, eq in terms if not any(val(z, x) for z in eq)), F(0)) for x in range(1 << n)]
        def norm(terms):
            ans = 0
            for (a, e0), (b, e1) in it.product(terms, repeat=2):
                f = space(n, e0+e1)
                if f is not None:
                    ans += a*b*(1 << f[0])
            return ans
        def average(terms, shift):
            out = []
            for v, eq in terms:
                h = next((z for z in eq if val(z & ~1, shift)), None)
                if h is None:
                    out.append((v, eq))
                else:
                    out.append((v/2, [z ^ h if val(z & ~1, shift) else z for z in eq]))
            return out
        terms = list(zip(weights, rows))
        V = vector(terms)
        x, y = average(terms, 1), average(terms, 2)
        proj = x+y+[(-v, eq) for v, eq in average(x, 2)]
        residual = terms+[(-v, eq) for v, eq in proj]
        assert vector(proj) == project(V, 2, 2)
        assert norm(residual) == sum(z*z for z in vector(residual))
    # An independent pair of half-spaces implements each product of Walsh coefficients.
    n = 7
    size = 1 << n
    freqs = [w for w in range(1, size) if w.bit_count() <= 2]
    assert size//4 > len(freqs)
    for w in (1, 3, 7, 15, 31):
        V = [(-1)**((w & x).bit_count() % 2) for x in range(size)]
        co = [F(sum(z*(-1)**((u & x).bit_count() % 2) for x, z in enumerate(V)), size) for u in freqs]
        assert sum(t*t for t in co) == int(w in freqs)
        assert sum(co) == int(w in freqs)
    # Outside the two directions, affine terms can still cancel exactly in an aggregate.
    chars = [[(-1)**((x & w).bit_count() % 2) for x in range(8)] for w in (1, 2, 3)]
    A, _, C = chars
    assert project(C, 2, 2) != C
    mats = [[[x*y for x in v] for y in v] for v in ([a+c for a, c in zip(A, C)],
            [a-c for a, c in zip(A, C)], C)]
    full = [[mats[0][i][j]+mats[1][i][j]-2*mats[2][i][j] for j in range(8)] for i in range(8)]
    assert matrix_project(full, 2, 2) == full and matrix_project(mats[2], 2, 2) != mats[2]
    assert full == [[2*x*y for x in A] for y in A]
    for n in range(1, 5):
        for case in range(12):
            clauses = [[(R.randrange(n), R.randrange(2)) for _ in range(R.randrange(4))]
                       for _ in range(R.randrange(6))]
            accepted = [all(any((x >> i & 1) == b for i, b in clause) for clause in clauses)
                        for x in range(1 << n)]
            forbidden = [sum(1 << x for x in points(space(n, [e(i) ^ b ^ 1 for i, b in clause])))
                         for clause in clauses]
            allowed = {v.bit_count() for v in range(1 << (1 << n)) if not any(v & h for h in forbidden)}
            assert allowed == set(range(sum(accepted)+1))
    print('signed affine list operations and threshold embedding passed', flush=True)



def projection_mass():
    # Exact laws for (5). Use a quotient by the affine-shift image, so no sampling
    # of the second operand or its target is needed. The first operand is fixed.
    for j in (1, 2, 3):
        d = j+4
        b = 1
        A = (1 << ((1 << j)-1)) ^ (1 << (((1 << j)-1) ^ 1 ^ (1 << j))) ^ 1
        if j >= 2:
            A ^= 1 << (((1 << j)-1) ^ 3 ^ (3 << j))
        def top(w):
            return truncation(multiply(A, w), d, j)
        forms = [add(1 << (1 << v) for v in ids(mask)) for mask in range(1 << d)]
        affine = {top(w) for w in forms}
        assert len(affine) >= 1 << (d-j)
        piv = [top(1 << (1 << i)) for i in range(d)]
        red = {}
        for z in piv:
            while z:
                i = z.bit_length()
                if i not in red:
                    red[i] = z
                    break
                z ^= red[i]
        def quotient(z):
            for i in sorted(red, reverse=True):
                if z >> (i-1) & 1:
                    z ^= red[i]
            return z
        assert {quotient(z) for z in affine} == {0}
        fixed = 1 << ((1 << d)-1)
        dist = Counter(quotient(top(multiply(x, y) ^ fixed)) for x, y in it.product(forms, repeat=2))
        maxmass = F(max(dist.values()), len(affine) << (2*d))
        cap = F(2)**(4*b*b-(b+1)*(d-j))
        assert 0 < maxmass <= cap < 1 and len(dist) > 1
    # Check the projected spans and low-rank exceptions on actual root traces.
    for b, D in it.product((0, 1, 2), (2, 3, 4)):
        d = 5
        H = (b+1)*d
        for z in range(14):
            active = []
            exceptions = 0
            for i in range(20):
                def raw():
                    return R.randrange(2) ^ add(1 << (1 << k) for k in ids(R.getrandbits(d)))
                def operand():
                    return raw() ^ spanvec(R.getrandbits(i), active) ^ add(
                        multiply(raw(), raw()) for _ in range(b))
                A, B1 = operand(), operand()
                Z1 = multiply(A, B1)
                keep = not truncation(Z1, d, D)
                if keep:
                    j = max(k.bit_count() for k in [0]+ids(A | B1))
                    raised = False
                    for l in range(1, D+1):
                        span = [truncation(p, d, l) for p in active]
                        old = rank(span)
                        w = truncation(Z1, d, l)
                        assert (reduce_row(w, span) is None) == (rank(span+[w]) > old)
                        if old < H and reduce_row(w, span) is None:
                            raised = True
                    exceptions += raised
                    if j >= 1 and not raised:
                        span = [truncation(p, d, j) for p in active]
                        assert rank(span) >= H or reduce_row(truncation(Z1, d, j), span) is not None
                    S['filtered rises' if raised else 'filtered stays'] += 1
                # Start the next conditional experiment with a degree-bounded history.
                active.append(Z1 if keep else raw())
                assert exceptions <= D*H
    assert min(S['filtered rises'], S['filtered stays']) > 0
    print('conditional top masses and filtration passed', flush=True)


def basis_moments():
    y = F(507543, 10**6)
    for l in range(1, 10):
        for _ in range(35):
            k = R.randrange(7)
            cols = [R.getrandbits(k) for _ in range(l)]
            I = list(basis(cols))
            C, I1, I2 = exchange(cols, (1 << l)-1, I)
            base = R.getrandbits(l)
            costs = []
            for u in range(1 << k):
                t = base ^ sum(((u & c).bit_count() % 2) << j for j, c in enumerate(cols))
                def zeros(J):
                    return sum(not (t >> i & 1) for i in J)
                a, b = [zeros(C)+2*zeros(J) for J in (I1, I2)]
                z = l-t.bit_count()
                assert min(a, b) <= z and a+b <= 2*z
                costs.append((y**a, y**b, y**z))
            bound = (1 << (k-len(I)))*(1+y)**len(C)*(1+y*y)**len(I1)
            x, w, v = map(sum, zip(*costs))
            assert x == w == bound and v*v <= x*w
    print('two-basis moment and coverage checks passed', flush=True)


if __name__ == '__main__':
    certificates()
    raw_tests()
    circuit_tests()
    moment_tests()
    structure()
    dense_bound()
    capp()
    grid_audit()
    affine_pair_tests()
    local_identities()
    sharp_controls()
    signed_lists()
    projection_mass()
    basis_moments()
    for test in ('both streams', 'exchange rank', 'irrelevant characters', 'duplicate', 'pruned',
                 'low', 'high', 'invariant', 'sensitive', 'shear', 'dependent test', 'quadratic escape'):
        assert S[test] > 0
    print('26A all checks passed', flush=True)
