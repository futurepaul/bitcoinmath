"""Exact finite audits for Seam 28A. Stdlib only. Run with assertions enabled."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import os
from random import Random
import resource
import sys

rng = Random(280427)
rand = rng.randrange


def bit(a, i):
    return a >> i & 1


def parity(a):
    return a.bit_count() & 1


def sign(a):
    return 1 - 2 * (a & 1)


def indices(a):
    while a:
        t = a & -a
        yield t.bit_length() - 1
        a ^= t


def xor(seq):
    v = 0
    for x in seq:
        v ^= x
    return v


def rank(rows):
    basis = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return len(basis)


def fwht(a):
    a = list(a)
    h = 1
    while h < len(a):
        for i in range(0, len(a), 2*h):
            for j in range(i, i+h):
                a[j], a[j+h] = a[j]+a[j+h], a[j]-a[j+h]
        h *= 2
    return a


def mobius(a):
    a = list(a)
    h = 1
    while h < len(a):
        for i in range(len(a)):
            if i & h:
                a[i] ^= a[i ^ h]
        h *= 2
    return a


def degree(a):
    return max((i.bit_count() for i, v in enumerate(mobius(a)) if v), default=0)


def row(f):
    return sum(v << i for i, v in enumerate(f))


def monomials(n):
    return [row([int(x & a == a) for x in range(1 << n)]) for a in range(1 << n)]


def immunity(w, monos):
    for d in range(len(monos).bit_length()):
        poly = [r for a, r in enumerate(monos) if a.bit_count() <= d]
        if min(rank(r & c for r in poly) for c in [w, ~w]) < len(poly):
            return d
    raise AssertionError


# Coordinate zero always evaluates to one, including on all restricted banks.
def execute(n, gates, x):
    v = 1 | x << 1
    pairs = []
    for i, (a, b) in enumerate(gates):
        assert max(a, b) < 1 << (n+1+i)
        u, w = parity(a & v), parity(b & v)
        pairs.append(u + 2*w)
        v |= (u & w) << (n+1+i)
    return v, pairs


def table(n, gates):
    data = [execute(n, gates, x) for x in range(1 << n)]
    vals, pairs = zip(*data)
    assert all(v & 1 for v in vals)
    return list(vals), list(pairs)


def random_gates(n, s):
    return [tuple(rand(1 << (n+1+i)) for _ in range(2)) for i in range(s)]


def sampler(n, m, grow, b, stages, h):
    gates = random_gates(n, m)
    raw = [1 << j for j in range(n+1)]
    bank = raw + [1 << (n+1+i) for i in range(m)]

    def mask(rows):
        return xor(rows[i] for i in indices(rand(1 << len(rows))))

    def batch(rows, cnt):
        add = []
        for _ in range(cnt):
            gates.append((mask(rows), mask(rows)))
            add.append(1 << (n+len(gates)))
        return add

    bank += batch(bank, grow)
    e = raw + [mask(bank[n+1:]) for _ in range(h)]
    assert e[0] == 1
    bank = e + batch(e, b)
    for _ in range(stages):
        bank += batch(bank, 1)
    a, b, c = (mask(bank) for _ in range(3))
    gates.append((a, b))
    gates.append((1 << (n+len(gates)), c))
    return gates


def corner(n, gates, forced=None):
    # Replace each product by the affine polynomial correct on three corners.
    aff = [1 << i for i in range(n+1)]
    cur = list(range(1 << n))
    cuts = []
    values, pairs = table(n, gates)
    for i, (a, b) in enumerate(gates):
        u, v = (xor(aff[j] for j in indices(t)) for t in (a, b))
        pop = [sum(pairs[x][i] == k for x in cur) for k in range(4)]
        k = min(range(4), key=pop.__getitem__) if forced is None else forced[i]
        # ab + (a+1+k_0)(b+1+k_1)
        p, q = 1 ^ bit(k, 0), 1 ^ bit(k, 1)
        aff.append(q*u ^ p*v ^ (p & q))
        cuts.append((u ^ p, v ^ q))
        keep = [x for x in cur if pairs[x][i] != k]
        if forced is None:
            assert 4*len(keep) >= 3*len(cur)
        cur = keep
        for x in cur:
            assert parity((1 | x << 1) & aff[-1]) == bit(values[x], n+1+i)
    # In the Boolean quotient, evaluate simultaneous zero locus from raw cuts.
    assert cur == [x for x in range(1 << n)
                   if not any(parity(a & (1+2*x)) & parity(b & (1+2*x)) for a, b in cuts)]
    return len(cur)


def corners_and_mixtures():
    n = 3
    points = range(1 << n)
    for _ in range(4):
        gates = random_gates(n, 4)
        assert max(corner(n, gates, fs) for fs in product(range(4), repeat=4)) >= corner(n, gates)
    # All ordered pairs of cuts on three variables, including dependent masks.
    masks = [row([parity(a & (1+2*x)) for x in points]) for a in range(16)]
    full = masks[1]
    for a, b, c, d in product(masks, repeat=4):
        layers = [full]
        for u, v in [(a, b), (c, d)]:
            layers = [t & (full ^ k) for t in layers for k in [u, v, full ^ u ^ v]]
        target = full ^ ((a & b) | (c & d))
        assert all(sum(bit(t, x) for t in layers) == 4*bit(target, x) for x in points)
        assert all(not t or t.bit_count() >= 2 for t in layers)
    # Exact bad-corner Fourier test on all conditional subsets.
    for u in masks:
        for v in masks:
            for t in range(1, 256):
                k = t.bit_count()
                bias = lambda m: k - 2*(t & m).bit_count()
                assert 4*(u & v & t).bit_count() == k - bias(u) - bias(v) + bias(u ^ v)
    print("corner charts 1024, fractional partitions 65536, conditional bias identities 65280")


def pin(ids, pairs, x, y, i):
    p, q = pairs[x][i], pairs[y][i]
    j = next(a for a in (1, 2, 3) if parity(a & (p ^ q)) == 0)
    return [w for w in ids if parity(j & (pairs[w][i] ^ p)) == 0]


def audit_pairs(n, gates, t, out, extra=()):
    # Extra paid gates must be initial in the suffix. Check *evaluated* slots.
    vals, pairs = table(n, gates)
    width = n+1+t+len(extra)
    legal = []
    for a, b in gates[t+len(extra):]:
        opts = tuple(q for q in (1, 2, 3)
                     if (a*(q & 1) ^ b*(q >> 1)) >> width == 0)
        legal.append(opts)
    checked = 0
    for serial, (x, y) in enumerate(combinations(range(1 << n), 2)):
        if serial % 17:
            continue
        ids = list(range(1 << n))
        for i in range(t+len(extra)):
            ids = pin(ids, pairs, x, y, i)
        v = x ^ y
        assert all(w ^ v in ids for w in ids)
        assert rank(vals[w] & ((1 << width)-1) for w in ids) == len(ids).bit_length()
        changed = 0
        for i, opts in enumerate(legal, t+len(extra)):
            diff = pairs[x][i] ^ pairs[y][i]
            if not diff:
                continue
            j = next((a for a in opts if not parity(a & diff)), None)
            if j is None:
                break
            ids = [w for w in ids if not parity(j & (pairs[w][i] ^ pairs[x][i]))]
            changed += 1
        else:
            assert len(ids) >= 1 << max(0, n-t-len(extra)-changed)
            assert all(w ^ v in ids for w in ids)
            assert all(parity(out & (vals[w] ^ vals[w ^ v] ^ vals[x] ^ vals[y])) == 0
                       for w in ids)
            # Strong version: every gate difference is constant.
            assert all(vals[w] ^ vals[w ^ v] == vals[x] ^ vals[y] for w in ids)
            checked += int(changed > 0)
    return checked


def stress():
    n = 8
    monos = monomials(n)
    for name in ("mini", "layered", "random", "chain", "bank"):
        diag = []
        fixed = []
        for _ in range(10):
            if name == "mini":
                g = sampler(n, 6, 0, 4, 0, 2)
            elif name == "layered":
                g = sampler(n, 9, 1, 6, 2, 2)
            else:
                g = random_gates(n, 13)
                if name == "chain":
                    g = [(a, b & 511) for a, b in g]
                if name == "bank":
                    g[5:] = [(a & 16383, b & 16383) for a, b in g[5:]]
            vals, _ = table(n, g)
            out = 1 << (n+len(g)) if name in ("mini", "layered") else rand(1 << (n+1+len(g)))
            f = [parity(v & out) for v in vals]
            diff = [f[i] ^ f[i ^ 37] for i in range(256)]
            w = row(f)
            zero = corner(n, g, [3]*len(g))
            assert zero == sum(v >> (n+1) == 0 for v in vals)
            if name in ("mini", "layered"):
                assert all(not f[x] for x, v in enumerate(vals) if not (v >> (n+1)))
            fixed.append(zero)
            # Adaptive single-operand/sum branch through x,y is handled in audit_pairs.
            diag.append((corner(n, g), degree(f), immunity(w, monos),
                         immunity(row(diff), monos), audit_pairs(n, g, 5, out)))
        print(name, len(g), "ranges survivor degree AI DAI", [(min(c), max(c)) for c in list(zip(*diag))[:4]],
              "changed pairs", sum(r[-1] for r in diag), "zero pins", min(fixed), max(fixed))
    # Mixed, scattered, paid, and arbitrary uncontrolled slots.
    found = 0
    for _ in range(35):
        g = random_gates(7, 10)
        for i in [4, 6, 8, 9]:
            a, b = g[i]
            u = a & 4095
            g[i] = (u ^ b, b) if i % 3 else (u, b & 4095)
        found += audit_pairs(7, g, 3, rand(1 << 18), (3,))
    assert found > 0
    print("mixed paid changes", found)


def polynomial_checks():
    # AI and growing annihilator obstruction on a finite cube.
    n = 3
    monos = monomials(n)
    for w in range(256):
        polys = [xor(monos[i] for i in indices(a)) for a in range(1, 256)]
        a = min(max(i.bit_count() for i in indices(j)) for j, p in enumerate(polys, 1)
                if w & p in (0, p))
        assert a == immunity(w, monos)
    # The indicator of two arbitrary quadratic zeros has even weight in dimension five.
    mon = monomials(5)
    qs = [r for i, r in enumerate(mon) if i.bit_count() <= 2]
    small = Random(712)
    for _ in range(4096):
        a, b = [xor(r for r in qs if small.randrange(2)) for _ in range(2)]
        assert (mon[0] ^ (a | b)).bit_count() % 2 == 0
    # Direct zero pins can be tautological, impossible, or keep three corners.
    assert corner(2, [(2, 2 ^ 1)], [3]) == 4
    assert corner(2, [(1, 1)], [3]) == 0
    assert corner(2, [(2, 4)], [3]) == 3
    assert 3**50 > 2**79  # log2(4/3) < 21/50
    # Monotonicity of the extension budget.
    for n in range(2, 10):
        for d in range(1, n):
            for k in range(1, n):
                old = -1
                for j in range(k):
                    w = sum((d-i)*comb(j, i) for i in range(min(j+1, d)))
                    assert w >= old
                    old = w
    print("all 256 AI minima, extension budgets checked")


def code_bounds():
    # Character proof on small Hamming cubes. Nonnormalized transform.
    count = 0
    for b, e, r in [(1, 6, 2), (2, 4, 1), (2, 5, 2)]:
        q = 1 << b
        full = range(q**e)
        weight = [sum((x >> (b*i)) % q != 0 for i in range(e)) for x in full]
        adj = [x for x in full if weight[x] == 1]
        g = [int(t <= r) for t in weight]
        ag = [sum(g[x ^ t] for t in adj) for x in full]
        lam = min(ag[x] for x in full if g[x])
        theta = lam-1
        assert all(u >= lam*v for u, v in zip(ag, g))
        f = [((q-1)*e-q*w-theta)*z*z for w, z in zip(weight, fwht(g))]
        fh = fwht(f)
        assert min(fh) >= 0 and fh[0] >= len(weight)*sum(g)
        assert f[0] <= ((q-1)*e-theta)*sum(g)*sum(v*v for v in g)
        c = []
        for i in full:
            if all((q-1)*e-q*weight[i ^ j] <= theta for j in c):
                c.append(i)
        assert sum(f[i ^ j] for i in c for j in c)*len(weight) >= len(c)**2*fh[0]
        assert len(c)*fh[0] <= f[0]*len(weight)
        count += len(weight)
    for q, u, delta, cap, frac, gain in [
            (2, 25, F(61, 200), F(243, 1000), F(1, 4), F(18, 1000)),
            (4, 100, F(33, 50), F(1, 10), F(1, 2), F(145, 1000))]:
        a = F(1, u)
        z = q-1-q*delta-(q-2)*a
        assert z > 0 and z*z < 4*(q-1)*a*(1-a)
        val = F(u**u*(q-1), (u-1)**(u-1))
        assert val**cap.denominator < 2**(cap.numerator*u)
        assert (F((q-1).bit_length())-cap-2*delta)*frac/2 >= gain
    for e in range(1, 351):
        p = (e+1)//17
        assert (e+1)*comb(e, p)*16**(e-p) >= 17**e
    assert 17**25 > 4*16**25
    # For a formal chain a_i,b_i -> (a_i+Z_{i-1}) b_i check high-degree shifts.
    for j in range(2, 5):
        def chain(w):
            z = 0
            for i in range(j):
                z = (bit(w, 2*i) ^ z)*bit(w, 2*i+1)
            return z
        truth = list(map(chain, range(4**j)))
        for v in range(1, 4**j):
            idx = next(indices(v))//2
            assert degree([a ^ truth[x ^ v] for x, a in enumerate(truth)]) >= j-idx
    print("LP transform entries", count, "two asymptotic inequalities, chain quotient, 350 Hamming volumes")


def bent(b, x):
    return parity((x & ((1 << b)-1)) & (x >> b))


def projection_tests():
    # Projection mass, feasible opposed completions and the bipartite total.
    cases = 0
    for b in range(1, 6):
        m = 4**b
        target = [sign(bent(b, x)) for x in range(m)]
        hard = target.copy()
        hard[-1] *= -1
        if b > 1:
            assert degree([int(v == -1) for v in hard]) == 2*b
        assert set(map(abs, fwht(target))) == {1 << b}
        # Actual circuit with pair products and a tree for the all-ones term.
        if b > 1:
            gates = [(2 << i, 2 << (b+i)) for i in range(b)]
            first = 2 << (2*b)
            prev = first
            for j in range(1, b):
                gates.append((prev, first << j))
                prev = 1 << (2*b+len(gates))
            mask = prev ^ (first*(2**b-1))
            vals, _ = table(2*b, gates)
            assert [sign(parity(v & mask)) for v in vals] == hard
        for h in range(b+1):
            mask = (1 << h)-1
            gauge = [sign(parity(x & (x >> b) & mask)) for x in range(m)]
            spectrum = fwht(u*v for u, v in zip(target, gauge))
            freq = [i for i, v in enumerate(spectrum) if v]
            assert len(freq) == 4**(b-h)
            for k in sorted({0, len(freq), 3*len(freq)//4, len(freq)//2}):
                selected = set(freq[:k])
                part = [spectrum[i] if i in selected else 0 for i in range(m)]
                proj = [u*v for u, v in zip(gauge, fwht(part))]
                resid = [m*u-v for u, v in zip(target, proj)]
                mag = F(sum(z*z for z in resid), m**3)
                assert mag == 1-F(k, len(freq))
                assert sum(u*v for u, v in zip(proj, resid)) == 0
                # Gram witnesses for four tags: same projection and +/- residual.
                vec = [[a+sign(i)*w for a, w in zip(proj, resid)] for i in range(4)]
                assert all(sum(z*z for z in v) == m**3 for v in vec)
                cost = sum(sum((a-c)**2 for a, c in zip(vec[i], vec[(i+1) % 4]))
                           for i in range(4))
                assert F(cost, 16*m**3) == mag
                cases += 1
        # Alternative actual sign table against arbitrary, independently extended probes.
        for _ in range(8):
            probes = []
            exposed = {(1 << b)-1}
            for _ in range(max(1, b-2)):
                h = rand(2)
                vals, _ = table(2*b, random_gates(2*b, h))
                u = rand(1 << (1+2*b+h))
                atom = [sign(parity(v & u)) for v in vals]
                support = [i for i, z in enumerate(fwht(atom)) if z]
                assert len(support) <= 4**h
                exposed.update(i % (1 << b) for i in support)
                probes.append(atom)
            alt = [v if (x >> b) in exposed else -v for x, v in enumerate(hard)]
            assert sum(a != c for a, c in zip(hard, alt)) == m-len(exposed)*(1 << b)
            assert all(sum(a*(u-v) for a, u, v in zip(atom, hard, alt)) == 0 for atom in probes)
    print("joint Gram completions", cases, "uniform Boolean alternatives 40")


def aggregate_tests():
    # Coarse Gram certificate for a whole polynomial of signs, with sum of squares slack.
    tests = 0
    for _ in range(80):
        n, m = 4, 16
        y = [[sign(rand(2)) for _ in range(m)] for _ in range(n)]
        obs = [rand(2) for _ in range(m)]
        rem = [[z*(1-a) for z, a in zip(fwht(v), obs)] for v in y]
        base = [[a-z for a, z in zip(fwht(v), r)] for v, r in zip(y, rem)]
        lin = [rand(7)-3 for _ in range(n)]
        factors = [[rand(5)-2 for _ in range(n)] for _ in range(3)]
        diagonal = [rand(5) for _ in range(n)]
        mat = [[(diagonal[i] if i == j else 0)-sum(t[i]*t[j] for t in factors)
                for j in range(n)] for i in range(n)]
        def quad(v):
            return sum(mat[i][j]*sum(u*w for u, w in zip(v[i], v[j]))
                       for i in range(n) for j in range(n))
        linear = m*sum(a*sum(v) for a, v in zip(lin, y))
        truth = m*quad(y)+linear
        estimate = quad(base)+linear+sum(a*sum(t*t for t in r) for a, r in zip(diagonal, rem))
        assert estimate-truth == sum(sum(sum(a*z for a, z in zip(f, c))**2 for c in zip(*rem))
                                     for f in factors)
        tests += 1
    # One upper bound for a triangle of weight 1/10 per edge.
    for z in product((-1, 1), repeat=3):
        tri = F(sum(a != b for a, b in combinations(z, 2)), 10)
        assert tri == F(9-sum(z)**2, 40) <= F(9, 40) < F(1, 4)
    # Local routed clause lower bound.
    for u, v, w, z in product(range(2), repeat=4):
        assert u*v-2*u*z-2*v*z+3*z+z*w >= u*v*w
    gamma = F(23210, 28371)
    assert 21*gamma/20 < 1 and 11*gamma/10 < 1 and 61*gamma/50 < 1
    assert gamma*F(5, 4) > 1 and gamma*F(3, 2) > 1
    print("aggregate PSD identities", tests, "clause checks 16, exact single-count headroom",
          [1-gamma*r for r in [F(101, 100), F(21, 20), F(11, 10)]])


def parseval():
    checks = 0
    for word in range(256):
        f = [sign(bit(word, x)) for x in range(8)]
        ft = fwht(f)
        corr = [sum(v*f[x ^ d] for x, v in enumerate(f)) for d in range(8)]
        assert fwht(z*z for z in ft) == [8*v for v in corr]
        for mask in range(8):
            for d in range(8):
                assert sum(a*ft[w ^ mask]*sign(parity(w & d)) for w, a in enumerate(ft)) == \
                    8*sum(f[x]*f[x ^ d]*sign(parity(x & mask)) for x in range(8))
                checks += 1
        # Every subspace average with optional shift, and a signed frequency coset.
        for g, a, d in product(range(8), repeat=3):
            assert 4*(corr[d]+sign(parity(a & g))*corr[d ^ g]) == \
                sum(z*z*sign(parity(w & d)) for w, z in enumerate(ft) if not parity((w ^ a) & g))
    # A quadratic phase has a nonzero average without linear orthogonality.
    assert sum(sign((x & 1)*bit(x, 1)) for x in range(4)) == 2
    print("masked Parseval", checks, "signed line averages", 256*512)


def hidden_spectra():
    # Perturb a bent block and a hidden parity by the same point error.
    cases = 0
    for n in range(3, 10):
        for b in range((n-1)//2+1):
            m = 1 << n
            shift = m//2
            for a in range(0, m, 4**b):
                u = [sign(bent(b, x % (4**b)) ^ parity(a & x) ^ (x == 0)) for x in range(m)]
                hat = fwht(u)
                assert degree([int(v == -1) for v in u]) == n
                assert all(v == -2 for w, v in enumerate(hat) if (w ^ a) >= 4**b)
                assert all(hat)
                assert sum(u[x]*u[x ^ shift] for x in range(m)) == (m-4)*sign(a >= shift)
                cases += 1
    print("full-degree perturbed spectra", cases)


def local(p, l, d, h):
    swap = (h >> 1) + 2*(h & 1)
    if l:
        return 2*sign(p == 3)*int(d == parity(p & h))
    return 2*(int(p == 0)+sign(d ^ (h == 3))*int(p == swap))


def rows(n, gates):
    return [(a & 1, (a >> 1) & ((1 << n)-1), a >> (n+1)) for pair in gates for a in pair]


def direct_groups(n, gates, delta, read):
    # Compute the noisy circuit independently for each error vector and each input.
    m, h = 1 << len(gates), 1 << n
    noisy = []
    for e in range(m):
        f = []
        for x in range(h):
            v = 1+2*x
            for i, (a, b) in enumerate(gates):
                z = bit(e, i) ^ (parity(v & a)*parity(v & b))
                v |= z << (n+1+i)
            f.append(sign(parity(read & v)))
        noisy.append(f)
    ft = fwht(sum(f[x]*f[x ^ delta] for x in range(h)) for f in noisy)
    # Also sum pairs of multiplier packets, by their XOR.
    packets = [fwht(f[x] for f in noisy) for x in range(h)]
    for k in range(m):
        assert m*ft[k] == sum(packets[x][l]*packets[x ^ delta][l ^ k]
                              for x in range(h) for l in range(m))
    return [F(t, m*h) for t in ft]


def dual_groups(n, gates, delta, read):
    s = len(gates)
    r = rows(n, gates)
    ans = [0]*(1 << s)
    for p in range(4**s):
        if xor(r[j][1] for j in indices(p)):
            continue
        k = xor(r[j][2] for j in indices(p))
        a = xor(r[j][0] for j in indices(p)) ^ parity(read & (delta << 1))
        for d in range(1 << s):
            val = sign(a ^ parity((read >> (n+1)) & d))
            for i in range(s):
                h = sum((parity(r[2*i+j][1] & delta) ^ parity(r[2*i+j][2] & d)) << j
                        for j in range(2))
                val *= local((p >> (2*i)) & 3, bit(k, i), bit(d, i), h)
            ans[k] += val
    return [F(x, 4**s) for x in ans]


def sum_affine(equations, phase, s):
    # Rows have the constant in column s. Sum a sign by two rank tests.
    b = 1 << s
    r = rank(equations)
    if rank(equations+[b]) == r:
        return 0
    if rank(equations+[phase]) == r:
        return 1 << (s-r)
    if rank(equations+[phase ^ b]) == r:
        return -(1 << (s-r))
    return 0


def linearized_group(p, k, const, alpha, beta, c):
    s = len(alpha)
    one = 1 << s
    phase = c ^ (const*one)
    eq, opt = [], []
    for i, (a, b) in enumerate(zip(alpha, beta)):
        u = (p >> (2*i)) & 3
        if bit(k, i):
            eq.append((1 << i) ^ (u & 1)*a ^ (u >> 1)*b)
            phase ^= one*(u == 3)
        elif u:
            eq.extend([a ^ ((u >> 1)*one), b ^ ((u & 1)*one)])
            phase ^= (1 << i) ^ one*(u == 3)
        else:
            opt.append((a, b, 1 << i))
    total = 0
    for choose in range(1 << len(opt)):
        e = eq.copy()
        m = phase
        for j in indices(choose):
            a, b, w = opt[j]
            e.extend([a, b])
            m ^= w
        total += sum_affine(e, m, s)
    return F(total, one)


def linearized(n, gates, delta, read):
    s = len(gates)
    r = rows(n, gates)
    ans = [0]*(1 << s)
    aff = [z ^ (parity(x & delta) << s) for _, x, z in r]
    count = 0
    for p in range(4**s):
        if xor(r[j][1] for j in indices(p)):
            continue
        k = xor(r[j][2] for j in indices(p))
        a = xor(r[j][0] for j in indices(p)) ^ parity(read & (delta << 1))
        ans[k] += linearized_group(p, k, a, aff[::2], aff[1::2], read >> (n+1))
        count += 1
    assert count == 1 << (2*s-rank(v[1] for v in r))
    return ans


def dual_checks():
    for p, l, d, h in product(range(4), range(2), range(2), range(4)):
        assert local(p, l, d, h) == sum(sign(parity(p & u) ^ (l*(u == 3))) for u in range(4)
                                        if ((u == 3) ^ ((u ^ h) == 3)) == d)
    for trial in range(210):
        n, s = rand(1, 6), trial % 6
        gates = random_gates(n, s)
        delta = rand(1 << n)
        read = rand(1 << (n+s+1))
        g = direct_groups(n, gates, delta, read)
        assert g == dual_groups(n, gates, delta, read) == linearized(n, gates, delta, read)
        vals, _ = table(n, gates)
        assert sum(g) == F(sum(sign(parity((v ^ vals[x ^ delta]) & read))
                               for x, v in enumerate(vals)), len(vals))
    print("64 local transfers, 210 noisy tables vs paired packets vs slot transform vs affine contraction")


def hard_gates(s, a, b, offsets=0):
    # raw order y,x_0,...,x_{s-1}. A_0=y, B_i flips by one.
    return [(bit(offsets, i) ^ (2 if not i else 0) ^ (a[i] << (s+2)),
             (4 << i) ^ (b[i] << (s+2))) for i in range(s)]


def hard_contribution(s, a, b, p):
    k = xor(a[i] for i in indices(p))
    equations = []
    enc = sum(1 << (2*j) for j in indices(p))
    for i in range(s):
        if bit(k, i):
            equations.append((1 << i) ^ bit(p, i)*a[i])
        elif bit(p, i):
            equations += [a[i], b[i]]
    # Ignore d_last. Sum of its two local terms is 1 when p_last=1 and d earlier zero.
    assert all(t < 1 << (s-1) for t in equations)
    ok = rank(equations) == s-1 and bit(p, s-1)
    value = linearized_group(enc, k, 0, a, [z ^ (1 << s) for z in b], 1 << (s-1))
    if ok:
        assert value == F(1, 1 << (s-1))
    return k, ok, value


def hard_checks():
    tried = hits = 0
    for s in range(2, 5):
        for x in product(*(range(1 << max(i-1, 0)) for i in range(s))):
            a = [t+(1 << i)//2 for i, t in enumerate(x)]
            for b in product(*(range(1 << i) for i in range(s))):
                g = hard_gates(s, a, b)
                read, delta = 1 << (2*s+1), (2 << s)-2
                ft = direct_groups(s+1, g, delta, read)
                vals, _ = table(s+1, g)
                assert degree([parity(read & v) for v in vals]) == s+1
                assert rank(t[1] for t in rows(s+1, g)) == s+1
                ks = set()
                for p in range(0, 1 << s, 2):
                    k, ok, v = hard_contribution(s, a, b, p)
                    assert k not in ks and ft[k] == v
                    ks.add(k)
                    hits += ok
                tried += 1
    print("full-degree circuits", tried, "certified groups", hits)
    # Sample parameters above the complete table sizes, enumerate all p for each.
    for s in (6, 9, 12):
        best = (0, 0)
        for _ in range(5):
            a = [0]+[(1 << (i-1))+rand(1 << (i-1)) for i in range(1, s)]
            b = [rand(1 << i) for i in range(s)]
            results = [hard_contribution(s, a, b, p) for p in range(0, 1 << s, 2)]
            assert len({k for k, _, _ in results}) == 1 << (s-1)
            best = max(best, (sum(v != 0 for _, _, v in results), sum(ok for _, ok, _ in results)))
        print("s", s, "best support and sufficient rank hits", best)


def conditioned_checks():
    # One-based proof: force tail p=1, k=0 on L positions immediately before s-1.
    # Enumerate all P,Q internal rows conditional on k. Last P row is determined.
    tested = failures = 0
    for s in [4, 5]:
        for p in range(1 << (s-1), 1 << s, 2):
            for k in range(1 << (s-2), 1 << (s-1)):
                zero = [i for i in range(s-1) if not bit(k, i)]
                upper = F(0)
                for j in zero:
                    if j+1 in zero and bit(p, j+1):
                        continue
                    z = [i for i in zero if i > j]
                    upper += F(2**len(z), 2**(1+2*sum(bit(p, i) for i in z)))
                total = bad = 0
                for x in product(*(range(1 << max(i-1, 0)) for i in range(s-1))):
                    a = [t+(1 << i)//2 for i, t in enumerate(x)]
                    a.append(k ^ xor(a[i] for i in indices(p) if i < s-1))
                    assert 1 << (s-2) <= a[-1] < 1 << (s-1)
                    base = [(1 << i) ^ bit(p, i)*a[i] for i in range(s) if bit(k, i)]
                    sel = [i for i in zero+[s-1] if bit(p, i)]
                    base += [a[i] for i in sel]
                    for bs in product(*(range(1 << i) for i in sel)):
                        bad += rank(base+list(bs)) < s-1
                        total += 1
                assert F(bad, total) <= upper
                failures += bad
                tested += total
    for m in range(1, 10):
        # Lazy symmetric walk on pairs (p,k).
        favorable = 0
        for seq in product((-1, 0, 0, 1), repeat=m):
            z = 0
            for a in seq:
                z += a
                if z < 0:
                    break
            else:
                favorable += 1
        assert favorable*2*m >= 4**m
    for s in range(11, 10000):
        L = (s-1).bit_length()+2
        assert s-3-L >= 0 and F(1, 2)+F(s, 2**(L+1)) <= F(5, 8)
        assert F(3, 32*s*4**L) >= F(1, 1024*s**3)
    print("conditional rank trials", tested, "failures bounded", failures, "walk checks through length 9")


def affine_banks():
    # Average every realizable linear mask over the bank (1,x,z), including
    # dependent and nonlinear rows, on every nonempty subpopulation.
    datasets = [
        [(2, 4), (16 ^ 8, 17 ^ 2)], [(1, 1), (16, 4)], [(3, 6), (16, 16 ^ 1)]
    ]
    for gates in datasets:
        vals, _ = table(3, gates)
        signs = [[sign(parity(v & a)) for v in vals] for a in range(64)]
        assert all(v & 1 for v in vals)
        for t in range(1, 256):
            ids = list(indices(t))
            assert sum(sum(f[x] for x in ids)**2 for f in signs) == 64*len(ids)
    # Coupled intersections: the two forbidden corners leave a line when changed.
    for a, b in product(range(16), repeat=2):
        good = [((parity((2*x+1) & a) & parity((2*x+1) & b)) == 0) for x in range(8)]
        total = 0
        for v in range(8):
            diff = parity((v << 1) & a)+2*parity((v << 1) & b)
            shared = [x for x in range(8) if good[x] and good[x ^ v]]
            total += len(shared)
            if diff:
                assert len(shared) in (0, 4, 8)
        assert total == sum(good)**2
    # The point-perturbed inner product has a full-degree implementation
    # even at the zero corner, using the same pair products after complementation.
    for n in range(3, 8):
        for b in range((n-1)//2+1):
            g = [(1 ^ (2 << i), 1 ^ (2 << (b+i))) for i in range(b)]
            pair = [1 << (n+1+i) for i in range(b)]
            factors = pair+[1 ^ (2 << i) for i in range(2*b, n)]
            prev = factors[0]
            for v in factors[1:]:
                g.append((prev, v))
                prev = 1 << (n+len(g))
            mask = prev ^ xor(pair) ^ (b & 1) ^ xor(2 << i for i in range(2*b))
            vals, _ = table(n, g)
            assert len(g) == n-1
            assert all(parity(mask & v) == (bent(b, x % (4**b)) ^ (x == 0))
                       for x, v in enumerate(vals))
    print("765 realizable bank second moments, 2048 paired shifts, zero-corner programs")


def main():
    assert __debug__ and sys.dont_write_bytecode
    assert "error" in sys.warnoptions
    assert os.getpriority(os.PRIO_PROCESS, 0) >= 10
    assert os.sched_getaffinity(0) == {6}
    assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
    affine_banks()
    small_raw()
    corners_and_mixtures()
    polynomial_checks()
    stress()
    code_bounds()
    aggregate_tests()
    projection_tests()
    parseval()
    hidden_spectra()
    dual_checks()
    hard_checks()
    conditioned_checks()
    print("all checks passed")



def small_raw():
    # J transition gates following z0. Coordinate order y, t, z0,...,zJ.
    count = 0
    for j, k in [(2, 2), (3, 3), (4, 2), (5, 3)]:
        n = k+1
        for _ in range(6):
            g = [(2, 4)]
            # B_i rows expressed on (raw y, z0,...,z_{i-2}).
            bs, aa = [], []
            for i in range(j):
                a = (1 << (i+2)) if i+2 < k else 0
                aa.append(a)
                b = rand(1 << (k+i))
                bs.append(b)
                br = ((b % (1 << k)) << 1) ^ ((b >> k) << (n+1))
                # Choose constant to keep all z's 1 at y=3.
                br ^= 1 ^ parity(br & (6 | (((1 << i)-1) << (n+1))))
                g.append(((a << 1) ^ (1 << (n+1+i)), br))
            g.append((1 << n, 1 << (n+1+j)))
            read = 1 << (n+len(g))
            vals, _ = table(n, g)
            assert parity(vals[3 | (1 << k)] & read) == 1 and not parity(vals[1 << k] & read)
            assert rank(t[1] for t in rows(n, g)) == n
            groups = direct_groups(n, g, 1 << k, read)
            h = (j+k)//2
            for active in combinations(range(j), h):
                mask = sum(1 << (k+i) for i in active)
                restricted = []
                for i in active:
                    # y,z -> y,Y with Y_i=z_i+a_i(y). B triangularity is preserved.
                    v = bs[i] ^ xor(aa[r] for r in indices(bs[i] >> k))
                    restricted.append(v & ~mask)
                if rank(restricted) == h:
                    index = sum(1 << (i+1) for i in active)
                    assert abs(groups[index]) == F(1, 1 << h)
                    count += 1
    assert count > 0
    for n in range(1, 9):
        good = 0
        for up in combinations(range(2*n), n):
            z = 0
            for i in range(2*n):
                z += 1 if i in up else -1
                if z < 0:
                    break
            else:
                good += 1
        assert good == comb(2*n, n)//(n+1)
    for k in range(2, 75):
        # Product of pivot probabilities in the terminal descent.
        assert 4*prod_frac(1-F(1, 1 << r) for r in range(1, k+1)) >= 1
    # Independent noisy circuits -> convolution in the input and tensor in the errors.
    for _ in range(100):
        a, b = [[rand(13)-6 for _ in range(t)] for t in [4, 8]]
        assert fwht(v*w for v in a for w in b) == [v*w for v in fwht(a) for w in fwht(b)]
    print("small raw full-rank groups", count, "Catalan checks through semilength 8, tensor checks 100")


def prod_frac(seq):
    a = F(1)
    for v in seq:
        a *= v
    return a


if __name__ == "__main__":
    main()
