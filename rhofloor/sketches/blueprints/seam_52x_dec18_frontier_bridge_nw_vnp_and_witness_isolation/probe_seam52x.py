#!/usr/bin/env python3
"""Exact, deterministic small cases for Seam 52X. No local imports or solver."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(ok, where):
    if not ok:
        raise RuntimeError(where)


def reject(test, label):
    try:
        test()
    except RuntimeError as exc:
        check(str(exc) == label, "unrelated failure: " + str(exc))
        mutations.append(label)
        return
    raise RuntimeError("mutation survived: " + label)


mutations = []


def rank(rows, p):
    basis = {}
    for row in rows:
        a = [v % p for v in row]
        for i in range(len(a)):
            x = a[i]
            if x:
                if i not in basis:
                    basis[i] = [(y * pow(x, -1, p)) % p for y in a]
                    break
                a = [(u - x * v) % p for u, v in zip(a, basis[i])]
    return len(basis)


def flags():
    for t in (1, 2, 3):
        n = 1 << t
        value = F(2, t + 2)
        dual = [F(1 + (j == 0), t + 2) for j in range(t + 1)]
        primal = dual[::-1]
        table = []
        for subset in range(1 << n):
            row = []
            for j in range(t + 1):
                hits = sum(sum(subset >> x & 1 for x in range(n)
                               if x >> j == z) == 1 for z in range(n >> j))
                row.append(F(hits, n >> j))
            table.append(row)
        reward = lambda law: max(sum(a*b for a, b in zip(law, row)) for row in table)
        check(sum(dual) == 1 and reward(dual) == value, "dual value")
        for subset, row in enumerate(table):
            hits = sum(any(sum(subset >> x & 1 for x in range(n) if x >> j == z >> j) == 1
                           for j in range(t+1)) for z in range(n))
            check(sum(a*b for a, b in zip(dual, row)) == value*F(hits, n), "first hit")
        if t == 2:
            reject(lambda: check(sum(a*b for a, b in zip(dual, table[3])) == value,
                                 "skipped singleton"), "skipped singleton")
        # Bits 0 through j-1 are the free prefix. Average translated filters.
        for j in range(t + 1):
            for z in range(n >> j):
                g = F()
                for k, pk in enumerate(primal):
                    mask = (1 << k) - 1
                    sets = [[x for x in range(n) if x & mask == b] for b in range(1 << k)]
                    hits = sum(sum(x >> j == z for x in s) == 1 for s in sets)
                    check(F(hits, 1 << k) == (F(1, 1 << (k-j)) if j <= k else 0),
                          "triangular payoff")
                    g += pk * F(hits, 1 << k)
                check(g == value, "primal value")
                # An extra evaluation at the first nonzero coordinate beats the game.
                keep = [x for x in range(n) if x >> j == z and
                        (not x or (x ^ (x & -x)) >> j != z)]
                check(keep == [z << j], "one extra query")
    reject(lambda: check(reward(primal) <= value, "reversed dual"), "reversed dual")
    print("1  flag dual/primal t=3  rows=256  value=%s  extra query=1" % value)


def words(r, m):
    return list(product(range(r), repeat=m))


def gap(values, a, b):
    return abs(F(sum(values[i] for i in a), len(a)) -
               F(sum(values[i] for i in b), len(b)))


def residue():
    # On the two slices, try every Boolean affine F2 function of ternary
    # symbol indicators, or every F3 affine function of binary indicators
    # followed by the nonzero test. Compute the actual frequency packing.
    results = []
    for r, p, m in [(2, 3, 7), (3, 2, 5)]:
        group = words(r, m)
        degree = p - 1
        slices = [[i for i, x in enumerate(group) if sum(x) % r == b] for b in (0, 1)]
        w = [x for x in group if all(x.count(0) > x.count(b) + 2*degree
                                     for b in range(1, r))]
        dropped = {tuple((c + a) % r for c in x) for x in w for a in range(1, r)}
        check(len(dropped) == (r-1)*len(w) and not dropped.intersection(w), "orbit count")
        for a in w:
            check(all(sum(x != y for x, y in zip(a, b)) > degree for b in dropped),
                  "frequency collision")
        rows = [[1] + [int(x[i] == b) for i in range(m) for b in range(1, r)]
                for x in group]
        mx = F()
        for coeff in product(range(p), repeat=len(rows[0])):
            ys = [int(sum(u*v for u, v in zip(row, coeff)) % p != 0) for row in rows]
            d = gap(ys, *slices)
            check((1 + d)*len(slices[0]) <= len(group) - len(dropped), "dimension bound")
            mx = max(mx, d)
        results.append((len(w), str(mx)))
    # Nonvacuous finite agreement bounds for both alphabets at degree one.
    m = 501
    binary = sum(comb(m, i) for i in range(m+1) if i > m-i+2)
    ternary = sum(comb(m, i)*comb(m-i, j)
                  for i in range(m+1) for j in range(m-i+1)
                  if i > max(j, m-i-j)+2)
    for r, count in ((2, binary), (3, ternary)):
        bound = (r-1)*(1-F(r*count, r**m))
        check(0 < bound < F(1, 3), "packed gap")
    # An unrestricted decoder on three common control bits. Recover its
    # exact degree-at-most-three polynomial for every possible truth table.
    for p in (2, 3):
        for mask in range(256):
            values = [(mask >> i) & 1 for i in range(8)]
            coeff = values[:]
            for bit in (1, 2, 4):
                for i in range(8):
                    if i & bit:
                        coeff[i] = (coeff[i]-coeff[i ^ bit]) % p
            check([sum(coeff[u] for u in range(8) if u & i == u) % p
                   for i in range(8)] == values, "shared decoder")
    # Every seed of the randomized OR used on true Boolean gate inputs.
    for p in (2, 3):
        for x in words(2, 3):
            errors = sum((any(sum(a*b for a, b in zip(x, y)) % p for y in (u, v))
                          != any(x)) for u in words(p, 3) for v in words(p, 3))
            check(errors == (p**4 if any(x) else 0), "OR polynomial")
    parity = [sum(x) % 2 for x in words(2, 5)]
    reject(lambda: check(gap(parity, [i for i, v in enumerate(parity) if not v],
                             [i for i, v in enumerate(parity) if v]) < 1,
                         "matching prime"), "matching prime")
    # Check thinning for every possible pair of endpoint acceptance sets.
    for a, b in product(range(16), repeat=2):
        if (a.bit_count() == 1) != (b.bit_count() == 1):
            check(sum(bool(a & h) != bool(b & h) for h in range(16)) >= 4, "thinning")
    # Exact edge inequality for adding a unate test. First endpoint is low.
    def edge(a, b, u, v):
        return abs((b | v)-(a | u))-abs(b-a) <= ((b | v)-b)-((a | u)-a)

    for a, b, u, v in words(2, 4):
        if u <= v:
            check(edge(a, b, u, v), "unate edge")
    reject(lambda: check(edge(0, 0, 1, 0), "wrong orientation"), "wrong orientation")
    print("2  residue (packed, max gap)=%s  thinning=all edges" % results)


def cnf_instance(blocks, r):
    # Literal +1 is the unit truth variable. Each constant test is a sign.
    m = len(blocks[0][0])
    clauses = [(1,)]
    n = 1
    for pair in blocks:
        tag = n + 1
        n += 1
        states = [[1] + [-1]*(r-1)]
        for _ in range(m-1):
            s = list(range(n+1, n+r+1))
            n += r
            clauses.append(tuple(s))
            clauses.extend((-i, -j) for i, j in combinations(s, 2))
            states.append(s)
        states.append(states[0])
        for i in range(m):
            if r == 2:
                n += 1
                letters = [-n, n]
                for b, y in enumerate(pair):
                    clauses.append((tag if not b else -tag, letters[y[i]]))
            else:
                letters = list(range(n+1, n+r+1))
                n += r
                for b, y in enumerate(pair):
                    for d, v in enumerate(letters):
                        clauses.append((tag if not b else -tag, v if y[i] == d else -v))
            for a, d in product(range(r), repeat=2):
                clauses.append((-states[i][a], -letters[d], states[i+1][(a+d) % r]))
    check(max(map(len, clauses)) <= 3, "CNF width")
    return {x for x in words(2, n)
            if all(any(x[abs(l)-1] == (l > 0) for l in row) for row in clauses)}


def trace(y, r, tag):
    states = tuple(int(sum(y[:i]) % r == a) for i in range(1, len(y)) for a in range(r))
    letters = y if r == 2 else tuple(int(d == a) for d in y for a in range(r))
    return (tag,) + states + letters


def cnf():
    for r in (2, 3):
        for u, v in product(words(r, 2), repeat=2):
            expected = {(1,) + trace(y, r, b) for b, y in enumerate((u, v)) if sum(y) % r == 0}
            check(cnf_instance([(u, v)], r) == expected, "CNF traces")
    # The only nonconstant hybrid tests for t=2 use at most two candidates.
    # Each candidate may query its own arbitrary literal of the inactive block.
    block = words(2, 3)
    slices = [[i for i, x in enumerate(block) if sum(x) % 2 == a] for a in (0, 1)]
    tests = [[v]*8 for v in (0, 1)] + [[x[i] ^ b for x in block]
                                      for i in range(3) for b in (0, 1)]
    for f, g in product(tests, repeat=2):
        check(gap([a ^ b for a, b in zip(f, g)], *slices) == 0, "inactive hybrid")
    reject(lambda: check(gap([x[0] ^ x[1] ^ x[2] for x in block], *slices) == 0,
                         "read whole parity"), "read whole parity")

    # Actual circuit reader. At tag vector x keep according to one description
    # bit of its opposite first-block branch. Compare mixed and reference laws.
    pay = []
    for j in range(3):
        numer = [0, 0]
        denom = [0, 0]
        for z in range(4 >> j):
            for src in product(block, repeat=4):
                live = {x for x in range(4) if x >> j == z}
                active = {2*i + (x >> i & 1) for i in range(2) for x in live}
                even = {i for i, y in enumerate(src) if sum(y) % 2 == 0}
                for ref, req in enumerate((active, set(range(4)))):
                    if even != req:
                        continue
                    kept = [x for x in live if src[1-(x & 1)][x >> 1]]
                    numer[ref] += len(kept) == 1
                    denom[ref] += 1
                    if not ref:
                        best = [x for x in live if all(not (x >> i & 1) or 2*i not in even
                                                       for i in range(2))]
                        check(len(best) == 1, "mod reader")
        a, b = (F(x, y) for x, y in zip(numer, denom))
        check(a == b, "mixed reference")
        pay.append(a)
    check((2*pay[0]+pay[1]+pay[2])/4 <= F(1, 2), "mixed game")
    print("3  width-3 CNF  mixed=reference=%s  MOD reader=1" % list(map(str, pay)))


def graph(q, a, b):
    return frozenset((x, (a+b*x) % q) for x in range(q))


def masks():
    # For two binary steps a zero-sum selected word is (c,c). The line
    # interpolating tag b and c gives eight distinct rows for mark bits.
    q = 19
    options = words(2, 2)
    lines = {(b, c): graph(q, b, c-b) for b, c in options}
    row = {key: 2+i for i, key in enumerate(words(2, 3))}
    for x in row.values():
        check(len({dict(g)[x] for g in lines.values()}) == 4, "separate marks")

    def selected(pair, omit=None):
        forbidden = {(x, dict(lines[b, c])[x]) for (h, b, c), x in row.items()
                     if (h, b, c) != omit and pair[b][h] != c}
        allowed = [g for g in lines.values() if not forbidden.intersection(g)]
        retained = {dict(g)[0]: g for g in allowed}
        check(len(retained) == len(allowed), "mask multiplicity")
        return retained

    for pair in product(options, repeat=2):
        original = selected(pair)
        expect = {b: lines[b, u[0]] for b, u in enumerate(pair) if u[0] == u[1]}
        check(original == expect, "full graph witnesses")
        for b in range(2):
            if b not in original:
                for u in ((0, 0), (1, 1)):
                    changed = selected(tuple(u if i == b else pair[i] for i in range(2)))
                    check(all(changed[i] == g for i, g in original.items()), "private graph")
    reject(lambda: check(0 not in selected(((0, 1), (1, 1)), (1, 0, 0)),
                         "missing mask"), "missing mask")


def rows():
    masks()
    q = 19
    check(q**4 < 2**q <= q**16, "Johnson cutoff")
    graphs = [graph(q, a, b) for a, b in product(range(q), repeat=2)]
    # Index the two data symbols separately. Row two switches equality and XOR.
    def fits(g, switch):
        return all(y in {0, 1} if x < 2 else
                   y in ({2, q-1} if switch else {0, 1}) if x == 2 else True for x, y in g)
    for switch in (0, 1):
        monomials = Counter((dict(g)[0], dict(g)[1]) for g in graphs if fits(g, switch))
        check(monomials == Counter({(x, x ^ switch): 1 for x in (0, 1)}), "weighted table")
        check(sum(monomials.values()) % 2 == 0 and bool(monomials), "parity and existence")
    quad = frozenset((x, x*(x-1) % q) for x in range(q))
    reject(lambda: check(not fits(quad, 1), "loose degree"), "loose degree")
    # Arbitrary cell split. Crossed pieces of different sizes can have >q
    # cells. Sort by left size to get a triangular minor, or group by mask.
    red = {(x, y) for x, y in product(range(q), repeat=2) if (x+y) % 2 == 0}
    good = [g for g in graphs if 2 <= len(g & red) <= q-2]
    good.sort(key=lambda g: len(g & red))
    check(len({g & red for g in good}) == len({g-red for g in good}) == len(good),
          "minor indices")
    check(sum(len(g & red) for g in graphs) == len(red)*q, "first moment")
    check(sum(len(g & red)**2 for g in graphs) == len(red)*q +
          len(red)**2 - sum(sum(u == x for u, _ in red)**2 for x in range(q)),
          "second moment")
    pool = set(graphs)
    for i, g in enumerate(good):
        for j, h in enumerate(good):
            if i <= j:
                union = (g & red) | (h-red)
                check(len(union) <= q and (union in pool) == (i == j), "triangular minor")
    # All support splices of sizes 2 and 5 at q=7, k=1.
    small = [graph(7, a, b) for a, b in product(range(7), repeat=2)]
    valid = set(small)
    for g, h in product(small, repeat=2):
        if g != h:
            for s in combinations(g, 2):
                for r in combinations(h, 5):
                    check(frozenset(s + r) not in valid, "graph splice")
    # Duplicate each data bit on source and use ports. The left side has
    # all source one-indicators from the first three rows and all use ports.
    # The other source bits come from the column trace. Flag checks require
    # agreed wires, one-hot ports and a valid graph on the use ports.
    def splice_trace(g, h):
        ones = {e for e in g if e[0] < 3} | {e for e in h if e[0] >= 3}
        return int(g in valid and ones == g and ones == h)

    trace_matrix = [[splice_trace(g, h) for h in small] for g in small]
    check(rank(trace_matrix, 2) == rank(trace_matrix, 3) == 49, "ordered trace minor")
    g, h = graph(3, 0, 0), graph(3, 0, 1)
    reject(lambda: check((g - {(0, 0)}) | (h & {(0, 0)}) != g,
                         "short complement"), "short complement")
    # An AND with a context in conflict is not splicable by support alone.
    gate_choices = [{(0, 0): True}, {(0, 0): False}]
    outside = {(0, 0): False}
    compatible = lambda inside: all(inside.get(x, v) == v for x, v in outside.items())
    check(compatible(gate_choices[1]), "original trace")
    reject(lambda: check(compatible(gate_choices[0]), "lost context"), "lost context")
    print("4  F19 lines=361  masks=16  equality/XOR=2/2  minor=%d  F7 trace rank=49" % len(good))


# Sparse polynomials. Monomials are sorted strings of one-letter variables.
class Poly(dict):
    def __init__(self, data=0):
        if isinstance(data, int):
            data = {"": data}
        if isinstance(data, str):
            data = {data: 1}
        super().__init__((k, v % self.p) for k, v in data.items() if v % self.p)

    def __add__(self, other):
        out = Counter(self)
        out.update(Poly(other))
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        out = Counter()
        items = Poly(other).items()
        for a, c in self.items():
            for b, d in items:
                out["".join(sorted(a+b))] += c*d
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        y = Poly(1)
        for _ in range(n):
            y = y*self
        return y

    def sub(self, mapping):
        out = Poly()
        for a, c in self.items():
            m = Poly(c)
            for v in a:
                m = m*mapping.get(v, Poly(v))
            out += m
        return out

    def part(self, n):
        return Poly({a: c for a, c in self.items() if len(a) == n})

    def coeff(self, var, n):
        return Poly({a.replace(var, ""): c for a, c in self.items() if a.count(var) == n})

    def mode(self, v):
        cols = sorted({a.replace(v, "") for a in self})
        degree = max((a.count(v) for a in self), default=0)
        rows = [self.coeff(v, n) for n in range(degree+1)]
        return rank([[row.get(c, 0) for c in cols] for row in rows], self.p)

    def ml(self):
        out = Counter()
        for a, c in self.items():
            out["".join(sorted(set(a)))] += c
        return Poly(out)


def mul(polys):
    out = Poly(1)
    for f in polys:
        out *= f
    return out


def series_inverse(rat, center, q, step, degree):
    # Find X(u) such that h(X(u)) = beta + u^q modulo u^(degree+1).
    # Solve by trying each scalar at separable order i, observed at i*step.
    num, den = rat
    def evaluate(f, x):
        return f.sub({"x": x})
    beta = (evaluate(num, center).get("", 0) *
            pow(evaluate(den, center).get("", 0), -1, Poly.p)) % Poly.p
    target = beta + Poly("u")**q
    x = Poly(center)
    for i in range(1, degree//step + 1):
        candidates = []
        for v in range(Poly.p):
            y = x + v*Poly("u"*i)
            err = evaluate(num, y) - evaluate(den, y)*target
            if not err.get("u"*(i*step), 0):
                candidates.append(y)
        check(len(candidates) == 1, "inseparable step")
        x = candidates[0]
    err = evaluate(num, x) - evaluate(den, x)*target
    check(all(len(a) > degree for a in err), "wrong Frobenius target")
    return beta


def lifting():
    Poly.p = 5
    x = Poly("x")
    names = "abcdef"
    # One Boolean exact-tour polynomial, two disjoint directed triangles.
    pairs = [(2*x, 1+x), (x**5, Poly(1)), (x*x, Poly(1))]*2
    bits = list(map(Poly, names))
    h = mul(bits[:3]) + mul(bits[3:])
    j = sum((mul(v if (i < 3) == side else 1-v for i, v in enumerate(bits))
             for side in (True, False)), Poly())
    check(j.part(3) == h and j != h, "tour layer")
    lifted = sum((mul((num if (i < 3) == side else den-num).sub({"x": bits[i]})
                      for i, (num, den) in enumerate(pairs))
                  for side in (True, False)), Poly())
    # At bit 1 some denominators are 2. Normalize each basis to sum to
    # one at both endpoints by multiplying by a common factor 1+2x.
    lifted *= (1+2*bits[0])*(1+2*bits[3])
    check(lifted.ml() == j and all(lifted.mode(v) == 2 for v in names), "rank two lift")
    shifts = []
    for i, pair in enumerate(pairs):
        beta = [series_inverse(pair, a, 5, 5 if i % 3 == 1 else 1, 15) for a in (1, 2)]
        b, c = beta
        check(b != c, "distinct shifts")
        shifts.append(((b, c*pow(c-b, -1, 5)), (c, b*pow(b-c, -1, 5))))
    total = Poly()
    contaminated = 0
    for samples in product(*shifts):
        translated = j.sub({v: a + Poly(v)**5 for v, (a, _) in zip(names, samples)})
        term = translated.part(15)
        contaminated += term != h**5
        total += term * mul(Poly(w) for _, w in samples)
    check(contaminated and total == h**5, "local interpolation")
    reject(lambda: series_inverse(pairs[1], 1, 1, 5, 15), "wrong Frobenius target")
    check((x**5-x) and all(not (x**5-x).sub({"x": a}) for a in range(5)), "Fermat")
    # Over F2 the local zeta changes exact-tour values into parity counts.
    Poly.p = 2
    sets = range(64)
    exact = [int(s in (7, 56)) for s in sets]
    parity = [sum(exact[u] for u in sets if u & s == u) % 2 for s in sets]
    check(parity != exact and parity[-1] == 0, "whole cube distinction")
    for a in sets:
        rows_a = [s for s in sets if s & a == s]
        cols_a = [s for s in sets if not s & a]
        ranks = [rank([[f[s | u] for u in cols_a] for s in rows_a], 2)
                 for f in (exact, parity)]
        check(ranks[0] == ranks[1], "zeta ranks")
    # Exact-tour J equals the circuit language. At one tour plus extra
    # arcs it can disagree with parity. Squaring keeps the Boolean class.
    hc = Poly(h)
    check((hc**2).ml() == hc and not (hc**2).part(3), "square control")
    reject(lambda: check(hc == hc**2, "formal square"), "formal square")
    print("5  HC3  64 cuts  F5 local inverses Q=5  contaminated shifts=%d/64" % contaminated)


def ideal(poly):
    """Return a placeholder circuit witnessing membership in the Boolean ideal."""
    out = Poly()
    for mon, c in poly.items():
        m = mon
        for v, z in zip("abc", "ijk"):
            while m.count(v) > 1:
                out += c*Poly("".join(sorted(m.replace(v, "", 2)+z)))
                m = m.replace(v, "", 1)
    check(not poly.ml(), "nonmember")
    return out


def proofs():
    for p in (2, 3, 5):
        Poly.p = p
        a, b, c, t, y, z = map(Poly, "abctyz")
        g = (a*b+(1-a)*(1-b))*(b*c+(1-b)*(1-c))
        m = g.ml()
        check(m == a*b*c+(1-a)*(1-b)*(1-c), "trace language")
        check(g.mode("b") == 3 and m.mode("b") == 2, "escape ranks")
        B = t*t-t
        U, V = 1+B, 1+t*B
        f = U+(V-U)*g
        sub = dict(zip("ijkyz", (a*a-a, b*b-b, c*c-c, f, B)))
        zero = dict.fromkeys("ijkyz", 0)
        ml_proof = y-z*(1+(t-1)*m)-(V-U)*ideal(g-m)
        rank_escape = y-z*(1+(t-1)*g)
        pivot_escape = (y*(V+(U-V)*g)-z*(1+t+t*B)-(V-U)**2*ideal(g-g*g))
        for proof, want, deg in [(ml_proof, m, 3), (rank_escape, g, 3),
                                 (pivot_escape, Poly(-2), 5)]:
            check(not proof.sub(zero) and proof.sub(sub) == Poly(1), "formal IPS")
            k = 1-proof.sub({**zero, "z": B})
            h = k.coeff("t", 3)+2*k.coeff("t", 4)
            check(h == want and max(s.count("t") for s in k) == deg, "slice")
        # The slice of one separated product with factors t^i and t^j.
        cut = [[int(i+j == 3) + 2*int(i+j == 4) for j in range(7)] for i in range(7)]
        check(rank(cut, p) == (4 if p == 2 else 5), "ordered slice rank")
        if p != 2:
            # lambda=1. Both linear and nonlinear proofs after Boolean correction.
            inv2 = pow(2, -1, p)
            eq = 1+g
            linear = 1-inv2*g
            nonlinear = 1-(1-y)*(1-inv2*y)
            for pre in (linear*y, nonlinear):
                cert = pre+ideal(1-pre.sub({"y": eq}))
                check(not cert.sub(zero) and cert.sub({**sub, "y": eq}) == Poly(1),
                      "inverse certificate")
            reject(lambda: check(linear*eq == Poly(1), "raw inverse p=%d" % p),
                   "raw inverse p=%d" % p)
        # Every allowed quotient at each Boolean point, including degree four.
        for v in range(p):
            for d, k in ((0, U*(1+v*B)), (1, V)):
                check(k.coeff("t", 3)+2*k.coeff("t", 4) == Poly(d), "pivot lemma")
        reject(lambda: check((ml_proof+(V-U)*ideal(g-m)).sub(sub) == Poly(1),
                             "omitted ideal p=%d" % p), "omitted ideal p=%d" % p)
        reject(lambda: check(Poly(-2) == m, "pivot five p=%d" % p), "pivot five p=%d" % p)
    print("6  IPS F2,F3,F5  (pivot,mode)=(3,2),(3,3),(5,1 or 0)  formal identities=13")


def main():
    flags()
    residue()
    cnf()
    rows()
    lifting()
    proofs()
    check(len(set(mutations)) == len(mutations) == 19, "missing or duplicate mutation")
    print("PASS  rejected mutations=%d" % len(mutations))


if __name__ == "__main__":
    main()
