#!/usr/bin/env python3
"""Exact exponent certificates and finite checks for Seam 37C."""
if not __debug__:
    raise RuntimeError("Run without -O or -OO. The certificates use assertions.")

from fractions import Fraction as F
from itertools import product


def cubic(c):
    return c**3 - c**2 - 2*c + 1


def ceil_div(a, b):
    assert a >= 0 and b > 0
    return (a + b - 1) // b


def digits(x, k=10):
    y = int(x * 10**k)
    return f"{y // 10**k}.{y % 10**k:0{k}d}"


# c, L, p, h, d, r, tau, lambda, time rate z, memo levels, per-lookup exponent f
ROWS = (
    ("1.80194", ".554957", ".554956", ".69", "1.246958", ".554983",
     ".554991", ".99993", "3.247", 1, ".13"),
    ("1.802", ".55493", ".55492", ".69", "1.2464", ".5557",
     ".5558", ".9984", "3.243", 1, ".13"),
    ("1.81", ".552", ".551", ".68", "1.18", ".631",
     ".632", ".8718", "2.864", 1, ".04"),
    ("1.85", ".54", ".539", ".63", ".94", ".911",
     ".912", ".591", "2.029", 2, ".16"),
)

PAIRS = 40
NEST = 35
DIM = 10**6
LOSS = F(1, 10**5)
BIAS = F(1, 10**13)


def blocked_rules(c, L, p, h, d, r):
    # Linear/certificate tests for the failed proposals at the SAME c.
    # Direct rectangular MA: two equal charges t^(3/4) for a tiny input.
    w = 3*c/4
    assert w > L and w + w >= c
    # Universal challenge retains the whole proof. Even optimistic immediate pop:
    assert c*w > 1
    # Direct all-coins SAT implementation with R >= T^2c.
    assert 2*c > 1 and 2*c+w > 1
    # Generic accepting SAT witness for the entire run has exponent c.
    assert c > p and c > h
    # Cost of compiling the entire computation, then solving that CNF.
    assert c*c > c
    # Infinite flat and nested budgets. Dual for literal lists:
    # x <= 1/c and d' <= x_max/(c(c-1)-1) imply x+d' < c.
    a = 1/(c*(c-1))
    cap = a/(c*(1-a))
    assert c - 1/c - cap == cubic(c)/(c*(c-1)-1) and cubic(c) > 0
    assert p < L < 1/c < r and d < cap and d + r > c
    # Stronger proposal using one shared circuit for all checkpoint bits.
    assert p < h and d+p < c
    # A literal T^r-entry list fails even if each entry has constant size.
    assert r*c > 1
    return c - 1/c - cap


def capacities(c, L):
    v = F(2)
    for _ in range(PAIRS-1):
        v = 1+v/c
    assert 2 < v < c/(c-1)
    a = v/c**2
    assert 1/c < a < 1
    w = v
    for _ in range(NEST):
        w = 1+a*w
    return a, w*a*L, c*a*L


# Independent forward verification with ceiling costs. A tick is an exponent,
# not a unit of RAM time. The schedule is computed from ideal rational widths.
G = 10**2000


def ticks(x):
    return (x.numerator * G) // x.denominator


class Replay:
    def __init__(self, c, L, a, p, h, d):
        self.c = ticks(c) + 1
        self.width = [1, ticks(p)+2, 4]  # source, outer proof, tiny selector output
        self.h = ticks(h)+2               # selector preparation billed at its pop
        self.time = ticks(d)+5
        self.pushes = self.pops = 0
        self.peak = 2
        self.scales = [ticks(L*a**i) for i in range(NEST+2)]

    def push(self, x):
        # A few ticks cover space, clock rounding and encoding. Increase time
        # to x if the tail is shorter. The selector forgets the new list.
        assert 16 < x <= G
        self.time = max(self.time, x) - x + 8
        old = self.width[-1]
        self.width[-1] = max(old, x)+1
        self.width.append(old+1)
        self.peak = max(self.peak, len(self.width)-1)
        self.pushes += 1

    def pop(self, prep=0):
        assert len(self.width) > 2
        cost = max(prep, self.time, self.width.pop(), self.width[-1])+1
        self.time = ceil_div(self.c * cost, G)+2
        self.pops += 1

    def flat(self, level):
        for _ in range(PAIRS):
            self.push(self.scales[level])
            self.pop()

    def nested(self, level):
        if level <= NEST:
            self.push(self.scales[level])
            self.nested(level+1)
            self.pop()
        self.flat(level)

    def verify(self, c, L):
        self.nested(1)
        self.pop(self.h)
        self.flat(0)
        assert self.pushes == (NEST+2)*PAIRS + NEST
        assert self.pops == self.pushes+1
        assert self.peak == NEST+3 and len(self.width) == 2
        assert max(self.width[-1], self.time) < ticks(c*L) + G // 10**1000
        assert self.time < G
        return self.pushes+self.pops


def encoding(c, p, h, r, tau, lam, z):
    # Rates per k input bits, ignoring bounded rounding terms.
    u = F(1, DIM+1)
    sigma = F(1, G**2)
    assert (1-LOSS)*DIM*u > (r+sigma)/tau
    assert lam*tau < p and c/tau < z
    assert (20*u+lam)*tau + sigma < h
    assert (r+sigma)/tau + u < z and 3*u < z
    assert LOSS*u > 4*BIAS and u > 2*BIAS
    # At large widths, D <= 2*DIM*2^a and L0 <= 2^(2b).
    # W = floor(2^(-b) (q-1)/4). Its square dominates 4*D*q*L0.
    for k in (10**17, 10**18+1):
        w = k // (DIM+1)
        b = ceil_div(k, BIAS.denominator)
        a = int((1-LOSS)*w)
        assert DIM*a > int(r*int(k/tau))
        assert 2*(w-b-4) > 2+(2*DIM).bit_length()+a+w+2*b
        assert w-2*b > 20


def rows():
    assert cubic(F("1.8019377358")) < 0 < cubic(F("1.8019377359"))
    for row in ROWS:
        c, L, p, h, d, r, tau, lam, z, levels, f = map(F, row)
        gap = blocked_rules(c, L, p, h, d, r)
        a, cap, prep = capacities(c, L)
        assert cap > d and prep > h and levels*f + r < levels*h
        assert levels.denominator == 1 and p < h
        assert (r + f > h) == (levels > 1)
        count = Replay(c, L, a, p, h, d).verify(c, L)
        encoding(c, p, h, r, tau, lam, z)
        print("c", row[0], "literal deficit", digits(gap), "replay", digits(cap),
              "prep", digits(prep), "NT", digits(c*L), "moves", count,
              "agreement size rate", row[7], "time rate", row[8])


def rank(columns):
    pivots = {}
    for x in columns:
        while x:
            i = x.bit_length()-1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def pivot_test():
    # Three proof rows of two coordinates. Enumerate 3-by-6 binary maps.
    # Parallel columns and zero columns are allowed. Check the rank-drop
    # alternative against an actual search for a separated pivot basis.
    counts = [0, 0]
    for cols in product(range(8), repeat=6):
        r = rank(cols)
        if r < 3:
            continue
        groups = (cols[:2], cols[2:4], cols[4:])
        transversal = any(rank(p) == r for p in product(*groups))
        deficit = any(rank(cols[:2*i]+cols[2*i+2:]) < 2 for i in range(3))
        deficit |= any(pair == (0, 0) for pair in groups)
        assert transversal != deficit
        counts[int(transversal)] += 1
    assert sum(counts) == 63*62*60 and min(counts) > 0
    print("rank-drop / separated basis", *counts)


def affine_queries():
    # Two proof rows of length three, K=2, h=1. A positive affine constraint
    # consuming one pivot still admits every consistent one-query path
    # on a sparse table. Planting an all-ones row is always possible.
    inputs = range(64)
    sparse = [x for x in inputs if x & 7 != 7 and x >> 3 != 7]
    yes = [x for x in inputs if x not in sparse]
    traces = 0
    for a in range(1, 64):
        for b in (0, 1):
            def meets(x):
                return (x & a).bit_count() % 2 == b

            assert any(meets(x) for x in yes)
            for u in range(64):
                def replies(domain):
                    return {(x & u).bit_count() % 2 for x in domain if meets(x)}

                assert replies(sparse) == replies(inputs)
                traces += 1
    assert traces == 8064
    print("affine path tests", traces)


def finite_machines():
    inv, valid, bad = 0, 0, 0
    for step in product(range(3), repeat=3):
        for layers in product(range(8), repeat=3):
            inv += 1
            initial = layers[0] & 1
            terminal = layers[2] & ~2 == 0  # state 1 means reject
            if not initial or not terminal:
                continue
            # Universal challenges supply both endpoints.
            fails = any((layers[i] >> s) & 1 and not (layers[i+1] >> t) & 1
                        and step[s] == t for i in range(2)
                        for s in range(3) for t in range(3))
            if not fails:
                valid += 1
                assert step[step[0]] == 1
            else:
                bad += 1
        actual = [0, step[0], step[step[0]]]
        exact = [1 << x for x in actual]
        assert all(exact[i+1] == 1 << step[actual[i]] for i in range(2))

    # Two partial deterministic maps, bottom and square, then two top calls.
    # Undefined shortcuts must never let the root claim succeed.
    def apply_twice(table, s):
        return None if table[s] is None else table[table[s]]

    def refines(partial, total):
        return all(y is None or total[i] == y for i, y in enumerate(partial))

    partials = list(product((None, 0, 1, 2), repeat=3))
    jumps = good = 0
    for step in product(range(3), repeat=3):
        for lower in partials:
            twice = [apply_twice(lower, s) for s in range(3)]
            for upper in partials:
                jumps += 1
                if (refines(lower, step) and refines(upper, twice)
                        and apply_twice(upper, 0) == 1):
                    good += 1
                    assert step[step[step[step[0]]]] == 1
    assert inv == 13824 and valid and bad and jumps == 110592 and good
    print("invariants total / passing, jumps total / passing", inv, valid, jumps, good)


# Arithmetic in GF(4) with x^2+x+1=0. A bivariate is a sparse dict keyed
# by the exponents of the centered variable Z and value variable Y.
def mul(x, y):
    v = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return v ^ (7 if v & 4 else 0)


def add_term(out, i, j, value):
    key = (i, j)
    out[key] = out.get(key, 0) ^ value
    if not out[key]:
        del out[key]


def times(p, q):
    out = {}
    for (i, j), a in p.items():
        for (k, l), b in q.items():
            add_term(out, i+k, j+l, mul(a, b))
    return out


def lift(poly, length, anchor):
    coefficients = []
    for _ in range(length):
        roots = []
        for x in range(4):
            val = 0
            for (i, j), a in poly.items():
                if i == 0:
                    for _ in range(j):
                        a = mul(a, x)
                    val ^= a
            if val == 0:
                roots.append(x)
        if not coefficients:
            assert anchor in roots
            roots = [anchor]
        assert len(roots) == 1
        coefficients.append(roots[0])
        out = {}
        for (i, j), a in poly.items():
            term = {(i, 0): a}
            for _ in range(j):
                term = times(term, {(0, 0): roots[0], (1, 1): 1})
            for (k, l), b in term.items():
                add_term(out, k, l, b)
        shift = min(i for i, _ in out)
        poly = {(i-shift, j): a for (i, j), a in out.items()}
    return tuple(coefficients)


def list_tests():
    trials = 0
    for coeff in product(range(4), repeat=3):
        p = {(i, 0): a for i, a in enumerate(coeff) if a}
        p[0, 1] = 1
        for other in range(4):
            if other == coeff[0]:
                continue
            q = {(0, 1): 1, (0, 0): other, (1, 0): 2}
            for _ in range(4):
                q = times(q, p)
                assert lift(q, len(coeff), coeff[0]) == coeff
                trials += 1
    assert trials == 768
    # Nonzero distinct parameter values give pairwise independent curve points.
    for s, t in product(range(1, 4), repeat=2):
        if s != t:
            assert len({(mul(a, s) ^ mul(b, mul(s, s)),
                         mul(a, t) ^ mul(b, mul(t, t)))
                        for a, b in product(range(4), repeat=2)}) == 16
    print("GF(4) lifts, multiplicities 1..4", trials)


def main():
    rows()
    pivot_test()
    affine_queries()
    finite_machines()
    list_tests()
    print("PASS (conditional tradeoffs and finite checks, no unrestricted break)")


if __name__ == "__main__":
    main()
