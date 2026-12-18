"""Finite SAT trading certificates and scope checks for Seam 36C, standard library only."""

if not __debug__:
    raise RuntimeError("The certificate checker requires assertions")

from fractions import Fraction as F
from itertools import product
from typing import NamedTuple

GRID = 10**18
BASE_STEPS = 64

# delta, BW Figure 8.3 No, certified c, list of (left, right, repeat).
# Node 0 is the finite base. Each tuple appends one node after all its repeats.
CASES = (
    ("0.01", "1.79093", "1.790955", (
        (0, 0, 1), (1, 1, 1), (2, 2, 1), (0, 1, 1), (3, 4, 1),
        (3, 5, 1), (3, 6, 1), (2, 3, 1), (8, 5, 1), (8, 9, 1),
        (2, 4, 1), (11, 3, 20), (6, 12, 20), (10, 13, 20), (7, 14, 13))),
    ("0.1", "1.69619", "1.696405", (
        (0, 0, 1), (0, 1, 1), (1, 1, 1), (2, 3, 134), (4, 4, 1),
        (4, 2, 1), (6, 4, 157), (5, 7, 160), (5, 6, 1), (9, 7, 160),
        (8, 10, 160), (8, 11, 2))),
    ("0.25", "1.55243", "1.552441", (
        (0, 0, 1), (1, 1, 93), (2, 2, 110), (3, 2, 12), (3, 4, 110),
        (4, 4, 110), (5, 6, 110), (5, 7, 22))),
    ("0.5", "1.34071", "1.340717", (
        (0, 0, 1), (1, 1, 91), (2, 2, 110), (3, 2, 5), (3, 4, 110),
        (4, 4, 110), (5, 6, 110), (5, 7, 3))),
    ("0.75", "1.15766", "1.157684", (
        (0, 0, 61), (1, 1, 85), (2, 2, 106), (3, 3, 110), (3, 4, 10))),
    ("0.9", "1.06012", "1.060127", (
        (0, 0, 57), (1, 1, 79), (2, 2, 99), (3, 3, 110), (3, 4, 2))),
)
# Gain in millionths over BW Yes, floored root coordinates in billionths,
# root k, peak, expanded inference count. Check transcription of both tables.
EXPECTED = (
    (35, 298421013, 1003748910, 8, 9, 113596859),
    (225, 387379887, 1006793795, 8, 9, 572240348419),
    (21, 549233137, 1000026371, 7, 8, 815171833319),
    (17, 747696556, 1001600697, 7, 8, 102869490879),
    (34, 899100670, 1000195976, 6, 7, 82400781319),
    (17, 964553879, 1000606143, 6, 7, 13451359999),
)
SHORT = ((0, 0, 1), (0, 1, 1), (1, 1, 1), (2, 3, 5), (4, 3, 5),
         (4, 5, 5), (4, 2, 1), (5, 3, 5), (7, 8, 5), (6, 9, 5), (6, 10, 3))


class Node(NamedTuple):
    a: F
    y: F
    k: int
    leaves: int
    depth: int
    left: int
    right: int


def down(x):
    return F(x * GRID // 1, GRID)


def certificate(c, s, recipe):
    """Round the capacities down, then check local time and width obligations."""
    def volume(t):
        return c * (c + t.k * s) * t.y

    v = F(2)
    for _ in range(1, BASE_STEPS):
        v = 1 + v / (c + s)
    assert 1 < c and 0 < s < 1 and c + s < 2 and 2 <= v < (c+s)/(c+s-1)
    assert s * (v - 1) < 1
    base = Node(F(1), down(v / (c * (c+s))), 1, 1, 1, -1, -1)
    assert volume(base) <= v
    nodes = [base]
    ids = [0]
    for i, j, times in recipe:
        assert 0 <= i < len(ids) and 0 <= j < len(ids) and times > 0
        l_id, r_id = ids[i], ids[j]
        for _ in range(times):
            l, r = nodes[l_id], nodes[r_id]
            a = down(min(l.a, l.y * r.a))
            y = down((l.a + l.y * volume(r)) / (c * (c + (r.k+1)*s)))
            p = Node(a, y, r.k + 1, l.leaves+r.leaves, max(l.depth, r.depth+1),
                     l_id, r_id)
            # Scale parent to 1. The speedup uses x and the right call has scale z.
            x, z = l.a, l.y
            assert 0 < a <= x <= 1 and a <= r.a*z and y > 0
            assert volume(p) - x <= volume(r)*z and p.k == r.k + 1
            assert volume(r) >= (r.k + 1)*r.a  # Covers padding a short tail to x.
            # Popping the selector sees x, right output width z, and right time c*z.
            m = max(x, z, c*z)
            assert m == c*z and s*m < x
            assert (c+l.k*s)*m <= volume(l)
            nodes.append(p)
            l_id = len(nodes) - 1
        ids.append(l_id)
    root = nodes[-1]
    assert root.a > c*s and root.y > 1
    scale = (max(s/root.a, (c + root.k*s)/volume(root)) + 1/c) / 2
    assert s < root.a*scale and c+root.k*s < volume(root)*scale
    assert c*c*scale < c and s*c*scale < s
    return nodes, scale


def raw_replay():
    """Run the short proof as individual BW rules. Integer ticks round costs up."""
    c, s = F("1.6962"), F("0.1")
    nodes, scale = certificate(c, s, SHORT)
    unit = 10**60
    # Input exponent 1, initial time 10*c and space 10*s, dummy top width 1.
    widths = [unit, unit]
    time, space = int(10*c*unit), unit
    initial = time
    pushes = pops = 0
    peak = 1

    def ceil_mul(n, ratio):
        return (n * ratio.numerator + ratio.denominator - 1) // ratio.denominator

    def speed(x):
        nonlocal time, pushes, peak
        assert space < x <= time and min(widths[1:]) >= space
        time = time - x + space
        old = widths.pop()
        widths.extend((max(old, x), max(old, space)))
        pushes += 1
        peak = max(peak, len(widths)-1)

    def slow():
        nonlocal time, space, pops
        m = max(widths.pop(), widths[-1], time)
        time, space = ceil_mul(m, c), ceil_mul(m, s)
        pops += 1

    def visit(index, budget):
        p = nodes[index]
        if p.left < 0:
            for _ in range(BASE_STEPS):
                speed(budget)
                slow()
            return
        left = nodes[p.left]
        speed(ceil_mul(budget, left.a))
        visit(p.right, ceil_mul(budget, left.y))
        slow()
        visit(p.left, budget)

    visit(len(nodes)-1, ceil_mul(10*unit, scale))
    slow()
    assert widths == [unit] and time < initial and space < unit
    assert pushes == (BASE_STEPS+1)*nodes[-1].leaves-1 == pops-1
    assert peak == nodes[-1].depth+1 == 8 and pushes == 394354
    assert time * 10**9 <= initial * 990892227
    print("raw c=1.6962 pushes", pushes, "pops", pops, "peak", peak,
          "final/initial <=", (time*10**9+initial-1)//initial, "/ 10^9")


def pruning_counterexample():
    """Compare support lines in reciprocal BW coordinates, without rounding."""
    c, s = F("1.6964"), F("0.1")

    def d(k):
        return c*(c+k*s)

    def compose(p, r):
        a, y, _ = p
        b, z, m = r
        return min(a, y*b), (a+y*d(m)*z)/d(m+1), m+1

    u, v, y, h = map(F, ("0.19", "0.9963", "0.9965", "0.00001"))
    q = (u, v, 7)
    p = (u*y, y, 7)
    slope = d(7)*v
    first = (p[0]+h*slope, y-h, 7)
    last = (p[0]-h*slope, y+h, 7)
    # The four arguments are weakenings of a non-winning, attainable donor.
    rec = ((0, 0, 1), (0, 1, 1), (1, 1, 1), (2, 3, 80), (4, 3, 54),
           (4, 5, 1), (4, 6, 1), (4, 2, 1), (8, 5, 80), (6, 9, 80), (7, 10, 25))
    nodes, _ = certificate(c, s, rec)
    donor = nodes[-5]  # use 21 of the last 25 repetitions
    assert donor.k == 7 and donor.a > F("0.41") and donor.y > F("0.997")
    for t in nodes[:-4]:
        assert (c+s)/d(t.k) < t.y < 1 and c*s*t.y < t.a <= 1
    for a,b,k in (first, p, last, q):
        assert a <= donor.a and b <= donor.y and k == donor.k
    assert first[0] > p[0] > last[0] and first[1] < p[1] < last[1]
    assert all(2*b == a+t for a,b,t in zip(first, p, last))
    assert first[0] > first[1]*u and p[0] == p[1]*u and last[0] < last[1]*u
    target = compose(p, q)
    gamma = [first, last, q]
    others = gamma + [compose(a,b) for a,b in product(gamma, repeat=2)]
    for a,b,k in others+[p,target]:
        assert c*s*b < a <= 1 and 0 < b < 1 and k <= 8
        assert 0 < (c+s)/(d(k)*b) < 1
    def line(t):
        return t[0] + 3*t[1]
    gap = line(target)-max(map(line, others))
    assert gap == F(19, 10**7)
    print("BW 8.22 support gap", gap, "against", len(others), "lines")


def ledger_check():
    """Three blocks, one work bit. Each may choose its last write from its read."""
    alphabet = (-1, 0, 1)  # absent, write zero, write one
    actions = [(True, x, y) for x, y in product(alphabet, repeat=2)]
    actions += [(False, x, x) for x in alphabet]
    checked = 0
    for prog in product(actions, repeat=3):
        last, value = -1, 0
        needed = set()
        true = []
        for i, (reads, zero, one) in enumerate(prog):
            if reads and last >= 0:
                needed.add(last)
            write = one if value else zero
            true.append((value if reads else -1, write))
            if write >= 0:
                last, value = i, write
        best = 4
        for records in product(alphabet, repeat=3):
            checked += 1
            trace = []
            valid = True
            for i, (reads, zero, one) in enumerate(prog):
                source = max((j for j in range(i) if records[j] >= 0), default=-1)
                entry = records[source] if source >= 0 else 0
                if reads:
                    for j in range(i):
                        if j == source and trace[j][1] != entry:
                            valid = False
                        if j > source and trace[j][1] >= 0:
                            valid = False
                trace.append((entry if reads else -1, one if entry else zero))
            if valid:
                assert trace == true
                best = min(best, sum(x >= 0 for x in records))
        assert best == len(needed)
    assert checked == 46656
    print("adaptive block/record combinations", checked)


def additional_checks():
    def cubic(x):
        return x**3 - x**2 - 2*x + 1
    assert cubic(F("1.8019377358")) < 0 < cubic(F("1.8019377359"))
    for delta, _, value, _ in CASES:
        s, c = F(delta), F(value)
        assert c+s < 2
        # Clock-preserving power-1/2 space would not improve a fresh slowdown
        # in the four requested rows. For large space this comparison reverses.
        assert (c/2 > s) == (s <= F("0.5"))
        for i in range(41):
            r = (c-s)*i/40
            assert max(r+s, c-r) >= (c+s)/2
            assert max(r+c/2, c-r) >= 3*c/4
    # Exact local bound for the literal ADD recursion and explicit table.
    for d, m in product((2, 4), (3, 7, 15)):
        count = 1
        for height in range(1, 16):
            count *= 2*d*m
            assert count == (2*d*m)**height
    for b in range(1, 10):
        # The multilinear weight at the all-2 vector over the prime field F_5.
        # Factors are 2 and -1, hence a Boolean-table delta always changes it.
        for ones in range(2*b+1):
            assert (pow(2, ones, 5)*pow(-1, 2*b-ones, 5)) % 5
    # One bit of sensitivity per true path edge. Check the component count on
    # all small supersets of the designated endpoint hits within the query cap.
    checked = 0
    for m in range(3, 16):
        for q in range(1, (m-1)//2+1):
            k = (m-1)//(2*q)
            forced = sum(1 << (2*q*i) for i in range(1, k+1))
            for hits in range(1 << m):
                if hits & forced != forced or hits.bit_count() > k*q:
                    continue
                roots = (hits & ~(hits << 1) & ~1).bit_count()
                assert 2*roots >= k
                checked += 1
    # Repeated sparse-read simulation, dimensions normalized by the initial
    # Cook-Levin length exponent. First iteration includes a dummy quantifier.
    c, r, p = F("1.6"), F("0.61"), F("0.624")
    assert c-1 < r <= p < 1/c
    z = F(1)
    rounds = 0
    while z > p:
        assert p*z <= p
        z = max(p, (c-r)*z)
        rounds += 1
    assert rounds == 47 and c*z == F(624, 625) and c*c*z < c
    assert checked == 23619
    print("CM, cubic, cuts OK, hit masks", checked, "sparse rounds", rounds,
          "time ratio", c*z)


def main():
    assert len(CASES) == len(EXPECTED)
    for (delta, no, value, recipe), row in zip(CASES, EXPECTED):
        s, c = F(delta), F(value)
        assert c > F(no)
        nodes, scale = certificate(c, s, recipe)
        t = nodes[-1]
        gain = (c - F(no) + F(1, 10**5))*10**6
        assert (gain, t.a*10**9//1, t.y*10**9//1, t.k, t.depth+1,
                2*(BASE_STEPS+1)*t.leaves-1) == row
        print("delta", delta, "c", value, "A,Y floors /10^9", t.a*10**9//1, t.y*10**9//1,
              "k", t.k, "peak", t.depth+1, "leaves", t.leaves, "moves", 130*t.leaves-1)
        assert 1-c*scale > F(1, 10**8)
    raw_replay()
    pruning_counterexample()
    ledger_check()
    additional_checks()


if __name__ == "__main__":
    main()
