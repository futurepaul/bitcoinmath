"""Finite checks for Seam 48S. Only exact arithmetic. No files or randomness."""

from fractions import Fraction as Q
from itertools import product
from math import comb


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            a = v[j]
            if not a:
                continue
            if j in pivots:
                v = [(x - a * y) % p for x, y in zip(v, pivots[j], strict=True)]
            else:
                pivots[j] = [(x * pow(a, -1, p)) % p for x in v]
                break
    return len(pivots)


def dag():
    # A real refutation with a long shared computation between x and -x.
    # Keys > 1 stand for signed M_{6,0} of sums of distinct literals.
    rounds, n = 16, 12
    rows = [tuple(int(i != j) for i in range(n)) for j in range(n)]
    check([rank(rows, p) for p in (2, 3)] == [n, n], "dense simultaneous rank")
    clauses, parents, levels = [], [], []

    def add(c, pred=(), cut=None):
        c = frozenset(c)
        if len(pred) == 1:
            check(clauses[pred[0]] <= c, "weakening")
        if len(pred) == 2:
            l, r = (clauses[i] for i in pred)
            check(cut in l and -cut in r, "cut signs")
            check((l - {cut}) | (r - {-cut}) == c, "cut union")
        clauses.append(c)
        parents.append(pred)
        levels.append(level)
        return len(clauses) - 1

    level = 0
    current = add({1})
    for level in range(1, rounds + 1):
        a, b = 2 + (2 * level) % n, 2 + (2 * level + 1) % n
        top = add({1, a, b}, (current,))
        left = add({1, -a}, (current,))
        right = add({1, -b}, (current,))
        extra = add({1, -a, -b}, (current,))
        u = add({1, b}, (top, left), a)
        v = add({1, a}, (top, right), b)
        w = add({1, -b}, (v, extra), a)
        current = add({1}, (u, w), b)
    level += 1
    neg = add({-1})
    sink = add(set(), (current, neg), 1)
    uses = [sum(i in ps for ps in parents) for i in range(sink + 1)]
    check(all(uses[:-1]) and not uses[sink], "unused line")
    check(sum(x > 1 for x in uses) == 2 * rounds, "shared clauses")
    # Check truth on the entire Boolean cube as well as syntactic validity.
    seen = [set() for _ in rows]
    for x in product(range(2), repeat=n):
        vals = [None, x[0]]
        for i, row in enumerate(rows):
            test = sum(a * b for a, b in zip(row, x, strict=True)) % 6 == 0
            vals.append(test)
            seen[i].add(test)
        truth = [any(bool(vals[abs(j)]) == (j > 0) for j in c) for c in clauses]
        for i, ps in enumerate(parents):
            if ps:
                check(truth[i] or not all(truth[j] for j in ps), "unsound")
    check(all(s == {False, True} for s in seen), "constant modular test")

    # Actual recursive replay, retaining only separators and pending parents.
    live, made = set(), []
    peak = 0

    def replay(lo, hi, target):
        nonlocal peak
        check(lo <= levels[target] <= hi and target not in live, "entry")
        before = live.copy()
        mid = (lo + hi) // 2
        for v in range(target + 1):
            if levels[v] != mid or v in live:
                continue
            saved = live.copy()
            for u in parents[v]:
                if u not in live:
                    if levels[u] < mid:
                        replay(lo, mid - 1, u)
                    else:
                        check(levels[u] > mid, "missing separator parent")
                        replay(mid + 1, hi, u)
            check(set(parents[v]) <= live, "illegal placement")
            live.add(v)
            made.append(v)
            peak = max(peak, len(live))
            live.intersection_update(saved | {v})
        if levels[target] != mid:
            if levels[target] < mid:
                replay(lo, mid - 1, target)
            else:
                replay(mid + 1, hi, target)
        live.intersection_update(before | {target})
        check(live == before | {target}, "return")

    replay(0, level, sink)
    check(live == {sink} and set(made) == set(range(sink + 1)), "replay coverage")
    check(peak <= 10 * (level + 1).bit_length() and len(made) > sink + 1, "replay bound")
    # Re-convergence cannot be billed by path count.
    path = []
    for ps in parents:
        path.append(sum(path[i] for i in ps) if ps else 1)
    check(path[sink] > 2**rounds, "too few paths")
    check(sum(len(c) > 1 for c in clauses) == 7 * rounds, "wide graph")
    print(f"DAG lines={sink+1} reused={sum(x>1 for x in uses)} paths={path[sink]} "
          f"placements={len(made)} peak={peak} joint-ranks={n},{n}")


def prism(u):
    # Top and bottom cycles oriented the same way, three verticals down.
    a, b, c, d = u
    return (a, b, c, d, (d+a-b) % 5, (d+a-c) % 5, (c-a) % 5, (a-b) % 5, (b-c) % 5)


def mix_and_switch():
    flows = [prism(u) for u in product(range(5), repeat=4)]
    stars = set()
    for z in flows:
        for i in range(3):
            check((z[i] - z[(i-1) % 3] + z[6+i]) % 5 == 0, "top")
            check((z[3+i] - z[3+(i-1) % 3] - z[6+i]) % 5 == 0, "bottom")
        stars.add((z[0], z[2], z[6]))
    triples = set(product(range(5), repeat=3))
    check(stars == {s for s in triples if (s[0]-s[1]+s[2]) % 5 == 0}, "lost vertex")
    for p in (2, 3):
        for base in range(5):
            diffs = []
            for i, j in product(range(5), repeat=2):
                diffs.append([int((base+i+j) % 5 == k) - int((base+i) % 5 == k)
                              - int((base+j) % 5 == k) + int(base == k) for k in range(5)])
            check(rank(diffs, p) == 4, "nonconstant unary annihilator")
    # Exact joint corrections around a NONZERO baseline, using two prisms.
    def readings(z):
        return (sum(x != i % 5 for i, x in enumerate(z)) % 6,
                sum(x != (2*i+1) % 5 for i, x in enumerate(z)) % 6)

    base = flows[141]
    bias = readings(base)
    changes = {}
    for z in flows:
        val = readings([(a+b) % 5 for a, b in zip(base, z, strict=True)])
        changes[tuple((x-y) % 6 for x, y in zip(val, bias, strict=True))] = z
    pairs = {}
    for (a, b), (c, d) in product(changes, repeat=2):
        pairs[(a+c) % 6, (b+d) % 6] = (changes[a, b], changes[c, d])
    check(18 < len(changes) < 36 and len(pairs) == 36, "joint coverage")
    for target, (z1, z2) in pairs.items():
        vals = [readings([(x+y) % 5 for x, y in zip(base, z, strict=True)]) for z in (z1, z2)]
        check(tuple((vals[0][i]+vals[1][i]-2*bias[i]) % 6 for i in range(2)) == target,
              "correction at baseline")

    # For fixed star and F, the two other scores share a free summand W.
    # The two correcting prisms give every (F,W) even after any fixed shifts.
    checked = bad = changed = 0
    for f, star in product(range(6), sorted(stars)):
        x, y, z = star
        g, h = int(x == 0) + int(y == 1), int(z == 2)
        attainable = {((f+w+g) % 6, (2*f+w+h) % 6) for w in range(6)}
        for p, q in ((2, 3), (3, 2)):
            def lift(u, v):
                return (3*u+4*v if p == 2 else 4*u+3*v) % 6

            for a, b in sorted(attainable):
                # Project only the free p-row, preserving F, star and every q-row.
                s, t = lift((f+g) % p, a % q), lift((2*f+h) % p, b % q)
                check((s, t) in attainable, "no joint witness")
                changed += (s, t) != (a, b)
                bad += (lift(0, a % q), lift(0, b % q)) not in attainable
                for bit in (0, 1):
                    new = lift((f+g+bit) % p, (a+bit) % q)
                    check(new == (s+bit) % 6, "recurrence offset")
                    for target in range(6):
                        check((new == target) == (s == (target-bit) % 6), "signed recurrence")
                        checked += 1
                # The whole rank group can be exhausted without a common W across groups.
                check((t-s-f-h+g) % 6 == 0, "lost correlation")
    check(bad and changed and triples - stars, "vacuous projection")
    print(f"CRT prism={len(flows)} responses={len(changes)}->{len(pairs)} "
          f"stars={len(stars)}/{len(triples)} recurrence={checked} changed={changed} naive-bad={bad}")


def thresholds():
    # Independent column types of multiplicities 1, 2, 8, 80 and 90.
    # Deleting a proper subset of a type cannot change either rank.
    weights = (1, 2, 8, 80, 90)
    base = (1, 1, 1, 1, 1)
    out = (0, 1, 1, 1, 1)
    representative = (0, 0, 1, 1, 1)
    outside = (1, 1, 1, 0, 1)
    cases = 0
    for p, q in ((2, 3), (3, 2)):
        def closure(foreign, native, threshold):
            def ranks(drop):
                def restricted(row):
                    return tuple(x for i, x in enumerate(row) if i not in drop)
                return (rank([restricted(v) for v in foreign], p)
                        + rank([restricted(v) for v in native], q))

            start = ranks(set())
            active = [(frozenset(i for i, b in enumerate(mask) if b),
                       sum(w*b for w, b in zip(weights, mask, strict=True)))
                      for mask in product((0, 1), repeat=5)]
            def objective(pair):
                drop, cost = pair
                return threshold*(start-ranks(drop))-cost

            best = max(active, key=objective)
            check(sum(objective(x) == objective(best) for x in active) == 1, "tie")
            drop, cost = best
            check(cost <= 2*threshold*(start-2), "refinement size")
            for sup, expense in active:
                if sup >= drop:
                    check(expense-cost >= threshold*(ranks(drop)-ranks(sup)), "spread")
            return drop

        check(closure([base], [base], 64) == set(), "initial slack")
        low = closure([base, out], [base], 2)
        high = closure([base, representative], [base], 32)
        check(low == {0} and high == {0, 1}, "two distinct refinements")
        check(closure([base, representative], [base], 2) == set(), "need larger spread")
        check(closure([base, outside], [base], 32) == set(), "independent score")
        # Every assignment and shift on the held columns still admits one
        # common offset for an appended literal on the second column type.
        for x in product(range(p), repeat=5):
            val = lambda v: sum(a*b for a, b in zip(v, x, strict=True)) % p
            a = (val(base)-sum(x[j] for j in high)) % p
            check(a == val(representative) and (a+x[1]) % p == val(out), "offset drift")
            cases += 1
    # A second refinement for a native row can lose a column without
    # creating a new foreign dependence. A tight sparse row would fail.
    stable = 0
    for p, q in ((2, 3), (3, 2)):
        native = [[int(i == j) for i in range(10)] for j in range(10)]
        shared = [[1]*10, [i % 2 for i in range(10)]]
        check(rank(native, q) == 10, "native rank across group")
        for i in range(10):
            drop = lambda v: v[:i]+v[i+1:]
            check(rank([drop(v) for v in shared], p) == 2, "old dependence changed")
            check(rank([drop(native[i])], q) == 0, "native residual")
            fragile = [shared[0], native[i]]
            check(rank(fragile, p) == 2 and rank([drop(v) for v in fragile], p) == 1,
                  "missing slack counterexample")
            stable += 1
    print(f"spread closures=8 offset-checks={cases} thresholds=2,32,64 refinements={stable}")


def traps():
    # Exact sixth-root character in F_7 and idempotent truth tables.
    powers = [pow(3, i, 7) for i in range(6)]
    check(len(set(powers)) == 6, "primitive root")
    for x, y in product(range(6), repeat=2):
        check(powers[x]*powers[y] % 7 == powers[(x+y) % 6], "product")
        for mask in range(64):
            table = sum(pow(6, -1, 7) * powers[((x-y-j)*k) % 6]
                        for j in range(6) if mask >> j & 1 for k in range(6)) % 7
            check(table == (mask >> ((x-y) % 6)) & 1, "table")
    check(all(any(x % p == 0 for x in (2, 3)) for p in (2, 3))
          and not any(x % 6 == 0 for x in (2, 3)), "split trap")
    # Mod-five inconsistent triangle. Each vertex can be the unique defect.
    witnesses, taut = set(), 0
    for z in product(range(5), repeat=3):
        bad = [i for i in range(3) if (z[i]-z[i-1]-int(i == 0)) % 5]
        failure = [(int(z[i-1] != a) + int(z[i] != b)) % 6 == 0
                   for i, a, b in product(range(3), range(5), range(5))
                   if (b-a-int(i == 0)) % 5]
        check(any(failure) and sum(failure) == len(bad), "semantic OR")
        if len(bad) == 1:
            witnesses.add(bad[0])
        taut += 1
    check(len(witnesses) == 3, "small local subsets")
    # Independent coordinates give nonzero top difference for both primes.
    cube = list(product(range(2), repeat=6))
    ranks = []
    for p, omega in ((2, 6), (3, 2)):
        chars = [[pow(omega, sum(i*j for i, j in zip(a, x, strict=True)), 7)
                  for x in cube] for a in cube]
        ranks.append(rank(chars, 7))
        check(pow(omega, p, 7) == 1 and ranks[-1] == len(cube), "character basis")
        check(sum((-1)**(6-sum(x))*v for x, v in zip(cube, chars[-1], strict=True)) % 7
              == pow(omega-1, 6, 7) != 0, "full degree")
    print(f"traps split=1 Fourier={36*64} semantic={taut} single-defects={len(witnesses)} "
          f"F7-ranks={ranks[0]},{ranks[1]}")


def lift_and_communication():
    grid = list(product(range(2), repeat=4))
    ip = lambda x, y: sum(i*a*b for i, (a, b) in enumerate(zip(x, y, strict=True), 1)) % 5
    for j in range(5):
        check(ip([int(i == j) for i in range(1, 5)], (1,)*4) == j, "gadget slice")
    # Partial residue transcripts really are rectangles. The IP gate need not be one.
    groups = {}
    for x, y in product(grid, repeat=2):
        a = sum((i+1)*v for i, v in enumerate(x)) % 6
        b = sum((i+2)*v for i, v in enumerate(y)) % 6
        groups.setdefault((a, b), set()).add((x, y))
    mixed = 0
    for block in groups.values():
        check(block == set(product({x for x, _ in block}, {y for _, y in block})), "rectangle")
        mixed += len({ip(x, y) for x, y in block}) > 1
    check(mixed > 0, "signal loss")
    check(rank([[int(ip(x, y) == 0) for y in grid] for x in grid], 7) > 1, "IP rank")
    print(f"lift slice=5 rectangles={len(groups)} nonconstant-IP={mixed}")


def exponents():
    left = right = tie = poly = 0
    for h, i, j in product(range(2, 9), range(24), range(24)):
        mu, delta = Q(i, 24), Q(j, 24)
        if delta > mu or mu + 3*delta >= 1:
            continue
        radius = (1-mu)/3
        x, y = radius/h, (radius-delta)/(h-1)
        z = min(x, y)
        check(z > 0 and max(h*z, delta+(h-1)*z) == radius, "lost power")
        check((x <= y) == (delta <= x), "threshold")
        check(max(1-7*h, 2-7*(h-1)) < -Q(7, 2), "log slack")
        left += x < y
        right += x > y
        tie += x == y
        check(3*(h+1)+Q(21,2) < 3*h+14, "polynomial cap")
        poly += 1
    check(min(left, right, tie) > 0, "missing branch")
    variant = 0
    for i, j, k, h in product(range(12), range(4), range(4), range(2, 9)):
        mu, delta, rho = Q(i, 12), Q(j, 12), Q(k, 12)
        if mu < delta or mu + 3*(delta+rho) >= 1:
            continue
        radius = (1-mu)/3
        z = min(radius/h, (radius-delta-rho)/(h-1))
        check(z > 0 and max(h*z, (h-1)*z+delta+rho) == radius, "foreign-only power")
        check(mu+delta < 1 and rho+delta < 1, "second refinement fits")
        variant += 1
    check(variant > 0, "foreign-only cases")
    # Treewidth exponents and growing interface examples.
    for i in range(1, 24):
        eps = Q(i, 24)
        check(1-eps+eps/2 < 1, "separator power")
        check((eps/4 + 1-eps) < 1-eps/2, "pebble slack")
    check(min(Q(1,2)/6, (Q(1,2)/3-Q(1,8))) == Q(1,24), "mixed example")
    check(sum(comb(8, i)*4**i for i in range(2)) < 2**8, "dimension test")
    print(f"powers first={left} second={right} ties={tie} poly={poly} foreign={variant} widths=23 example=1/24")


def main():
    dag()
    mix_and_switch()
    thresholds()
    traps()
    lift_and_communication()
    exponents()


if __name__ == "__main__":
    main()
