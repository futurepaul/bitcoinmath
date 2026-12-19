"""Finite audits for 66S. Standard library, integers and rational probabilities."""
from collections import Counter
from copy import deepcopy
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod


def check(ok, why):
    if not ok:
        raise RuntimeError(why)


def words(p, n):
    return product(range(p), repeat=n)


def rank(rows, p):
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            x = v[j]
            if x % p:
                if j not in pivots:
                    pivots[j] = [a * pow(x, -1, p) % p for a in v]
                    break
                v = [(a-x*b) % p for a, b in zip(v, pivots[j], strict=True)]
    return len(pivots)


# Orientation for the catalogue. The reference below uses a separate incidence law.
EDGES = ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
         (0, 3), (1, 4), (2, 5))
WALKS = ((0, 1, 2, 0), (3, 4, 5, 3), (0, 3, 4, 1, 0),
         (1, 4, 5, 2, 1), (2, 5, 3, 0, 2))


def catalogue():
    moves = {}
    for e, path in enumerate((0, 0, 0, 1, 1, 1, 2, 3, 4)):
        cycle = WALKS[path]
        hops = set(zip(cycle, cycle[1:]))
        delta = {j: 1 if edge in hops else -1 for j, edge in enumerate(EDGES)
                 if edge in hops or edge[::-1] in hops}
        for label in range(5):
            before = {i: label if i == e else 0 for i in delta}
            after = {i: (before[i]+step) % 5 for i, step in delta.items()}
            moves[e, label] = before, after
    return moves


def boundary(z):
    a, b, c, d, e, f, g, h, i = z
    return tuple(x % 5 for x in (a-c+g, b-a+h, c-b+i, d-f-g, e-d-h, f-e-i))


@cache
def flows():
    # Choose a, b, c, d freely and solve for the other five entries.
    out = set()
    for a, b, c, d in words(5, 4):
        g, h, i = 2-a+c, 4-b+a, 1-c+b
        f = d-g-3
        e = d+h+1
        out.add(tuple(v % 5 for v in (a, b, c, d, e, f, g, h, i)))
    check(len(out) == 625 and {boundary(v) for v in out} == {(2, 4, 1, 3, 1, 4)},
          "entire flow fibre")
    return out


def verify_moves(moves):
    deltas = ((1, 1, 1, 0, 0, 0, 0, 0, 0), (0, 0, 0, 1, 1, 1, 0, 0, 0),
              (-1, 0, 0, 1, 0, 0, 1, -1, 0), (0, -1, 0, 0, 1, 0, 0, 1, -1),
              (0, 0, -1, 0, 0, 1, -1, 0, 1))
    if set(moves) != set(product(range(9), range(5))):
        return False
    for (j, a), (old, new) in moves.items():
        direction = next(z for z in deltas if z[j] == 1)
        if set(old) != {i for i, d in enumerate(direction) if d} or set(new) != set(old):
            return False
        if old[j] != a or sum(old.values()) != a:
            return False
        if any((new[k]-old[k]) % 5 != direction[k] % 5 for k in old):
            return False
    return True


def prism():
    table = catalogue()
    check(verify_moves(table), "oriented pairs")
    rows = []
    hits = 0
    for before, after in table.values():
        rows.append([int(after.get(i) == v)-int(before.get(i) == v)
                     for i in range(9) for v in range(1, 5)])
        matches = [z for z in flows() if all(z[k] == v for k, v in before.items())]
        check(len(matches) == (5 if len(before) == 3 else 1), "prescribed cycle fibre")
        for z in matches:
            check(tuple(after.get(i, x) for i, x in enumerate(z)) in flows(), "paired endpoint")
            hits += 1
    return len(rows), hits, rank(rows, 2), rank(rows, 3)


def support_masks(columns, p):
    return {sum(1 << i for i, v in enumerate(columns) if
                sum(a*b for a, b in zip(v, dual, strict=True)) % p)
            for dual in words(p, len(columns[0]))} - {0}


def decision_lists():
    # F2 x F3 with rank two on each side. Columns are in fixed labelled order.
    A = ((1, 0), (0, 1), (1, 1))*3
    B = ((1, 0), (1, 1), (0, 1), (1, 2), (1, 0), (0, 1), (1, 1), (1, 2), (0, 1))
    tests = support_masks(A, 2) | support_masks(B, 3)
    full = (1 << len(A))-1

    @cache
    def build(unseen):
        out = {0, unseen}
        for mask in tests:
            hit = unseen & mask
            if hit:
                for tail in build(unseen ^ hit):
                    out.update((tail, hit + tail))
        return out

    patterns = build(full)
    # Independent decision stump check, columns representing projective classes.
    ref = set()
    for col in (A, B):
        for direction in set(col):
            ref.add(sum(2**i for i, pair in enumerate(col) if pair != direction))
    check(tests == ref, "projective directions")
    for label in range(full+1):
        remaining = set(range(len(A)))
        while len({(label >> i) & 1 for i in remaining}) > 1:
            remove = set()
            for mask in ref:
                piece = {i for i in remaining if mask >> i & 1}
                if len({(label >> i) & 1 for i in piece}) == 1:
                    remove.update(piece)
            if not remove:
                break
            remaining -= remove
        check((label in patterns) == (len({label >> i & 1 for i in remaining}) <= 1),
              "all decision labels")
    shattered = [m.bit_count() for m in range(full+1)
                 if len({z & m for z in patterns}) == 2**m.bit_count()]
    check(max(shattered) <= 2*(rank(A, 2)+rank(B, 3)), "VC estimate")
    return len(patterns), len(shattered), max(shattered)


def lifted():
    # Each site has two proposals. First touch must stop even on a missed proposal.
    sites = (((1, 0), (0, 1)), ((0, 1), (1, 1)), ((0, 0), (1, 0)), ((1, 1), (1, 1)))
    tests = tuple(product((2, 3), ((0, 1), (1, 0), (1, 1))))
    count = 0
    for order in permutations(tests, 3):
        for pick in words(2, 4):
            for color in (2, 3):
                expected = []
                encoded = []
                for j, (pair, i) in enumerate(zip(sites, pick, strict=True)):
                    for p, (x, y) in order:
                        h = [(x*a+y*b) % p for a, b in pair]
                        if any(h):
                            if p == color and h[i]:
                                expected.append(j)
                            break
                    vector = pair[i]+pair[0]+pair[1]
                    forms = ((p, (0,)*k+w+(0,)*(4-k), k == 0 and color == p)
                             for p, w in order for k in (0, 2, 4))
                    if next((bit for p, row, bit in forms
                             if sum(a*b for a, b in zip(vector, row, strict=True)) % p), False):
                        encoded.append(j)
                check(encoded == expected, "lifted first touch")
                count += 1
    return count


def quota(counts):
    # Nonzero F3^2 columns in the four projective directions.
    size = sum(counts)
    return tuple(size-v for v in counts), size


@cache
def packing(counts):
    best = 0
    for i, j in combinations(range(4), 2):
        if counts[i] and counts[j]:
            rest = list(counts)
            rest[i] -= 1
            rest[j] -= 1
            best = max(best, 1+packing(tuple(rest)))
    return best


def quotas():
    n = gaps = 0
    for mult in words(5, 4):
        singles, union = quota(mult)
        success = min(singles) >= 4 and union >= 8
        check(success == (packing(mult) >= 4), "four disjoint bases")
        gaps += int(min(singles) >= 4 and not success)
        n += 1
    check(min(quota((2, 1, 2, 2))[0]) == 5 and packing((2, 1, 2, 2)) == 3,
          "rank two union required")
    return n, gaps


# S has four ternary bases, R has more binary hits in each nonzero direction.
S = ((1, 1, 0), (2, 0, 1), (3, 1, 1), (0, 1, 2),
     (0, 0, 1), (0, 1, 1), (0, 1, 2), (0, 1, 0))
R = ((1, 2, 1), (2, 1, 1), (3, 1, 0), (1, 0, 2), (2, 2, 0), (3, 2, 2))


def add_columns(cols):
    distribution = Counter({(0, 0, 0): 1})
    for a, b, c in cols:
        update = distribution.copy()
        for (x, y, z), mass in distribution.items():
            update[x ^ a, (y+b) % 3, (z+c) % 3] += mass
        distribution = update
    return dict(distribution)


@cache
def enumerated():
    counts = Counter()
    signs = Counter()
    cols = S+R
    for choices in words(2, len(cols)):
        used = [col for col, take in zip(cols, choices, strict=True) if take]
        u = sum(x & 1 for x, _, _ in used) % 2
        v = sum(x >= 2 for x, _, _ in used) % 2
        mask = "".join(map(str, choices))
        check((u, v) == tuple(sum(int(x) for x, y in zip(mask, row, strict=True) if y == "1") % 2
                              for row in ("10100000101101", "01100000011011")), "binary word labels")
        key = (u+2*v, sum(y for _, y, _ in used) % 3, sum(z for _, _, z in used) % 3)
        counts[key] += 1
        signs[key] += (-1)**sum(choices[i] for i in MINOR)
    return dict(counts), dict(signs)


def permanent(index):
    return sum(prod(S[j][p] for j, p in zip(index, perm, strict=True))
               for perm in permutations((1, 1, 2, 2))) % 3


MINOR = (0, 1, 2, 4)


def mixed():
    check("".join(str(v) for column in S+R for v in column) ==
          "110201311012001011012010121211310102220322", "switch labels")
    for j in range(0, len(S), 2):
        check(rank([v[1:] for v in S[j:j+2]], 3) == 2, "basis")
    for a in (1, 2, 3):
        def weight(rows):
            return sum((x & a).bit_count() % 2 for x, _, _ in rows)
        check(weight(R) > weight(S), "strict inequality")
    total, signs = enumerated()
    check(total == add_columns(S+R) and set(total) == set(product(range(4), range(3), range(3))),
          "full CRT multiplicities")
    coeff = permanent(MINOR)
    check(coeff != 0, "nonzero repeated-row minor")
    # Walsh sum over a binary coset, in F3. Each of four top signs costs -1/2.
    predicted = 2**(len(S+R)-2)*coeff*pow(2, -4, 3) % 3
    check(set(signs) == set(total), "signed support")
    check({v % 3 for v in signs.values()} == {predicted},
          "signed coset coefficients")
    # Two identical columns give full marginal ranges but miss half the pairs.
    check(add_columns(((1, 1, 0),)*2) == {(0, 0, 0): 1, (1, 1, 0): 2, (0, 2, 0): 1},
          "marginal failure")
    tie = [x for x in words(2, 6) if sum(x) % 3 == 0 and (x[0]+x[1]+x[4]+x[5]) % 2]
    check(tie and sum((-1)**(x[0]+x[1]) for x in tie) % 3 == 0, "tied top degree")
    return len(total), sum(total.values()), sum(bool(permanent(i)) for i in combinations(range(8), 4))


def kernel():
    output = Counter()
    for x, y, z, w in words(6, 4):
        output[(x+y+3*z) % 6, (2*x+2*y) % 6, (4*w) % 6] += 1
    return dict(output)


def kernel_spec():
    # Eliminate y via the first output. There are six choices each of x and z.
    return {(a, (2*a) % 6, c): 72 for a in range(6) for c in (0, 2, 4)}


def virtual():
    by_lift = Counter()
    direct = Counter()
    for x, y, z in words(5, 3):
        a, b, c = x == 4, y == 3, z == 2
        for i, j, k in product(range(2), range(2), range(6)):
            change = k-b-2*(i == 0)-3*j
            check(k-change == sum((b, not i, not i, j, j, j)), "signed subtotal")
            if (i-a-b-c) % 2 == (j ^ i ^ a) == change % 6 == 0:
                by_lift[i, j, k, (k != 4)] += 1
        u, v, w = x in (4,), y in (3,), z in (2,)
        r = int(u ^ v ^ w)
        s = int(v != w)
        subtotal = sum((v, not r, not r, s, s, s)) % 6
        direct[r, s, subtotal, subtotal in {0, 1, 2, 3, 5}] += 1
    check(by_lift == direct, "triangular lifts")
    check(sum(by_lift.values()) == 125, "all lifted words")
    cases = 0
    for q in (2, 3, 6):
        for old, child, target, guess in product(range(q), range(2), range(q), range(2)):
            prior = old == target
            shifted = old == (target-1) % q
            clauses = (child or prior or not guess, child or not prior or guess,
                       not child or not guess or shifted, not child or guess or not shifted)
            check(all(clauses) == (guess == ((old+child) % q == target)), "signed append")
            cases += 1
    return len(direct), cases


def baseline(word):
    # Initial label 4 before 3, rotating both labels through the five cases.
    common = []
    for j in range(5):
        common.append(sum((i+d) % 5 == (j+1) % 5 for i, v in enumerate(word)
                          for d in (v, -v, 0, 1, 1, 1, 2, 2, 2)) % 2)
    fixed = (3, 0, 4, 1, 2, 1, 4, 3, 2)
    return tuple((common[j] + fixed.count((j+1) % 5) + fixed[:i].count(j)
                  + sum((i+d) % 5 == j for d in (v, 1, 2))) % 2
                 for j in range(5) for i, v in enumerate(word))


def base_spec(word):
    # Materialize all links, concatenate explicit append strings, then count.
    fixed = '304121432'
    links = fixed
    private = []
    for i, move in enumerate(word):
        ring = '0123401234'[i % 5:][:5]
        links += ''.join(ring[k] for k in ((1, 4, 0) if move else (0, 0, 0)))
        links += ring[1]*3 + ring[2]*3
        private.append(ring[move]+ring[1:3])
    out = []
    for target, start in ('01', '12', '23', '34', '40'):
        prefix = ''
        for tag, char in zip(private, fixed+'!', strict=True):
            out.append((links.count(start)+(prefix+tag).count(target)) & 1)
            prefix += char
    return tuple(out)


def old_cube():
    n = 0
    for w in words(2, 10):
        values = baseline(w)
        check(values == base_spec(w), "literal label pairs")
        n += len(values)
    return n


# A fair rank-two response (x,y,x+y,x) or a tied guard (x,x,0,x).
EVENTS = (frozenset({2, 3}), frozenset({1, 3}), frozenset({1, 2}), frozenset({2, 3}))
TIED = (frozenset({1}), frozenset({1}), frozenset(), frozenset({1}))


def chain(events, n, order, depth):
    # Keep the actual positive intersection. Absorb inclusions via the guard.
    sums = Counter()
    frontier = Counter()

    def visit(cell, carried, labels, level):
        if level == depth:
            frontier[level] += len(cell)
            return
        active = []
        seen = set()
        for i in labels:
            part = events[i] & cell
            if part == cell:
                carried = carried | part
            elif part and part not in seen:
                active.append(i)
                seen.add(part)
        sums[level] += len(cell-carried)
        if cell <= carried:
            return
        earlier = []
        for i in active:
            visit(cell & events[i], carried, earlier, level+1)
            earlier.append(i)

    visit(frozenset(range(n)), frozenset(), order, 0)
    low = sum((-1)**j * Q(v, n) for j, v in sums.items())
    remainder = Q(sum(frontier.values()), n)
    return (1-low, 1-low+remainder) if depth % 2 else (1-low-remainder, 1-low)


def history():
    forced = (frozenset({0, 1}),)*2
    check(chain(forced, 2, (1, 0), 1) == (1, 1), "overlapping absorbed events")
    total = 0
    branches = ((EVENTS, 4, Q(1, 2)), (TIED, 2, Q(1, 4)), ((frozenset(),)*4, 1, Q(1, 4)))
    for order in permutations(range(4)):
        for depth in range(1, 6):
            lo = hi = Q(0)
            for events, size, guard in branches:
                lower, upper = chain(events, size, order, depth)
                exact = Q(sum(any(t in e for e in events) for t in range(size)), size)
                check(lower <= exact <= upper, "signed frontier")
                lo += guard*lower
                hi += guard*upper
            check(lo <= Q(1, 2) <= hi, "charged guard")
            if depth >= 3:
                check(lo == hi == Q(1, 2), "dependent response deletion")
            total += 1
    return total


def merges(block):
    reached = {0}
    for layer in range(4):
        reached = {w+s for w in reached for s in (0, 1) if block.get((layer, w)) != s}
    ends = set()
    for w in reached:
        nodes = {1}
        for _ in range(2):
            nodes = {2*u+s for u in nodes for s in (0, 1) if block.get((4+w, u)) != s}
        ends.update((w, u-4) for u in nodes)
    return ends


def path_reference():
    lookup = []
    for word in words(2, 4):
        w = sum(word)
        steps = [((i, sum(word[:i])), s) for i, s in enumerate(word)]
        for leaf, (a, b, fork) in enumerate(((0, 0, 2), (0, 1, 2), (1, 0, 3), (1, 1, 3))):
            tree = ((4, 5, 6, 7, 8)[w])
            lookup.append(((w, leaf), steps+[((tree, 1), a), ((tree, fork), b)]))
    return lookup


def path_pairs(block):
    return {end for end, path in PATHS if all(block.get(key) != a for key, a in path)}


PATHS = path_reference()


def suppliers():
    keys = sorted({k for _, path in PATHS for k, _ in path})
    count = 0
    for size in range(3):
        for pivots in combinations(keys, size):
            for signs in words(2, size):
                block = dict(zip(pivots, signs, strict=True))
                actual = merges(block)
                check(actual == path_pairs(block), "exact weight and leaf")
                check(len({w for w, _ in actual}) >= 5-size, "weight loss")
                check(any(all((w, i) in actual for i in range(4)) for w in range(5)),
                      "an untouched tree")
                count += 1
    return count


def bills():
    for depth in range(3, 43):
        m = depth-2
        rate = Q(1, 2**m + 2**(m-1)-1)
        stages = [Q(0)]
        for _ in range(m):
            stages.append(rate+2*stages[-1])
        check(stages == [(2**i-1)*rate for i in range(m+1)], "scan rate")
        check(rate+sum(stages[-2:]) == 1 and stages[-1] < 1, "mass and scratch")
    # Check the VC union bound on the small test independently.
    return depth-2, sum(comb(9, j) for j in range(9))


def data_checks():
    word = (0, 1, 1, 0, 1, 0, 1, 0, 1, 0)
    block = {(5, 1): 0, (6, 2): 1}
    w = dict(moves=catalogue(), loads=quota((2, 1, 2, 2)), joint=add_columns(S+R),
             kernel=kernel(), old=baseline(word), paths=merges(block),
             mass=chain(EVENTS, 4, (0, 1, 2, 3), 3), minor=permanent(MINOR))
    tests = dict(moves=lambda v: verify_moves(v["moves"]),
                 loads=lambda v: v["loads"] == ((5, 6, 5, 5), 7),
                 joint=lambda v: v["joint"] == enumerated()[0],
                 kernel=lambda v: v["kernel"] == kernel_spec(),
                 old=lambda v: v["old"] == base_spec(word),
                 paths=lambda v: v["paths"] == path_pairs(block),
                 mass=lambda v: v["mass"] == (Q(3, 4), Q(3, 4)),
                 minor=lambda v: v["minor"] == 1)
    changes = {}

    def damage(label, key, val):
        obj = deepcopy(w)
        obj[key] = val
        changes[label] = (key, obj)

    moves = deepcopy(w["moves"])
    del moves[8, 4]
    damage("omit one choice", "moves", moves)
    moves = deepcopy(w["moves"])
    moves[7, 2][1][7] = 1
    damage("reverse designated link", "moves", moves)
    moves = deepcopy(w["moves"])
    moves[1, 3] = moves[1, 4]
    damage("wrong initial label", "moves", moves)
    moves = deepcopy(w["moves"])
    moves[0, 1][0][1], moves[0, 1][1][1] = 1, 2
    damage("shift another cycle coordinate", "moves", moves)
    moves = deepcopy(w["moves"])
    moves[0, 1] = moves[1, 1]
    damage("shift label keep total", "moves", moves)
    damage("spurious rank two pass", "loads", ((5, 6, 5, 5), 8))
    damage("wrong singleton", "loads", ((6, 5, 5, 5), 7))
    for key in ("joint", "kernel"):
        d = dict(w[key])
        del d[0, 0, 0]
        damage("drop zero "+key, key, d)
        d = dict(w[key])
        second = next(x for x in d if x != (0, 0, 0))
        d[second] -= 1
        d[0, 0, 0] += 1
        damage("move one preimage "+key, key, d)
        damage("set of outputs "+key, key, {x: 1 for x in d})
    damage("initial label shifted", "old", w["old"][10:]+w["old"][:10])
    damage("last private bit", "old", w["old"][:-1]+(int(not w["old"][-1]),))
    paths = set(w["paths"])
    paths.remove((0, 0))
    paths.add((1, 0))
    check(paths != w["paths"] and all({p[i] for p in paths} == {p[i] for p in w["paths"]}
                                     for i in range(2)), "same marginals")
    damage("misroute one leaf", "paths", paths)
    damage("cartesian closure", "paths", set(product(range(5), range(4))))
    damage("treat as independent", "mass", (Q(7, 8), Q(7, 8)))
    damage("forget guard", "mass", (Q(1, 2), Q(1, 2)))
    damage("wrong nonzero permanent", "minor", 2)
    return w, tests, changes


def main():
    manifest = ((prism, (45, 165, 36, 36)), (decision_lists, (38, 120, 4)),
                (lifted, 3840), (quotas, (625, 50)), (mixed, (36, 16384, 54)),
                (virtual, (8, 196)), (old_cube, 51200), (history, 120),
                (suppliers, 1251), (bills, (40, 511)))
    for test, expected in manifest:
        actual = test()
        check(actual == expected, (test.__name__, actual))
        print(test.__name__, actual)
    w, tests, mutations = data_checks()
    check(all(t(w) is True for t in tests.values()), "valid data")
    for label, (expected, obj) in mutations.items():
        check([key for key, t in tests.items() if t(obj) is False] == [expected], label)
    check((len(tests), len(mutations)) == (8, 20), "corruption census")
    print("PASS 66S", len(tests), len(mutations))


if __name__ == "__main__":
    main()
