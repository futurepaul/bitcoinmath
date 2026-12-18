"""Seam 53N. Finite, deterministic checks on the constructions in the report."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product
from math import comb

W = frozenset
caught = set()


def check(ok, name):
    if not ok:
        raise RuntimeError(name)


def reject(name, procedure, *args):
    check(name not in caught, "duplicate mutation label")
    try:
        procedure(*args)
    except RuntimeError as exc:
        check(exc.args == (name,), "unexpected rejection " + str(exc))
        caught.add(name)
    else:
        raise RuntimeError("surviving mutant " + name)


def signs(ids):
    return map(W, product(*[(i, -i) for i in ids]))


def words(n, sizes):
    for size in sizes:
        for ids in combinations(range(1, n+1), size):
            yield from signs(ids)


def residual(family, fixed):
    return {w - fixed for w in family if not any(-x in fixed for x in w)}


def peel(family, fixed=W()):
    while True:
        rem = residual(family, fixed)
        if W() in rem:
            return None, rem
        force = next((-x for w in rem if len(w) == 1 for x in w), None)
        if force is None:
            return fixed, rem
        fixed = fixed | {force}


# A small proof language. (literal, reason) proves that literal.
# Zero denotes conflict. A list reason is a private trial of the opposite.
def replay(family, trace, n, damage=""):
    cube = tuple(signs(range(1, n+1)))

    @lru_cache(None)
    def event(w):
        return sum(1 << i for i, v in enumerate(cube) if w <= v)

    def visit(nodes, inherited, domain, height):
        facts = dict(inherited)
        cost, depth = 0, height
        check(nodes and nodes[-1][0] == 0, "missing conflict")
        for idx, (lit, why) in enumerate(nodes):
            check(lit != 0 or idx+1 == len(nodes), "late step")
            check(not lit or (lit not in facts and -lit not in facts), "nonfresh fact")
            target = domain & event(W([-lit]) if lit else W())
            if isinstance(why, list):
                check(lit, "trial of conflict")
                new = dict(facts)
                new[-lit] = 0
                sub, h = visit(why, new, target, height+1)
                cost += 2*sub
                depth = max(h, depth)
            else:
                check(why in family, "unpaid word")
                ctx = why - {-lit}
                check(ctx <= facts.keys(), "missing premise")
                children = [event(why)] + [facts[i] for i in sorted(ctx)]
                if damage == "erase" and any(children[1:]):
                    children = children[:1]
                check(len(children) <= 5, "arity")
                while len(children) > 1:
                    children.append(children.pop() | children.pop())
                check(target & ~children[0] == 0, "leaking cover")
                cost += 1
            if lit:
                facts[lit] = target
        return cost, depth

    return visit(trace, {}, event(W()), 0)


class Cluster:
    """All-positive cycle fixtures. Edges can require two copies at either end."""
    def __init__(self, *parts):
        self.children = ()
        if isinstance(parts[0], int):
            self.ids = parts
            return
        self.children = tuple(sorted(parts, key=lambda c: -len(c.ids)))
        self.ids = sum((c.ids for c in self.children), ())
        self.edges = [W(u.ids[:2]) | W(-x for x in v.ids[:2])
                      for u, v in zip(self.children, self.children[1:]+self.children[:1])]

    def bans(self):
        if not self.children:
            return set()
        return set(self.edges).union(*(t.bans() for t in self.children))

    def grow(self, polarity):
        if not self.children:
            return []
        heavy, *rest = self.children
        steps = heavy.grow(polarity)
        edges = self.edges[:-1]
        if polarity < 0:
            rest.reverse()
            edges = self.edges[:0:-1]
        for child, w in zip(rest, edges):
            pivot = child.ids[0] * polarity
            steps.append((pivot, child.grow(-polarity) + [(0, w)]))
            steps.extend(child.grow(polarity))
        return steps


def cycles():
    leaves = [Cluster(i) for i in range(1, 11)]
    parts = [Cluster(*leaves[i:i+2]) for i in range(0, 8, 2)]
    mixed = Cluster(Cluster(*parts[:2]), Cluster(*parts[2:]), *leaves[8:])
    tall = leaves[0]
    for child in leaves[1:]:
        tall = Cluster(tall, child)
    results = []
    for tree in [Cluster(*leaves[:3]), Cluster(*leaves), mixed, tall]:
        end = W(tree.ids[-3:])
        back = W(-i for i in end)
        family = tree.bans() | {end, back}
        first = tree.ids[0]
        steps = [(-first, tree.grow(1)+[(0, end)])] + tree.grow(-1)+[(0, back)]
        n = len(tree.ids)
        check(peel(family)[0] == W(), "UP should stall")
        weight, height = replay(family, steps, n)
        check(weight <= 3*n*n and 2**(height-1) <= n, "cluster accounting")
        results.append((n, weight, height))
        if n == 3:
            check(family == set(map(W, [(1, -2), (2, -3), (3, -1),
                                        (1, 2, 3), (-1, -2, -3)])), "52N cycle")
            reject("leaking cover", replay, family, steps, n, "erase")
            reject("unpaid word", replay, family-{back}, steps, n)
            reject("missing premise", replay, family, steps[:1]+steps[-1:], n)
            reject("missing conflict", replay, family, steps[:-1], n)
    # A directionally substituted pair not obtained just by identifying SCCs.
    first = {W([1, -2]), W([1, 2, 3])}
    check(W([1, 3]) in closure(3, first)[0], "missed strengthening")
    check(results == [(3, 15, 2), (10, 57, 2), (10, 141, 4), (10, 57, 2)], "replay census")
    return results


# Exact truth tables for the formal decoder. Include the complete binary theory,
# and all one-way substitutions (up to arity four) in the final trial input.
@lru_cache(None)
def tables(n):
    universe = tuple(signs(range(1, n+1)))
    full = (1 << len(universe))-1
    mask = {w: sum(1 << i for i, v in enumerate(universe) if w <= v)
            for w in words(n, range(5))}
    return full, mask


def closure(n, family):
    full, mask = tables(n)
    allowed = full
    while True:
        add = {w for w, t in mask.items() if len(w) <= 2 and
               (not (t & allowed) or any(not (t & allowed & ~mask[u]) for u in family))}
        new = full
        for w in add:
            new &= ~mask[w]
        if new == allowed:
            break
        allowed = new
    ext = {w for w, t in mask.items() if t & allowed and
           any(not (t & allowed & ~mask[u]) for u in family)}
    return add, family | add | ext


def stalls(n, family, trial_backbone=False):
    full, mask = tables(n)
    b, rules = closure(n, family)
    if any(len(w) < 2 for w in b):
        return False
    for seed in words(n, [1]):
        fixed = seed
        while True:
            fixed, rem = peel(rules, fixed)
            if fixed is None:
                return False
            ok = full & mask[seed]
            for t in fixed:
                ok &= mask[W([t])]
            for w in rem:
                if len(w) <= 2:
                    ok &= ~mask[w]
            if not ok:
                return False
            if not trial_backbone:
                break
            more = W(t for w in words(n, [1]) if not (ok & ~mask[w]) for t in w)
            if more == fixed:
                break
            fixed = more
    return True


def minima():
    # On four signs at cost eight, only perfect matchings can work.
    full, mask = tables(4)
    edges = [(w, t) for w, t in mask.items() if len(w) == 3]

    def tilings(left, sofar):
        if not left:
            yield sofar
            return
        point = left & -left
        for w, t in edges:
            if point & t and not (t & ~left):
                yield from tilings(left ^ t, sofar | {w})

    example = set(map(W, [(-1, -2, -3), (-1, -2, 3), (-1, 2, -4), (2, 4, -3),
                          (2, 3, 4), (1, -4, -3), (1, 4, -2), (1, 3, -4)]))
    check(stalls(4, example) and sum(mask[t] for t in example) == full and
          all(not mask[t] & mask[u] for t, u in combinations(example, 2)), "explicit tiling")
    hist = Counter()
    stronger = 0
    for family in tilings(full, set()):
        axes = {i for i in range(1, 5) if any(i not in w and -i not in w for w in family)}
        stopped = stalls(4, family)
        check(stopped == (len(axes) == 4), "direction criterion")
        hist[len(axes)] += 1
        if stopped:
            stronger += int(stalls(4, family, True))
    check(hist == {1: 4, 2: 84, 3: 144, 4: 40}, "matching enumeration")
    check(not stalls(4, {W([-1, -2])} | set(words(4, [3, 4]))),
          "pair shortcut")
    # Independently enumerate all 5-sign candidate words on the extremal slice.
    # Exclude any word forced by a feasible binary pattern. Include four-words.
    sizes = []
    full, mask = tables(5)
    for pairs in [[(-1, -2)], [(-1, -2), (-3, -4)], [(-1, 2), (1, -2)]]:
        allowed = full
        for w in pairs:
            allowed &= ~mask[W(w)]
        hard = allowed
        for w in pairs:
            hard &= ~mask[W(-t for t in w)]
        small = {t & allowed for w, t in mask.items() if len(w) <= 2} - {0}
        sizes_on_slice = [(t & hard).bit_count() for w, t in mask.items()
                          if len(w) >= 3 and t & allowed and
                          not any(not (u & ~t) for u in small)]
        sizes.append((hard.bit_count(), max(sizes_on_slice)))
    check(sizes == [(16, 2), (8, 1), (16, 2)], "five-sign volume")
    check(stronger == 8, "iterated backbone census")
    return sorted(hist.items()), sizes, stronger


FIVE = set(map(W, [(-1, -2), (3, 4, 5), (-3, -4, -5)] +
               [(a, x, -y) for a in (1, 2) for x, y in [(3, 4), (4, 5), (5, 3)]]))


def formal():
    full, mask = tables(5)
    remaining = full
    for w in FIVE:
        remaining &= ~mask[w]
        v = full
        for u in FIVE - {w}:
            v &= ~mask[u]
        check(v != 0, "redundant word")
    check(remaining == 0 and stalls(5, FIVE), "closed stall")
    check(not stalls(5, FIVE, True), "stronger trial")
    alternating = {w if 2 not in w else W(2 if t == 2 else -t for t in w) for w in FIVE}
    check(stalls(5, alternating, True) and all(any(t <= v for t in alternating)
          for v in signs(range(1, 6))), "opposite cycles")
    for guard in range(3):
        wins = [idx for idx in combinations(range(1, 6), guard)
                if all(peel(FIVE, v)[0] is None for v in signs(idx))]
        if wins:
            check(guard == 2 and len(wins) == 6, "UP guard price")
            return len(wins)
    raise RuntimeError("no guards")


class Proof:
    """Atoms are interned up to complement. Inputs below are actual clauses."""
    def __init__(self, n):
        self.full = (1 << (1 << n))-1
        self.raw = [(self.full // (1+(1 << (1 << j)))) << (1 << j) for j in range(n)]
        self.atoms = [None]
        self.lines, self.inputs, self.rules, self.deps = [], [], set(), []

    def name(self, mask):
        for i, t in enumerate(self.atoms[1:], 1):
            if mask == t or mask == self.full ^ t:
                return i if mask == t else -i
        self.atoms.append(mask)
        return len(self.atoms)-1

    def val(self, lit):
        return self.atoms[abs(lit)] ^ (self.full if lit < 0 else 0)

    def meet(self, word):
        t = self.full
        for i in word:
            t &= self.val(i)
        return t

    def clause(self, row):
        return self.full ^ self.meet(-i for i in row)

    def put(self, row, *prev):
        check(len(row) <= 2 and len(prev) <= 2, "line limits")
        check(all(0 <= j < len(self.lines) for j in prev), "back edge")
        if prev:
            hyp = [self.lines[j] for j in prev]
            test = self.full
            for h in hyp:
                test &= self.clause(h)
            check(not (test & ~self.clause(row)), "semantic countermodel")
            for choice in product(*hyp):
                w = W(choice) | W(-t for t in row)
                if not any(-i in w for i in w):
                    check(not self.meet(w), "realized word")
                    self.rules.add(w)
        else:
            i, = row
            self.inputs.append(i)
            self.rules.add(W([-i]))
        self.lines.append(row)
        self.deps.append(prev)
        return len(self.lines)-1


def semantic():
    p = Proof(16)
    a, b, x, y, z = [p.name(t) for t in p.raw[:5]]
    h = p.raw[5]
    split = iter(p.raw[6:])
    flags, descendants = [], {}

    def flag(m):
        j = next(split)
        left, right = p.name(m | j), p.name(m | (p.full ^ j))
        i = p.name(m)
        descendants[i] = (left, right)
        flags.append(i)
        return p.put((i,), p.put((left,)), p.put((right,)))

    ab = p.put((a, b), flag(p.full ^ h), flag(h | p.clause((a, b))))
    arcs = []
    for u, v in [(x, y), (y, z), (z, x)]:
        c = p.clause((-u, v))
        left, right = [flag(p.val(-t) | c) for t in (a, b)]
        m = p.meet((p.lines[left][0], p.lines[right][0]))
        for base in signs(range(1, 6)):
            expected = 2*((-u in base)+(v in base)) >= (a in base)+(b in base)
            check((p.meet(base) & m) == (p.meet(base) if expected else 0), "threshold flag")
        i = p.name(m)
        flags.append(i)
        both = p.put((i,), left, right)
        arcs.append(p.put((-u, v), ab, both))
    f, g, j = arcs
    plus = flag(p.clause((x, y, z)))
    minus = flag(p.clause((-x, -y, -z)))
    pos, neg = p.put((x, y), plus, j), p.put((-x, -y), minus, g)
    mid = p.put((x, -y), g, j)
    p.put((), p.put((x,), pos, mid), p.put((-x,), f, neg))
    used = {len(p.lines)-1}
    for i in reversed(range(len(p.lines))):
        if i in used:
            used.update(p.deps[i])
    check(len(used) == len(p.lines) and not p.meet(p.inputs), "open derivation")
    fixed, rem = peel(p.rules)
    check(fixed == W(flags + p.inputs) and rem == FIVE, "extracted bans")
    check(len(p.atoms) == 39 and len(fixed) == 33, "dictionary size")
    reject("semantic countermodel", p.put, (-a,), ab)
    reject("back edge", p.put, (), len(p.lines))
    reject("line limits", p.put, (a, b, x), ab)
    return p, fixed, descendants


def saturate():
    p, fixed, splits = semantic()
    # Compatibility is tested before projecting. All incompatible words contain
    # a false literal under the paid facts. The split test below is independent
    # of the direct 16-bit masks. It eliminates every private bit, even when a
    # candidate is tested with one extra required input.
    bases = [i for i in sorted(fixed) if i not in p.inputs]
    inputs = {i: p.val(i) for i in p.inputs}
    short = (1 << 64)-1
    paid = tuple(sorted(fixed))
    live = list(words(5, range(5)))
    outcome = Counter()
    bans = set()
    fail_names = Counter()
    masks = [(v, p.meet(v)) for v in live]
    for j in range(5):
        current = [(v, m) for v, m in masks if len(v) <= 4-j]
        for pre in combinations(paid, j):
            required = set(pre)
            base = p.meet(i for i in bases if i in required or
                          (i in splits and set(splits[i]) <= required)) & short
            gaps = [(u if v in required else v, p.val(i) & short)
                    for i, (u, v) in splits.items() if (u in required) != (v in required)]
            positive = p.meet(pre)
            for v, m in current:
                t = m & positive
                u = m & base
                check(bool(t) == bool(u), "split projection")
                if not t:
                    outcome["empty"] += 1
                else:
                    fails = {i for i, bit in inputs.items() if not t & bit}
                    forced = {i for i, cond in gaps if not u & cond}
                    check(fails == forced, "failed input identity")
                    if not fails:
                        outcome["other"] += 1
                        continue
                    fail_names.update(fails)
                    outcome["failure"] += 1
                bans.add(v)
    check(bans == FIVE, "saturated stall")
    count = sum(comb(5, d)*2**d*sum(comb(33, j) for j in range(5-d)) for d in range(5))
    check(sum(outcome.values()) == count, "candidate count")
    return (len(p.lines), len(p.rules), count, outcome["empty"], outcome["failure"],
            len(fail_names), sum(fail_names.values()))


def precheck(result):
    lines, rules, total, empty, single, names, incidences = result
    check((lines, rules, total) == (43, 42, 132398), "saturation census")
    check(empty == 15, "empty count")
    check(single == 20, "failure count")
    check(names == incidences == 20, "input coverage")


# Weighted sweep. Rows are triples, r = 2. The first tester enumerates
# patterns by projecting tuples. Audit with sets of cells and all subpatterns.
ROWS = tuple(product(range(3), repeat=3))
CELLS = {x: W(enumerate(x)) for x in ROWS}


def subsets(seq):
    return (W(p) for size in range(len(seq)+1) for p in combinations(seq, size))


def eligible(pool, core, weight):
    free = [i for i in range(3) if i not in dict(core)]
    if len(pool) <= weight * 2**len(free) or not free:
        return False
    for d in range(1, len(free)+1):
        for pattern in combinations(free, d):
            counts = Counter(tuple(x[i] for i in pattern) for x in pool)
            if max(counts.values()) * 2**d > len(pool):
                return False
    return True


def audit_pool(pool, core, weight):
    mass = Counter()
    for x in pool:
        check(core <= CELLS[x], "wrong pins")
        mass.update(subsets(CELLS[x]-core))
    return (len(core) < 3 and len(pool) > weight * 2**(3-len(core))
            and all(c * 2**len(t) <= len(pool) for t, c in mass.items()))


def sweep(order, old=W(), pins=W(), weight=1, only_full=False, early=False):
    check(len(set(order)) == len(order), "duplicate list row")
    seen, failures, offers = [], [], {}
    for row in order:
        if row in old:
            continue
        check(pins <= CELLS[row], "outside initial box")
        seen.append(row)
        pools = []
        for ext in subsets(sorted(CELLS[row]-pins)):
            core = pins | ext
            if len(core) == 3:
                continue
            # Always test the exact failure slice, even when the full slice works.
            for i, source in enumerate((seen, failures + [row])):
                pool = tuple(x for x in source if core <= CELLS[x])
                ok = eligible(pool, core, weight)
                check(ok == audit_pool(pool, core, weight), "spread mismatch")
                if ok and (not only_full or i == 0) and not (early and i):
                    pools.append((core, pool))
        if pools:
            offers[row] = pools[0]
        else:
            failures.append(row)
            if early:
                seen.pop()
    for x, (_, pool) in offers.items():
        check(not set(pool).intersection(old) and
              set(pool) <= set(order[:order.index(x)+1]), "prefix witness")
    return failures, offers


def fixture(mutant=""):
    first = [tuple(map(int, s)) for s in
             "021 102 111 120 201 210 222 121 221 000 012".split()]
    order = first + [x for x in ROWS if x not in first]
    # Weight zero reproduces 52N (spread implies the unweighted minimum).
    legacy, _ = sweep(first, weight=0, only_full=True)
    check(len(legacy) == 9, "legacy regression")
    fail, offers = sweep(order, weight=0, only_full=mutant == "full", early=mutant == "early")
    check(len(fail) <= 8, "premature marking" if mutant == "early" else "full slice only")
    check(fail == first[:7], "seed identities")
    for row in first[9:]:
        core, pool = offers[row]
        check(not core and list(pool) == first[:7]+[row], "eleven-row witness")
        check([max(Counter(t for x in pool for t in subsets(CELLS[x])
                           if len(t) == d).values()) for d in (1, 2, 3)] == [3, 1, 1],
              "pattern maxima")
    second, _ = sweep(order[::-1], W(fail), weight=0)
    check(len(second) <= 8 and set(fail).isdisjoint(second), "common marks")
    checks = 0
    for trial in [order, list(ROWS), order[::-1]]:
        for old in (W(), W(fail), W(second)):
            for base in (W(), W([(0, 0)]), W([(0, 1), (1, 1)])):
                seq = [x for x in trial if base <= CELLS[x]]
                seeds, props = sweep(seq, old, base, 2)
                check(len(seeds) <= 2*2**(3-len(base)), "outer charge")
                for core, pool in props.values():
                    local, labels = sweep(pool[::-1], old, core)
                    check(len(local) <= 2**(3-len(core)), "inner charge")
                    check(Fraction(len(labels), len(pool)) > Fraction(1, 2), "private coverage")
                    checks += 1
    check((len(second), checks) == (3, 75), "pool census")
    return len(legacy), len(fail), len(second), checks


def budget():
    tested = 0
    for logq, a, exponent in product((64, 128, 256), (16, 24), (1, 2, 3, 5, 9)):
        q, H = 2**logq, logq+1
        k = q+1
        # The depth here is an overestimate for L <= U, h <= exponent.
        D = 32*(exponent+1)*(1+a*k*H)
        r = (1 << 26)*a*(D+H+1)*q*q*H*H
        p = (r//64)//(256*q*H)
        check(p == 4096*a*(D+H+1)*q*H and r < q**a, "integer floors")
        desc = k*logq*(16*k*logq+1).bit_length()
        check(desc*16 <= p, "guard descriptions")
        limit = 4*(D+5)*a*k*H
        check(desc + 1+12*limit < p//2, "local union count")
        for touched in [0, q, q**4]:
            scale = (1 << 26)*a*(touched+H+1)*q*q*H*H
            rate = 4096*a*(touched+H+1)*q*H
            log_bound = 16*(touched+5)*a*k*H
            check(scale < q**a and rate == (scale//64)//(256*q*H), "interval floors")
            check(1+12*log_bound < rate//2, "interval ledger")
        tested += 1
    return tested


def finance():
    # Integer recurrence for one largest child and an arbitrary light partition.
    for m in range(1, 65):
        best = [0]
        for t in range(1, 129-m):
            best.append(max(3*j*j + best[t-j] for j in range(1, min(t, m)+1)))
            check(m*m+best[t] <= (m+t)**2, "heavy representative")
    return budget()


# The matched mask construction. Tree intervals use half-open endpoints.
def intervals(n):
    return [(i, i+d) for h in range(n.bit_length()) for d in [1 << h]
            for i in range(0, n, d)]


def coin(j, lo, hi):
    return 1 if sha256(f"{lo}/{hi}/{j}".encode()).digest()[0] & 1 else -1


def ambient(n, e, subtotal, split, mutation=""):
    m = 2*n+2
    t = m*n+2*n+2
    a, b = t*e + m*subtotal, -t*e + m*subtotal
    check(split % 2 == 1, "integral mask threshold")
    if mutation == "true":
        return True, True
    if mutation == "wide":
        return a >= (1+split)//2-1, b >= (1-split)//2-1
    return a >= (1+split)//2, b >= (1-split)//2


def independent(e, subtotal, split):
    if e != 0:
        return e > 0, e < 0
    if subtotal != 0:
        return subtotal > 0, subtotal > 0
    return split < 0, split > 0


def on_cube(n):
    # All raw payload strings, including nonmonotone ones, and all code pairs.
    tally = 0
    for middle in product([0, 1], repeat=n-1):
        raw = (1,)+middle+(0,)
        jumps = [raw[j]-raw[j+1] for j in range(n)]
        for x, y in product(range(4), repeat=2):
            e = x-y
            check((x == y) == all((x >> i & 1) == (y >> i & 1)
                                  for i in range(2)), "digit equality")
            states = {}
            for lo, hi in intervals(n):
                split = sum(d*coin(j, lo, hi) for j, d in enumerate(jumps))
                sub = sum(jumps[lo:hi])
                sides = ambient(n, e, sub, split)
                check(sides == independent(e, sub, split), "cube side membership")
                actual = all(sides)
                check(actual == (not e and sub >= 1), "cube wedge membership")
                states[lo, hi] = actual
                if hi == lo+1:
                    check(not actual or (raw[lo] and not raw[hi]), "payload exit")
                else:
                    mid = (lo+hi)//2
                    check(not actual or states[lo, mid] or states[mid, hi], "binary partition")
                tally += 1
            check(e < 0 or e > 0 or states[0, n], "unclosed diagnostic")
    return tally


def gap(n, width, fanin, mutation=""):
    full = (1 << n)-1
    ups, downs = set(), set()
    checks = 0
    diag = {}
    priced = {}
    for lo, hi in intervals(n):
        masks = [0, 0]
        for j in range(n):
            coin_j = coin(j, lo, hi)
            inside = lo <= j < hi
            for e in range(1-width, width):
                sides = ambient(n, e, int(inside), coin_j, mutation)
                # Each e = x-y represents every code pair with that difference.
                expected = ((e > 0 or (not e and (inside or coin_j == -1))),
                            (e < 0 or (not e and (inside or coin_j == 1))))
                check(sides == expected, {"true": "constant mask", "wide": "widened mask"}
                      .get(mutation, "ambient mask"))
                check(all(sides) == (inside and e == 0), "thin slice")
                checks += 1
                if lo == 0 and hi == n and all(sides):
                    priced[e] = priced.get(e, 0) | (1 << j)
                if e == 0:
                    for i, ok in enumerate(sides):
                        masks[i] |= int(ok) << j
        p, m = masks
        ups.update((p, full ^ m))
        downs.update((m, full ^ p))
        diag[lo, hi] = p & m
    # Enumerate every non-thin dictionary type on equality. A digit-only
    # literal is either full or empty. A payload literal picks or omits one row.
    plain = {0, full}
    for j in range(n):
        plain.update([1 << j, full ^ (1 << j)])
    if mutation == "unmasked":
        plain.add(3)
    low = n
    for group in (ups | plain, downs | plain):
        for s, t in combinations(sorted(group), 2):
            count = (s & t).bit_count()
            if count >= 2:
                low = min(low, count)
    check(low > fanin, "small thick pair")
    # The first nodes of size above the allowed fan-in can only be thin.
    # Verify actual tree covers, including all obligatory leaf rows.
    for (lo, hi), t in diag.items():
        if hi-lo == 1:
            check(t == 1 << lo, "leaf demand")
        else:
            mid = (lo+hi)//2
            check(t == diag[lo, mid] | diag[mid, hi], "payload cover")
    for x, y in product(range(width), repeat=2):
        check(priced.get(x-y, 0) == (full if x == y else 0), "root price")
    return checks, low


def stored_sp(missing=False):
    # One private split bit per ban. A split clause and its mate together
    # force the sum of the complementary word literals to be at least 1/2.
    family = [W(w) for w in ((1, -2), (2, -3), (3, -1), (1, 2, 3), (-1, -2, -3))]
    leaves = []
    def visit(fixed):
        banned = [t for t in family if t <= fixed]
        if banned:
            leaves.append(banned[0])
            return 1
        x = len(fixed)+1
        check(x <= 3, "open SP leaf")
        return 1 + visit(fixed | {x}) + visit(fixed | {-x})
    count = visit(W())
    check(set(leaves) == set(family), "missing SP exclusion")
    half = Fraction(1, 2)
    def value(r, lit):
        a = r[abs(lit)-1]
        return a if lit > 0 else 1-a
    def slacks(r, w, h):
        total = sum(value(r, -lit) for lit in w)
        return total+h-1, total-h
    for w in family:
        for dropped in w:
            f = w-{dropped}
            row = [1 if i in f else 0 if -i in f else half for i in (1, 2, 3)]
            check(all(min(slacks(row, t, half)) >= 0 for t in family), "SP proper witness")
        for r in product((0, half, 1), repeat=3):
            for h in (0, half, 1):
                a, b = slacks(r, w, h)
                store = sum(value(r, lit)-1 for lit in w)
                check(a + (0 if missing else b) + 2*store == -1, "SP slack identity")
    return count, len(leaves), len(family)*3**4


def main():
    print("cycles", cycles())
    print("SP", stored_sp())
    reject("SP slack identity", stored_sp, True)
    print("minimum", minima(), "two-guard choices", formal())
    census = saturate()
    precheck(census)
    for j, error in enumerate(("saturation census", "empty count", "failure count", "input coverage"), 2):
        reject(error, precheck, census[:j]+(0,)+census[j+1:])
    print("proof", census)
    print("sweeps", fixture(), "budgets", finance())
    reject("premature marking", fixture, "early")
    reject("full slice only", fixture, "full")
    raw, product_check = on_cube(8), gap(256, 4, 5)
    check(raw == 30720 and product_check == (915712, 7), "ambient census")
    print("product", raw, product_check)
    reject("constant mask", gap, 8, 3, 2, "true")
    reject("widened mask", gap, 8, 3, 2, "wide")
    reject("small thick pair", gap, 256, 2, 5, "unmasked")
    check(len(caught) == 17, "mutation count")
    print("distinct rejections", len(caught))
    print("PASS seam 53N")


if __name__ == "__main__":
    main()
