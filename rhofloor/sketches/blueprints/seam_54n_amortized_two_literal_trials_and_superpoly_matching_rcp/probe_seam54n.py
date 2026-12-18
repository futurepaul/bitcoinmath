"""Seam 54N. Finite, deterministic checks on the constructions in the report."""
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


# Exact truth tables for the formal decoder. Include the complete binary theory,
# and all one-way substitutions (up to arity four) in the final trial input.
@lru_cache(None)
def tables(n):
    universe = tuple(signs(range(1, n+1)))
    full = (1 << len(universe))-1
    mask = {w: sum(1 << i for i, v in enumerate(universe) if w <= v)
            for w in words(n, range(5))}
    return full, mask


def closure(n, family, damage=""):
    full, mask = tables(n)
    allowed = full
    rounds = 0
    while True:
        rounds += 1
        add = set()
        for w, t in mask.items():
            if len(w) > 2:
                continue
            support = t & allowed
            if not support:
                if damage != "consequence" or w in family:
                    add.add(w)
            elif any(not (support & ~mask[u]) for u in family
                     if damage != "direction" or len(u) <= 2):
                add.add(w)
        new = allowed
        for w in add:
            new &= ~mask[w]
        if new == allowed or (damage == "once" and rounds == 2):
            break
        allowed = new
    ext = {w for w, t in mask.items() if t & allowed and
           (type(damage) != int or len(w) < damage) and any(not (t & allowed & ~mask[u]) for u in family)}
    return add, family | add | ext


def trial(n, rules, seed, backbone=True, damage=""):
    full, mask = tables(n)
    fixed, transcript = seed, []
    while True:
        if damage == "no UP":
            rem = residual(rules, fixed)
        else:
            fixed, rem = peel(rules, fixed)
        if fixed is None:
            return False, transcript
        ok = full
        for t in fixed:
            ok &= mask[W([t])]
        for w in rem:
            if len(w) <= (1 if damage == "no binary" else 2):
                ok &= ~mask[w]
        if not ok:
            return False, transcript
        more = W(t for w in words(n, [1]) if not (ok & ~mask[w]) for t in w)
        transcript.append((fixed, more))
        if not backbone or more == fixed or (damage == "one import" and len(transcript) > 1):
            return True, transcript
        fixed = more


def stalls(n, family, trial_backbone=False):
    b, rules = closure(n, family)
    if any(len(w) < 2 for w in b):
        return False
    return all(trial(n, rules, seed, trial_backbone)[0] for seed in words(n, [1]))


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


PAIR = W([-1, -2])
TRIPLES = [(-6, -5, 3), (-6, -3, 2), (-6, 1, 5), (-5, -3, 1),
           (-5, 2, 6), (-4, 5, 6), (-3, 5, 6), (1, 3, 4),
           (1, 3, 6), (2, 3, 4), (2, 3, 5)]
SIX = {PAIR} | set(map(W, TRIPLES))


def finish(p):
    check(p.lines and p.lines[-1] == (), "nonempty last line")
    used = {len(p.lines)-1}
    for i in reversed(range(len(p.lines))):
        if i in used:
            used.update(p.deps[i])
    check(len(used) == len(p.lines) and not p.meet(p.inputs), "open derivation")


def semantic(damage=""):
    p = Proof(20)
    for i, bit in enumerate(p.raw[:6], 1):
        check(p.name(bit) == i, "live index")
    split = iter(p.raw[7:])
    pairs, flags, paid = {}, {}, set()

    def flag(mask):
        bit = next(split)
        left, right = p.name(mask | bit), p.name(mask | (p.full ^ bit))
        i = p.name(mask)
        pairs[i] = (left, right)
        paid.add(i)
        return p.put((i,), p.put((left,)), p.put((right,)))

    switch = p.raw[6]
    start = p.put((1, 2), flag(switch ^ p.full), flag(switch | p.clause((1, 2))))
    for w in TRIPLES:
        flags[W(w)] = flag(p.full ^ p.meet(w))
    learned = {PAIR: start}

    def put(w, *deps):
        target = tuple(-i for i in w)
        learned[W(w)] = p.put(target, *deps)

    def joint(v, w):
        js = [flags[W(w) | {-i}] for i in v]
        mask = p.meet(p.lines[j][0] for j in js)
        for z in signs(range(1, 7)):
            rhs = sum(-i in z for i in v)
            yes = 2*sum(-i in z for i in w) >= rhs
            check((p.meet(z) & mask) == (p.meet(z) if yes else 0), "joint threshold")
        i = p.name(mask)
        paid.add(i)
        put(w, learned[W(v)], p.put((i,), *js))

    joint((-1, -2), (3, 4))
    joint((3, 4), (5, 6))
    for w, u, v in [
        ((1, 5), (5, 6), (1, -6, 5)), ((5, -2), (-1, -2), (1, 5)),
        ((2, 6), (5, 6), (2, -5, 6)), ((3, 5), (5, -2), (2, 3, 5)),
        ((3, -6), (3, 5), (3, -6, -5)), ((1, 3), (3, -6), (1, 3, 6)),
        ((1, -3), (1, 5), (1, -5, -3)), ((1,), (1, 3), (1, -3)),
        ((2, -3), (2, 6), (2, -6, -3)), ((2, -6), (3, -6), (2, -3)),
        ((2,), (2, 6), (2, -6)), ((-2,), (-1, -2), (1,))]:
        put(w, learned[W(u)], (flags if len(v) == 3 else learned)[W(v)])
    if damage != "truncate":
        put((), learned[W([2])], learned[W([-2])])
    finish(p)
    fixed, rem = peel(p.rules)
    check(fixed == paid | set(p.inputs) and rem == SIX, "extraction")
    check({abs(i) for line in p.lines for i in line} == set(range(1, 48)), "unused sign")
    check(len(fixed) == 41 and len(p.atoms) == 48, "atom census")
    reject("semantic countermodel", p.put, (-1,), start)
    return p, fixed, pairs


def saturate(p, fixed, pairs, damage=""):
    # On the seven base bits compute extensions two ways. One intersects
    # required pairs, the other tracks possible values of each split bit.
    short = (1 << 128)-1
    live = [(w, p.meet(w) & short) for w in words(6, range(5))]
    masks = {i: p.val(i) & short for i in fixed}
    for i, (left, right) in pairs.items():
        check(p.meet((left, right)) == p.val(i), "split conjunction")
    both = {a: (b, i) for i, js in pairs.items() for a, b in (js, js[::-1])}
    seen, failures, bans = Counter(), Counter(), set()
    for d in range(5):
        relevant = [(w, t) for w, t in live if len(w) <= 4-d]
        for pre in combinations(sorted(fixed), d):
            active = set(pre)
            base = short
            for j in pre:
                if j not in both:
                    base &= masks[j]
                elif both[j][0] in active and damage != "split":
                    base &= masks[both[j][1]]
            allowed, need = short, {}
            for j in pre:
                if j not in both:
                    allowed &= masks[j]
                else:
                    mate, i = both[j]
                    # Requiring j over a false flag forces its private bit.
                    need[mate] = short ^ masks[i]
            for j in pre:
                allowed &= ~need.get(j, 0)
            check(allowed == base, "split feasibility")
            gaps = [(mate, masks[i]) for j in pre if j in both
                    for mate, i in [both[j]] if mate not in active]
            for w, mask in relevant:
                t = base & mask
                if not t:
                    seen["empty"] += 1
                else:
                    bad = {mate for mate, flag in gaps if not t & flag and damage != "loss"}
                    exact = {j for j, forced in need.items() if t & forced == t}
                    check(bad == exact, "input failure identity")
                    if not bad:
                        seen["other"] += 1
                        continue
                    failures.update(bad)
                    seen["single"] += 1
                bans.add(w)
    total = sum(2**d*comb(6, d)*sum(comb(41, j) for j in range(5-d)) for d in range(5))
    check(sum(seen.values()) == total and bans == SIX, "saturation")
    check(set(failures) == set(p.inputs), "failure coverage")
    return len(p.lines), len(p.rules), total, seen["empty"], seen["single"], sum(failures.values())


def simultaneous(n, family, sequential=False, damage=""):
    full, mask = tables(n)
    b, rules = closure(n, family, damage)
    new = set()
    for pair in words(n, [2]):
        if pair in b:
            continue
        ok = full & mask[pair]
        for w in rules | (new if sequential else set()):
            if len(w-pair) <= 2:
                ok &= ~mask[w]
        if not ok:
            new.add(pair)
    return new


def restart(n, family, damage=""):
    fixed, history = W(), []
    while True:
        fixed, rem = peel(family, fixed)
        if fixed is None:
            return history + ["UP conflict"]
        b, rules = closure(n, rem)
        if W() in b:
            return history + ["binary conflict"]
        units = W(-x for w in b if len(w) == 1 for x in w)
        if units and damage != "outer":
            history.append(("outer", units))
            fixed |= units
            continue
        failed = next((w for w in words(n, [1]) if abs(next(iter(w))) not in
                       {abs(t) for t in fixed} and not trial(n, rules, w)[0]), None)
        if failed is None or damage == "stay":
            return history + ["stable"]
        opposite = -next(iter(failed))
        history.append(("learn", opposite))
        fixed |= {opposite}


def decoder(damage=""):
    # Disjoint fixtures isolate the stages even when the final fixed point
    # would be unchanged by a missing redundant intermediate consequence.
    path = set(map(W, [(1, -2), (2, -3)]))
    b, rules = closure(4, path | {W([1, 3, -4])}, damage if damage != "once" else "")
    check(W([1, -3]) in b, "transitive pair")
    check(W([1, -4]) in b, "directed pair")
    b, _ = closure(4, set(map(W, [(1, -2), (1, 2, -3), (1, 3, -4)])), damage)
    check(W([1, -4]) in b, "iterated direction")
    b, rules = closure(5, {W([1, -2]), W([2, 3, 4]), W([2, -3, -4, 5])})
    check(W([1, 3, 4]) in rules and W([1, -3, -4, 5]) in rules, "long substitutions")
    for size in (3, 4):
        guarded = {W([1, -2])} | {w | ({2} if size == 3 else {2, 3}) for w in signs([4, 5])}
        check(W([1, 3]) in simultaneous(5, guarded, damage=damage),
              "pair needs arity " + str(size))
    equiv = set(map(W, [(1, -2), (2, -1), (1, 2, -3)]))
    b, _ = closure(3, equiv)
    check({W([1, -3]), W([2, -3])} <= b, "equivalence")
    b, _ = closure(3, set(map(W, [(1, 2), (1, -2)])))
    check(W([1]) in b, "outer backbone")
    check(peel({W([1, 2, 3]), W([-3, 4])}, W([1, 2]))[0] == W([1, 2, -3, -4]),
          "UP cascade")
    forced = set(map(W, [(1, 2), (1, -2)]))
    check(restart(2, forced, damage) == [("outer", W([-1])), "stable"], "permanent backbone")
    check(restart(3, set(signs([1, 2, 3])), damage) ==
          [("learn", -1), "binary conflict"], "failed literal restart")
    # Every orientation of the last two bits is banned after fixing 1.
    cross = {w | {1} for w in signs([2, 3])}
    check(peel(cross, W([1]))[0] == W([1]) and not stalls(3, cross), "trial binary")
    check(not trial(3, cross, W([1]), False, damage)[0], "binary decision")
    # Two satisfiable backbone imports precede the contradictory binary part.
    chain = set(map(W, [(1, 2, -3), (1, -2, -3), (3, 4, -5), (3, -4, -5)]))
    end = {w | {5} for w in signs([6, 7])}
    ok, trace = trial(7, closure(7, chain | end)[1], W([1]), True, damage)
    check(not ok and len(trace) == 2 and trace[-1][1] == W([1, 3, 5]), "second import")
    cascade = set(map(W, [(1, 2, -3), (1, -2, -3), (1, 3, -4), (3, 4, -5)]))
    ok, trace = trial(5, closure(5, cascade)[1], W([1]), True, damage)
    check(ok and trace[1][0] == W([1, 3, 4, 5]), "trial UP cascade")
    five = set(map(W, [(-1, -2), (3, 4, 5), (-3, -4, -5)] +
                   [(a, x, -y) for a in (1, 2) for x, y in [(3, 4), (4, 5), (5, 3)]]))
    check(stalls(5, five) and not stalls(5, five, damage != "weak"), "trial backbone")
    check(all(any(w <= z for w in SIX) for z in signs(range(1, 7))), "six cover")
    check(closure(6, SIX)[0] == {PAIR} and stalls(6, SIX, True), "six stall")
    new = simultaneous(6, SIX, damage == "early")
    check(len(new) == 37 and W([3, 4]) in new, "pair timing")
    left, masks = tables(6)
    for w in new | {PAIR}:
        left &= ~masks[w]
    check(not left and W() in closure(6, SIX | new)[0], "binary reuse")
    return len(new)


def replay_tree(steps, sources, mask, damage):
    # Unfold once per citation. A missing subtree stands for a word
    # already excluded on this branch of a centroid split.
    word, children = [], []

    def unfold(w):
        below = [unfold(v) for v in steps[w] if v in steps]
        word.append(w)
        children.append(below)
        return len(word)-1

    root = unfold(W())

    def solve(nodes, start, domain):
        check(not domain & ~mask(word[start]), "wrong branch")
        below = {}
        for u in sorted(nodes):
            below[u] = {u}.union(*(below[v] for v in children[u] if v in nodes))
        check(below[start] == nodes, "detached ancestry")
        pivot = next(u for u in sorted(nodes) if 2*len(below[u]) >= len(nodes))
        yes = domain & mask(word[pivot])
        no = domain ^ yes
        solved, depth = 0, 0
        if pivot != start:
            part = nodes-below[pivot]
            check(2*len(part) <= len(nodes), "heavy upper side")
            solved, depth = solve(part, start, no)
        for v in steps[word[pivot]]:
            if v in sources:
                solved |= yes & mask(v)
        for v in children[pivot]:
            if v not in nodes:
                check(not yes & mask(word[v]), "unjustified absence")
                continue
            check(2*len(below[v]) <= len(nodes), "heavy lower side")
            hits, levels = solve(below[v], v, yes & mask(word[v]))
            if damage != "discard":
                solved |= hits
            depth = max(depth, levels)
        check(solved == domain, "citation loss")
        return solved, depth+1

    _, depth = solve(set(range(root+1)), root, mask(W()))
    check(depth <= len(word).bit_length(), "centroid nesting")
    return len(word), depth


# Three chains with disjoint blocks and four terminal conditions.
def ladder(h, damage=""):
    blocks = [[(3+2*(3*j+i), 4+2*(3*j+i)) for j in range(h+1)] for i in range(3)]
    layers = [{W([-u, -v]) for u, v in layer} for layer in zip(*blocks)]
    edges = []
    for block, end in zip(blocks, [[(1, 2), (-1, -2)], [(1, -2)], [(-1, 2)]]):
        edges.extend((src, (-u, -v)) for src, (u, v) in zip(block, block[1:]))
        edges.extend((block[-1], w) for w in end)
    triples = {W([t, *w]) for src, w in edges for t in src}
    n = 6*h+8
    full = (1 << (1 << n))-1
    truth = {}
    for i in range(1, n+1):
        truth[-i] = full // (1+(1 << (1 << (i-1))))
        truth[i] = full ^ truth[-i]

    def mask(w):
        t = full
        for j in w:
            t &= truth[j]
        return t

    # Verify every guarded step and the two cuts closing the payload.
    lines = [tuple(-i for i in sorted(w)) for w in sorted(layers[0], key=min)]
    available = set(layers[0])
    steps = {}
    for src, w in edges:
        check(W(-i for i in src) in available, "ladder source")
        joint = mask(src[:1]) | mask(src[1:])
        flags = full
        for t in src:
            check(W([t, *w]) in triples, "ladder guard")
            flags &= ~mask([t, *w])
        check(not (joint & flags & mask(w)), "ladder inference")
        steps[W(w)] = [W(-i for i in src)] + [W([t, *w]) for t in src]
        available.add(W(w))
        lines.append(tuple(-i for i in w))
    for i in (1, -1):
        check(all(W([i, t]) in available for t in (2, -2)), "payload cut")
        steps[W([i])] = [W([i, t]) for t in (2, -2)]
        lines.append((-i,))
    check(set(lines[-2:]) == {(1,), (-1,)}, "payload units")
    steps[W()] = [W([1]), W([-1])]
    if damage != "truncate":
        lines.append(())
    check(lines[-1] == (), "ladder conclusion")
    tree = replay_tree(steps, triples | layers[0], mask, damage)
    transcript = []
    b = set(layers[0])
    for j in range(h+1):
        # Minimal B-supports for a positive gate are itself or the negated mate.
        alt = {-x: y for pair in b for x in pair for y in pair if x != y}
        rules = b | {W(s) for word in triples for s in product(
            *[(i, alt[i]) if i in alt else (i,) for i in word])}
        check(all(len(w) == 3 for w in rules-b), "unpaid direct shortening")
        constraints = [(w, full ^ mask(w)) for w in rules-b]
        allowed = full
        for w in b:
            allowed &= ~mask(w)

        def models(seed, permanent):
            t = allowed & permanent
            for w, keep in constraints:
                if len(w-seed) <= 2:
                    t &= keep
            return t

        failures = 0
        for seed in words(n, [1]):
            fixed, domain = seed, mask(seed)
            while True:
                ok = models(fixed, domain)
                if not ok:
                    failures += 1
                    break
                more = W(i for i in truth if not ok & truth[-i])
                if more == fixed:
                    break
                check(fixed < more, "monotone backbone")
                fixed, domain = more, mask(more)
        if j == h:
            check(failures >= 4, "last payload trials")
            transcript.append(failures)
            break
        check(failures == 0, "premature single")
        add = set()
        for seed in words(n, [2]):
            if seed in b:
                continue
            if not models(seed, mask(seed)):
                add.add(seed)
                if damage == "rush":
                    allowed &= ~mask(seed)
        check(add == layers[j+1], "layer advance")
        transcript.append(len(add))
        b |= add
    return tuple(transcript), tree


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
    return (a >= (1+split)//2 - int(mutation == "left"),
            b >= (1-split)//2 - int(mutation == "right"))


def independent(e, subtotal, split):
    if e != 0:
        return e > 0, e < 0
    if subtotal != 0:
        return subtotal > 0, subtotal > 0
    return split < 0, split > 0


def on_cube(n, damage=""):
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
                sides = ambient(n, e, sub, split, damage)
                expected = independent(e, sub, split)
                check(sides[0] == expected[0], "increasing mask")
                check(sides[1] == expected[1], "decreasing mask")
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
                check(sides[0] == expected[0], "positive product mask")
                check(sides[1] == expected[1], "negative product mask")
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
    low = []
    for group in (ups | plain, downs | plain):
        smallest = n
        for s, t in combinations(sorted(group), 2):
            count = (s & t).bit_count()
            if count >= 2:
                smallest = min(smallest, count)
        low.append(smallest)
        check(smallest > fanin, "small thick pair")
    # Sizes from two through the fan-in can occur only for thin wedges.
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


def stored_sp(damage=""):
    # One private split bit per ban. A split clause and its mate together
    # force the sum of the complementary word literals to be at least 1/2.
    family = [W(w) for w in ((1, -2), (2, -3), (3, -1), (1, 2, 3), (-1, -2, -3))]
    leaves = []
    def visit(fixed):
        banned = [t for t in family if t <= fixed]
        if banned:
            leaves.append((fixed, banned[0]))
            return 1
        x = len(fixed)+1
        check(x <= 3, "open SP leaf")
        return 1 + visit(fixed | {x}) + visit(fixed | {-x})
    count = visit(W())
    if damage == "omit":
        leaves.pop()
    if damage == "repeat":
        leaves.append(leaves[-1])
    for z in signs([1, 2, 3]):
        hits = [w for prefix, w in leaves if prefix <= z]
        check(hits, "uncovered SP valuation")
        check(len(hits) == 1, "overlapping SP leaves")
    check(all(w <= prefix for prefix, w in leaves), "SP suffix")
    check({w for _, w in leaves} == set(family), "missing SP exclusion")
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
                check(a + (0 if damage == "slack" else b) + 2*store == -1, "SP slack identity")
    return count, len(leaves), len(family)*3**4


# Canonical decomposition of a set into disjoint pools. Use a fixed
# tie-break by coordinate and cell, including the empty extension.
def split_rows(rows, pins, weight=1, damage=""):
    left, slices = set(rows), {}
    while len(left) > weight*2**(3-len(pins)):
        counts = Counter(t for row in sorted(left) for t in subsets(sorted(CELLS[row]-pins)))
        ext = max(counts, key=lambda t: 2**len(t)*counts[t])
        if damage == "empty":
            ext = W()
        key = pins | ext
        pool = W(x for x in left if key <= CELLS[x])
        check(key not in slices, "reused extension")
        check(audit_pool(pool, key, weight), "invalid subpool")
        slices[key] = pool
        left -= pool
    check(sum(map(len, slices.values())) + len(left) == len(rows), "split volume")
    return slices, left


def decomposition(damage=""):
    # Two levels of a diamond with shortcuts to shared earlier vertices.
    # Each column activates all slots. The last vertex is the root.
    arcs = [(), (), (), (), (0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (7, 8)]
    domains = [{0}, {1}, {2}, {3}]
    for v in range(4, 10):
        domains.append(set.union(*(domains[u] for u in arcs[v])))
    counted = Counter()

    def descend(nodes, rows, exposed, removed, paths):
        # Pick the first balanced single vertex or vertex pair.
        for size in range(1, 4):
            for sep in combinations(sorted(nodes), size):
                remaining = nodes - set(sep)
                groups = []
                while remaining:
                    c = {min(remaining)}
                    while True:
                        add = {v for v in remaining-c if set(arcs[v]) & c
                               or any(v in arcs[u] for u in c)}
                        if not add:
                            break
                        c |= add
                    remaining -= c
                    groups.append(c)
                if all(2*len(c) <= len(nodes) for c in groups):
                    break
            else:
                continue
            break
        else:
            raise RuntimeError("no separator")
        new = removed | set(sep)
        exposed = exposed | set(sep)
        if damage != "hide":
            exposed |= set().union(*(arcs[v] for v in sep))
        blocks = [set() for _ in groups]
        for x in sorted(rows):
            hit = min(v for v in exposed if x in domains[v])
            if hit in new:
                check(not arcs[hit], "earliest has unpaid child")
                check(hit == x, "wrong exit")
                paths[x] = hit
            else:
                blocks[next(i for i, c in enumerate(groups) if hit in c)].add(x)
        counted[len(sep)] += 1
        for c, block in zip(groups, blocks):
            if block:
                descend(c, block, exposed & (new | c), new, paths)

    paths = {}
    descend(set(range(10)), set(range(4)), {9}, set(), paths)
    check(paths == {i: i for i in range(4)}, "lost start")
    # Audit every prefix on the 3^3 rows in coordinate order 0,2,1.
    total = 0
    for i in range(28):
        sub = sorted(ROWS, key=lambda x: (x[0], x[2], x[1]))[:i]
        pools, left = split_rows(sub, W())
        check(len(left) <= 8, "split residue")
        total += len(pools)
    spike = [x for x in ROWS if x[0] == 0] + [(1, 0, 0)]
    split_rows(spike, W(), damage=damage)
    return sorted(counted.items()), total


def centroid():
    # Charge one new local script at each centroid.
    # The mass includes the use of each edge, with direct original reasons free
    # of any recursive obligation.
    out = []
    for n in (7, 64, 511):
        for kind in ("chain", "binary", "star"):
            parent = [None] + [i-1 if kind == "chain" else
                               (i-1)//2 if kind == "binary" else 0 for i in range(1, n)]
            edges = [set() for _ in parent]
            for v in range(1, n):
                u = parent[v]
                edges[v].add(u)
                edges[u].add(v)

            def visit(part):
                root = min(part)
                order, pred = [root], {root: None}
                for u in order:
                    for v in sorted(edges[u] & part):
                        if v not in pred:
                            order.append(v)
                            pred[v] = u
                masses = {}
                for u in reversed(order):
                    masses[u] = 1 + sum(masses[v] for v in edges[u] & part if pred[v] == u)
                c = next(u for u in reversed(order) if 2*masses[u] >= len(part))
                weight, depth = Fraction(1), 0
                for v in edges[c] & part:
                    todo, group = [v], {v}
                    for u in todo:
                        for j in edges[u] & part - group - {c}:
                            todo.append(j)
                            group.add(j)
                    check(2*len(group) <= len(part), "unbalanced split")
                    sub, level = visit(group)
                    depth = max(depth, level)
                    weight += sub
                return weight*Fraction(65, 64)**3, depth+1

            mass, depth = visit(set(range(n)))
            check(depth <= n.bit_length() and mass <= n*Fraction(65, 64)**(3*depth),
                  "nested weight")
            out.append(depth)
    return tuple(out)


def strahler(damage=False):
    # All multiplicities zero through two on every ordered edge of a four-node DAG.
    pairs = [(i, j) for i in range(4) for j in range(i)]
    counts = Counter()
    for multiplicities in product(range(3), repeat=len(pairs)):
        children = [[] for _ in range(4)]
        for (i, j), n in zip(pairs, multiplicities):
            children[i].extend([j]*n)
        rank, preferred = [], []
        for row in children:
            r = [rank[v] for v in row]
            top = max(r, default=0)
            rank.append(top + int(r.count(top) > 1 and not damage))
            preferred.append(r.index(top) if r else None)
        encodings = [set() for _ in range(4)]

        def visit(v, code):
            check(len(code) <= rank[3], "rank drop")
            check(code not in encodings[v], "ambiguous path")
            encodings[v].add(code)
            for idx, child in enumerate(children[v]):
                visit(child, code if idx == preferred[v] else code + ((v, idx),))

        visit(3, ())
        cap = sum(sum(multiplicities)**i for i in range(rank[3]+1))
        check(max(map(len, encodings)) <= cap, "path count")
        counts[rank[3]] += 1
    return sorted(counts.items())


def budget():
    # Bit-length upper bounds. No floating point logarithms, even for q=2^256.
    count = 0
    for b, a in product((64, 128, 256), (16, 24)):
        q, H = 1 << b, b+1
        k, A = q+1, a*(q+1)*H
        for w in (1, q, q**4):
            for variant in ("fixed", "adaptive", "touch"):
                if variant == "touch":
                    r = (1 << 32)*a*(w+1)*q*q*H
                    log_count, z = 256*(w+5)*A, 1
                else:
                    r = (1 << 38)*a*a*w*q*q*H**4
                    if variant == "adaptive":
                        r *= q
                    z = H
                    log_count = (8192*w*A*A if variant == "adaptive" else
                                 2048*w*A*(w*A+2).bit_length())
                p = (r//(64*z))//(2048*q)
                check(r < q**a and log_count < p//2, "exception count")
                times = [(2*p+(1 << j)-1)//(1 << j) for j in range(H)]
                check(256*q*sum(times) <= r//(64*z) and
                      all(t*(1 << j) >= 2*p for j, t in enumerate(times)), "retry budget")
                check(Fraction(1, 64*H)+Fraction(1, 128*H) < Fraction(1, 8*H+1),
                      "rounding slack")
                count += 1
    # lambda <= 6 for a=16, gamma=tau=1 in the touching estimate.
    check((14-1-1)*Fraction(1, 2) == 6, "exponent projection")
    return count


def advice(damage=""):
    # Small exhaustive integer sketch. Use powers of five on 2 blocks of
    # length two for the tiny fixture, then audit the collision maps directly.
    weights = (1, 1 if damage == "hash" else 5)
    table, valid, seen = {}, 0, 0
    for z in product(range(2), repeat=4):
        counts = (z[0]+z[1], z[2]+z[3])
        key = sum(x*y for x, y in zip(weights, counts))
        check(table.setdefault(key, counts) == counts, "ambiguous counts")
        indices = [i for i in range(4) if not table[key][i//2]]
        for j, t in product(indices, range(4)):
            # Core cell has color zero. Missing color is one.
            colors = (0, z[j], t % 2)
            check(colors[0] == colors[1], "invalid advisory label")
        seen += 1
        valid += bool(indices)
    check((seen, valid) == (16, 7), "clean block law")
    # Check the clean-block and integer range estimates at small powers.
    for q in (2, 4, 8, 16, 32, 64):
        check(Fraction(q-1, q)**q >= Fraction(1, 4), "block probability")
        size = q*(q.bit_length()-1)
        check(comb(3*size, size)**2 < 2**(6*size+1), "hash union")
        check(2*size*2**(6*size+2) < q**(16*(q+1)), "row range")
    return len(table), valid


def main():
    print("separator", decomposition(), "depths", centroid())
    reject("earliest has unpaid child", decomposition, "hide")
    reject("invalid subpool", decomposition, "empty")
    print("sweeps", fixture(), "budgets", budget())
    print("Strahler", strahler())
    reject("rank drop", strahler, True)
    reject("premature marking", fixture, "early")
    reject("full slice only", fixture, "full")
    p, fixed, pairs = semantic()
    census = saturate(p, fixed, pairs)
    check(census == (57, 53, 309736, 16, 26, 26), "saturation census")
    print("closed", census, "pair gains", decoder())
    reject("nonempty last line", semantic, "truncate")
    reject("split feasibility", saturate, p, fixed, pairs, "split")
    reject("input failure identity", saturate, p, fixed, pairs, "loss")
    for label, change in [("transitive pair", "consequence"), ("directed pair", "direction"),
                          ("iterated direction", "once"), ("pair needs arity 3", 3),
                          ("pair needs arity 4", 4), ("binary decision", "no binary"),
                          ("second import", "one import"), ("trial UP cascade", "no UP")]:
        reject(label, decoder, change)
    reject("permanent backbone", decoder, "outer")
    reject("failed literal restart", decoder, "stay")
    reject("trial backbone", decoder, "weak")
    reject("pair timing", decoder, "early")
    print("layers", ladder(1), ladder(2))
    reject("layer advance", ladder, 2, "rush")
    reject("citation loss", ladder, 1, "discard")
    reject("ladder conclusion", ladder, 1, "truncate")
    sp, raw = stored_sp(), on_cube(8)
    check(sp == (13, 7, 405) and raw == 30720, "control counts")
    print("SP", sp, "masks", raw)
    reject("uncovered SP valuation", stored_sp, "omit")
    reject("overlapping SP leaves", stored_sp, "repeat")
    reject("SP slack identity", stored_sp, "slack")
    reject("increasing mask", on_cube, 8, "left")
    reject("decreasing mask", on_cube, 8, "right")
    product_check = gap(256, 4, 5)
    check(product_check == (915712, [7, 14]), "oriented gap")
    print("product", product_check)
    reject("positive product mask", gap, 8, 3, 2, "left")
    reject("negative product mask", gap, 8, 3, 2, "right")
    reject("small thick pair", gap, 256, 2, 5, "unmasked")
    print("advice", advice())
    reject("ambiguous counts", advice, "hash")
    check(len(caught) == 33, "missing mutation")
    print("distinct rejections", len(caught))
    print("PASS seam 54N")


if __name__ == "__main__":
    main()
