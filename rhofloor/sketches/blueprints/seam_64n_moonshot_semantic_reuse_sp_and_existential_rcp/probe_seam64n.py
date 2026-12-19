#!/usr/bin/env python3
"""Exact small instances for Seam 64N. No project imports or external solvers."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod

BITS = (0, 1)


def check(value, why):
    if value is not True:
        raise ArithmeticError((why, value))


def same(a, b, why):
    if a != b:
        raise ArithmeticError((why, a, b))


def cube(n):
    return product(BITS, repeat=n)


def chi(z, u):
    return (-1) ** (z & u).bit_count()


def walsh(values):
    n = len(values)
    return tuple(F(sum(v * chi(x, u) for x, v in enumerate(values)), n)
                 for u in range(n))


def freeze():
    # The distinct tuples choose exactly one frequency per group.
    groups = ((1, 2), (4, 8), (16, 32))
    cols = range(64)
    phase = tuple((-1) ** (((1-(z & 1)) * (z >> 2 & 1))
                            + (z >> 3 & 1) * (z >> 5 & 1) + (z >> 4 & 1))
                  for z in cols)
    spec = walsh(phase)
    same(tuple(sum(c * chi(z, u) for u, c in enumerate(spec)) for z in cols),
         phase, "inverse")
    coefficients = {t: spec[sum(t)] for t in product(*groups)}
    same(sum(c != 0 for c in coefficients.values()), 2, "nonzero tuples")
    ds = {}
    for mask in range(8):
        held = tuple(j for j in range(3) if mask >> j & 1)
        free = tuple(j for j in range(3) if j not in held)
        weights = {}
        for t, val in coefficients.items():
            key = tuple(t[j] for j in held)
            weights[key] = weights.get(key, 0) + val
        ds[mask] = sum(v*v for v in weights.values())
        frozen = {}
        held_bits = sum(sum(groups[j]) for j in held)
        for z in cols:
            key = z & held_bits
            term = phase[z]*prod(sum(chi(z, u) for u in groups[j]) for j in free)
            frozen[key] = frozen.get(key, 0) + term
        frozen = {k: F(v * len(frozen), 64) for k, v in frozen.items()}
        for key, val in weights.items():
            same(F(sum(v*chi(z, sum(key)) for z, v in frozen.items()), len(frozen)),
                 val, ("coefficient", mask, key))
        check(ds[mask] <= F(sum(v*v for v in frozen.values()), len(frozen)),
              "whole group Bessel")
    total = sum(coefficients.values())
    halves = [8 * sum(c for t, c in coefficients.items()
                      if (sum(t) & z) == sum(t)) for z in cols]
    same(F(sum(halves), 64), total, "renormalized half")
    same(F(sum((x-total)**2 for x in halves), 64), sum(ds.values())-ds[0],
         "all diagonal terms")
    return tuple(ds.values())


def support(mask, n):
    return tuple(i for i in range(n) if mask & (1 << i))


def edges4(mask):
    pairs = tuple(combinations(range(4), 2))
    return frozenset(pair for j, pair in enumerate(pairs) if mask >> j & 1)


def sinks(edges, misses):
    return frozenset(i for i in misses
                     if not any(a == i and b in misses for a, b in edges))


def graphs():
    edge_order = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
    actual = set()
    for mask in range(64):
        g = edges4(mask)
        actual.add(g)
        ref = {e for e, flag in zip(edge_order, reversed(f"{mask:06b}")) if flag == "1"}
        same(g, ref, "labeled graph")
        for bits in cube(4):
            misses = {j for j, flag in enumerate(bits) if flag}
            expected = set(misses)
            for (a, b) in ref:
                if bits[b]:
                    expected.discard(a)
            hit = sinks(g, misses)
            same(hit, expected, "exact sinks")
            same(bool(hit), bool(misses), "sink existence")
            for bound in range(1, 5):
                z = len(hit)
                minor = 1-prod((1-F(z, j))**2 for j in range(1, bound+1))
                same(minor, 1-F(comb(z-1, bound)**2 if z else 1), "interpolation")
                check(minor <= bool(misses), "minorant")
    same(len(actual), 64, "distinct graphs")
    # Independent law has heterogeneous marginals. Compare each signed term.
    events = tuple(frozenset(z for z in range(32) if (z & m) == 0)
                   for m in (1, 3, 7, 15, 31))
    expanded = {}
    for center in range(5):
        for b in cube(4-center):
            monomial = (center,) + tuple(center+1+j for j, bit in enumerate(b) if bit)
            expanded[monomial] = (-1)**sum(b)
    gap = F(0)
    for mask in range(1, 32):
        J = support(mask, 5)
        sign = expanded[J]
        same(sign, (-1)**(len(J)+1), "clique coefficient")
        independent = prod(1-F(len(events[j]), 32) for j in J)
        same(independent, prod(1-F(1, 2**(j+1)) for j in J), ("marginals", J))
        real = F(sum(all(z not in events[j] for j in J) for z in range(32)), 32)
        same(real, 1-F(1, 2**(min(J)+1)), ("moments", J))
        gap += sign*(independent-real)
    same(gap, F(1, 32)-F(1, 32768), "signed joint error")
    return len(actual)*16, gap


def phase_code():
    # Overlapping comparisons with independent private bits. No parity
    # implementability is assumed in the separate linear algebra control.
    count = 0
    for family in combinations(range(1, 16), 3):
        degrees = [sum((u >> j) & 1 for u in family) for j in range(4)]
        same(degrees, [sum(c == "1" for c in col)
                       for col in zip(*(format(u, "04b")[::-1] for u in family))],
             "labeled column degrees")
        load = max(degrees)
        events = [{x for x in range(16) if x & m == 0} for m in family]
        joint = F(len(set.intersection(*events)), 16)
        same(joint, F(1, 2**(family[0] | family[1] | family[2]).bit_count()), "read")
        check(joint**load <= prod(F(len(e), 16) for e in events), "read bound")
        dep = {j for j in range(4) if degrees[j] > 1}
        mask = sum(1 << j for j in dep)
        for m, event in zip(family, events):
            spec = walsh(tuple(int(x in event) for x in range(16)))
            for x in range(16):
                value = sum(c*chi(x, a) for a, c in enumerate(spec) if not a & ~mask)
                same(value, F(sum(y in event for y in range(16) if (y^x) & mask == 0),
                              2**(4-len(dep))), "whole shared group projection")
        count += 1
    same(count, 455, "all supports")
    # Pairwise uniform codes U,V,U+V need not have a uniform joint law.
    code = [(u, v, u ^ v) for u in range(8) for v in range(8)]
    for i, j in combinations(range(3), 2):
        same({(row[i], row[j]) for row in code}, set(product(range(8), repeat=2)),
             "pairwise projection")
    same(sum(row == (0, 0, 0) for row in code), 1, "dependent joint")
    return count


def repair(s, t, u, v, g, branch):
    a, b = 1-2*t-s+2*g, 2*t-1+s+2*g
    p = s+2*(u if branch == 0 else 1-u)+g
    q, r = -s+2*v+g, -s+2*(1-v)+g
    d = -u if branch == 0 else u-1
    e = 6*(-1-s)+16*d-106*g
    entries = (24*a, 8*p, 24*b, q, r)
    return e, entries


def normalized(new, divisor, raw):
    if min(new) < 0 or divisor <= 0 or divisor != new[1]:
        return None
    return tuple(F(z, divisor) for z in raw)


def reuse():
    check(normalized((1, 0), 0, (-1, -1)) is None, "zero divisor")
    same(normalized((3, 2), 2, (-1, -1)), (F(-1, 2),)*2, "proper division")
    outside = good = 0
    for aa, bb, t, u, v, g in product(BITS, BITS, BITS, BITS, BITS, range(3)):
        s = aa+bb-1
        pair = [repair(s, t, u, v, g, j) for j in BITS]
        for e, entries in pair:
            same(e+sum(entries), -4, "dual identity")
        parent = 1+F(sum(e for e, _ in pair), 16)
        same(parent, F(-12*(1+s)-212*g, 16), "old parent")
        same(parent >= 0, s == -1 and g == 0, "certified domain")
        j = int(pair[0][0] < 0)
        _, terms = pair[j]
        a, p, b, q, r = terms
        selected = (0 if a < 0 else 1) if a+p < 0 else (2 if b < 0 else 3 if q < 0 else 4)
        if g == 0:
            check(terms[selected] < 0, "off-slice witness")
            good += 1
            outside += int(parent < 0)
    for point in product((F(-1, 2), F(0), F(1, 2)), repeat=5):
        for j in BITS:
            e, entries = repair(*point, j)
            same(e+sum(entries), -4, "off cube identity")
    same((good, outside), (32, 24), "semantic gap")
    return good, outside


def pyramid(h):
    return {(i, j): ((i+1, j), (i+1, j+1)) if i < h else ()
            for i in range(h+1) for j in range(i+1)}


def paths(graph):
    active = [((0, 0),)]
    done = []
    while active:
        p = active.pop()
        if graph[p[-1]]:
            active.extend(p+(v,) for v in graph[p[-1]])
        else:
            done.append(frozenset(p))
    return tuple(done)


def answer(alive, query):
    avoid = tuple(path for path in alive if query not in path)
    return (avoid, 1) if avoid else (alive, 0)


def pebble():
    count = 0
    for h in range(1, 6):
        g = pyramid(h)
        want = {frozenset((i, sum(bits[:i])) for i in range(h+1)) for bits in cube(h)}
        start = paths(g)
        same(set(start), want, "all zero paths")
        same(len(start), 2**h, "path count")
        states = {(frozenset(start), frozenset())}
        for i in range(h):
            new = set()
            for available, blocked in states:
                for v in g:
                    after, bit = answer(tuple(available), v)
                    banned = blocked | ({v} if bit else set())
                    expected = {p for p in want if p.isdisjoint(banned)}
                    same(set(after), expected, "avoidance")
                    same(bit, int(any(v not in p for p in available)), "greedy answer")
                    tips = {j for j in range(h+1) if any((h, j) in p for p in after)}
                    check(len(tips) >= h-i, "frontier")
                    if i+1 < h:
                        check(len(tips) >= 2, "no forced source")
                    new.add((frozenset(after), frozenset(banned)))
                    count += 1
            states = new
    return count


def base_words(g):
    # A signed name (v,b) means a value b that contributes to falsity.
    words = [frozenset([((0, 0), 1)])]
    for v, parents in g.items():
        words.append(frozenset([(v, 0)] + [(u, 1) for u in parents]))
    return words


def lift(g, m):
    return {frozenset((v, j, b) for (v, b), j in zip(sorted(word), values))
            for word in base_words(g) for values in product(range(m), repeat=len(word))}


def minimal(words):
    return {w for w in words if not any(z < w for z in words)}


def lifted_checks():
    # Independent labeled edge and antichain oracle. Include both signs.
    g = pyramid(2)
    m = 2
    raw = lift(g, m)
    expected = set()
    for i in range(3):
        for j in range(i+1):
            for a in BITS:
                if i == 0:
                    expected.add(frozenset([((i, j), a, 1)]))
                if i == 2:
                    expected.add(frozenset([((i, j), a, 0)]))
                else:
                    for b, c in cube(2):
                        expected.add(frozenset([((i, j), a, 0), ((i+1, j), b, 1),
                                                ((i+1, j+1), c, 1)]))
    same(raw, expected, "lifted labeled clauses")
    same(minimal(raw), expected, "labeled antichain")
    for case in cube(2):
        guarded = {w | {("guard-a", case[0]), ("guard-b", case[1])} for w in raw}
        same(minimal(guarded), {w | {("guard-a", case[0]), ("guard-b", case[1])}
                                for w in expected}, ("case antichain", case))
    # Query selected bits, trying the two predecessors in order.
    routed = set()
    mandatory = set()
    for selectors in cube(len(g)):
        address = dict(zip(g, selectors))
        for pattern in cube(len(g)):
            bit = dict(zip(g, pattern))
            v = (0, 0)
            if bit[v]:
                fault = (v,)
            else:
                while True:
                    u = next((p for p in g[v] if not bit[p]), None)
                    if u is None:
                        fault = (v,) + g[v]
                        break
                    v = u
            witness = frozenset((x, address[x], bit[x]) for x in fault)
            check(witness in expected, "actual failed axiom")
            selected = {(w, address[w], bit[w]) for w in bit}
            failed = {word for word in raw if word <= selected}
            check(witness in failed, "failure on the current input")
            if len(failed) == 1:
                mandatory.add(witness)
            routed.add(witness)
    same(routed, expected, "every lifted exit")
    same(mandatory, expected, "every output forced on some product point")
    check(len(mandatory) > 2**(2*2), "two depth-two routines insufficient")
    # A pair of opposing carriers can never isolate an active middle
    # point from both unrestricted extreme fibers, even after recoding.
    for offset, left, right in product(range(-3, 4), range(5), range(5)):
        values = tuple(offset + left*s + right*(-s) for s in (-1, 0, 1))
        same(values, (offset-left+right, offset, offset+left-right), "scalar at cases")
        same(max(values[0], values[2]), offset+abs(left-right), "convex escape")
        check(values[1] < 0 or max(values[0], values[2]) >= 0, "middle obstruction")
    for aa, bb, ga in product((F(0), F(1, 2), F(1)), repeat=3):
        s = aa+bb-1
        for a, b in cube(2):
            guard = {(0, 0): -1-s, (1, 1): s-1, (1, 0): 2*(aa-1)-s,
                     (0, 1): -2*aa+s}[(a, b)]
            same(guard-ga, -abs(aa-a)-abs(bb-b)-ga, "guard identity")
    # OR exit search on completely unrestricted gate/selector bits.
    or_count = 0
    for m in range(2, 6):
        for x in cube(m):
            for p in cube(m+1):
                if p[0] or not p[m]:
                    or_count += 1
                    continue
                j = max(i for i in range(m) if p[i] == 0)
                same(p[j+1], 1, "last true prefix")
                check(x[j] == 1 or (p[j]+x[j]+1-p[j+1] == 0), "selector or gate")
                or_count += 1
    return len(expected), len(mandatory), or_count


def prices():
    charges = 0
    for n in range(1, 10):
        costs = {}
        for cuts in cube(n-1):
            boundaries = [0]+[i+1 for i, b in enumerate(cuts) if b]+[n]
            sizes = tuple(b-a for a, b in zip(boundaries, boundaries[1:]))
            k = len(sizes)
            costs[k] = min(costs.get(k, 2**n), sum(2**x for x in sizes))
            for j in range(1, 1 << k):
                active = tuple(sizes[i] for i in support(j, k))
                check(sum(2**d for d in active) <= 2**sum(active), "leaf charge")
                charges += 1
            for addr in cube(n-1):
                y = (1,) + addr + (0,)
                l, r = 0, k
                while r-l > 1:
                    mid = (l+r)//2
                    if y[boundaries[mid]]:
                        l = mid
                    else:
                        r = mid
                same((y[boundaries[l]], y[boundaries[r]]), (1, 0), "bracket ends")
        same(costs, {k: (k+n%k)*2**(n//k) for k in range(1, n+1)}, "balanced optimum")
    for a, b, g in product(BITS, BITS, range(3)):
        s = a+b-1
        if s >= 0:
            if -g >= 0:
                check(-g-s >= 0 or -g-1+s >= 0, "two-case cover")
            if -g-s >= 0:
                same((a+b, g), (1, 0), "main slice")
        else:
            same(-1-s-g, -g, "fixed left repair")
    return charges


def bands(h):
    lo, hi = -(h//2), (h-1)//2
    result = []
    for j in range(h):
        result.append((lo, hi))
        if j % 2 == 0:
            lo += 1
        else:
            hi -= 1
    return result


def rare_events(ranks, cuts, t):
    ordered = sorted(cuts)
    marks = {ordered[(j*len(cuts)-1)//t] for j in range(1, t+1)}
    return tuple(frozenset(i for i, c in enumerate(cuts)
                           if rank <= c and not any(rank <= f <= c for f in marks))
                 for rank in ranks)


def marginal(e, n, t):
    return len(e)*t <= n


def intervals(h, m, t):
    bs = bands(h)
    same(bs[-1], (0, 0), "singleton")
    # Two rows per code, ambient equality on each tied pair.
    codes = tuple(x for x in range(m) for _ in BITS)
    keep = set(range(m))
    diagonal = tuple(range(0, m, h))
    event_list = []
    for j, (lo, hi) in enumerate(bs):
        same((lo, hi), (-(h//2)+(j+1)//2, (h-1)//2-j//2), "endpoints")
        same(hi-lo+1, h-j, "interval length")
        for a, b in combinations(diagonal, 2):
            same((lo <= a-b <= hi, lo <= b-a <= hi), (False, False), "both crosses")
        both = [set(range(m)) for _ in codes]
        for orient in (1, -1):
            order = sorted(range(2*m), key=lambda i: orient*codes[i])
            ranks = [order.index(i)+1 for i in range(2*m)]
            cuts = [sum((r-u <= hi if orient == 1 else r-u >= lo) for r in codes)
                    for u in range(m)]
            events = rare_events(ranks, cuts, t)
            landmarks = {sorted(cuts)[(j*m+t-1)//t-1] for j in range(1, t+1)}
            for i, rank in enumerate(ranks):
                allowed = {u for u in range(m)
                           if (codes[i]-u <= hi if orient == 1 else codes[i]-u >= lo)}
                reject = {u for u in range(m) if any(cuts[u] >= f >= rank for f in landmarks)}
                same(events[i], allowed-reject, "exact marginal")
                check(marginal(events[i], m, t), "small gap")
                both[i].intersection_update(events[i])
        for x in range(m):
            if not all(x in both[2*x+b] for b in BITS):
                keep.discard(x)
        event_list.append(both)
    check(len(keep) >= m-3*t*h*(h+1)//2, "survivors")
    for x in keep:
        for b in BITS:
            same(set.intersection(*(e[2*x+b] for e in event_list)), {x}, "joint fiber")
    return len(keep), tuple(len(e[2*min(keep)]) for e in event_list)


def pruning(h):
    # Abstract scores and a full color pattern at each score.
    # Every band exit gets a private refinement tree. Common axiom
    # terminals can be larger, including at every score.
    deltas = tuple(range(-h, h+1))
    points = tuple(product(deltas, tuple(cube(3))))
    full = (1 << len(points))-1

    def section(f):
        return sum(1 << i for i, (x, y) in enumerate(points) if f(x, y))

    blocks = [section(lambda x, y: a <= x <= b) for a, b in bands(h)]
    lo, hi = bands(h)[0]
    rays = (section(lambda x, y: x < lo), section(lambda x, y: x > hi))
    exits = [*rays, *(a ^ b for a, b in zip(blocks, blocks[1:])), blocks[-1]]
    earlier = [section(lambda x, y: y[i] == y[j] == c)
               for i, j in combinations(range(3), 2) for c in BITS]
    same(len(set(earlier)), 6, "labeled collisions")
    terminals = tuple(earlier)
    for exc in exits:
        for d in deltas:
            piece = exc & section(lambda x, y: x == d)
            if not piece:
                continue
            for depth in range(3, -1, -1):
                for bits in cube(depth):
                    cell = exc & section(lambda x, y: x == d and y[:depth] == bits)
                    same(cell.bit_count(), 2**(3-depth), "private cell size")
                    same(cell, sum(1 << j for j, (x, y) in enumerate(points)
                                   if x == d if y[:len(bits)] == bits), "labeled cell")
                    if depth == 3:
                        check(any(cell & t == cell for t in terminals), "singleton axiom")
                    else:
                        left, right = [cell & section(lambda x, y: y[depth] == b)
                                       for b in BITS]
                        check(left in earlier and right in earlier, "earlier children")
                        same((left | right, left & right), (cell, 0), "refinement")
                    earlier.append(cell)
        if exc not in earlier:
            earlier.append(exc)
    targets = [*reversed(blocks[:-1]), full ^ rays[0], full]
    for v in targets:
        possible = {frozenset((a, b)) for a in earlier for b in earlier if v & ~(a | b) == 0}
        if v == full:
            expected = (rays[0], full ^ rays[0])
        elif v == full ^ rays[0]:
            expected = (rays[1], blocks[0])
        else:
            j = blocks.index(v)
            expected = (exits[2+j], blocks[j+1])
        same(possible, {frozenset(expected)}, "all earlier covers")
        earlier.append(v)
    same(sum(exits), full, "partition")
    return len(targets)


def data_checks():
    witness = dict(old=(1, 0), new=(3, 2), divisor=2, merged=(F(-1, 2),)*2,
                   answer=0, dual=(6, 16, 106, 24, 24, 8, 1, 1),
                   edges=edges4(37), misses={0, 2, 3}, hit={3},
                   marginal=frozenset(range(64)), interval=tuple(bands(4)),
                   exits=lift(pyramid(1), 2), code=(0, 1, 2, 3), budget=(6, 16, 2))
    checks = {
        "old coordinate": lambda w: w["old"] == (1, 0),
        "same form": lambda w: w["new"][0]-w["new"][1] == 1,
        "positive answer": lambda w: w["new"][1] > 0 and w["divisor"] > 0,
        "divisor": lambda w: w["divisor"] == w["new"][1],
        "normalize": lambda w: normalized(w["new"], w["divisor"], (-1, -1)) == w["merged"],
        "bypass": lambda w: w["answer"] == 0,
        "affine dual": lambda w: all(
            sum(a*b for a, b in zip(w["dual"], (-1-s, -u, -g, 1-2*t-s+2*g,
                2*t-1+s+2*g, s+2*u+g, -s+2*v+g, -s+2-2*v+g))) == -4
            for s, u, v, t, g in cube(5)),
        "edges": lambda w: w["edges"] == {(0, 1), (0, 3), (2, 3)},
        "sinks": lambda w: w["hit"] == sinks(w["edges"], w["misses"]),
        "mass": lambda w: marginal(w["marginal"], 256, 4),
        "even band": lambda w: w["interval"] == ((-2, 1), (-1, 1), (-1, 0), (0, 0)),
        "signed exits": lambda w: minimal(w["exits"]) == lift(pyramid(1), 2),
        "joint": lambda w: w["code"] == tuple(range(4)),
        "exponent": lambda w: 3*(w["budget"][0]-1) < sum(w["budget"][1:]) <= 3*w["budget"][0],
    }
    flipped = {frozenset((v, j, b ^ int(v == (1, 0))) for v, j, b in word)
               for word in witness["exits"]}
    errors = [
        ("alter inherited", "old coordinate", dict(old=(3, 2))),
        ("break equality", "same form", dict(new=(3, 1))),
        ("form preserving zero", "positive answer", dict(new=(1, 0), divisor=0)),
        ("negative scale", "positive answer", dict(divisor=-1)),
        ("stale divisor", "divisor", dict(divisor=1)),
        ("lost tie", "normalize", dict(merged=(F(-1, 2), F(-2, 3)))),
        ("false bypass", "bypass", dict(answer=1)),
        ("missing repair", "affine dual", dict(dual=(6, 16, 106, 24, 24, 8, 1, 0))),
        ("thin graph", "edges", dict(edges=edges4(36))),
        ("ignore outgoing", "sinks", dict(hit={0, 3})),
        ("oversized gap", "mass", dict(marginal=set(range(65)))),
        ("odd rounding", "even band", dict(interval=tuple(bands(3)))),
        ("flip polarity", "signed exits", dict(exits=flipped)),
        ("folded code", "joint", dict(code=(0, 1, 2, 2))),
        ("one too few", "exponent", dict(budget=(5, 16, 2))),
    ]
    return witness, checks, {name: (target, {**witness, **patch}) for name, target, patch in errors}


def main():
    print("freeze", *(str(x) for x in freeze()))
    print("ordered sinks and joint excess", graphs(), "support triples", phase_code())
    print("semantic cover and enlargement", reuse())
    print("adversary transitions", pebble(), "lift and prefix exits", lifted_checks())
    print("leaf charges", prices())
    for h, m in ((5, 256), (4, 257)):
        print("band", h, m, intervals(h, m, 4), "forced covers", pruning(h))
    witness, checks, edits = data_checks()
    same(edits["form preserving zero"][1]["divisor"], 0, "zero after recoding")
    same(edits["false bypass"][1]["answer"], sum(BITS), "changed unit weight")
    check(all(test(witness) for test in checks.values()), "baseline")
    same(len(edits), 15, "negative tests")
    for label, (target, item) in edits.items():
        same(next((k for k, test in checks.items() if not test(item)), None), target, label)
    print("targeted controls", len(edits))


if __name__ == "__main__":
    main()
