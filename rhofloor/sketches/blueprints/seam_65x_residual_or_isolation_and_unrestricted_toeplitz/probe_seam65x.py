#!/usr/bin/env python3
"""Seam 65X. Exact experiments. No optimizable assertions or project imports."""
from collections import Counter
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from operator import xor


def eq(label, got, want):
    if got != want:
        raise ValueError((label, got, want))


def bit(x, j):
    return (x >> j) & 1


def par(x):
    return x.bit_count() % 2


def lin(rows, x):
    return reduce(xor, (a for j, a in enumerate(rows) if bit(x, j)), 0)


def span(rows):
    return tuple(lin(rows, i) for i in range(1 << len(rows)))


def rank(rows):
    basis = {}
    for x in rows:
        while x:
            k = x.bit_length()
            if k not in basis:
                basis[k] = x
                break
            x ^= basis[k]
    return len(basis)


def guard(raw):
    result = {}
    for j, v in raw:
        if j in result and result[j] != v:
            return None
        result[j] = v
    return tuple(sorted(result.items()))


def guards():
    """A prefix tree. One equation is already fixed by each path."""
    paths = [((0, 0), (0, 0)), ((0, 1), (1, 0)),
             ((0, 1), (1, 1), (2, 0)), ((0, 1), (1, 1), (2, 1))]
    eq("contradiction", guard(((2, 1), (2, 1), (2, 0))), None)
    actual, bill = set(), []
    for i, raw in enumerate(paths):
        g = guard(raw)
        fix = sum(1 << j for j, _ in g)
        rows = (1, 24, 32, 56) if i != 1 else (1, 8, 8)
        r = rank([a & ~fix for a in rows])
        face = {x for x in range(64) if all(bit(x, j) == v for j, v in raw)}
        hits = {x for x in face if all(par(x & a) == (i != 0 and a == 1)
                                       for a in rows)}
        eq("disjoint paths", actual & face, set())
        actual |= face
        eq("conditional rank", Q(len(hits), len(face)), Q(1, 2 ** r))
        bill.append((len(g), r, Q(len(hits), 64) if r >= 2 else Q(0)))
    eq("total guard cover", len(actual), 64)
    return tuple(bill), sum(q for _, _, q in bill)


def toeplitz():
    """Five z bits, z0=z1+z3, u0=u2. Check all pairs of live free bits."""
    hist = Counter()
    for key in range(64):
        if bit(key, 0) != bit(key, 2):
            continue
        raw = [key & 31, key >> 1]
        solved = [(a & 30) ^ (10 * bit(a, 0)) for a in raw]
        for pair in combinations(range(1, 5), 2):
            live = sum(1 << i for i in pair)
            r = rank([row & live for row in solved])
            hist[r] += 1
            for frozen in range(0, 32, 2):
                if frozen & live:
                    continue
                values = Counter()
                for free in range(0, 32, 2):
                    if free & ~live:
                        continue
                    z = frozen | free
                    full = z + (bit(z, 1) ^ bit(z, 3))
                    mul = 0
                    for j in range(5):
                        if bit(full, j):
                            mul ^= key << (4 - j)
                    v = (mul >> 4) & 3
                    eq("substituted votes", v, par(z & solved[0]) + 2 * par(z & solved[1]))
                    values[v] += 1
                eq("vote multiplicities", sorted(values.values()), [4 >> r] * (1 << r))
    return tuple(hist[i] for i in range(3))


def pencils(p, n):
    vectors = list(product(range(p), repeat=n))
    names = [v for v in vectors if any(v) and next(x for x in v if x) == 1]
    points = list(product(vectors, repeat=n))
    events = []
    for a in names:
        events.append(frozenset(i for i, mat in enumerate(points)
                                if all(sum(x * y for x, y in zip(a, row)) % p == 0
                                       for row in mat)))
    avoid = len(points) - len(set().union(*events))
    eq("invertible matrices", avoid, prod(p ** n - p ** j for j in range(n)))
    return len(points), events


def expand(n, events, cutoff, scale=1):
    """Compute the signed sum and the exact nonnegative frontier point by point."""
    all_x = frozenset(range(n))
    totals = [0] * n
    tails = [0] * n
    mass = [0] * (cutoff + 1)
    easy = {x for x in range(n) if x % 11 == 5}

    def visit(face, ids, blocked, h):
        mass[h] += len(face)
        if h == cutoff:
            for x in face - blocked - set().union(*(events[i] for i in ids)):
                tails[x] += 1
            return
        low = set()
        high = []
        for i in ids:
            common = face & events[i]
            if not common:
                continue
            if len(common) * scale >= len(face):
                low |= common
            else:
                high.append(i)
        blocked = blocked | low
        for x in face - blocked:
            totals[x] += (-1) ** h
        if face <= blocked:
            return
        for j, i in enumerate(high):
            visit(face & events[i], high[:j], blocked, h + 1)

    visit(all_x, list(range(len(events))), easy, 0)
    truth = all_x - easy - set().union(*events)
    for x in all_x:
        eq("signed remainder", totals[x] + (-1) ** cutoff * tails[x], int(x in truth))
    eq("tail mass", sum(tails) <= mass[-1], True)
    return tuple(Q(s, n) for s in mass)


def sieve():
    results = []
    for p, size in ((2, 3), (3, 2)):
        n, events = pencils(p, size)
        for ordered in (events, events[::-1]):
            for h in range(1, size + 2):
                bill = expand(n, ordered, h)
                for j, w in enumerate(bill):
                    eq("independent-chain bill", w * factorial(j) <= 1, True)
        results.append(bill)
    # Conditional scales of 2 absorb a new row, not only forced answers.
    raw = [{x for x in range(32) if par(x & a) == b and par(x & c) == 0}
           for a, b, c in [(3, 0, 4), (3, 1, 4), (7, 0, 8), (9, 1, 16)]]
    mean = sum(expand(32, perm, 2, 2)[2] for perm in permutations(raw)) / factorial(4)
    free_pairs = sum(len(a & b) for a, b in permutations(raw, 2)
                     if 2 * len(a & b) < len(a))
    eq("order averaging", mean, Q(free_pairs, 64))
    # A common bit and four independent bits. No test is forced on a hit.
    dense = [{x for x in range(32) if not bit(x, 0) and not bit(x, j)}
             for j in range(1, 5)]
    eq("common prefix", expand(32, dense, 3), (1, 1, Q(3, 4), Q(1, 4)))
    return tuple(results), mean


def small_cube():
    """Hypergeometric tails and literal deletion on all points of a tiny score image."""
    masks = [sum(1 << i for i in s) for s in combinations(range(6), 3)]
    data = []
    for w in range(7):
        sizes = Counter((mask & ((1 << w) - 1)).bit_count() for mask in masks)
        eq("sampling without replacement", [sizes[j] for j in range(4)],
           [comb(w, j) * comb(6 - w, 3 - j) for j in range(4)])
        data.append(sum(sizes[j] for j in (2, 3)))
    err, neg, signed = 0, 0, 0
    for v in range(32):
        score = v + 32 * par(v)
        tests = [((0, 0), (0, 0), (2, 1)), ((1, 1), (4, 0)), ((3, 0), (5, 1))]
        hits = [sum(1 << i for i, _ in guard(g)) for g in tests
                if all(bit(score, i) == b for i, b in g)]
        lost = 0
        for live in masks:
            kept = any((a & live).bit_count() <= 1 for a in hits)
            neg += int(not hits)
            lost += int(bool(hits) and not kept)
            signed += (-1) ** int(kept) - (-1) ** int(bool(hits))
        eq("first hit", lost <= (data[2] if hits else 0), True)
        err += lost
    eq("joint sign cost", signed, 2 * err)
    # Random binary compression for every list of three affine masks in two bits.
    cases = 0
    for rows in product(range(8), repeat=3):
        for x in range(4):
            vector = sum(par(a & (4 + x)) << j for j, a in enumerate(rows))
            eq("one polynomial", sum(par(s & vector) for s in range(8)), 4 * int(vector != 0))
            cases += 1
    return tuple(data), (err, neg, signed, cases)


def saturation():
    # Interpolation at 1 on 0,2,8. Exact joint laws of the emitted address bits.
    nodes = (0, 2, 8)
    weights = {i: prod(Q(1 - j, i - j) for j in nodes if j != i) for i in nodes}
    weights[1] = Q(-1)
    hist = []
    for direction in (1, -1):
        mass = sum(abs(q) for q in weights.values() if direction * q > 0)
        law = Counter()
        for i, q in weights.items():
            if direction * q > 0:
                for subset in combinations(range(8), i):
                    law[sum(1 << j for j in subset)] += abs(q) / mass / comb(8, i)
        hist.append(law)
    for subset in combinations(range(8), 2):
        mask = sum(1 << j for j in subset)
        for table in hist:
            eq("joint patterns", [sum(v for x, v in table.items() if x & mask == a)
                                  for a in sorted(set(x & mask for x in range(256)))],
               [Q(i, 49) for i in (36, 6, 6, 1)])
    # The two accepted 49-slot laws have integer multiplicities on a 14-fold refinement.
    common = 49 * 14
    length = 1 << common.bit_length()
    samples = []
    for law in hist:
        slots = []
        for x, q in law.items():
            eq("integer slots", (q * common).denominator, 1)
            slots += [x] * int(q * common)
        eq("slot count", len(slots), common)
        samples.append(slots + [0] * (length - common))
    for mask in range(256):
        if mask.bit_count() <= 2:
            eq("dyadic equality", Counter(x & mask for x in samples[0]),
               Counter(x & mask for x in samples[1]))
    return hist[0][0], hist[1][0], Q(samples[0].count(0) - samples[1].count(0), length)


def field(a, b):
    return a * bit(b, 0) ^ (2 * a * bit(b, 1)) ^ (7 * bit(a, 1) * bit(b, 1))


def link_law(q):
    pts = tuple(product(range(q), repeat=2))
    law = Counter()
    for a, b, w in product(pts, repeat=3):
        z = (w[0] ^ field(a[0], b[1]), w[1] ^ field(a[1], b[0]))
        law[(b, w), (a, z)] += 1
    return law


def valid_link(law, q):
    """Test the observed joint law, including the actual edges in every Fourier block."""
    times = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    pts = tuple(product(range(q), repeat=2))
    indices = tuple(product(pts, repeat=2))
    for side in (0, 1):
        marg = Counter()
        for edge, w in law.items():
            marg[edge[side]] += w
        if marg != Counter({i: q * q for i in indices}):
            return False
    if len(law) != q ** 6 or set(law.values()) != {1}:
        return False
    observed = {}
    for ((b, w), (a, z)) in law:
        shift = tuple(x ^ y for x, y in zip(w, z))
        if shift != (times[b[1]][a[0]], times[b[0]][a[1]]):
            return False
        observed[a, b, w] = shift
    if len(observed) != q ** 6:
        return False
    for c in pts:
        matrix = {}
        for a, b in product(pts, repeat=2):
            u, v = observed[a, b, (0, 0)]
            matrix[a, b] = (-1) ** ((times[c[0]][u] ^ times[c[1]][v]) & 1)
        for a, d in product(pts, repeat=2):
            dot = sum(matrix[a, b] * matrix[d, b] for b in pts)
            same = all(not x or y == z for x, y, z in zip(c, a, d))
            if dot != q * q * int(same):
                return False
    return True


A, B = (93, 98), (21, 122)
HA, HB = (5, 9, 17, 34, 67), (5, 10, 19, 34, 66)
SLOPE = (5, 25, 34, 74)
DUAL = {v: i for i, v in enumerate(span(HB))}


def trace(x, p, q):
    X = lin(A, x)
    g0, g1 = p & (127 ^ X), q & X
    v = g0 ^ g1
    y = par(B[0] & v) + 2 * par(B[1] & v)
    w = DUAL[v ^ y]
    sa = tuple(par(X & row & ((1 << i) - 1)) for row in HA for i in range(1, 8))
    sb = tuple(lin(HB[:i], w) for i in range(1, 6))
    return x, X, g0, g1, v, y, w, sa, sb, int(y == 0)


def valid_trace(x, p, q, tr):
    """Check every gate from the supplied endpoints, without consulting trace()."""
    tag, X, left, right, v, y, w, sa, sb, ok = tr
    if tag != x or X & 3 != x or not 0 <= y < 4 or not 0 <= w < 32:
        return False
    if any(type(a) is not int or not 0 <= a < 128 for a in (X, left, right, v, p, q)):
        return False
    for i in range(7):
        selected = bit(X, i)
        if bit(left, i) != (bit(p, i) if not selected else 0):
            return False
        if bit(right, i) != (bit(q, i) if selected else 0):
            return False
        if bit(v, i) != bit((p, q)[selected], i):
            return False
    states = []
    for row in HA:
        acc = 0
        for j in range(7):
            acc ^= bit(row, j) * bit(X, j)
            states.append(acc)
        if acc:
            return False
    if sa != tuple(states) or len(sb) != 5:
        return False
    acc = 0
    for j, row in enumerate(HB):
        if bit(w, j):
            acc ^= row
        if sb[j] != acc:
            return False
    return (acc == v ^ y) and ok == int(not y)


def observe(tr, p, q):
    X, v, w = tr[1], tr[4], tr[6]
    i = (v + w) % 7
    c = 1 - bit(X, i)
    a = bit((p, q)[c], i)
    j = (i + a * (1 + w % 6)) % 7
    d = 1 - bit(X, j)
    return (i, c, a, j, d, bit((p, q)[d], j))


def oracle(x, y):
    """Enumerate certificates and solve the wire equations directly, then lazy-query."""
    X, = [u for u in range(128) if u & 3 == x and all(par(u & a) == 0 for a in HA)]
    law = Counter()
    for w in range(32):
        sa = []
        for row in HA:
            tot = 0
            for j in range(7):
                tot ^= bit(row, j) & bit(X, j)
                sa.append(tot)
        sb = []
        tot = 0
        for j in range(5):
            tot ^= HB[j] if bit(w, j) else 0
            sb.append(tot)
        v = tot ^ y
        g = [sum(bit(v, i) << i for i in range(7) if bit(X, i) == s) for s in (0, 1)]
        tr = (x, X, *g, v, y, w, tuple(sa), tuple(sb), int(not y))
        i = (w + v) % 7
        for a, fresh in product(range(2), repeat=2):
            j = (i + 1 + w % 6) % 7 if a else i
            record = (i, 1 ^ bit(X, i), a, j, 1 ^ bit(X, j), fresh if a else a)
            law[tr, record] += 4
    return law


def valid_change(move):
    x, i, p, q, u, v, before, after, sib0, sib1 = move
    if not (0 <= x < 4 and i in (0, 1)):
        return False
    s = 1 << i
    if (p ^ u, q ^ v) != ((s, 0) if bit(x, i) else (0, s)):
        return False
    for tag, a, b, tr in ((x, p, q, before), (x, u, v, after),
                          (x ^ s, p, q, sib0), (x ^ s, u, v, sib1)):
        if not valid_trace(tag, a, b, tr):
            return False
    return before == after and before[5] == 0 and sib0[5] == s and sib1[5] == 0


def split_masks():
    return tuple(tuple(a for a in range(8) if par(a) == value) for value in range(2))


def share_data():
    events = {}
    for side, masks in enumerate(split_masks()):
        for n in range(4):
            for sub in combinations(range(3), n):
                events[side, sub] = Counter(tuple(bit(a, i) for i in sub) for a in masks)
    return events


def valid_shares(events):
    if len(events) != 16:
        return False
    for v in (0, 1):
        for n in range(4):
            for sub in combinations(range(3), n):
                want = Counter()
                for a, b in product(range(2), repeat=2):
                    triple = (a, b, (v + a + b) % 2)
                    want[tuple(triple[j] for j in sub)] += 1
                if events.get((v, sub)) != want:
                    return False
    return True


def privacy():
    for rows, dual in ((A, HA), (B, HB), (tuple(a & b for a, b in product(A, B)), SLOPE)):
        eq("orthogonal code", sorted(span(dual)),
           [x for x in range(128) if all(not par(x & a) for a in rows)])
    leaks = []
    for h in range(4):
        for slots in combinations(range(7), h):
            bins = Counter(tuple(bit(x, i) for i in slots) for x in span(SLOPE))
            if len(bins) != 2 ** h:
                leaks.append(slots)
            else:
                eq("uniform slopes", set(bins.values()), {16 >> h})
    eq("leak boundary", leaks, [(0, 2, 4), (1, 5, 6), (3, 4, 6)])
    # Changes affect just the first share of the unselected systematic record.
    share_moves = 0
    for old, other, selected in product(range(8), range(8), range(2)):
        new = old ^ 1
        pair = [old, old]
        pair[selected] = other
        past = tuple(pair)
        pair[1 - selected] = new
        eq("share XOR", par(old) ^ par(new), 1)
        eq("gated shares", (pair[selected], past[1 - selected] ^ pair[1 - selected]), (other, 1))
        share_moves += 1
    keys = changes = 0
    for x, d0, d1 in product(range(4), repeat=3):
        law = Counter()
        y = (d0 & ~x) ^ (d1 & x)
        for a, h in product(span(HB), span(SLOPE)):
            p, q = a ^ d0, a ^ h ^ d1
            tr = trace(x, p, q)
            eq("local trace equations", valid_trace(x, p, q, tr), True)
            eq("data", tr[5], y)
            law[tr, observe(tr, p, q)] += 1
            if y:
                continue
            for i in range(2):
                s = 1 << i
                if not (d0 | d1) & s:
                    continue
                u, v = a ^ (d0 & ~s), a ^ h ^ (d1 & ~s)
                move = (x, i, p, q, u, v, tr, trace(x, u, v),
                        trace(x ^ s, p, q), trace(x ^ s, u, v))
                eq("legal change", valid_change(move), True)
                changes += 1
        eq("adaptive reference", law == oracle(x, y), True)
        keys += len(law)
    eq("split records", valid_shares(share_data()), True)
    return keys, changes, share_moves


def changed(t, i, value):
    return t[:i] + (value,) + t[i + 1:]


def witness():
    p, q, u = 4, 28, 5
    move = (1, 0, p, q, u, q, trace(1, p, q), trace(1, u, q),
            trace(0, p, q), trace(0, u, q))
    return dict(literals=guard(((1, 1), (3, 0), (1, 1))), bill=guards(),
                votes=toeplitz(), chains=sieve(), cube=small_cube(), game=saturation(),
                link=link_law(2), trace=move[6], change=move, shares=share_data(),
                adaptive=observe(move[6], p, q))


def obligations():
    return {
        "literals": lambda z: z["literals"] == ((1, 1), (3, 0)),
        "bill": lambda z: z["bill"] == (((1, 2, Q(1, 8)), (2, 1, 0),
                                         (3, 2, Q(1, 32)), (3, 2, Q(1, 32))), Q(3, 16)),
        "votes": lambda z: z["votes"] == (20, 108, 64),
        "chains": lambda z: z["chains"] == (((1, Q(7, 8), Q(21, 64), Q(1, 32), 0),
                                               (1, Q(4, 9), Q(2, 27), 0)), Q(3, 16)),
        "cube": lambda z: z["cube"] == ((0, 0, 4, 10, 16, 20, 20), (48, 280, 96, 2048)),
        "game": lambda z: z["game"] == (Q(3, 7), 0, Q(147, 512)),
        "link": lambda z: valid_link(z["link"], 2),
        "trace": lambda z: valid_trace(1, 4, 28, z["trace"]),
        "change": lambda z: valid_change(z["change"]),
        "shares": lambda z: valid_shares(z["shares"]),
        "adaptive": lambda z: (z["trace"], z["adaptive"]) in oracle(1, 0),
    }


def data_checks():
    w = witness()
    mutations = {}

    def damage(label, name, value):
        mutations[label] = name, {**w, name: value}

    damage("multiply a duplicate", "literals", ((1, 1), (3, 0), (1, 1)))
    damage("charge paths at unit mass", "bill", (w["bill"][0], Q(3, 4)))
    damage("prior rank after pin", "bill", (changed(w["bill"][0], 0, (1, 3, Q(1, 16))), Q(1, 8)))
    damage("drop key conditioning", "votes", (40, 216, 128))
    damage("assume independent triples", "chains",
           ((changed(w["chains"][0][0], 3, Q(35, 512)), w["chains"][0][1]), w["chains"][1]))
    damage("omit permutation price", "chains", (w["chains"][0], Q(3, 8)))
    damage("replace first hit by union", "cube", (w["cube"][0], (96, 280, 96, 2048)))
    damage("halve sign cost", "cube", (w["cube"][0], (48, 280, 48, 2048)))
    damage("forget rejection slots", "game", (Q(3, 7), 0, Q(3, 7)))
    damage("perfect copy", "link", Counter({(a, a): 4 for a, b in w["link"]}))
    # Also retain distinct, unit-weight edges and both marginals.
    shifted = Counter()
    for a, (b, (i, j)) in w["link"]:
        shifted[a, (b, (i ^ 1, j))] += 1
    damage("wrong orbit graph", "link", shifted)
    tr = w["trace"]
    for i, mask, label in ((1, 4, "illegal selector"), (2, 1, "unselected bit"),
                           (3, 1, "false selected bit"), (4, 1, "wrong merge"),
                           (5, 1, "spurious data"), (6, 4, "wrong certificate"),
                           (9, 1, "unverified acceptance")):
        damage(label, "trace", changed(tr, i, tr[i] ^ mask))
    for i in (7, 8):
        damage("broken prefix " + str(i), "trace", changed(tr, i, changed(tr[i], 1, tr[i][1] ^ 1)))
    mv = w["change"]
    damage("no change", "change", changed(mv, 4, mv[2]))
    damage("sibling still rejected", "change", changed(mv, 9, mv[8]))
    damage("sibling already valid", "change", changed(mv, 8, mv[9]))
    damage("old trace overwritten", "change", changed(mv, 7, mv[9]))
    damage("wrong side", "change", changed(mv, 5, mv[5] ^ 1))
    damage("hidden two-share leak", "shares",
           {**w["shares"], (1, (0, 2)): Counter({(0, 1): 2, (1, 0): 2})})
    damage("stale full split", "shares", {**w["shares"], (1, (0, 1, 2)): w["shares"][0, (0, 1, 2)]})
    damage("read selected record", "adaptive", changed(w["adaptive"], 1, 1 ^ w["adaptive"][1]))
    return w, obligations(), mutations


if __name__ == "__main__":
    data = witness()
    for name, predicate in obligations().items():
        eq(name, predicate(data), True)
        if name in ("bill", "votes", "chains", "cube", "game"):
            print(name, data[name])
    joint = link_law(4)
    eq("GF(4) incidence", valid_link(joint, 4), True)
    replay = privacy()
    eq("selector totals", replay, (6144, 8192, 128))
    print("link edges, adaptive keys, upgrades, split changes", len(joint), *replay)

