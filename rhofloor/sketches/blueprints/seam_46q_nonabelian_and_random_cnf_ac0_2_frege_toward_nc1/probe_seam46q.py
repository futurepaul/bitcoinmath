"""Finite, deterministic checks for Seam 46Q. No sampling or floating point."""

from collections import Counter, deque
from fractions import Fraction
from functools import reduce
from itertools import combinations, permutations, product
from math import comb
from operator import and_, or_, xor


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def join(masks):
    return reduce(or_, masks, 0)


def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)


def variables(n):
    return [sum(1 << x for x in range(1 << n) if x >> j & 1)
            for j in range(n)]


def proper(masks, universe):
    check(len(set(masks)) == len(masks), "duplicate masks")
    for v in masks:
        check(0 < v < universe and not v & ~universe, "degenerate mask")


def essential(bad, universe):
    proper(bad, universe)
    survive = universe ^ join(bad)
    check(survive != 0, "empty feasible set")
    for i, m in enumerate(bad):
        check(m & ~join(bad[:i] + bad[i+1:]), "redundant condition")
    return survive


def rm(cols, k, unit):
    return [reduce(and_, t, unit) for j in range(k + 1)
            for t in combinations(cols, j)]


def combinations_table(cols):
    table = [0]
    for c in cols:
        table += [x ^ c for x in table]
    return table


def ranks_and_banks():
    x = variables(6)
    one = (1 << 64) - 1
    w = rm(x, 3, one)
    z = rm(x, 4, one)
    check(rank(w) == 42 and rank(z) == 57, "filtered dimensions")
    check(rank(w + [m & v for m in x for v in w]) == 57, "actual one-step span")
    check(rank(z + [x[0] & v for v in z]) > 57, "invariant test space")
    check(Fraction(57, 42) < 2, "density")

    def r(mask, space=z):
        return rank(v & mask for v in space)

    tests = [x[0] ^ x[4], x[1] ^ x[5], x[2] ^ x[4] ^ x[5], x[3]]
    proper(tests, one)
    choices = combinations_table(tests)
    check(len(set(choices)) == 16, "nontrivial combinations")
    fs = [x[0] | x[1], x[3] ^ x[4] ^ x[5], (x[1] & x[5]) | x[2]]
    proper(fs, one)
    sums = []
    # (6) averages over the full law, including the zero combination.
    for f in fs:
        initial = f & join(tests)
        total = 0
        for p, q in product(choices, repeat=2):
            v = initial & ~(p | q)
            check(42 * r(v) <= 57 * r(v, w), "rank comparison")
            total += r(v)
        check(0 < Fraction(total, 256) < Fraction(3, 4)**2 * r(f), "contraction")
        sums.append(total)
    # Three independently necessary OR-error stacks. Each P uses two
    # nonzero, different combinations. Rank is checked on a proper subspace.
    pairs = [(3, 5), (6, 9), (10, 12)]
    stacks = []
    for a, b in pairs:
        u, v = choices[a], choices[b]
        proper([u, v], one)
        p = one ^ (u | v)
        err = join(tests) & p
        check(err and p != err, "intrinsic witness")
        # A single stacked map has the same kernel as restriction to the union.
        check(rank(sum((row & p & t) << (64*i) for i, t in enumerate(tests))
                   for row in z) == r(err), "stack kernel")
        stacks.append(err)
    survivor = essential(stacks, one)
    rr = r(join(stacks))
    check(0 < rr < 57, "proper common kernel")
    for i, e in enumerate(stacks):
        others = join(stacks[:i] + stacks[i+1:])
        check(r(others) < rr, "rank-redundant stack")
        # Exhibit an actual degree-four vector vanishing off two free coordinates.
        witnesses = [v for s in combinations(x, 4)
                     for signs in product((0, one), repeat=4)
                     for v in [reduce(and_, (y ^ sign for y, sign in zip(s, signs)))]
                     if v & e and not v & others]
        check(witnesses, "missing dropped-stack witness")
    check(survivor.bit_count() >= 2, "common support")
    # Check the unequal bank covering lower bound pattern by pattern.
    injections = list(permutations(range(5), 2))
    disagreements = 0
    for bits in product((0, 1), repeat=8):
        left, right = bits[:3], bits[3:]
        if (sum(left) >= 2) == (sum(right) >= 3):
            continue
        disagreements += 1
        counts = [sum(all(left[i] != right[j] for i, j in zip(pair, inj))
                      for inj in injections) for pair in combinations(range(3), 2)]
        check(16 * max(counts) >= len(injections), "injection coverage")
    check(disagreements == 128, "unequal majority")
    # Unequal independent banks. Each law emits x0 with weight 255/256,
    # otherwise x0+x1 or x0+x2. Disagreement probability of two single
    # draws bounds their relative rank even after an arbitrary multiplier.
    rare = Fraction(1, 256)
    delta = 1 - (1-rare)**2
    limit = 8*(4*delta)**2
    check(0 < limit < 1, "vacuous majority contraction")
    proper([x[0], x[0]^x[1], x[0]^x[2]], one)
    def majority_failure(k):
        return sum(comb(k, i)*rare**i*(1-rare)**(k-i)
                   for i in range(k//2+1, k+1))

    p3, p5 = map(majority_failure, (3, 5))
    for f in fs:
        events = [f & x[1], f & x[2], f & (x[1]^x[2])]
        proper(events, one)
        observed = (p3*(1-p5)*r(events[0]) + p5*(1-p3)*r(events[1])
                    + p3*p5*r(events[2]))
        check(0 < observed < limit*r(f), "weighted unequal-bank rank")
    print("rank W=42 Z=57 sums", sums, "stack ranks", [r(m) for m in stacks],
          "common nullity", 57-rr, "unequal disagreements", disagreements)


def semantic_and_syntactic():
    x = variables(8)
    one = (1 << 256) - 1
    h, j = x[0] & x[1], x[2] & x[3]
    a, b = x[4] ^ x[6], x[5] ^ x[7]
    p, q, c = one ^ h, one ^ j, one ^ h ^ j
    parents = [a | p, b | q]
    conclusion = a | b | c
    proper([h, j, a, b, p, q, c, *parents, conclusion], one)
    check(not parents[0] & parents[1] & ~conclusion, "semantic implication")
    for i in range(2):
        check(parents[i] & ~conclusion, "unnecessary premise")
    for u, v in product((a, p), (b, q)):
        cert = a & v if u == a else (b & u if v == b else c & p)
        check(cert == u & v and cert, "binary certificate")
    for i, bit in enumerate([a, b, c]):
        rest = join([a, b, c][:i] + [a, b, c][i+1:])
        check(bit & parents[0] & parents[1] & ~rest, "unnecessary conclusion bit")
    both = parents[0] & parents[1]
    check(both and both != conclusion, "strict semantic step")
    # A semantic conjunction is available in a richer syntax.
    # Its single truth bit is outside the degree-two bit language.
    anf = [(both >> t) & 1 for t in range(256)]
    for i in range(8):
        for t in range(256):
            if (t >> i) & 1:
                anf[t] ^= anf[t ^ (1 << i)]
    check(max(t.bit_count() for t, a_t in enumerate(anf) if a_t) == 6,
          "degree of semantic conjunction")
    # Chained ORs with quadratic and affine tests. Each clause is necessary
    # on the free cube, including the links to the previous definition.
    y = x[4:7]
    raw = [(x[0] & x[1], x[2] ^ x[3]), (y[0] & x[2], x[3] ^ x[7]),
           (y[1] ^ x[1], x[0] & x[7])]
    bad = []
    for out, (u, v) in zip(y, raw):
        bad.extend([out & ~(u | v), u & ~out, v & ~out])
    valid = essential(bad, one)
    check(valid.bit_count() == 32, "not a function")
    masks = []
    for t in range(8):
        sl = reduce(and_, (v if (t >> i) & 1 else one ^ v for i, v in enumerate(y)))
        masks.append(valid & sl)
    proper(masks, one)
    # Repeat the specialization on deliberately different starting supports.
    paths = set()
    for support in [one, *x[:4], *(one ^ v for v in x[:4]), *masks]:
        cur, chosen = support, 0
        for i, (u, v) in enumerate(raw):
            witness = next((t for t in (u, v) if t & cur), 0)
            if witness:
                cur &= witness
                chosen |= 1 << i
            # Specialize by keeping copies with the correct value of this bit.
            cur &= y[i] if witness else one ^ y[i]
            check(cur, "lost chain")
        check(not cur & ~valid, "specialized clauses")
        paths.add(chosen)
    check(len(paths) == 8, "missed slice")
    print("syntax parent sizes", [m.bit_count() for m in parents],
          "semantic conjunction degree=6 chain slices", [m.bit_count() for m in masks])


def matching_growth():
    # A 7-petal 3-CNF sunflower. Every literal polarity is fixed per
    # variable. A complement change sends its ideal to a monomial ideal.
    n = 15
    one = (1 << (1 << n)) - 1
    x = variables(n)
    y = [v if i % 3 else one ^ v for i, v in enumerate(x)]
    clauses = [frozenset([0, i, i+1]) for i in range(1, n, 2)]
    bad = [reduce(and_, (y[i] for i in c)) for c in clauses]
    alive = essential(bad, one)
    cols = [v & alive for v in y]
    proper(cols, alive)
    neighborhoods = [frozenset().union(*s) for j in range(8)
                     for s in combinations(clauses, j)]
    sizes = [j for j in range(8) for _ in combinations(clauses, j)]
    check(all(2*len(a) >= 3*t for a, t in zip(neighborhoods, sizes)), "expansion")
    # Multilinear truth vectors make reduction exact on the satisfying cube.
    checked = 0
    for j in range(4):
        for t in combinations(range(n), j):
            st = frozenset(t)
            if any(c <= st for c in clauses):
                continue
            scores = [m-len(a-st) for m, a in zip(sizes, neighborhoods)]
            opt = max(scores)
            covered = st.union(*(a for score, a in zip(scores, neighborhoods)
                                 if score == opt))
            check(len(covered) <= 3*j, "deficiency closure")
            for i in set(range(n)) - covered:
                check(not any(c <= st | {i} for c in clauses), "fresh successor")
                checked += 1
    seeds = [reduce(xor, cols[i::3]) for i in range(3)]
    proper(seeds, alive)
    check(rank(seeds) == 3, "seeds")
    # Every subspace of the chosen 3-space, including mixed pivots.
    spans = set()
    for j in (1, 2, 3):
        for t in combinations(range(1, 8), j):
            if rank(t) == j:
                spans.add(tuple(sorted(combinations_table(t))))
    check(len(spans) == 15, "subspace coverage")
    lookup = combinations_table(seeds)
    levels = []
    for coeffs in sorted(spans):
        selected = []
        for c in coeffs:
            if rank(selected + [c]) > len(selected):
                selected.append(c)
        u = [lookup[c] for c in selected]
        dims = [rank(u)]
        for a in (1, 2, 3):
            words = rm(cols, a, alive)
            dims.append(rank(w & v for w in words for v in u))
            check(dims[-1]*(a+1) >= (n-3*a)*dims[-2], "shadow growth")
        levels.append(dims)
    # Use a nonlinear start for a second test. Affine seeds satisfy
    # f^2=f, which can hide the loss of a generator in a span.
    seed = (cols[1] & cols[3]) ^ (cols[5] & cols[7]) ^ (cols[9] & cols[11])
    full = rank([seed] + [seed & w for w in cols])
    for i in range(n):
        omit = rank([seed] + [seed & w for w in cols[:i]+cols[i+1:]])
        check(omit < full, "inessential operator")
    check(rank(rm(cols, 3, alive)) == sum(comb(n, i) for i in range(4))-7,
          "nontrivial input quotient")
    print("matching survivors", alive.bit_count(), "fresh moves", checked,
          "subspaces", len(spans), "full seed dimensions", max(levels))


def gf_mul(a, b):
    # Polynomial basis modulo X^4 + X + 1.
    p = 0
    while b:
        if b & 1:
            p ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 19
    return p


exp16 = [1]
for _ in range(14):
    exp16.append(gf_mul(exp16[-1], 2))
check(set(exp16) == set(range(1, 16)) and gf_mul(2, exp16[-1]) == 1,
      "primitive element")
mul16 = [[gf_mul(x, y) for y in range(16)] for x in range(16)]


def fourier_patch(q):
    # Two adjacent interior grid stars. The exterior of the pair is
    # connected, hence their two gradients are all relations on the patch.
    # First star sum u0+u1+u2+u3=1. Second -u3+u4+u5+u6=0.
    phase = [exp16[i*(15//q)] for i in range(q)]
    check(len(set(phase)) == q and reduce(xor, phase) == 0, "roots")
    shifts = [(-1, -1, -1, 0, 0)]
    shifts += [tuple(int(i == j) for i in range(5)) for j in range(5)]
    shifts.append((0, 0, 1, -1, -1))
    check(len(set(shifts)) == 7 and all(any(s) for s in shifts), "distinct shifts")
    points = list(product(range(q), repeat=5))
    index = {p: i for i, p in enumerate(points)}
    step = [[index[tuple((a+b) % q for a, b in zip(p, s))] for p in points]
            for s in shifts]
    for i, j in combinations(range(7), 2):
        check(all(step[i][step[j][v]] == step[j][step[i][v]]
                  for v in range(len(points))), "shift commutation")
    for row in step:
        for i in range(len(points)):
            j = i
            for _ in range(q):
                j = row[j]
            check(i == j, "power reduction")

    def apply(e, j, vec):
        res = {}
        vals = [phase[(k*(int(e == 0)-j)) % q] for k in range(q)]
        for v, val in vec.items():
            for c in vals:
                res[v] = res.get(v, 0) ^ mul16[val][c]
                v = step[e][v]
        return {v: c for v, c in res.items() if c}

    base = {0: 1}
    for e in range(7):
        rows = [apply(e, j, base) for j in range(q)]
        check(all(len(v) == q for v in rows), "missing bit")
        check(all(reduce(xor, [v[p] for v in rows]) == int(p == 0)
                  for p in rows[0]), "partition")
        for j, k in product(range(q), repeat=2):
            check(apply(e, j, rows[k]) == (rows[j] if k == j else {}),
                  "orthogonal bit")
    counts = Counter()
    for star, edges in enumerate(((0, 1, 2, 3), (3, 4, 5, 6))):
        for values in product(range(q), repeat=4):
            valid = ((sum(values)-1 if not star else sum(values)-2*values[0]) % q == 0)
            vec = base
            for e, j in zip(edges, values):
                vec = apply(e, j, vec)
            check(bool(vec) == valid, "star annihilation")
            if valid:
                check(len(vec) == q**3, "unexpected support")
                check(all(apply(e, j, vec) == vec for e, j in zip(edges, values)),
                      "tuple fixed by own bits")
            counts[star, valid] += 1
    check(all(counts[i, True] == q**3 and counts[i, False] == q**4-q**3
              for i in range(2)), "star count")
    # Both equations are necessary, even conditional on the common edge.
    for common in range(q):
        hist = Counter()
        for a, b, c, d, e, f in product(range(q), repeat=6):
            hist[(a+b+c+common-1) % q == 0, (d+e+f-common) % q == 0] += 1
        check(hist[True, True] == q**4 and hist[True, False] and hist[False, True],
              "redundant star")
    joint = (1, 0, 0, 0, 1, 0, q-1)
    vec = base
    for e, j in enumerate(joint):
        vec = apply(e, j, vec)
    check(len(vec) == q**5, "joint Fourier support")
    check(not apply(3, 1, vec), "inconsistent second read")
    print("GF16 q", q, "dimension", len(points), "accepted/rejected per star",
          counts[0, True], counts[0, False], "joint support", len(vec))


def mul(x, y):
    return tuple(x[i-1] for i in y)


def inv(x):
    return tuple(x.index(i)+1 for i in range(1, 6))


group = [g for g in permutations(range(1, 6))
         if sum(g[i] > g[j] for i, j in combinations(range(5), 2)) % 2 == 0]
identity = group[0]
a3 = (2, 3, 1, 4, 5)
a5 = (2, 3, 4, 5, 1)


def conjugates(g):
    return frozenset(mul(mul(h, g), inv(h)) for h in group)


def group_checks():
    check(len(group) == 60, "group order")
    classes = {conjugates(g) for g in group}
    check(sorted(map(len, classes)) == [1, 12, 12, 15, 20], "classes")
    comms = {mul(mul(x, y), mul(inv(x), inv(y))) for x, y in product(group, repeat=2)}
    check(comms == set(group), "commutator leak")
    for x, y, z in [(13254, 21354, 23145), (13425, 31245, 21435), (12453, 43152, 23451)]:
        p, q, r = [tuple(map(int, str(t))) for t in (x, y, z)]
        check(p in group and q in group and mul(mul(p, q), mul(inv(p), inv(q))) == r,
              "commutator example")
    xs, ys = conjugates(a3), conjugates(a5)
    xy = {mul(x, y) for x, y in product(xs, ys)}
    check(identity not in xy, "compatible charges")
    for x, y in product(xs, ys):
        reached = {identity}
        todo = [identity]
        while todo:
            p = todo.pop()
            for g in (x, y):
                h = mul(p, g)
                if h not in reached:
                    reached.add(h)
                    todo.append(h)
        check(len(reached) == 60, "proper subgroup")
    possible = 0
    for u, v in product(group, repeat=2):
        witnesses = [(mul(z, u) in xs, mul(inv(z), v) in ys) for z in group]
        both = (True, True) in witnesses
        check(both == (mul(u, v) in xy), "elimination equivalence")
        check((True, False) in witnesses and (False, True) in witnesses,
              "unnecessary endpoint")
        possible += int(both)
    check(0 < possible < 3600, "degenerate contraction")
    print("A5 commutators", len(comms), "generating pairs", len(xs)*len(ys),
          "feasible two-word contractions", possible)


def grid_checks():
    # Use real face coordinates. Vertex directions are north, east, south, west.
    b = 7
    width = 2*b
    vertices = list(product(range(b), range(width)))
    charges = {(3, 3): a3, (3, 10): a5}
    moves = [(-1, 0), (0, 1), (1, 0), (0, -1)]

    def face(i, j):
        return (i, j) if 0 <= i < b-1 and 0 <= j < width-1 else (-1, -1)

    def endpoints(v, w):
        i, j = v
        sides = [face(i-1, j-1), face(i-1, j), face(i, j), face(i, j-1)]
        t = moves.index((w[0]-i, w[1]-j))
        return sides[t], sides[(t+1) % 4]

    nbr = {(i, j): [(i+u, j+v) for u, v in moves
                    if 0 <= i+u < b and 0 <= j+v < width] for i, j in vertices}
    edges = [(v, w) for v in vertices for w in nbr[v] if v < w]
    faces = sorted({f for v, w in edges for f in endpoints(v, w)})
    check(len(faces) == len(edges)-len(vertices)+2, "Euler")
    check(all(endpoints(v, w) == endpoints(w, v)[::-1] for v, w in edges), "orientation")

    def root_tree(root):
        order = [root]
        parent = {root: None}
        for v in order:
            for w in nbr[v]:
                if w not in parent:
                    parent[w] = v
                    order.append(w)
        check(len(order) == len(vertices), "connected")
        return order, parent

    def star(label, v):
        return reduce(mul, [label[v, w] for w in nbr[v]], identity)

    def puncture(root):
        order, parent = root_tree(root)
        label = {(v, w): identity for v in vertices for w in nbr[v]}
        for v in order[:0:-1]:
            w = parent[v]
            cut = nbr[v].index(w)
            before = reduce(mul, (label[v, u] for u in nbr[v][:cut]), identity)
            after = reduce(mul, (label[v, u] for u in nbr[v][cut+1:]), identity)
            z = mul(mul(inv(before), charges.get(v, identity)), inv(after))
            label[v, w], label[w, v] = z, inv(z)
        return label

    allowed = {v: conjugates(charges.get(v, identity)) for v in vertices}
    for root in vertices:
        label = puncture(root)
        failed = [v for v in vertices if star(label, v) not in allowed[v]]
        check(failed == [root], "each star must matter")
    root = (0, 6)
    order, parent = root_tree(root)
    words = {v: [(v, w) for w in nbr[v]] for v in vertices}
    for v in order[:0:-1]:
        w = parent[v]
        l, r = words.pop(v), words[w]
        i, j = l.index((v, w)), r.index((w, v))
        words[w] = l[i+1:] + l[:i] + r[j+1:] + r[:j]
    word = words[root]
    initial = len(word)
    while word:
        i = next((j for j in range(len(word)-1) if word[j] == word[j+1][::-1]), None)
        check(i is not None, "interleaving")
        del word[i:i+2]
    check(initial == 2*(len(faces)-1), "loop count")

    # Compare the restrictions of punctured assignments to a split grid
    # using a solved gauge, independently of the puncture construction.
    def action(labels, h):
        out = {}
        for v in vertices:
            for w in nbr[v]:
                l, r = endpoints(v, w)
                out[v, w] = mul(mul(inv(h[l]), labels[v, w]), h[r])
        return out

    def gauge_equivalent(left, right, queried):
        dual = {}
        for v, w in queried:
            for p, q in ((v, w), (w, v)):
                l, r = endpoints(p, q)
                dual.setdefault(l, []).append((r, left[p, q], right[p, q]))
        pending = set(dual)
        while pending:
            initial_face = min(pending)
            for g in group:
                values = {initial_face: g}
                todo = deque([initial_face])
                good = True
                while todo and good:
                    f = todo.popleft()
                    for t, a, d in dual[f]:
                        target = mul(mul(inv(a), values[f]), d)
                        if t in values:
                            if target != values[t]:
                                good = False
                                break
                        else:
                            values[t] = target
                            todo.append(t)
                if good:
                    pending.difference_update(values)
                    break
            else:
                return False
        return True

    base = puncture(root)
    # A separate puncture in each half, directing its charge along a single path.
    split = {e: identity for e in base}
    for (i, j), g in charges.items():
        for t in range(i, 0, -1):
            v, w = (t, j), (t-1, j)
            split[v, w], split[w, v] = g, inv(g)
    check({v for v in vertices if star(split, v) not in allowed[v]} == {(0, 3), (0, 10)},
          "two separated exceptions")
    # No accidental union between the two different local defect regions.
    centers = list(charges)
    masks = []
    for vs in ([centers[0]], [centers[1]], centers, [*centers, (3, 4), (4, 10)],
               [(0, 0), (0, 1), (6, 13)], [(2, 2), (2, 3), (3, 2), (3, 3)]):
        masks.append(frozenset(e for e in edges if set(e).intersection(vs)))
    check(len(set(masks)) == 6 and all(0 < len(m) < len(edges) for m in masks),
          "edge masks")
    trials = 0
    for k in range(1, 10):
        h = {f: group[(i*i + (3*k+1)*i + k) % 60] for i, f in enumerate(faces)}
        target = action(base, h)
        check(all(target[w, v] == inv(target[v, w]) for v, w in edges), "face reversal")
        check([v for v in vertices if star(target, v) not in allowed[v]] == [root],
              "gauge covariance")
        for mask in masks:
            check(gauge_equivalent(split, target, mask), "local gauge support")
            trials += 1
    check(not gauge_equivalent(split, base, set(edges)), "illicit global gluing")
    for v in centers:
        mask = frozenset(e for e in edges if v in e)
        corrupt = dict(base)
        w = nbr[v][0]
        corrupt[v, w] = mul(inv(star(base, v)), base[v, w])
        corrupt[w, v] = inv(corrupt[v, w])
        check(not gauge_equivalent(split, corrupt, mask), "undetected bad holonomy")
        for e in mask:
            check(gauge_equivalent(split, corrupt, mask-{e}), "redundant cycle edge")
    print("grid vertices", len(vertices), "erased pairs", initial//2,
          "punctures", len(vertices), "local gauge comparisons", trials,
          "global orbit distinct")


def pigeonhole():
    # Universal partial-matching vectors up to four selections.
    m, n = 8, 7
    holes = range(n)
    birds = range(m)
    levels = [[tuple(zip(s, t)) for s in combinations(birds, k)
               for t in permutations(holes, k)] for k in range(5)]
    index = {w: i for i, w in enumerate(sum(levels, []))}
    pivots = {}

    def normal(v):
        result = 0
        while v:
            i = v.bit_length()-1
            if i in pivots:
                v ^= pivots[i]
            else:
                result |= 1 << i
                v ^= 1 << i
        return result

    def add(v):
        while v:
            i = v.bit_length()-1
            if i in pivots:
                v ^= pivots[i]
            else:
                pivots[i] = v
                return True
        return False

    def append_word(w, cell):
        if cell in w:
            return w
        if any(u == cell[0] or h == cell[1] for u, h in w):
            return None
        return tuple(sorted((*w, cell)))

    def wordbit(w):
        return 0 if w is None else 1 << index[w]

    cuts = []
    for level in levels[:4]:
        for w in level:
            for u in birds:
                if not any(i == u for i, _ in w):
                    add(wordbit(w) ^ reduce(xor, (wordbit(append_word(w, (u, h)))
                                                 for h in holes)))
        cuts.append(len(pivots))
    top = sum(map(len, levels[:4]))
    # No degree <=3 relations newly produced by closing through 4.
    # Thus multiplication by one cell descends at all levels through 3:
    # every earlier generator multiplies to a (possibly zero) row relation.
    check(sum(i < top for i in pivots) == cuts[2] and normal(1) == 1,
          "filtered multiplication / zero start")
    masks = {w: normal(wordbit(w)) for level in levels[:3] for w in level}
    check(len(set(masks.values())) == len(masks) and all(masks.values()),
          "degenerate matching images")
    two = [masks[w] for w in levels[2]]
    growth = rank(two)
    check(growth == len(masks)-cuts[1], "two-step filtration")
    # In each of the two rank counts every matching contributes a private
    # direction, so deleting it loses exactly one rank.
    for axis, size, other in ((0, m, n), (1, n, m)):
        for pair in combinations(range(size), 2):
            parts = [masks[w] for w in levels[2]
                     if tuple(sorted(t[axis] for t in w)) == pair]
            check(rank(parts) == len(parts) == other*(other-1),
                  "dependent projection or dispensable matching")
            if axis == 0:
                check(reduce(xor, parts) == 1, "joint row partition")
    check(1 < Fraction(comb(m, 2), comb(n, 2)) <= growth, "pigeon rank ratio")
    # Removing any one row, or any one forbidden collision, has an actual
    # witness with just that requirement false.
    def defects(selected):
        missing = {i for i in birds if all(u != i for u, _ in selected)}
        clashes = {(i, j, h) for (i, h), (j, k) in combinations(sorted(selected), 2)
                   if h == k and i != j}
        return missing, clashes

    for i in birds:
        check(defects(list(zip((j for j in birds if j != i), holes))) == ({i}, set()),
              "unnecessary pigeon")
    for i, j in combinations(birds, 2):
        for h in holes:
            selected = [(i, h), (j, h)]
            selected.extend(zip((u for u in birds if u not in (i, j)),
                                (v for v in holes if v != h)))
            check(defects(selected) == (set(), {(i, j, h)}), "unnecessary collision")
    print("matching PHP 8 into 7 ranks", cuts, "two-step dimension", growth,
          "minimum ratio", Fraction(comb(m, 2), comb(n, 2)))


def affine_obstruction():
    check(2**39 * 29**285 < 32**285, "tail exponent")
    total = 0
    for q in (3, 5):
        vals = range(q)
        choices = list(combinations(vals, (q+1)//2))
        # Planes z = ax+by+c. Include parallel coordinates (one coefficient
        # zero), all genuine planes with full pair projections and all offsets.
        for a, b, c in product(vals, repeat=3):
            if not a and not b:
                continue
            for xs, ys in product(choices, repeat=2):
                got = {(a*x+b*y+c) % q for x in xs for y in ys}
                check(all(got.intersection(zs) for zs in choices), "lost majorities")
                total += len(choices)
    # Within one class three majorities really can be incompatible.
    bits = [1, 2, 4]
    proper(bits, 7)
    check(join(bits) == 7 and all(2*v.bit_count() < 3 for v in bits),
          "linked exception")
    check(all(join(bits[:i] + bits[i+1:]) != 7 for i in range(3)), "redundant cover")
    print("affine majority tests", total, "linked exception", bits)


def terminal_masks(q):
    side = 9
    edges = [((i, j), (i+u, j+v)) for i, j in product(range(side), repeat=2)
             for u, v in ((0, 1), (1, 0)) if i+u < side and j+v < side]
    edits = [((2, 3), (2, 4)), ((3, 6), (4, 6)), ((7, 0), (7, 1))]
    values = {e: (k*k + k + 1) % q for k, e in enumerate(edges)}
    pot = {(i, j): (i*j+i+2*j) % q for i, j in product(range(side), repeat=2)}
    altered = {e: (c+pot[e[0]]-pot[e[1]]) % q for e, c in values.items()}

    def path(i, j, labels):
        ans = 0
        for k in range(min(i, j), max(i, j)):
            ans += labels[((i, k), (i, k+1))] + labels[((k, j), (k+1, j))]
        return (ans if i <= j else -ans) % q

    pairs = list(product(range(side), repeat=2))
    diff = {(i, j): (path(i, j, altered)-path(i, j, values)) % q for i, j in pairs}
    diag = [pot[i, i] for i in range(side)]
    check(len(set(diag)) > 1, "constant terminal potential")
    check(all(diff[i, j] == (diag[i]-diag[j]) % q for i, j in pairs),
          "terminal covariance")
    # Full ordered tensor transformation, with repetitions of endpoints.
    for indices in product(range(side), repeat=q):
        check((sum(diff[i, indices[-1]] for i in indices[:-1])
               - sum(diag[i] for i in indices)) % q == 0, "tensor covariance")
    changed = []
    for e in edits:
        test = dict(values)
        test[e] = (test[e]+1) % q
        changed.append(sum(1 << k for k, (i, j) in enumerate(pairs)
                           if path(i, j, test) != path(i, j, values)))
    essential(changed, (1 << len(pairs))-1)
    for i, mask in zip((2, 6, 7), changed):
        check(all(i in pair for k, pair in enumerate(pairs) if (mask >> k) & 1),
              "entry outside terminal mask")
    print("terminal q", q, "edited path counts", [v.bit_count() for v in changed])


def main():
    ranks_and_banks()
    semantic_and_syntactic()
    matching_growth()
    group_checks()
    fourier_patch(3)
    fourier_patch(5)
    grid_checks()
    affine_obstruction()
    terminal_masks(3)
    terminal_masks(5)
    pigeonhole()
    print("Seam 46Q exact checks passed")


if __name__ == "__main__":
    main()
