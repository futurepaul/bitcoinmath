"""Exact finite checks for Seam 39H. No optimizer-dependent assertions."""

from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, isqrt


def check(ok, *details):
    if not ok:
        raise AssertionError(details)


def bits(n):
    return product(range(2), repeat=n)


def gate(op, x, y):
    if op == "&":
        return x & y
    check(op == "|")
    return x | y


# Ordinary integers are original occurrence indices. Hole references point
# backwards in the postorder list. Each local context gets one Boolean input.
def value(t, leaves, outputs=(), full=1):
    if isinstance(t, int):
        return leaves[t]
    if t[0] == "hole":
        return outputs[t[1]]
    if t[0] == "local":
        v = full if t[1] else 0
        for op, sibling in reversed(t[2]):
            v = gate(op, v, value(sibling, leaves, outputs, full))
        return v
    op, left, right = t
    return gate(op, value(left, leaves, outputs, full),
                value(right, leaves, outputs, full))


def atoms(t):
    if isinstance(t, int) or t[0] in ("hole", "local"):
        yield t
    else:
        yield from atoms(t[1])
        yield from atoms(t[2])


@lru_cache(None)
def trees(start, count):
    if count == 1:
        return (start,)
    return tuple((op, left, right)
                 for size in range(1, count)
                 for left in trees(start, size)
                 for right in trees(start + size, count - size)
                 for op in ("&", "|"))


def partition(tree, supports, b):
    """None marks a global exception, an empty tuple a free address."""
    check(all(len(u or ()) <= b for u in supports))
    pieces = []

    def visit(t, root=False):
        if isinstance(t, int):
            body, mass = t, len(supports[t] or ())
        else:
            left, x = visit(t[1])
            right, y = visit(t[2])
            body, mass = (t[0], left, right), x + y
        if mass >= b or root:
            check(mass <= 2 * b)
            pieces.append(body)
            return ("hole", len(pieces) - 1), 0
        return body, mass

    visit(tree, True)
    return pieces


def trim(t, exceptions):
    """Return a formula on original ports and local truth values."""
    def port(i):
        return i in exceptions or (isinstance(i, tuple) and i[0] == "hole")

    def active(u):
        return any(port(i) for i in atoms(u))

    if not active(t):
        return ("local", 0, (("|", t),))
    chain = []
    while not isinstance(t, int) and t[0] != "hole":
        op, x, y = t
        if not active(x):
            x, y = y, x
        if active(y):
            t = (op, trim(x, exceptions), trim(y, exceptions))
            break
        chain.append((op, y))
        t = x
    if not chain:
        return t
    return ("|", ("local", 0, tuple(chain)),
            ("&", t, ("local", 1, tuple(chain))))


def trace(pieces, leaves, full=1):
    out = []
    for t in pieces:
        out.append(value(t, leaves, out, full))
    return tuple(out)


def locations(pieces, supports):
    where = {}
    for j, t in enumerate(pieces):
        for i in atoms(t):
            if isinstance(i, int):
                for v in supports[i] or ():
                    where.setdefault(v, set()).add(j)
    return where


def color_mass(where, edge):
    x, y = (where.get(v, set()) for v in edge)
    return F(0) if x & y else F(1, 1 << (len(x) + len(y)))


def kept(where, edge, colors):
    return all(colors[p] == shore for shore, v in enumerate(edge)
               for p in where.get(v, ()))


def check_trees():
    tested = 0
    kinds = ((), (0,), (1,), None)
    for s in range(1, 5):
        full = (1 << (1 << s)) - 1
        cols = [sum(((row >> i) & 1) << row for row in range(1 << s))
                for i in range(s)]
        for tree in trees(0, s):
            target = value(tree, cols, full=full)
            for supports in product(kinds, repeat=s):
                exceptions = {j for j, u in enumerate(supports) if u is None}
                m = sum(len(u or ()) for u in supports)
                for b in (1, 2):
                    pieces = partition(tree, supports, b)
                    k = len(pieces)
                    check((k - 1) * b <= m)
                    all_atoms = [i for t in pieces for i in atoms(t)]
                    check(sorted(i for i in all_atoms if isinstance(i, int))
                          == list(range(s)))
                    check(sorted(i[1] for i in all_atoms if isinstance(i, tuple))
                          == list(range(k - 1)))
                    reduced = [trim(t, exceptions) for t in pieces]
                    count = 0
                    for j, (before, after) in enumerate(zip(pieces, reduced)):
                        ports = [i for i in atoms(before)
                                 if i in exceptions or isinstance(i, tuple)]
                        seen = [i for i in atoms(after)
                                if isinstance(i, int) or i[0] == "hole"]
                        check(Counter(ports) == Counter(seen))
                        count += sum(1 for i in atoms(after)
                                     if isinstance(i, tuple) and i[0] == "local")
                        # Check all hole inputs too, not just actual child values.
                        for holes in bits(j):
                            vals = [full * z for z in holes]
                            check(value(before, cols, vals, full)
                                  == value(after, cols, vals, full))
                    check(count <= 5 * k + 4 * len(exceptions))
                    check(trace(reduced, cols, full)[-1] == target)
                    loc = locations(pieces, supports)
                    check(sum(map(len, loc.values())) <= m)
                    measured = F(sum(kept(loc, (0, 1), c) for c in bits(k)), 1 << k)
                    check(measured == color_mass(loc, (0, 1)))
                    tested += 1
    # One multi-position occurrence touches both shores, an exception touches neither list.
    check(color_mass(locations(partition(0, [(0, 1)], 2), [(0, 1)]), (0, 1)) == 0)
    print("tree cuts, ports, injections and colors:", tested)


def combine(op, parts):
    if len(parts) == 1:
        return parts[0]
    mid = len(parts) // 2
    return (op, combine(op, parts[:mid]), combine(op, parts[mid:]))


def matching_tree(perms, common=0):
    n = len(perms[0])
    labels = []

    def leaf(x):
        labels.append(x)
        return len(labels) - 1

    def term(i, j):
        return ("&", leaf(i), leaf(n + j))

    body = []
    for a, perm in enumerate(perms):
        check(all(perm[j] == j for j in range(common)))
        tests = [term(i, perm[i]) for i in range(common, n)]
        body.append(("&", leaf(("address", a)), combine("|", tests)))
    tree = combine("|", body + [term(j, j) for j in range(common)])
    return tree, labels


def inputs(labels, a, data):
    return [data[x] if isinstance(x, int) else int(a == x[1]) for x in labels]


def edges(perm):
    return [(i, len(perm) + j) for i, j in enumerate(perm)]


def check_matchings():
    n = 3
    perms = [tuple((i + a) % n for i in range(n)) for a in range(n)]
    tree, labels = matching_tree(perms)
    supports = [(x,) if isinstance(x, int) else () for x in labels]
    m = sum(map(len, supports))
    check(m == 2 * n * len(perms))
    for a, perm in enumerate(perms):
        check(Counter(v for e in edges(perm) for v in e) == Counter(range(2 * n)))
        for data in bits(2 * n):
            check(value(tree, inputs(labels, a, data))
                  == int(any(data[x] & data[y] for x, y in edges(perm))))
    tested = 0
    # At thresholds above one the bottom AND gates keep mates together.
    # Test the bottom scale separately with all colors on a smaller tree.
    for b in (1, 2, 3, 5, 9):
        pieces = partition(tree, supports, b)
        k = len(pieces)
        loc = locations(pieces, supports)
        # At b=1 the zero-cost root joins 18 components. Enumerate only
        # the incident colors for probability checks at that scale.
        for a, perm in enumerate(perms):
            for e in edges(perm):
                active = sorted(loc[e[0]] | loc[e[1]])
                numer = sum(kept(loc, e, dict(zip(active, c))) for c in bits(len(active)))
                check(F(numer, 1 << len(active)) == color_mass(loc, e))
            if k <= 11:
                for c in bits(k):
                    live = [e for e in edges(perm) if kept(loc, e, c)]
                    check(len(live) <= k)
                    transcripts = set()
                    for s in bits(len(live)):
                        data = [0] * (2 * n)
                        for i, (x, y) in enumerate(live):
                            data[x], data[y] = s[i], 1 - s[i]
                        t = trace(pieces, inputs(labels, a, data))
                        check(t[-1] == 0)
                        transcripts.add(t)
                    check(len(transcripts) == 1 << len(live))
                    tested += 1
        law = [F(1, 2), F(1, 3), F(1, 6)]
        def score(weights):
            return sum(w * sum(color_mass(loc, e) for e in edges(perms[a]))
                       for a, w in weights)
        check(score(enumerate(law)) ==
              score((a, w / 7) for a, w in enumerate(law) for _ in range(7)))
    # All colors on a nontrivial shared tree where every pair is far.
    small = [(0, 1), (1, 0)]
    tr, lab = matching_tree(small)
    supp = [(x,) if isinstance(x, int) else () for x in lab]
    pcs = partition(tr, supp, 1)
    loc = locations(pcs, supp)
    check(len(pcs) == 9)
    sizes = Counter()
    for c in bits(len(pcs)):
        for a, pi in enumerate(small):
            live = [e for e in edges(pi) if kept(loc, e, c)]
            sizes[len(live)] += 1
            views = set()
            for s in bits(len(live)):
                vals = [0] * 4
                for bit, (x, y) in zip(s, live):
                    vals[x], vals[y] = bit, 1 - bit
                view = trace(pcs, inputs(lab, a, vals))
                check(view[-1] == 0)
                views.add(view)
            check(len(views) == 1 << len(live))
            tested += 1
    check(sizes == Counter({0: 900, 1: 120, 2: 4}))
    # Shared tail, and identical addresses. The common tail occurs once.
    for prefix in (0, 2, 4):
        family = [tuple(range(prefix)) + tuple(prefix + (i + a) % 2 for i in range(2))
                  for a in range(2)]
        tr, lab = matching_tree(family, prefix)
        check(sum(isinstance(i, int) for i in lab) == 2 * prefix + 8)
        for a, pi in enumerate(family):
            for data in bits(2 * len(pi)):
                check(value(tr, inputs(lab, a, data))
                      == int(any(data[x] & data[y] for x, y in edges(pi))))
    check(2 * n * F(1, 2) == n)
    print("addressed matching, replication and shared-tail tests:", tested)



def majority(j, p):
    return sum(comb(2 * j + 1, i) * p**i * (1 - p)**(2 * j + 1 - i)
               for i in range(j + 1, 2 * j + 2))


def weighted_tests():
    check(2 * 255**256 < 256**256)
    check(F(9, 4097) < F(1, 256))
    grid = list(product(range(2), repeat=2))
    matrix = []
    for x, s in grid:
        row = []
        for y, t in grid:
            rhs = [(u & y) ^ v ^ t for u, v in grid]
            lhs = [int(pattern == (x, s)) for pattern in grid]
            g = (x & y) ^ s ^ t
            check(any(i & j for i, j in zip(lhs, rhs)) == g)
            row.append(1 - 2 * g)
        matrix.append(row)
    check(all(sum(row) == 0 for row in matrix))
    check(all(sum(col) == 0 for col in zip(*matrix)))
    gram = [[sum(a * b for a, b in zip(x, y)) for y in matrix] for x in matrix]
    check(gram[0][0] == 4)
    for i, j in product(range(4), repeat=2):
        check(sum(gram[i][k] * gram[k][j] for k in range(4)) == 8 * gram[i][j])
    check(F(8, 4 * 4) == F(1, 2))
    # Verify the conditional affine polynomials, including signs and weights.
    for w in (1, 2, 3, 4):
        for mask in range(1 << w):
            values = []
            for parity in (0, 1):
                good = [x for x in range(1 << w) if x.bit_count() % 2 == parity]
                values.append(F(sum((x & mask) == mask for x in good), len(good)))
            check(abs(values[0]) + abs(values[1] - values[0]) <= 1)
            if mask == (1 << w) - 1:
                check(values[w % 2] == F(1, 1 << (w - 1)) and values[1 - w % 2] == 0)
            else:
                check(values == [F(1, 1 << mask.bit_count())] * 2)
    # Truncate the actual product of three majority-difference series.
    weights = (1, 2, 3)
    cutoff = sum(weights)
    for z in bits(3):
        series = {0: F(1)}
        for w, bit in zip(weights, z):
            x = F(1, 1 << (8 * w))
            if bit:
                x = 1 - x
            last = 0
            nxt = Counter()
            for j in range(cutoff // w + 1):
                m = majority(j, x)
                delta = m - last
                check(abs(delta) <= F(1, 1 << (6 * w * j)))
                for cost, prob in series.items():
                    if cost + w * j <= cutoff:
                        nxt[cost + w * j] += prob * delta
                last = m
            series = nxt
        check(abs(sum(series.values()) - int(all(z))) <= F(1, 1 << (4 * cutoff)))
    check(2**3 * 6**3 * 2**3 <= 2**14)
    print("balanced gadget, conditional parity and heterogeneous tails: passed")


def transcript(x, y, mode):
    # Deterministic alternating exchanges, including non-solutions so the
    # score can be fractional. Each answer is a function of the transcript.
    first = (x & 3).bit_count() % 2
    reply = (y >> (2 if first else 0)) & 1
    third = ((x >> (1 + reply)) & 1) ^ first
    if mode == 0:
        return (first, reply, third, third & reply)
    if mode == 1:
        return (first, reply, third, int(bool(y & (1 << third))) ^ first)
    if mode == 2:
        return (x, int(bool(x & y)))
    return (int(bool(x)), int(bool(x) and bool(y)))


def product_likelihood(rows, n):
    """2^(number of rows times sum_i I(bit_i; transcript)), exactly."""
    totals = Counter(rows.values())
    out = F(1)
    for i in range(n):
        joint = Counter(((word >> i) & 1, t) for word, t in rows.items())
        for (_, t), count in joint.items():
            out *= F(2 * count, totals[t]) ** count
    return out


def info_tests():
    n = 3
    samples = 0
    for mode, cost in enumerate((4, 4, n + 1, 2)):
        for owners in range(1 << n):
            rows = {u: transcript(u & owners, u & ~owners, mode)
                    for u in range(1 << n)}
            check(product_likelihood(rows, n) <= 1 << (cost * (1 << n)))
        for selected in range(n):
            rest = [i for i in range(n) if i != selected]
            gap = F(0)
            for owners in bits(n - 1):
                laws = {}
                for a, b in bits(2):
                    hist = Counter()
                    for word in bits(n - 1):
                        x, y = a << selected, b << selected
                        for pos, side, u in zip(rest, owners, word):
                            if side:
                                y |= u << pos
                            else:
                                x |= u << pos
                        hist[transcript(x, y, mode)] += 1
                    laws[a, b] = hist
                p, q, r, s = (laws[e] for e in ((0, 0), (1, 0), (0, 1), (1, 1)))
                space = set(p) | set(q) | set(r) | set(s)
                for t in space:
                    check(p[t] * s[t] == q[t] * r[t])
                denom = 1 << (n - 1)
                # Exact lower bound on h^2 from integer upper bounds on roots.
                scale = 1 << 20
                def lower(a, b):
                    upper = sum(1 + isqrt(a[t] * b[t] * scale**2 - 1)
                                for t in space if a[t] * b[t])
                    return 1 - F(upper, scale * denom)
                tv = F(sum(abs(s[t] - r[t]) for t in space), 2 * denom)
                delta = F(sum((s[t] - r[t]) * t[-1] for t in space), denom)
                check(delta**2 <= tv**2 <= 10 * (lower(p, q) + lower(p, r)))
                gap += delta / (1 << (n - 1))
                samples += 1
            if mode == 2:
                check(gap == 1)
    print("one-hit law, cut-and-paste and information products:", samples)


def greedy(n, d):
    """Main edges only in adj. Padding is never inserted there."""
    adj = [set() for _ in range(2 * n)]
    out = []
    for _ in range(d):
        free = set(range(n, 2 * n))
        missing = []
        pi = {}
        for u in range(n):
            seen = {u}
            queue = deque([(u, 0)])
            while queue:
                v, distance = queue.popleft()
                if distance == 2 * d + 2:
                    continue
                for w in adj[v] - seen:
                    seen.add(w)
                    queue.append((w, distance + 1))
            if free <= seen:
                missing.append(u)
                continue
            w = min(free - seen)
            adj[u].add(w)
            adj[w].add(u)
            free.remove(w)
            pi[u] = w - n
        pi.update(zip(missing, (w - n for w in sorted(free))))
        check(sorted(pi.values()) == list(range(n)))
        out.append((tuple(pi[u] for u in range(n)), set(missing)))
    return adj, out


def girth_check(adj, d):
    for u, neighbors in enumerate(adj):
        check(len(neighbors) <= d)
        for v in neighbors:
            check(u in adj[v])
            if v < u:
                continue
            seen = {u}
            frontier = {u}
            for _ in range(2 * d + 2):
                frontier = {y for x in frontier for y in adj[x] if (x, y) != (u, v)} - seen
                check(v not in frontier)
                seen |= frontier


def phi_check(total, m, a):
    """Compare to a*2^(-m/a) without evaluating a fractional power."""
    if a <= 0:
        return
    e = F(m) / a
    check((total / a)**e.denominator * (1 << e.numerator) >= 1)


def graph_tests():
    # These graph checks deliberately include sizes below the asymptotic
    # hypotheses. In this regime the test counts the actual padding.
    selected = []
    sublists = 0
    for n, d in ((6, 3), (67, 2), (160, 3), (503, 4)):
        adj, family = greedy(n, d)
        girth_check(adj, d)
        main = {(i, n + y) for perm, pad in family
                for i, y in enumerate(perm) if i not in pad}
        check(len(main) == sum(n - len(pad) for _, pad in family))
        selected.append(len(main))
        if n == 6:
            for s in range(1, 2 * n + 1):
                for group in combinations(range(2 * n), s):
                    local = [sum(i in group and n + j in group
                                 for i, j in enumerate(pi) if i not in pad)
                             for pi, pad in family]
                    for mask in range(1, 1 << d):
                        sub = [local[i] for i in range(d) if mask & (1 << i)]
                        check(F(sum(sub), len(sub)) <= F(2 * s, len(sub)))
                        sublists += 1
                    # Nonuniform law with largest weight 1/2.
                    check(sum(F(z, den) for z, den in zip(local, (2, 3, 6))) <= s)
    # Incidence mass with nonuniform scores, repeated vertices and partial
    # coverage. Use exact rational powers for the Jensen comparison.
    n = 4
    patterns = [(0, 1), (1, 2), (0, 3), (3, 7), (4, 5), (5, 6), (6, 7)]
    loc = {v: {i for i, pair in enumerate(patterns) if v in pair} for v in range(2*n)}
    m = sum(map(len, loc.values()))
    score = near = retained = F(0)
    for a in range(n):
        for u in range(n):
            e = (u, n + (u + a) % n)
            w = F(1 + (a + u) % 2, 2 * n)
            score += w
            p = color_mass(loc, e)
            measured = F(sum(kept(loc, e, c) for c in bits(len(patterns))),
                         1 << len(patterns))
            check(measured == p)
            near += w * (p == 0)
            retained += w * p
    check(0 < near <= F(m, 2 * n) < score)
    phi_check(retained, m, score - near)
    phi_check(retained, m, score - F(m, 2 * n))
    # Finite parameter points where the common cut excludes a multiple of
    # the single-slice price by (4), including integral rounding.
    for d in (32, 64, 128):
        n = (2*d)**(4*d + 4)
        check((2*d)**(2*d + 2) == isqrt(n))
        b = 1 << d
        m = n * d // 8
        a = n - isqrt(n) - 2 * m // d
        check(a >= n // 2 and m > 2 * n)
        check(a > (1 + F(m, b)) * (1 << ((m + a - 1) // a)))
        check(1 + 3 * (b - 1) > 2 * b)
    print("greedy main sizes:", selected, "sublist tests:", sublists, "far score:", retained)



def cyclic_test():
    p = 101
    check(all(p % k for k in range(2, isqrt(p) + 1)))
    check(len({pow(2, i, p) for i in range(p - 1)}) == p - 1)
    code_bits = (4 * p**4 + 1)**2
    check(2 * (p * code_bits + 1) < 1 << p)
    check(((1 << (p - 1)) - 1) % p == 0)
    # Shifts are only an incidence design. All colors use the same shifts.
    occ = Counter((i, p + (i + a) % p) for i in range(p) for a in range(p))
    check(len(occ) == p * p and set(occ.values()) == {1})
    loc = {v: {v % 7, (v // 7) % 7} for v in range(2 * p)}
    predicted = sum(color_mass(loc, e) for e in occ)
    count = 0
    for c in bits(7):
        left = [i for i in range(p) if all(c[h] == 0 for h in loc[i])]
        right = [i for i in range(p, 2*p) if all(c[h] == 1 for h in loc[i])]
        count += len(left) * len(right)
    check(F(count, 128) == predicted > 0)
    for j in range(7):
        x = sum(j in loc[i] for i in range(p))
        y = sum(j in loc[i] for i in range(p, 2*p))
        check(4 * x * y <= (x + y)**2)
    print("101-cycle obstruction arithmetic and common-color mass:", predicted)


def twisted():
    def swap(word):
        return (word >> 1) | ((word & 1) << 1)
    mixed = 0
    for x, z, t in product(range(4), repeat=3):
        y, w = x & t, z & (3 ^ t)
        for transform in (int, swap):
            m, r, p = transform(x) ^ y, y ^ transform(z), transform(x) ^ w
            o, b = m ^ p, m ^ r
            result = o, transform(b) ^ o
            check(result == (y ^ w, (z & t) ^ (x & (3 ^ t))))
            mixed += int(m != (x ^ y))
    check(mixed > 0)
    sources = dict(a="x", b="z", s="t", u="t", y="as", w="bu", m="ay",
                   r="yb", p="aw", O="mp", B="mr", k="O", N="Bk")
    check(sum(map(len, sources.values())) == 21)
    def payment(twist, early):
        wiring = {"am", "ap", "br", "BN"} if twist else set()
        flips = "absumprk"
        windows = {v: (1, 0) for v in "absu"}
        windows.update(y=(1, 1), w=(1, 1), m=(2, 1), r=(2, 1), p=(2, 1),
                       O=(2, 2), B=(2, 2) if early else (3, 2), k=(3, 2), N=(3, 3))
        payments = storage = 0
        for v, parents in sources.items():
            for u in parents:
                shift = (u in flips) ^ (v in flips) ^ (u + v in wiring)
                for i in (0, 1):
                    j = i ^ shift
                    lag = windows[v][j] - windows.get(u, (0, 0))[i]
                    check(lag > 0 or (lag == 0 and i < j))
                    storage += lag
                    payments += int(lag > 0)
        return payments, storage
    check(payment(False, True) == (25, 25))
    check(payment(True, False) == (21, 26))
    check(payment(True, True) == (22, 25))
    print("twisted lanes: 64 tuples, charged deliveries 25/21, storage 25/25")


def shells():
    # Systematic [7,4,3] binary code. Every unerased subset below the
    # distance threshold decodes; multiple shells use the same shares.
    def code(x):
        return x | sum(((x & mask).bit_count() % 2) << (4 + i)
                       for i, mask in enumerate((11, 13, 14)))
    check(min(code(x).bit_count() for x in range(1, 16)) == 3)
    masks = [127 ^ x for x in range(128) if x.bit_count() <= 2]
    decoders = [{code(x) & mask: x for x in range(16)} for mask in masks]
    check(all(len(d) == 16 for d in decoders))
    base = Counter(code(k) for k in range(16))
    for x in range(16):
        check(Counter(code(x ^ k) for k in range(16)) == base)
        joint = Counter((code(k), code(x ^ k)) for k in range(16))
        check(sum(joint.values()) == len(joint) == 16)
        for u, v in joint:
            for i, j in product(range(len(masks)), repeat=2):
                check(decoders[i][u & masks[i]] ^ decoders[j][v & masks[j]] == x)
    print("masked code: joint decoding for", len(masks)**2 * 256, "cut pairs")


def lift_tests():
    # Address and data are both lifted. Enumerate every survivor choice
    # and every assignment of all fixed bits for a two-matching function.
    perms = [(0, 1), (1, 0)]
    tree, labels = matching_tree(perms)
    width = 5
    for pattern in bits(width):
        want = value(tree, inputs(labels, pattern[0], pattern[1:]))
        law = Counter()
        for live in bits(width):
            for fixed in bits(width):
                words = tuple((bit ^ c) << i | c << (1 - i)
                              for bit, c, i in zip(pattern, fixed, live))
                parities = tuple(x.bit_count() % 2 for x in words)
                check(parities == pattern)
                check(value(tree, inputs(labels, parities[0], parities[1:])) == want)
                law[words] += 1
        check(len(law) == 1 << width and set(law.values()) == {1 << width})
    # Every joint survival probability is bounded by 2^(-|U|).
    survivors = [sum(1 << (2*i + j) for i, j in enumerate(live))
                 for live in bits(width)]
    for mask in range(1 << (2 * width)):
        good = sum((s & mask) == mask for s in survivors)
        check(good * (1 << mask.bit_count()) <= len(survivors))
    # Exact Fourier level identity on all 3-bit truth tables under fair
    # fixed coordinates. Compare scaled integer Parseval sums.
    def walsh(mask, row):
        return 1 - 2 * ((mask & row).bit_count() % 2)
    for table in range(256):
        sign = [1 - 2 * ((table >> row) & 1) for row in range(8)]
        hat = [sum(sign[x] * walsh(m, x) for x in range(8)) for m in range(8)]
        for live in range(8):
            lhs, rhs = [0]*4, [0]*4
            for m in range(8):
                rhs[(m & live).bit_count()] += hat[m]**2
            for c in range(8):
                if c & live:
                    continue
                for m in range(8):
                    if m & ~live:
                        continue
                    coeff = sum(sign[x | c] * walsh(m, x)
                                for x in range(8) if not (x & ~live))
                    lhs[m.bit_count()] += coeff**2 * (1 << (3 - live.bit_count()))
            check(lhs == rhs)
    # Private-first control and the single-atom advantage ceiling.
    for fixed in (0, 1):
        check({(w & fixed) | v for w, v in bits(2)} == {0, 1})
    for k in range(1, 4):
        size = 1 << k
        for table in range(1 << size):
            signs = [1 - 2*((table >> x) & 1) for x in range(size)]
            const = sum(signs)
            single = 2 * signs[0] - const
            check(max(abs(const), abs(single)) >= 1)
    print("joint parity law, all survival masks, 2048 Fourier checks and atom control: passed")


if __name__ == "__main__":
    check_trees()
    check_matchings()
    weighted_tests()
    info_tests()
    graph_tests()
    cyclic_test()
    twisted()
    shells()
    lift_tests()
    print("Seam 39H: all exact checks passed.")
