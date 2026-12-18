#!/usr/bin/env python3
"""Seam 53X. Exact finite checks, with no local imports or solver."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from hashlib import sha256


def check(ok, label):
    if not ok:
        raise RuntimeError(label)


mutants = set()


def compare(got, expected, label):
    if got != expected:
        raise RuntimeError(label)


def trial(label, got, expected, bad):
    """The identical oracle must accept the computation and reject its mutation."""
    check(label not in mutants, "reused mutation " + label)
    compare(got, expected, label)
    try:
        compare(bad, expected, label)
    except RuntimeError as err:
        check(str(err) == label, "unrelated exception " + label)
        mutants.add(label)
        return
    raise RuntimeError("survived " + label)


def bits(n):
    return list(product((0, 1), repeat=n))


def dot(x, y):
    check(len(x) == len(y), "dot width")
    return sum(a*b for a, b in zip(x, y))


def lincomb_demo():
    for p in (2, 3, 5):
        vectors = list(product(range(p), repeat=3))
        for x in vectors:
            counts = [0]*p
            for w in vectors:
                counts[dot(w, x) % p] += 1
            correct = [p**2]*p if any(x) else [p**3]+[0]*(p-1)
            compare(counts, correct, "OR entire fiber")
            compare(F(sum(counts[1:]), p**2*(p-1)), int(any(x)), "OR scaling")
            if x == (1, p-1, 0):
                trial("or-cancellation-%d" % p, int(any(counts[1:])), 1,
                      int(sum(x) % p != 0))


def potential():
    n = 3
    universe = bits(n)
    for order in permutations(range(n)):
        for subset in range(1 << len(universe)):
            keep = {x for i, x in enumerate(universe) if subset >> i & 1}
            prev = F(len(keep), 8)
            reward = 2*prev
            for j in range(1, n+1):
                parents = list(product((0, 1), repeat=n-j))
                total, singles, split, nonempty_child = 0, 0, 0, 0
                for z in parents:
                    par = {x for x in keep if tuple(x[i] for i in order[j:]) == z}
                    children = [{x for x in par if x[order[j-1]] == b} for b in (0, 1)]
                    direct = [{x for x in keep if tuple(x[i] for i in order[j-1:]) ==
                               (b,)+z} for b in (0, 1)]
                    compare(children, direct, "child identity")
                    count = sum(map(bool, children))
                    check(int(len(par) == 1) <= 2*bool(par)-count, "pointwise charge")
                    total += bool(par)
                    singles += len(par) == 1
                    nonempty_child += count
                    split += count == 1
                q = F(total, len(parents))
                compare(F(nonempty_child, 2*len(parents)), prev, "fair child law")
                compare(2*(q-prev), F(split, len(parents)), "split mass")
                reward += F(singles, len(parents))
                prev = q
            check(reward <= 2, "telescoping")
        for j in range(n+1):
            for suffix in bits(n-j):
                face = [x for x in universe if tuple(x[i] for i in order[j:]) == suffix]
                total = F()
                for k in range(n+1):
                    count = sum(sum(tuple(x[i] for i in order[:k]) == z
                                    for x in face) == 1 for z in bits(k))
                    compare(count, (1 << j) if k >= j else 0, "prefix patterns")
                    total += F((1+(k == n))*count, (n+2)*(1 << k))
                compare(total, F(2, n+2), "prefix value")
    trial("biased-child", F(1, 2), F(1, 2), F(3, 4))
    trial("marginal-or", F(sum(any(i == j for j in range(8)) for i in range(8)), 8),
          1, F(1, 8))
    lincomb_demo()
    print("1  all 3-tag orders, 256 filters, fair children, exact field OR p=2,3,5")


def rank(rows, p):
    pivots = {}
    for row in rows:
        a = [v % p for v in row]
        for i in range(len(a)):
            v = a[i]
            if not v:
                continue
            if i not in pivots:
                pivots[i] = [u*pow(v, -1, p) % p for u in a]
                break
            a = [(x-v*y) % p for x, y in zip(a, pivots[i])]
    return len(pivots)


def mult(a, b, p):
    return [[dot(r, c) % p for c in zip(*b)] for r in a]


def sub(a, rows, cols):
    return [[a[i][j] for j in cols] for i in rows]


def cross_rank(a, blocks, p):
    return max(rank(sub(a, [i for i in range(len(a)) if mask[blocks[i]]],
                        [i for i in range(len(a)) if not mask[blocks[i]]]), p)
               for mask in bits(max(blocks)+1))


zero = (0, 0, 0)
punctured = bits(3)[1:]


def clause_ok(c, x):
    return any(x[abs(v)-1] == int(v > 0) for v in c)


def tiny_cnf(data):
    return [(1,)] + [(i if b == 0 else -i, 1-2*a)
                     for i, pair in enumerate(data, 2)
                     for b, word in enumerate(pair) for a in word]


def puncture():
    pairs = [(zero, zero)]+[(w, zero) for w in punctured]+[(zero, w) for w in punctured]
    for data in product(pairs, repeat=2):
        cnf = tiny_cnf(data)
        compare(len(cnf), 13, "puncture length")
        for x in bits(3):
            expected = [bool(x[0])]
            for i in range(2):
                for b in (0, 1):
                    expected.extend(x[i+1] != b or x[0] != bit for bit in data[i][b])
            compare([clause_ok(c, x) for c in cnf], expected, "puncture clause tensor")
            compare(all(expected), bool(x[0]) and all(data[i][x[i+1]] == zero
                                                       for i in range(2)), "face product")
        for pos, triple in enumerate(sum(data, ())):
            for k in range(3):
                changed = [list(pair) for pair in data]
                changed[pos//2][pos % 2] = tuple(v ^ (j == k) for j, v in enumerate(triple))
                other = tiny_cnf(changed)
                changed_indices = [i for i, (a, b) in enumerate(zip(cnf, other)) if a != b]
                compare(changed_indices, [1+3*pos+k], "single sign")
    sample = tiny_cnf(((zero, (1, 0, 1)), ((0, 1, 1), zero)))
    trial("swapped-branches", [x for x in bits(3) if all(clause_ok(c, x) for c in sample)],
          [(1, 0, 1)], [(1, 1, 0)])
    # Average the loss over every remaining index, using a coupled tape and asymmetric list.
    s = 3
    for p in (2, 3, 5):
        def scores(y):
            a, b, c = y
            return ((a[2]*b[0]+2*c[1]-1) % p, (c[0]*b[2]-a[0]+b[1]) % p)
        for i in range(s):
            hits = [0, 0]
            sums = [[0, 0] for _ in range(p*p)]
            for y in product(punctured, repeat=s):
                replaced = y[:i]+(zero,)+y[i+1:]
                for side, z in enumerate((y, replaced)):
                    v = scores(z)
                    hits[side] += any(v)
                    for j, w in enumerate(product(range(p), repeat=2)):
                        sums[j][side] += dot(v, w) % p != 0
                compare(sum(t == zero for t in replaced), 1, "one puncture")
                compare(sum((1-x)*(1-y0)*(1-z) for x, y0, z in replaced), 1, "cubic escape")
            for side in (0, 1):
                compare(sum(pair[side] for pair in sums), p*(p-1)*hits[side],
                        "coupled OR counts")
            compare(sum(l-r for l, r in sums), p*(p-1)*(hits[0]-hits[1]), "oriented loss")


def phases(p):
    # A Gram completion with nonzero diagonal in characteristic two.
    gram = [[1, 1], [1, 0]]
    inverse = [[0, 1], [1, -1]]
    rows = [(1, 0), (0, 1), (1, 1), (1, 0), (0, 1), (0, 0),
            (0, 1), (0, 0), (0, 1), (1, 1), (1, 0), (0, 1)]
    full = mult(mult(rows, gram, p), list(zip(*rows)), p)
    labels = [i//3 for i in range(12)]
    mixed = [[v if labels[i] != labels[j] else 0 for j, v in enumerate(row)]
             for i, row in enumerate(full)]
    compare(cross_rank(mixed, labels, p), 2, "maximum block cut")
    core = range(6, 12)
    pivot = sub(mixed, [0, 1], [3, 4])
    compare(mult(pivot, inverse, p), [[1, 0], [0, 1]], "pivot inverse")
    recovered = mult(mult(sub(mixed, core, [3, 4]), inverse, p),
                     sub(mixed, [0, 1], core), p)
    trial("completion-%d" % p, recovered, sub(full, core, core), sub(mixed, core, core))
    augmented = [row[:] for row in mixed]
    for i, row in zip(core, recovered):
        augmented[i][6:] = row
    check(rank(augmented, p) <= 2+2*6, "restored rank")
    compare(augmented, [[full[i][j] if i//3 != j//3 or min(i, j) >= 6 else 0
                         for j in range(12)] for i in range(12)], "restored values")
    mod, scale = (4, 2) if p == 2 else (p, 1)
    points = list(product(range(p), repeat=2))

    def add(v, w):
        return tuple((a+b) % p for a, b in zip(v, w))

    def form(v, w):
        return (v[0]*(w[0]+w[1])+v[1]*w[0]) % p

    def lift(v):
        if p == 2:
            return (v[0]+2*v[0]*v[1]) % 4
        return (pow(2, -1, p)*form(v, v)) % p

    for v, w in product(points, repeat=2):
        compare((lift(add(v, w))-lift(v)-lift(w)) % mod, scale*form(v, w), "cocycle")
    if p == 2:
        trial("missing-diagonal", (-2*lift((1, 0))) % 4, 2, 0)

    def vec(i, x):
        return tuple(dot(x, col) % p for col in zip(*rows[3*i:3*i+3]))

    def local(i, x):
        return 0 if i == 2 else (i*x[0]+x[2]*x[1]-x[1]) % p

    supports = {}
    for lam in points:
        support = set()
        for i in range(4):
            values = [(scale*(local(i, x)+dot(lam, vec(i, x)))-lift(vec(i, x))) % mod
                      for x in bits(3)]
            compare(sum((-1)**sum(x)*v for x, v in zip(bits(3), values)) % mod, 0,
                    "third difference")
            if len(set(values[1:])) == 1:
                compare(values[0], values[1], "constant extension")
            else:
                support.add(i)
        supports[lam] = support
    for lam in points:
        compare(2 in supports[lam], lam[1] != 0, "isotropic triple support")
    for u, v in product(points, repeat=2):
        for z in range(p):
            lam = tuple((x+z*(y-x)) % p for x, y in zip(u, v))
            check(supports[lam] <= supports[u] | supports[v], "affine support cover")
    for words in product(bits(3), repeat=4):
        flat = sum(words, ())
        quadratic = sum(local(i, x) for i, x in enumerate(words))
        quadratic += sum(flat[i]*flat[j]*mixed[i][j] for i, j in combinations(range(12), 2))
        total = (0, 0)
        residual = 0
        for i, x in enumerate(words):
            v = vec(i, x)
            total = add(total, v)
            residual += scale*local(i, x)-lift(v)
        compare((lift(total)+residual) % mod, scale*(quadratic % p), "local phase product")
    # Orthogonality as integer histograms of roots, without trigonometry.
    for v in points:
        hist = [0]*mod
        for w, lam in product(points, repeat=2):
            hist[(lift(w)+scale*(dot(lam, v)-dot(lam, w))) % mod] += 1
        hist[lift(v)] -= p*p
        for i in range(mod):
            compare(hist[i], hist[(i+scale) % mod], "character reconstruction")


def quadratic():
    puncture()
    for p in (2, 3, 5):
        phases(p)
    print("2  225 signed CNFs, every sign and assignment, completions and phases p=2,3,5")


def status(x):
    return int(sum(x[:3]) >= 2) ^ x[3]


def reference_trace(b, x):
    a, c, d, e = x
    return (b,)+x+(a*c, a*d, c*d, int(bool(a and (c or d))),
                   int(sum(x[:3]) >= 2), status(x))


gates = [(2, 3, int.__and__), (2, 4, int.__and__), (3, 4, int.__and__),
         (6, 7, int.__or__), (9, 8, int.__or__), (10, 5, int.__xor__)]


def signed_pair(pair):
    return [(1-2*b, (i+2)*(2*v-1)) for b, x in enumerate(pair) for i, v in enumerate(x)]


def gate_clauses():
    result = []
    for out, (i, j, op) in enumerate(gates, 6):
        for a, b in bits(2):
            result.append((i*(1-2*a), j*(1-2*b), out*(2*op(a, b)-1)))
    return result + [(-11,)]


def unate_edges():
    cube = bits(3)
    directed = [(x, tuple(v ^ (j == k) for k, v in enumerate(x)))
                for x in cube for j in range(3) if not x[j]]
    def label(x):
        return dot(x, (4, 2, 1))
    monotone = [f for f in bits(8) if all(f[label(u)] <= f[label(v)] for u, v in directed)]
    compare(len(monotone), 20, "monotone enumeration")
    for first in monotone:
        for second in monotone:
            for orient in cube:
                start = dict(zip(cube, first))
                addhit = {x: second[label(tuple(a ^ b for a, b in zip(x, orient)))] for x in cube}
                union = {x: max(start[x], addhit[x]) for x in cube}
                for u, v in directed:
                    k = next(i for i in range(3) if u[i] != v[i])
                    lo, hi = (v, u) if orient[k] else (u, v)
                    compare(addhit[lo] <= addhit[hi], True, "orientation")
                    increase = abs(union[hi]-union[lo])-abs(start[hi]-start[lo])
                    check(increase <= union[hi]-start[hi]-union[lo]+start[lo], "edge charge")
                gap = abs(sum((-1)**sum(x)*union[x] for x in cube))
                check(3*gap <= sum(union[u] != union[v] for u, v in directed), "flip coupling")


def boundary_test():
    # Toy one-input activity gate (zero active), no gates to guess.
    # 4 boundary words + 4 bits for j. Check every forced suffix, not just its size.
    t, a = 10, 8
    for j in range(a, t+1):
        for z in bits(t-j):
            data = [(0, 0)]*j+[(v, 1-v) for v in z]
            accepted = []
            for x in bits(t):
                if not all(data[i][x[i]] == 0 for i in range(t)):
                    continue
                claimed = dot(x[:4], (8, 4, 2, 1))
                if not a <= claimed <= t:
                    continue
                guess = x[4:8]
                actual = data[claimed-1]+(data[claimed] if claimed < t else (0, 0))
                ok = guess == actual and guess[:2] == (0, 0)
                ok &= sum(guess[2:]) == int(claimed < t) and not any(x[a:claimed])
                if ok:
                    accepted.append(x)
            first = (z[0], 1-z[0]) if z else (0, 0)
            expected = tuple(map(int, format(j, "04b")))+(0, 0)+first+(0,)*(j-a)+z
            compare(accepted, [expected], "guessed boundary witness")
            if j == 8 and z == (1, 0):
                trial("boundary-padding", accepted, [expected], [expected[:6]+(0, 1)+expected[8:]])


def sampled_attack():
    # Independently check every affine fiber over a non-binary field. The first
    # two outputs certify a sample of one pair with zero the active symbol.
    p = 3
    forms = list(product(range(p), repeat=4))
    candidates = bits(3)
    images = [[(a[0]+dot(a[1:], x)) % p for x in candidates] for a in forms]
    for i, j in combinations(range(8), 2):
        cells = [[0]*p for _ in range(p)]
        for row in images:
            cells[row[i]][row[j]] += 1
        compare(cells, [[9]*p for _ in range(p)], "pairwise independence")
    for sample in ((0, 1), (1, 0), (0, 0)):
        # The other two coordinates are free. Use both lengths' true values:
        # 3^2 is the first power reaching 8, 3^3 the first reaching 16.
        face = [i for i, x in enumerate(candidates) if sample[x[1]] == 0]
        k = 2+int(sample == (0, 0))
        check(3**(k-1) < 2*len(face) <= 3**k, "power ceiling")
        masks = [[sum((1 << i) for i in face if row[i] == v) for row in images]
                 for v in range(3)]
        counts = {}
        target = sample+(0,)*(k-2)
        # Independent decoder truth table, with field value 2 an invalid bit.
        decode = {}
        for answers in product(range(3), repeat=k):
            header = answers[:2]
            claimed = 2+int(not any(header))
            decode[answers] = (all(v in (0, 1) for v in header) and header == sample
                               and claimed == k and not any(answers[2:]))
        compare([key for key in decode if decode[key]], [target], "unique header")
        for a in product(range(81), repeat=k):
            intersection = (1 << 8)-1
            for j, u in enumerate(a):
                intersection &= masks[target[j]][u]
            counts[intersection] = counts.get(intersection, 0)+1
            accepted = [i for i in face if decode[tuple(images[u][i] for u in a)]]
            compare([i for i in range(8) if intersection >> i & 1], accepted,
                    "certified fibers")
        for i in face:
            compare(sum(n for mask, n in counts.items() if mask >> i & 1), 27**k,
                    "one-point target")
        for i, j in combinations(face, 2):
            compare(sum(n for mask, n in counts.items() if (mask >> i & mask >> j) & 1),
                    9**k, "two-point target")
        if sample == (0, 1):
            trial("sampled-header", face, [0, 1, 4, 5],
                  [i for i, x in enumerate(candidates) if sample[x[0]] == 0])
        prob = F(sum(n for mask, n in counts.items() if mask.bit_count() == 1), 81**k)
        check(prob >= F(1, 12), "target bound")
    for free in bits(4):
        for r in (1, 2, 3):
            estimates = [F(4*sum(free[i] for i in seq), r)
                         for seq in product(range(4), repeat=r)]
            j = sum(free)
            compare(sum(estimates)/len(estimates), j, "sample mean")
            compare(sum((x-j)**2 for x in estimates)/len(estimates),
                    F(j*(4-j), r), "sample variance")


def gates_and_swaps():
    words = bits(4)
    gate_cnf = gate_clauses()
    good = []
    for x in bits(11):
        results = [clause_ok(c, x) for c in gate_cnf]
        for k, (i, j, op) in enumerate(gates):
            actual = results[4*k:4*k+4]
            expected = [(x[i-1], x[j-1]) != ab or x[5+k] == op(*ab) for ab in bits(2)]
            compare(actual, expected, "gate clause truth table")
        compare(results[-1], x[-1] == 0, "final sign")
        if all(results):
            good.append(x)
    oracle = [reference_trace(b, x) for b in (0, 1) for x in words if not status(x)]
    compare(good, oracle, "all traces")
    table = {}
    for pair in product(words, repeat=2):
        clauses = signed_pair(pair)
        solutions = [x for x in good if all(clause_ok(c, x) for c in clauses)]
        expected = [reference_trace(i, w) for i, w in enumerate(pair) if not status(w)]
        compare(solutions, expected, "bijection on branch and trace")
        for i in range(8):
            p = list(pair)
            p[i//4] = tuple(a ^ (j == i % 4) for j, a in enumerate(p[i//4]))
            modified = signed_pair(p)
            compare(modified, [c if k != i else (c[0], -c[1]) for k, c in enumerate(clauses)],
                    "unique sign dependency")
        table[pair] = solutions
    trial("aliased-trace", table[(words[0], words[0])], [reference_trace(i, words[0])
          for i in (0, 1)], [reference_trace(0, words[0])]*2)
    active = [w for w in words if not status(w)]
    inactive = [w for w in words if status(w)]
    compare((len(active), len(inactive)), (8, 8), "balance")
    tests = [(active[1], active[4]), (inactive[3], active[6]), (active[3], inactive[6])]
    for left, right in product(tests, repeat=2):
        cnf = signed_pair(left)+gate_cnf+[tuple(v+(11 if v > 0 else -11) for v in c)
                                         for c in signed_pair(right)+gate_cnf]
        whole = [x+y for x, y in product(good, repeat=2)
                 if all(clause_ok(c, x+y) for c in cnf)]
        direct = [x+y for x, y in product(table[left], table[right])]
        compare(whole, direct, "two-block CNF exact Cartesian product")
        for i, pair in enumerate((left, right)):
            for b, w in enumerate(pair):
                if not status(w):
                    continue
                for new in active:
                    changed = [left, right]
                    changed[i] = tuple(new if k == b else word for k, word in enumerate(pair))
                    upgraded = {x+y for x, y in product(*(table[p] for p in changed))}
                    child = {x for x in upgraded if x[11*i] != b}
                    compare(child, set(whole), "old private full words")
                    for x in upgraded:
                        compare(x, sum((reference_trace(x[11*k], p[x[11*k]])
                                        for k, p in enumerate(changed)), ()), "upgraded trace")
                    if i == 1 and left == tests[0] and right == tests[1] and new == active[3]:
                        trial("cross-factor-swap", child, set(whole),
                              {x[11:]+x[:11] for x in child})
                        trial("wrong-child", child, set(whole), upgraded-child)
    # The OR approximation uses true inputs and simultaneous rows, including a zero row.
    for p in (2, 3):
        forms = list(product(range(p), repeat=2))
        for x in bits(2):
            miss = [w for w in forms if not dot(x, w) % p]
            for w, v in product(forms, repeat=2):
                calc = (1-(1-pow(dot(x, w), p-1, p))*(1-pow(dot(x, v), p-1, p))) % p
                compare(calc, int(w not in miss or v not in miss), "OR polynomial")
            compare(F(len(miss)**2, len(forms)**2), F(1, p*p) if any(x) else 1, "miss law")
    boundary_test()
    unate_edges()
    sampled_attack()
    print("3  majority/XOR traces, two-block products, ordered and sampled boundary attacks")


def translated(q, h):
    space = list(product(range(q), repeat=h))
    pairs = list(product(space, repeat=2))

    def event(x, y):
        return int((dot(x, y)+x[0]+2*y[-1]) % q in {0, q-1})

    counts = [sum(event(x, y) for x, y in pairs if dot(x, y) % q == j) for j in range(q)]
    check(max(counts) > min(counts), "asymmetric translation")
    for x, y in pairs:
        hist = [0]*q
        for u, v in pairs:
            a = tuple((i+j) % q for i, j in zip(x, u))
            b = tuple((i+j) % q for i, j in zip(y, v))
            d = (dot(u, y)+dot(x, v)+dot(u, v)) % q
            compare((dot(a, b)-dot(x, y)) % q, d, "translation shift")
            for j in range(q):
                rectangles = [(dot(x, v) % q == z and (dot(u, y)+dot(u, v)+z) % q == j)
                              for z in range(q)]
                compare(sum(rectangles), int(j == d), "shift rectangles")
            hist[d] += event(a, b)
        label = dot(x, y) % q
        shifts = [[counts[(j+r) % q] for j in range(q)] for r in range(q)]
        compare([r for r, row in enumerate(shifts) if hist == row], [label], "shift decoder")
        if label == 1 and x == space[1] and y == space[1]:
            trial("rotate-%d" % q, hist, shifts[1], shifts[0])
    p, root = (3, 2) if q == 2 else (11, 3)
    chars = [[pow(root, dot(x, y) % q, p) for y in space] for x in space]
    compare(rank(chars, p), len(space), "character rank")
    inv = [[pow(root, -dot(x, y), p) for y in space] for x in space]
    compare(mult(chars, inv, p), [[int(x == y)*len(space) % p for y in space]
                                 for x in space], "character inverse")


def firstdiff(left, right):
    # Return every accepting rectangle witness and both local equality strings.
    opts = []
    for j in range(len(left)):
        if left[j] > right[j]:
            opts.append((j, left[:j], right[:j]))
    opts.append((len(left), left, right))
    return opts


def threshold():
    words = bits(3)
    for x, y in product(words, repeat=2):
        offsets = [-4, -4, 2, 1, 0, 7]
        raw = dot(x, (9, -2, 1))+dot(y, (-3, 4, -7))
        for step in range(3):
            order = sorted(range(len(offsets)), key=offsets.__getitem__)
            lo, hi = 0, len(order)
            while lo < hi:
                mid = (lo+hi)//2
                if raw+offsets[order[mid]] >= 0:
                    hi = mid
                else:
                    lo = mid+1
            got = [i in order[lo:] for i in range(len(offsets))]
            expected = [raw+v >= 0 for v in offsets]
            compare(got, expected, "all candidate cutoffs")
            if x == y == words[0] and step == 0:
                trial("threshold-tie", got, expected, [raw+v > 0 for v in offsets])
            offsets = [i-5-3*a+2*b for i, (a, b) in enumerate(zip(offsets, got))]
        for a, b in product(words, repeat=2):
            patterns = [(i, j) for i, u, v in firstdiff(x, y)
                        for j, w, z in firstdiff(a, b) if u+w == v+z]
            def witness(r, s):
                return next((i for i in range(3) if r[i] != s[i]), 3)
            exp = [(witness(x, y), witness(a, b))] if x >= y and a >= b else []
            compare(patterns, exp, "concatenated transcript")
    for i, j in product(range(4), repeat=2):
        accepted = [labels for labels in bits(4) if labels[i] == labels[j]]
        compare(F(len(accepted), 16), 1 if i == j else F(1, 2), "hash collision law")
    trial("prefix-concatenation", [(i, j) for i, u, v in firstdiff((1, 0), (0, 0))
          for j, w, z in firstdiff((0, 0), (1, 0)) if u+w == v+z], [],
          [(i, j) for i, u, v in firstdiff((1, 0), (0, 0))
           for j, w, z in firstdiff((0, 0), (1, 0)) if u == v])
    # A small integer Hadamard discrepancy check on every rectangle.
    v = bits(2)
    for s, t in product(bits(4), repeat=2):
        total = sum(s[i]*t[j]*(-1)**dot(x, y) for i, x in enumerate(v)
                    for j, y in enumerate(v))
        check(total**2 <= 4*sum(s)*sum(t), "rectangle discrepancy")


def programs():
    # Five-cycle. Disjoint pairs always see a nonzero cross edge.
    a = [[int((i-j) % 5 in (1, 4)) for j in range(5)] for i in range(5)]
    for order in permutations(range(5)):
        left, right, other = order[:2], order[2:4], order[4]
        cross = sub(a, left, right)
        r = rank(cross, 2)
        check(r >= 1, "pair rank")
        for pad, fixed in bits(2):
            mat = []
            for x in bits(2):
                row = []
                for y in bits(2):
                    v = [0]*5
                    for i, b in zip(order, x+y+(fixed,)):
                        v[i] = b
                    compare(v[other], fixed, "outside vertex")
                    q = (pad+sum(v[i]*v[(i+1) % 5] for i in range(5))) % 2
                    local = sum(a[i][j]*v[i]*v[j] for i, j in combinations(range(5), 2)
                                if not ({i, j} & set(left) and {i, j} & set(right)))
                    mix = sum(x[i]*y[j]*cross[i][j] for i, j in product(range(2), repeat=2))
                    compare(q, (pad+local+mix) % 2, "all cuts and fixings")
                    row.append((-1)**q)
                mat.append(row)
            compare(rank(mat, 3), 2**r, "quadratic sign rank")
    # Read twice, noncommuting state transitions, separated intervals with both revisits.
    schedule = [(0, 2), (1,), (3, 1), (0, 2), (3,)]
    table = []
    for x, y in product(bits(2), repeat=2):
        word = (x[0], y[0], x[1], y[1])
        def run(state, group):
            for i in group:
                state = (2*state+word[i]+i) % 3
            return state
        path = [0]
        for group in schedule:
            path.append(run(path[-1], group))
        compare(path[-1], run(0, sum(schedule, ())), "flattened execution")
        paths = []
        for trail in product(range(3), repeat=len(schedule)):
            states = (0,)+trail
            sides = [all(run(states[k], group) == states[k+1]
                         for k, group in enumerate(schedule) if group[0] % 2 == side)
                     for side in (0, 1)]
            if all(sides):
                paths.append(states)
        compare(paths, [tuple(path)], "disjoint transcripts")
        table.append(path[-1])
    trial("order-reversal", table,
          [sum((2**(7-k))*(i+(x[0], y[0], x[1], y[1])[i])
               for k, i in enumerate(sum(schedule, ()))) % 3
           for x, y in product(bits(2), repeat=2)], table[::-1])


def whole_face_protocol():
    # Both statuses of the combined module. Native field coordinates, exact laws.
    binary = {b: [z for z in bits(3) if z[0] ^ (z[1]*z[2]) == b] for b in (0, 1)}
    five = {c: [(x, y) for x, y in product(range(5), repeat=2) if x*y % 5 == c]
            for c in (0, 1)}
    for target in (0, 1):
        law = {(z, w): F(1, 2*len(binary[b])*len(five[b ^ target]))
               for b in (0, 1) for z in binary[b] for w in five[b ^ target]}
        compare(sum(law.values()), 1, "joint mass")
        for z, x, y in product(bits(3), range(5), range(5)):
            c = x*y % 5
            b = z[0] ^ (z[1]*z[2])
            expected = F(1, 8*(9 if c == 0 else 4)) if c == (b ^ target) else 0
            compare(law.get((z, (x, y)), 0), expected, "combined source point")
    # One label is used on each side, the second and third on one side only.
    for a, b in product(bits(2), repeat=2):
        def prefix(x, y):
            return (2*x+y+dot(a, (1, 2))) % 4
        def suffix(state, x, z):
            return (state+x+2*z+dot(b, (2, 1))) % 4 == 1
        messages = [{prefix(x, y) for y in (0, 1)} for x in (0, 1)]
        stitched = {(x, state, z) for x in (0, 1) for state in messages[x] for z in (0, 1)
                    if suffix(state, x, z)}
        oracle = {(x, prefix(x, y), z) for x, y, z in bits(3) if suffix(prefix(x, y), x, z)}
        compare(stitched, oracle, "matched crossing choices")
        if a == b == (0, 0):
            bad = {(x, state, z) for x in (0, 1) for state in set.union(*messages)
                   for z in (0, 1) if suffix(state, x, z)}
            trial("forgot-crossing", stitched, oracle, bad)
    # Actual three by three grid, check every balanced cut and every crossing edge.
    edges = [(i, j) for i, j in combinations(range(9), 2)
             if abs(i//3-j//3)+abs(i % 3-j % 3) == 1]
    for color in bits(9):
        if not 3 <= sum(color) <= 6:
            continue
        left = [i for i in range(9) if color[i]]
        right = [i for i in range(9) if not color[i]]
        rows = [[int((min(i, j), max(i, j)) in edges) for j in right] for i in left]
        for i, u in enumerate(left):
            for j, v in enumerate(right):
                compare(rows[i][j], int(abs(u-v) == 3 or (abs(u-v) == 1 and u//3 == v//3)),
                        "grid incidence")
        check(rank(rows, 2) >= 2, "small grid balanced rank")


def readers():
    translated(2, 2)
    translated(5, 1)
    threshold()
    programs()
    whole_face_protocol()
    print("4  both translations, joint laws, thresholds, 120 graph orders, grid and crossing states")


def masks(pair):
    out = {}
    for b, h, value in bits(3):
        row = 2+4*b+2*h+value
        excluded = (b+(value-b)*row) % 19
        out[row] = {z for z in range(19) if z != excluded or pair[b][h] == value}
    return out


def graph(b, v):
    return tuple((b+(v-b)*r) % 19 for r in range(19))


def transfers():
    # Four lines, the concrete one-word equality example of 52X, no DG oracle.
    for pair in product(bits(2), repeat=2):
        cells = masks(pair)
        for row in range(2, 10):
            b, h, value = map(int, format(row-2, "03b"))
            line = graph(b, value)
            for z in range(19):
                compare(z in cells[row], z != line[row] or pair[b][h] == value, "mask cells")
            for j in range(4):
                other = [list(x) for x in pair]
                other[j//2][j % 2] ^= 1
                changed = cells[row] ^ masks(other)[row]
                compare(changed, {line[row]} if j == 2*b+h else set(), "mask dependencies")
        got = {}
        for c, d in product(range(19), repeat=2):
            g = tuple((c+r*d) % 19 for r in range(19))
            if g[0] in (0, 1) and g[1] in (0, 1) and all(g[r] in cells[r] for r in cells):
                check(c not in got, "unique line")
                got[c] = g
        oracle = {b: graph(b, x[0]) for b, x in enumerate(pair) if x[0] == x[1]}
        compare(got, oracle, "all graph cells")
        for b, g in got.items():
            for w in bits(2):
                new = list(pair)
                new[1-b] = w
                h = masks(new)
                check(all(g[r] in h[r] for r in h), "fixed old polynomial")
        if pair == ((0, 1), (1, 1)):
            trial("masked-label", got, oracle, {0: graph(0, 0), **got})
    gadget = {(u, v, u*v) for u, v in bits(2)}
    witness = tuple(a ^ b ^ c for a, b, c in zip((0, 0, 0), (0, 1, 0), (1, 0, 0)))
    trial("drop-AND", witness in gadget, False, witness in set(bits(3)))
    for free in bits(2):
        for z in bits(2):
            face = {x for x in bits(2) if all(free[i] or x[i] == z[i] for i in range(2))}
            extended = {x+g for x, g in product(face, gadget)}
            compare({x[:2] for x in extended if x[2:4] == (0, 0)}, face, "extra projection")
            for x in face:
                check(x+witness not in extended, "non-affine slice")
    print("5  every F19 line, every mask bit and mutation, non-affine extensions")


# Sparse formal polynomials in N variables. p=0 uses rationals.
def add(out, term, scale, p):
    for e, c in term.items():
        x = out.get(e, 0)+scale*c
        if p:
            x %= p
        if x:
            out[e] = x
        else:
            out.pop(e, None)


def projection(poly, i, p):
    result = {}
    for e, c in poly.items():
        f = e[:i]+(int(e[i] > 0),)+e[i+1:]
        add(result, {f: c}, 1, p)
    return result


def part(poly, coords, defects, p):
    for i in coords:
        interp = projection(poly, i, p)
        if i in defects:
            prev = poly.copy()
            add(prev, interp, -1, p)
            poly = prev
        else:
            poly = interp
    return poly


def filtered(poly, n, coefficients, p):
    answer = {}
    for j, c in enumerate(coefficients):
        for selected in combinations(range(n), j):
            add(answer, part(poly, selected, selected, p), c, p)
    return answer


def component(n, subset, exps, p):
    # Each defective variable contributes X^e-X. Other positions are literals X or 1.
    base = tuple((i+1) % 2 for i in range(n))
    out = {}
    for choice in bits(len(subset)):
        term = list(base)
        for i, high in zip(subset, choice):
            term[i] = exps[i] if high else 1
        add(out, {tuple(term): (-1)**choice.count(0)}, 1, p)
    return out


def defect_layers():
    n = 5
    positions = range(n)
    layers = [s for j in range(n+1) for s in combinations(positions, j)]
    for p, period, coeffs in ((0, 0, [F(1), F(-5, 8), F(1, 4)]),
                              (2, 4, [1, -1, 1, -1]), (3, 3, [1, -1, 1]),
                              (5, 5, [1, -1, 1, -1, 1])):
        components = {}
        poly = {}
        for s in layers:
            k = len(s)
            term = component(n, s, (2, 3, 5, 2, 4), p)
            b = sum(c*comb(k, j) for j, c in enumerate(coeffs))
            allowed = k in (2, 4) if not p else k % period != 0
            if p:
                compare(b % p, int(not allowed), "digit annihilator")
            else:
                compare(b, F((2-k)*(4-k), 8), "rational annihilator")
            scaled = {}
            add(scaled, term, b, p)
            compare(filtered(term, n, coeffs, p), scaled, "individual layer action")
            if allowed or not s:
                components[s] = term
                add(poly, term, 1, p)
        for s in layers:
            compare(part(poly, positions, s, p), components.get(s, {}), "exact projection")
        expected = components[()]
        trial("missing-term-%d" % p, filtered(poly, n, coeffs, p), expected,
              filtered(poly, n, coeffs[:-1], p))
        if p:
            extra = component(n, tuple(range(period)), (2,)*n, p)
            obstructed = poly.copy()
            add(obstructed, extra, 1, p)
            trial("forbidden-count-%d" % p, filtered(poly, n, coeffs, p), expected,
                  filtered(obstructed, n, coeffs, p))
        # Accepted-trace restriction with both kinds of literals.
        squares = {(0,)*n: 1}
        targets = (1, 0, 1, 1, 0)
        for i, val in enumerate(targets):
            new = {}
            for e, c in squares.items():
                for j, v in enumerate((0, 0, 1) if val else (1, -2, 1)):
                    add(new, {e[:i]+(j,)+e[i+1:]: c*v}, 1, p)
            squares = new
        for s in layers:
            actual = part(squares, positions, s, p)
            expected = {}
            for e in product(*[(1, 2) if i in s else ((1,) if a else (0, 1))
                               for i, a in enumerate(targets)]):
                sign = (-1)**sum(j == 1 and (i in s or not targets[i]) for i, j in enumerate(e))
                add(expected, {e: sign}, 1, p)
            check(bool(expected), "nonempty escape")
            compare(actual, expected, "all literal layers")


def convolution(a, b, p):
    result = [0]*(len(a)+len(b)-1)
    for i, j in product(range(len(a)), range(len(b))):
        result[i+j] += a[i]*b[j]
        if p:
            result[i+j] %= p
    return result


def pivots():
    u, v = [1, -1, 1], [1, 0, -1, 1]
    for p in (0, 2, 3, 5):
        def norm(x):
            return x % p if p else x
        def coeff(k):
            pad = k+[0]*5
            return norm(pad[3]+2*pad[4])
        for c in range(-3, 5):
            k = convolution(u, [1, -c, c], p)
            compare(k, list(map(norm, [1, -1-c, 1+2*c, -2*c, c])), "full U quotient")
            compare((k[0], norm(sum(k)), coeff(k)), (1, 1, 0), "pivot quotient")
        compare(coeff(v), 1, "pivot V")
        uv = convolution(u, v, p)
        compare(uv, list(map(norm, [1, -1, 0, 2, -2, 1])), "degree five UV")
        compare(coeff(uv), norm(-2), "constant escape")
    trial("pivot-functional", coeff(convolution(u, [1, -1, 1], 5)), 0,
          convolution(u, [1, -1, 1], 5)[3])


def main():
    potential()
    quadratic()
    gates_and_swaps()
    readers()
    transfers()
    defect_layers()
    pivots()
    print("6  full formal layers Q,F2,F3,F5, pivot and forbidden-count escapes")
    ids = sorted(mutants)
    expected = """
        aliased-trace biased-child boundary-padding completion-2 completion-3 completion-5
        cross-factor-swap drop-AND forbidden-count-2 forbidden-count-3 forbidden-count-5
        marginal-or masked-label missing-diagonal missing-term-0 missing-term-2 missing-term-3
        missing-term-5 or-cancellation-2 or-cancellation-3 or-cancellation-5 order-reversal
        pivot-functional prefix-concatenation rotate-2 rotate-5 swapped-branches threshold-tie
        wrong-child sampled-header forgot-crossing
    """.split()
    compare(ids, sorted(expected), "mutation inventory")
    print("rejected", len(ids), "distinct mutations", sha256("\n".join(ids).encode()).hexdigest())


if __name__ == "__main__":
    main()
