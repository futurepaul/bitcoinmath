"""Exact finite controls for Seam 52N. No tool or repository imports."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product


def check(value, label):
    if not value:
        raise RuntimeError(label)


rejected = []


def reject(label, func, *args):
    try:
        func(*args)
    except RuntimeError as exc:
        check(exc.args == (label,), ("unexpected failure", exc.args, label))
        rejected.append(label)
        return
    raise RuntimeError(("mutant survived", label))


def values(ids):
    return (frozenset(i * b for i, b in zip(ids, bits))
            for bits in product((-1, 1), repeat=len(ids)))


def word(*lits):
    return frozenset(lits)


def ids_of(words):
    return sorted({abs(t) for w in words for t in w})


def clean(words, fixed):
    return {w - fixed for w in words if not any(-t in fixed for t in w)}


def models(words, ids):
    return {v for v in values(ids) if not any(w <= v for w in words)}


def peel(words, start=word()):
    fixed, history = start, []
    while True:
        for w in words:
            if any(-t in fixed for t in w):
                continue
            left = w - fixed
            if len(left) <= 1:
                conclusion = -next(iter(left)) if left else None
                history.append((w, conclusion))
                if not left:
                    return fixed, history, True
                fixed = fixed | {conclusion}
                break
        else:
            return fixed, history, False


def verify_trace(words, start, history):
    fixed = start
    for i, (w, out) in enumerate(history):
        check(w in words, "foreign reason")
        if out is None:
            check(w <= fixed and i == len(history) - 1, "false conflict")
            return
        check(out not in fixed and -out not in fixed and w - fixed == {-out},
              "false force")
        fixed = fixed | {out}
    raise RuntimeError("no conflict")


def reverse(words, start, history, drop=None, lost_guard=False):
    """Truth-table check every cover, including off-branch valuations."""
    verify_trace(words, start, history)
    for v in values(ids_of(words)):
        branch = start <= v
        solved = set()
        for w, out in history:
            active = branch and (out is None or -out in v)
            certificate = w <= v
            if lost_guard:
                certificate = (w - start) <= v
                check(not certificate or w <= v, "erased certificate")
            earlier = w - start - ({-out} if out else set())
            union = any(t in solved for t in earlier if t != drop)
            check(not active or certificate or union, "reverse hole")
            if active and out:
                solved.add(out)


def guards(words, hybrid=False, binary=False):
    ids = ids_of(words)
    for d in range(len(ids) + 1):
        for g in combinations(ids, d):
            for v in values(g):
                if binary:
                    if any(len(w) > 2 for w in clean(words, v)):
                        break
                    continue
                fixed, trace, ok = peel(words, v)
                if ok:
                    verify_trace(words, v, trace)
                    continue
                pairs = [w for w in clean(words, fixed) if len(w) <= 2]
                if not hybrid or models(pairs, ids_of(pairs)):
                    break
            else:
                return g
    raise RuntimeError("satisfiable guard instance")


class Proof:
    """An atom is a Boolean truth table. Inputs are clause-sum inequalities."""
    def __init__(self, n):
        self.full = (1 << (1 << n)) - 1
        self.bits = [(self.full // ((1 << (1 << j)) + 1)) << (1 << j)
                     for j in range(n)]
        self.atoms = {}
        self.lines = []
        self.words = set()
        self.inputs = []

    def sign(self, mask):
        for t, m in self.atoms.items():
            if mask == m:
                return t
            if mask == self.full ^ m:
                return -t
        t = len(self.atoms) + 1
        self.atoms[t] = mask
        return t

    def truth(self, t):
        return self.atoms[abs(t)] ^ (self.full if t < 0 else 0)

    def conjunction(self, terms):
        mask = self.full
        for t in terms:
            mask &= self.truth(t)
        return mask

    def clause(self, terms):
        return self.full ^ self.conjunction(-t for t in terms)

    def given(self, mask):
        t = self.sign(mask)
        self.inputs.append(t)
        self.lines.append((t,))
        self.words.add(word(-t))
        return len(self.lines) - 1

    def infer(self, line, *premises):
        check(len(line) <= 2 and 1 <= len(premises) <= 2, "width or fanin")
        check(all(0 <= j < len(self.lines) for j in premises), "time travel")
        src = [self.lines[j] for j in premises]
        mask = self.full
        for p in src:
            mask &= self.clause(p)
        check(not mask & ~self.clause(line), "semantic leak")
        for selection in product(*src):
            w = word(*selection, *(-t for t in line))
            if not any(-t in w for t in w):
                check(not self.conjunction(w), "realized ban")
                self.words.add(w)
        self.lines.append(line)
        return len(self.lines) - 1

    def closed(self):
        check(self.lines[-1] == () and self.conjunction(self.inputs) == 0,
              "open proof")

    def unit(self, j):
        t, = self.lines[j]
        return t


def genuine(p, w):
    check(not p.conjunction(w) and all(p.conjunction(w - {t}) for t in w),
          "not prime")


def gates():
    data = []
    for n, arity in ((2, 2), (4, 2), (8, 2), (3, 3), (9, 3)):
        p = Proof(n)
        layer = [p.given(b) for b in p.bits]
        while len(layer) > 1:
            new = []
            for i in range(0, len(layer), arity):
                group = layer[i:i + arity]
                a = [p.unit(j) for j in group]
                t = p.sign(p.conjunction(a))
                genuine(p, word(*a, -t))
                if arity == 3:
                    mid = p.infer((-a[2], t), *group[:2])
                    new.append(p.infer((t,), mid, group[2]))
                else:
                    new.append(p.infer((t,), *group))
            layer = new
        root = p.unit(layer[0])
        neg = p.given(p.truth(-root))
        p.infer((), layer[0], neg)
        p.closed()
        ws = sorted(p.words, key=lambda w: (len(w) == 1 and root in w,
                                             len(w), sorted(w)))
        fixed, trace, ok = peel(ws)
        check(ok and len(ws) == len(p.atoms) + 1, "tree extraction")
        reverse(ws, word(), trace)
        check(all(models(ws[:i] + ws[i+1:], list(p.atoms))
                  for i in range(len(ws))), "redundant tree word")
        if arity == 2:
            g = guards(ws, binary=True)
            check(len(g) == (2*n)//3, "bottom triples")
            data.append((n, len(g)))
        if n == 2:
            reject("reverse hole", reverse, ws, word(), trace, 1)
            reject("false force", verify_trace, ws, word(),
                   [(trace[0][0], -trace[0][1])] + trace[1:])
            reject("false conflict", verify_trace, ws, word(), [(ws[-1], None)])
            reject("foreign reason", verify_trace, ws, word(), [(word(99), None)])
            reject("no conflict", verify_trace, ws, word(), trace[:-1])
            reject("time travel", p.infer, (root,), len(p.lines))
            reject("semantic leak", p.infer, (root,), 0)
            reject("width or fanin", p.infer, (1, 2, root), 0)
            reject("not prime", genuine, p, word(-1, 2, root))
    p = Proof(3)
    a, b, c = map(p.sign, p.bits)
    t = p.sign((p.bits[0] & p.bits[1]) | (p.bits[0] & p.bits[2]) |
               (p.bits[1] & p.bits[2]))
    # At least two. Each pair forces t, one missing input never suffices.
    for i, j in combinations((a, b, c), 2):
        genuine(p, word(i, j, -t))
    left, right = [p.given(p.truth(i)) for i in (a, c)]
    mid = p.infer((t,), left, right)
    p.infer((), mid, p.given(p.truth(-t)))
    p.closed()
    reverse(p.words, word(), peel(p.words)[1])
    return data


def minimal():
    ids = (1, 2, 3)
    cubes = list(values(ids))
    bans = [w for j in (2, 3) for s in combinations(ids, j) for w in values(s)]
    masks = {w: sum(1 << i for i, v in enumerate(cubes) if w <= v)
             for w in bans}
    hist = Counter()
    free = 0
    for n in range(1, 6):
        for family in combinations(bans, n):
            pairs = total = 0
            for w in family:
                total |= masks[w]
                if len(w) == 2:
                    pairs |= masks[w]
            if total == 255 and pairs != 255:
                hist[n, sum(len(w) == 3 for w in family)] += 1
                check(not peel(family)[2], "unexpected unit")
                allowed = models([w for w in family if len(w) == 2], ids)
                if not set.intersection(*map(set, allowed)):
                    free += 1
    check(hist == {(5, 1): 96, (5, 2): 44}, "minimum histogram")
    check(len(guards(cubes)) == 2 and len(guards(cubes, hybrid=True)) == 1,
          "eight triples")
    check(free == 8, "backbone-free count")
    return sorted(hist.items()), free


def pair_model(p, guess):
    """Saturate all unary and binary impossible or individual-input failures."""
    check(len(guess) == len(p.atoms) and len(set(map(abs, guess))) == len(guess),
          "incomplete guess")
    for j in (0, 1, 2):
        for w in combinations(guess, j):
            mask = p.conjunction(w)
            check(mask and all(mask & p.truth(i) for i in p.inputs),
                  "pair kills guess")


def finish(p, lines, x, y, z, middle):
    a, b, c, d = lines
    i = p.infer((x,), a, b)
    j = p.infer((y,), i, c)
    if middle is None:
        k = p.infer((z,), i, j)
    else:
        w = p.infer((-y, z), middle, i)
        k = p.infer((z,), w, j)
    l = p.infer((-z,), d, j)
    p.infer((), k, l)
    p.closed()


def core(x, y, z):
    return {word(-x, -y), word(-x, y), word(x, -y),
            word(y, z), word(x, y, -z)}


def inspect(res, x, y, z):
    check(res == core(x, y, z), "wrong core")
    check(not models(res, (x, y, z)) and not peel(res)[2], "not stalled")
    check(models([w for w in res if len(w) == 2], (x, y, z)) ==
          {word(x, y, -z)}, "wrong ghost")
    check(len(guards(res)) == 1, "wrong guard")
    for v in values((x,)):
        trace = peel(res, v)[1]
        reverse(res, v, trace)
        reject("erased certificate", reverse, res, v, trace, None, True)


def real_triple():
    p = Proof(4)
    a, b, c, h = p.bits
    x, y, z = map(p.sign, (a, b, a & (b | c)))
    f = p.given(p.full ^ h)
    src = [p.given(h | p.clause(line)) for line in
           ((x, y), (x, -y), (-x, y), (-x, -y))]
    lines = [p.infer(line, f, j) for line, j in
             zip(((x, y), (x, -y), (-x, y), (-y, -z)), src)]
    finish(p, lines, x, y, z, None)
    genuine(p, word(x, y, -z))
    pair_model(p, (*p.inputs, x, y, -z))
    reject("pair kills guess", pair_model, p, (*p.inputs, -x, y, z))
    fixed = peel(p.words)[0]
    inspect(clean(p.words, fixed), x, y, z)
    more = set()
    for d in (1, 2):
        for names in combinations(p.atoms, d):
            for v in values(names):
                m = p.conjunction(v)
                if not m or any(not m & p.truth(t) for t in p.inputs):
                    more.add(v)
    after, _, clash = peel(p.words | more)
    check(not clash and after == fixed, "pair saturation forced")
    residual = clean(p.words | more, fixed)
    check(models([w for w in residual if len(w) <= 2], (x, y, z)) ==
          {word(x, y, -z)}, "residual ghost")
    return len(p.lines), len(p.words)


def cycle_check(res, x, y, z):
    check(res == {word(x, -y), word(y, -z), word(z, -x),
                  word(-x, -y, -z), word(x, y, z)}, "wrong cycle")
    pairs = [w for w in res if len(w) == 2]
    check(models(pairs, (x, y, z)) == {word(x, y, z), word(-x, -y, -z)},
          "binary backbone")
    check(not models(res, (x, y, z)) and not peel(res)[2], "cycle stall")
    for v in values((x,)):
        reverse(res, v, peel(res, v)[1])


def protected(cycle=False):
    # Three core bits, one switch per pair and one split bit per flag.
    p = Proof(14 if cycle else 16)
    x, y, z = map(p.sign, p.bits[:3])
    pairs = ((-x, y), (-y, z), (-z, x)) if cycle else (
        (x, y), (x, -y), (-x, y), (-y, -z))
    split = iter(p.bits[3+len(pairs):])
    flags = []

    def lemma(mask):
        b = next(split)
        u = p.given(mask | b)
        v = p.given(mask | (p.full ^ b))
        flags.append(p.sign(mask))
        return p.infer((flags[-1],), u, v)

    lines = []
    for switch, pair in zip(p.bits[3:], pairs):
        h = lemma(p.full ^ switch)
        c = lemma(switch | p.clause(pair))
        lines.append(p.infer(pair, h, c))
    if cycle:
        a, b, c = lines
        plus = lemma(p.clause((x, y, z)))
        minus = lemma(p.clause((-x, -y, -z)))
        pos = p.infer((x, y), plus, c)
        neg = p.infer((-x, -y), minus, b)
        mid = p.infer((x, -y), b, c)
        t = p.infer((x,), mid, pos)
        f = p.infer((-x,), a, neg)
        p.infer((), t, f)
        p.closed()
        genuine(p, word(flags[-2], -x, -y, -z))
        genuine(p, word(flags[-1], x, y, z))
        test = cycle_check
    else:
        g = lemma(p.clause((-x, -y, z)))
        finish(p, lines, x, y, z, g)
        genuine(p, word(flags[-1], x, y, -z))
        test = inspect
    fixed, _, ok = peel(p.words)
    check(not ok and fixed == word(*flags, *p.inputs), "flag assignment")
    test(clean(p.words, fixed), x, y, z)
    pair_model(p, (*fixed, x, y, z if cycle else -z))
    # Full saturation through arity four before deleting any fixed literals.
    # Words inconsistent with fixed can never be active.
    residual = set()
    count = 0
    inputs = [p.truth(t) for t in p.inputs]
    for d in range(4):
        for active in combinations((x, y, z), d):
            for v in values(active):
                for j in range(5 - d):
                    for pre in combinations(fixed, j):
                        count += 1
                        mask = p.conjunction(v.union(pre))
                        if not mask or any(not (mask & c) for c in inputs):
                            residual.add(v)
    test(residual, x, y, z)
    reject("wrong cycle" if cycle else "wrong core", test,
           residual | {word(x, y)}, x, y, z)
    return len(p.lines), len(p.atoms), count, len(residual)


def chain(n):
    p = Proof(4 * n + 1)
    u = [p.sign(b) for b in p.bits[:n+1]]
    j = p.given(p.truth(u[0]))
    end = p.given(p.truth(-u[-1]))
    want = {word(-u[0]), word(u[-1])}
    triples = []
    for i in range(n):
        x, y, z = map(p.sign, p.bits[n+1+3*i:n+4+3*i])
        triples.append((x, y, z))
        a, b = u[i], u[i+1]
        packet = [(-a, x, y), (-a, x, -y), (-a, -x, y),
                  (-x, -y, z), (-y, -z, b)]
        want.update(word(*(-t for t in line)) for line in packet)
        inputs = [p.given(p.clause(line)) for line in packet]
        f, g, h = (p.infer(line[1:], j, src)
                   for line, src in zip(packet[:3], inputs))
        i1 = p.infer((x,), f, g)
        i2 = p.infer((y,), h, i1)
        mid = p.infer((-y, z), inputs[3], i1)
        i3 = p.infer((z,), mid, i2)
        out = p.infer((-z, b), inputs[4], i2)
        j = p.infer((b,), out, i3)
    p.infer((), j, end)
    p.closed()
    # Leave the two endpoint units in the projected presentation.
    ws = clean(p.words, word(*p.inputs[2:]))
    check(ws == want, "unexpected chain clauses")
    for i, block in enumerate(triples):
        fixed = word(*(v if j <= i else -v for j, v in enumerate(u)))
        for j, triple in enumerate(triples):
            if i != j:
                fixed = fixed.union(t if j < i else -t for t in triple)
        check(clean(ws, fixed) == core(*block), "bad stall cut")
    gs = [b[0] for b in triples]
    for v in values(gs):
        check(peel(ws, v)[2], "chain upper")
    if n <= 3:
        check(len(guards(ws)) == len(guards(ws, hybrid=True)) == n, "chain minimum")
    # Logical one-assumption replay after each previously learned unit.
    known = word(u[0])
    for i, (x, y, z) in enumerate(triples):
        check(peel(ws, known | {-x})[2], "failed literal")
        # Check the row cover for each of the four learned facts directly.
        a, b = u[i], u[i+1]
        for target, reasons in [
                (x, [word(-a), word(a, -x, -y), word(a, -x, y)]),
                (y, [word(-a), word(-x), word(a, x, -y)]),
                (z, [word(-x), word(-y), word(x, y, -z)]),
                (b, [word(-y), word(-z), word(y, z, -b)])]:
            check(all(w in ws or (len(w) == 1 and -next(iter(w)) in known)
                      for w in reasons), "unpaid chain reason")
            for v in values((a, x, y, z, b)):
                check(target in v or any(w <= v for w in reasons), "chain hole")
            known = known | {target}
    return n, len(p.lines), len(ws)


def sp():
    # x_i OR +/-h_i, and not all x_i. Enumerate fractional witnesses for
    # all proper subsets of the final store. The two slacks sum to 2x_i-1.
    half = Fraction(1, 2)
    # Two fixed ones and one half violate the plain ternary clause LP.
    # Split the last clause with a private bit. Both slacks use 1/2.
    def lp(x, h, v, split=True):
        return (all(0 <= b <= 1 for b in (*x, *h, v))
                and all(a + t >= 1 and a >= t for a, t in zip(x, h))
                and (3 - sum(x) + (min(v, 1-v) if split else 0) >= 1))

    h = (half,) * 3
    for omitted in range(3):
        x = tuple(half if i == omitted else 1 for i in range(3))
        check(lp(x, h, half) and not lp(x, h, half, False), "proper substore")
    def require_proper(split):
        check(all(lp(tuple(half if i == omit else 1 for i in range(3)),
                     h, half, split) for omit in range(3)), "LP shortcut")
    require_proper(True)
    reject("LP shortcut", require_proper, False)
    # Last split siblings: U+v-1, U-v, U=sum(1-x); add twice each store slack.
    for point in product((0, half, 1), repeat=7):
        x, h, v = point[:3], point[3:6], point[6]
        u = 3 - sum(x)
        check((u + v - 1) + (u - v) + 2 * sum(t - 1 for t in x) == -1,
              "last Farkas")
        for t, a in zip(x, h):
            check((t+a-1) + (t-a) - 2*t == -1, "unit Farkas")
        check(not lp(x, h, v) or (min(x) >= half and u >= half), "LP bound")
    ws = [word(-1), word(-2), word(-3), word(1, 2, 3)]
    reverse(ws, word(), peel(ws)[1])
    return 3**7


def first_orders(points, demand):
    # Height coloring of the two-coordinate conflict order.
    levels = {}
    for x, b in sorted(demand, key=lambda e: points[e[0]][0]):
        levels[x, b] = 1 + max((level for (z, c), level in levels.items()
                                if points[z][0] <= b[0] and points[x][1] <= c[1]),
                               default=0)
    return max(levels.values(), default=0)


def matching():
    # Independent set-cover oracle over all row orders, including every
    # subdemand of every three-row wedge with cuts in {0,1,2}.
    hist = Counter()
    for order in permutations((1, 2, 3)):
        pts = list(zip((1, 2, 3), order))
        cols = list(product(range(3), repeat=2))
        rel = {(i, b) for i, (x, y) in enumerate(pts) for b in cols
               if x > b[0] and y > b[1]}
        edges = sorted(rel)
        covers = []
        for perm in permutations(range(3)):
            mask = 0
            for b in cols:
                for i in perm:
                    if (i, b) not in rel:
                        break
                    mask |= 1 << edges.index((i, b))
            covers.append(mask)
        unions = [{0}]
        for _ in range(3):
            unions.append({a | b for a in unions[-1] for b in covers})
        for d in range(1 << len(edges)):
            want = next(n for n, family in enumerate(unions)
                        if any(d & c == d for c in family))
            got = first_orders(pts, [e for i, e in enumerate(edges) if d >> i & 1])
            check(got == want, "matching price")
            hist[got] += 1
    return sorted(hist.items())


def route(width, threshold, skip=False, loose=False):
    """Four wires, commuting bit layers 0,1,0, a forced diagnostic entrance."""
    bands = list(product((0, 1), repeat=4))
    colors = [0, 2, 0, 2]
    bits = [0, 0, 1, 0]
    demand = {(layer, i): set() for layer in range(4) for i in range(4)}
    for switches, x, y in product(bands, range(width), range(width)):
        e = x-y

        def mask(layer, i):
            return colors[layer] + (i >> bits[layer] & 1)

        def has(layer, i):
            c = mask(layer, i)
            slack = 1 + sum(switches) - 2 * switches[c]
            return abs(e) <= width * slack

        def send(layer, choices):
            i = next(i for i in choices if not switches[mask(layer, i)]
                     or sum(switches) != 1)
            check(has(layer, i), "illegal routing")
            demand[layer, i].add(((switches, x), y))

        # Assign *all* successes of the diagnostic states, even off their
        # arrival paths. Their three exit rays are covered by the first pair.
        if y >= threshold or e < 0 or e > 0:
            send(0, (0, 1))
        if y < threshold and e >= 0 and e <= 0:
            check(has(2, 0), "missing diagnostic")
            if not skip or switches[0] == 0:
                demand[2, 0].add(((switches, x), y))
        if y < threshold and e == 0:
            check(((switches, x), y) in demand[2, 0], "lost arrival")
        for layer, i in product(range(3), range(4)):
            if has(layer, i):
                send(layer+1, (i, i ^ (1 << bits[layer+1])))
        # Close the last masks by the all-zero fault or a negative unit.
        # One violated OR or the first failed unit in a suffix search.
        fault = 0 if not sum(switches) else 1 + switches.index(1)
        check((not any(switches)) if fault == 0 else switches[fault-1] == 1,
              "uncovered exit")

    prices = []
    for (layer, i), pairs in demand.items():
        c = colors[layer] + (i >> bits[layer] & 1)
        rows = list(product(bands, range(width)))
        points = [(width*(1 + sum(b)-2*b[c]) + x + 1,
                   width*(1 + sum(b)-2*b[c]) - x + 1) for b, x in rows]
        edges = [(rows.index(row), (y, -y)) for row, y in pairs]
        check(all(points[j][0] > b[0] and points[j][1] > b[1]
                  for j, b in edges), "outside wedge")
        price = first_orders(points, edges)
        check(price == (threshold if (layer, i) == (2, 0)
                        else int(bool(edges))), "diagnostic price")
        prices.append(price)
        private = tuple(int(v == c) for v in range(4))
        diagonal = [(rows.index((private, x)), (x, -x)) for x in range(width)]
        check(first_orders(points, diagonal) == width, "full diagonal")
        if loose and layer == 2 and i == 0:
            check(price >= width, "charged optional edges")
    return width, threshold, sum(prices)


def sweep(order, old, early=False):
    # Small prefix experiment for k=3, r=2. Test every pattern for spread.
    patterns = [p for d in range(4) for I in combinations(range(3), d)
                for p in product(*[[(i, j) for j in range(3)] for i in I])]
    seen, seeds, offers = [], [], []
    for row in order:
        if row in old:
            continue
        seen.append(row)
        for q in patterns:
            if len(q) == 3 or not all(row[i] == j for i, j in q):
                continue
            pool = [x for x in seen if all(x[i] == j for i, j in q)]
            if len(pool) < 2:
                continue
            if any(2**len(t)*sum(all(x[i] == j for i, j in t) for x in pool)
                   > len(pool) for t in patterns if t and
                   not set(i for i, _ in q).intersection(i for i, _ in t)):
                continue
            offers.append((row, q, pool))
            break
        else:
            seeds.append(row)
            if early:
                seen.pop()
    check(len(seeds) <= 8, "early deletion")
    for row, q, pool in offers:
        check(all(x not in old and order.index(x) <= order.index(row)
                  for x in pool), "late pool")
    return seeds


def rounding(n, d, lose=False):
    size = max(1, n // (8*d))
    worst = 0
    for cut in range(n+1):
        lo = cut // size * size
        hi = lo if size == 1 else min(lo+size, n)
        if lose:
            hi = lo
        check(all((i < lo) == (i < cut) for i in range(n) if not lo <= i < hi),
              "unpaid guard band")
        worst = max(worst, hi-lo)
    check(8*d*worst <= n and 1 + n // size <= 16*d + 1, "coarse guard budget")


def quota(p, b, advice, log_count, lists_log, cut_log):
    check(16*advice <= p, "advice budget")
    check(16*(b+1)*log_count <= p, "bundle budget")
    check(lists_log + 2 <= cut_log, "seed budget")


def budgets():
    cases = 0
    for h, a in product((128, 256, 512), (16, 24, 32)):
        q = 1 << h
        k, H = q+1, h+1
        for b, d in ((2, 0), (6, k*h), (q**3, 0), (q**(a-4), 0)):
            r = (1 << 26) * a * (b + (H if d else 1)) * q*q * H*H
            p = (r//64)//(256*q*H)
            check(r < q**a and p == 4096*a*(b + (H if d else 1))*q*H,
                  "spread exponent")
            # floor(log(m/r)) for r not a power of two.
            cut = (a*h - (r-1).bit_length())*k
            cnt = 16*a*k*H
            adv = d*(16*d).bit_length()
            # Allow a factor q^(k/2) of slack, including all fixed polynomials.
            L = cut - d - k*h//2
            check(L > 0, "empty size range")
            quota(p, b, adv, cnt, L+d+k*h//4, cut)
            cases += 1
    reject("advice budget", quota, 1024, 2, 65, 1, 0, 5)
    reject("bundle budget", quota, 1024, 2, 1, 22, 0, 5)
    reject("seed budget", quota, 1024, 2, 1, 1, 4, 5)
    return cases


def fragments():
    # Conditioned labels have distinct prescribed cells. Check the exact
    # one-cell replacement comparison, including all fixed contexts.
    families = [((0, 0), (1, 1)), ((0, 1), (2, 0)), ((1, 0), (2, 1))]
    def score(sets):
        return int(any(all(c in sets[i] for i, c in f) for f in families))
    subsets = [set(), {0}, {1}, {0, 1}]
    totals = []
    for t in range(4):
        cases = list(product(*([subsets[1:3]]*t + [subsets]*(3-t))))
        totals.append(Fraction(sum(map(score, cases)), len(cases)))
        if t < 3:
            for a, b in product(subsets, repeat=2):
                def count(options):
                    return Fraction(sum(score([a, b][:t]+[s]+[a, b][t:])
                                        for s in options), len(options))
                check(count(subsets) <= count(subsets[1:3]), "cell replacement")
    def legal(f):
        check(len({i for i, _ in f}) == len(f), "two colors at a cell")
    for f in families:
        legal(f)
    reject("two colors at a cell", legal, ((0, 0), (0, 1)))
    return totals


def column_replay():
    # Three distinct successful columns need mutually incompatible orders
    # of the three singleton facts. Copying by round accepts all.
    cases = []
    for i in range(3):
        a, b, c = [1 + (j+i) % 3 for j in range(3)]
        ws = [word(-a), word(a, -b), word(b, -c), word(c, b, a)]
        fixed, trace, ok = peel(ws)
        check(ok, "column stall")
        reverse(ws, word(), trace)
        cases.append(ws)
    def replay(ws, slots):
        seen = word()
        for t in slots:
            if any(-t in w and w - {-t} <= seen for w in ws):
                seen = seen | {t}
        return any(w <= seen for w in ws)
    check(not any(all(replay(ws, order) for ws in cases)
                  for order in permutations((1, 2, 3))), "merged slots")
    check(all(replay(ws, (1, 2, 3)*3) for ws in cases), "missing slots")
    return len(cases)


def main():
    print("trees", gates())
    print("minimum", minimal())
    print("semantic", real_triple(), protected(), protected(True))
    print("chains", [chain(n) for n in range(1, 5)])
    print("SP", sp())
    print("wedge", matching())
    print("network", [route(5, d) for d in (1, 2, 4, 5)])
    reject("lost arrival", route, 4, 2, True)
    reject("charged optional edges", route, 4, 2, False, True)
    rows = list(product(range(3), repeat=3))
    old = sweep(rows, [])
    print("seeds", len(old), len(sweep(rows[::-1], old)))
    reject("early deletion", sweep, rows, [], True)
    for n in (8, 81, 256):
        for d in (1, 2, 5, 10):
            rounding(n, d)
    reject("unpaid guard band", rounding, 81, 2, True)
    print("columns", column_replay(), fragments())
    print("budgets", budgets())
    print("mutants", len(rejected), len(set(rejected)))
    print("PASS seam 52N")


if __name__ == "__main__":
    main()
