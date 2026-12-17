"""Seam 32C. Finite tests, including negative controls. No project imports."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

if not __debug__:
    raise RuntimeError("These certificates require a non-optimized interpreter.")


def check(ok, msg="certificate mismatch"):
    if not ok:
        raise RuntimeError(msg)


rng = Random(320032)


def words(n):
    return range(1 << n)


def bit(x, i):
    return x >> i & 1


def parity(x):
    return x.bit_count() & 1


def pack(xs):
    return sum(x << i for i, x in enumerate(xs))


def ceil_log(n):
    return (n - 1).bit_length()


def masks(n, k):
    for inds in combinations(range(n), k):
        yield sum(1 << i for i in inds)


def split(word, h):
    return word >> h, word % (1 << h)


def history_tests():
    counts = Counter()
    for h in (1, 2):
        tables = list(product(words(2*h), repeat=1 << h)) if h == 1 else [
            (0, 1, 2, 3), (0, 0, 1, 1), (2, 0, 1, 2), (0, 1, 0, 3), (2, 1, 0, 3)]
        height = h + 2
        size = 1 << height
        for table in tables:
            actual = {}
            for j in range(size):
                i = size + j
                actual[i] = split(j // 2, h)[j % 2]
                while i % 2:
                    i //= 2
                    y = actual[2*i] << h | actual[2*i+1]
                    if y not in table:
                        break
                    actual[i] = table.index(y)
                if i not in actual:
                    break
            stop = i
            check(y not in table)
            accepted = []
            for trial in range(1, size):
                roots = [2*trial, 2*trial+1]
                a = trial
                while a > 1:
                    if a & 1:
                        roots.append(a-1)
                    a //= 2
                for labels in product(words(h), repeat=len(roots)):
                    # Reconstruct by downward expansion, without the direct traversal.
                    forest = dict(zip(roots, labels))
                    failure = None
                    for node in range(2, 2*size):
                        if node not in forest:
                            continue
                        w = forest[node]
                        if node < size:
                            if table[w] in table[:w]:
                                failure = "smaller"
                                break
                            forest[2*node], forest[2*node+1] = split(table[w], h)
                        elif w != split((node-size)//2, h)[node % 2]:
                            failure = "leaf"
                            break
                    if failure is None and (labels[0] << h | labels[1]) in table:
                        failure = "preimage"
                    if failure:
                        counts[failure] += 1
                    else:
                        accepted.append((trial, forest))
            check(accepted == [(stop, actual)])
            counts["unique"] += 1
    check(min(counts[k] for k in ("preimage", "leaf", "smaller")) > 0)
    print("history", dict(counts))


def clause_tests():
    # Identifier 4..7 names a public dictionary cell. Two clauses per data wire.
    counts = Counter()
    for x, y, want in product(words(2), words(2), words(1)):
        clauses = [(4+i if parity(i) else -4-i,) for i in range(4)]
        for z, label in [(x, 1), (y, 2)]:
            clauses.extend([(4+z, -label), (-4-z, label)])
        for a, b in product(words(1), repeat=2):
            clauses.append((-1 if a else 1, -2 if b else 2, 3 if a & b else -3))
        clauses.append((3 if want else -3,))
        ok = [w for w in words(7) if all(any(bit(w, abs(i)-1) == (i > 0)
                                               for i in clause) for clause in clauses)]
        check(len(ok) == int((parity(x) & parity(y)) == want))
        counts[len(ok)] += 1
    print("packed CNF no/yes", counts[0], counts[1])


def match(graph, jobs):
    owner = {}

    def augment(i, seen):
        for j in graph[i]:
            if j not in seen:
                seen.add(j)
                if j not in owner or augment(owner[j], seen):
                    owner[j] = i
                    return True
        return False

    return owner if all(augment(i, set()) for i in jobs) else None


def synth(labels, width, low):
    # All functions on the low bits, followed by prefix tests and a sum of products.
    u = 1 << low
    m = len(labels)
    check(m % u == 0)
    functions = [[bit(w, i) for i in range(u)] for w in words(u)]
    codes = [[pack(bit(z, b) for z in labels[i:i+u]) for i in range(0, m, u)]
             for b in range(width)]
    return [pack(int(any(x//u == j and functions[v][x % u] for j, v in enumerate(cs)))
                 for cs in codes) for x in range(m)]


def batch_tests():
    good = bad = cases = aliases = labels = 0
    for ps in product(permutations(range(4)), repeat=2):
        g = [{p.index(i)//2 for p in ps} for i in range(4)]
        # SAT disjunct guesses the set and a deficient superset of its neighbors.
        witness = any(all(not bit(a, i) or all(bit(b, j) for j in g[i]) for i in range(4))
                      for a in words(4) if 0 < a.bit_count() <= 2
                      for b in words(2) if b.bit_count() < a.bit_count())
        fails = [pair for pair in combinations(range(4), 2) if match(g, pair) is None]
        check(witness == bool(fails))
        if witness:
            bad += 1
            continue
        good += 1
        if good % 23:
            continue
        buckets = [synth([i for p in ps for i in p[j*2:j*2+2]], 2, 1) for j in range(2)]
        for x, u, v in product(words(4), range(4), range(4)):
            addr = [u, v ^ bit(x, u)]
            aliases += int(addr[0] == addr[1])
            # Independent guessed answers, including wrong adaptive first answers.
            possible = set()
            for ans in words(2):
                queries = (u, v ^ bit(ans, 0))
                for a, b in product(*buckets):
                    selected = [(i, bit(x, i)) for i in (a, b)]
                    if all((i, bit(ans, j)) in selected for j, i in enumerate(queries)):
                        possible.add(ans)
            check(possible == {pack(bit(x, i) for i in addr)})
            cases += 1
    for k in range(3, 10):
        for _ in range(8):
            seq = [rng.randrange(1 << (k+2)) for _ in words(k)]
            check(synth(seq, k+2, min(3, k.bit_length()-1)) == seq)
            labels += len(seq)
    check(min(good, bad, cases, aliases) > 0)
    print("Hall good/bad, adaptive lists, repetitions, label entries", good, bad, cases, aliases, labels)


def gip(xs):
    z = xs[0]
    for x in xs[1:]:
        z &= x
    return parity(z)


def cylinder_tests():
    checked = proper = 0
    for p, m in ((2, 2), (3, 1), (3, 2), (4, 1)):
        grid = list(product(words(m), repeat=p))
        idx = [[sum(x << (m*i) for i, x in enumerate(row[:j]+row[j+1:]))
                for j in range(p)] for row in grid]
        w = 1 << (m*(p-1))
        choices = (product(words(w), repeat=p) if w*p <= 12 else
                   (tuple(rng.randrange(1 << w) for _ in range(p)) for _ in range(400)))
        # Actual box moment by corner multiplication on one column.
        moment = sum(prod((-1)**gip(tuple(bit(pair[j], bit(c, j)) for j in range(p)))
                          for c in words(p)) for pair in product(words(2), repeat=p))
        box = F(moment, 4**p)
        check(box == 1-F(2, 1 << p))
        for dims in choices:
            sub = [row for row, inds in zip(grid, idx)
                   if all(bit(a, i) for a, i in zip(dims, inds))]
            corr = F(sum((-1)**gip(row) for row in sub), len(grid))
            check(abs(corr)**(1 << p) <= box**m)
            checked += 1
            proper += int(len(sub) > 1 and len(set(map(gip, sub))) == 1)
    # Full-dimensional syndrome and a missing column mutation.
    columns = (1, 2, 3, 1, 2, 3)
    check(min(sum(parity(c & mask) for c in columns) for mask in range(1, 4)) == 4)
    runs = 0
    for x, y, z in product(words(6), repeat=3):
        value = 0
        for j, c in enumerate(columns):
            if bit(x & y & z, j):
                value ^= c
        for mask in (1, 2, 3):
            keep = pack(parity(c & mask) for c in columns)
            check(parity(value & mask) == gip((x & keep, y, z)))
        runs += 1
    broken = tuple(c & 1 for c in columns)
    image = {pack(parity(w & pack(bit(c, i) for c in broken)) for i in (0, 1))
             for w in words(len(columns))}
    check(image == {0, 1} and 2 not in image)
    check(proper > 0)
    print("cylinders, monochromatic, syndrome rows", checked, proper, runs)


def crossing_tests():
    # Two mobile heads, three blocks of two bits separated by five public cells.
    # An epoch can look at two private blocks at once. A choice at step zero
    # persists only in the actual configuration.
    slots = {7*j+i: (j, i) for j in range(3) for i in range(2)}
    starts = (0, 0, 0, 0)  # positions, state, committed control
    period, limit = 3, 33

    def advance(c, row, t, choice, reads):
        a, b, state, mode = c
        if not t:
            mode = choice

        def read(pos):
            if pos not in slots:
                return 0
            j, i = slots[pos]
            check(row[j] is not None, "omitted block reached")
            reads.add(j)
            return bit(row[j], i)

        x, y = read(a), read(b)
        state = ((state << 1) ^ (state >> 1) ^ x ^ (3*y) ^ (x & y) ^ mode) & 3
        da = 1 if t < 15 else -1
        db = 1 if 7+mode <= t < 22+mode else (-1 if t >= 22+mode else 0)
        if t in (2, 10, 18) and (state & 1):
            db = 0
        return min(15, max(0, a+da)), min(15, max(0, b+db)), state, mode

    points = list(product(words(2), repeat=3))
    groups = defaultdict(set)
    handovers = joint = 0
    for row, choice in product(points, words(1)):
        c, tr, used = starts, [starts], set()
        for t in range(limit):
            c = advance(c, row, t, choice, used)
            if (t+1) % period == 0:
                check(len(used) <= 2)
                joint += int(len(used) == 2)
                tr.append(c)
                used.clear()
        groups[tuple(tr)].add(row)
    accepted, wrong = set(), 0
    for tr, truth in groups.items():
        constraints = []
        last = None
        for e, (start, end) in enumerate(zip(tr, tr[1:])):
            # Choose the missing party from the *starting positions* alone.
            reach = {j for pos, (j, _) in slots.items()
                     if min(abs(pos-start[0]), abs(pos-start[1])) < period}
            missing = min(set(range(3)) - reach)
            handovers += int(last is not None and last != missing)
            last = missing
            table = set()
            for pair, choice in product(product(words(2), repeat=2), words(1)):
                row = pair[:missing]+(None,)+pair[missing:]
                c = start
                feasible = True
                for t in range(e*period, (e+1)*period):
                    if any(pos in slots and slots[pos][0] == missing for pos in c[:2]):
                        feasible = False
                        break
                    c = advance(c, row, t, choice, set())
                if feasible and c == end:
                    table.add(pair)
            constraints.append((missing, table))
        replay = {row for row in points if all(row[:j]+row[j+1:] in tb for j, tb in constraints)}
        check(replay == truth)
        if tr[-1][2] == 3:
            accepted.update(replay)
            relaxed = {row for row in points if all(row[:j]+row[j+1:] in tb
                                                    for j, tb in constraints if j == 0)}
            wrong += len(relaxed - replay)
    check(0 < len(accepted) < len(points) and min(handovers, joint, wrong) > 0)
    print("crossing traces, changes, two-block epochs, accept, relaxed leaks",
          len(groups), handovers, joint, len(accepted), wrong)


def forest_tests():
    n = 8
    # Four compulsory pairs plus adaptive cross reads. The latter depend on
    # the state at the checkpoint, which is also checked on local replay.
    def epoch(x, j, state):
        a, b = 2*j, 2*j+1
        v = bit(x, a) ^ bit(x, b)
        d = (b + 1 + 2*state) % n if bit(x, a) else a
        return state ^ (v & bit(x, d)), (1 << a) | (1 << b) | (1 << d)

    traces = defaultdict(set)
    for x in words(n):
        t = [0]
        for j in range(4):
            t.append(epoch(x, j, t[-1])[0])
        traces[tuple(t)].add(x)
    groups = mixed = unstable = 0
    for t, points in traces.items():
        reads = {x: [epoch(x, j, t[j])[1] for j in range(4)] for x in words(n)}
        check(points == {x for x in words(n)
                         if all(epoch(x, j, t[j])[0] == t[j+1] for j in range(4))})
        for colors in product(range(3), repeat=4):
            if not (1 in colors and 2 in colors):
                continue
            def cores(x):
                result = []
                for c in (1, 2):
                    remaining = (1 << n)-1
                    for j in range(4):
                        if colors[j] != c:
                            remaining &= ~reads[x][j]
                    result.append(remaining)
                return result

            parts = defaultdict(set)
            stems = defaultdict(set)
            for x in points:
                a, b = cores(x)
                check(not a & b)
                parts[a, b, x & ~(a | b)].add(x)
                stems[a, x & ~a].add(b)
            unstable += sum(len(opts) > 1 for opts in stems.values())
            for (a, b, outside), sub in parts.items():
                l, r = {x & a for x in sub}, {x & b for x in sub}
                check({x | y | outside for x in l for y in r} == sub)
                mixed += int(min(len(l), len(r)) > 1)
                groups += 1
    check(mixed and unstable)
    # Verify the dominant multiplicity and expected numbers of bad positions.
    balances = 0
    for k in range(3, 10):
        q = F(1, 4*k)
        for _ in range(48):
            freq = Counter(rng.randrange(1, 2*k) for _ in range(40))
            freq[k//2] += 30
            def winner(a):
                return max(sorted(freq), key=lambda h: freq[h]*q**(a*h))
            b = next(a for a in range(2, 2*k+1) if winner(a-1) == winner(a) == winner(a+1))
            j = winner(b)
            mu = sum(v*q**(h*b) for h, v in freq.items())
            bad = sum(v*q**(h*b) for h, v in freq.items() if h != j)
            extra = sum(v*q**(h*b)*comb(h, j) for h, v in freq.items() if h > j)
            check(bad <= 4*q*mu and extra <= 2*k*q*mu and j <= k)
            balances += 1
    print("forest traces, rectangles, two varying legs, changing cores, scales",
          len(traces), groups, mixed, unstable, balances)


def restore(source, live):
    original, width = len(source), live.bit_count()
    while True:
        subset = live
        while subset:
            w, m = Counter(x & subset for x in source).most_common(1)[0]
            if (m**8 << (7*subset.bit_count())) > len(source)**8:
                source = [x for x in source if x & subset == w]
                live ^= subset
                break
            subset = (subset-1) & live
        if not subset:
            break
    fixed = width-live.bit_count()
    check(original**8 << fixed <= 1 << (8*width))
    check(len(source)**8 << (7*fixed) >= original**8)
    return source, live


def thin_tests():
    # Three varying word bits on each of two overlapping identifier sets.
    splits = images = damaged = 0
    for _ in range(240):
        p = list(range(12))
        rng.shuffle(p)
        left, right = p[:6], p[6:]
        src = [[sum(bit(x, j) << i for j, i in enumerate(leg)) for x in words(6)
                if rng.randrange(4)] for leg in (left, right)]
        a, b = [{i//2 for i in leg} for leg in (left, right)]
        cut = max(words(6), key=lambda u: min(len(a & {i for i in range(6) if bit(u, i)}),
                                              len(b & {i for i in range(6) if not bit(u, i)})))
        for j, leg in enumerate((left, right)):
            free = sum(1 << i for i in leg if bit(cut, i//2) == 1-j)
            check(free)
            v, ct = Counter(x & ~free for x in src[j]).most_common(1)[0]
            check((ct << (6-free.bit_count())) >= len(src[j]))
            img = {pack(parity(x & free & (3 << (2*i))) for i in range(6))
                   for x in src[j] if x & ~free == v}
            live = pack(int(bool(free & (3 << (2*i)))) for i in range(6))
            check(len(img) << (free.bit_count()-live.bit_count()) >= ct)
            _, remaining = restore(list(img), live)
            damaged += (live ^ remaining).bit_count()
            images += len(img)
        splits += 1
    # Walsh inversion with uncontrolled local signs and correlations. The
    # two free legs have EVEN parity, so no conditional independence is used.
    comp = hits = 0
    src = [x for x in words(8) if not parity(x)]
    keep, live = restore(src, 255)
    check(len(keep) == 128 and live == 255)
    for _ in range(16):
        a = rng.choice(list(masks(8, 4)))
        def local(x, y):
            return (bit(x, 4)*bit(x, 5) ^ bit(y, 6)) + 2*(bit(y, 0)*bit(y, 1) ^ bit(x, 2))
        hist = Counter((parity(x & y & a) + 2*parity(x & y & ~a)) ^ local(x, y)
                       for x, y in product(src, repeat=2))
        moment = [sum((-1)**parity(z & c)*hist[z] for z in words(2)) for c in words(2)]
        for c in range(1, 4):
            d = 4*c.bit_count()
            check(abs(F(moment[c], len(src)**2))**8 * (1 << (3*d)) <= 1)
            comp += 1
        for y in words(2):
            check(sum((-1)**parity(y & c)*moment[c] for c in words(2)) == 4*hist[y] > 0)
            hits += 1
    check(damaged)
    print("word splits, parity images, fixed, signed Walsh, targets", splits, images, damaged, comp, hits)


def sparse_tests():
    # Two independently sampled affine maps on a row and a pin, with a
    # random offset. Witness an injective combined list and both orientations.
    maps = []
    for a, b, c in product(words(3), repeat=3):
        maps.append((c, a ^ c, b ^ c, a ^ b ^ c))
    for i, j in combinations(range(4), 2):
        check(Counter((m[i], m[j]) for m in maps) == {pair: 8 for pair in product(words(3), repeat=2)})
    seen = Counter()
    for l, r in product(maps, repeat=2):
        if len(set(l+r)) < 8:
            seen["collision"] += 1
            continue
        pairs = [(a, b) for a, b in zip(l, r) if (a < 3 and b >= 5) or (b < 3 and a >= 5)]
        if not all(any((l[i], r[i]) in pairs for i in [j, j+1]) for j in [0, 2]):
            seen["miss"] += 1
            continue
        seen["hit"] += 1
        def decoded(x):
            return pack(sum(bit(x, l[i]) & bit(x, r[i]) for i in [j, j+1]) % 2 for j in [0, 2])
        if seen["hit"] <= 40:
            for bg in words(2):
                check({decoded(x | bg << 3 | y << 5) for x, y in product(words(3), repeat=2)}
                      == set(words(2)))
    check(len(seen) == 3)
    print("affine layouts", dict(seen))


def escape_tests():
    count = 0
    for p in range(2, 5):
        for m in range(1, 5):
            for row in product(words(m), repeat=p):
                acc = 0
                # Same read-once schedule at every scale. Accumulate a column,
                # then combine, never retaining the column.
                for i in range(m):
                    cur = 1
                    for x in row:
                        cur &= bit(x, i)
                    acc ^= cur
                check(acc == gip(row))
                count += 1
    # A short transcript for equality may not use fewer than all diagonal leaves.
    cuts = 0
    for n in range(1, 8):
        def equality_bp(x, y):
            state = 0
            for j in range(n):
                state = (state & 2) | bit(x, j)
                state = (state & 2) | ((state & 1) ^ bit(y, j)) << 1
            return state == 0
        diag = [x for x in words(n) if equality_bp(x, x)]
        check(len(diag) == 1 << n)
        for u, v in combinations(diag, 2):
            check(not equality_bp(u, v) and not equality_bp(v, u))
            cuts += 1
    # Every window sees every party, even after arbitrary dyadic regrouping.
    seq = list(range(4))*32
    windows = 0
    for length in [4, 8, 16, 32, 64, 128]:
        for i in range(len(seq)-length+1):
            check(set(seq[i:i+length]) == set(range(4)))
            windows += 1
    print("random access GIP, diagonal cross errors, full windows", count, cuts, windows)


def translation_tests():
    # Two rows, two pairs per row. Each independent offset is XORed with
    # the row address. Test the exact per-row hit distribution before rejecting collisions.
    dist = [Counter(), Counter()]
    count = 0
    for offs in product(words(3), repeat=4):
        pools = [[o ^ i for o in offs] for i in (0, 1)]
        got = []
        for i, pool in enumerate(pools):
            v = sum(a < 3 and b >= 5 for a, b in zip(pool[::2], pool[1::2]))
            dist[i][v] += 1
            got.append(v)
        if len(set(pools[0]+pools[1])) == 8 and min(got):
            count += 1
    for d in dist:
        for j in range(3):
            check(F(d[j], 8**4) == comb(2, j)*F(9, 64)**j*F(55, 64)**(2-j))
    check(count > 0)
    print("independently translated layouts hitting both rows", count)


def selector(data, mask, p):
    keep = [v for j, v in enumerate(data) if bit(mask, j)]
    if not keep or len(keep) % p:
        return 0
    m = len(keep)//p
    return sum(prod(keep[j*m+i] for j in range(p)) for i in range(m)) % 2


def coloring_tests():
    # Pieces are arbitrary raw incidence sets. Test the exact random-coloring
    # moments and the induced simultaneous restriction on the selector.
    examples = [(2, [[0, 1], [1, 2], [3, 4], [5, 6], [0, 6]]),
                (3, [[0, 3], [1, 4], [2, 5], [3, 6], [4, 7], [5, 8]]),
                (3, [[0, 4], [1, 5], [2, 6], [3, 7], [0, 8], [6, 9], [5, 10], [2, 11]])]
    vectors = successes = restrictions = 0
    for p, pieces in examples:
        n = max(map(max, pieces))+1
        inc = [{i for i, block in enumerate(pieces) if x in block} for x in range(n)]
        chunks = [list(range(n*j//p, n*(j+1)//p)) for j in range(p)]
        lengths = [Counter() for _ in chunks]
        for labels in product(range(p), repeat=len(pieces)):
            cols = [[i for i in group if all(labels[v] != j for v in inc[i])]
                    for j, group in enumerate(chunks)]
            vectors += 1
            for hist, col in zip(lengths, cols):
                hist[len(col)] += 1
            m = min(map(len, cols))
            if not m:
                continue
            successes += 1
            chosen = [cells[:m] for cells in cols]
            check(all(set(chosen[c]).isdisjoint(piece) for c, piece in zip(labels, pieces)))
            mask = sum(1 << x for col in chosen for x in col)
            for _ in range(3):
                data = [rng.randrange(2) for _ in range(n)]
                check(selector(data, mask, p) == gip([pack(data[x] for x in col) for col in chosen]))
                restrictions += 1
        for chunk, hist in zip(chunks, lengths):
            mu = sum(F(p-1, p)**len(inc[i]) for i in chunk)
            check(sum(a*v for a, v in hist.items()) == mu * sum(hist.values()))
            var = sum((a-mu)**2*v for a, v in hist.items())/sum(hist.values())
            check(var <= (1+max(map(len, inc))*max(map(len, pieces)))*mu)
    check(0 < successes < vectors)
    print("piece colorings, successful choices, selector restrictions", vectors, successes, restrictions)


def graph_eval(gates, x, oracle):
    values = {}
    for v, (fun, pins) in enumerate(gates):
        values[v] = gate(fun, [bit(x, ~i) if i < 0 else values[i] for i in pins], oracle)
    return values


def gate(fun, args, oracle):
    if fun < 0:
        return bit(oracle[len(args)], pack(args))
    return bit(fun, pack(args))


def cut_tests():
    # One separator lookup, multiple uses on both sides, a further lookup
    # downstream, and a cut input carrying a raw bit. Components are assigned
    # to the missing side. Replay with guesses independently of direct values.
    gates = [(6, [-1, -2]), (8, [-3, -4]), (-1, [0, 1, -5]),
             (6, [2, 0]), (-1, [3, 2, -2]), (7, [2, 1]), (6, [4, 5])]
    parts = [[0, 3, 4], [1, 5]]
    separators = [2, 6]
    errors = tested = rectangles = 0
    for oracle in ({3: w} for w in (0, 8, 105, 150, 171, 255)):
        for extra in words(1):
            by_data = defaultdict(list)
            for transcript in words(7):
                a, b, raw, z, left, right, out = (bit(transcript, i) for i in range(7))
                if z != gate(-1, [a, b, raw], oracle) or out != (left ^ right) or raw != extra:
                    continue
                sets = []
                for j, part in enumerate(parts):
                    allowed = []
                    for u in words(2):
                        val = {2: z}
                        for i in part:
                            fn, pins = gates[i]
                            val[i] = gate(fn, [bit(u, ~v-2*j) if v < 0 else val[v] for v in pins], oracle)
                        if val[part[0]] == (a, b)[j] and val[part[-1]] == (left, right)[j]:
                            allowed.append(u)
                    sets.append(allowed)
                if all(sets):
                    rectangles += 1
                for l, r in product(*sets):
                    by_data[l | r << 2 | extra << 4].append(out)
            for low in words(4):
                x = low | extra << 4
                actual = graph_eval(gates, x, oracle)
                check(by_data[x] == [actual[separators[-1]]])
                # Breaking the earlier check can change the ultimate bit.
                z = 1-actual[2]
                wrong = gate(-1, [z ^ actual[0], z, bit(x, 1)], oracle) ^ gate(7, [z, actual[1]], oracle)
                errors += int(wrong != actual[6])
                tested += 1
    check(errors)
    print("cut replay inputs, transcript rectangles, unchecked failures", tested, rectangles, errors)


def ancestor(i):
    return (i-1)//2


def lca(i, j):
    while i != j:
        if i > j:
            i = ancestor(i)
        else:
            j = ancestor(j)
    return i


def anchor_tests():
    # A complete binary bag tree. Each bag adds two gates. Both parent and
    # child edges occur, with acyclicity enforced by a separate topological order.
    count = reduced = constants = nonlocal_pins = repeated = reached = 0
    for _ in range(40):
        n, nodes = 9, 31
        order = list(range(2*nodes))
        rng.shuffle(order)
        at = [i//2 for i in order]
        bags = [{i for i, a in enumerate(at) if a == t or a == ancestor(t)} for t in range(nodes)]
        gates = []
        for v in range(len(order)):
            near = [w for w in range(v) if any(w in b and v in b for b in bags)]
            opts = near*5 + [~rng.randrange(n), ~rng.randrange(n)]
            fn = rng.choice([6, 8, 9, 14, -1, -1])
            gates.append((fn, [rng.choice(opts) for _ in range(2 if fn >= 0 else rng.randint(2, 5))]))
        oracle = {i: rng.getrandbits(1 << i) for i in range(2, 6)}
        for mask in rng.sample(list(masks(n, 3)), 10):
            bg = rng.randrange(1 << n) & ~mask
            marks = {at[-1]}
            active_raw = 0
            for v, (_, pins) in enumerate(gates):
                for w in pins:
                    if w < 0 and bit(mask, ~w):
                        marks.add(at[v])
                        active_raw += 1
            closure = marks | {lca(a, b) for a in marks for b in marks}
            check(len(closure) <= 2*len(marks)-1)
            core = set().union(*(bags[t] for t in closure))
            check(len(core) <= 8*(active_raw+1))
            # Find interfaces by traversing the actual undirected residual graph.
            adj = [set() for _ in gates]
            for v, (_, pins) in enumerate(gates):
                for w in pins:
                    if w >= 0:
                        adj[v].add(w)
                        adj[w].add(v)
            rest = set(range(len(gates)))-core
            while rest:
                part = {rest.pop()}
                todo = list(part)
                while todo:
                    for u in adj[todo.pop()] & rest:
                        rest.remove(u)
                        part.add(u)
                        todo.append(u)
                port = set().union(*(adj[v] for v in part)) & core
                check(len(port) <= 8)
                check(all(all(w >= 0 or not bit(mask, ~w) for w in gates[v][1]) for v in part))
            records = {}
            for v in sorted(core):
                pins = gates[v][1]
                rec = []
                for w in pins:
                    if w < 0 or w in core:
                        rec.append(w)
                        continue
                    cone, refs, pending = set(), set(), [w]
                    while pending:
                        i = pending.pop()
                        if i in core:
                            refs.add(i)
                        elif i >= 0 and i not in cone:
                            cone.add(i)
                            pending.extend(gates[i][1])
                    refs = sorted(refs)
                    check(len(refs) <= 8 and all(i < v for i in refs))
                    vals = []
                    for assignment in words(len(refs)):
                        signals = {i: bit(assignment, j) for j, i in enumerate(refs)}
                        for i in sorted(cone):
                            f, ins = gates[i]
                            signals[i] = gate(f, [bit(bg, ~u) if u < 0 else signals[u] for u in ins], oracle)
                        vals.append(signals[w])
                    rec.append((refs, pack(vals)))
                    reduced += 1
                    constants += int(len(set(vals)) == 1)
                    nonlocal_pins += int(len(set(vals)) == 2)
                records[v] = rec
            # Conservation includes active uses with repeats, even cancellations.
            active, fan = set(), Counter([len(gates)-1])
            merge = 0
            for v, (_, pins) in enumerate(gates):
                k = sum(bit(mask, ~w) if w < 0 else int(w in active) for w in pins)
                if k:
                    merge += k-1
                    active.add(v)
                fan.update(w for w in pins if w >= 0)
            check(merge + int(len(gates)-1 in active) == active_raw + sum(fan[v]-1 for v in active))
            reached += len(active)
            repeated += sum(max(0, fan[v]-1) for v in active)
            for u in masks_or_zero(mask):
                bits = {}
                for v, rec in records.items():
                    pins = []
                    for item in rec:
                        if isinstance(item, int):
                            pins.append(bit(bg | u, ~item) if item < 0 else bits[item])
                        else:
                            refs, table = item
                            pins.append(bit(table, pack(bits[i] for i in refs)))
                    bits[v] = gate(gates[v][0], pins, oracle)
                direct = graph_eval(gates, bg | u, oracle)
                check(all(direct[v] == b for v, b in bits.items()))
                count += 1
    check(min(constants, nonlocal_pins, repeated) > 0)
    print("anchor evaluations, transfers, constant, varying, reached, excess",
          count, reduced, constants, nonlocal_pins, reached, repeated)


def masks_or_zero(mask):
    i = mask
    while i:
        yield i
        i = (i-1) & mask
    yield 0


def splitter_tests():
    # All two-input codes on two distinct raws, composed with one three-pin
    # lookup. Split the large fibers by exact conditional expectations.
    n = 5
    cells = set()
    for a, b, c in permutations(range(n), 3):
        for code in words(4):
            for bg in words(1):
                yes = frozenset(x for x in words(n)
                                if gate(-1, [gate(code, [bit(x, a), bit(x, b)], {}),
                                             bit(x, c), bg], {3: 150}))
                for sub in (yes, frozenset(words(n))-yes):
                    if len(sub) >= 12:
                        cells.add(sub)

    def mass(fixed):
        total = F()
        for cell in cells:
            values = {fixed[x] for x in cell if x < len(fixed)}
            free = sum(x >= len(fixed) for x in cell)
            total += F(2-len(values), 1 << free)
        return total

    old = initial = mass([])
    check(0 < old < 1)
    bits = []
    for _ in words(n):
        choices = [mass(bits+[x]) for x in words(1)]
        check(sum(choices) == 2*old)
        old = min(choices)
        bits.append(choices.index(old))
    check(all(len({bits[x] for x in cell}) == 2 for cell in cells))
    print("splitter cells, initial mass", len(cells), initial)


def reuse_tests():
    # Prefix reuse with a second rail. Every pair of rungs forms a small bag.
    shared = trials = 0
    n = 12
    gates = []
    for j in range(n):
        gates.append((6, [~j, 2*j-2 if j else ~1]))
        gates.append((-1, [2*j, 2*j-1 if j else ~0, ~j]))
    for j in range(n-1):
        check(sum(p.count(2*j) for _, p in gates) == 2)
    for mask in masks(n, 3):
        shared += sum(bool(mask & ((1 << (j+1))-1 | 2)) for j in range(n-1))
    for x in words(n):
        p, q = bit(x, 1), bit(x, 0)
        for j in range(n):
            p ^= bit(x, j)
            q = bit(0x96, p + 2*q + 4*bit(x, j))
        check(graph_eval(gates, x, {3: 0x96})[2*n-1] == q)
        trials += 1
    check(shared > comb(n, 3)*n//2)

    # Enumerate the balanced cut cost of a path with one extra forward
    # edge per permutation arc. Replacing the permutation by identity is a
    # genuinely easier graph with the same number of raw and gate slots.
    def barrier(perm):
        t = len(perm)
        best = t
        for k in range((t+3)//4, t//2+1):
            for mask in masks(t, k):
                cost = sum(bit(mask, i) ^ bit(mask, i+1) for i in range(t-1))
                cost += sum(bit(mask, i) ^ bit(mask, j) for i, j in enumerate(perm))
                best = min(best, cost)
        return best
    a = barrier(list(range(14)))
    b = barrier([5, 11, 9, 7, 1, 13, 10, 12, 0, 4, 2, 8, 3, 6])
    check(a == 1 and b > 3)
    # A guessed bit stored after actual reads. An earlier stage already
    # touched a cell on the next bank. Never overwrite these commitments.
    fixed, logs, avoided = {}, [], 0
    for n in range(2, 9):
        r = 4*n
        rows = []
        for i in words(n):
            reads = [(4*(n+1), i), (r, (i+1) % (1 << n)), (r, i ^ 1)]
            vals = [fixed.setdefault(key, parity(key[0]+key[1])) for key in reads]
            rows.append((reads, vals, sum(vals) % 2))
        bank = next(j for j in words(r-n) if all((r, j << n | i) not in fixed for i in words(n)))
        avoided += bank
        for i, (reads, vals, ans) in enumerate(rows):
            key = (r, bank << n | i)
            fixed[key] = ans
            logs.append((reads, vals, key))
    for reads, vals, key in logs:
        check([fixed[u] for u in reads] == vals and fixed[key] == sum(vals) % 2)
    check(avoided and len(set(fixed.values())) == 2)
    print("ladder rows, reached shares, path/permutation cuts, long bank rows",
          trials, shared, a, b, len(logs))


def budgets():
    # Logarithmic budgets, with rational slack. All tests in the main
    # column use worst-case exponents or integer upper bounds.
    passing = failing = 0
    for n in [1 << i for i in range(14, 33)]:
        ell, h = ceil_log(n), n//1024+2*ceil_log(n)+6
        for k in [8, 10, 16, 32, 64, 128, 256]:
            # q = n^-6, epoch count 2^(z+polylogs), collisions over
            # all translated rows. log number of inspected offsets is qbits.
            z = 12*k*k*ell
            f = z + 2*ceil_log(k)+8
            qbits = 2*(z+10)+ell+9
            good = (10*h < n//8 and 2*h+8 < n//4 and
                    f + 3*n//4 + 6*ell < n-z and qbits+2*ell+4 < n//1024 and
                    2*(h+qbits+3)+3 < n and 240*k < n**4)
            if good:
                passing += 1
                check((1 << (f-z)) >= 96*k*k)
                check((1 << (qbits-2*(z+10))) >= 128*n)
            else:
                failing += 1
    # Per-set union bound for a graph with eight permutations, lumping
    # all job and bucket choices by a geometric majorant.
    for n in range(16, 257, 8):
        m = 1 << (n//2)
        ratio = (1 << n)*m*F(1 << (n//8), m)**8
        check(ratio < F(1, 2) and ratio/(1-ratio) < 1)
    # The code union bound via a fair binomial and a negative moment.
    for h in range(1, 129):
        length = 16*h
        p = F(sum(comb(length, j) for j in range(length//4+1)), 1 << length)
        check(p <= (1 << (length//4))*F(3, 4)**length < F(1, 1 << h))
    # The coloring estimates for log R divisible by 16. Bound the failure
    # union and check the cost of the separator against the discrepancy scale.
    for g in range(256, 2049, 16):
        R = 1 << g
        p = g//8
        d = g*g//1024
        lower = F(1, 1 << (g//8))
        check(F(p-1, p)**d >= lower)
        mu = R*lower/(4*p)
        check(p*(1+d)/mu < F(1, 4))
        check(mu/2 > 4**p)
    # Clock test includes a polynomial generation overhead T log^10 T.
    clocks = blocked = 0
    for a, K in product([F(i, 4) for i in range(4, 17)], repeat=2):
        n = 65536
        log_T = n+ceil_log(n)+20
        if K > a:
            check(max(log_T+10*ceil_log(log_T), a*log_T)+1 < K*n)
            clocks += 1
        else:
            check(a*log_T > K*n)
            blocked += 1
    check(min(passing, failing, clocks, blocked))
    print("forest budgets yes/no, clocks slack/no", passing, failing, clocks, blocked)


def integrated_tests():
    # A one-bit seed, two output rows. Seed zero is the actual masked
    # lookup and seed one is constant. Enumerate missing words by postorder.
    cols = (1, 2, 3)
    traces = defaultdict(set)
    targets = defaultdict(set)
    for row in product(words(3), repeat=3):
        combined = row[0] & row[1] & row[2]
        prefix = (combined & 3) ^ (3*bit(combined, 2))
        stored = prefix | (combined & 4)
        table = (pack(bit(stored, i) for i in range(2)), 0)
        H = {}
        for i in range(8, 16):
            H[i] = split((i-8)//2, 1)[i % 2]
            v = i
            while v % 2:
                v //= 2
                y = 2*H[2*v]+H[2*v+1]
                if y not in table:
                    break
                H[v] = table.index(y)
            if v not in H:
                break
        check(y not in table)
        traces[v, y].add(row)
        targets[prefix].add(row)
        for j in range(2):
            check(bit(prefix, j) == gip(tuple(w & pack(bit(c, j) for c in cols) for w in row)))
    # Nontrivial cylinder intersection: two factors, each omits a different
    # party. Check the actual violation fibers, not just the discrepancy bound.
    wide = blocked = mixed = 0
    for a, b in product(range(1, 8), repeat=2):
        for i, j in product(words(1), repeat=2):
            sub = {row for row in product(words(3), repeat=3)
                   if parity(a & (row[0] ^ row[1])) == i and parity(b & (row[1] ^ row[2])) == j}
            hit = {c for c, points in targets.items() if points & sub}
            if len(hit) == 4:
                wide += 1
                for (_, missing), pts in traces.items():
                    x = next(iter(sub & targets[missing]))
                    check(x not in pts)
                    blocked += 1
            mixed += int(sum(bool(sub & pts) for pts in traces.values()) > 1)
    check(wide and mixed and len(traces) > 1)
    print("coded histories, full cylinders, excluded histories", len(traces), wide, blocked)


def partition_tests():
    # A ladder with a nonuniform cost on each vertex. Bags are indexed
    # by adjacent rung pairs, and raw variables are absent from the graph.
    trees = planar = 0
    for rungs in range(3, 7):
        n = 2*rungs
        edges = [(v, v+2) for v in range(n-2)]+[(v, v+1) for v in range(0, n, 2)]
        def components(removed):
            todo = set(range(n))-removed
            while todo:
                seen = {todo.pop()}
                while True:
                    new = {v for a, b in edges for u, v in ((a, b), (b, a))
                           if u in seen and v in todo}
                    if not new:
                        break
                    seen.update(new)
                    todo -= new
                yield seen
        bags = [set(range(2*i, 2*i+4)) for i in range(rungs-1)]
        check(all(any(v in b and u in b for b in bags) for u, v in edges))
        for _ in range(12):
            costs = [rng.randint(2, 9) for _ in range(n)]
            def weight(vs):
                return sum(costs[i] for i in vs)
            for tau in [F(1, 4), F(1, 3), F(1, 2)]:
                cap = tau*sum(costs)
                acc = marks = 0
                removed = set()
                for j, bag in enumerate(bags):
                    acc += weight(bag if not j else bag-bags[j-1])
                    if acc > cap:
                        removed.update(bag)
                        acc = 0
                        marks += 1
                check(marks*tau <= 1 and weight(removed) <= marks*max(map(weight, bags)))
                check(all(weight(c) <= cap for c in components(removed)))
                trees += 1
                # Find a separator independently by enumerating entire rung cuts.
                choices = []
                for mask in words(rungs):
                    cut = {i for i in range(n) if bit(mask, i//2)}
                    if all(weight(c) <= cap for c in components(cut)):
                        choices.append(weight(cut))
                check(min(choices)**2*tau <= 32*sum(c*c for c in costs))
                planar += int(0 < min(choices) < sum(costs))
    check(planar)
    print("weighted tree cuts, proper planar cuts", trees, planar)


def oblivious_tests():
    # Schedule with repeats and two copies of each identifier. Select whole
    # private positions only after fixing the schedule, then set all others.
    layout = [[0, 1, 3], [8, 10, 12], [4, 6, 7], [9, 2, 13], [11, 14, 15]]
    events = [[(i, 0) for i in l]+[(i, 1) for i in reversed(l)] for l in layout]
    colors = [0, 1, 2, 0, 1]
    groups = [[2, 4], [6, 8], [10, 12]]
    # Mutate a conflicting schedule color and then repair it by inspection.
    def available(j, e):
        return not set(groups[j]).intersection(layout[e])
    bad = sum(not available(c, e) for e, c in enumerate(colors))
    colors = [next(j for j in range(3) if available(j, e)) for e in range(len(events))]
    check(bad and len(set(i//2 for g in groups for i in g)) == 6)
    traces = defaultdict(set)
    def step(e, start, row):
        state = start
        for raw, copy in events[e]:
            v = 0
            for j, group in enumerate(groups):
                if raw in group:
                    check(row[j] is not None)
                    v = bit(row[j], group.index(raw))
            state = ((3*state) ^ (v << copy) ^ (raw % 3)) & 7
        return state
    for row in product(words(2), repeat=3):
        seq = [0]
        for e in range(len(events)):
            seq.append(step(e, seq[-1], row))
        traces[tuple(seq)].add(row)
    for seq, sub in traces.items():
        cylinders = []
        for e, color in enumerate(colors):
            tb = set()
            for pair in product(words(2), repeat=2):
                if step(e, seq[e], pair[:color]+(None,)+pair[color:]) == seq[e+1]:
                    tb.add(pair)
            cylinders.append((color, tb))
        check(sub == {x for x in product(words(2), repeat=3)
                      if all(x[:c]+x[c+1:] in tb for c, tb in cylinders)})
    check(len(traces) > 1)
    print("oblivious traces, conflicting epochs before repair", len(traces), bad)


if __name__ == "__main__":
    history_tests()
    clause_tests()
    batch_tests()
    cylinder_tests()
    crossing_tests()
    forest_tests()
    thin_tests()
    sparse_tests()
    translation_tests()
    escape_tests()
    coloring_tests()
    cut_tests()
    anchor_tests()
    splitter_tests()
    reuse_tests()
    budgets()
    integrated_tests()
    partition_tests()
    oblivious_tests()
    print("seam32c OK")
