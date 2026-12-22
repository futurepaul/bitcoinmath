"""Finite certificates for the six sections. All arithmetic is exact."""
from fractions import Fraction as F
from itertools import combinations, product


def need(condition, label):
    if not condition:
        raise RuntimeError(label)


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length()
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def linear(rows, word):
    return sum(((row & word).bit_count() % 2) << i for i, row in enumerate(rows))


def gates():
    tables = set()
    for a, b, c, d in product(range(2), repeat=4):
        outputs = []
        for x, y in product(range(2), repeat=2):
            z = c ^ a*x ^ b*y ^ d*x*y
            if d:
                need(z == ((x ^ b)*(y ^ a) ^ c ^ a*b), "gate")
            outputs.append(z)
        tables.add(tuple(outputs))
    return len(tables)


def sites():
    # Two levels, three nested flags, H=[I I]. Use the free zero letter too.
    def evaluate(t, w):
        level = [(t >> i) & 1 for i in range(4)]
        for j in (1, 2):
            open_both = (w >> 2) & ((1 << (j+1))-1)
            bit = (w >> (j-1)) & 1
            def branch(i):
                return level[i]*int(bool(open_both) or bit == i % 2)
            level = [branch(i) ^ branch(i+1) for i in range(0, len(level), 2)]
        return level[0]
    H = [33 << j for j in range(5)]
    all_rows = [w for w in range(1024) if linear(H, w) == 0]
    changes = []
    for e in range(4):
        delta = []
        for w in all_rows:
            v = int(all((w >> 2) & ((1 << (j+2))-1) or
                        ((w ^ e) >> j) & 1 == 0 for j in range(2)))
            for t in range(16):
                need(evaluate(t, w) ^ evaluate(t ^ (1 << e), w) == v, "sibling")
            delta.append(v)
        changes.append(delta)
    need(rank([sum(v << j for j, v in enumerate(d)) for d in changes]) == 4,
         "independent changes")
    good = total = 0
    ranks = [0]*4
    for side in combinations(range(10), 5):
        left = sum(1 << j for j in side)
        right = 1023 ^ left
        ok = all(rank([u & mask for u in H]) == 5 for mask in (left, right))
        total += 1
        good += ok
        for i, d in enumerate(changes):
            rows = {}
            for w, v in zip(all_rows, d):
                if v:
                    rows[w & left] = rows.get(w & left, 0) | (1 << (w & right))
            r = rank(rows.values())
            if ok:
                need(r == sum(d) and r*4 >= 3*32, "good cut")
            ranks[i] += r
    need(good*32 >= total, "fraction")
    return total, good, tuple(ranks), tuple(map(sum, changes))


def pairs():
    def check(words, t):
        return int(all((t >> (u ^ v)) & 1 for u, v in combinations(words+(0,), 2)))
    def test(t, w):
        return (t >> w) & 1
    stats = [0]*3
    for words in product(range(4), repeat=4):
        occupied = sum(bool(w) for w in words)
        for t in range(1, 16, 2):
            u, v, w, z = words
            unary = int(all(test(t, a) for a in words))
            if occupied <= 2:
                simple = unary*test(t, u ^ v ^ w ^ z)
                for H in product(range(4), repeat=2):
                    syndromes = tuple(linear(H, a) for a in words)
                    need(check(words, t)*check(syndromes, 1) ==
                         simple*int(not any(syndromes)), "pair promise")
                    stats[0] += 1
            elif check(words, t) != unary*test(t, u ^ v ^ w ^ z):
                stats[1] += 1
            if not (u and v):
                bucket = (u ^ v, w, z)
                need(check(words, t) == unary*check(bucket, t), "buckets")
                stats[2] += 1
    return tuple(stats)


def color(x, y):
    return next((i for i, (a, b) in enumerate(zip(x, y)) if a != b), len(x))


def minors():
    # All arrays of four binary 2 by 2 matrices. Check the determinant bound.
    grids = [(w & 3, w >> 2) for w in range(16)]
    rs = [rank(g) for g in grids]
    tight = 0
    for a, b, c, d in product(range(16), repeat=4):
        r = rs[(a & d) ^ (b & c)]
        k = rs[a]*rs[d]+rs[b]*rs[c]
        need(r <= k, "determinant")
        tight += r == k and r != 0
    # The one-column h=2 case is forced on every available row.
    mass = 0
    for mask in range(256):
        rows = [i for i in range(8) if mask >> i & 1]
        columns = [[sum((color((i,), (j,)) == e) << j for j in range(8))
                    for i in rows] for e in range(2)]
        need(rank(columns[1]) == len(rows), "diagonal ranks")
        mass += rank(columns[0])
    return tight, mass


def pruning():
    # h=3. A first column exception on designated top blocks, a second
    # column exception at selected diagonal cells in the other blocks.
    words = list(product(range(4), repeat=2))
    def columns(x, y):
        if x == y:
            return (4, 2) if x[0] in (0, 2) else (1, 4)
        return (1, 2)
    D = [x for x in words if x[0] != 3 or x[1] % 2]
    level = [(D, words)]
    kept = []
    totals = []
    for i in range(2):
        new = []
        lost = 0
        for rows, cols in level:
            def aug(x, y):
                data = columns(x, y)
                need(1 << color(x, y) in data, "representation")
                old = data+tuple(1 << k for k in range(i))
                need(rank(old) < 3, "prefix invariant")
                return old+(1 << i,)
            deleted = set()
            for choice in combinations(range(3+i), 3):
                matrix = []
                blocks = set()
                for x in rows:
                    line = 0
                    for j, y in enumerate(cols):
                        c = aug(x, y)
                        if rank([c[k] for k in choice]) == 3:
                            need(x[i] == y[i], "off block")
                            blocks.add(x[i])
                            line |= 1 << j
                    matrix.append(line)
                need(len(blocks) <= rank(matrix), "block additivity")
                deleted.update(blocks)
                lost += rank(matrix)
            for j in range(4):
                sub = [x for x in rows if x[i] == j]
                if sub and j not in deleted:
                    new.append((sub, [y for y in cols if y[i] == j]))
        kept.append(sum(len(a) for a, b in new))
        totals.append(lost)
        level = new
    need(not level, "no surviving diagonal")
    return tuple(kept), tuple(totals)


def projection():
    # Arbitrary large fibers on a single four-position bucket, h=2.
    hits = [0]*6
    positions = list(combinations(range(4), 2))
    for subset in range(1 << 16):
        if subset.bit_count() <= 4:
            continue
        values = [i for i in range(16) if subset >> i & 1]
        diffs = [x ^ values[0] for x in values[1:]]
        need(rank(diffs) >= 3, "fiber span")
        for j, (a, b) in enumerate(positions):
            if rank([x & ((1 << a)+(1 << b)) for x in diffs]) == 2:
                hits[j] += 1
                break
        else:
            raise RuntimeError("no selected pair")
    # All ordered binary bases, row-specific change of basis.
    bases = [A for A in product(range(4), repeat=2) if rank(A) == 2]
    inv = [next(B for B in bases if all(linear(B, linear(A, x)) == x
                 for x in range(4))) for A in bases]
    raw = [[linear(A, 1 << int(i == j)) for j in range(6)] for i, A in enumerate(bases)]
    converted = [[linear(inv[i], x) for x in line] for i, line in enumerate(raw)]
    def ranks(mat):
        return tuple(rank([sum(((w >> k) & 1) << j for j, w in enumerate(row))
                           for row in mat]) for k in range(2))
    need(ranks(converted)[1] == 6 and max(ranks(converted)) <= sum(ranks(raw)),
         "row scaling")
    return tuple(hits), ranks(raw), ranks(converted)


def times(seq):
    acc = 1
    for value in seq:
        acc *= value
    return acc


def routing():
    # Two buckets, all subset addresses including wrong weights.
    counts = [0, 0]
    for t in range(256):
        for bucket, mask, x, y in product(range(2), range(16), range(2), range(2)):
            pos = [i for i in range(4) if mask >> i & 1]
            if len(pos) != 2:
                pos = [0, 1]
            c = int(x == y)
            direct = (t >> (4*bucket+pos[c])) & 1
            wide = narrow = 0
            for j in range(4):
                lookup = (t >> (4*bucket+j)) & 1
                selector = 0
                for i in range(2):
                    select = (i == c)*(j == pos[i])
                    narrow ^= select*lookup
                    selector ^= select
                wide ^= selector*lookup
            need(direct == narrow == wide, "two routings")
            counts[c] += direct
    # Subset incidence and the product of marginal alphabet sizes.
    coverage = []
    for p in range(2, 9):
        sizes = [i+2 for i in range(p)]
        for h in range(2, p+1):
            sets = list(combinations(sizes, p-h+1))
            coverage.append(len(sets))
            freq = sum(sizes[0] in group for group in sets)
            need(p*freq == (p-h+1)*len(sets), "inclusion")
            need(times(times(group) for group in sets) == times(sizes)**freq, "charge")
    for b in (16, 32, 64, 128):
        h, n = b//8, 1 << b
        K = (1 << (2*h))*times(range(1, h+1))*(2*h*n**6)**(h-1)
        need(4*(h-1)*K < 1 << (32*b*b), "exceptional fraction")
    return tuple(counts), len(coverage), sum(coverage)

HALF = F(1, 2)


def convert(summary, count):
    B, tickets = summary
    return B-count, (HALF,)*count+tickets


def size(summary):
    B, tickets = summary
    return B+len(tickets)


def core(summary, t):
    B, tickets = summary
    return 2*sum(tickets)-sum(tickets[:max(0, t-B)])


def price(summary, t):
    return max(0, summary[0]-t)+core(summary, t)


def merge(test, passed):
    B, E = passed
    r = core(passed, 0)//4
    z = convert(test, max(0, test[0]-r))
    p, D = z
    a = core(z, 0)
    retained = core(z, min(size(z), r))
    ratio = F(retained, a) if a else 1
    return (B, (HALF,)+E+tuple(w*ratio for w in D)+(0,)*p), r, z


def summaries(v):
    entries = [HALF, F(1, 4), F(1, 8), 0]
    for p in sorted({0, v//2, v}):
        s = v-p
        yield p, (HALF,)*s
        if s > 1:
            d = (HALF,)+tuple(entries[i % 4] for i in range(1, s))
            yield p, d
            yield p, d[::-1]


def xor_lists():
    checks = 0
    for x, y in product(range(3), repeat=2):
        a = (x, (HALF, F(1, 4), 0))
        b = (y, (F(1, 8), HALF))
        for pos in combinations(range(5), 3):
            it = iter(a[1]), iter(b[1])
            z = x+y, tuple(next(it[int(i not in pos)]) for i in range(5))
            for t in range(size(z)+1):
                left = sum(i < t-x-y for i in pos)+min(t, x)
                need(price(z, t) == price(a, left)+price(b, t-left), "xor cost")
                need(core(z, t) >= core(a, t), "old tickets")
                for w in range(x+y+1):
                    changed = convert(z, w)
                    need(price(changed, t) >= price(z, t), "reserve conversion")
                    up = changed[0], tuple((d+HALF)*HALF for d in changed[1])
                    need(core(up, t) >= core(changed, t), "core raise")
                checks += 1
    return checks


def ordered():
    counts = [0]*5
    for u, v in ((0, 0), (0, 3), (3, 0), (3, 3), (1, 8), (8, 16),
                 (16, 16), (7, 24), (24, 8)):
        for test, passed in product(summaries(u), summaries(v)):
            out, r, z = merge(test, passed)
            cut = min(u, r)
            need(size(out) == u+v+1 and max(out[1]) <= HALF, "length")
            need(core(out, 0) == 1+core(passed, 0)+core(z, cut), "mass")
            counts[0] += test[0]-z[0]
            counts[1] += bool(z[0])
            counts[2] += core(z, 0) != core(z, cut)
            for t in range(size(out)+1):
                if t <= v:
                    actual = price(test, cut)+max(cut+1, price(passed, t))
                    need(core(out, t) >= HALF+core(passed, t)+core(z, cut), "prefix")
                    counts[3] += 1
                else:
                    actual = price(test, t-v-1)
                    counts[4] += 1
                need(actual <= price(out, t), "product force or retain")
    return tuple(counts)


def envelope():
    checked = 0
    for v in (1, 2, 4, 8, 16, 32):
        pool = list(summaries(v))
        rates = [min([HALF]+[F(core(z, t), v-t) for t in range(v)]) for z in pool]
        for i, j in product(range(len(pool)), repeat=2):
            rho = min(rates[i], rates[j])
            out, r, z = merge(pool[i], pool[j])
            lowered = F(2*rho, 2+rho)
            for t in range(2*v+2):
                value = core(out, t)
                if t <= v:
                    need(value >= HALF+rho*(2*v-t)-rho*core(pool[j], 0)*F(1, 4),
                         "first branch")
                else:
                    need(2*value >= core(out, 0), "tail half")
                need(value >= lowered*(2*v+1-t), "propagated envelope")
                checked += 1
    return checked


def resets():
    count = 0
    least = 100
    for old, p in ((1, 1), (7, 3), (8, 8), (13, 8)):
        # Old core can have arbitrarily low price, including all reserve.
        pool = []
        for summary in summaries(old):
            for convert_count in range(p+1):
                extra = (HALF,)*convert_count
                B, d = summary
                pool.append((B+p-convert_count, extra+d))
        for a, b in product(pool, repeat=2):
            out, r, z = merge(a, b)
            zero = core(out, 0)
            need(core(z, 0)+r >= p, "burst conversion")
            need(2*zero >= p+2 and 4*core(out, size(out)) >= p, "burst floor")
            least = min(least, F(zero, p))
            count += 1
    return count, least


def burst_series():
    traces = []
    for q in (16, 17, 24, 32, 64):
        H = q*q
        base = S = q*q
        direct = S
        recip = 0
        for i in range(H):
            p = (S+q-1)//q if i % q == 0 else 0
            live = base << i
            threshold = (2*live-1)//(64*q)
            need(64*q*threshold < 2*live <= 64*q*(threshold+1), "test boundary")
            need(2*threshold < S, "small test")
            if i:
                need(recip <= 26*q, "density")
                need(2*(S-threshold)*64*q >= recip*live, "test lower bound")
            else:
                need((S-threshold)*64*q >= live, "bottom")
            new = 2*(S+p)+1
            if p:
                need(new <= 3*S and 12*q*p >= 4*new, "sparse reset")
                recip = 24*q
            else:
                recip += 1
            direct += p
            S = new
        need(S <= 16*(base << H), "size inflation")
        need(2048*q*(base << (H-1)) >= S*(64*q), "root charge")
        need(direct << (q-1) <= S, "semantic path")
        traces.append((S.bit_length(), recip, direct.bit_length()))
    return tuple(traces)


def degrees():
    # Normalize by beta S_0. Exhaust the retention min and the test max
    # branches near both ends of the positive part.
    checks = 0
    for i in range(7):
        a = 1 << i
        for d in range(2*a+3):
            goal = max(2*a-d, 0)
            need(a+max(a-d, 0) >= goal, "passing bound")
            best = min(max(0, a-j)+max(0, a-d+j) for j in range(d+1))
            need(best == goal, "retention split")
            checks += 1
    # Explicit unsigned parse, two bursts and an intervening product.
    # Each fresh pair is one bit of the assignment's pair-value vector.
    def tree(level, start):
        if level == 0:
            return start+1, 1 << start, lambda z: (z >> start) & 1
        mid, mask, left = tree(level-1, start)
        end, other, right = tree(level-1, mid)
        if level == 2:
            return end, mask, lambda z: left(z)*right(z)
        def padded(z):
            return (left(z) ^ ((z >> end) & 1))*(right(z) ^ ((z >> (end+1)) & 1))
        return end+2, mask | (1 << end), padded
    length, mask, evaluate = tree(3, 0)
    free = [i for i in range(length) if not (mask >> i) & 1]
    for k in range(1 << len(free)):
        z = sum(((k >> i) & 1) << j for i, j in enumerate(free))
        need(evaluate(z) == 0, "zero path")
    return checks, length, mask.bit_count(), len(free)


FUNCTIONS = (gates, sites, pairs, minors, pruning, projection, routing, xor_lists,
             ordered, envelope, resets, burst_series, degrees)


def data_checks():
    witness = {fn.__name__: fn() for fn in FUNCTIONS}
    target = {
        "gates": 16,
        "sites": (252, 32, (2628, 2628, 2628, 2628), (27, 27, 27, 27)),
        "pairs": (8576, 90, 896),
        "minors": (4682, 1024),
        "pruning": ((6, 0), (8, 12)),
        "projection": ((62461, 372, 0, 186, 0, 0), (5, 5), (6, 6)),
        "routing": ((8192, 8192), 28, 494),
        "xor_lists": 720,
        "ordered": (878, 66, 48, 3690, 3151),
        "envelope": 6438,
        "resets": (8738, F(25, 16)),
        "burst_series": ((266, 399, 246), (299, 424, 278), (587, 599, 558),
                         (1036, 799, 999), (4110, 1599, 4040)),
        "degrees": (275, 18, 3, 15)
    }
    tests = {k: (lambda w, key=k: w[key] == target[key]) for k in target}
    return witness, tests, negative_controls(witness)


def negative_controls(w):
    broken = {
        "gates": ("omit table", 15),
        "sites": ("lose one rank", (252, 32, (2628, 2627, 2628, 2628), (27,)*4)),
        "pairs": ("miss a triple", (8576, 89, 896)),
        "minors": ("miscount a tight minor", (4681, 1024)),
        "pruning": ("leave diagonal alive", ((6, 1), (8, 12))),
        "projection": ("singular basis", (w["projection"][0], (5, 5), (5, 6))),
        "routing": ("miss one position", ((8192, 8191), 28, 494)),
        "xor_lists": ("drop one shuffle request", 719),
        "ordered": ("lose a reserve unit", (877, 66, 48, 3690, 3151)),
        "envelope": ("omit endpoint", 6437),
        "resets": ("lower burst price", (8738, F(24, 16))),
        "burst_series": ("extra density loss", ((266, 400, 246),)+w["burst_series"][1:]),
        "degrees": ("skip a forced pair", (275, 18, 2, 15))
    }
    return {label: (k, {**w, k: value}) for k, (label, value) in broken.items()}


def main():
    w, tests, broken = data_checks()
    need(set(tests) == set(w), "coverage")
    for key, fn in tests.items():
        need(fn(w), key)
        print(key, w[key])
    for name, (key, case) in broken.items():
        need([k for k, fn in tests.items() if not fn(case)] == [key], name)


if __name__ == "__main__":
    main()
