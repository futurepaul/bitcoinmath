"""Exact finite checks for Sections 1 through 6."""
from fractions import Fraction as Q
from itertools import combinations, product


def need(ok, label):
    if not ok:
        raise RuntimeError(label)


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def linear(rows, x):
    return sum(((x & y).bit_count() % 2) << i for i, y in enumerate(rows))


def gates():
    truth = set()
    for a, b, c, d in product(range(2), repeat=4):
        vals = []
        for x, y in product(range(2), repeat=2):
            z = c ^ (a*x) ^ (b*y) ^ (d*x*y)
            if d:
                need(z == ((x ^ b)*(y ^ a) ^ c ^ (a*b)), "signs")
            vals.append(z)
        truth.add(tuple(vals))
    # Actual three-input skeleton. Two branches meet at XOR before a product.
    bits = [sum(((x >> i) & 1) << x for x in range(8)) for i in range(3)]
    def act(p, x):
        return (x if p & 1 else 0) ^ (255 if p & 2 else 0)
    def evaluate(p):
        u, v, t, w, f = p
        left = act(t, act(u, bits[0]) ^ act(v, bits[1]))
        right = act(w, bits[2])
        return act(f, left & right), left, right
    changes = 0
    for p in product(range(4), repeat=5):
        y, l, r = evaluate(p)
        incoming = [bits[0], bits[1], act(p[0], bits[0]) ^ act(p[1], bits[1]),
                    bits[2], l & r]
        slope = 255*(p[4] & 1)
        below = r*signed_bit(p[2])
        factors = [below & slope, below & slope, r & slope, l & slope, 255]
        for i, x in enumerate(incoming):
            for letter in range(4):
                yp = evaluate(p[:i]+(letter,)+p[i+1:])[0]
                need(y ^ yp == (act(p[i] ^ letter, x) & factors[i]), "change")
                changes += y != yp
    return len(truth), changes


def signed_bit(p):
    return p % 2


def table(x, t):
    words = [(x >> i) & 3 for i in range(0, 8, 2)] + [0]
    return int(all(t >> (a ^ b) & 1 for a, b in combinations(words, 2)))


def target():
    for i in range(4):
        for t in range(1, 16, 2):
            need(sum(table(x << (2*i), t) << x for x in range(4)) == t, "word")
    M = (2, 4, 8, 3)
    need(rank(M) == 4, "bijection")
    mats = []
    for t in range(1, 16, 2):
        rows = []
        for u in range(16):
            row = 0
            for v in range(16):
                entry = table(u & 3, t)*table(v ^ linear(M, u), 1)
                row += entry << v
            rows.append(row)
        mats.append(rows)
    ranks = []
    for i, j in combinations(range(8), 2):
        d = rank([a ^ b for a, b in zip(mats[i], mats[j])])
        need(d == 4*(i ^ j).bit_count(), "permutation slice")
        ranks.append(d)
    # C,D on two halves of length three, two output bits, all surjections.
    gl = [T for T in product(range(8), repeat=3) if rank(T) == 3]
    worst = len(gl)
    for a, b in combinations(range(1, 64), 2):
        def image(row, mat):
            x = row & 7
            for i in range(3):
                if row >> (3+i) & 1:
                    x ^= mat[i]
            return x
        good = sum(rank([image(a, T), image(b, T)]) == 2 for T in gl)
        need(7*good >= 4*len(gl), "fixed address")
        worst = min(worst, good)
    return sum(ranks), len(gl), worst


def common():
    # Enumerate triples of row masks, with r=2, b=1, and every half cut.
    hist = [0]*7
    for a, b in product(range(16), repeat=2):
        ker = [x for x in range(16) if not linear((a, b), x)]
        cuts = []
        for i, j in combinations(range(4), 2):
            left = (1 << i)+(1 << j)
            right = 15 ^ left
            if rank((a & left, b & left)) == rank((a & right, b & right)) == 2:
                cuts.append((left, right))
        for p in range(16):
            code = [x for x in ker if (p & x).bit_count() % 2]
            if not code:
                hist[0] += 1
                continue
            hist[len(cuts)] += 1
            for l, r in cuts:
                rows = [sum(1 << (x & r) for x in code if x & l == y)
                        for y in range(16)]
                need(rank(rows) == 2, "common permutation distance")
    total = sum(i*v for i, v in enumerate(hist))
    need(total*32 >= 6*16**3, "common fraction")
    need(total == 6*6*6*12, "two invertible halves and a live address")
    return tuple(hist)


def packing():
    need(5**8 < 2**19, "volume")
    # First bit fixed, length sixteen. Delete radius-one balls.
    live = set(range(1, 1 << 16, 2))
    kept = set()
    for x in range(1, 1 << 16, 2):
        if x in live:
            near = {x ^ (1 << i) for i in range(16)}
            need(not (near & kept), "distance")
            live.difference_update(near)
            live.remove(x)
            kept.add(x)
    # Four table letters of one bit each on a sixteen-point permutation.
    masks = [sum(1 << j for j in range(i, 16, 4)) for i in range(4)]
    matrices = [sum(masks[i] for i in range(4) if t >> i & 1) for t in range(16)]
    def diag(x):
        return rank([(1 << j) & x for j in range(16)])
    caps = [max(diag(matrices[t] ^ matrices[t ^ (1 << i)])
                for t in range(16)) for i in range(4)]
    for x, y in combinations(range(16), 2):
        cost = sum(caps[i] for i in range(4) if (x ^ y) >> i & 1)
        need(cost == diag(matrices[x] ^ matrices[y]), "telescope")
    return len(kept), tuple(caps)


def matching():
    hist = [0]*4
    edges = list(product(range(3), repeat=2))
    for k in range(512):
        E = [e for i, e in enumerate(edges) if k >> i & 1]
        cover = min(c.bit_count() for c in range(64)
                    if all((c >> i | c >> (3+j)) & 1 for i, j in E))
        def valid(pairs):
            return all(i != a and j != b for (i, j), (a, b) in combinations(pairs, 2))
        match = next(p for n in range(3, -1, -1) for p in combinations(E, n) if valid(p))
        rows = [sum(1 << y for y in range(8)
                    if all(((x >> i) ^ (y >> j)) & 1 == 0 for i, j in match))
                for x in range(8)]
        need(len(match) == cover and rank(rows) == 1 << cover, "sharp cover")
        hist[cover] += 1
    return tuple(hist)


def groups():
    need(8*3**8 < 4**8, "moment decay")
    # Two deleted vertices and five pairs. Match opposite-color pairs
    # first, then use the deleted vertices on either side.
    total = moment = cases = 0
    vals = []
    for cut in combinations(range(12), 6):
        c = sum(1 << i for i in cut)
        z = sum(((c >> i) & 3) in (0, 3) for i in range(0, 10, 2))
        ends = (c >> 10).bit_count()
        size = min(6, 5-z+ends+(2-ends))
        need(2*(6-size) >= z-2, "unmatched")
        total += 2**size
        vals.append(2**size)
        moment += 2**(5-z)
        cases += 1
    square = total*total
    need(cases*sum(v*v for v in vals)-square ==
         sum((v*cases-total)**2 for v in vals)//cases, "variance identity")
    need(square <= cases*moment*2**9, "mean square")
    need(moment*4**5 <= 2**17*3**5, "conditioning")
    for b in range(8, 65):
        n = 1 << b
        need(512*b+1 <= n**28, "block decay")
    return cases, total, moment


def curve(a, d, t):
    return a-sum(d[:t])


def queue():
    half = Q(1, 2)
    lists = [(), (half,), (Q(1, 3), Q(1, 6), 0), (half,)*8,
             (half,)*17+(Q(1, 4),)*4]
    stats = [0]*4
    for x, e, P, B in product(lists, lists, (0, 1, 3, 7), (0, 2)):
        b = 2*sum(e)
        r = b//4
        p = min(P, r)
        d = (half,)*(P-p)+x
        a = 2*sum(d)
        u = min(len(d), r-p)
        left = curve(a, d, u)
        factor = Q(left, a) if a else 1
        L = (half,)+e+tuple(factor*z for z in d)+(0,)*p
        c = left+b+1
        need(2*sum(L) == c and max(L) <= half, "list mass")
        def orig(t):
            return max(P-t, 0)+curve(2*sum(x), x, max(0, t-P))
        def changed(t):
            return max(p-t, 0)+curve(a, d, max(0, t-p))
        for t in range(P+len(x)+1):
            need(changed(t) >= orig(t), "conversion")
        for t in range(len(L)+B+1):
            bound = max(B-t, 0)+curve(c, L, max(0, t-B))
            if t <= B+len(e):
                passed = max(B-t, 0)+curve(b, e, max(0, t-B))
                cost = orig(p+u)+max(p+u+1, passed)
                stats[0] += 1
            else:
                cost = orig(t-B-len(e)-1)
                stats[1] += 1
            need(cost <= bound, "queue strategy")
        stats[2] += P-p
        stats[3] += p
    return tuple(stats)


def interleave():
    count = 0
    for p, q in product(range(3), repeat=2):
        a, b = (5, 1, 2), (4, 3)
        for slots in combinations(range(5), 3):
            for t in range(6+p+q):
                rem = max(t-p-q, 0)
                i = sum(x < rem for x in slots)
                j = rem-i
                u, v = min(p, t)+i, min(q, max(0, t-p))+j
                need(u+v == t and max(p-u, 0)+max(q-v, 0) == max(p+q-t, 0), "reserves")
                items = iter(a), iter(b)
                merged = [next(items[int(x not in slots)]) for x in range(5)]
                need(sum(merged[:rem]) == sum(a[:i])+sum(b[:j]), "xor tickets")
                count += 1
    return count


def plateau():
    cases = [(s, a, l, b) for l in range(7) for s in range(l+1)
             for a in range(int(s != 0), s+1) for b in range(int(l != 0), l+1)]
    for s, l in ((8, 512), (63, 512), (128, 256), (512, 512), (3, 513)):
        cases.extend((s, a, l, b) for a in {1, (s+15)//16, s}
                     for b in {1, l//16, l})
    counts = [0]*5
    for s, a, l, b in cases:
        def price(n, c, t):
            return c*(1-Q(max(64*t-n, 0), 512*n)) if n else 0
        m = s+l
        d, c, e, f = (s, a, l, b) if s and a*l >= b*s else (l, b, s, a)
        u = min(Q(a, s), Q(b, l)) if s else 0
        delta = u*l*Q(1, 4096) if 64*s >= l and 16*u >= 1 and u*l >= 8 else 0
        for t in range(m+1):
            if t <= d:
                xor = price(d, c, t)+f
            else:
                xor = price(e, f, t-d)
            need(xor <= price(m, a+b, t), "plateau xor")
            if t > d:
                cost = price(e, f, t-d-1)
                idx = 0
            elif delta and (d == l and c == b or 64*t <= m):
                v = min(s, b//2)
                cost = price(s, a, v)+max(v+1, price(l, b, t))
                idx = 1
            else:
                cost = f+max(1, price(d, c, t))
                idx = 2 if delta else 3
            need(cost <= price(m+1, a+b+1-delta, t), "plateau product")
            counts[idx] += 1
            counts[4] += bool(delta)
    return tuple(counts)


def spacing(M, K, z, prev):
    return z*M >= 32 and M*K*(prev-z) <= z*z


def feasible(u, M, l):
    return u*M >= 4 and u*l >= 8


def degree():
    need(spacing(64, 4096, 1, 1), "constant price")
    need(not spacing(64, 4096, 1, 2), "jump too large")
    need(not spacing(64, 4096, 0, 0), "zero price")
    need(feasible(Q(1, 16), 64, 128), "closed endpoints")
    need(not feasible(Q(1, 16), 64, 127), "insufficient budget")
    need(not feasible(Q(1, 32), 64, 256), "insufficient density")
    K = 4096
    steps = 0
    for M in (64, 128, 1024, 4096, 8192, 16384, 65536):
        for j in (1, K*M, K*M+1, M*M-1, M*M):
            if j > M*M:
                continue
            z = Q(4*K*M, K*M+j)
            prev = Q(4*K*M, K*M+j-1)
            need(spacing(M, K, z, prev), "price spacing")
            if z < 2:
                need(j > K*M, "large remaining tree")
                l = j//2
                for s in (0, l//M-1, l//M, (l+M-1)//M, l):
                    if M*s < l:
                        need(s+1 <= z*l*Q(1, 2), "short factor")
                    else:
                        u = z*Q(1, 8)
                        need(feasible(u, M, l), "discount feasibility")
                        loss = (prev-z)*(s+l)
                        bonus = z*u*l*Q(1, 128*M)
                        need(loss <= min(z*s*Q(1, 2), bonus), "degree charge")
                    steps += 1
    return steps


def valid_polar(r, c):
    return r+2*c >= 4 and r % 2 == 0


def polar():
    need(not valid_polar(2, 0), "rank loss exceeds twice the codimension")
    need(not valid_polar(3, 1), "odd alternating rank")
    spaces = {frozenset({0})}
    for _ in range(4):
        spaces.update(W | {x ^ y for x in W} for W in tuple(spaces) for y in range(16))
    def q(x):
        return ((x & (x >> 1)) & 5).bit_count() % 2
    best = [9]*3
    for W in spaces:
        c = 5-len(W).bit_length()
        for z in range(16):
            r = rank([sum((q(x ^ y ^ z) ^ q(x ^ z) ^ q(y ^ z) ^ q(z)) << y
                          for y in W) for x in W])
            need(valid_polar(r, c), "polar loss")
            best[r//2] = min(best[r//2], c)
    return len(spaces), tuple(best)


def barrier():
    count = 0
    for q in (128, 129, 192, 256, 512, 1024):
        S = base = q*q
        H = S//4096
        for i in range(H):
            p = (8*S+base-1)//base
            v = S+p
            r = (2*v+1)//q
            need(2*r <= v and q*r <= 2*v+1 < q*(r+1), "test endpoints")
            need((S+q*p)*(v-r) >= v*(v+1), "compressed price")
            need(8*S <= base*p <= 9*S, "window density")
            S = 2*v+1
            count += 1
        need(S <= base << (H+1), "growth")
        need(4*(base << (H-1)) >= S, "degree obstruction")
    q = 128
    v = q*q+8
    zero = q+8
    best = min(Q(zero*(v-r), v)+max(zero, r+1) for r in range(v+1))
    for h in range(5):
        d = 1 << h
        for t in range(2*d+2):
            split = min(max(d-x, 0)+max(d-(t-x), 0) for x in range(t+1))
            need(split == max(2*d-t, 0), "degree split")
    return count, best


def envelope(B, den, S, R, a):
    return B*den <= S and R*16 <= a


def window():
    need(envelope(1, 512, 512, 2, 32), "reserve boundary")
    need(not envelope(1, 512, 511, 2, 32), "carry overflow")
    need(not envelope(1, 512, 512, 2, 31), "absorption overflow")
    # Materialize the first few lists, including tested reserve zeros.
    a = s = 1024
    B = 0
    tickets = [Q(1, 2)]*s
    for p in (1, 2, 0, 4):
        R = B+p
        cut = min(s, a//4-R)
        D = sum(tickets[:cut])
        need(D*16*s >= a*a, "prefix discount")
        tickets = [Q(1, 2)]+tickets+[z*Q(a-D, a) for z in tickets]+[0]*R
        a, s, B = 1+2*a-D, len(tickets), R
        pref = 0
        for i, z in enumerate(tickets, 1):
            pref += z
            need(2*pref*s >= i*a, "ordered prefixes")
        need(2*pref == a, "ticket sum")
    # Long exact integer upper prices obtained by rounding upwards.
    traces = []
    for den, H, start in ((512, 256, 512), (1024, 1024, 1), (16384, 2048, 1024)):
        S = s = a = start
        B = 0
        for i in range(H):
            p = S//den if i % 3 else 0
            R = B+p
            need(envelope(B, den, S, R, a), "reserve envelope")
            earn = a*a//(16*s) if a >= 16 else 0
            need(earn*2*s <= a*min(s, a//4-R), "guaranteed saving")
            S = 2*(S+p)+1
            ns = S-R
            floor = (64*ns+den-1)//den
            na = max(floor, 1+2*a-earn)
            need(na <= ns and ns == 2*s+1+R, "accounting")
            y = Q(a, s)
            need(Q(na, ns) <= max(Q(64, den), y-y*y*Q(1, 32))+Q(10, 1 << i),
                 "normalization")
            a, s, B = na, ns, R
        v = H//2
        need(Q(a, s) <= max(Q(64, den), Q(32, 32+H-v))+Q(20, 1 << v), "tail")
        traces.append((S.bit_length(), 10000*a//s))
    return len(tickets), B.bit_length(), tuple(traces)


def bursts():
    count = 0
    for h in range(2, 13):
        for mask in range(1 << h):
            S = 37
            for i in range(h):
                p = S if mask >> i & 1 else i
                S = 2*(S+p)+1
            need(37 << (h+mask.bit_count()) <= S, "growth factors")
            if (1 << mask.bit_count()) >= h:
                need((37 << h)*h <= S, "burst shortcut")
                count += 1
    return count


def negative_controls(w):
    edits = {
        "gates": ("discard sign", (8, 5760)),
        "target": ("lose one invertible map", (192, 167, 104)),
        "common": ("one lost good cut", (3448, 0, 0, 1, 647, 0, 0)),
        "packing": ("miss a diagonal", (16384, (4, 3, 4, 4))),
        "matching": ("move a perfect match", (1, 33, 232, 246)),
        "groups": ("omit a balanced cut", (923, 29456, 8388)),
        "queue": ("lose a converted ticket", (1720, 2070, 419, 130)),
        "interleave": ("drop one allocation", 719),
        "plateau": ("miss a discount", (16178, 2914, 1027, 6714, 10027)),
        "degree": ("missing threshold", 44),
        "polar": ("extra equation", (67, (2, 2, 0))),
        "barrier": ("improve affine test", (353, w["barrier"][1]-1)),
        "window": ("discard trailing zero", (16431,)+w["window"][1:]),
        "bursts": ("ignore shortcut", 7236)
    }
    return {label: (key, {**w, key: value}) for key, (label, value) in edits.items()}


def data_checks():
    w = {fn.__name__: fn() for fn in (
        gates, target, common, packing, matching, groups, queue, interleave, plateau,
        degree, polar, barrier, window, bursts)}
    expected = {
        "gates": (16, 5760),
        "target": (192, 168, 104),
        "common": (3448, 0, 0, 0, 648, 0, 0),
        "packing": (16384, (4, 4, 4, 4)),
        "matching": (1, 33, 231, 247),
        "groups": (924, 29456, 8388),
        "queue": (1720, 2070, 420, 130),
        "interleave": 720,
        "plateau": (16178, 2914, 1027, 6714, 10028),
        "degree": 45,
        "polar": (67, (2, 1, 0)),
        "barrier": (353, Q(185011, 683)),
        "window": (16432, 2044, ((266, 1250), (1026, 625), (2059, 147))),
        "bursts": 7237
    }
    tests = {key: (lambda x, k=key: x[k] == expected[k]) for key in expected}
    return w, tests, negative_controls(w)


def main():
    w, tests, controls = data_checks()
    need(set(tests) == set(w), "coverage")
    for name, check in tests.items():
        need(check(w), name)
        print(name, w[name])
    for label, (key, damaged) in controls.items():
        need([k for k, check in tests.items() if not check(damaged)] == [key], label)


if __name__ == "__main__":
    main()
