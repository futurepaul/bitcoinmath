if not __debug__: raise RuntimeError("checks require assertions")

# Seam 37D. No floating point, numerical rank, external SAT solver or random seed.
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod
import os
import resource


def bit(x, i):
    return x >> i & 1


def bits(x, n):
    return tuple(bit(x, i) for i in range(n))


def cube(n):
    return range(1 << n)


def parity(x):
    return x.bit_count() % 2


def rank(matrix, p=3):
    pivots = {}
    for row in matrix:
        v = [z % p if p else F(z) for z in row]
        for i in range(len(v)):
            a = v[i]
            if not a:
                continue
            if i not in pivots:
                pivots[i] = ([(z * pow(a, -1, p)) % p for z in v] if p
                             else [z / a for z in v])
                break
            v = ([(z - a * b) % p for z, b in zip(v, pivots[i])] if p
                 else [z - a * b for z, b in zip(v, pivots[i])])
    return len(pivots)


def matrix(n, f):
    return [[f(x, y) for y in cube(n)] for x in cube(n)]


def hadamard(n):
    return matrix(n, lambda x, y: (-1) ** parity(x & y))


def graph(m):
    arcs = []
    for i, j in product(range(m), repeat=2):
        u = i * m + j
        for k in (0, 1):
            arcs.append((u, (i + 2*j + k) % m * m + j))
            arcs.append((u, i*m + (j + 2*i + k) % m))
    assert set(Counter(v for _, v in arcs).values()) == {4}
    edges = sorted({tuple(sorted((u, v))) for u, v in arcs if u != v})
    return arcs, edges


def quadratic(z, edges):
    return sum(bit(z, u) * bit(z, v) for u, v in edges) % 2


def graph_test():
    cuts = slices = 0
    for m in (2, 3, 4):
        d = m*m
        arcs, edges = graph(m)
        adj = [set() for _ in range(d)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        assert all(1 <= len(a) <= 8 for a in adj)
        for xs in combinations(range(d), d//2):
            ys = sorted(set(range(d)) - set(xs))
            cross = [(x, y) for x in xs for y in ys if y in adj[x]]
            count = sum((x in xs) != (y in xs) for x, y in arcs)
            # 8 - 5 sqrt(2) > 4/5.
            assert 5*d*count >= 4*len(xs)*len(ys)
            assert count <= 8*len(cross)
            chosen = []
            for x, y in cross:
                if all(y not in adj[a] and x not in adj[b] for a, b in chosen):
                    chosen.append((x, y))
            n = len(chosen)
            assert 128*n >= len(cross) and n > 0
            assert rank([[int(y in adj[x]) for y in ys] for x in xs], 2) >= n
            assert all((b in adj[x]) == (i == j)
                       for i, (x, _) in enumerate(chosen)
                       for j, (_, b) in enumerate(chosen))
            cuts += 1
            if m == 4:
                continue
            mask = sum((1 << x) + (1 << y) for x, y in chosen)
            left = [sum(bit(a, i) << x for i, (x, _) in enumerate(chosen))
                    for a in cube(n)]
            right = [sum(bit(b, i) << y for i, (_, y) in enumerate(chosen))
                     for b in cube(n)]
            for pins in cube(d):
                if pins & mask:
                    continue
                s = matrix(n, lambda a, b: (-1)**quadratic(pins | left[a] | right[b], edges))
                assert all(s[a][b]*s[a][0]*s[0][b]*s[0][0] == (-1)**parity(a & b)
                           for a, b in product(cube(n), repeat=2))
                assert rank(s) == 1 << n
                slices += 1
    print("balanced cuts, signed Walsh restrictions", cuts, slices)


def cnf(d, edges, w, z, want, arity=2):
    # DIMACS-style signed names internally, then fixed-width bits.
    # Names 2**w .. 2**(w+1)-1 are dictionary addresses.
    assert w % arity == 0
    clauses, labels = [], []
    next_id = 2 << w

    def add(*args, pins=()):
        row = list(args)
        ids = list(pins) if pins else [None]*len(row)
        while len(row) < 3:
            row.append(row[-1])
            ids.append(ids[-1])
        clauses.append(tuple(row))
        labels.extend(ids)

    for a in cube(w):
        val = sum(prod(bits(a >> i, arity)) for i in range(0, w, arity)) % 2
        add(((1 << w) + a)*(2*val-1))
    end = None
    for t in range(0, len(edges), w//arity):
        group = edges[t:t + w//arity]
        pos = [i for pair in group for i in pair]
        name = (1 << w) + sum(bit(z, j) << i for i, j in enumerate(pos))
        u = next_id
        next_id += 1
        add(-u, name, pins=(None, pos))
        add(u, -name, pins=(None, pos))
        if end is None:
            end = u
        else:
            v = next_id
            next_id += 1
            for a, b in product((0, 1), repeat=2):
                add(end*(1-2*a), u*(1-2*b), v*(2*(a ^ b)-1))
            end = v
    add(end*(2*want-1))
    width = (next_id-1).bit_length()
    encoded, layout = [], []
    for lit, js in zip((u for clause in clauses for u in clause), labels, strict=True):
        encoded.extend((int(lit < 0), *bits(abs(lit), width)))
        layout.append(None)
        layout.extend((js or []) + [None]*(width-len(js or [])))
    return clauses, tuple(encoded), layout


def models(clauses):
    # Count satisfying assignments on the variables actually mentioned.
    forced = {}
    names = {abs(v) for c in clauses for v in c}
    while True:
        changed = False
        for clause in clauses:
            if any(forced.get(abs(v)) == (v > 0) for v in clause):
                continue
            live = {v for v in clause if abs(v) not in forced}
            if not live:
                return 0
            if len(live) == 1:
                v, = live
                forced[abs(v)] = v > 0
                changed = True
        if not changed:
            assert len(forced) == len(names)
            return 1


def recognize(s, base, layout):
    seen = {}
    for a, b, i in zip(s, base, layout, strict=True):
        if (b if i is None else seen.setdefault(i, a)) != a:
            return False
    return True


def sat_test():
    checks = positive = flips = 0
    for m, w in ((2, 2), (3, 4)):
        edges = graph(m)[1]
        d = m*m
        for want in (0, 1):
            _, base, layout = cnf(d, edges, w, 0, want)
            assert all(layout.count(i) >= 2 for i in range(d))
            for z in cube(d):
                clauses, s, desc = cnf(d, edges, w, z, want)
                assert desc == layout and recognize(s, base, layout)
                assert all(a == (b if i is None else bit(z, i))
                           for a, b, i in zip(s, base, layout, strict=True))
                q = quadratic(z, edges)
                count = models(clauses)
                assert count == int(q == want) and (count == 0) == (q != want)
                checks += 1
                positive += count
            for j in range(len(base)):
                assert not recognize(base[:j]+(base[j]^1,)+base[j+1:], base, layout)
                flips += 1
            other, s, _ = cnf(d, edges, w, 0, 1-want)
            assert not recognize(s, base, layout)
            assert models(other) == want  # fallback must get this opposite answer
    print("CNFs, satisfiable, rejected one-pin changes", checks, positive, flips)


def suffixes(layers, ends, d):
    rows = [tuple([v]*(1 << d)) for v in ends]
    history = [rows]
    for layer in reversed(layers):
        rows = [tuple(rows[f(i, z)][z] for z in cube(d)) for i, f in enumerate(layer)]
        history.append(rows)
    return history[::-1]


def merging():
    # Two equal functions with unequal transition rows after successor merging.
    a, b = suffixes([], (0, 1), 1)[0]
    h = (0, 1)
    assert len({a, b, h}) == 3
    assert tuple((a, b)[x][x] for x in cube(1)) == h
    cases = 0
    for k in (3, 6):
        d = 8
        scan = [[lambda s, z, j=j: (s+bit(z, j)) % k]*k for j in range(d)]
        hold = [[lambda s, z: s]*k for _ in range(3)]
        tail = [[lambda s, z, j=j: s ^ (bit(z, j) & bit(z, j+4))]*2
                for j in range(4)]
        clear = [[lambda s, z: 0]*k]
        padded = suffixes(scan+hold+clear+tail, (0, 1), d)
        expected = tuple(parity(z & (z >> 4)) for z in cube(d))
        assert all(set(rows) == {expected} for rows in padded[:d+4])
        live = suffixes(scan+hold, tuple(int(j == 0) for j in range(k)), d)
        assert all(len(set(row)) == k for row in live[:d-k+2])
        for x in cube(d):
            assert live[0][0][x] == int(x.bit_count() % k == 0)
            for i in range(d+1):
                s = (x & ((1 << i)-1)).bit_count() % k
                assert live[i][s][x] == live[0][0][x]
                cases += 1
    support = 0
    for d in range(1, 9):
        mon = [u for u in cube(d) if u.bit_count()*2 < d]
        for p, k in ((2, 3), (2, 6), (3, 6), (5, 6)):
            for s in range(k):
                rows = ([int((u & z) == u) for u in mon] for z in cube(d)
                        if z.bit_count() % k != s)
                assert rank(rows, p) == len(mon)
                support += 1
    print("live quotient replays, support kernels", cases, support)


def ranks():
    checks = 0
    for n in range(1, 7):
        size = 1 << n
        h = hadamard(n)
        eq = matrix(n, lambda x, y: int(x == y))
        lt = matrix(n, lambda x, y: int(x < y))
        ip3 = matrix(n, lambda x, y: int((x & y).bit_count() % 3 == 0))
        assert rank(h) == rank(h, 0) == rank(eq) == size
        assert rank(lt) == size-1
        assert rank(ip3) == 1 + n + comb(n, 2)
        assert rank(ip3, 0) == sum(comb(n, i) for i in range(n+1) if i % 6 != 3)
        assert rank(matrix(n, lambda x, y: int((x.bit_count()+y.bit_count()) % 6 == 0))) <= 6
        for x, y in product(cube(n), repeat=2):
            # Disjoint rectangles indexed by first differing bit and prefix.
            assert sum((x >> (i+1) == y >> (i+1)) and not bit(x, i) and bit(y, i)
                       for i in range(n)) == lt[x][y]
            assert sum(h[x][j]*h[y][j] for j in cube(n)) == size*eq[x][y]
            checks += 1
    for k in range(1, 43):
        a = sum((-1)**(k-j)*comb(k, j) for j in range(0, k+1, 3))
        b = sum((-1)**(k+6-j)*comb(k+6, j) for j in range(0, k+7, 3))
        assert b == -27*a and (a == 0) == (k % 6 == 3)
    print("inner products, comparisons and orthogonality", checks)


ID = (0, 1, 2)
PERMS = tuple(permutations(ID))
MAPS = tuple(product(ID, repeat=3))


def compose(g, f):
    return tuple(g[i] for i in f)


def action(word):
    a = ID
    for f in word:
        a = compose(f, a)
    return a


def affine(f):
    return (f[1]-f[0]) % 3, f[0]


def check_local():
    # Every vertex has its own raw selector, including constant choices.
    count = 0
    types = Counter()
    for choices in product(tuple(product(ID, repeat=2)), repeat=3):
        table = {x: tuple(f[bit(x, i)] for i, f in enumerate(choices)) for x in cube(3)}
        good = {x for x, f in table.items() if f in PERMS}
        images = set(table[x] for x in good)
        assert len(images) <= 2
        types[len(images)] += 1
        if images:
            assert all((x ^ y ^ z) in good for x, y, z in product(good, repeat=3))
            if len(images) == 2:
                j = next(i for i in ID if len({f[i] for f in images}) == 2)
                assert all((bit(x, j) == bit(y, j)) == (table[x] == table[y])
                           for x, y in product(good, repeat=2))
        count += 1
    print("local ternary selectors", count, "with 0/1/2 permutation tables", list(types[i] for i in ID))


def signature(word):
    # Stop at the latest start of a constant suffix. Zero-based j, or -1.
    right = ID
    j = -1
    for i in reversed(range(len(word))):
        right = compose(right, word[i])
        if len(set(right)) == 1:
            j = i
            break
    events, gaps = [], []
    start = j+1
    for i in range(start, len(word)):
        if word[i] not in PERMS:
            assert len(set(word[i])) == 2
            events.append((i, word[i]))
            gaps.append(action(word[start:i]))
            start = i+1
    gaps.append(action(word[start:]))
    return j, word[j] if j >= 0 else (), tuple(events), tuple(gaps)


def decode(sig):
    j, first, events, gaps = sig
    right = gaps[0]
    for (_, f), g in zip(events, gaps[1:], strict=True):
        right = compose(g, compose(f, right))
    assert len(set(right)) >= 2
    if j >= 0:
        right = compose(right, first)
        assert len(set(right)) == 1
    return right


def matches(word, sig):
    j, first, events, gaps = sig
    if j >= 0 and word[j] != first:
        return False
    start = j+1
    for (i, f), g in zip(events+((len(word), None),), gaps, strict=True):
        gap = word[start:i]
        if any(u not in PERMS for u in gap) or action(gap) != g:
            return False
        if f is not None and word[i] != f:
            return False
        start = i+1
    return True


def decoder_test():
    # All words through four layers. Also test noncanonical alternative witnesses.
    total = ignored = max_r = 0
    for l in range(5):
        for word in product(MAPS, repeat=l):
            sig = signature(word)
            assert decode(sig) == action(word)
            assert matches(word, sig)
            max_r = max(max_r, len(sig[2]))
            ignored += int(sig[0] > 0 and any(g not in PERMS for g in word[:sig[0]]))
            total += 1
    words = list(product(MAPS, repeat=2))
    sigs = set(map(signature, words))
    for word in words:
        assert [s for s in sigs if matches(word, s)] == [signature(word)]
    print("map words, ignored singular prefixes, peak events, disjoint pairs",
          total, ignored, max_r, len(words)*len(sigs))


def permutation_test():
    checks = 0
    for length in range(1, 13):
        n = 3

        def pieces(x, y):
            return [PERMS[(i + (1+2*(i % 2))*bit(x if i % 2 else y, (i//2) % n)) % 6]
                    for i in range(length)]

        outputs = {}
        for x, y in product(cube(n), repeat=2):
            word = pieces(x, y)
            a, b = zip(*(affine(f) for f in word))
            z = action(word)
            assert prod(a) % 3 == affine(z)[0]
            assert sum(v*prod(a[i+1:]) for i, v in enumerate(b)) % 3 == z[0]
            outputs[x, y] = z
            checks += 1
        assert rank(matrix(n, lambda x, y: affine(outputs[x, y])[0])) == 1
        assert rank(matrix(n, lambda x, y: outputs[x, y][0])) <= length
        for f in PERMS:
            a0, b0 = affine(f)
            test = matrix(n, lambda x, y: int(outputs[x, y] == f))
            assert rank(test) <= 2*(1+length**2)
            for x, y in product(cube(n), repeat=2):
                a, b = affine(outputs[x, y])
                assert ((1+a0*a)*2*(1-(b-b0)**2)) % 3 == test[x][y]
    print("permutation products and rank factorizations", checks)


def neg(b):
    return (0, 2, 1) if b else ID


def plus(b):
    return tuple((s+b) % 3 for s in ID)


def toggle(x, y):
    return [plus(-x), neg(y), plus(x), neg(y)]


FOLD = (0, 1, 0)


def streaming():
    count = 0
    for n in range(1, 7):
        for x, y in product(cube(n), repeat=2):
            words = [toggle(bit(x, i), bit(y, i)) for i in range(n)]
            assert action(sum(words, [])) == plus((x & y).bit_count())
            ip = parity(x & y)
            w = sum((p+[FOLD] for p in words), [])
            assert action(w)[:2] == (ip, 1-ip)
            sig = signature(w)
            assert sig[0] == -1 and len(sig[2]) == n
            assert decode(sig) == action(w)
            count += 1
    # Walsh inversion over F3 implements arbitrary block translations.
    tested = 0
    for d in range(1, 7):
        h = hadamard(d)
        tests = list(cube(1 << d)) if d <= 3 else [
            sum(parity(x & (x >> (d//2)) & ((1 << (d//2))-1)) << x for x in cube(d))]
        for table in tests:
            coeff = [sum(h[u][x]*bit(table, x) for x in cube(d))*pow(1 << d, -1, 3) % 3
                     for u in cube(d)]
            for x in cube(d):
                word = []
                for u in cube(d):
                    if coeff[u]:
                        signs = [neg(bit(x, j)) for j in range(d) if bit(u, j)]
                        word.extend(signs+[plus(coeff[u])]+signs[::-1])
                assert len(word) <= (2*d+1)*(1 << d)
                assert action(word) == plus(bit(table, x))
                assert action(word+[FOLD])[:2] == (bit(table, x), 1-bit(table, x))
                tested += 1
    print("useful commutators with and without folds, block translations", count, tested)


def reset_test():
    # Two adaptive vertices address independently chosen literals.
    n = 3
    literals = [tuple([b]*8) for b in (0, 1)]
    literals += [tuple(bit(x, i) ^ b for x in cube(n)) for i in range(n) for b in range(2)]
    steps = list(product(literals, repeat=2))
    cases = 0
    for word in product(steps, repeat=3):
        for x in cube(n):
            s = parity(x)
            v = s
            for f in word:
                v = f[v][x]
            b = 0
            for f, g in reversed(word):
                b ^= f[x]
                if f[x] == g[x]:
                    break
            else:
                b ^= s
            assert b == v
            cases += 1
    print("binary last-reset replays", cases)


def runs_test():
    # Counts of strings avoiding a consecutive run, not Monte Carlo.
    for a in range(1, 9):
        avoid = [1] + [0]*(a-1)
        length = 4 << a
        for _ in range(length):
            avoid = [sum(avoid)] + avoid[:-1]
        assert 2*sum(avoid) <= 1 << length
        mean = [2**(a+1)-2**(i+1) for i in range(a+1)]
        assert mean[-1] == 0
        assert all(2*mean[i] == 2+mean[0]+mean[i+1] for i in range(a))
        for m in range(9):
            for r in range(m+1):
                assert F(sum(comb(m, j) for j in range(r+1)), 2**m) <= 2**r*F(3, 4)**m
    print("run lengths, binomial tails", 8, 8*45)


def submatrix(f, a, b):
    return [[f[x][y] for y in sorted(b)] for x in sorted(a)]


def add_terms(n, records):
    out = matrix(n, lambda _x, _y: 0)
    for a, b, f, _, _ in records:
        for x, y in product(a, b):
            out[x][y] = (out[x][y]+f[x][y]) % 3
    return out


def test_loads():
    # A path carries one rectangle, a coefficient, and two rational weights.
    # Its two endpoints are tracked by a dictionary keyed by final state.
    n = 4
    size = 1 << n
    all_ids = set(cube(n))
    one = matrix(n, lambda _x, _y: 1)
    h = hadamard(n)
    paths = {0: [(all_ids, all_ids, one, F(1), F(1))]}
    products = 0
    for i, mask in enumerate((3, 4, 8)):
        nxt = {0: [], 1: []}
        g = matrix(n, lambda x, y: (-1)**parity(x & y & mask))
        row_cap, col_cap = 0, 0
        for u, records in paths.items():
            edges = []
            for v in (0, 1):
                a = {x for x in cube(n) if bit(x, (i+u) % n) == v}
                edges.append((v, a, all_ids, g))
            if i == 1:
                for code in cube(2):
                    a = {x for x in cube(n) if x % 4 == code}
                    b = {y for y in cube(n) if (y >> 2) == code}
                    for sign in (1, -1):
                        edges.append((u, a, b, matrix(n, lambda x, y: sign)))
            row, col = [0]*size, [0]*size
            for v, a, b, f in edges:
                r = rank(submatrix(f, a, b))
                lwt, rwt = F(r*2, 3), F(3, 2)
                for x in a:
                    row[x] += lwt
                for y in b:
                    col[y] += rwt
                for c, d, w, mu, nu in records:
                    ac, bd = a & c, b & d
                    if not ac or not bd:
                        continue
                    z = matrix(n, lambda x, y: f[x][y]*w[x][y])
                    assert rank(submatrix(z, ac, bd)) <= r*rank(submatrix(w, c, d))
                    nxt[v].append((ac, bd, z, lwt*mu, rwt*nu))
                    products += 1
            row_cap = max(row_cap, max(row))
            col_cap = max(col_cap, max(col))
        if i == 0:
            bound = F(1)
        bound *= row_cap*col_cap
        paths = nxt
    records = paths[0]+paths[1]
    answer = add_terms(n, records)
    assert all(answer[x][y] == h[x][y] % 3 for x, y in product(cube(n), repeat=2))
    left = sum(len(a)*l for a, _, _, l, _ in records)
    right = sum(len(b)*r for _, b, _, _, r in records)
    assert left*right <= size**2*bound
    # A rational upper approximation to sqrt(2) for this finite check.
    assert 99**2 > 2*70**2
    assert (left*right)**70 >= size**169
    for i in range(-4, 6):
        theta = F(2)**i
        keep, lost = [], []
        for rec in records:
            a, b, f, _, _ = rec
            r = rank(submatrix(f, a, b))
            (keep if r*theta**2 <= len(a)*len(b) else lost).append(rec)
        approx = add_terms(n, keep)
        edits = sum(approx[x][y] != answer[x][y] for x, y in product(cube(n), repeat=2))
        assert edits <= sum(len(a)*len(b) for a, b, *_ in lost)
        assert edits**2 <= left*right*theta**2
        assert rank(approx)**2*theta**2 <= left*right
    print("weighted Schur products, complete records, truncations", products, len(records), 10)


def random_union():
    # Ambiguity three would be invisible in an unweighted sum over F3.
    h = hadamard(2)
    accepts = matrix(2, lambda x, y: int(h[x][y] == -1))
    singleton = matrix(2, lambda x, y: int(x == y == 1))
    records = [accepts, singleton, singleton]
    assert sum(z[1][1] for z in records) % 3 == 0
    errors = matrix(2, lambda _x, _y: 0)
    for coeff in product(ID, repeat=3):
        raw = matrix(2, lambda x, y: sum(c*z[x][y] for c, z in zip(coeff, records)) % 3)
        result = matrix(2, lambda x, y: raw[x][y]**2 % 3)
        assert rank(raw) <= sum(map(rank, records))
        assert rank(result) <= rank(raw)**2
        for x, y in product(cube(2), repeat=2):
            errors[x][y] += result[x][y] != accepts[x][y]
    assert all(errors[x][y] == 9*accepts[x][y] for x, y in product(cube(2), repeat=2))
    # Real comparison with a Frobenius and rank charge.
    for f in records+[h]:
        corr = sum(f[x][y]*h[x][y] for x, y in product(cube(2), repeat=2))
        assert corr**2 <= 4*rank(f, 0)*sum(a*a for row in f for a in row)
    print("ambiguous nonzero tests", 27*16)


def quantitative():
    # Exact checks at and between several scales. The imported spectral-plane
    # and rigidity theorems are not inferred from small matrices.
    for a in range(1, 9):
        for k in (0, 1, 3, 7, 31, 1000):
            for r in (0, 1, 3, 9):
                s = k+r+10
                j = (4 << a)*32*s
                tail = F(2)**r*F(3, 4)**(32*s)
                assert 2**(2*k)*tail <= F(1, 2**(2*s))
                upper = 2*k+s+2*j
                assert upper <= 260*(1 << a)*s
                assert 9*((s-1)//9) <= s-1 and 18*((s-1)//9) >= s
    # Entropy-free coarse estimates on the number of trit signatures.
    for t in range(1, 65):
        for r in range(t+1):
            for c in (1, 2, 4):
                q = c+r
                assert sum(comb(t, i) for i in range(r+1)) <= (1+F(t, q))**q*3**q
                assert (1+F(t, c))**c <= (1+F(t, q))**q
    print("affine truncation scales, ternary counting inequalities", 8*6*4, 3*64*67//2)


def main():
    assert os.sched_getaffinity(0) == {6}
    assert os.nice(0) >= 10
    assert 0 < resource.getrlimit(resource.RLIMIT_AS)[0] <= 1 << 30
    for check in (graph_test, sat_test, merging, ranks, check_local, decoder_test,
                  permutation_test, streaming, reset_test, runs_test, test_loads,
                  random_union, quantitative, selectors, differences, signed_controls, dispatch):
        check()
    print("all finite checks passed")



def selectors():
    edges = graph(2)[1]
    assert len(edges) == 4
    checks = examples = moments = 0
    for b in (1, 2, 3):
        groups = [(u, v, *range(4+i*b, 4+(i+1)*b)) for i, (u, v) in enumerate(edges)]
        d = 4+4*b

        def exponent(z, t):
            # Arbitrary data phase, a selector monomial below b, and two local phases.
            mixed = int(z in (2, 5, 6, 8, 10, 11, 14)) ^ quadratic(z, edges)
            mixed ^= int(z in (3, 4, 9, 12, 15))*prod(bits(t, b-1))
            local = bit(z, 0)*parity(t) ^ bit(z, 3)*int(t % 3 == 0)
            return mixed ^ local

        fourth = 0
        for t in cube(4*b):
            data = []
            for z in cube(4):
                a = z | (t << 4)
                val = sum(prod(bit(a, i) for i in edge) for edge in groups) % 2
                data.append(val ^ exponent(z, t))
                if b == 1 or t in (0, 1, (1 << (4*b))-1, 37):
                    for want in (0, 1):
                        clauses, _, _ = cnf(d, groups, b+2, a, want, b+2)
                        assert models(clauses) == int(val == want)
                        examples += 1
            k = matrix(2, lambda x, y: (-1)**data[x | (y << 2)])
            gram = matrix(2, lambda x, u: sum(k[x][y]*k[u][y] for y in cube(2)))
            value = sum(a*a for row in gram for a in row)
            box = 0
            for x, u, y, v in product(cube(2), repeat=4):
                delta = (x ^ u) | ((y ^ v) << 2)
                top = sum(bit(delta, i)*bit(delta, j)*prod(bits(t >> (b*h), b))
                          for h, (i, j) in enumerate(edges) if i < 2 <= j) % 2
                low = sum(exponent(a | (c << 2), t) for a in (x, u) for c in (y, v)) % 2
                entry = k[x][y]*k[u][y]*k[u][v]*k[x][v]
                assert entry == (-1)**(top ^ low)
                box += entry
                checks += 1
            assert value == box
            fourth += value
        n = sum(i < 2 <= j for i, j in edges)
        assert n == 2
        assert F(fourth, (1 << (4*b))*4**4) <= (1-F(1, 8 << b))**n
        moments += 1
    print("selector CNFs, box terms, fourth moments", examples, checks, moments)


def differences():
    count = 0
    for b in range(1, 5):
        nonsing = 0
        for rows in product(cube(b), repeat=b):
            points = [0]
            for row in rows:
                points += [x ^ row for x in points]
            det = int(rank([bits(x, b) for x in rows], 2) == b)
            for base in (cube(b) if b <= 3 else (0,)):
                assert sum((base ^ v) == (1 << b)-1 for v in points) % 2 == det
                count += 1
            nonsing += det
        prob = F(nonsing, 1 << (b*b))
        assert prob == prod(1-F(1, 1 << i) for i in range(1, b+1))
        assert F(1, 4) <= prob <= F(1, 2)
        assert (1-F(1, 2 << b))**(1 << b) >= F(1, 2)
    print("top differences and determinants", count)



def signed_controls():
    n = 4
    count = 0
    for degree in (1, 2):
        monos = [i for i in cube(n) if i.bit_count() <= degree]
        k = degree+1
        bound = 1-F(3, 1 << (k+1))
        for mask in cube(len(monos)):
            values = [0, 0, 0]
            for z in cube(n):
                phase = sum(bit(mask, j)*(z & u == u) for j, u in enumerate(monos))
                values[z.bit_count() % 3] += (-1)**phase
            a, b, c = values
            squared = F(a*a+b*b+c*c-a*b-a*c-b*c, 1 << (2*n))
            assert squared**(1 << (k-1)) <= bound**n
            count += 1
        # Pair of roots with opposite exponents sums to -1 exactly.
        for h in cube(k):
            vals = []
            for bit0 in (0, 1):
                exponent = sum((-1)**parity(s)*(bit0 ^ parity(s & h)) for s in cube(k))
                assert exponent == (0 if h+1 < 1 << k else (2*bit0-1)*(1 << (k-1)))
                vals.append(exponent % 3)
            assert sorted(vals) == ([0, 0] if h+1 < 1 << k else [1, 2])
    print("signed expansion controls", count)


def dispatch():
    # On malformed templates the example fallback decides the supplied CNF.
    edges = graph(2)[1]
    cases = 0
    for polarity in (0, 1):
        _, base, layout = cnf(4, edges, 2, 0, polarity)
        positions = [layout.index(i) for i in range(4)]
        for z, want in product(cube(4), (0, 1)):
            clauses, form, _ = cnf(4, edges, 2, z, want)
            stream = []
            for i, j in edges:
                stream.extend(toggle(form[positions[i]], form[positions[j]])+[FOLD])
            saved = action(stream)[0]
            assert saved == quadratic(z, edges)
            valid = recognize(form, base, layout)
            assert valid == (want == polarity)
            actual = models(clauses)
            answers = tuple(int(b == polarity) if valid else actual for b in (0, 1))
            assert answers[saved] == actual and 1-answers[saved] == 1-actual
            assert (answers[0] != answers[1]) == valid
            cases += 1
    print("all-input dispatch on in-template and alternate formulas", cases)


if __name__ == "__main__":
    main()
