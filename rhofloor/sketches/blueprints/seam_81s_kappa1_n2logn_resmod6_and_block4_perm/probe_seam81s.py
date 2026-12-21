"""Finite certificates for the arguments in SEAM_REPORT.md."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod


def require(ok, name):
    if not ok:
        raise RuntimeError(name)


def rank(rows, p=3):
    pivots = {}
    for raw in rows:
        row = [a % p for a in raw]
        for col, x in enumerate(row):
            if x:
                if col in pivots:
                    # Use slice assignment to preserve the enumeration.
                    row[:] = [(a - x*b) % p for a, b in zip(row, pivots[col], strict=True)]
                else:
                    pivots[col] = [(a * pow(x, -1, p)) % p for a in row]
                    break
    return len(pivots)


def closure(rows, n, q):
    base = [rank(rows, p) for p in (2, 3)]
    scores = {}
    for mask in range(1 << n):
        projected = [tuple(x for i, x in enumerate(row) if not (mask >> i) % 2)
                     for row in rows]
        dim = sum(base) - sum(rank(projected, p) for p in (2, 3))
        scores[mask] = q*dim - mask.bit_count()
    top = max(scores.values())
    union = 0
    for mask in scores:
        if scores[mask] == top:
            union |= mask
    require(scores[union] == top, 'largest')
    return union, top


def crt():
    hist = Counter()
    for bits in product((0, 1), repeat=9):
        outputs = tuple(int(sum(bits[k:k+3]) >= 2) for k in (0, 3, 6))
        if outputs == (1, 0, 0):
            hist[sum(bits) % 6] += 1
    rows = [(1, 1, 1, 0, 0, 0), (0, 1, 1, 0, 0, 0),
            (0, 0, 0, 1, 1, 1), (0, 0, 0, 3, 3, 0)]
    singles = tuple(closure([row], 6, 1) for row in rows)
    require(singles == ((0, 0), (6, 0), (0, 0), (0, 0)), 'single-score closure')
    states = [closure(rows[:k], 6, 1) for k in range(5)]
    for (x, a), (y, b) in zip(states, states[1:]):
        require(x & y == x and 0 <= b-a <= 2, 'nested')
    loads = []
    for h in range(2, 7):
        traffic = Counter()
        for x, y in product(range(1 << h), repeat=2):
            start = x
            for i in range(h):
                if ((start ^ y) >> i) % 2:
                    traffic[start, i] += 1
                    start ^= 1 << i
            require(start == y, 'cube routing')
        require(len(traffic) == h*(1 << h) and len(set(traffic.values())) == 1, 'load')
        loads.append(max(traffic.values()))
        m = h*(1 << (h-1))
        q = 256*(6*m+1).bit_length()
        require(36*m*23**(q//2) < 24**(q//2), 'characters')
    return tuple(hist[i] for i in range(6)), tuple(a for pair in states for a in pair), tuple(loads)


def price(parents, terminals):
    # An empty held position can propagate an uncovered terminal path.
    n = len(parents)
    reached = 0
    for limit in range(1, n+1):
        stack = [0]
        seen = {0}
        while stack:
            held = stack.pop()
            reached |= held
            uncovered = 0
            for i, src in enumerate(parents):
                bit = 1 << i
                if bit & held:
                    new = held ^ bit
                else:
                    if (terminals & bit) or (src & uncovered):
                        uncovered |= bit
                    if src & uncovered or held.bit_count() == limit:
                        continue
                    new = held | bit
                if new not in seen:
                    seen.add(new)
                    stack.append(new)
        if reached == (1 << n)-1:
            return limit
    raise RuntimeError('no schedule')


def path_check():
    # Four terminals funnel through the same two nonterminals.
    parents = (0, 0, 0, 0, 3, 12, 48, 64, 64, 64, 64)
    term = 15 | (15 << 7)
    starts = []
    for i, src in enumerate(parents):
        starts.append([(i,)] if src == 0 else
                      [p+(i,) for j in range(i) if src & (1 << j) for p in starts[j]])
    paths = sum(starts[7:], [])
    require(set.intersection(*map(set, paths)) == {6}, 'common cut')
    require({(p[0], p[-1]) for p in paths} == set(product(range(4), range(7, 11))), 'complete')
    compressed = (0,)*4 + (15,)*4
    return (len(paths), price(parents, term), price(parents, 2047), price(compressed, 255))


def split():
    # Multiply both sides by three. Compare logs by integer powers.
    count = tight = 0
    for a, c, o in product(range(1, 17), range(13), range(13)):
        power = 3*(c+o)
        left = (2+c+a)**power
        right = (2+c)**power * (1 << min(a, o))
        require(left >= right > 0, 'drop')
        tight += int(left == right)
        count += 1
    return count, tight


def flow(left, right, r):
    # Input and output loads for the proof's short and long path rules.
    starts = (left[0],) if len(left) < r else left[-r:][:r//2]
    received = Counter()
    sent = Counter()
    losses = 0
    ratio = F()
    for start in starts:
        pos = left.index(start)
        eligible = set.intersection(*left[pos:])
        load = F(1, len(starts)*len(eligible))
        capacity = 1 if len(left) < r else F(1, len(start))
        ratio = max(ratio, F(load, capacity))
        for z in eligible:
            sent[z] += load
            head = next((i for i, s in enumerate(right) if z not in s), len(right))
            received[head, z] += load
            losses += int(head != len(right))
    require(sum(sent.values()) == sum(received.values()) == 1, 'unit flow')
    return (len(sent), len(received), losses, ratio, max(received.values()))


def scales():
    short = [set(range(i, i+32)) for i in range(4)]
    long = [set(range(i, i+32*(1 << (i//2)))) for i in range(8)]
    end = [set(range(i, 300)) for i in range(8, 13)]
    return flow(short, end, 8), flow(long, end, 8)


def profile():
    rows = []
    for j in (4, 8, 16, 32):
        ell = 1 << j
        g = j+1
        f = F(ell, g*g)
        bands = 2*j+4
        factor = (1+512**2*f)**bands
        rows.append((factor.numerator.bit_length()-factor.denominator.bit_length(),
                     f*g*g, F(g, ell)*f))
    return tuple(x for row in rows for x in row)


def transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def powers(forms, cap):
    # Sparse coefficient multiplication, before or after square projection.
    n = len(forms[0])
    poly = {(0,)*n: 1}
    for form in forms:
        nxt = defaultdict(int)
        for term, value in poly.items():
            for i, x in enumerate(form):
                if x and term[i] < cap:
                    key = term[:i] + (term[i]+1,) + term[i+1:]
                    nxt[key] += x*value
        poly = {k: v % 3 for k, v in nxt.items() if v % 3}
    return poly


H = ((1, 1), (1, -1))
D = ((1, 1, 1), (1, 1, 0), (1, 0, 1))
E = ((0, 1, 1), (1, -1, 0), (1, 0, -1))


def block(matrix, repeats):
    n = len(matrix)
    return tuple((0,)*(n*i) + row + (0,)*(n*(repeats-i-1))
                 for i in range(repeats) for row in matrix)


def completion(columns, k):
    n = len(columns)
    for chosen in combinations(columns, k):
        if chosen:
            yield {tuple(1-x for x in key): v for key, v in powers(chosen, 1).items()}
        else:
            yield {(1,)*n: 1}


def cofactor(matrix):
    columns = transpose(matrix)
    keys = tuple(tuple(int(i == j) for i in range(len(matrix))) for j in range(len(matrix)))
    return tuple(tuple(p.get(k, 0) for k in keys) for p in completion(columns, len(matrix)-1))


def four(leak):
    mat = tuple(row+(0, 0) for row in H) + tuple(x+y for x, y in zip(leak, H, strict=True))
    cols = transpose(mat)
    require(rank(cols) == 4 and not powers(cols, 1), 'sign diagonal')
    co = rank(cofactor(mat))
    cube = powers(cols, 2)
    q = [[0]*4 for _ in range(4)]
    for term, v in cube.items():
        if term.count(2) == 1:
            q[term.index(2)][term.index(0)] = v
    require(rank(q) == co, 'cube derivative')
    # Degree-two component of the ordinary ideal, including linear multiples.
    basis = list(completion(cols, 2))
    for p in completion(cols, 3):
        for i in range(4):
            basis.append({tuple(a+int(j == i) for j, a in enumerate(t)): x for t, x in p.items()})
    keys = sorted(set().union(*basis))
    dim = rank([[p.get(k, 0) for k in keys] for p in basis])
    if co <= 1:
        # Recover the two independent planes in the completion ideal.
        # A shear is needed when exactly one of the leakage columns is nonzero.
        top = ((1, 1, 0, 0), (-1, 1, 0, 0))
        lower = ((0, 0, 1, 0), (0, 0, 0, 1))
        for lower_form in lower:
            lam = tuple(sum(a*b for a, b in zip(col[2:], lower_form[2:], strict=True))
                        for col in cols[:2])
            fix = (0, 0, 0, 0)
            if bool(lam[0]) != bool(lam[1]) and not all(any(c[2:]) for c in cols[:2]):
                j = int(lam[1] != 0)
                # Modulo the other top generator u1*u2 = (+/-) p_j^2.
                fix = tuple((-1)**j * lam[j] * x for x in top[j])
            corrected = tuple(a+b for a, b in zip(lower_form, fix, strict=True))
            for p in top:
                trial = powers((p, corrected), 2)
                full = sorted(set(keys).union(trial))
                require(rank([[v.get(k, 0) for k in full] for v in basis+[trial]]) == dim,
                        'ideal membership')
    return (co, len(cube), sum(map(any, q)), sum(map(any, transpose(q))), dim)


def total_rank(r, s):
    n = len(r)
    require(rank(r) == rank(s) == n, 'arms')
    d = 0
    for k in range(n+1):
        cols = [powers(c, 1) if c else {(0,)*n: 1}
                for c in combinations(transpose(s), n-k)]
        d += rank([[sum(x*f.get(t, 0) for t, x in p.items()) for f in cols]
                   for p in completion(transpose(r), k)])
    return d


def extras():
    core = block(D, 2)
    r = tuple(row+(1, (-1)**i) for i, row in enumerate(core)) + tuple((0,)*6+row for row in H)
    return (rank(cofactor(D)), rank(cofactor(E)), total_rank(r, block(H, 4)),
            total_rank(r, block(((1,),), 8)))


def planes():
    dims = []
    for m in range(1, 5):
        basis = block(D, m)
        n = len(basis)
        h = tuple(int(i < 4) for i in range(n))
        products = [powers((h, h)+tuple(basis[3*i+v] for i, v in enumerate(x)), 1)
                    for x in product(range(3), repeat=m)]
        keys = sorted(set().union(*products))
        dims.append(rank([[p.get(k, 0) for k in keys] for p in products]))
    return tuple(dims)


def incidence(r, s, w, base):
    # Local R choices already unmixed. Represent an S choice by its missing row.
    allrows = frozenset().union(*map(frozenset, r+s))
    extra = len(w) != 0
    choices = tuple(product(*r))
    coeff = cofactor(base)
    terms = []
    for idx in product(range(len(base)), repeat=len(s)):
        chosen = []
        for omitted in product(range(len(base)), repeat=len(s)):
            factor = prod(coeff[i][j] for i, j in zip(idx, omitted, strict=True)) % 3
            if factor:
                used = frozenset(v for b, j in zip(s, omitted, strict=True)
                                 for pos, v in enumerate(b) if pos != j)
                chosen.append((used, factor))
        terms.append(chosen)
    matrix = []
    for choice in choices:
        row = []
        for col in terms:
            value = 0
            for used, mult in col:
                if used.isdisjoint(choice):
                    missing = allrows.difference(choice, used)
                    require(len(missing) == int(extra), 'omitted count')
                    value += mult * (w[next(iter(missing))] if extra else 1)
            row.append(value % 3)
        matrix.append(row)
    return matrix


def matching_width(mat):
    # Find an actual matched minor by augmenting one row at a time.
    owner = {}

    def extend(i, seen):
        for j, x in enumerate(mat[i]):
            if x and j not in seen:
                seen.add(j)
                if j not in owner or extend(owner[j], seen):
                    owner[j] = i
                    return True
        return False

    for i in range(len(mat)):
        extend(i, set())
    widths = tuple(sum(int(mat[i][j] != 0) for j in owner) for i in owner.values())
    score = sum(F(1, a) for a in widths)
    d = rank(mat)
    require(score <= d <= len(owner), 'reciprocal')
    return (len(owner), sum(widths), score, d)


def pairs():
    eye = ((1, 0), (0, 1))
    r = ((1, 2), (3, 4), (5, 6), (7, 8), (9, 10))
    s = ((0, 1), (2, 3), (5, 6), (7, 10), (8, 9))
    weights = ((1, 1, 1, 1, 1), (1, 0, 0, -1, 0), (1, 0, 1, 0, 1))
    out = []
    for w in weights:
        mat = incidence(r, s, w+(1,)*6, eye)
        profile = matching_width(mat)
        path = [[w[0], w[1], 0], [0, w[2], w[3]], [0, 0, w[4]]]
        require(profile[-1] == 4*rank(path), 'bidiagonal')
        out.extend(profile)
    return tuple(out)


def triples():
    r = ((0, 1, 2), (3, 4, 5), (6, 7, 8))
    s = ((0, 3, 6), (1, 4, 7), (2, 5, 8))
    different = s[:2] + ((2, 5, 9),)
    eye = block(((1,),), 3)
    out = []
    for shape, w in ((s, ()), (different, (1,)*10)):
        p = matching_width(incidence(r, shape, w, eye))
        d = rank(incidence(r, shape, w, D))
        require(p[-1] == d and d*3**3 >= 4**3, 'triple bound')
        out.extend(p)
    out.append(rank(incidence(r, s, (), E)))
    return tuple(out)


def cycle_counts():
    counts = []
    for m in range(3, 9):
        n = sum(all((j-i) % m in (0, 1, 2) for i, j in enumerate(pi))
                for pi in permutations(range(m)))
        require(n*3**m >= 4**m, 'capacity')
        counts.append(n)
    return tuple(counts)


def compute():
    hist, states, load = crt()
    short, long = scales()
    return dict(residues=hist, closure=states, cube=load, cut=path_check(),
                split=split(), short=short, long=long, growth=profile(),
                direct=four(((0, 0), (0, 0))), shear=four(((1, 0), (0, 0))),
                dense=four(((1, 1), (1, 1))), mixed=four(((1, 0), (1, 0))),
                coordinate=four(((1, 1), (0, 0))), overlapping=four(((1, 0), (0, 1))),
                extras=extras(), planes=planes(), pairs=pairs(),
                triples=triples(), cubic=cycle_counts())



REFERENCE = dict(
    residues=(0, 0, 3, 19, 33, 9),
    closure=(0, 0, 0, 0, 7, 1, 7, 1, 63, 1),
    cube=(2, 4, 8, 16, 32), cut=(16, 4, 4, 5), split=(2704, 16),
    short=(29, 29, 9, F(1, 29), F(1, 29)),
    long=(60, 60, 20, F(8, 25), F(25789, 920400)),
    growth=(209, 16, F(1, 5), 394, 256, F(1, 9), 930, 65536, F(1, 17),
            2714, 4294967296, F(1, 33)),
    direct=(0, 4, 0, 0, 4), shear=(1, 6, 1, 2, 6),
    dense=(1, 6, 2, 1, 6), mixed=(1, 8, 2, 2, 6),
    coordinate=(1, 6, 1, 1, 6), overlapping=(2, 8, 2, 2, 7),
    extras=(3, 1, 48, 180), planes=(1, 7, 21, 63),
    pairs=(12, 20, 8, 12, 8, 8, 8, 8, 12, 12, 12, 12),
    triples=(6, 6, 6, 6, 10, 18, F(20, 3), 10, 1),
    cubic=(6, 9, 13, 20, 31, 49))


def data_checks():
    witness = compute()
    obligations = {}
    mutations = {}
    for name, vector in REFERENCE.items():
        obligations[name] = lambda trial, key=name: trial[key] == REFERENCE[key]
        for i, value in enumerate(vector):
            damaged = witness.copy()
            damaged[name] = vector[:i] + (value+1,) + vector[i+1:]
            mutations[f'{name}.{i}'] = (name, damaged)
    return witness, obligations, mutations


def main():
    witness, obligations, edits = data_checks()
    require(witness == REFERENCE, 'certificate')
    for name, test in obligations.items():
        require(test(witness), name)
    for label, (key, damaged) in edits.items():
        require(not obligations[key](damaged), label)
    print('crt', witness['residues'], witness['closure'], witness['cube'])
    print('paths', witness['cut'], witness['split'], witness['short'], witness['long'])
    print('blocks', *(witness[x] for x in ('direct', 'shear', 'coordinate', 'overlapping', 'dense', 'mixed')))
    print('extras', witness['extras'], 'planes', witness['planes'])
    print('pairs', witness['pairs'], 'triples', witness['triples'], 'cubic', witness['cubic'])
    print('targeted', len(edits))


if __name__ == '__main__':
    main()

