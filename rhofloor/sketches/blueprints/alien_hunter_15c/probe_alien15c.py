"""Finite certificates for 15C. Run with -W error -B, assertions enabled."""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, log2, lcm
from random import Random


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)


def span(rows):
    out = [0]
    for v in rows:
        out += [x ^ v for x in out]
    return out


def mul(a, b, modulus):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
        b >>= 1
    return c


def anf(values):
    a = list(values)
    for i in range(len(a).bit_length() - 1):
        for j in range(len(a)):
            if (j >> i) & 1:
                a[j] ^= a[j ^ (1 << i)]
    return a


def cube(n):
    m = {5: 37, 7: 131}[n]
    return [mul(mul(i, i, m), i, m) for i in range(1 << n)]


def cube_five_exact():
    # Truth vectors vanish at 0. Helpers are reduced modulo linear terms.
    xy = cube(5)
    inv = [xy.index(i) for i in range(32)]
    units = [1 << i for i in range(5)]
    linear = span([sum(1 << x for x in range(32) if x & i) for i in units])

    def components(values):
        return [sum(1 << x for x, v in enumerate(values) if v & i)
                ^ linear[sum(j for j in units if values[j] & i)] for i in units]

    def products(wires):
        for i, x in enumerate(wires):
            for j in range(i):
                yield (x & wires[j]) ^ linear[i & j & 31]

    def closure(target, helpers):
        space = set(span(target + helpers))
        current = {0}
        wires = linear[:]
        while True:
            if len(current) == len(space):
                return True
            for v in products(wires):
                if v not in current and v in space:
                    current |= {x ^ v for x in current}
                    wires += [x ^ v for x in wires]
                    break
            else:
                return False

    blades = sorted(set(products(linear)) - {0})
    target = components(xy)
    u = span(target)
    cosets = sorted({min(g ^ v for v in u) for g in blades})
    assert len(blades) == 155 and len(cosets) == 31 and 0 not in cosets
    six = sum(closure(target, [g]) for g in cosets)
    seven = next((g, h) for g, h in combinations(cosets, 2)
                 if closure(target, [g, h]))
    print("cube5 forward reachable six spaces", six, "seven helpers", seven)

    # If 7 gates suffice, the first three reach a nonzero target combination.
    # Input field scaling makes that combination the first component.
    target = components(inv)
    h = target[0]
    assert rank(target) == 5
    assert all(max(i.bit_count() for i, v in enumerate(anf(
        [a >> j & 1 for j in range(32)])) if v) == 3 for a in span(target)[1:])
    cand = set()
    for g in blades:
        wires = linear + [x ^ g for x in linear]
        first = {min(v, v ^ g) for v in products(wires)}
        assert min(h, h ^ g) not in first
        # Last gate (second_helper + u) * v, or no second helper in it.
        for i, v in enumerate(wires[1:], 1):
            hit = {(v & w) ^ linear[i & j & 31] ^ h for j, w in enumerate(wires)}
            hit |= {x ^ g for x in hit}
            for b in first:
                p = b & v
                if p in hit or (p ^ b) in hit:
                    cand.add((g, b))
        # A third product of old wires can use b only in the readout.
        for b in first:
            if min(b ^ h, b ^ g ^ h) in first:
                cand.add((g, b))
    assert not six and not cand
    bs = set(blades)
    scalar = next((i, a, b, c)
                  for i in range(1, 32) for a, b in combinations(blades, 2)
                  for c in (0, a, b, a ^ b)
                  if (h ^ c ^ ((a ^ b) & linear[i])) in bs)
    print("cube5 inverse 3-product candidates", len(cand), "scalar four", scalar)


def entropy(x):
    return -x * log2(x) - (1-x) * log2(1-x) if 0 < x < 1 else 0.


def root(fun, a=0., b=.5):
    for _ in range(52):
        m = (a+b)/2
        if fun(m) > 0:
            b = m
        else:
            a = m
    return (a+b)/2


def log_less(bound, *terms):
    """Prove sum(multiplier * log2(base)) < bound by clearing denominators."""
    d = lcm(Q(bound).denominator, *(Q(q).denominator for q, _ in terms))
    value = Q(1, 2)**int(d*bound)
    for q, base in terms:
        value *= Q(base)**int(q*d)
    assert value < 1


def ent_terms(x, sign=1):
    return [(sign*x, 1/x), (sign*(1-x), 1/(1-x))]


def certificates():
    for x, lower, upper in ((".056", ".31", ".312"), (".016", ".117", ".119"),
                            (".46", ".995", ".997")):
        log_less(-Q(lower), *ent_terms(Q(x), -1))
        log_less(Q(upper), *ent_terms(Q(x)))
    x = Q(".165")
    log_less(1-2*x-Q(".001"), *ent_terms(x))
    for y in (x, 2*x):
        log_less(2*y-1, *ent_terms((Q(".416")-y)/(1-y), y-1))
    for k, r, z, w in [(Q(".088"), Q(".0265"), Q(".028"), None),
                        (Q(".1025"), Q(".0292"), Q(".0283"), Q(".0693"))]:
        a = 2*(k+r)
        b = Q(1) if w is None else Q(".6573")
        log_less(0, (k, (1+b)*(1+b*b)/b), *ent_terms(r, -1))
        log_less(1-a-2*r, *ent_terms(k), *ent_terms(r))
        log_less(1-a-2*k, *ent_terms(k))
        log_less(1-a, (1, 1+4*z), (-a, 1+2*z),
                 (k, 4/z if w is None else (1+w/z)*(1+w*w/z)/w))
        assert k < Q(".995")*x*(1-a-k)
    # Original fixed header with slight slack above factor four.
    k, r, f, z = Q(".061"), Q(".0167"), Q("4.01"), Q(".026")
    m = 1-(f+3)*k-2*r
    log_less(-2*k, *ent_terms(r, -1))
    log_less(m-2*k, (m, 1+4*z), (1-m, 1+z), (-k, z))
    log_less(m-2*r, *ent_terms(r), *ent_terms(k))
    log_less(m-2*k, *ent_terms(k))


def rates():
    certificates()
    b = root(lambda x: 2*x**3+x*x-1, .5, 1)
    c = log2((1+b)*(1+b*b)/b)
    print("weighted exponent", c, "abstract gain", log2(1+2**(-c))/c)
    for scheme, coeff in (("fixed 4.5", 2), ("fixed 4", 2),
                          ("stream full", 2), ("stream filtered", c)):
        def gap(k):
            r = root(lambda x: entropy(x)-coeff*k)
            a = 2*(k+r)
            if scheme.startswith("fixed"):
                m = 1-a-(1+float(scheme.split()[1]))*k
                z = root(lambda x: 4*m*x/(1+4*x)+(1-m)*x/(1+x)-k)
                return m*log2(1+4*z)+(1-m)*log2(1+z)-k*log2(z)+2*k-m
            def profile(z):
                if coeff == 2:
                    return 1., 4/z
                t = root(lambda x: 2*x**3/z+x*x-z, 0., 1.)
                return t/(t+z)+t*t/(t*t+z), (1+t/z)*(1+t*t/z)/t
            z = root(lambda x: 4*x/(1+4*x)-a*2*x/(1+2*x)-k*profile(x)[0])
            return log2(1+4*z)+a*(1-log2(1+2*z))+k*log2(profile(z)[1])-1
        k = root(gap, .05, .11)
        r = root(lambda x: entropy(x)-coeff*k)
        print("envelope", scheme, "k,r,gain", *(round(v, 10) for v in (k, r, k-r)))
    for n in (28, 128, 512, 1024):
        k = (2*n)//5
        m = sum(comb(k+1, i)*comb(k-1, j)
                for i in range(k+2) for j in range((k+1-i)//2+1)) - 1
        r = next((j for j in range(n//2+1)
                  if comb(n, j) >= (1 << (n-1).bit_length())*m), None)
        print("filtered n,k,row bits,r,formal price", n, k, m.bit_length(), r,
              None if r is None else 2*n+k-r-2)


def bits(indices):
    return sum(1 << i for i in indices)


def deposit(v, indices):
    return bits(j for i, j in enumerate(indices) if (v >> i) & 1)


def extract(v, indices):
    return bits(i for i, j in enumerate(indices) if (v >> j) & 1)


@lru_cache(None)
def orientations(length, weight):
    return list(combinations(range(length), weight))


@lru_cache(None)
def book(length, weight, high):
    sets = orientations(length, weight)
    c, t = (len(sets)-1).bit_length(), max(0, length-2*weight)
    enc, dec = {}, {}
    for index, patch in enumerate(sets):
        if index >> t != high:
            continue
        free = [j for j in range(length) if j not in patch]
        for payload in range(1 << max(0, t-c)):
            for i in range(1 << len(free)):
                base = deposit(i, free)
                face = [base ^ deposit(j, patch) for j in range(1 << weight)]
                if dec.keys().isdisjoint(face):
                    enc[index, payload] = base
                    for point in face:
                        dec[point] = (index, payload)
                    break
            else:
                raise AssertionError("greedy packing failed")
    return enc, dec


def inner_code():
    # Independent conditional-expectation test, m=3, W=32, delta=11.
    weights = [0]*7
    assert 7*sum(comb(32, j) for j in range(11)) < 2**32
    for left in reversed(range(32)):
        tail = [sum(comb(left, j) for j in range(min(11-i, left+1))) for i in range(33)]
        candidates = [[w+((u & col).bit_count() % 2)
                       for u, w in enumerate(weights, 1)] for col in range(8)]
        weights = min(candidates, key=lambda a: sum(tail[i] for i in a))
    assert min(weights) >= 11
    return min(weights)


INNER = [bits(i-1 for i in range(1, 8) if (i & x).bit_count() % 2) for x in range(8)]
LENS = (51, 12, 7, 7, 7, 7, 7, 3)
N = sum(LENS)
REGIONS = [tuple(range(sum(LENS[:i]), sum(LENS[:i+1]))) for i in range(len(LENS))]
ROWS = [(0, 50), (51, 52), (64, 65), (N-2, N-1), (1, 70)]
KEYS = [(0, (49,)), (1, (70,)), (2, (0, N-1)), (2, (65, 66)),
        (3, (N-2, N-1)), (4, (51, 52)), (4, (49, 50))]
COUNTS = {p: list(combinations_with_replacement(range(len(LENS)), p)) for p in range(3)}


@lru_cache(None)
def header(msg):
    out = []
    for x in range(7):
        v = 0
        for i in reversed(range(4)):
            v = mul(x, v, 11) ^ (msg >> (3*i) & 7)
        out.append(v)
    return tuple(out), sum(INNER[v] << (7*i) for i, v in enumerate(out))


@lru_cache(None)
def read_header(word):
    # Small outer alphabet permits explicit bounded-distance RS enumeration.
    nearest, confidence = [], []
    for i in range(7):
        v = word >> (7*i) & 127
        d, x = min(((w ^ v).bit_count(), j) for j, w in enumerate(INNER))
        nearest.append(x)
        confidence.append(max(0, 4-2*d))
    for threshold in sorted({0, *confidence} - {4}):
        keep = [i for i, v in enumerate(confidence) if v > threshold]
        if len(keep) < 4:
            continue
        for msg in range(1 << 9):
            symbols, clean = header(msg)
            if (2*sum(nearest[i] != symbols[i] for i in keep) <= len(keep)-4
                    and (word ^ clean).bit_count() <= 2):
                return msg
    raise ValueError("header")


def geometry(side, d, positions):
    patch = [tuple(j for j in part if j in positions) for part in REGIONS]
    msg = side | ((d-1) << 2) | (COUNTS[len(positions)].index(
        tuple(i for i, p in enumerate(patch) for _ in p)) << 3)
    return patch, msg


@lru_cache(None)
def layout(side, key):
    row, col = key
    positions = (ROWS[row], col, ())[side]
    patch, msg = geometry(side, len(col), positions)
    stream, size = 0, 0

    def send(x, width):
        nonlocal stream, size
        assert x < 1 << width
        stream |= x << size
        size += width

    blocks = []
    for i, (part, p) in enumerate(zip(REGIONS, patch)):
        choices = orientations(len(part), len(p))
        rank_p = choices.index(tuple(part.index(x) for x in p))
        c = (len(choices)-1).bit_length()
        t = max(0, len(part)-2*len(p))
        if i < 2:
            blocks.append((rank_p, c))
        else:
            send(rank_p >> t, max(c-t, 0))
            blocks.append((rank_p, rank_p >> t, max(t-c, 0)))
    for idx, c in blocks[:2]:
        send(idx, c)
    if side != 0:
        send(row, 3)
    if side != 1:
        send(orientations(N, len(col)).index(col), (comb(N, len(col))-1).bit_length())
    word = header(msg)[1]
    for i, (idx, high, extra) in enumerate(blocks[2:], 2):
        enc, _ = book(LENS[i], len(patch[i]), high)
        word |= deposit(enc[idx, stream & ((1 << extra)-1)], REGIONS[i])
        stream >>= extra
        size -= extra
    assert size <= 0 and stream == 0
    symbols = tuple(j for j in REGIONS[1] if j not in positions)[:10]
    return word, positions, symbols


def encode(side, key, v, z):
    base, patch, symbols = layout(side, key)
    return (base ^ deposit((v, v >> 2, 0)[side], patch)
            ^ deposit(z | (mul(z, v, 37) << 5), symbols))


@lru_cache(None)
def unpack(h, blocks):
    msg = read_header(h)
    side, d = msg & 3, ((msg >> 2) & 1)+1
    w = (2, d, 0)[side]
    places = COUNTS[w][msg >> 3]
    weights = [places.count(i) for i in range(len(LENS))]
    sizes = [(comb(length, weight)-1).bit_length()
             for length, weight in zip(LENS, weights)]
    indices = [None]*len(LENS)
    stream, size = 0, 0
    for i, point in enumerate(blocks, 2):
        extra = max(0, LENS[i]-2*weights[i])-sizes[i]
        if extra >= 0:
            indices[i], payload = book(LENS[i], weights[i], 0)[1][point]
            stream |= payload << size
            size += extra

    def take(width):
        nonlocal stream
        value = stream & ((1 << width)-1)
        stream >>= width
        return value

    for i, point in enumerate(blocks, 2):
        if indices[i] is None:
            high = take(sizes[i]-max(0, LENS[i]-2*weights[i]))
            indices[i], _ = book(LENS[i], weights[i], high)[1][point]
    indices[0], indices[1] = take(sizes[0]), take(sizes[1])
    patch = tuple(part[j] for i, part in enumerate(REGIONS)
                  for j in orientations(LENS[i], weights[i])[indices[i]])
    row = ROWS.index(patch) if side == 0 else take(3)
    col = patch if side == 1 else orientations(N, d)[take((comb(N, d)-1).bit_length())]
    if (row, col) not in KEYS:
        raise ValueError("inactive")
    return side, (row, col)


def cycle(point, step):
    try:
        side, key = unpack(point & ((1 << 51)-1),
                           tuple(extract(point, p) for p in REGIONS[2:]))
        packed = extract(point, layout(side, key)[2])
        z = packed & 31
        if z:
            inv = next(x for x in range(1, 32) if mul(x, z, 37) == 1)
            v = mul(packed >> 5, inv, 37)
            if v < 1 << (2+len(key[1])) and encode(side, key, v, z) == point:
                return encode((side+step) % 3, key, v, z)
    except (KeyError, ValueError, IndexError):
        pass
    return point


def packing():
    books = requests = 0
    for length in range(1, 10):
        for w in range(length+1):
            t = max(0, length-2*w)
            for high in range(((comb(length, w)-1) >> t)+1):
                enc, dec = book(length, w, high)
                assert len(enc)*(1 << w) == len(dec)
                requests += len(enc)
                books += 1
    for sent in INNER:
        for received in range(128):
            a, j = min(((b ^ received).bit_count(), i) for i, b in enumerate(INNER))
            c = max(0, 4-2*a)
            assert 4+(-c if INNER[j] == sent else c) <= 2*(received ^ sent).bit_count()
    # Including errors on either of the two ignored tail positions.
    msg = 177
    for w in range(3):
        for error in combinations(range(51), w):
            assert read_header(header(msg)[1] ^ bits(error)) == msg
    print("books,requests,inner min,header patterns", books, requests, inner_code(), 1327)
    perm = {}
    for key in KEYS:
        for v, z in product(range(1 << (2+len(key[1]))), range(1, 32)):
            tri = [encode(side, key, v, z) for side in range(3)]
            for x, y in zip(tri, tri[1:]+tri[:1]):
                assert x not in perm and cycle(x, 1) == y and cycle(y, -1) == x
                perm[x] = y
    assert set(perm) == set(perm.values()) and cycle(0, 1) == 0
    for x in perm:
        if x ^ (1 << 50) not in perm:
            assert cycle(x ^ (1 << 50), 1) == x ^ (1 << 50)
    tests = 0
    for i, row in enumerate(ROWS):
        endpoints = [p for x, y in perm.items() if x & bits(row) == bits(row) for p in (x, y)]
        columns = [bits(j for j, x in enumerate(endpoints) if (x >> b) & 1) for b in range(N)]
        d = next(len(c) for r, c in KEYS if i == r)
        for deg in range(d+1):
            for col in orientations(N, deg):
                result = (1 << len(endpoints))-1
                for j in col:
                    result &= columns[j]
                assert result.bit_count() % 2 == ((i, col) in KEYS)
                tests += 1
    print("codec N,cycles,moved points,moments", N, len(perm)//3, len(perm), tests)


def detector(n, k, modulus):
    # Bit-packed field coordinates of the retained minors, indexed by column set.
    @lru_cache(None)
    def minor(rows, cols):
        if not rows:
            return 1
        v = 0
        for j in cols:
            x = 1 << j
            for _ in range(rows[0]):
                x = mul(x, x, modulus)
            v ^= mul(x, minor(rows[1:], tuple(i for i in cols if i != j)), modulus)
        return v

    mats = {}
    for d in range(1, k+2):
        rows = [s for s in orientations(2*k, d) if d+sum(i > k for i in s) <= k+1]
        mats[d] = {bits(t): sum(minor(s, t) << (i*n) for i, s in enumerate(rows))
                   for t in orientations(n, d)}
    return mats


def check_detector(n, k, modulus, circuits):
    mats = detector(n, k, modulus)
    hist = Counter()
    wires = [bits(x for x in range(1 << n) if (x >> j) & 1) for j in range(n)]
    inputs = span(wires)
    for prog in circuits:
        available = inputs[:]
        for a, b in prog:
            g = available[a] & available[b]
            available += [v ^ g for v in available]
        tt = available[-1]
        coeff = anf([tt >> i & 1 for i in range(1 << n)])
        d = max((j.bit_count() for j, a in enumerate(coeff) if a), default=0)
        hist[d] += 1
        if d:
            acc = 0
            for col, v in mats[d].items():
                if coeff[col]:
                    acc ^= v
            assert acc
    print("detector n,k,degree counts", n, k, sorted(hist.items()))
    return mats


def detection():
    all_two = product(product(range(16), repeat=2), product(range(32), repeat=2))
    check_detector(4, 2, 19, all_two)
    rng = Random(1515)
    trials = [tuple((rng.randrange(1 << (8+i)), rng.randrange(1 << (8+i))) for i in range(4))
              for _ in range(3000)]
    mats = check_detector(8, 4, 0x11b, trials)
    assert rank(mats[5].values()) == 8 < len(mats[5])
    # Scalar quadratic rank detection by rows (0,j), 1 <= j <= k.
    ranks = Counter()
    for mask in range(1, 1 << 15):
        polar = [0]*6
        for t, (i, j) in enumerate(orientations(6, 2)):
            if mask >> t & 1:
                polar[i] ^= 1 << j
                polar[j] ^= 1 << i
        s = rank(polar)//2
        ranks[s] += 1
        syndromes = []
        for j in range(1, s+1):
            acc = 0
            for i, row in enumerate(polar):
                for _ in range(j):
                    row = mul(row, row, 67)
                acc ^= mul(1 << i, row, 67)
            syndromes.append(acc)
        assert any(syndromes)
    print("filtered degree-five rank 8/56; quadratic ranks", sorted(ranks.items()))
    for n, k in [(20, 4), (20, 10), (28, 14), (128, 109)]:
        def count(b):
            return b*b+(2*n+2)*b+n+1
        if n == 20:
            w = 1 << (n-1-k)
            orbit = comb(1 << n, w)
            j = 0
            while 1 << (count(k)+count(j+1)) < orbit:
                j += 1
            print("asymmetric n,k,j,T", n, k, j, n+j+k)
        else:
            # e^{-t} < 2^{-1.44t}; pay one bit for adding the bounds.
            saving = min(comb(n, 3), 144*(1 << (n-4-k))//100-n-1)-count(k)-1
            assert saving > 0
            print("random n,k,T,conservative failure bits", n, k, 2*n+k-5, saving)


def audit_cells(n, values, labels):
    assert sorted(values) == list(range(1 << n))
    cells = defaultdict(list)
    for x, label in enumerate(labels):
        cells[label].append((x, values[x]))
    differences = []
    for pairs in cells.values():
        p, q = pairs[0]
        assert 1 << rank((x ^ p) | ((y ^ q) << n) for x, y in pairs) == len(pairs)
        differences.extend(y ^ q for x, y in pairs)
    return len(cells), (1 << (n-rank(differences)))-1


def wedge_columns(n, top):
    cols = [0]*n
    derivatives = [0]*n
    for m in top:
        for i in range(n):
            b = 1 << i
            if b & m:
                derivatives[i] ^= 1 << (m ^ b)
            else:
                cols[i] ^= 1 << (m | b)
    return cols, n-rank(derivatives)


def exterior(n, top, degree):
    # At each depth every independent prefix must pass BOTH tests.
    cols, radical = wedge_columns(n, top)
    if rank(cols) < n or radical >= n-degree-2:
        return 0, radical
    level = [(cols, ())]
    q = 1
    while degree+q+1 <= n-2:
        next_level = []
        for col, basis in level:
            for a in range(1, 1 << n):
                if rank((*basis, a)) <= len(basis):
                    continue
                z = 0
                for i, v in enumerate(col):
                    if a >> i & 1:
                        z ^= v
                assert z
                extended, ker = wedge_columns(n, [m for m in range(1 << n) if z >> m & 1])
                if rank(extended) < n-q or ker >= n-degree-q-2:
                    return q, radical
                next_level.append((extended, (*basis, a)))
        level = next_level
        q += 1
    return q, radical


def tests51(n, values):
    a = anf(values)
    reps = {0}
    for i in range(n):
        f = bits(j for j, v in enumerate(a) if j.bit_count() >= 2 and v >> i & 1)
        reps |= {x ^ f for x in reps}
    data = {}
    for f in sorted(reps-{0}):
        degree = max(i.bit_count() for i in range(1 << n) if f >> i & 1)
        top = [i for i in range(1 << n) if i.bit_count() == degree and f >> i & 1]
        data[f] = (degree, *exterior(n, top, degree))
    # Maximal subspace with every nonzero direction passing at a common D,q.
    def max_dim(pool, space, start):
        best = len(space).bit_length()-1
        for i, v in enumerate(pool[start:], start):
            if v in space:
                continue
            new = {v ^ x for x in space}
            if all(x in valid for x in new):
                best = max(best, max_dim(pool, space | new, i+1))
                if best == (len(pool)+1).bit_length()-1:
                    break
        return best
    price = 0
    for degree, q in sorted({(d, j) for d, t, _ in data.values() for j in range(1, t+1)}):
        valid = {x for x, (d, t, _) in data.items() if d == degree and t >= q}
        price = max(price, degree+q+max_dim(sorted(valid), {0}, 0)-1)
    return data, price


def audit_perm(name, n, s, values, labels):
    cells, closed = audit_cells(n, values, labels)
    inv = [0]*(1 << n)
    for x, y in enumerate(values):
        inv[y] = x
    a = anf(inv)
    d = max(m.bit_count() for m, v in enumerate(a) if v)
    assert d <= s+1 and rank(v for m, v in enumerate(a) if m.bit_count() == s+1) <= 1
    bf = max(i-2+rank(v for m, v in enumerate(a) if m.bit_count() >= i)
             for i in range(2, d+1))
    assert bf <= max(s, 2*s-2)
    data, price = tests51(n, inv)
    scalar = max(d+q for d, q, _ in data.values())
    assert scalar <= s+1 and price <= 2*s
    print(name, (n, s, cells, closed, d, bf, scalar, price),
          sorted(Counter(data.values()).items()))
    return closed, bf


def controlled(s, twist=False):
    n = 2*s-1
    values, labels = [], []
    for point in range(1 << n):
        x, a = point >> (s-1), point & ((1 << (s-1))-1)
        if twist:
            a ^= (x & 1) & (x >> 2)
        c = a | (((s+1+a.bit_count()) & 1) << (s-1))
        y = x ^ (c & ((x >> 1) | ((x & 1) << (s-1))))
        values.append(a | (y << (s-1)))
        labels.append(x)
        z = y
        for i in (*reversed(range(s-1)), *reversed(range(1, s))):
            z = (z & ~(1 << i)) | ((((y >> i) ^ ((c >> i) & (z >> ((i+1) % s)))) & 1) << i)
        assert z == x
    closed, bf = audit_perm("twist" if twist else "ring", n, s+int(twist), values, labels)
    assert not closed
    if not twist:
        assert bf == 2*s-2


def bijections():
    print("name (n,budget,cells,closed,D,BF,maxD+q,multi51) ((d,q,radical),count)")
    for s in range(2, 7):
        controlled(s)
        if 3 <= s <= 5:
            controlled(s, True)
        # Reversible chain, gate i consumes the updated output of gate i-1.
        n = s+2
        values, labels = [], []
        for x in range(1 << n):
            y = x
            label = 0
            for i in range(s):
                label |= (y >> (i+1) & 1) << i
                y ^= ((y & 1) & (y >> (i+1))) << (i+2)
            values.append(y)
            labels.append(label)
        audit_perm("chain", n, s, values, labels)
    for n in (4, 6):
        r = n//2
        values, labels = [], []
        for i in range(1 << n):
            x, a = (i >> (r-1)) & ((1 << r)-1), i & ((1 << (r-1))-1)
            c = a | (((r+1+a.bit_count()) & 1) << (r-1))
            y = x ^ (c & ((x >> 1) | ((x & 1) << (r-1))))
            values.append((i >> (n-1) << (n-1)) | a | (y << (r-1)))
            labels.append(x)
        assert audit_perm("padded", n, r, values, labels) == (0, 2*r-2)
    for n in (5, 7):
        def rotate(v, t):
            return (v >> t) | (v << (n-t) & ((1 << n)-1))
        chi = [x ^ ((~rotate(x, 1)) & rotate(x, 2)) for x in range(1 << n)]
        audit_perm("chi", n, n, chi, [rotate(x, 1) for x in range(1 << n)])
        values = cube(n)
        # Canonical schoolbook pair products x_i x_j, splitting on x_i, i < j.
        audit_perm("cube", n, comb(n, 2), values, [x % (1 << (n-1)) for x in range(1 << n)])
        if n == 5:
            for y in range(32):
                x = y
                for i in (0, 3, 1, 4, 2, 0):
                    bit = ((y >> i) ^ (~(y >> ((i+1) % 5)) & (x >> ((i+2) % 5)))) & 1
                    x = (x & ~(1 << i)) | (bit << i)
                assert chi[x] == y
    matching = [(0, 1), (2, 6), (3, 11), (4, 12), (5, 7), (8, 10), (9, 13), (14, 15)]
    assert rank(a ^ b for a, b in matching) == 4
    rng = Random(1503)
    synth = Counter()
    for _ in range(30):
        masks = [rng.randrange(256) for _ in matching]
        values = [0]*256
        for m, edge in zip(masks, matching):
            for x, z in product(edge, range(16)):
                i = x | (z << 4)
                values[i] = (i & m).bit_count() & 1
        data, price = tests51(8, values)
        synth[(next(iter(data.values())), price)] += 1
    print("synthetic", sorted(synth.items()))
    assert any(d == 4 and q and not ker and price >= 5 for (d, q, ker), price in synth)
    cube_five_exact()


def local_stream():
    # Small scaled marker. Good w=0,1. Erase w=2,3. Arbitrary at w>=4.
    # These payloads are illustrative, not the asymptotic bit allocations.
    length = 12
    used = set()
    for w in (1, 0):
        for patch in orientations(length, w):
            free = [j for j in range(length) if j not in patch]
            for _ in range(8):
                for j in range(1 << len(free)):
                    if j.bit_count() <= 4:
                        continue
                    code = deposit(j, free)
                    face = {code | deposit(t, patch) for t in range(1 << w)}
                    if not used & face:
                        used |= face
                        break
                else:
                    raise AssertionError("pilot")
    for w in (2, 3):
        for patch in orientations(length, w):
            free = [j for j in range(length) if j not in patch]
            for j in range(8):
                code = deposit(1 << j, free)
                assert (code | bits(patch)).bit_count() <= 4
    # Selector lemma, arbitrary fiber matrices, including singular ones.
    rng = Random(1500)
    tests = 0
    for s, q in ((1, 1), (5, 2), (17, 3), (49, 4)):
        for _ in range(100):
            rows = [(rng.getrandbits(s), rng.getrandbits(s)) for _ in range(s)]
            allowed = list(range(s))
            eq = []
            chosen = []
            for _ in range(q):
                dim = s-rank(eq)-len(chosen)
                assert dim > 0
                cut = allowed[:(dim-1)//2]
                constraints = eq + [v for j in cut for v in rows[j]]
                basis = {}
                for v in constraints:
                    while v and v.bit_length() in basis:
                        v ^= basis[v.bit_length()]
                    if v:
                        basis[v.bit_length()] = v
                for j in range(s):
                    if j+1 in basis:
                        continue
                    v = 1 << j
                    for i, b in sorted(basis.items()):
                        if (v & b).bit_count() & 1:
                            v ^= 1 << (i-1)
                    if rank(chosen+[v]) > len(chosen):
                        break
                else:
                    raise AssertionError("selector")
                chosen.append(v)
                for j in allowed[:]:
                    a, b = rows[j]
                    x, y = (a & v).bit_count() & 1, (b & v).bit_count() & 1
                    if x or y:
                        eq.append((b*x) ^ (a*y))
                        allowed.remove(j)
            assert rank(chosen) == q
            for a, b in rows:
                assert rank([((a & v).bit_count() & 1) | (((b & v).bit_count() & 1) << 1)
                             for v in chosen]) <= 1
            tests += 1
    print("pilot good words,selector tests", len(used), tests)


def four_bit():
    # H = all quadratics on first three inputs. One extra gate realizes each
    # quartic-free output mod affine except the forbidden leading 3-blade.
    linear = span([bits(x for x in range(16) if x >> i & 1) for i in range(4)])
    helpers = span([linear[1 << i] & linear[1 << j] for i, j in combinations(range(3), 2)])
    got = set()
    for x in linear[8:]:
        for y, u, v in product(linear, helpers, helpers):
            tt = ((y ^ u) & x) ^ v
            coeff = anf([tt >> i & 1 for i in range(16)])
            got.add(bits(i for i, a in enumerate(coeff) if a and i.bit_count() >= 2))
    forbidden = 1 << 7
    target = {q ^ c for q in span([1 << i for i in range(16) if i.bit_count() == 2])
              for c in span([1 << i for i in range(16) if i.bit_count() == 3])
              if c != forbidden}
    assert got == target and len(got) == 960
    print("n=4 one more product modulo three helpers", len(got))


if __name__ == "__main__":
    packing()
    rates()
    local_stream()
    detection()
    bijections()
    four_bit()
    print("15C finite checks passed")
