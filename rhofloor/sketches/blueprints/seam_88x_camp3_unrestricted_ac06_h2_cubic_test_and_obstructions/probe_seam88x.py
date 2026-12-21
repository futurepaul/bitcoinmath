"""Exact finite checks for Seam 88X."""
from fractions import Fraction as F
from itertools import combinations, product


def check(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def bit(x):
    return x.bit_count() % 2


def xor(xs):
    v = 0
    for x in xs:
        v ^= x
    return v


def span(rows):
    s = {0}
    for x in rows:
        s.update([x ^ v for v in s])
    return s


def rank(rows):
    pivots = {}
    for v in rows:
        while v:
            j = v.bit_length()
            if j not in pivots:
                pivots[j] = v
                break
            v ^= pivots[j]
    return len(pivots)


def rank3(rows):
    basis = {}
    for row in rows:
        v = [x % 3 for x in row]
        for j, x in enumerate(v):
            if x:
                if j not in basis:
                    basis[j] = [a*x % 3 for a in v]
                    break
                v[:] = [(a-x*b) % 3 for a, b in zip(v, basis[j])]
    return len(basis)


def mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a & 8:
            a ^= 11
        b >>= 1
    return c


E = (1, 2, 4)
H = range(8)


def act(rows, x):
    return xor(v for j, v in enumerate(rows) if x >> j & 1)


def block(rows, u, v):
    return sum(bit(act(rows, a) & b) << (2*i+j)
               for i, a in enumerate(u) for j, b in enumerate(v))


def compression():
    mats = [tuple(mul(c, x) for x in E) for c in H]
    pairs = list(combinations(range(1, 8), 2))
    for u, v in product(pairs, repeat=2):
        blocks = [block(A, u, v) for A in mats]
        check(len(set(blocks)) == 8, "adaptive pair")
        check(rank(blocks) == 3, "joint coefficient span")
    counts = [0]*16
    values = [0]*4
    for A in product(H, repeat=3):
        counts[block(A, (3, 6), (7, 1))] += 1
        r = rank(A)
        values[r] += 1
        signs = [[(-1)**bit(act(A, x) & y) for y in H] for x in H]
        check(rank3(signs) == 1 << r, "ternary sign rank")
    check(counts == [32]*16, "uniform compression")
    check(values == [1, 49, 294, 168], "binary rank histogram")
    alternating = [0]*16
    for coeff in product(range(2), repeat=6):
        A = [0]*4
        for e, (i, j) in zip(coeff, combinations(range(4), 2)):
            A[i] ^= e << j
            A[j] ^= e << i
        alternating[block(A, (5, 10), (4, 8))] += 1
    check(alternating == [4]*16, "alternating block")
    for d in range(1, 33):
        h = 32
        for k in range(d*d//16+1):
            t = (8*h+d-1)//d + 4*k
            surplus = 11*t*d*d-16*(4*h*d+h+k*d*d)
            check(surplus >= 0, "union exponent")
            check(surplus == d*d*(11*t-16*k)-16*h*(1+4*d), "counting margins")
            if d*d >= 4*h:
                r = (8*h+d-1)//d
                check(4*(4*h*d+h*r) <= 3*r*d*d, "span exponent")
    return mats, tuple(values)


def costs(mats):
    totals = []
    for s in H:
        def res(A):
            return rank(v & s for i, v in enumerate(A) if s >> i & 1)
        base = [res(A) for A in mats]
        best = sum(base)
        for D in product(H, repeat=3):
            cost = sum(min(r, res(tuple(x ^ y for x, y in zip(A, D))))
                       for r, A in zip(base, mats))
            best = min(best, cost)
        totals.append(best)
    return tuple(totals)


def tilt(mats):
    f = costs([mats[i] for i in E])
    check(f == (0, 0, 0, 2, 0, 2, 2, 5), "all principal costs")
    check(all(rank(A) == 3 for A in mats[1:]), "invertible differences")
    check(63**3 > 2*50**3, "cube root upper")
    for den in (1, 2, 3, 5):
        numerator = 0
        upper = F()
        for s, v in enumerate(f):
            for i in E:
                delta = f[s | i]-v
                check(0 <= delta <= 6, "two-line gain")
                check((4*den-1)**3 >= 2**delta*(den-1)**3, "tilt conditional")
            numerator += v*(den-1)**(3-s.bit_count())
            upper += F((4*den-1)**(3-s.bit_count()), (4*den)**3)*F(63, 50)**v
        mean = F(numerator, 3*den**3)
        check(upper**mean.denominator <= 2**mean.numerator, "optimized tilt")
    return f


def cube(x):
    return mul(mul(x, x), x)


def derivative():
    code = tuple(range(1, 8))*3 + E
    for u in H:
        images = []
        for v in H:
            p = mul(mul(u, v), u ^ v)
            images.append(p)
            check(bool(p) == (rank((u, v)) == 2), "dependent pair")
            check(all(cube(x)^cube(x^u)^cube(x^v)^cube(x^u^v) == p for x in H),
                  "polar identity")
            if p:
                check(sum(bit(p & c) for c in code) > 3, "code detection")
        check(rank(images) == (2 if u else 0), "derivative rank")
    check(4*3**8 < 4**8, "code union")
    return tuple(cube(x) for x in H)


# Sixth roots in the basis 1,z with z*z=z-1.
ROOT = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def energy(indices):
    a = b = 0
    for i in indices:
        c, d = ROOT[i % 6]
        a += c
        b += d
    return a*a+a*b+b*b


def cubic():
    for m in range(64):
        spectra = [energy(3*((m >> x) & 1)+k*x for x in range(6)) for k in range(6)]
        check(sum(spectra) == 36, "Parseval")
        roots = [2*i+1 for i in range(5) if (m ^ (m >> 1)) >> i & 1]
        for w in range(6):
            p = (-1)**(m & 1)
            lower = 1
            for j, r in enumerate(roots, 1):
                p *= r-2*w
                lower *= j
            check(p*(-1)**((m >> w) & 1) > 0, "root sign")
            check(abs(p)*2**len(roots) >= lower, "factorial margin")
    V = range(4)
    samples = [(3*bit(x & y & z), x*y+y*z, x*z+z, y+x)
               for x, y, z in product(V, repeat=3)]
    hits = sum((x^u) & (y^v) == 0 for x, u, y, v in product(V, repeat=4))
    check(hits == 144, "four-corner survival")
    peak = 0
    for a, b, c in product(range(6), repeat=3):
        e = energy(t+a*x+b*y+c*z for t, x, y, z in samples)
        check(e**2*256 <= hits*64**4, "quadratic phase bound")
        peak = max(peak, e)
    image = {(a, b, (2*a+b) % 6) for a, b in product(range(6), repeat=2)}
    chars = {tuple(sum(a*b for a, b in zip(t, y)) % 6 for y in sorted(image))
             for t in product(range(6), repeat=3)}
    check(len(chars) == len(image) == 36, "quotient characters")
    check(all(energy(c) == 0 for c in chars if any(c)), "orthogonality")
    return hits, peak


def outer(y, h):
    p = 1
    for x in y:
        p = sum(x << (i*h) for i in range(p.bit_length()) if p >> i & 1)
    return p


def table(d):
    points = [outer(y, 2) for y in product(range(4), repeat=d)]
    columns = [sum(((v >> j) & 1) << i for i, v in enumerate(points)) for j in range(1 << d)]
    return columns


def density():
    points = [outer(y, 2) for y in product(range(4), repeat=2)]
    spaces = {frozenset(span(rows)) for rows in product(range(16), repeat=4)}
    check(len(spaces) == 67, "all subspaces")
    for S in spaces:
        count = sum(v in S for v in points)
        for size in (1, 2):
            if rank(S) < size**2:
                check(count <= 2*(2**size)*4, "span density")
    check(max(sum(v in S for v in points) for S in spaces if len(S) == 8) == 12,
          "proper product span")
    return points


def tensors():
    points = density()
    cols = table(3)
    predictor = sum(1 << i for i in range(64) if i.bit_count() == 3)
    close = []
    biases = []
    moments = 0
    for a in range(256):
        truth = act(cols, a)
        # The final tensor factor varies fastest.
        low, high = [sum(((a >> (2*i+j)) & 1) << i for i in range(4)) for j in range(2)]
        hits = [v for v in points if not bit(v & low) and not bit(v & high)]
        bias = 64-2*truth.bit_count()
        biases.append(bias)
        check(bias == 4*len(hits), "zero contraction")
        moments += sum(len({0, u, v}) == 3 for u, v in product(hits, repeat=2))
        if 64-2*(truth ^ predictor).bit_count() >= 16:
            close.append(a)
    check(moments*16 == 256*sum(rank(p) == 2 for p in product(points, repeat=2)),
          "independent contractions")
    mass = sum(biases[a ^ b] for a, b in product(close, repeat=2))
    check(mass >= 4*len(close)**2, "conditioned transfer")
    check(len(close) == 82, "predictor list size")
    check(sum(biases) == sum(64-2*x.bit_count() for x in span(cols)), "array bijection")
    return moments, len(close)


def quartic():
    cols = table(4)
    forms = span(cols)
    check(len(forms) == 65536, "quartic dimension")
    pieces = []
    for i, j in product(range(2), repeat=2):
        row = []
        for q in range(16):
            output = 0
            for k, (x, y, z, w) in enumerate(product(range(4), repeat=4)):
                term = (x >> i) & (y >> j) & 1
                P = (q & outer((z, w), 2)).bit_count()
                output += int((4*term+3*P) % 6 == 1) << k
            row.append(output)
        start = 4*(2*i+j)
        check(row == [act(cols[start:start+4], q) for q in range(16)], "CRT slice")
        pieces.append(row)
    check({xor(p) for p in product(*pieces)} == forms, "quartic upper bound")
    family = span(cols[:8])
    check(len(family) == 256, "slice dimension")
    check(max(x.bit_count() for x in family) <= 64, "constant predictor list")
    bias = [256-2*x.bit_count() for x in forms]
    check(min(bias) == 148, "quartic floor")
    check(sum(bias) == 65536*(256-81), "quartic moment")
    # Translated first block and independent appended offsets on the others.
    bases = ((5, 6, 4), (7, 1, 2), (4, 3, 1), (3, 5, 7))
    vectors = [outer(y, 3) for y in product(*bases)]
    check(rank(vectors) == 81, "independent top and offset coefficients")
    for t in product(range(4), repeat=4):
        u = [act(B, x) for B, x in zip(bases, t)]
        left = outer([u[0] ^ bases[0][1]]+[v ^ B[2] for v, B in zip(u[1:], bases[1:])], 3)
        right = xor(outer(y, 3) for y in product((act(bases[0], t[0] ^ 2),),
                    *((v, B[2]) for v, B in zip(u[1:], bases[1:]))))
        check(left == right, "affine expansion")
    return len(forms), min(bias), len(family)


def label(y):
    v = outer(y, 3)
    return sum(bit(v & a) << i for i, a in enumerate((965421, 87412193, 34217891)))


def sign(y, x):
    noise = (x == 7) if (sum(y) % 3) else bit(x & 3)
    return (-1)**(bit(x & label(y)) ^ noise ^ 1)


def recover(y):
    samples = [act((3, 6, 4), z) ^ 7 for z in H]
    values = set()
    for a, b, s in product(H, (0, 1), (1, -1)):
        v = 0
        for j in E:
            avg = sum(sign(y, x ^ j)*(-1)**(b ^ bit(a & z)) for z, x in enumerate(samples))
            if s*avg < 0:
                v ^= j
        values.add(v)
    def correlation(v):
        return abs(sum(sign(y, x)*(-1)**bit(v & x) for x in H))
    keep = sorted(v for v in values if 2*correlation(v) >= 3)
    check(sum(correlation(v)**2 for v in H) == 64, "label Parseval")
    check(all(v in keep for v in H if correlation(v) >= 2), "label recovery")
    check(len(keep)*9 <= 256, "list pruning")
    return keep


def triangular():
    bases = ((3, 2, 6), (5, 6, 1), (7, 2, 4))
    off = (1, 7, 4)
    indices = list(product(range(3), repeat=3))
    def point(I, mask):
        return tuple(a ^ B[i] ^ act(B, mask) for i, a, B in zip(I, off, bases))
    O = {}
    for I in product(range(4), repeat=3):
        if 3 in I:
            O[I] = label(tuple((B+(a,))[i] for i, a, B in zip(I, off, bases)))
    corr = sum(sign(y, x)*(-1)**bit(label(y) & x) for y in product(H, repeat=3) for x in H)
    check(corr == -2052, "global predictor correlation")
    packet = []
    for I in indices:
        for mask in range(1 << min(I)):
            y = point(I, mask)
            if sum(y) % 3:
                packet.append((mask, recover(y).index(label(y))))
                break
        else:
            packet.append((None, label(tuple(B[i] for B, i in zip(bases, I)))))
    got = dict(O)
    for I, (mask, value) in zip(indices, packet):
        if mask is None:
            got[I] = value
        else:
            terms = [[3, i]+[j for j in range(i) if mask >> j & 1] for i in I]
            lower = [J for J in product(*terms) if J != I]
            check(all(3 in J or J < I for J in lower), "triangular order")
            got[I] = recover(point(I, mask))[value] ^ xor(got[J] for J in lower)
    for y in product(H, repeat=3):
        masks = [next(s for s in H if act(B, s) == v) for B, v in zip(bases, y)]
        est = xor(got[I] for I in indices if all(s >> i & 1 for s, i in zip(masks, I)))
        check(est == label(y), "tensor reconstruction")
    raw = sum(m is None for m, j in packet)
    delayed = sum(bool(m) for m, j in packet)
    check((raw, delayed) == (7, 2), "both advice branches")
    for mask, value in packet:
        if mask is not None:
            j = mask.bit_length()
            coded = ((1 << j)-1) + (mask << (j+1))
            rising = (coded ^ (coded+1)).bit_length()-1
            check((rising, coded >> (rising+1)) == (j, mask), "unary mask parse")
    return raw, delayed


def sampling():
    hist = [0]*5
    for a, b, c in product(H, repeat=3):
        values = [a, a ^ b, a ^ c, a ^ b ^ c]
        hist[sum(v in (1, 2, 6) for v in values)] += 1
    check(sum(j*v for j, v in enumerate(hist)) == 4*3*64, "first moment")
    check(sum(j*(j-1)*v for j, v in enumerate(hist)) == 12*9*8, "pair moment")
    check(hist[0]*4*3 <= 512*8, "no hit")
    for h in range(1, 13):
        prob = F(1)
        for i in range(1, h+1):
            prob *= F((1 << i)-1, 1 << i)
        check(prob >= F(1, 4), "basis conditioning")
        for b in range(1, h+1):
            cost = sum(min(1, F(1 << (b+1), 1 << j)) for j in range(h))
            check(cost <= b+3, "doubling tail")
            q = ((1 << (10+2*b))*h**5-1).bit_length()
            r = ((1 << (14+q+2*b))*h**3-1).bit_length()
            err = F(4*h**4*2**(2*b), 2**q)+F(64*h**3*2**(q+2+2*b), 2**r)
            check(err < 1, "shared sampling union")
            fixed = h*(q+r+2)+3*h**2+3*h+3*h**3
            check(fixed+64*(7*b+21)*h**3 <= 4096*(b+1)*h**3, "advice length")
    return tuple(hist)


def budget(s, N):
    return (3*N+15)*s+3*N+6


def accounting():
    for m, d, b in ((1024, 4, 10), (65536, 256, 2)):
        n = d*m
        N = 1+n+n*(n-1)//2
        r = 2*b+2+(d-2).bit_length()
        s = m*m//100 if d == 4 else m**d//(100*(n+1)**2)
        divisor = 100 if d == 4 else 100*(n+1)**2
        target = m**2 if d == 4 else m**d
        check(s*divisor <= target < (s+1)*divisor, "gate budget floor")
        extra = 8*m*(m+1) if d == 4 else 0
        check(extra == {4: 8396800, 256: 0}[d], "affine description")
        bound = (m-2*b-2)*(m-r)**(d-1)
        check(10*bound >= 9*m**d, "prediction tail")
        check(budget(s, N)+2*b+2+extra < bound, "unrestricted count")
    h = 1 << 20
    for b, s in ((20, h*20), (16, h*h//100)):
        K = budget(s, 1+2*h+8*h*h)+4096*(b+1)*h**3
        check(0 < K < h**4, "description savings")
        used = K//(h*h)+1
        check((used-1)*h**2 <= K < used*h**2, "occupied pairs")
        check(s < used <= 5000*s, "matching size")
        width = 1+4*h+(4*h)*(4*h-1)//2
        check(K == (3*width+9)*(s+1)+6*s-3+4096*(b+1)*h**3, "seed length")
    for a, b, x, y in product(range(6), range(6), range(2), range(2)):
        check((a*(1-x)*y+b*x**2) % 6 == (a*y-a*x*y+b*x) % 6, "literal reduction")
    for a, b in product(range(10), repeat=2):
        check((3*(a%2)+3*(b%2))%6 == 3*((a+b)%2), "inactive scores")
    check(len({sum(2**j for j in H if v >> j & 1) for v in range(256)}) == 256,
          "free multiplicities")


def avoid(outputs, k):
    prefix = 0
    live = list(outputs)
    for j in range(k+1):
        zeros = [x for x in live if not (x >> j & 1)]
        if 2*len(zeros) <= len(live):
            live = zeros
        else:
            prefix ^= 1 << j
            live = [x for x in live if x >> j & 1]
        check(len(live) <= (1 << k) >> (j+1), "prefix halves")
    check(prefix not in outputs, "avoidance")
    for j in range(k+1):
        matches = [x for x in outputs if (x ^ prefix) % (1 << j) == 0]
        ones = sum(x >> j & 1 for x in matches)
        check((prefix >> j & 1) == int(2*ones < len(matches)), "minority rule")
    return prefix


def data_checks():
    tests = {}
    good = {}
    edits = {}
    def register(name, val, altered, test):
        good[name] = val
        tests[name] = lambda w: test(w[name])
        edits[name] = altered
    register("rank", E, (1, 2, 3), lambda v: rank(v) == 3)
    register("alternating", (6, 5, 3), (6, 5, 1), lambda A: all(not bit(act(A, x) & x) for x in H))
    register("gain", (0, 2, 6), (0, 2, 7), lambda v: max(v)-min(v) <= 6)
    register("tilt", (4, 3), (3, 3), lambda v: v[0]**v[1] >= 2**6)
    register("field", (2, 4, 3), (2, 4, 2), lambda v: mul(*v[:2]) == v[2])
    register("difference", (1, 2, 6), (1, 2, 0), lambda v: cube(v[0])^cube(v[1])^cube(v[0]^v[1]) == v[2])
    register("phase", tuple(range(6)), tuple(range(5)), lambda v: energy(v) == 0)
    register("corners", (0, 1, 1, 3), (0, 1, 1, 2), lambda v: (v[0]^v[1]) & (v[2]^v[3]) == 0)
    register("outer", (1, 2, 2), (1, 2, 1), lambda v: outer(v[:2], 2) == v[2])
    register("fiber", (1, 2, 4, 8), (1, 2, 4, 7), lambda v: len(span(v)) == 16)
    register("slice", 127, 257, lambda v: v >> 8 == 0)
    register("affine", (7, 1, 2), (3, 1, 2), lambda v: rank(v) == 3)
    register("mask", (3, 2), (4, 2), lambda v: v[0] < 1 << v[1])
    register("order", ((1, 0, 1), (1, 1, 1)), ((1, 1, 1), (1, 1, 1)), lambda v: min(v[0]) >= 0 and v[0] < v[1])
    register("sampler", (1, 3, 5, 7), (1, 3, 5, 6), lambda v: xor(v) == 0)
    register("budget", (2, 4, 72), (2, 4, 71), lambda v: budget(*v[:2]) == v[2])
    register("prefix", (0, 1, 2, 3), (0, 1, 2, 4), lambda v: 4 not in v)
    return good, tests, {k: (k, {**good, k: v}) for k, v in edits.items()}


def main():
    mats, ranks = compression()
    print("ranks, joint costs", ranks, tilt(mats))
    print("cube, phases", derivative(), cubic())
    print("tensor moments, quartics", tensors(), quartic())
    print("raw, delayed, sampling", triangular(), sampling())
    accounting()
    data = [label((a, b, c)) + (a << 3) + (b << 6) + ((c & 1) << 9)
            for a, b, c in product(H, repeat=3)]
    check(len(set(data)) == 374, "observation count")
    print("missing prefix", avoid(data, 9))
    good, tests, edits = data_checks()
    for name, test in tests.items():
        check(test(good) is True, name)
    for key, (name, w) in edits.items():
        check([k for k, test in tests.items() if not test(w)] == [name], key)
    print("targeted controls", len(edits))


if __name__ == "__main__":
    main()
