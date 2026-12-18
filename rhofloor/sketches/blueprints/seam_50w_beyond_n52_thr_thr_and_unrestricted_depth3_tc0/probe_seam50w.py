"""Small exact checks for Seam 50W. No statistical tests or optimization flags required."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, gcd, isqrt, prod


class BadCheck(RuntimeError):
    pass


def require(ok, label):
    if not ok:
        raise BadCheck(label)


def equal(actual, wanted, label):
    if actual != wanted:
        raise BadCheck(f"{label}: got {actual!r}, expected {wanted!r}")


caught = []


def reject(label, changed, wanted):
    try:
        equal(changed, wanted, label)
    except BadCheck:
        caught.append(label)
    else:
        raise BadCheck("undetected mutation: " + label)


def parity(x):
    return x.bit_count() & 1


def mul(a, b, modulus):
    """Carryless product and remainder, implemented on integer bit vectors."""
    v = 0
    while b:
        if b & 1:
            v ^= a
        b >>= 1
        a <<= 1
        if a.bit_length() == modulus.bit_length():
            a ^= modulus
    return v


def evaluate(coef, x, mod):
    y = 0
    for c in reversed(coef):
        y = mul(y, x, mod) ^ c
    return y


def influence(tab, n):
    return F(sum(tab[x] != tab[x ^ (1 << i)]
                 for i in range(n) for x in range(1 << n)), 1 << n)


def regular_bank():
    n, mod = 7, 11
    cols = [i | (evaluate((0, 0, 0, 1), i, mod) << 3) for i in range(1, 8)]
    signs = sorted({sum(parity(a & c) << i for i, c in enumerate(cols))
                    for a in range(64)})
    for d in range(1, 5):
        for inds in combinations(range(n), d):
            counts = Counter(tuple(s >> i & 1 for i in inds) for s in signs)
            equal((len(counts), set(counts.values())), (1 << d, {len(signs) >> d}),
                  "four-wise projections")
    cuts = range(-5, 8, 2)
    scores = [[n - 2 * (x ^ s).bit_count() for s in signs] for x in range(128)]
    words = [sum(int(v >= h) << (j * n + i) for j, v in enumerate(row)
                 for i, h in enumerate(cuts)) for row in scores]
    minimum = {}
    for x, y in combinations(range(128), 2):
        d = (x ^ y).bit_count()
        z = [(u - v) // 2 for u, v in zip(scores[x], scores[y])]
        equal(sum(t*t for t in z), len(signs)*d, "second moment")
        equal(sum(t**4 for t in z), len(signs)*(3*d*d-2*d), "fourth moment")
        change = (words[x] ^ words[y]).bit_count()
        equal(change, sum(map(abs, z)), "signed cutoff bank")
        require(2*(12*change)**2 >= d*len(signs)**2, "pair lower bound")
        minimum[d] = min(minimum.get(d, change), change)
    reject("identity column code", len({sum(parity(a & i) << (i-1)
           for i in range(1, 8)) for a in range(64)}), len(signs))
    maj = [int(x.bit_count() >= 4) for x in range(128)]
    for b in range(1, 8):
        parts = [maj[i:i+(1 << b)] for i in range(0, 128, 1 << b)]
        nonconst = sum(min(v) != max(v) for v in parts)
        equal(nonconst, sum(comb(n-b, j) for j in range(n-b+1) if 4-b <= j < 4),
              "live band")
        equal(sum(influence(v, b) for v in parts)/len(parts),
              influence(maj, n)*F(b, n), "restriction influence")
    for mask in range(1 << 4):
        cut = [int((x ^ mask).bit_count() >= 2) for x in range(16)]
        require(influence(cut, 4)**2 <= 4, "unate bound")
    central = [int(sum((-1)**(j-1) * (w >= j) for j in range(1, 8)) >= 1)
               for w in map(int.bit_count, range(128))]
    equal(influence(central, n), n, "middle parity")
    print("regular bank", len(signs)*n, "min changes", *minimum.values())


def clipped(x, cap):
    return x if x <= cap else cap+1


def binom(n, i):
    return comb(n, i) if n >= 0 else (-1)**i * comb(i-n-1, i)


def transition(lo, hi, cap, s):
    rows = [[int(clipped(x, cap) == target) for x in range(lo, hi+1)]
            for target in range(cap+2)]
    out = []
    for row in rows:
        value = 0
        for i in range(hi-lo+1):
            shifted = sum(binom(-lo, i-j)*comb(s, j) for j in range(i+1))
            equal(shifted, binom(s-lo, i), "Newton translation")
            value += row[0]*shifted
            row = [b-a for a, b in zip(row, row[1:])]
        out.append(value)
    return out


def polynomial_counts():
    checks = 0
    for cap in range(1, 6):
        for lo in range(7):
            for hi in range(lo, 9):
                for s in range(lo, hi+1):
                    v = transition(lo, hi, cap, s)
                    equal(v, [int(i == clipped(s, cap)) for i in range(cap+2)],
                          "one-hot plus overflow")
                    checks += 1
    reject("overflow wrap", 7 % 4, clipped(7, 3))
    reject("omit overflow part", transition(0, 2, 2, 3), [0, 0, 0, 1])
    # Recursion on true input bit vectors, with a deliberately narrow interval.
    faults = repaired = 0
    m, cap, width = 5, 2, 1
    masks = list(product(range(32), repeat=2))
    for x in range(32):
        for a, b in masks:
            chain = [x.bit_count(), (x & a).bit_count(), (x & a & b).bit_count()]
            fail = chain[-1] > cap
            state = clipped(chain[-1], cap)
            for s, t in reversed(list(zip(chain, chain[1:]))):
                if t <= cap:
                    lo, hi = max(0, 2*t-width), min(m, 2*t+width)
                    fail |= not lo <= s <= hi
                    state = clipped(s, cap) if lo <= s <= hi else cap+1
                else:
                    state = cap+1
            if fail:
                faults += 1
                repaired += state != clipped(chain[0], cap)
            else:
                equal(state, clipped(chain[0], cap), "unmarked recursion")
    require(0 < repaired < faults, "fault tests must matter")
    for size in range(1, 9):
        for r in (2, 4, 6):
            moment = sum(comb(size, i)*(size-2*i)**r for i in range(size+1))
            require(moment <= (1 << size)*r**r*size**(r//2), "mask moment")
    # Two independent rows of evaluations for every pair of distinct sites.
    for i, j in combinations(range(8), 2):
        equal(Counter((evaluate((a,b), i, 11) & 1, evaluate((a,b), j, 11) & 1)
                      for a, b in product(range(8), repeat=2)),
              Counter({pair: 16 for pair in product(range(2), repeat=2)}),
              "Vandermonde mask")
    print("integer intervals", checks, "marked", faults, "needed repairs", repaired)


def lift(x, t):
    return sum(comb(2*t-1, i)*x**i*(1-x)**(2*t-1-i) for i in range(t, 2*t))


def crt(values, primes):
    answer, base = 0, 1
    for v, p in zip(values, primes):
        answer += ((v-answer)*pow(base, -1, p) % p)*base
        base *= p
    return answer


def printer():
    for p in (2, 3, 5, 7):
        for t in range(1, 6):
            for x in range(-40, 41):
                if x % p in (0, 1):
                    equal(lift(x, t) % (p**t), x % p, "prime power lift")
    reject("bad odd-prime seed", lift(2, 5) % 3**5, 1)
    reject("identity lift", 3 % 8, 1)
    # Split two independent local sums and use an exact linear residue test.
    p, t = 3, 5
    primes = (5, 7, 11, 13, 17, 19, 23)
    terms = []
    for y in range(4):
        # V = 1 - (u + v + y - 1)^2. Expand the lifted integer polynomial.
        poly = [0]*(4*t)
        for i in range(t, 2*t):
            for j in range(i+1):
                power = 2*(2*t-1-i+j)
                poly[power] += comb(2*t-1, i)*comb(i, j)*(-1)**j
        for i, c in enumerate(poly):
            if c:
                for j in range(i+1):
                    terms.append((c*comb(i, j) % p**t, j, i-j, y))
    require(prod(primes) > len(terms)*p**t, "CRT capacity")
    for u, v in product(range(4), repeat=2):
        entry = sum((c*pow(u, a, p**t) % p**t)*pow(v+y-1, b, p**t)
                    for c, a, b, y in terms)
        bit_entry = sum((1 << i)*sum(((c*pow(u,a,p**t) % p**t) >> i & 1) *
                                       pow(v+y-1,b,p**t) for c,a,b,y in terms)
                        for i in range((p**t).bit_length()))
        equal(bit_entry, entry, "coefficient planes")
        require(entry < prod(primes), "toy non-Boolean factors need extra CRT")
        equal(crt([entry % q for q in primes], primes), entry, "CRT product")
        equal(entry % p**t, sum((u+v+y) % p == 1 for y in range(4)),
              "rectangular distribution")
        count = 0
        for y, seed in product(range(4), range(64)):
            bit = int((u+v+y) % p == 1) ^ int(seed == y)
            count += lift(bit + 2*(u+v+y), 11)
        equal(((count % 2**11) + 32)//64, entry % p**t, "inner seed rounding")
    # Choose masks by a full binary fault count, then repair marked columns.
    data = [(u,v,y) for u,v,y in product(range(8), range(8), range(4))]
    count = lambda u,v,y: (u+2*v+y) % 7
    def marked(seed, u, v, y):
        a = count(u,v,y)
        return abs(a-2*((1 << a)-1 & seed).bit_count()) > 1
    seed = min(range(64), key=lambda h: sum(marked(h, *d) for d in data))
    # Force one extra fault to ensure that the fallback is actually exercised.
    patched = 0
    for u, v in product(range(8), repeat=2):
        rows = [count(u,v,y) for y in range(4)]
        flag = any(marked(seed,u,v,y) for y in range(4)) or (u,v) == (0,0)
        needed = sum(a == 0 for a in rows)
        raw = lift(2, 5) % 243 if flag else needed
        if flag:
            patched += 1
            reject("drop repair", raw, needed)
        equal(needed if flag else raw, needed, "column repair")
    require(0 < patched < 64, "both printer branches")
    print("lift terms", len(terms), "inner masks", seed, "patched", patched)


def weight(a, m, level, r):
    return F(2*m-a, 2*m)**(r*((m+level-1)//level))


def statistics(values, sample, s):
    a = sum(map(abs, values))
    y = sum(values)
    z = sum(abs(x)*b for x,b in zip(values, sample))
    x = sum(x*b for x,b in zip(values, sample))
    return a, y, z, x


def potential(rows, sample, s, u, r, via_crt=False):
    m, level, total = len(sample), u, F()
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    stats = [statistics(row, sample, s) for row in rows]
    while True:
        exponent = r*((m+level-1)//level)
        for first, second in ((2,0), (3,1)):
            if via_crt:
                residues = []
                for p in primes:
                    bins = Counter((v[0] % p, v[first] % p, v[second] % p) for v in stats)
                    residues.append(sum(mult*pow(2*m-a, exponent, p)*pow(s*v-w, 2*r, p)
                                        for (a,v,w), mult in bins.items()) % p)
                bound = len(rows)*(2*m)**exponent*((s+1)*m)**(2*r)
                require(prod(primes) > bound, "moment CRT width")
                total += F(crt(residues, primes), (2*m)**exponent*(s*level)**r)
            else:
                total += sum(weight(v[0], m, level, r)*(s*v[first]-v[second])**(2*r)
                             for v in stats)/(s*level)**r
        if level >= m:
            return total
        level *= 2


def thinnings():
    rows = [tuple(sign*((x & mask).bit_count() >= threshold)
                  for mask,threshold,sign in ((7,2,1),(5,1,-1),(9,1,1),
                                              (12,2,-1),(3,1,-1),(11,2,1)))
            for x in range(16)]
    candidates = list(product(range(2), repeat=6))
    costs = {s: potential(rows,s,2,3,2) for s in candidates}
    for s, c in costs.items():
        equal(potential(rows,s,2,3,2,True), c, "damped moment via residue bins")
        for row in rows:
            selected = [row[i] for i in range(6) if s[i]]
            equal(statistics(row,s,2),
                  (6-row.count(0), sum(row), len(selected)-selected.count(0), sum(selected)),
                  "sampled population and signed difference")
    best = min(candidates, key=costs.get)
    equal((best,costs[best]), ((0,0,1,1,1,0),F(28267,62208)), "minimum moment")
    require(costs[best] < sum(costs.values())/len(costs), "choice helps")
    reject("identity sample", costs[(1,)*6], costs[best])
    reject("remove damping", weight(4,6,3,2), F(1))
    for row in rows:
        a, y, z, x = statistics(row, best, 2)
        require(abs(2*x-y) <= 4 and abs(2*z-a) <= 4, "selected toy window")
        equal(y, sum(row), "signed score")
    # Exact deterministic implications of the deviation bounds with rational constants.
    cases = 0
    for r, s in product((1,2,3), (2,4)):
        u = 128*s*r**6
        for a in (0, u-1, u, 2*u, 4*u, 4*u+1, 8*u):
            deviation = isqrt(2*s*max(a,u)*r**6)
            for sb in (max(0, a-deviation), a+deviation):
                require(a > u or sb <= 2*u, "under cap lost")
                require(a <= 4*u or sb > 2*u, "far overflow retained")
                if sb <= 2*u:
                    require(deviation**2 <= 9*r**6*s*u, "localization window")
                cases += 1
        require(2**r*2**r < 4**(2*r), "column certificate")
    print("thinning", "".join(map(str,best)), "objective", costs[best], "bounds", cases)


def mask_and_repair():
    # Exact concentration certificate with two grouped rows and a small artificial window.
    signed = [(1,-1,0,0),(1,1,-1,-1),(0,1,1,1),(1,1,0,1)]
    sample = (1,1,0,0)
    scores = [statistics(row,sample,2) for row in signed]
    kept = []
    for a,y,z,x in scores:
        pos,neg = (z+x)//2,(z-x)//2
        kept.append(clipped(pos,1)+clipped(neg,1) <= 1)
        equal(kept[-1],z <= 1,"common sign cap")
        equal(pos-neg,x,"unclip both signs")
    equal(kept,[False,False,True,False],"overflow on cancelling changes")
    reject("clip signed total only",[abs(x) <= 1 for _,_,_,x in scores],kept)
    def flag(group):
        return any(sum((2*s[i]-s[j])**2 for s in group) > 4
                   for i,j in ((2,0),(3,1)))
    columns = [scores[1:3], [scores[2],scores[2]]]
    equal([flag(col) for col in columns],[True,False],"column moment flags")
    for col in columns:
        exact = sum(y >= 0 for _,y,_,_ in col)
        decoded = sum(y >= 0 and abs(2*x-y) <= 2 for _,y,_,x in col)
        equal(exact if flag(col) else decoded,exact,"count repair on outliers")
        if flag(col):
            reject("omit exact count repair",decoded,exact)
    for p in (2,3,5,7,11,13):
        for v in range(-20,21):
            for c in range(p):
                equal((1-pow(v-c,p-1,p)) % p,int(v % p == c),"Fermat indicator")
    print("sample clip", sum(kept), "of 4, flagged 1 of 2")


def solve(matrix, n, p=None):
    """RREF with free variables zero over rationals or a prime field."""
    def red(x):
        return F(x) if p is None else x % p
    a = [[red(x) for x in row] for row in matrix]
    pivots = []
    for j in range(n):
        h = len(pivots)
        i = next((k for k in range(h, len(a)) if a[k][j]), None)
        if i is None:
            continue
        a[h], a[i] = a[i], a[h]
        inv = 1/a[h][j] if p is None else pow(a[h][j], -1, p)
        a[h] = [red(x*inv) for x in a[h]]
        for k, row in enumerate(a):
            if k != h and row[j]:
                a[k] = [red(x-row[j]*u) for x, u in zip(row, a[h])]
        pivots.append(j)
    if any(row[-1] for row in a[len(pivots):]):
        return None, len(pivots)
    result = [0]*n
    for i, j in enumerate(pivots):
        result[j] = a[i][-1]
    return result, len(pivots)


def bins(hist, primes):
    return {(p, y): sum(val for x, val in hist.items()
                         if tuple(t % p for t in x) == y)
            for p in primes for y in product(range(p), repeat=len(next(iter(hist))))}


def recover(box, data):
    rows = [[int(tuple(t % p for t in x) == y) for x in box] + [v]
            for (p,y), v in data.items()]
    values, rank = solve(rows, len(box))
    if values is None or rank < len(box) or any(x < 0 or int(x) != x for x in values):
        return None
    return dict(zip(box, map(int, values)))


def tomography():
    primes = (2,3,5,7,11,13)
    small = list(product(range(8), repeat=2))
    small_data = bins(dict.fromkeys(small, 1), primes[:4])
    small_rows = [[int((a % p, b % p) == y) for a,b in small]+[v]
                  for (p,y),v in small_data.items()]
    equal(solve(small_rows,64)[1], 62, "joint rank counterexample")
    equal(recover(small,small_data), None, "refuse ambiguous histogram")
    d0 = 1+sum(p-1 for p in primes)
    line = {(x,): x*x+2 for x in range(-5, d0-5)}
    equal(recover(list(line), bins(line, primes)), line, "full scalar window")
    boundary = [(i,) for i in range(d0+1)]
    equal(recover(boundary, bins(dict.fromkeys(boundary, 0), primes)), None,
          "rank wall")
    box = list(product(range(-7,7), repeat=2))
    hist = {x: (17*x[0] + 11*x[1] + 3*x[0]*x[1]) % 13 for x in box}
    data = bins(hist, primes)
    equal(recover(box, data), hist, "nontrivial joint inverse")
    broken = data.copy()
    broken[2,(0,0)] += 1
    equal(recover(box, broken), None, "inconsistent table")
    reject("single prime inverse", recover(box, bins(hist, (7,))), hist)
    # Short projections and coprime binomial relations.
    for i,j in product(range(1,5), repeat=2):
        if gcd(i,j) != 1:
            continue
        for p in primes:
            for c in range(p):
                equal(sum(v for (q,(x,y)),v in data.items() if p == q and (i*x+j*y) % p == c),
                      sum(v for (x,y),v in hist.items() if (i*x+j*y) % p == c),
                      "line sums")
        equal((2**i)**j - (2**j)**i, 0, "primitive kernel")
    big = prod(primes)
    equal(bins({(big,): 1}, primes), bins({(0,): 1}, primes), "long weight collision")
    reject("modular order test", int(0 >= big), int(big >= big))
    # Filter by two sampled predictions, two full scores and arbitrary corrections.
    # Use an independently decoded pair histogram for each populated slice.
    xs = list(range(16))
    def gates(x):
        return [int((x ^ j).bit_count() >= 2) for j in (0,1,3,8,14)]
    vectors = ((1,-1,1,-1,1), (-1,1,1,1,-1))
    def dot(c,h):
        return sum(a*b for a,b in zip(c,h))
    oracle = 0
    slices = {}
    decoded = 0
    for x in xs:
        h, hp = gates(x), gates(x & 12)
        anchor = tuple(dot(c,hp) for c in vectors)
        actual = tuple(dot(c,h) for c in vectors)
        delta = tuple(u-v for u,v in zip(actual, anchor))
        sample = tuple(2*dot(c[:2], [a-b for a,b in zip(h,hp)]) for c in vectors)
        extra = (2**140*h[0]-2**139*h[1], -9*h[3]+7*h[4])
        def lookup(z):
            return int(3*z[0]+extra[0] >= 1) ^ int(-5*z[1]+extra[1] >= -3)
        oracle += lookup(actual)
        for z in product(range(-2,4), repeat=2):
            if lookup(z):
                slices.setdefault((anchor,sample,z), Counter())[delta] += 1
    for (anchor,sample,z), freq in slices.items():
        room = [range(min(x[i] for x in freq), max(x[i] for x in freq)+1) for i in range(2)]
        require(all(abs(x[i]-sample[i]) <= 6 for i in (0,1) for x in freq), "sample center")
        found = recover(list(product(*room)), bins(freq, primes))
        require(found is not None, "hybrid inverse")
        decoded += found.get(tuple(a-b for a,b in zip(z,anchor)), 0)
    equal(decoded, oracle, "hybrid column filters")
    require(0 < decoded < 16, "nonconstant hybrid")
    print("tomography", d0, len(box), "rank obstruction 62/64", "hybrid XOR", decoded, "of", len(xs))


def digit_add(weights, bits, radix_width):
    base = 1 << radix_width
    require(base > len(weights)+1, "block capacity")
    result = 0
    for sign in (-1,1):
        terms = [w*sign for w,x in zip(weights, bits) if x and w*sign > 0]
        low = high = 0
        for shift in range(0, max(terms, default=0).bit_length(), radix_width):
            block = sum(w >> shift & (base-1) for w in terms)
            low += (block % base) << shift
            high += (block // base) << (shift+radix_width)
        result += sign*(low+high)
    return result


def shared():
    weights = (2**201+7, -2**194-1, -37, 7, 13, -7)
    for bits in product(range(2), repeat=6):
        equal(digit_add(weights,bits,3), sum(w*x for w,x in zip(weights,bits)),
              "long signed adder")
        w = max(abs(v).bit_length() for v in weights)+(len(weights)+1).bit_length()+3
        dim = 2*(len(weights)+w+2)
        words = [abs(v)*(bit if v >= 0 else 1-bit) for v,bit in zip(weights,bits)]
        words += [0]*(dim-len(words))
        tagged = [(j << w) + v for j,v in enumerate(words)]
        equal(len(set(tagged)),dim,"distinct padded adder inputs")
        equal((sum(tagged) % (1 << w))+sum(min(v,0) for v in weights),
              sum(v*bit for v,bit in zip(weights,bits)),"padded low sum")
    for x in range(256):
        true = ((x & 3) == 3, (x & 12) == 12, x.bit_count())
        out = direct = 0
        for left,right,total in product(range(2),range(2),range(9)):
            guessed = (left,right,total)
            match = int(true == guessed)
            packed = true[0] + 2*true[1] + 4*true[2]
            tag = left+2*right+4*total
            atom = prod(1-((packed ^ tag) >> i & 1) for i in range(6))
            equal(match, atom, "common guess")
            y = int(left+2*right+total+4*(x >> 7) >= 6)
            out += match*y
            if match:
                direct = y
        equal(out, direct, "shared measurement routing")
    reject("drop measurement predicate", sum(range(8)), 3)
    bucket_checks = 0
    for k in range(1,33):
        for cost in range(1,k+1):
            d = 1 << (cost-1).bit_length()
            equal(d//2 < cost <= d, True, "dyadic assignment")
            for count in range(k//cost+1):
                require(count <= 2*k//d and d*(2*k//d) <= 2*k, "bucket budget")
                bucket_checks += 1
    # Exact large integer witnesses, no approximations of a central binomial probability.
    n = 10**20
    for power, exp, binary in ((5,27,False),(5,24,True),(8,18,True)):
        t, m = 100**power, 100**exp
        data = n-2*t
        require(comb(data,3) >= m, "distinct sign orientations")
        require(m*t > n*n, "49W A violation")
        # Central majority influence >= sqrt(data)/4, selector probability >= 1/16.
        require((m*t)**2*data > (64*n**3)**2, "49W B violation")
        require(t**20 <= n**19, "summary width")
        if not binary:
            require(m**20 <= n**59 and (m*(isqrt(data)+1+2*t))**20 <= n**69,
                    "new score budgets")
        elif exp == 24:
            require((m*(isqrt(data)+1+2*t))**20 <= n**59, "binary influence cap")
        else:
            require(m**20 <= n**39, "binary exact cap")
    # Repeat with explicit small majority and AND tables.
    for t in (1,2,3,4):
        for cut in {1, (t+3)//4}:
            bank = [[int(2*t*int(((x >> (2*t)) ^ j).bit_count() >= 3)
                         + sum((x >> (2*i) & 3) == 3 for i in range(t)) >= 2*t+cut)
                     for x in range(1 << (2*t+5))] for j in (0,1,2,4)]
            require(len({tuple(v) for v in bank}) == 4, "distinct middle gates")
            for table in bank:
                require(table[-1] and not table[0], "simultaneous activity")
                for i in range(2*t+5):
                    require(any(table[x] != table[x ^ (1 << i)] for x in range(len(table))),
                            "relevant measurement")
    print("measurements 256", "buckets", bucket_checks, "strict profiles 3")


def estimate_word(u, v, point=None):
    def same(length):
        if point is None:
            return int(u[:length] == v[:length])
        return int(evaluate(u[:length],point,19) == evaluate(v[:length],point,19))
    return same(len(u)) + sum(a*(1-b)*same(i) for i,(a,b) in enumerate(zip(u,v)))


def binary_word(x):
    return tuple(x >> i & 1 for i in (3,2,1,0))


def xor_poly(x,y):
    return x+y-2*x*y


def anchor_checks():
    words = [binary_word(i) for i in range(16)]
    pairs = 0
    for i,u in enumerate(words):
        for j,v in enumerate(words):
            equal(estimate_word(u,v), int(i >= j), "prefix comparator tie")
            if i != j:
                require(sum(evaluate(u,t,19) == evaluate(v,t,19) for t in range(16)) <= 3,
                        "root bound")
            pairs += 1
    reject("flip XOR sign", 1+1+2, xor_poly(1,1))
    reject("wrong prefix orientation", estimate_word(words[1],words[3]), 1)
    # Select column targets from separately tabulated prefix fingerprints.
    # Retain the common mask even for the constant term of equivalence.
    saved = 0
    exact = 0
    changes = []
    for z in range(4):
        v = (words[3*z+1],words[14-2*z])
        for y in range(8):
            u = (words[(z+y)%16],words[(2*y+z)%16])
            good = int(y != z)
            truth = [estimate_word(a,b) for a,b in zip(u,v)]
            exact += good*(1-xor_poly(*truth))
            for t in range(16):
                estimates = []
                for a,b in zip(u,v):
                    table = Counter()
                    for k in range(5):
                        table[k,evaluate(a[:k],t,19)] += 1 if k == 4 else a[k]
                    chosen = sum(table[k,evaluate(b[:k],t,19)]*(1 if k == 4 else 1-b[k])
                                 for k in range(5))
                    equal(chosen, estimate_word(a,b,t), "column select")
                    estimates.append(chosen)
                saved += good*(1-xor_poly(*estimates))
    require(saved != 16*exact, "nonzero fingerprint stress error")
    require(abs(F(saved,16*32)-F(exact,32)) <= F(4*25*4,16), "fingerprint error")
    reject("unmasked constant", saved+4*16, saved)
    gates = [[int((x ^ j).bit_count() >= 3) for x in range(32)] for j in (0,1,3,7)]
    costs = [1,2,4,8]
    charge = sum(w*influence(h,5) for w,h in zip(costs,gates))
    for i,j in combinations(range(5),2):
        for p,q in product(range(2),repeat=2):
            val = 0
            for x in range(32):
                xp = (x & ~(1 << i | 1 << j)) | (p << i) | (q << j)
                for h,w in zip(gates,costs):
                    val += w*(h[x] != h[xp])
                    equal(5*h[x] >= 3, 5*(h[x]-h[xp]) >= 3-5*h[xp], "anchor sign")
            changes.append(F(val,32))
    require(sum(changes)/len(changes) <= charge/5, "union of paths")
    reject("change sign", 5*(1-1) >= 3+5*1, 5*1 >= 3)
    equal((saved,exact), (257,13), "nontrivial fingerprint value")
    print("word pairs", pairs, "XNOR stress", F(saved,512), "vs", F(exact,32),
          "anchor mean", sum(changes)/len(changes))


def cofactor_transfer(discard):
    # A single parity cofactor among sixteen addresses.
    candidates = []
    for addr in range(16):
        table = [parity(x) if addr == 0 else int(x == 0) for x in range(16)]
        if discard and influence(table,4) > 1:
            table = [0]*16
        candidates.append(table)
    return max(influence(row,4) for row in candidates), F(sum(map(sum,candidates)),256)


def restriction_checks():
    blind = [int((x & 1) and ((x >> 1) & 7) != 5) for x in range(32)]
    for x in range(32):
        equal(blind[x], int(4*(x & 1)+(((x >> 1) & 7)^5).bit_count() >= 5),
              "blind threshold")
    equal(sum(blind[x] != blind[x & 15] for x in range(32)), 0, "ignored bit")
    equal(sum(blind[x] != blind[x & 14] for x in range(16)), 7, "pinned blind spot")
    tab = [int((x >> 4) == 0)*parity(x & 15) for x in range(256)]
    checks = 0
    for mask in range(256):
        free = [i for i in range(8) if mask >> i & 1]
        images = [sum((x >> j & 1) << i for j,i in enumerate(free))
                  for x in range(1 << len(free))]
        parts = [[tab[x | addr] for x in images] for addr in range(256) if not addr & mask]
        lhs = sum(influence(part,len(free)) for part in parts)/len(parts)
        rhs = F(sum(tab[x] != tab[x ^ (1 << i)] for i in free for x in range(256)),256)
        equal(lhs, rhs, "cofactor identity")
        checks += 1
    equal(cofactor_transfer(True), (F(1,2),F(15,256)), "discard expensive candidates")
    reject("omit cofactor discarding", cofactor_transfer(False), (F(1,2),F(15,256)))
    # Repeated occurrences with different padding must choose one candidate per name.
    groups = ((1,4,2,4), (2,1), (0,1,2,1))
    require(sum(min(g)*len(g) for g in groups) < sum(map(sum,groups)), "incidence choice")
    for a in product(range(2),repeat=3):
        counts = []
        for t in (0,1):
            signed = list(a) + [t] + [1-i*j for i,j in combinations(a,2)] + [i | (1-t) for i in a]
            counts.append(sum(signed))
            s = sum(a)
            equal(counts[-1], s+t+3-comb(s,2)+(1-t)*3+t*s, "gadget expression")
        equal(10-max(counts), 3+int(not any(a)), "pair gadget")
    reject("omit gadget penalty", 3, 4)
    print("restriction identities", checks, "blind", F(7,16), "discarded max",
          cofactor_transfer(False)[0], "gadget rows 16")


def decode(samples, degree, errors, prime):
    width = degree+errors+1
    matrix = []
    for t,y in samples:
        matrix.append([pow(t,i,prime) for i in range(width)] +
                      [-y*pow(t,i,prime) for i in range(errors)] +
                      [y*pow(t,errors,prime)])
    sol, _ = solve(matrix,width+errors,prime)
    if sol is None:
        return None
    rem = sol[:width]
    locator = sol[width:]+[1]
    answer = [0]*(degree+1)
    for i in reversed(range(degree+1)):
        answer[i] = rem[i+errors]
        for j,c in enumerate(locator):
            rem[i+j] = (rem[i+j]-c*answer[i]) % prime
    return None if any(rem) else answer


def decoder_checks():
    codes = []
    for x in range(8):
        bits = [x >> i & 1 for i in range(3)]
        code = bits + [parity(evaluate(bits,t,19) & u) for t,u in product(range(16),repeat=2)]
        codes.append(code)
    require(min(sum(i != j for i,j in zip(a,b)) for a,b in combinations(codes,2))*4
            >= len(codes[0]), "systematic distance")
    for x,y in product(range(8),repeat=2):
        equal([i^j for i,j in zip(codes[x],codes[y])], codes[x^y], "parity names")
    had = [[parity(x & y) for y in range(16)] for x in range(16)]
    for x in range(16):
        received = [v ^ (i in (0,5,7)) for i,v in enumerate(had[x])]
        near = min(range(16), key=lambda v: sum(a != b for a,b in zip(had[v],received)))
        equal(near,x,"Hadamard decoding")
    # Tensor interpolation on the 2 by 2 grid and line correction over a prime.
    p = 17
    def extend(a,b):
        return (a*(1-b)+b*(1-a)) % p
    equal([extend(i,j) for i,j in product(range(2),repeat=2)], [0,1,1,0], "grid interpolation")
    lines = 0
    for t in range(1,p):
        equal(len({((1+t*i)%p,(1+t*j)%p) for i,j in product(range(p),repeat=2)}),
              p*p, "uniform direction")
    for i,j in product(range(2),repeat=2):
        for a,b in ((0,0),(1,2),(4,5)):
            for count in range(5):
                samples = [(t, (extend(i+t*a,j+t*b)+int(t <= count)) % p) for t in range(1,p)]
                coeff = decode(samples,2,4,p)
                require(coeff is not None, "line solve")
                equal(coeff[0], extend(i,j), "quotient at zero")
                if count == 4 and (a,b) == (0,0):
                    reject("identity decoder", samples[0][1], coeff[0])
                lines += 1
    for q in range(2,64):
        r = 4*q
        require(2**(r+q)*F(16,1000)**(r//2) < 1, "fixed directions")
    print("PCPP words", len(codes), "corrected lines", lines)


def exponents():
    cases = 0
    for alpha,eps,H,rho in product((F(i,20) for i in range(11)),
            (F(1,20), F(1,50), F(1,100)), (100,200,1000), (F(5,2),F(3))):
        a = eps/(10**5*H)
        p = 1-alpha-eps/10
        d = 2*(1-alpha)-eps/4
        u = rho*(1-alpha)-eps/2
        s = u-d
        require(s > 0 and d/2+4*a < p, "sample and prime")
        require((s+u)/2+3*a < (rho-1)*p, "tomography exponent")
        require(max(p+alpha,1-eps/2)+40*H*a < 1-eps/20, "rank slack")
        require(max(F(1,2)-eps/2+a,4*a) < F(1,2)-eps/3 < p, "moment primes")
        require(a-eps/2 < -eps/3, "anchor loss")
        cases += 1
    for h in range(8,30):
        u = 1 << h
        q = u+3*h
        m = 4*u
        lam = (m+1).bit_length()
        log_size = lam**((lam-1).bit_length())
        # Test size slack in logarithmic units, without allocating S or G.
        require(10*log_size+50*h < 100*log_size, "decoder versus G")
        require(3*log_size <= 3*((4*q+1).bit_length()**
                                 (((4*q+1).bit_length()-1).bit_length())),
                "cofactor description bound")
        l = (q+h-1)//h
        field_bits = (100*l*u-1).bit_length()
        require((l+1)*field_bits < 4*u, "oracle padding")
        require(q+6*h+4 < 4*u and 4*u <= 4*q, "address slack")
    print("exponent profiles", cases, "address samples 22")


def main():
    regular_bank()
    polynomial_counts()
    printer()
    thinnings()
    mask_and_repair()
    tomography()
    shared()
    anchor_checks()
    restriction_checks()
    decoder_checks()
    exponents()
    print("mutations rejected", len(set(caught)), "distinct /", len(caught), "total")
    print("PASS")


if __name__ == "__main__":
    main()
