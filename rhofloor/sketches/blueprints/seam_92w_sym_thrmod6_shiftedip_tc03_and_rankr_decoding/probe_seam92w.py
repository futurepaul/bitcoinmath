"""Small exact witnesses for six parts of the argument."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def model(s):
    return s*s+5, 3*s+4, 2*s*s+1


def histogram():
    return {(s, b): (s+i*i+1) % 6
            for i, b in enumerate(((-1, 0, 1), (6, 0, 1), (1, 2, 0)))
            for s in range(36)}


def hashed(b, q, x):
    h = 0
    for v in reversed(b):
        h = (h*x+v) % q
    return h


def readings(hist, primes):
    out = {}
    for q in primes:
        for x in range(q):
            for j in range(1, 4):
                bins = Counter()
                for (s, b), w in hist.items():
                    a = tuple(u+v for u, v in zip(b, model(s)))
                    label = tuple((u-v) % q for u, v in zip(a, model(s % q)))
                    bins[hashed(label[:j], q, x), s % q] += w
                out[j, q, x] = bins
    return out


def invert(equations, width):
    basis = {}
    for q, residue, rhs in equations:
        row = {j: F(1) for j in range(residue, width, q)}
        row[width] = F(rhs)
        while row:
            p = min(row)
            if p == width:
                require(not row[p], "inconsistent")
                break
            if p not in basis:
                a = row[p]
                basis[p] = {i: v*F(1, a) for i, v in row.items() if v}
                break
            a = row[p]
            for i, v in basis[p].items():
                row[i] = row.get(i, 0)-a*v
                if not row[i]:
                    del row[i]
    require(len(basis) == width, "rank")
    result = [0]*width
    for j in reversed(range(width)):
        result[j] = basis[j].get(width, 0)-sum(
            v*result[i] for i, v in basis[j].items() if j < i < width)
    return result


def recover(sketch, primes, cap):
    live = [()]
    for j in range(1, 4):
        marg = {}
        for q in primes:
            for x in range(q):
                totals = Counter()
                for (h, _), w in sketch[j, q, x].items():
                    totals[h] += w
                marg[q, x] = totals
        grow = []
        for prefix in live:
            for v in range(-1, 7):
                b = prefix+(v,)
                if min(t[hashed(b, q, x)] for (q, x), t in marg.items()):
                    grow.append(b)
                    if len(grow) > cap:
                        return None
        live = grow
    answer = {}
    used = []
    for b in live:
        eq = []
        for q in primes:
            for x in range(q):
                h = hashed(b, q, x)
                if all(c == b or hashed(c, q, x) != h for c in live):
                    eq.extend((q, r, sketch[3, q, x][h, r]) for r in range(q))
                    used.append((b, q))
                    break
        for s, w in enumerate(invert(eq, 36)):
            answer[s, b] = w
    return answer, used


def label_loss(values, claims):
    wrong = missing = mass = square = 0
    for v, guesses in zip(values, claims, strict=True):
        mass += len(guesses)-1
        wrong += sum(g != v for g in guesses)
        missing += v not in guesses
        square += sum(sum((x-y)**2 for x, y in zip(g, v, strict=True)) for g in guesses)
    require(wrong <= square and wrong-mass == missing, "loss identity")
    return square, mass, wrong, missing


def lift(y, r):
    return sum(comb(2*r-1, j)*y**j*(1-y)**(2*r-1-j)
               for j in range(r, 2*r))


def pascal(first, size):
    m = [[comb(first+i, j) for j in range(size)] for i in range(size)]
    for k in range(size):
        for i in reversed(range(k+1, size)):
            m[i] = [a-b for a, b in zip(m[i], m[i-1])]
    return prod(m[i][i] for i in range(size))


def tensor(degree):
    # Interpolate at consecutive integers and compare through order three.
    x, y, z = (2, -1, 5, 8), (-3, 7, 6, -1), (4, 1, -2, 7, 5)
    def evaluate(t):
        a = t*sum((x[0]+t*x[i])*(y[0]+t*y[i])*(z[0]+t*z[i]) for i in range(1, 4))
        b = prod(v[0]+t*t*sum(v[1:4]) for v in (x, y, z))
        return a-b+(1-3*t)*x[0]*y[0]*(z[0]+t**3*z[4])
    c = [F(0)]*(degree+1)
    for i in range(degree+1):
        term = [F(evaluate(i))]
        for j in range(degree+1):
            if i != j:
                term = [F(a-b*j, i-j) for a, b in zip([0]+term, term+[0])]
        c = [a+b for a, b in zip(c, term)]
    target = x[0]*y[0]*z[4]+sum(
        x[i]*y[i]*z[0]+x[i]*y[0]*z[i]+x[0]*y[i]*z[i] for i in range(1, 4))
    return tuple(c[:4]), target


def sampler():
    # Exact centered moments from enumerating independent masks.
    totals = []
    for w in range(1, 7):
        counts = Counter(sum(v == 0 for v in mask) for mask in product(range(4), repeat=w))
        var, fourth = (F(sum(c*(4*i-w)**j for i, c in counts.items()), 4**w)
                       for j in (2, 4))
        require(var == 3*w, "mask variance")
        require(fourth == 21*w+27*w*(w-1), "mask fourth moment")
        totals.append((var, fourth))
    return totals


def gaussian(a, b):
    x, y = a
    u, v = b
    return x*u-y*v, x*v+y*u


def dial(t, b, u):
    powers = [(1, 0)]
    for _ in range(u):
        powers.append(gaussian(powers[-1], (t, b)))
    return tuple(gaussian(powers[u-j], (x, -y)) for j, (x, y) in enumerate(powers))


def turns(u, b):
    least = F(1)
    samples = 0
    for t in range(-2*b, 2*b+1):
        d = dial(t, b, u)
        for v in range(-5*b, 5*b+1):
            if u*abs(v-t) < 20*b:
                continue
            samples += 1
            e = dial(v, b, u)
            dot = sum(x*z+y*w for (x, y), (z, w) in zip(d, e))
            sq = (u+1)**2*((t*t+b*b)*(v*v+b*b))**u
            least = min(least, F(sq-dot*dot, sq))
    radius = (20*b-1)//u
    require(samples == (4*b+1)*(10*b-2*radius), "turn coverage")
    return least


def scores(word):
    return (sum(2*v-1 for v in word)+1,
            sum((2*v-1)*(-1)**i for i, v in enumerate(word))-1)


def allocation():
    # Two disjoint purchases of size four cannot fit six positions.
    points = list(product((0, 1), repeat=6))
    costs = {}
    for choice in ((0, 0), (0, 10), (10, 0)):
        mass = sum(prod((t*t+b*b)**100 for t, b in zip(scores(w), choice)) for w in points)
        costs[choice] = F(mass, 2**(100*sum(bool(i) for i in choice)))
    opt = max(costs, key=costs.get)
    idx = opt.index(10)
    on = [prod((t*t+b*b)**100 for t, b in zip(scores(w), opt)) for w in points]
    require(F(sum(on), 2**100) == costs[opt], "normalized partition")
    far = sum(a for w, a in zip(points, on) if abs(scores(w)[idx]) > 20)
    require(F(far, sum(on)) <= F(5, 8)**100, "on")
    return opt, costs[opt], costs[0, 0], far


def shifted(w, n, shift):
    return sum(w[i]*w[n+(i+shift) % n] for i in range(n)) % 2


def pairing(n, shift, pairs, anchor, edges):
    free = tuple(j for i in pairs for j in (i, n+(i+shift) % n))
    if len(set(free)) != 2*len(pairs):
        return False
    if any(len(set(e).intersection(free)) > 1 for e in edges):
        return False
    signs, offsets = set(), set()
    for bits in product((0, 1), repeat=len(free)):
        w = list(anchor)
        for i, bit in zip(free, bits):
            w[i] = bit
        signs.add(tuple(v > 0 for v in scores(w)))
        ip = sum(a*b for a, b in zip(bits[::2], bits[1::2]))
        offsets.add((shifted(w, n, shift)-ip) % 2)
    return len(signs) == 1 and len(offsets) == 1


def collision():
    # Each modulus through four divides at least three steps.
    side = [[], []]
    for bits in product((0, 1), repeat=5):
        s = 1+sum(a*b for a, b in zip(bits, (4, 3, 6, 12, 24)))
        side[sum(bits) % 2].append(s)
    return tuple(tuple(sorted(v)) for v in side)


def moments(words, qs, upto):
    tab = Counter()
    for q in qs:
        for w in words:
            for i in range(upto+1):
                tab[q, w % q, i] += w**i
    return tab


def field_mul(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 64:
            a ^= 67
    return c


def pair_orbits():
    # All nonzero differences. Translation then determines the first endpoint.
    out = []
    for b in range(1, 64):
        row = [field_mul(a, b) for a in range(1, 64)]
        require(row[0] == b, "field identity")
        require(sorted(row) == list(range(1, 64)), "field residues")
        out.append(len(set(row)))
    return out


def reciprocal(t, r, degree):
    capacity = t*(degree+1)//(t-r)
    slots = [[] for _ in range(t)]
    for i in range(capacity*(t-r)):
        slots[i % t].append(1+i//(t-r))
    return tuple(tuple(row) for row in slots)


def reciprocal_test(slots, r, d):
    t = len(slots)
    cap = t*(d+1)//(t-r)
    if max(map(len, slots)) > d+1:
        return False
    for x in range(1, cap+2):
        # Interpolate the reciprocal at each assigned point on each diagonal.
        diag = [sum(F(1, u)*prod(F(x-v, u-v) for v in row if v != u)
                    for u in row) for row in slots]
        rank = sum(x*y != 1 for y in diag)
        if (rank <= r) != (x <= cap):
            return False
    return True


def determinant_poly(a):
    n = len(a)
    out = [0]*(n+1)
    for perm in permutations(range(n)):
        sign = (-1)**sum(x > y for x, y in combinations(perm, 2))
        v = [sign]
        for i, j in enumerate(perm):
            v = [(i == j)*u-a[i][j]*w for u, w in zip(v+[0], [0]+v)]
        out = [u+w for u, w in zip(out, v)]
    return out


def bit_read(a, r):
    p = determinant_poly(a)
    for i in reversed(range(r+1)):
        c = p[r+1+i]*(-1)**(r+1)
        for j in range(r+2):
            p[i+j] -= c*comb(r+1, j)*(-1)**j
    require(not any(p[r+1:]), "division")
    return c


def block(r, bit, offset):
    n = 2*r+1
    return tuple(tuple(bit*(i == j)+sum(
        ((i+offset+2*k) % 5-2)*((j*j+k+offset) % 7-3) for k in range(r))
        for j in range(n)) for i in range(n))


def near_triangle(base):
    # Rescaled reciprocal at one. The discarded triangle shrinks as base grows.
    err = [[F(base**i, base**j) for j in range(3)] for i in range(3)]
    exact = [[(i == j)-err[i][j] for j in range(3)] for i in range(3)]
    tri = [[v if j < i else 0 for j, v in enumerate(row)] for i, row in enumerate(exact)]
    delta = max(abs(u-v) for a, b in zip(exact, tri) for u, v in zip(a, b))
    return bit_read(exact, 1), bit_read(tri, 1), delta


def sparse_check(w):
    ans = recover(w["sketch"], w["primes"], w["capacity"])
    if ans is None:
        return False
    h, used = ans
    return h == histogram() and len(used) == 13 and (
        (1, 2, 0), 7) in used and ((6, 0, 1), 7) not in used


def moment_check(w):
    a, b = w["sides"]
    q = range(1, 5)
    return (len(a) == len(b) == 16 and not set(a).intersection(b)
            and moments(a, q, 2) == moments(b, q, 2)
            and moments(a, q, 3) != moments(b, q, 3))


def dial_check(w):
    num, den = w["turn"]
    return den > 0 and 4*num >= 3*den and num <= den


def profit_check(w):
    opt, chosen, off, far = w["profit"]
    return opt == (0, 10) and chosen > off > 0 and far == 0


def bridge_check(w):
    a, b, c = w["bridge"]
    return a == 1 and b == 0 and c == F(1, 64)


def bit_check(w):
    return all(bit_read(a, r) == b for r, b, a in w["blocks"])


def loss_check(w):
    values = ((1, 2), (1, 3), (0, 0))
    return label_loss(values, w["guesses"]) == (0, 0, 0, 0)


def damage_sketch(sketch):
    changed = {}
    for key, table in sketch.items():
        new = table.copy()
        if key[0] == 3:
            new[hashed((-1, 0, 1), key[1], key[2]), 0] += 1
        changed[key] = new
    return changed


def data_checks():
    qs = (7, 11, 13, 17, 19)
    sketch = readings(histogram(), qs)
    pair = (8, 2, (0, 1), ((0,)*7+(1,))*2, ((0, 8), (1, 9), (2, 10)))
    a, b = collision()
    slots = reciprocal(5, 2, 3)
    blocks = [(r, bit, block(r, bit, r+1)) for r in (1, 2) for bit in (0, 1)]
    angle = turns(20, 2)
    good = dict(
        tensor=tensor(6), pascal=pascal(9, 8), moments=sampler(),
        lifted=lift(-13, 4) % 7**4, guesses=(((1, 2),), ((1, 3),), ((0, 0),)),
        turn=(angle.numerator, angle.denominator), profit=allocation(), pair=pair,
        sides=(a, b), orbit=pair_orbits(), slots=slots, blocks=blocks,
        bridge=near_triangle(64), sketch=sketch, primes=qs, capacity=3, reject=2)
    tests = {
        "tensor": lambda w: w["tensor"] == ((0, 0, 0, -129), -129),
        "pascal": lambda w: w["pascal"] == 1,
        "sampling": lambda w: w["moments"] == [(3, 21), (6, 96), (9, 225),
                                                  (12, 408), (15, 645), (18, 936)],
        "lift": lambda w: w["lifted"] == 1,
        "label": loss_check,
        "turn": dial_check,
        "profit": profit_check,
        "pair": lambda w: pairing(*w["pair"]),
        "collision": moment_check,
        "orbit": lambda w: w["orbit"] == [63]*63,
        "capacity": lambda w: reciprocal_test(w["slots"], 2, 3),
        "decoder": bit_check,
        "residual": bridge_check,
        "isolate": sparse_check,
        "overflow": lambda w: recover(w["sketch"], qs, w["reject"]) is None,
    }
    edits = {}
    def change(label, target, **updates):
        edits[label] = (target, dict(good, **updates))

    change("extra cubic term", "tensor", tensor=((0, 0, 0, -128), -129))
    change("swap Pascal rows", "pascal", pascal=-1)
    change("lose fourth moment", "sampling", moments=good["moments"][:-1]+[(18, 935)])
    change("keep one digit", "lift", lifted=-13 % (7**4))
    change("wrong label", "label", guesses=(((1, 2),), ((1, 2),), ((0, 0),)))
    change("missing label", "label", guesses=(((1, 2),), (), ((0, 0),)))
    change("mass balanced errors", "label", guesses=(((1, 2), (1, 3)), (), ((0, 0),)))
    change("weak turn", "turn", turn=(749, 1000))
    change("undefined turn", "turn", turn=(0, 0))
    change("invalid squared sine", "turn", turn=(5, 4))
    change("disjointness breach", "profit", profit=((10, 10),)+good["profit"][1:])
    change("self edge", "pair", pair=pair[:4]+(((0, 10),),))
    change("cross edge", "pair", pair=pair[:4]+(((0, 11),),))
    change("gate changes", "pair", pair=pair[:3]+((0,)*16, pair[4]))
    change("alter weight", "collision", sides=(a, b[:-1]+(b[-1]+1,)))
    change("identical laws", "collision", sides=(b, b))
    change("skip multiplier", "orbit", orbit=[62]+[63]*62)
    change("miss diagonal", "capacity", slots=(slots[0][1:],)+slots[1:])
    change("overfill slot", "capacity", slots=(slots[0]+(7,),)+slots[1:])
    change("wrong scalar", "decoder", blocks=[(1, 1, blocks[0][2])]+blocks[1:])
    change("erase upper noise", "residual", bridge=(1, 1, F(1, 64)))
    change("inflate bucket", "isolate", sketch=damage_sketch(sketch))
    change("understate support", "isolate", capacity=2)
    change("overstate limit", "overflow", reject=3)
    return good, tests, edits


def checks():
    good, tests, edits = data_checks()
    for name, test in tests.items():
        require(test(good) is True, name)
    for label, (name, candidate) in edits.items():
        require(tests[name](candidate) is False, label)

    for q in (2, 3, 5, 7):
        for r in range(1, 6):
            for z in range(-4, 5):
                for bit in (0, 1):
                    require(lift(q*z+bit, r) % (q**r) == bit, "lift")
    for i in range(8):
        for j in range(1, 10):
            require(pascal(i, j) == 1, "Pascal")
    for u, scale in ((8, 3), (20, 2), (40, 1)):
        require(turns(u, scale) >= F(3, 4), "dial")
    require(dial_check({"turn": (3, 4)}) and dial_check({"turn": (1, 1)}), "turn endpoints")
    require(label_loss(((0,), (1,)), (((1,), (0,)), ())) == (1, 0, 1, 1), "mass")
    for t in range(1, 8):
        for r in range(t):
            for d in range(4):
                require(reciprocal_test(reciprocal(t, r, d), r, d), "capacity")
    for r in range(3):
        for bit in (0, 1):
            for j in range(6):
                require(bit_read(block(r, bit, j), r) == bit, "scalar")
    for b in (2, 3, 16, 128):
        require(near_triangle(b) == (1, 0, F(1, b)), "ill conditioning")
    print("Exact checks passed", len(tests), "obligations", len(edits), "negative controls")
    print("Histogram entries", len(histogram()), "isolated", len(recover(
        good["sketch"], good["primes"], 3)[1]), "prime and vector pairs")
    print("Pair moments", len(good["sides"][0]), "weights per law",
          "block gap", near_triangle(128))


if __name__ == "__main__":
    checks()

