"""Small exact checks for Seam 84W. No asymptotic claim rests on these cases."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def require(value, label):
    if not value:
        raise ValueError(label)


def bits(x, width):
    return tuple((x >> j) & 1 for j in range(width))


def parity_lift(u, p):
    total = sum((-2)**j * comb(u, j + 1) for j in range(p + 1))
    return total % (2 << p)


def prime_lift(u, p, ell):
    a = 2*p + 1
    total = sum(comb(a, j)*u**j*(1-u)**(a-j) for j in range(p+1, a+1))
    return total % (ell**(p+1))


def lift_data():
    return (tuple(parity_lift(u, p) for p in range(6) for u in range(80)),
            tuple(prime_lift(j*ell+b, p, ell)
                  for p in range(5) for ell in (2, 3, 5, 7)
                  for j in range(23) for b in range(2)))


def digit_data():
    rows = []
    for ell in (2, 3, 5):
        for w in range(75):
            coeff = [1]
            for _ in range(w):
                coeff = [1] + [(a+b) % ell for a, b in zip(coeff, coeff[1:])] + [1]
            coeff.extend([0]*30)
            rows.append(tuple(coeff[ell**i] for i in range(3)))
    return tuple(rows)


def carry_sum(weights):
    """Two-column-group tables in radix eight. Include the high zero."""
    groups = range(5)
    raw = [sum((w >> (3*i)) & 7 for w in weights) for i in groups]
    local = [raw[i] % 8 + (raw[i-1] // 8 if i else 0) for i in groups]
    flags = []
    out = 0
    for i in groups:
        out += ((local[i] + (flags[-1] if flags else 0)) % 8) << (3*i)
        choices = [local[j] >= 8 and all(v == 7 for v in local[j+1:i+1])
                   for j in range(i+1)]
        require(sum(choices) <= 1, "overlapping generators")
        flags.append(sum(choices) % 2)
    return out, tuple(flags)


WEIGHTS = ((511, 1, 72), (4095, 4095, 4095), (19, 54, 914),
           (7, 1, 56), (4095, 1, 0), (1, 3, 4), (0, 0, 0))


def carry_data():
    return tuple(carry_sum([w*f for w, f in zip(ws, bits(b, 3))])
                 for ws in WEIGHTS for b in range(8))


def carry_reference():
    rows = []
    for ws in WEIGHTS:
        for b in range(8):
            vals = [w for j, w in enumerate(ws) if (b >> j) % 2]
            incoming = 0
            flags = []
            for j in range(5):
                total = sum((v // 8**j) % 8 for v in vals)
                carry = (total + incoming) // 8
                flags.append(carry - total // 8)
                incoming = carry
            rows.append((sum(vals), tuple(flags)))
    return tuple(rows)


def mul(x, y):
    """Binary field modulo X^4 + X + 1."""
    z = 0
    for _ in range(4):
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 19
    return z


def poly(coefs, x):
    z = 0
    for a in reversed(coefs):
        z = a ^ mul(z, x)
    return z


def hash_data():
    freq = [0]*16
    for z, mask in product(range(16), repeat=2):
        power = 1
        lam = 0
        for i in range(4):
            lam += ((power & mask).bit_count() % 2) << i
            power = mul(power, z)
        freq[lam] += 1
    return tuple(freq)


def sign(lam, z):
    return (-1)**((lam & z).bit_count())


def bias_check(w):
    freq = w["hash"]
    for x in range(16):
        coeff = bits(x, 4)
        roots = sum(poly(coeff, z) == 0 for z in range(16))
        observed = sum(f*sign(i, x) for i, f in enumerate(freq))
        if observed != 16*roots:
            return False
        if x and roots > x.bit_length()-1:
            return False
    return True


def kept(row, col, batch):
    x, y, a, b = row, col, batch % 2, batch // 2
    t = (a+x >= 1, 2*b-y >= 0, a+b+y >= 2, x != 0)
    return 3*(t[0] and t[1]) + 5*(t[2] and not t[3]) + 6*(not t[1] and t[0])


def batched(freq):
    """Aggregate prefix characters over all batches before applying the cutoff."""
    values = []
    for x, y in product(range(2), repeat=2):
        sums = [kept(x, y, a) for a in range(4)]
        data = {}
        for lam in range(16):
            for i in range(-1, 4):
                data[lam, i] = sum(sign(lam, z >> (i+1))
                                   for z in sums if i < 0 or (z >> i) & 1)
        for c in range(16):
            answer = 0
            for i in range(-1, 4):
                if i >= 0 and (c >> i) & 1:
                    continue
                answer += sum(f*sign(lam, c >> (i+1))*data[lam, i]
                              for lam, f in enumerate(freq))
            values.append(Q(answer, sum(freq)))
    return tuple(values)


def batch_check(w):
    # Direct table in row-major order, batch values 00, 01, 10, 11.
    slices = ((0, 3, 0, 8), (0, 11, 5, 8), (3, 3, 3, 3), (6, 6, 3, 3))
    truth = tuple(sum(z >= c for z in row) for row in slices for c in range(16))
    h = w["cut"]
    errors = tuple(v-t for v, t in zip(h, truth))
    return (w["exact"] == truth and h == batched(w["hash"]) and
            min(errors) == 0 and 0 < max(errors) <= Q(4*(3+2+1+0), 16))


def design_data():
    # Graph design for all affine lines on eight evaluation points.
    return tuple(tuple(16*x + (mul(a, x) ^ b) for x in range(8))
                 for a, b in product(range(16), repeat=2))


def design_check(w):
    sets = tuple(map(set, w["design"]))
    counts = [0]*9
    for a, b in combinations(sets, 2):
        counts[len(a.intersection(b))] += 1
    return (len(sets) == 256 and all(len(s) == 8 for s in sets)
            and counts[1] == 8*16*comb(16, 2) and sum(counts[2:]) == 0)


def proof_data():
    # P(X) = Q(X,W(X)) with W(X)=X^2+X, U={0,1}.
    w = [mul(x, x) ^ x for x in range(16)]
    rows = tuple(tuple(poly((5 ^ mul(7, w[v]), 3 ^ mul(9, w[v])), x)
                       for x in range(16)) for v in range(0, 16, 2))
    columns = tuple(tuple(poly((5 ^ mul(3, x), 7 ^ mul(9, x)), w[v])
                          for v in range(0, 16, 2)) for x in range(16))
    parent = tuple(poly((5, 3 ^ 7, 7 ^ 9, 9), x) for x in range(16))
    return rows, columns, parent


def proof_check(w):
    rows, columns, parent = w["proof"]
    return (rows == tuple(zip(*columns)) and
            parent == tuple(rows[x//2][x] for x in range(16))
            and len(set(rows)) == 8 and parent[0] == 5)



BIAS = (Q(1, 5), Q(1, 2), Q(3, 4), Q(2, 3))
CUBE = tuple(product(range(2), repeat=4))
U = Q(1, 3)


def probability(x):
    return prod(p if v else 1-p for p, v in zip(BIAS, x))


LAW = tuple(map(probability, CUBE))


def bottom(x):
    a, b, c, d = x
    return (int((a and b) or (c and (not a or d))),
            int((a or not b) and (c or b or d)))


def diff(x, y):
    a, b = bottom(x)
    c, d = bottom(y)
    return Q(3*abs(a-c) + 2*abs(b-d), 10)


def mean(f):
    return sum(p*y for p, y in zip(LAW, f))


def moment(f, k):
    return mean(tuple(abs(z)**k for z in f))


def resampling(x, y):
    return prod((1-U)*(a == b) + U*(p if b else 1-p)
                for a, b, p in zip(x, y, BIAS))


def basis(mask):
    return tuple(prod(x[j]-BIAS[j] for j in range(4) if mask >> j & 1)
                 for x in CUBE)


def dot(f, g):
    return mean(tuple(a*b for a, b in zip(f, g)))


def noise_data():
    d = []
    r = []
    kernel = []
    for x in CUBE:
        d.append(sum((1-p if x[i] else p) *
                     diff(x, x[:i]+(1-x[i],)+x[i+1:]) for i, p in enumerate(BIAS)))
        row = tuple(resampling(x, y) for y in CUBE)
        kernel.append(row)
        r.append(sum(a*diff(x, y) for a, y in zip(row, CUBE))*Q(1, 2))
    return tuple(d), tuple(r), tuple(kernel)


def noise_check(w):
    d, r, kernel = w["noise"]
    if not all(sum(row) == 1 for row in kernel):
        return False
    for i in range(16):
        for j in range(16):
            if LAW[i]*kernel[i][j] != LAW[j]*kernel[j][i]:
                return False
    # Weighted endpoint disagreement reconstructed from the two marginals.
    for i, x in enumerate(CUBE):
        marg = [sum(t*bottom(y)[j] for t, y in zip(kernel[i], CUBE)) for j in range(2)]
        expect = sum(v*abs(z-h) for v, z, h in zip((3, 2), marg, bottom(x)))
        if 20*r[i] != expect:
            return False
    # Directed edge mass by brute-force unordered endpoint pairs.
    direct = sum(2*LAW[i]*diff(x, y)*probability(y) /
                 prod(BIAS[k] if x[k] else 1-BIAS[k] for k in range(4) if x[k] == y[k])
                 for i, x in enumerate(CUBE) for y in CUBE[i+1:]
                 if sum(a != b for a, b in zip(x, y)) == 1)
    return (sum(LAW) == 1 and mean(d) == direct and
            all(moment(r, j) <= U**j*moment(d, j) for j in (1, 2, 8)))


def spectrum_data(kernel):
    vectors = tuple(basis(m) for m in range(16))
    return tuple(tuple(sum(a*b for a, b in zip(row, f)) for row in kernel)
                 for f in vectors)


def spectrum_check(w):
    for i, row in enumerate(w["spectrum"]):
        if row != tuple(v*(1-U)**i.bit_count() for v in basis(i)):
            return False
    return True


def project(f):
    ans = [Q(0)]*16
    for i in (0, 1, 2, 4, 8):
        v = basis(i)
        coeff = dot(f, v) / dot(v, v)
        ans = [x+coeff*y for x, y in zip(ans, v)]
    return tuple(ans)


def generator_data(r):
    f = project(tuple(Q((j*j+3) % 11, 11) for j in range(16)))
    g = project(tuple(Q(9-j, 16) for j in range(16)))
    scores = tuple(Q(3*a-2*b-1, 10) for a, b in map(bottom, CUBE))
    left = project(tuple(-z*y-2*t*x for z, x, y, t in zip(scores, f, g, r)))
    right = project(tuple(z*x-2*t*y for z, x, y, t in zip(scores, f, g, r)))
    return f, g, left, right


def generator_check(w):
    f, g, a, b = w["generator"]
    r = w["noise"][1]
    loss = mean(tuple(2*t*(x*x+y*y) for t, x, y in zip(r, f, g)))
    return loss > 0 and dot(f, a) + dot(g, b) == -loss


def walk_data():
    # Three parallel paths, of lengths 2, 2 and 1, then external edge.
    # Each path has resistance one. The path-flow means must sum to zero.
    values = []
    for a, b, c, d in CUBE:
        gates = (a, b, 1-a, c, d, 1)
        x = [Q(0)]*5 + [Q(1)]
        y = [Q(0)]*6
        for _ in range(48):
            y = [v+t for v, t in zip(y, x)]
            means = [(x[0]+x[1])/2, (x[2]+x[3])/2, x[4], x[5]]
            avg = sum(means)/4
            path = (0, 0, 1, 1, 2, 3)
            x = [(2*o-1)*(2*(means[k]-avg)-v) for o, k, v in zip(gates, path, x)]
        values.append(sum(v*v*r for v, r in zip(y, (1, 1, 1, 1, 2, 2)))/(2*48**2))
    return tuple(values)


def walk_check(w):
    for (a, b, c, d), v in zip(CUBE, w["walk"]):
        if d or (a and b) or (c and not a):
            if not Q(1, 2) <= v <= 1:
                return False
        elif not 0 <= v <= Q(1, 256):
            return False
    return True


def data_checks():
    digest = hash_data()
    noise = noise_data()
    witness = dict(lifts=lift_data(), digits=digit_data(), carries=carry_data(),
                   hash=digest, cut=batched(digest), exact=batched((1,)*16),
                   design=design_data(), proof=proof_data(), noise=noise,
                   spectrum=spectrum_data(noise[2]), generator=generator_data(noise[1]),
                   walk=walk_data())
    expected_lifts = (tuple(range(2))*240, tuple(range(2))*460)
    expected_digits = tuple(tuple(w//ell**i % ell for i in range(3))
                            for ell in (2, 3, 5) for w in range(75))
    obligations = {
        "lifts": lambda w: w["lifts"] == expected_lifts,
        "digits": lambda w: w["digits"] == expected_digits,
        "carries": lambda w: w["carries"] == carry_reference(),
        "hash": bias_check, "cut": batch_check, "design": design_check,
        "proof": proof_check, "noise": noise_check, "spectrum": spectrum_check,
        "generator": generator_check, "walk": walk_check,
    }
    mutations = {}
    for label, key, path in (
        ("binary_lift", "lifts", (0, 329)), ("odd_lift", "lifts", (1, 321)),
        ("frobenius", "digits", (151, 1)), ("propagation", "carries", (35, 1, 3)),
        ("character", "hash", (5,)), ("offset", "cut", (19,)),
        ("intersection", "design", (0, 0)), ("private_row", "proof", (0, 2, 5)),
        ("link", "proof", (2, 9)), ("stationarity", "noise", (2, 8, 7)),
        ("damping", "noise", (1, 12)), ("eigenvalue", "spectrum", (7, 2)),
        ("energy", "generator", (2, 4)), ("cut_leak", "walk", (0,)),
    ):
        def damage(value, steps):
            if not steps:
                return value+1
            i = steps[0]
            return value[:i] + (damage(value[i], steps[1:]),) + value[i+1:]
        mutations[label] = (key, {**witness, key: damage(witness[key], path)})
    return witness, obligations, mutations


def main():
    witness, checks, edits = data_checks()
    for name, check in checks.items():
        require(check(witness), name)
    for label, (name, changed) in edits.items():
        require(not checks[name](changed), label)
    d, r, _ = witness["noise"]
    require(mean(d) == Q(1247, 4500), "weighted influence")
    require(mean(r) == Q(27239, 648000), "two-endpoint cost")
    require(moment(witness["generator"][0], 2) == Q(210257, 871200), "projection energy")
    print("exact obligations", len(checks), "negative controls", len(edits))
    print("carry chain", witness["carries"][35], "hash", witness["hash"])
    print("max batch bias", max(x-y for x, y in zip(witness["cut"], witness["exact"])))
    print("design", len(witness["design"]), "parent", witness["proof"][2])
    print("E D", mean(d), "E R", mean(r), "D8", moment(d, 8))
    print("projected energy", moment(witness["generator"][0], 2))
    print("walk outcomes", len(witness["walk"]), "OK")


if __name__ == "__main__":
    main()
