"""Exact finite checks for Seam 49W. Run with or without optimization."""

from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt, prod


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def dot(weights, bits):
    return sum(a * b for a, b in zip(weights, bits, strict=True))


def words(n):
    return list(product((0, 1), repeat=n))


def columns(weights):
    for sign in (1, -1):
        for bit in range(max((abs(w).bit_length() for w in weights), default=0)):
            yield sign, bit, tuple(i for i, w in enumerate(weights)
                                   if w * sign > 0 and (abs(w) >> bit) & 1)


def split_value(counts, width=3):
    """Sum binary column counts by adding two base-B numbers on each side."""
    high = max((c for _, _, c in counts), default=0)
    width = max(width, high.bit_length() + 1)
    base = 1 << width
    total = 0
    for sign in (-1, 1):
        blocks = {}
        for s, bit, count in counts:
            if sign == s:
                b, r = divmod(bit, width)
                blocks[b] = blocks.get(b, 0) + (count << r)
        low = carry = 0
        for b, digit in blocks.items():
            check(digit < base * base, "two-digit bound")
            low += (digit % base) * base**b
            carry += (digit // base) * base**(b + 1)
        total += sign * (low + carry)
    return total


def full(bank, top, row):
    return int(dot(top[0], [int(dot(w, row) >= t) for w, t in bank]) >= top[1])


def clipped(bank, top, row, cap):
    entries = []
    for w, t in bank:
        counters = [(s, b, sum(row[i] for i in indices))
                    for s, b, indices in columns(w)]
        level = max([1] + [c for _, _, c in counters])
        bucket = 1 << (level - 1).bit_length()
        score = split_value(counters)
        check(score == dot(w, row), "signed column score")
        entries.append((level, bucket, int(score >= t)))
    valid = True
    overflow = False
    signed = []
    for sign, bit, indices in columns(top[0]):
        valid &= sum(entries[j][0] * entries[j][2] for j in indices) <= cap
        subtotal = 0
        for t in range((cap - 1).bit_length() + 1):
            d = 1 << t
            population = sum(entries[j][2] for j in indices if entries[j][1] == d)
            overflow |= population > 2 * cap // d
            subtotal += population
        signed.append((sign, bit, subtotal))
    answer = int(not overflow and split_value(signed) >= top[1])
    if valid:
        check(not overflow and answer == full(bank, top, row), "activity invariant")
    return answer, valid, overflow


def threshold_examples():
    cube = words(6)
    rows = []
    for x in cube:
        a, b, c, d, e, f = x
        majors = (a + b + c, b + c + d, c + d + e, d + e + f,
                  e + f + a, f + a + b)
        row = tuple(int(t >= 2) for t in majors)
        rows.append(row)
    bank = [(tuple(int((j - i) % 6 < 3) for j in range(6)), 2)
            for i in range(5)]
    top = ((1,) * 5, 3)
    majority = []
    for x, row in zip(cube, rows, strict=True):
        mids = [int(sum(row[(i + j) % 6] for j in range(3)) >= 2) for i in range(5)]
        answer = int(sum(mids) >= 3)
        got, valid, _ = clipped(bank, top, row, 15)
        check(valid and got == answer, "majority triple")
        majority.append(answer)
    check(sum(majority) == 32, "odd majority self-duality")
    weights = (5, -6, 13, 9, -11, 3)
    bank2 = [(weights[i:] + weights[:i], 4 + i) for i in range(6)]
    top2 = ((-9, 11, 18, -7, 5, 13), 16)
    for cap in range(1, 19):
        for row in cube:
            clipped(bank2, top2, row, cap)
    check(any(clipped(bank2, ((1,) * 6, 3), row, 1)[2] for row in cube), "overflow reached")
    ident = [(tuple(int(i == j) for i in range(6)), 1) for j in range(6)]
    for x in cube:
        got, valid, _ = clipped(ident, ((1, 2, 4, 8, 16, 32), 21), x, 1)
        check(valid and got == int(sum(v << i for i, v in enumerate(x)) >= 21),
              "all digits occupied with cap one")
    huge = 1 << 85
    # Opposite large terms cancel. The first bit decides.
    pair = [(1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 1, 1)]
    pair_bank = [(w, 3) for w in pair] + [ident[0]]
    near = ((huge, -huge, 1), 1)
    values = []
    for x in cube:
        got, valid, _ = clipped(pair_bank, near, x, 6)
        check(valid and got == x[0], "near-boundary weighted comparison")
        values.append(got)
    # Mixed moduli in both orders. Direct evaluation is independent of digit sums.
    counts = [0] * 4
    modular = [0] * 3
    truth = []
    for x, maj, features in zip(cube, majority, rows, strict=True):
        mo = [int((3 * x[i] + 3 * x[(i + 1) % 6]) % 6 == 0) for i in range(6)]
        left = tuple(mo[i] * mo[(i + 2) % 6] for i in range(6))
        right = tuple(int((sum((k + 1) * x[(k + i) % 6] * x[(k + i + 1) % 6]
                               for k in range(6))) % 6 == 0) for i in range(6))
        mod_thr = tuple(int((features[i] + 2*features[(i+1) % 6] + 3*features[(i+2) % 6]) % 6 == 0)
                        for i in range(6))
        for i, inputs in enumerate((left, right, mod_thr)):
            decision = top2 if i < 2 else ((1,)*6, 3)
            exact = int(dot(decision[0], inputs) >= decision[1])
            got, valid, _ = clipped(ident, decision, inputs, 6)
            check(valid and got == exact, "direct modular target")
            modular[i] += got
        bits = []
        for row in (x, left, right):
            exact = full(bank2, top2, row)
            got, valid, _ = clipped(bank2, top2, row, 36)
            check(valid and got == exact, "composite feature count")
            bits.append(got)
        flags = bits + [maj ^ bits[0]]
        for i, bit in enumerate(flags):
            counts[i] += bit
        truth.append((maj, *bits))
    check(all(0 < c < 64 for c in counts), "nonconstant test tables")
    print("truth tables /64  MAJ3=32  weighted,weighted over two modular banks,XOR =", counts)
    check(all(0 < c < 64 for c in modular), "nonconstant modular targets")
    print("direct /64  THR-AND-MOD6,THR-MOD6-AND,MAJ-MOD6-THR =", modular)
    return truth


def majority_errors():
    # A deliberately small residue window. The lower two layers have the
    # same tight 2-of-3 cut, with a 3-of-5 decision at the top.
    def chance(ones, arity):
        hits = 0
        for child in range(ones+1):
            # One-hot selection by the low two Lucas bits and the child.
            residue = ones % 2 + 2*(comb(ones, 2) % 2)
            for candidate in range(arity+1):
                if candidate % 4 == residue and abs(candidate-2*child) <= 1:
                    hits += comb(ones, child)*int(2*candidate > arity)
        return F(hits, 1 << ones)

    def compose(probabilities):
        distribution = [F(1)]
        for p in probabilities:
            nxt = [F(0)]*(len(distribution)+1)
            for i, mass in enumerate(distribution):
                nxt[i] += (1-p)*mass
                nxt[i+1] += p*mass
            distribution = nxt
        check(sum(distribution) == 1, "mask product measure")
        return sum(p*chance(i, len(probabilities)) for i, p in enumerate(distribution))

    errors = []
    ties = 0
    for x in words(6):
        # The bottom outputs are exact features. The middle and top use
        # independent masks. Enumerate the induced distribution exactly.
        features = [int(sum(x[(i+j) % 6] for j in range(3)) >= 2) for i in range(6)]
        counts = [sum(features[(i+j) % 6] for j in range(3)) for i in range(5)]
        middle = [int(c >= 2) for c in counts]
        top = int(sum(middle) >= 3)
        ties += 1 if sum(middle) in (2, 3) else 0
        probs = [chance(t, 3) for t in counts]
        err = abs(compose(probs) - top)
        bound = abs(chance(sum(middle), 5) - top) + sum(
            abs(m-p) for m, p in zip(middle, probs, strict=True))
        check(err <= bound, "true-gate union bound")
        errors.append(err)
    check(ties > 0 and 0 < sum(errors) < 64, "nontrivial MAJ error")
    print("MAJ3  near ties =", ties, " mean toy approximation error =", sum(errors)/64)


def amp(t, x):
    return sum(comb(2*t - 1, i) * x**i * (1-x)**(2*t-1-i)
               for i in range(t, 2*t))


def aggregation(truth):
    for t in range(1, 9):
        for x in range(-9, 16):
            check(amp(t, x) % (1 << t) == x % 2, "parity lift")
    # Integer lift and CRT for controlled, nonzero seed error.
    b, r = 2, 6
    t = b + r + 2
    mod = 1 << t
    powers = [0] * (2*t)
    for i in range(t, 2*t):
        for j in range(2*t-i):
            powers[i+j] += comb(2*t-1, i) * comb(2*t-1-i, j) * (-1)**j
    primes = (101, 103, 107, 109)
    modulus = prod(primes)
    totals = []
    for target in (lambda a, b, c, d: a ^ b, lambda a, b, c, d: a & (1-b) & c):
        exact = list(map(lambda row: target(*row), truth))
        rounded = []
        for z in range(16):
            acc = 0
            for y in range(1 << b):
                index = 16 * y + z
                for seed in range(1 << r):
                    parity = exact[index] ^ int(seed == index)
                    x = 2 * ((seed + index) % 7) + parity
                    acc += sum((c % mod)*pow(x, j, mod) % mod
                               for j, c in enumerate(powers))
            check(acc < modulus, "CRT range")
            lifted = sum((acc % p) * (modulus // p) * pow(modulus // p, -1, p)
                         for p in primes) % modulus
            check(lifted == acc, "CRT")
            count = lifted % mod
            check(abs(F(count, 1 << r) - sum(exact[z::16])) <= F(1, 16),
                  "seed error before rounding")
            rounded.append((count + (1 << (r-1))) >> r)
            check(rounded[-1] == sum(exact[z::16]), "per-column integer recovery")
        check(sum(rounded) == sum(exact), "aggregated #SAT")
        totals.append(sum(rounded))
    check(min(totals) > 0, "nonempty lifted conjunction")
    print("lift  200 signed residue checks  32 exact columns  XOR,triple =", totals)


def matrix_lift(truth):
    # Build the distributive expansion in the Boolean quotient ring. The tiny
    # test uses exact ANFs obtained from tables, with one controlled seed fault.
    t, modulus = 10, 1024
    total = [0]*16
    for y in range(4):
        for seed in range(64):
            bits = [int((row[0] ^ row[1]) != (seed == 16*y+z))
                    for z, row in enumerate(truth[16*y:16*y+16])]
            for i in (1, 2, 4, 8):
                for j in range(16):
                    if j & i:
                        bits[j] ^= bits[j ^ i]
            support = [i for i, bit in enumerate(bits) if bit]
            power = [1] + [0]*15
            for degree in range(1, 2*t):
                new_power = [0]*16
                for i, value in enumerate(power):
                    for j in support:
                        new_power[i | j] += value
                power = [c % modulus for c in new_power]
                if degree < t:
                    continue
                coeff = sum(comb(2*t-1, i) * comb(2*t-1-i, degree-i) *
                            (-1)**(degree-i) for i in range(t, degree+1))
                total = [(x + coeff*c) % modulus for x, c in zip(total, power, strict=True)]
    left = [[c*int((i >> 2) & u == (i >> 2)) for i, c in enumerate(total)]
            for u in range(4)]
    right = [[int((i & 3) & v == (i & 3)) for v in range(4)] for i in range(16)]
    check(any(c and i > 3 and i & 3 for i, c in enumerate(total)), "mixed terms present")
    for u, v in product(range(4), repeat=2):
        observed = dot(left[u], [row[v] for row in right]) % modulus
        z = 4*u + v
        expected = sum(row[0] ^ row[1] for row in truth[z::16])
        check(observed == 62*expected + 4, "expanded matrix product with seed faults")
        check((observed+32)//64 == expected, "recovered matrix count")
    print("matrix  4x16 by 16x4  all 16 conditional XOR counts recovered")


def masks():
    # One sparse-counter transition with independent masks. The child is exact.
    error = F(0)
    for s in range(13):
        residue = sum((comb(s, 1 << i) % 2) << i for i in range(3))
        check(residue == s % 8, "Lucas digits")
        failures = tail = 0
        for t in range(s+1):
            options = [a for a in range(13) if a % 8 == residue and abs(a-2*t) <= 3]
            check(len(options) <= 1, "residue uniqueness")
            predicted = options[0] if options and options[0] <= 7 else 8
            failures += comb(s, t) * int(predicted != min(s, 8))
            tail += comb(s, t) * int(abs(s-2*t) >= 4)
        check(F(failures, 1 << s) <= F(tail, 1 << s) <= F(s, 16), "mask tail")
        error = max(error, F(failures, 1 << s))
    check(0 < error < 1, "nonzero counter error")
    for s in range(1, 41):
        for r in (2, 4, 6, 8):
            moment = sum(comb(s, t)*(s-2*t)**r for t in range(s+1))
            check(moment <= (1 << s)*r**r*s**(r//2), "limited-independence moment")
    # A multilevel example with actual wraps and the report's conservative window.
    d, r, s = 1 << 20, 4, (1 << 20) - 37
    p = 1 << (16*r*isqrt(d) + 32*r*r).bit_length()
    chain = [s]
    while chain[-1] >= r:
        chain.append(chain[-1] // 2)
    decoded = chain[-1] % p
    for source in reversed(chain[:-1]):
        radius = 6*r*isqrt(d)
        start = max(0, 2*decoded - radius)
        decoded = start + (source-start) % p
        check(decoded == source and 2*radius < p, "multiscale wrap")
    check(s > p, "nontrivial wrap")
    print("thinning  worst toy error =", error, "  moment checks=160  wrapped levels =",
          sum(value >= p for value in chain))


def field_mul(x, y):
    value = 0
    while y:
        if y & 1:
            value ^= x
        x <<= 1
        if x & 4096:
            x ^= 0x1053
        y >>= 1
    return value


def hash_estimates(pairs):
    # Check the degree-12 binary modulus by trial division.
    for divisor in range(2, 128):
        rem = 0x1053
        while rem.bit_length() >= divisor.bit_length():
            rem ^= divisor << (rem.bit_length() - divisor.bit_length())
        check(rem, "reducible fingerprint modulus")
    accumulated = [0] * len(pairs)
    collision = False
    for a in range(4096):
        hashes = [0] * 16
        for i in range(1, 16):
            hashes[i] = field_mul(hashes[i >> 1], a) ^ (i & 1)

        def cmp(u, v):
            return int(hashes[u] == hashes[v]) + sum(
                ((u >> i) & 1) * (1 - ((v >> i) & 1))
                for i in range(4) if hashes[u >> (i+1)] == hashes[v >> (i+1)])
        for j, (u, v, w, z) in enumerate(pairs):
            a1, a2 = cmp(u, v), cmp(w, z)
            check(a1 >= int(u >= v) and a2 >= int(w >= z), "fingerprint undercount")
            collision |= a1 != int(u >= v) or a2 != int(w >= z)
            accumulated[j] += a1 + a2 - 2*a1*a2
    check(collision, "fingerprint collision exercised")
    return [F(value, 4096) for value in accumulated]


def anchoring():
    n, b, cap = 5, 2, 1
    cube = words(n)
    weights = (1, -1, 2, 1)
    ts = (1, 2)
    banks = {}
    for x in cube:
        a, c, d, e, f = x
        banks[x] = ((a, c, int(d+e+f >= 2), int(a+c+d >= 2)),
                    (d, e, f, int(a+c+e+f >= 2)))
    charge = F(0)
    for x in cube:
        for i in range(n):
            z = x[:i] + (1-x[i],) + x[i+1:]
            for left, right in zip(banks[x], banks[z], strict=True):
                charge += F(sum(a != t for a, t in zip(left, right, strict=True)), len(cube))
    candidates = []
    for axes in combinations(range(n), b):
        for pins in words(b):
            changes = bad = 0
            surviving = []
            for x in cube:
                z = list(x)
                for i, pin in zip(axes, pins, strict=True):
                    z[i] = pin
                pair = []
                flagged = False
                for now, before, t in zip(banks[x], banks[tuple(z)], ts, strict=True):
                    count = sum(a != c for a, c in zip(now, before, strict=True))
                    flagged |= count > 2*cap
                    changes += count
                    delta = tuple(a-c for a, c in zip(now, before, strict=True))
                    u, v = 6 + dot(weights, delta), 6 + t - dot(weights, before)
                    check(0 <= min(u, v) <= max(u, v) < 16, "comparison word width")
                    check((u >= v) == (dot(weights, now) >= t), "anchor shift")
                    pair.extend((u, v))
                if flagged:
                    bad += 1
                else:
                    surviving.append(tuple(pair))
            check(bad*cap <= changes, "overflow charge")
            candidates.append((bad, changes, surviving))
    mean = F(sum(r[1] for r in candidates), len(cube)*len(candidates))
    check(mean <= F(b, 2*n)*charge, "resampling path inequality")
    bad, _, pairs = min(candidates)
    check(max(r[0] for r in candidates) > bad, "nontrivial anchor choice")
    truth = sum((dot(weights, a) >= ts[0]) ^ (dot(weights, c) >= ts[1])
                for a, c in banks.values())
    estimates = hash_estimates(pairs)
    error = abs(sum(estimates) - truth) / len(cube)
    bound = F(bad, len(cube)) + F(4*5**2*4, 4096)
    check(error <= bound < 1, "prefix hash XOR bound")
    print("anchors =", len(candidates), " mean changes =", mean, " path bound =",
          F(b, 2*n)*charge, " XOR truth =", F(truth, len(cube)),
          " error =", error, " certificate =", bound)


def rounding_and_ranks():
    cube = words(6)
    for power in (4, 17, 91):
        gap = F(1, 1 << power)
        changed = ties = 0
        for x in cube:
            raw = sum(x) - 3 + gap * (2*x[0]-1)
            rounded = sum(x) - 3
            changed += (raw >= 0) != (rounded >= 0)
            ties += abs(raw) <= gap
            check((raw >= 0) == (rounded >= 0) or abs(raw) <= gap, "margin")
            # Even a whole bank of equal light coefficients can cancel.
            bank = x + tuple(1-v for v in x)
            check(sum(bank) == 6, "dependent light bank")
            check(sum(bank) - 6 - gap < 0 <= sum(bank) - 6, "bias rounding")
        check(changed == 10 and ties == 20, "near-boundary central layer")
    def rank(rows):
        pivots = {}
        for row in rows:
            vec = list(map(F, row))
            for i in range(len(vec)):
                if vec[i]:
                    if i not in pivots:
                        pivots[i] = [a / vec[i] for a in vec]
                        break
                    vec = [a - vec[i]*c for a, c in zip(vec, pivots[i], strict=True)]
        return len(pivots)
    for size in (2, 4, 8, 16):
        check(rank([[int(i >= j) for j in range(size)] for i in range(size)]) == size,
              "triangular rank")
        check(rank([[int(3*(i & j).bit_count() % 6 == 0) for j in range(size)]
                    for i in range(size)]) == size, "mixed MOD6 rank")
    print("rounding  3 tie scales  10/64 changed  20/64 in strip  bias error=1  ranks=2,4,8,16")


def degree_test():
    m = 5
    majority = sum(1 << i for i in range(1 << m) if i.bit_count() >= 3)
    distances = []
    for d in range(3):
        generators = [sum(1 << i for i in range(1 << m) if i & term == term)
                      for term in range(1 << m) if term.bit_count() <= d]
        current = 0
        best = (current ^ majority).bit_count()
        for code in range(1, 1 << len(generators)):
            current ^= generators[(code & -code).bit_length()-1]
            best = min(best, (current ^ majority).bit_count())
        lower = sum(comb(m, j) for j in range(m//2-d+1))
        check(best >= lower, "degree annihilator")
        distances.append(best)
    print("F2 degree  65602 polynomials  minimum MAJ5 errors /32 =", distances)


def transfer_and_bounds():
    # Three real names, some repeated. The last slot of each clause is duplicated.
    names = ((0, 1, 0, 0), (2, 1, 2, 2), (0, 1, 2, 2), (2, 0, 1, 1))
    costs = [9, 0, 1, 2, 2, 1, 3, 1, 7, 0, 1, 0, 1, 3, 0, 0]
    errors = [0, 2, 0, 3, 1, 1, 2, 3, 1, 2, 0, 1, 1, 2, 1, 2]
    slots = sum(names, ())
    chosen = [min(errors[i] if costs[i] <= 4 else 8
                  for i, name in enumerate(slots) if name == j) for j in range(3)]
    check(sum(chosen[j] for j in slots) <= sum(errors) + 8*sum(c > 4 for c in costs),
          "discard and select by name")
    check(max(costs) > F(sum(costs), len(costs)), "projection is not worst-case stable")
    tests = 0
    for h in (100, 101, 500, 10000):
        for numerator in range(1, 100):
            eps = F(numerator, 100)
            a = eps / (100*h)
            check(1 - eps/2 + (h+7)*a < 1 - eps/3, "term exponent")
            check(0 < a/2 < a < eps/2, "enumeration, masks and saving")
            check(F(5, 2) - eps + F(1, 2) == 3-eps, "influence exponent")
            check(2 - eps < 2 - eps/2 and 3 - eps < 3 - eps/2, "pin slack")
            for c in (1, 2, 7, 41):
                beta = eps/(8*c)
                s = 2*beta
                check(s/2 + (h+7)*s/(100*h) < s < F(1, 4*c), "ACC exponent")
                check(s/(200*h) < s/4 and beta/2 < s/2, "ACC influence slack")
                tests += 1
    check(F(1, 10) < F(172, 1000), "rectangular exponent")
    for k in range(1, 257):
        for weight in range(1, k+1):
            d = 1 << (weight-1).bit_length()
            check(d <= 2*k and weight*2 > d and d*(2*k//d) <= 2*k, "bucket bill")
    print("transfer  cofactor selection passed  exponent tuples =", tests, " bucket cases=32896")


def main():
    truth = threshold_examples()
    majority_errors()
    aggregation(truth)
    matrix_lift(truth)
    masks()
    anchoring()
    rounding_and_ranks()
    degree_test()
    transfer_and_bounds()
    print("PASS seam49w")


if __name__ == "__main__":
    main()
