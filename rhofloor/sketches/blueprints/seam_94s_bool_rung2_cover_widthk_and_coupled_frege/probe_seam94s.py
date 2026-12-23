"""Finite checks for the six proof-complexity loops. Standard library only."""

from collections import Counter
from copy import deepcopy
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb


def dot(row, x):
    return sum(a * b for a, b in zip(row, x, strict=True))


def rank(rows, p):
    basis = {}
    for row in rows:
        row = [v % p for v in row]
        for i, x in enumerate(row):
            if not x:
                continue
            if i not in basis:
                basis[i] = [v * pow(x, -1, p) % p for v in row]
                break
            row[:] = [(v - x * b) % p for v, b in zip(row, basis[i], strict=True)]
    return len(basis)


def pair_rows(t, length, offsets):
    n = t * (2 * length + 1)
    ans = []
    for i in range(t):
        for side in range(2):
            p = 2 + side
            row = [0] * n
            start = (2 * i + side) * length
            for j in range(start, start + length):
                row[j] = 1
            row[2 * length * t + i] = -1
            ans.append((p, row, offsets[side] % p))
    return ans


def check_alarms(w):
    # Two length-two pairs with different fields, two fresh bits.
    t, length = 2, 2
    rows = pair_rows(t, length, w["offsets"])
    memories = w["memories"]
    for p in (2, 3):
        old = [a for field, a, _ in rows if field == p]
        if rank(old + [memories[p]], p) != t + 1:
            return False
    values, hits, on_old = set(), set(), set()
    count = 0
    for x in product(range(2), repeat=10):
        reply = tuple(dot(memories[p], x) % p for p in (2, 3))
        values.add(reply)
        good = all(dot(a, x) % p == v for p, a, v in rows)
        true = any(sum(x[i:i+2]) % 2 and sum(x[i+2:i+4]) % 3 for i in (0, 4))
        if true:
            hits.add(reply)
        if good:
            count += 1
            on_old.add(reply)
            if true:
                return False
    return count > 0 and len(values) == 6 and on_old <= hits == values


# Pairs a,b encode a+b*z with z a primitive sixth root, z*z=z-1.
PHASE = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))


def energy(counts):
    a, b = (sum(c * v for c, v in zip(counts, axis, strict=True))
            for axis in zip(*PHASE, strict=True))
    return a*a + a*b + b*b


def joint_profile():
    # Two input pairs. Independently test pure binary and joint characters.
    profile = []
    for output in (0, 1):
        fiber = [x for x in product(range(2), repeat=4)
                 if dot(x[:2], x[2:]) % 2 == output]
        joint, binary = 0, 0
        for a in product(range(6), repeat=4):
            if not any(a):
                continue
            counts = [0] * 6
            for x in fiber:
                counts[dot(a, x) % 6] += 1
            strength = Fraction(energy(counts), len(fiber)**2)
            joint = max(strength, joint)
            if all(v % 3 == 0 for v in a):
                binary = max(binary, strength)
        profile.append((len(fiber), joint, binary))
    return profile


def test_sampler(w):
    profile = w["profile"]
    return (profile == joint_profile() and [x[0] for x in profile] == [10, 6]
            and all(u < 1 and b <= Fraction(1, 9) for _, u, b in profile))


def check_projection(w):
    # An independent product of three IP fibers conditioned on mixed old rows.
    old, test = w["projections"]
    fiber = [x for x in product(range(2), repeat=4) if dot(x[:2], x[2:]) % 2]
    if rank([old, test], 2) != 2:
        return False
    counts = Counter()
    for blocks in product(fiber, repeat=3):
        point = sum(blocks, ())
        counts[dot(old, point) % 6, dot(test, point) % 2] += 1
    masses = [counts[r, 0] + counts[r, 1] for r in range(6)]
    ratios = [Fraction(2 * counts[r, b], masses[r])
              for r in range(6) for b in (0, 1) if masses[r]]
    return len(ratios) == 12 and min(masses) == 28 and max(ratios) == Fraction(7, 6)


def digit_test(distance, p, power):
    v = 1
    for j in range(power):
        v = v * (1 - pow(comb(distance, p**j), p-1, p)) % p
    return 1 - v


def check_digits(w):
    s = 200
    primes = (2, 3)
    powers = w["powers"]
    counts = Counter()
    for d in range(s+1):
        answers = tuple(digit_test(d, p, a) for p, a in zip(primes, powers, strict=True))
        if any((v == 0) != (d % (p**a) == 0)
               for p, a, v in zip(primes, powers, answers, strict=True)):
            return False
        counts[answers] += comb(s, d)
    return counts[0, 0] == 1 and len(counts) == 4 and sum(counts.values()) == 2**s


def lift(y, s, p, a):
    # Boolean finite differences compute coefficients independently of digits.
    c = [int((x ^ y).bit_count() % (p**a) != 0) for x in range(1 << s)]
    for i in range(s):
        for x in range(1 << s):
            if x & (1 << i):
                c[x] = (c[x] - c[x ^ (1 << i)]) % p
    return c


def check_lift(w):
    s = 6
    for y in range(1 << s):
        polys = []
        for p, a in ((2, 2), (3, 1)):
            row = lift(y, s, p, a)
            if any(v and i.bit_count() >= p**a for i, v in enumerate(row)):
                return False
            polys.append((p, [(i, v) for i, v in enumerate(row) if v]))
        for x in range(1 << s):
            test = all(sum(v for i, v in terms if (x & i) == i) % p != w["excluded"][p]
                       for p, terms in polys)
            if test != (x == y):
                return False
    return True


def check_scores(w):
    # Three independent mixed pairs. Exact tower for all coordinate subsets.
    primes = (2, 3) * 3
    points = list(product(*(range(p) for p in primes)))
    def miss(x):
        return not any(x[i] and x[i+1] for i in (0, 2, 4))
    n = len(points)
    scores = []
    for mask in range(1 << len(primes)):
        def key(x):
            return tuple(v for i, v in enumerate(x) if mask & (1 << i))
        masses = Counter(map(key, points))
        missed = Counter(key(x) for x in points if miss(x))
        score = {k: Fraction(missed[k], m) for k, m in masses.items()}
        if mask == 0 and score[()] != w["initial_score"]:
            return False
        scores.append(score)
        for i, p in enumerate(primes):
            if not mask & (1 << i):
                continue
            parent = scores[mask ^ (1 << i)]
            j = (mask & ((1 << i)-1)).bit_count()
            for k, v in parent.items():
                children = [score[k[:j] + (z,) + k[j:]] for z in range(p)]
                if sum(children) != p * v or max(children) > p * v:
                    return False
    return n == 216 and len(scores[-1]) == n


def matchings(rows, cols):
    for k in range(min(rows, cols)+1):
        for left in combinations(range(rows), k):
            for right in permutations(range(cols), k):
                yield tuple(zip(left, right, strict=True))


def check_reservoir(w):
    square = w["matrix"]
    changes = w["changes"]
    # Each switch on a private square contributes 0 or the listed difference.
    sums = {0: ()}
    for i, v in enumerate(changes):
        for a, indices in list(sums.items()):
            sums.setdefault((a+v) % 6, indices + (i,))
    if len(sums) != 6:
        return False
    left = [row[0] for row in square]
    right = [x - left[0] for x in square[0]]
    value = sum(left) + sum(right)
    used = set()
    for mat in matchings(3, 3):
        actual = 0
        for i, j in mat:
            target = (left[i] + right[j] - square[i][j]) % 6
            used.add(target)
            actual += square[i][j] + sum(changes[k] for k in sums[target])
        vacancy = sum(v for i, v in enumerate(left) if all(i != a for a, _ in mat))
        vacancy += sum(v for j, v in enumerate(right) if all(j != b for _, b in mat))
        if (actual + vacancy - value) % 6:
            return False
    return len(used) >= 4


def check_design(w):
    # One expansion from isolated rows, joint surplus six. Include fixed pairs.
    for p in (2, 3):
        extra = 6 // p
        cols = 3
        rows = cols + 6
        colors = w["colors"][p]
        totals = Counter()
        mass = 0
        for color in product(range(colors), repeat=extra):
            chosen = {(i*(p+1)+c, i) for i, c in enumerate(color)}
            chosen.update((i+6, i) for i in range(extra, cols))
            if len({a for a, _ in chosen}) != cols:
                return False
            mass += 1
            totals.update(a for a, _ in chosen)
        if mass % p != 1 or any((mass - totals[a]) % p for a in range(rows)):
            return False
    return True


def check_rank(w):
    # In degree one each edge is identified by the singleton matching.
    # Remaining coordinates represent all nonempty partial products.
    m, v = 9, 3
    singletons = list(product(range(m), range(v)))
    A = [[1] + [int(i != a) - 1 for a, _ in singletons] for i in range(m)]
    A += [[1] + [int(j != b) - 1 for _, b in singletons] for j in range(v)]
    degrees = Counter()
    for mat in matchings(m, v):
        used = ({i for i, _ in mat}, {j for _, j in mat})
        heights = {}
        for i, j in mat:
            h = 1 + max((level for (a, b), level in heights.items()
                         if a < i and b < j), default=0)
            if any(sum(k not in side for k in range(x)) < h
                   for side, x in zip(used, (i, j), strict=True)):
                break
            heights[i, j] = h
        else:
            degrees[len(mat)] += 1
    unit = [1] + [0] * (m * v)
    return (degrees[0] + degrees[1] == w["dimension"]
            and all((rank(A + [unit], p) - rank(A, p), 1 + m*v - rank(A, p))
                    == (1, w["dimension"]) for p in (2, 3)))


def min_disagreement(p, h):
    # A field element in the four-element field is a binary polynomial mod z^2+z+1.
    base = 4 if p == 2 else 3
    cycle = (1, 2, 3) if p == 2 else (1, 2)
    points = [(tuple(i for i in range(h) if bits & (1 << i)),
               cycle[bits.bit_count() % len(cycle)]) for bits in range(1 << h)]
    best = 1 << h
    for c in product(range(base), repeat=h+1):
        errs = 0
        for active, target in points:
            x = c[h]
            for i in active:
                x = x ^ c[i] if p == 2 else (x + c[i]) % 3
            errs += x != target
        best = min(best, errs)
    return best


def check_distance(w):
    h = 5
    bound = sum(comb(h, i) for i in range(h+1) if 2*i < h-1)
    return (bound == 6 and all(w["distances"][p] == min_disagreement(p, h)
                               and w["distances"][p] >= bound for p in (2, 3)))


def data_checks():
    witness = {
        "offsets": (0, -1),
        "memories": {2: (1, 0, 1, 0, 0, 0, 0, 0, 0, 0),
                     3: (0, 0, 0, 0, 1, 0, 1, 0, 0, 0)},
        "profile": [(10, Fraction(19, 25), Fraction(1, 25)),
                    (6, Fraction(7, 9), Fraction(1, 9))],
        "projections": ((1, 1, 0, 1, 2, 1, 0, 1, 4, 1, 0, 1), (0, 1, 0, 0) * 3),
        "powers": (4, 3),
        "excluded": {2: 1, 3: 1},
        "initial_score": Fraction(8, 27),
        "matrix": ((1, 4, 2), (3, 5, 1), (0, 2, 5)),
        "changes": (1, 1, 1, 1, 1),
        "colors": {2: 3, 3: 4},
        "dimension": 17,
        "distances": {2: 12, 3: 12},
    }
    obligations = {
        "alarm": check_alarms,
        "bias": test_sampler,
        "projection": check_projection,
        "digits": check_digits,
        "trigger": check_lift,
        "tower": check_scores,
        "switch": check_reservoir,
        "vacancy": check_design,
        "rank": check_rank,
        "distance": check_distance,
    }
    mutations = {}
    for label, key, entry, value in [
        ("correlate", "alarm", "offsets", (0, 0)),
        ("erase_energy", "bias", "profile", [(10, 0, 0), (6, 0, 0)]),
        ("dependent", "projection", "projections", (witness["projections"][0],)*2),
        ("drop_digits", "digits", "powers", (2, 2)),
        ("invert_trigger", "trigger", "excluded", {2: 1, 3: 0}),
        ("overweight", "tower", "initial_score", Fraction(1, 3)),
        ("lose_switch", "switch", "changes", (1, 1, 1, 1, 0)),
        ("remove_color", "vacancy", "colors", {2: 2, 3: 4}),
        ("shift_dimension", "rank", "dimension", 18),
        ("perfect_fit", "distance", "distances", {2: 0, 3: 0}),
    ]:
        broken = deepcopy(witness)
        broken[entry] = value
        mutations[label] = (key, broken)
    return witness, obligations, mutations


def main():
    w, obligations, mutations = data_checks()
    for name, check in obligations.items():
        if check(w) is not True:
            raise ValueError(name)
    for label, (name, broken) in mutations.items():
        if obligations[name](broken) is not False:
            raise ValueError(label)
    print("finite checks", " ".join(obligations))
    print("fiber energies", w["profile"])
    print("paired initial mass", w["initial_score"], "degree-one dimension", w["dimension"])
    print("minimum character errors on 32 inputs", w["distances"])
    print("targeted controls", len(mutations))


if __name__ == "__main__":
    main()
