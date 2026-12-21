"""Finite rational checks for the six loops. No external data."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, prod
from collections import Counter


def require(ok, name):
    if not ok:
        raise RuntimeError(name)


def falling(x, k):
    return prod(x-i for i in range(k))


def weights(nodes):
    return tuple(prod(F(b, b-a) for b in nodes if a != b) for a in nodes)


def signed_test():
    m, s = 11, 2
    nodes = (1, 9, 25, 81)  # four times squared distance
    law = Counter()
    for a, w in zip(nodes, weights(nodes), strict=True):
        for i in range(m+1):
            if (2*i-m)**2 == a:
                law[i] += w/2
    moments = []
    for i in range(2*s+3):
        v = sum(w*falling(k, i) for k, w in law.items())/falling(m, i)
        require(v == F(falling(F(m, 2), i), falling(m, i)), "interpolation")
        moments.append(v)
    # Exact Schur elimination on the full degree-two square form.
    basis = [i for i in range(1 << m) if i.bit_count() <= s]
    gram = [[moments[(i | j).bit_count()] for j in basis] for i in basis]
    rank = 0
    for i, row in enumerate(gram):
        require(row[i] >= 0, "negative pivot")
        if row[i] == 0:
            require(not any(row[i:]), "zero pivot")
            continue
        rank += 1
        for j in range(i+1, len(gram)):
            f = gram[j][i]/row[i]
            for k in range(j, len(gram)):
                gram[k][j] = gram[j][k] = gram[j][k]-f*row[k]
    require(rank == 55, "slice rank")
    cost = lambda k: 1+64*(k-5)*(k-6)
    for p in (F(0), F(1, 100), F(1, 4), F(1, 2)):
        signed = 0
        for k, w in law.items():
            avg = sum(comb(k, a)*comb(m-k, b)*p**(a+b)*(1-p)**(m-a-b)*cost(k-a+b)
                      for a in range(k+1) for b in range(m-k+1))
            require(avg == cost(k)+64*p*(1-p)*(m-(2*k-m)**2), "flip kernel")
            signed += w*avg
        require(signed == -15+64*m*p*(1-p), "noise threshold")
    for z, t in ((1, 100), (2, 142), (9, 300)):
        y = (1, 9)+tuple((2*t*i+1)**2 for i in range(1, 25))
        w = weights(y)
        cost_mean = sum(l*(1+16*z*(x-1)) for l, x in zip(w, y))
        pos = sum(max(l, 0)*(1+16*z*(x-1)) for l, x in zip(w, y))
        require(cost_mean == 1-16*z and pos < 3, "robust slices")
        require(cost_mean/z + 2*pos < -8, "adversarial error")
    return rank


def hat(x, peak):
    return max(0, min(F(2*x, peak)-1, 2-F(x, peak)))


def clip(x):
    return max(0, x-1)


def spectral(pair, rot, fun):
    c, s = rot
    a, b = map(fun, pair)
    return (a*c*c+b*s*s, (a-b)*c*s, (a-b)*s*c, a*s*s+b*c*c)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def heat_edges():
    rotations = ((1, 0), (F(3, 5), F(4, 5)), (F(5, 13), -F(12, 13)))
    spectra = ((-2, 1), (1, 4), (F(3, 2), 7), (9, F(5, 2)), (3, -3))
    tests = []
    for pair, rot in product(spectra, rotations):
        raw = spectral(pair, rot, lambda a: a)
        q = spectral(pair, rot, clip)
        bands = [spectral(pair, rot, lambda a: clip(a)*hat(a, 2**j))
                 for j in range(5)]
        require(sum(dot(b, b) for b in bands)*2 >= dot(q, q), "partition energy")
        require(tuple(map(sum, zip(*bands))) == q, "spectral partition")
        tests.append((raw, q, bands))
    for (x, u, a), (y, v, b) in product(tests, repeat=2):
        dx, du = sub(x, y), sub(u, v)
        err = dot(u, u)-dot(v, v)-2*dot(v, dx)
        require(0 <= err <= dot(dx, dx), "trace remainder")
        require(dot(du, dx) >= dot(du, du), "Dirichlet")
        pieces = [sub(h, k) for h, k in zip(a, b)]
        require(sum(dot(d, d) for d in pieces) <= 36*dot(du, du), "hat edges")
    return len(tests)**2


def fourier():
    n, m, h = 7, 2, 3
    masks = range(1 << n)
    z = {0: 2, 1: -3, 6: 7, 9: -2, 48: 5, 96: -4}
    require(max(i.bit_count() for i in z) == m, "bandwidth")
    u = [(13*i+3) % 17-8 for i in masks]
    j = [max(0, 1-F(i.bit_count()//m, h)) for i in masks]
    ju = [x*y for x, y in zip(j, u)]
    w = lambda f: [sum(c*f[i ^ k] for k, c in z.items()) for i in masks]
    lhs = dot(ju, w(ju))-dot([x*y for x, y in zip(j, ju)], w(u))
    rhs = -sum(c*u[i]*u[i ^ k]*(j[i]-j[i ^ k])**2
               for i in masks for k, c in z.items())/2
    require(lhs == rhs and lhs != 0, "double commutator")
    char = lambda i, x: (-1)**((i & x).bit_count())
    norm = max(abs(sum(c*char(i, x) for i, c in z.items())) for x in masks)
    require(abs(lhs)*h*h <= norm*dot(u, u), "localization")
    for i in masks:
        require((1-j[i]**2)**2*m*h <= 4*i.bit_count(), "level inequality")
    for d in range(n+1):
        count = sum((i & ((1 << d)-1)).bit_count() > 1
                    for i in masks if i.bit_count() == m)
        require(count == comb(d, 2), "restriction tail")
    return lhs


def singular():
    # Coordinate model at the two poles. lambda = 1/16 for the bounds only.
    count = 0
    for a, b, c, w in product(range(-3, 4), repeat=4):
        r = a*a+b*b+c*c
        p = a**4*b*b+a*a*b**4+c**6-3*a*a*b*b*c*c
        value = 16*p+r**3+16*r*w**4
        require(0 <= p <= r**3, "sextic")
        require(r*(r+w*w)**2 <= 2*value <= 34*r*(r+w*w)**2, "comparability")
        require((value == 0) == (r == 0), "vanishing")
        count += value == 0
    # Scale packing with rational geometric majorants on both sides.
    for h in (3, 6, 9):
        d = {j: F(1, 2**abs(j)) for j in range(-10, 11)}
        packed = sum(sum(d[j] for j in d if j % h == r)**3 for r in range(h))
        err = packed-sum(x**3 for x in d.values())
        off = sum(d[i]*d[j]*d[k] for i, j, k in product(d, repeat=3)
                  if i % h == j % h == k % h and not i == j == k)
        tail = sum(x for i, x in d.items() if 2*abs(i) >= h)
        require(0 < err == off <= 3*tail*sum(d.values())**2, "packed scales")
    return count


def giant_test():
    edges = list(combinations(range(4), 2))+[(0, 4)]
    boundary = [(1 << a) | (1 << b) for a, b in edges]
    syndromes = {}
    for bits in range(128):
        out = 0
        for i, column in enumerate(boundary):
            if bits >> i & 1:
                out ^= column
        syndromes[bits] = out

    def giant(mask):
        sizes = []
        for start in range(5):
            comp = 1 << start
            for _ in range(4):
                for i, edge in enumerate(boundary):
                    if not mask >> i & 1 and comp & edge:
                        comp |= edge
            sizes.append(comp)
        return max(sizes, key=int.bit_count)

    def solutions(mask, toggle):
        return {x & mask for x, y in syndromes.items() if y == (1 ^ (1 << toggle))}

    require(all(giant(mask).bit_count() >= 3 for mask in range(128)
                if mask.bit_count() <= 4), "giant")
    cores = [0]+[1 << i for i in range(7)]
    valid = {m: solutions(m, (giant(m) & -giant(m)).bit_length()-1) for m in cores}
    require(valid[64] == {0}, "leaf defect")
    visits = 0
    for m, d in product(cores, repeat=2):
        union = giant(m | d)
        require(union & giant(m) == union, "nested giant")
        for v in range(5):
            if union >> v & 1:
                require(solutions(m, v) == valid[m], "moving defect")
                for core in valid[m]:
                    found = any(x & m == core and x & d in valid[d] and
                                y == (1 ^ (1 << v)) for x, y in syndromes.items())
                    require(found, "defect")
                    visits += 1
    return visits


# Small ordered scores with OR, AND and parity nodes and overlapping lists.
bank = (((0, 1), (2, 3), (1, 4)), ((3, 4), (0, 2), (1, 3)))
self_bits = {0, 3}


def digit(i, words, values):
    a, b = (values[k] for k in words)
    return (a | b, a & b, a ^ b)[i]


def options(i, words, known):
    fresh = [k for k in words if k not in known]
    out = {}
    for values in product((0, 1), repeat=len(fresh)):
        extension = dict(zip(fresh, values))
        out[digit(i, words, known | extension)] = extension
    return out


def simulate(live, actual, cuts):
    known = {k: actual[k] for k in actual if k not in live}
    frozen = known.copy()
    records, transcript, answers = [], [], []
    for tree, cut in zip(bank, cuts):
        batches = []
        for i, words in enumerate(tree):
            if cut % (8 >> i) == 0:
                break
            target = cut >> (2-i) & 1
            ways = options(i, words, known)
            if len(ways) > 1:
                force = ways[1-target]
                others = [k for k in force if k not in self_bits]
                frozen.update({k: force[k] for k in others})
                batches.append([(words.index(k), actual[k]) for k in others])
                for k in force:
                    answers.append(actual[k])
                    known[k] = actual[k]
            if digit(i, words, known | actual) != target:
                break
        records.append(batches)
        transcript.append(len(batches))
    return frozen, records, transcript, answers, known


def decode(frozen, records, cuts, frozen_sample):
    known, restored = frozen.copy(), set(frozen)
    for tree, batches, cut in zip(bank, records, cuts):
        pending = list(batches)
        for i, words in enumerate(tree):
            if not pending:
                break
            target = cut >> (2-i) & 1
            ways = options(i, words, known)
            if all(k in known or k in self_bits for k in words) and 1-target in ways:
                for pos, bit in pending.pop(0):
                    k = words[pos]
                    restored.remove(k)
                    known[k] = bit
                # The sample also stores original actual self answers.
                for k in words:
                    if k in self_bits:
                        known[k] = frozen_sample[k]
            else:
                require(set(ways) == {target}, "earlier forced step")
        require(not pending, "missed charge")
    return restored, known


def replay(initial, counts, answers):
    known = initial.copy()
    tape = iter(answers)
    for tree, count in zip(bank, counts):
        for i, words in enumerate(tree):
            if count == 0:
                break
            if len(options(i, words, known)) > 1:
                for k in words:
                    if k not in known:
                        known[k] = next(tape)
                count -= 1
        require(count == 0, "transcript length")
    require(next(tape, None) is None, "unused answers")
    return known


def bank_test():
    total = 0
    for mask in range(8):
        live = self_bits | {k for i, k in enumerate((1, 2, 4)) if mask >> i & 1}
        for bits in product((0, 1), repeat=5):
            actual = dict(enumerate(bits))
            frozen_sample = {k: actual[k] for k in self_bits}
            initial = {k: actual[k] for k in actual.keys()-live}
            for cuts in product((1, 2, 5, 7), repeat=2):
                frozen, record, counts, tape, known = simulate(live, actual, cuts)
                restored, cache = decode(frozen, record, cuts, frozen_sample)
                require(restored == set(initial) and cache == known, "bank injection")
                require(replay(initial, counts, tape) == known, "row-free replay")
                total += sum(counts)
    return total


def caps():
    rows = list(product(range(4), repeat=3))
    for order in (rows, rows[::-1], sorted(rows, key=sum)):
        used = Counter()
        selected = []
        for row in order:
            parts = list(enumerate(row))
            cores = [core for j in range(4) for core in combinations(parts, j)]
            full = [c for c in cores if used[c] == 2**(3-len(c))]
            if full:
                core = full[0]
                witnesses = [w for w in selected if all(w[i] == a for i, a in core)]
                require(len(witnesses) == 2**(3-len(core)), "saturation")
                for extra in cores:
                    if set(core).isdisjoint(extra):
                        hits = sum(all(w[i] == a for i, a in extra) for w in witnesses)
                        require(hits*2**len(extra) <= len(witnesses), "spread")
            else:
                used.update(cores)
                selected.append(row)
        require(len(selected) == 8, "empty cap")
        for j in range(4):
            full_count = sum(len(c) == j and t == 2**(3-j) for c, t in used.items())
            require(full_count <= comb(3, j)*2**j, "deletion count")
    # Exhaust the independent labels and colors on a small pool.
    laws = Counter()
    rows = list(product(range(2), repeat=2))
    for assignment in product(range(4), repeat=4):
        hits = sum(assignment[i] == j and assignment[j+2] == i for i, j in rows)
        laws[4*hits] += 1
    require(sum(k*v for k, v in laws.items()) == 256, "batch mean")
    second = F(sum(k*k*v for k, v in laws.items()), 256)
    require(second == F(17, 4), "batch second moment")
    return second


def collisions():
    mod = 4
    domain = [x for x in product((0, 1), repeat=4) if x[0] != x[1] or x[3]]
    energy = 0
    for weights_ in product(range(mod), repeat=4):
        bins = Counter(dot(weights_, x) % mod for x in domain)
        energy += sum((F(bins[i], len(domain))-F(1, mod))**2 for i in range(mod))
    require(energy/mod**4 == F(mod-1, mod*len(domain)), "composite modulus")
    # Faces for equality modulo 4 on a balanced four-bit grid.
    weights_ = (1, 2, 3, 2)
    values = [dot(weights_, x) for x in product((0, 1), repeat=4)]
    for b in values:
        faces = [{i for i, a in enumerate(values) if a-b == j*mod} for j in range(-4, 5)]
        union = {i for i, a in enumerate(values) if (a-b) % mod == 0}
        require(set.union(*faces) == union and sum(map(len, faces)) == len(union) == 4,
                "face decomposition")
    return energy


def data_checks():
    nodes = (1, 9, 25, 81)
    v = 4096
    k = 16*v
    w = weights(nodes)
    record = dict(law=w, slope=64*11, band=(F(1, 4), F(1, 4)),
                  taper=F(-1, 18), threshold=F(15, 176), normal=1,
                  keep=1023, width=6, tau=v//16, copies=5,
                  R=128*k*v**4, tape=[1, 0, 1], face=4)
    obligations = {
        "moments": lambda d: all(sum(a*b**j for a, b in zip(d["law"], nodes))
                                 == int(j == 0) for j in range(4)),
        "noise": lambda d: d["slope"] == sum(d["law"])*64*11,
        "clipping": lambda d: d["threshold"]*d["slope"] == 4*(64//4-1),
        "dyadic": lambda d: d["band"] == tuple(clip(F(3, 2))*hat(F(3, 2), a)
                                               for a in (1, 2)),
        "localization": lambda d: d["taper"] == -(1-F(2, 3))**2/2,
        "zero-set": lambda d: all((r**3+d["normal"]*r*w**4)*2 >= r*(r+w*w)**2
                                  for r, w in product(map(F, ("0","1/4","1/2","1")), repeat=2)),
        "bank": lambda d: 1+16*1024-d["width"]*4095 < 0,
        "deletion": lambda d: (d["copies"]+1)*v < (d["keep"]-7)*d["tau"],
        "sampling": lambda d: 64*k*v**4 <= d["R"] < v**6,
        "transcript": lambda d: replay({2: 1}, [2, 0], d["tape"]) ==
                                {2: 1, 0: 1, 1: 0, 3: 1},
        "lifts": lambda d: all(((x-y) % 4 == 0) ==
                               any(x-y == j*d["face"] for j in range(-2, 3))
                               for x, y in product(range(9), repeat=2))
    }
    changes = [
        ("swap weights", "moments", dict(law=w[::-1])),
        ("lose a bit", "noise", dict(slope=640)),
        ("double noise", "clipping", dict(threshold=F(15, 88))),
        ("missing hat", "dyadic", dict(band=(F(1, 2), 0))),
        ("first difference", "localization", dict(taper=F(-1, 3))),
        ("flat normal", "zero-set", dict(normal=0)),
        ("short bank", "bank", dict(width=4)),
        ("log cutoff", "deletion", dict(tau=v//192)),
        ("small address", "deletion", dict(keep=64)),
        ("many copies", "deletion", dict(copies=63)),
        ("weak spread", "sampling", dict(R=v**4)),
        ("wrong cached bit", "transcript", dict(tape=[0, 0, 1])),
        ("wrong modulus", "lifts", dict(face=3))
    ]
    return record, obligations, {key: (test, record | patch) for key, test, patch in changes}


def main():
    results = (signed_test(), heat_edges(), fourier(), singular(),
               giant_test(),
               bank_test(), caps(), collisions())
    require(results == (55, 225, 358, 7, 539, 7824, F(17, 4), 16), "finite results")
    witness, tests, edits = data_checks()
    for name, predicate in tests.items():
        require(predicate(witness), name)
    for name, (expected, damaged) in edits.items():
        rejected = next((k for k, test in tests.items() if not test(damaged)), None)
        require(rejected == expected, name)
    print("slice, spectral edges, localization, zeros, giant, charges, batch, collision")
    print(*results)
    print("named data controls", len(edits))


if __name__ == "__main__":
    main()
