"""Exact finite replays for Seam 69F. No project dependencies."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def equal(actual, expected, where):
    if actual != expected:
        raise ArithmeticError((where, actual, expected))


def require(truth, where):
    if not truth:
        raise ArithmeticError(where)


def bit(x, j):
    return (x >> j) & 1


def parity(x):
    return x.bit_count() % 2


def price_rows(d, x):
    return ((2, -1, 1), (1, 0, 1-d), (2, 1, 2-d+x),
            (2, 1, 2+x), (6, 1, 5), (4, 0, 3),
            (-1, 0, 0), (0, -1, 0), (1, 0, 1), (0, 1, 1))


def residuals(rows, v, g):
    return tuple(a*v+b*g-c for a, b, c in rows)


def prices(w):
    # Include the zero-bin constraints even when checking a higher bin.
    ticks = set()
    for i in range(53):
        d = F(i, 156)
        v, g = (3-d)/4, (1-d)/2
        rows = price_rows(d, 0)
        feasible = set()
        for (a, b, c), (j, l, m) in combinations(rows, 2):
            det = a*l-b*j
            if det:
                point = F(c*l-b*m, det), F(a*m-c*j, det)
                if max(residuals(rows, *point)) <= 0:
                    feasible.add(point)
        equal(max(feasible), (v, g), "vertex")
        for step in range(3):
            x = step*g/2
            limits = price_rows(d, x)
            # Rebuild all affine forms from their values at an affine basis.
            for y, z in ((0, 0), (1, 0), (0, 1), (v, g)):
                direct = (y-(1+z-y), y+d-1, y+y+z+d-x-2, y+y+z-x-2,
                          2*(3*y-2)+z-1, 3*(y-1)+y, -y, -z, y-1, z-1)
                equal(residuals(limits, y, z), direct, "all affine forms")
            actual = residuals(limits, v, g)
            equal(actual, (0, (3*d-1)/4, -x, -d-x, -2*d, -d, -v, -g,
                           -(1+d)/4, -(1+d)/2), "all slacks")
            require(max(actual) <= 0, "feasibility")
            ticks.add((i, step))
            if (i, step) == (36, 1):
                w["summit"] = v, g
                w["prices"] = actual
    equal(ticks, set(product(range(53), range(3))), "bin keys")
    w["lp_count"] = len(ticks)


def extremal(w):
    # Two rows of two bits. Enumerate centered sign matrices, then synthesize.
    mask = (1 << 16)-1
    literals = {sum(bit(x, j) << x for x in range(16)) for j in range(4)}
    layers = {1: literals | {mask ^ u for u in literals}}
    for size in range(2, 5):
        layer = set()
        for a in range(1, size):
            for u, v in product(layers[a], layers[size-a]):
                layer.update((u & v, u | v))
        layers[size] = layer
    cells = set()
    for indexes in combinations(range(16), 8):
        f = sum(1 << j for j in indexes)
        if all(sum(bit(f, 4*i+j) for j in range(4)) == 2 and
               sum(bit(f, 4*j+i) for j in range(4)) == 2 for i in range(4)):
            cells.add(f)
    energies = Counter()
    for f in cells:
        numerator = sum(bit(f, x) ^ bit(f, x ^ (1 << i))
                        for x in range(16) for i in range(4))
        energies[numerator] += 1
        require(numerator >= 32, "influence")
        if numerator == 32:
            for x in range(16):
                equal((bit(f, x ^ 3), bit(f, x ^ 12)), (1-bit(f, x),)*2, "orbit")
    targets = {sum((bit(x, a) ^ bit(x, b) ^ c) << x for x in range(16))
               for a, b, c in product(range(2), range(2, 4), range(2))}
    equal(cells & set.union(*layers.values()), targets, "optimal functions")
    equal(cells & set.union(*(layers[i] for i in range(1, 4))), set(), "strict")
    w["pure"] = len(cells), len(targets), tuple(sorted(energies.items()))


def walsh(values):
    return tuple(sum(y*(-1)**parity(x & u) for x, y in enumerate(values))
                 for u in range(len(values)))


def orbits(w):
    vectors = range(8)
    seen = set()
    for u, v in product(vectors, repeat=2):
        shifts = (0, u, v, u ^ v)
        for mask in range(256):
            f = tuple(bit(mask, j) for j in vectors)
            av = [sum(f[j ^ h] for h in shifts) for j in vectors]
            expected = tuple(4*y if parity(i & u) == parity(i & v) == 0 else 0
                             for i, y in enumerate(walsh(f)))
            equal(walsh(av), expected, "translation multiplier")
            require(all(a >= y for a, y in zip(av, f, strict=True)), "majorant")
            seen.add((mask, u, v))
    equal(seen, set(product(range(256), vectors, vectors)), "translation keys")
    w["orbits"] = len(seen)
    # Every nonzero dual frequency killed exactly when the image is full.
    for d in (1, 2, 3):
        for shifts in product(vectors, repeat=d):
            span = {0}
            for h in shifts:
                span |= {x ^ h for x in span}
            kernel = {x for x in vectors if all(not parity(x & h) for h in shifts)}
            equal(len(span)*len(kernel), 8, "image times annihilator")
    # Product of three signs of ANDs has flat spectrum.
    coeff = walsh([(-1)**sum((x >> j & 3) == 3 for j in (0, 2, 4)) for x in range(64)])
    equal(set(map(abs, coeff)), {8}, "flat")
    w["flat"] = sum(y*y for i, y in enumerate(coeff)
                    if sum(bool(i >> j & 3) for j in (0, 2, 4)) > 1)


def dense(w):
    # Exact projection on row degree <= d under nonuniform product measures.
    count = 0
    for means in product((F(-1, 2), F(0), F(1, 3)), repeat=3):
        cube = tuple(product((-1, 1), repeat=3))
        law = {x: prod((1+a*y)/2 for a, y in zip(means, x, strict=True)) for x in cube}
        equal(sum(law.values()), 1, "law")
        for d in range(4):
            polynomial = {}
            for x in cube:
                polynomial[x] = sum(prod(x[j]-means[j] if bit(s, j) else means[j]
                                         for j in range(3))
                                    for s in range(8) if s.bit_count() <= d)
            for s in range(8):
                if s.bit_count() <= d:
                    equal(sum(law[x]*(prod(x)-polynomial[x]) *
                              prod(x[j] for j in range(3) if bit(s, j)) for x in cube),
                          0, "orthogonal projection")
            energy = sum(law[x]*polynomial[x]**2 for x in cube)
            masses = [prod(1-a*a if bit(s, j) else a*a for j, a in enumerate(means))
                      for s in range(8)]
            equal(energy, sum(masses[s] for s in range(8) if s.bit_count() <= d), "energy")
            require(energy <= 8*max(map(abs, means))**(2*(3-d)), "distance")
            if means == (F(-1, 2), F(0), F(1, 3)) and d == 2:
                w["energy"] = energy
            count += 1
    w["projections"] = count
    # Repeated blocks of two bits, independent biased coordinates.
    outputs = Counter()
    for x in range(64):
        z = sum(parity((x >> (2*i)) & 3) << i for i in range(3))
        outputs[z] += 2**x.bit_count()
    for z in range(8):
        equal(outputs[z], 4**z.bit_count()*5**(3-z.bit_count()), "syndrome masses")
    w["syndrome"] = tuple(outputs[z] for z in range(8))


def gate(table, a, b):
    return bit(table, 2*a+b)


def wires(w):
    # Root equality and all its subsets. A pair has code 2*left+right.
    possible = set()
    for table in range(16):
        for x, y in product(range(4), repeat=2):
            output = 2*gate(table, x//2, y//2)+gate(table, x%2, y%2)
            attainable = set()
            for left, right in product(range(16), repeat=2):
                image = {2*gate(table, a//2, b//2)+gate(table, a%2, b%2)
                         for a, b in product(range(4), repeat=2)
                         if bit(left, a) and bit(right, b)}
                for root in (0, 1, 8, 9):
                    events = (1-bit(left, x), 1-bit(right, y),
                              int(any(not bit(root, c) for c in image)))
                    attainable.add(sum(e << j for j, e in enumerate(events)))
            need = output in (1, 2)
            for envelope in range(8):
                covered = any((events & envelope) == events for events in attainable)
                equal(covered, bool(envelope) or not need, "envelope feasibility")
            possible.add((table, x, y))
    equal(possible, set(product(range(16), range(4), range(4))), "wire keys")
    w["relations"] = len(possible)*16**2*4
    # A tree of three two-input gates. Encode all six nonroot wires.
    cases = set()
    for table, x, masks in product(range(16), range(16), range(64)):
        inputs = [bit(x, j) ^ bit(masks, j) for j in range(4)]
        decoded = [z ^ bit(masks, j) for j, z in enumerate(inputs)]
        a = gate(table, *decoded[:2]) ^ bit(masks, 4)
        b = gate(15-table, *decoded[2:]) ^ bit(masks, 5)
        masked = (a ^ bit(masks, 4)) ^ (b ^ bit(masks, 5))
        original = gate(table, bit(x, 0), bit(x, 1)) ^ (1-gate(table, bit(x, 2), bit(x, 3)))
        equal(masked, original, "functional output")
        cases.add((table, x, masks))
    equal(cases, set(product(range(16), range(16), range(64))), "mask keys")
    w["masked"] = len(cases)
    # Two executions of the masked block-share selector itself.
    counts = Counter()
    for p, i, x in product(range(16), range(4), range(4)):
        def execution(payload):
            block = x // 2
            share = bit(payload, x ^ 1)
            other = parity(payload & (3 << (2*block)))
            ma, mb = parity(payload) ^ block, bit(payload, 2) ^ (x % 2)
            a, b = share ^ ma, other ^ mb
            answer = (a ^ ma) ^ (b ^ mb)
            equal(answer, bit(payload, x), "selector output")
            return (a, b), (ma, mb)
        (a, b), m = execution(p)
        (c, d), n = execution(p ^ (1 << i))
        changes = tuple(u ^ v for u, v in zip(m, n, strict=True))
        for u, v in product(range(2), repeat=2):
            equal((u ^ m[0]) ^ (v ^ m[1]),
                  (u ^ changes[0] ^ n[0]) ^ (v ^ changes[1] ^ n[1]), "root relation")
        events = a ^ c ^ changes[0], b ^ d ^ changes[1]
        equal(events, (int(i == x ^ 1), int(i//2 == x//2)), "share failures")
        counts[p, i] += sum(events)
    equal(counts, Counter({key: 3 for key in product(range(16), range(4))}), "all flips")
    w["flip"] = F(sum(counts.values()), 256)
    for name, values in (("variance", (0, 1, 2, 5)), ("fractional", (0, 2, 7))):
        mean = F(sum(values), len(values))
        l2 = sum((1-y/mean)**2 for y in values)/len(values)
        l1 = sum(abs(1-y/mean) for y in values)/len(values)
        equal(l2, F(len(values)*sum(y*y for y in values), sum(values)**2)-1, "variance")
        require(l2 != l1, "distinct moments")
        require(l2 >= F(values.count(0), len(values)), "miss")
        w[name] = l2, l1


def posterior(w):
    # Enumerate all nonempty balanced-table families on a four-word domain.
    balanced = tuple(j for j in range(16) if j.bit_count() == 2)
    tested = set()
    excess = Counter()
    for family, name in product(range(1, 64), range(4)):
        group = tuple(g for j, g in enumerate(balanced) if bit(family, j))
        for mode in range(2):
            samplers = (((0,), (1,), (2,), (3,)),)*2 if mode == 0 else (
                tuple((x, x ^ 1) for x in range(4)),)
            samples = tuple(product(*samplers))
            beta = F(0)
            paths = []
            for path in samples:
                remaining, likelihood, heavy = group, F(1), 0
                offset = 0
                for options, words in zip(samplers, path, strict=True):
                    a = len(words)
                    require(1 <= a <= 2 and len(set(words)) == a, "bundle size")
                    if not remaining:
                        break
                    choices = {ys: tuple(g for g in remaining if all(
                        bit(g, x) == bit(name, offset+j) for j, x in enumerate(ys)))
                               for ys in options}
                    factors = {ys: F(len(subset) << a, len(remaining))
                               for ys, subset in choices.items()}
                    tail = sum((y for y in factors.values() if y > F(5, 4)), F(0))
                    beta = max(beta, tail/len(options))
                    remaining = choices[words]
                    likelihood *= factors[words]
                    heavy += int(factors[words] > F(5, 4))
                    offset += a
                full = sum(path, ())
                hits = sum(all(bit(g, word) == bit(name, j) for j, word in enumerate(full))
                           for g in group)
                equal(likelihood, F(4*hits, len(group)), "posterior telescope")
                paths.append((likelihood, heavy))
                excess[mode, heavy] += 1
            for t in range(3):
                large = sum(y for y, j in paths if j > t)
                upper = sum(comb(len(samplers), j)*beta**j*F(5, 4)**(len(samplers)-j)
                            for j in range(t+1, len(samplers)+1))
                require(F(large, len(paths)) <= upper, "posterior tail")
                require(all(y <= (1 << ((1+mode)*t))*F(5, 4)**len(samplers)
                            for y, j in paths if j <= t), "posterior body")
            tested.add((family, name, mode))
    equal(tested, set(product(range(1, 64), range(4), range(2))), "posterior keys")
    w["posterior"] = len(tested), tuple(sorted(excess.items()))


def bundle_ok(rows, symbols, width, minimum):
    return (1 <= len(rows) <= width and len(symbols) >= minimum and
            len(set(symbols)) == len(symbols) and
            all(len(ys) == len(rows) and len(set(ys)) == len(rows) for ys in symbols)
            and all(len({ys[j] for ys in symbols}) == len(symbols) for j in range(len(rows))))


def slabs(w):
    controls = (((), ((), ()), 2, 2), ((0,), ((0,), (0,)), 2, 2),
                ((0, 1), ((0, 0), (1, 1)), 2, 2), ((0,), ((0,),), 2, 2),
                ((0, 1), ((0, 1), (0, 2)), 2, 2), ((0, 1), ((0, 1), (1, 0)), 1, 2),
                ((0, 1), ((0, 1), (1, 0)), 2, 2))
    w["controls"] = tuple(bundle_ok(*c) for c in controls)
    # k=4, two prefix bits, two groups of size two. A repeated prefix
    # makes the second row an unchecked singleton. Slab width = two.
    def label(x):
        return bit(x, 0) ^ (bit(x, 1) & bit(x, 2))
    pieces = {}
    for a, b in product(range(4), repeat=2):
        domain = tuple(range(4*a, 4*a+4))
        if a == b:
            pieces[a, b, None] = (((0,), tuple((x,) for x in domain)),
                                  ((1,), tuple((y,) for y in domain)))
        else:
            for u in range(4):
                shift = ((a ^ b) << 2) | u
                pieces[a, b, shift] = (((0, 1), tuple((x, x ^ shift) for x in domain)),)
    address = {}
    for key, sampler in pieces.items():
        equal(tuple(i for rows, _ in sampler for i in rows), (0, 1), "each row once")
        require(all(bundle_ok(rows, options, 2, 4) for rows, options in sampler), "spread")
        for y in product(*(options for _, options in sampler)):
            point = sum(y, ())
            require(point not in address, "disjoint cells")
            address[point] = key
    equal(set(address), set(product(range(16), repeat=2)), "partition")
    passed = Counter()
    names = Counter()
    for x, y, z, u in product(range(16), repeat=4):
        target = sum(label(a) << j for j, a in enumerate((x, y, z, u)))
        names[target] += 1
        active = [(j, l) for j, l in product(range(2), repeat=2)
                  if x in range(4*(x//4)+2*j, 4*(x//4)+2*j+2)
                  and z in range(4*(z//4)+2*l, 4*(z//4)+2*l+2)]
        equal(active, [(bit(x, 1), bit(z, 1))], "slab partition")
        equal(len(active), 1, "unique slab")
        for j, (a, b) in enumerate(((x, y), (z, u))):
            prefix, other, shift = address[a, b]
            check_b = shift is not None
            equal(check_b, a//4 != b//4, "collision policy")
            # Store two symbols for each row used on the current cell.
            local = tuple(4*prefix+2*active[0][j]+r for r in range(2))
            code = {t: (label(t), label(t ^ shift) if check_b else None) for t in local}
            equal(code[a], (bit(target, 2*j), label(b) if check_b else None), "stored labels")
            equal(other, b//4, "second prefix")
        unchecked = (2 if x//4 == y//4 else 0) | (8 if z//4 == u//4 else 0)
        for flip in (0, 2, 8, 10):
            if flip & unchecked == flip:
                passed[target ^ flip, active[0]] += 1
    equal(names, Counter({i: 4096 for i in range(16)}), "uniform names")
    equal(passed, Counter({(i, s): 1600 for i in range(16)
                           for s in product(range(2), repeat=2)}), "every slab and name")
    w["slab"] = len(pieces), F(sum(passed.values()), 16**5)


def chain(length, nu):
    result = [F(4)]
    for _ in range(1, length):
        result.append((7*result[-1]-20*nu)/13)
    return tuple(result)


def schedule_slacks(levels, nu):
    return tuple(7*(x-nu)-13*(y+nu)
                 for x, y in zip(levels, levels[1:]+(nu,), strict=True))


def schedule(w):
    thresholds = []
    for length in range(1, 13):
        nu = F(84*7**(length-1), 13**(length+1)-70*7**(length-1))
        prices = chain(length, nu)
        equal(schedule_slacks(prices, nu), (0,)*length, "every threshold row")
        require(all(a > b for a, b in zip(prices, prices[1:]+(nu,), strict=True)), "order")
        for offset in (-1, 1):
            v = nu*(1+F(offset, 256))
            gaps = schedule_slacks(chain(length, v), v)
            equal(gaps[:-1], (0,)*(length-1), "recursion")
            require(gaps[-1]*offset < 0, "threshold crossing")
        thresholds.append(nu)
    w["boundary"] = tuple(thresholds[3:6])
    levels = (F(4), F(2), F(15, 16), F(3, 8))
    nu = F(1, 13)
    gaps = schedule_slacks(levels, nu)
    require(all(a >= 0 for a in gaps), "dyadic feasibility")
    w["gaps"] = gaps
    # Exact base-two exponents. Avoid expanding N of bit length 2^40+1.
    k, ell, e = 2**40, 2**10, 160
    base = 2**20
    equal((ell**4, base**2, 1 << (k.bit_length()-1)), (k, k, k), "powers")
    rows = []
    for price in levels:
        shift = (price-levels[-1])*e
        equal(shift.denominator, 1, "dyadic integrality")
        h = base+int(shift)
        q = h+3*ell+40
        size = k-h-3*ell
        equal(q+size, k+40, "common live budget")
        require(base <= 2*h <= 4*base, "h range")
        # At b=2 and total failure 1/4 test both (12) and posterior tail.
        r = h//2
        require(5+q-2*(r-1) >= 0, "wire inequality")
        beta_log = 2-h-2*ell+30*40
        require(1+q+2*(40+beta_log) < -100, "two exceptional steps")
        rows.append((h, q, 5+q-2*(r-1)))
    w["layers"] = tuple(rows)
    w["ratios"] = tuple(q-y for (_, q, _), (_, y, _) in zip(rows[:-1], rows[1:], strict=True))


REFERENCE = {
    "summit": (F(9, 13), F(5, 13)),
    "prices": (0, F(-1, 13), F(-5, 26), F(-11, 26), F(-6, 13), F(-3, 13),
               F(-9, 13), F(-5, 13), F(-4, 13), F(-8, 13)),
    "lp_count": 159,
    "pure": (90, 8, ((32, 16), (40, 32), (48, 40), (64, 2))),
    "orbits": 16384,
    "flat": 3456,
    "energy": F(1, 3),
    "projections": 108,
    "syndrome": (125, 100, 100, 80, 100, 80, 80, 64),
    "relations": 262144,
    "masked": 16384,
    "flip": F(3, 4),
    "variance": (F(7, 8), F(3, 4)),
    "fractional": (F(26, 27), F(8, 9)),
    "posterior": (504, (((0, 0), 1824), ((0, 1), 1792), ((0, 2), 416),
                        ((1, 0), 576), ((1, 1), 432))),
    "controls": (False, False, False, False, False, False, True),
    "slab": (52, F(25, 256)),
    "boundary": (F(9604, 115761), F(67228, 1552913), F(470596, 20524009)),
    "gaps": (F(6, 13), F(57, 208), F(31, 208), F(9, 104)),
    "layers": ((1049156, 1052268, 3119), (1048836, 1051948, 3119),
               (1048666, 1051778, 3119), (1048576, 1051688, 3119)),
    "ratios": (320, 170, 90),
}


def witness():
    record = {}
    for fn in (prices, extremal, orbits, dense, wires, posterior, slabs, schedule):
        fn(record)
    return record


def data_checks():
    record = witness()
    tests = {key: (lambda obj, k=key: obj[k] == REFERENCE[k]) for key in REFERENCE}
    damages = {}
    for key, original in record.items():
        fields = original if isinstance(original, tuple) else (original,)
        for i, value in enumerate(fields):
            if isinstance(value, tuple):
                wrong = value[::-1]
            elif isinstance(value, bool):
                wrong = not value
            else:
                wrong = value+1
            altered = fields[:i]+(wrong,)+fields[i+1:]
            if not isinstance(original, tuple):
                altered = wrong
            equal(type(altered), type(original), "preserve witness type")
            if isinstance(original, tuple):
                equal(len(altered), len(original), "preserve witness length")
            damages[f"{key}-{i}"] = key, {**record, key: altered}
    return record, tests, damages


def main():
    record, tests, damages = data_checks()
    equal(record.keys(), REFERENCE.keys(), "obligations")
    for key, test in tests.items():
        require(test(record), key)
    for label, (key, damage) in damages.items():
        require(not tests[key](damage), label)
    print("69F exact replay")
    print("1  pure=90 optimum=8 LP=159 all rows")
    print("2  translation checks=16384 flat tail=3456/4096")
    print("3  biased projections=108 syndrome weights=125,100,100,80,100,80,80,64")
    print("4  relation cases=262144 masked outputs=16384 share cost=3/4")
    print("5  posterior trees=504 joint slab cost=25/256")
    print("6  STOP 68N.llayer713 -> 68F.llayerwire ratios in bits=320,170,90")
    print("named damages", len(damages))


if __name__ == "__main__":
    main()
