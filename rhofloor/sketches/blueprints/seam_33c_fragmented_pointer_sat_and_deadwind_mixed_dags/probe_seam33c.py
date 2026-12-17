if not __debug__: raise RuntimeError("checks require assertions")

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb
from random import Random


def bits(mask):
    return [i for i in range(mask.bit_length()) if mask >> i & 1]


def subsets(mask, size):
    for indices in combinations(bits(mask), size):
        yield sum(1 << i for i in indices)


def tree_stack():
    # Four leaves, three fragmented shares each. Addition at both levels.
    count = Counter()
    for x in range(1 << 12):
        words = [(x >> (3 * i) & 7).bit_count() & 1 for i in range(4)]
        stack = []
        visited = []
        for i in range(4):
            acc = 0
            for jar in range(3):
                address = jar * 4 + i
                visited.append(address)
                acc ^= x >> (3 * (address % 4) + address // 4) & 1
            stack.append(acc)
            if i & 1:
                stack.append((stack.pop() + stack.pop()) & 1)
        root = (stack[0] + stack[1]) & 1
        assert root == sum(words) % 2
        assert sorted(visited) == list(range(12))
        count[root] += 1
        for i in range(12):
            assert root != ((x ^ (1 << i)).bit_count() & 1)
    assert count[0] == count[1] == 2048
    print("fragmented tree", dict(count))


def moments():
    # Columns are the sets of distinct readers. Include a regular and a skew case.
    stats = Counter()
    for readers in ((3, 6, 12, 24, 17), (1, 2, 7, 8, 15, 31), (3, 3, 3, 12, 12, 16)):
        n = len(readers)
        k = (sum(v.bit_count() for v in readers) + n - 1) // n
        width = max(sum((v >> i) & 1 for v in readers) for i in range(5))
        for q, p in ((F(1, 4), F(1, 5)), (F(1, 4), F(1, 32)), (F(1, 3), F(1, 3))):
            def mean(z):
                return sum(z ** v.bit_count() for v in readers)
            totals = Counter()
            for colors in product(range(3), repeat=5):
                red, blue, neutral = [sum(1 << i for i, t in enumerate(colors) if t == c)
                                      for c in range(3)]
                prob = q ** red.bit_count() * p ** blue.bit_count() * (1-q-p) ** neutral.bit_count()
                r = sum(v & ~red == 0 for v in readers)
                b = sum(v & ~blue == 0 for v in readers)
                mix = sum(v & neutral == 0 and bool(v & red) and bool(v & blue) for v in readers)
                for key, value in (("r", r), ("b", b), ("r2", r*r), ("b2", b*b), ("mix", mix)):
                    totals[key] += prob * value
                stats["spill" if mix else "clean"] += 1
            for tag, z in (("r", q), ("b", p)):
                mu = mean(z)
                assert totals[tag] == mu
                var = totals[tag+"2"] - mu*mu
                weighted = sum(v.bit_count() * z ** v.bit_count() for v in readers)
                assert 0 < var <= width * weighted
                assert weighted <= k*mu and mu >= n*z**k
                stats["regular" if weighted == k*mu else "tilted"] += 1
            assert totals["mix"] == mean(q+p) - mean(q) - mean(p)
            assert mean(q+p) <= mean(q)*(1+p/q)**k
            stats["expensive" if totals["mix"] >= mean(q) else "cheap"] += 1
    assert all(stats[key] for key in ("spill", "clean", "regular", "tilted", "expensive", "cheap"))
    print("forest moments", dict(stats))


def replay():
    # Each epoch sweeps its own two bits, then chooses additional probes.
    # Its endpoint is computed from the answers, not from the read set.
    rng = Random(3303)
    n = 8
    full = (1 << n) - 1
    stats = Counter()
    for trial in range(10):
        rules = [(rng.randrange(n), rng.randrange(n), rng.randrange(n), rng.randrange(2))
                 for _ in range(4)]

        def path(x, i):
            a, b, c, flip = rules[i]
            s, t = (x >> (2*i)) & 1, (x >> (2*i+1)) & 1
            j = a if s ^ flip else b
            z = (x >> j) & 1
            h = c if t and z else 2*i
            w = (x >> h) & 1
            return (3 << (2*i)) | 1 << j | 1 << h, (s, t, j, z, h, w), (z ^ w if i < 2 else 0)

        traces = [[path(x, i) for i in range(4)] for x in range(1 << n)]
        wanted = tuple(t[2] for t in traces[trial*11])
        accepts = {x for x, row in enumerate(traces) if tuple(t[2] for t in row) == wanted}
        stats["rejected"] += (1 << n) - len(accepts)
        for colors in product(range(3), repeat=4):
            if 0 not in colors or 1 not in colors:
                continue
            cores = []
            groups = defaultdict(list)
            for x, row in enumerate(traces):
                touched = [0, 0, 0]
                for color, (read, _, _) in zip(colors, row):
                    touched[color] |= read
                red, blue, neutral = touched
                assert red | blue | neutral == full
                r, b, pool = full ^ (blue | neutral), full ^ (red | neutral), red & ~neutral
                cores.append((r, b, pool))
                # A non-product thinning of the good set, after fixing endpoints.
                if x in accepts and r.bit_count() >= 2 and b and (trial % 2 == 0 or x % 5):
                    groups[r.bit_count(), b.bit_count()].append(x)
            # Stems include all points, not just the chosen endpoint class.
            for x, (r, b, pool) in enumerate(cores):
                for i in bits(r):
                    other = cores[x ^ (1 << i)]
                    assert other[0] == r
                    stats["blue moves"] += other[1] != b
                for i in bits(b):
                    other = cores[x ^ (1 << i)]
                    assert other[1:] == (b, pool)
                    stats["red moves"] += other[0] != r
            for (rsize, bsize), good in groups.items():
                a = max(cores[x][2].bit_count() for x in good)
                m = min(2, rsize // 2)
                redclasses, blueclasses = defaultdict(list), defaultdict(list)
                inc = []
                for x in good:
                    r, v, pool = cores[x]
                    assert r & ~pool == 0
                    for u in subsets(r, m):
                        rk = (r, u, x & ~u, v)
                        bk = (v, u, x & ~v)
                        redclasses[rk].append(x)
                        blueclasses[bk].append(x)
                        inc.append((x, u, v, rk, bk))
                total = len(good) * comb(rsize, m)
                assert len(inc) == total
                # Count classes independently inside each stem, allowing all
                # samples from its envelope, including infeasible samples.
                red_stems = {(cores[x][0], x & ~cores[x][0]) for x in good}
                blue_stems = {(cores[x][1], x & ~cores[x][1], cores[x][2]) for x in good}
                red_sizes, blue_sizes = Counter(), Counter()
                for r, stem in red_stems:
                    points = [y for y in good if y & ~r == stem]
                    for u in subsets(r, m):
                        by_pattern = Counter((y & ~u, cores[y][1]) for y in points)
                        red_sizes.update(by_pattern.values())
                for v, stem, pool in blue_stems:
                    points = [z for z in good if z & ~v == stem]
                    for u in subsets(pool, m):
                        count = sum(u & ~cores[z][0] == 0 for z in points)
                        if count:
                            blue_sizes[count] += 1
                        else:
                            stats["infeasible samples"] += 1
                assert red_sizes == Counter(map(len, redclasses.values()))
                assert blue_sizes == Counter(map(len, blueclasses.values()))
                stats["enlarged envelope"] += a > rsize
                for x, u, v, rk, bk in inc:
                    ys, zs = redclasses[rk], blueclasses[bk]
                    assert set(ys) == {y for y in good if (x ^ y) & ~u == 0 and cores[y][1] == v}
                    assert set(zs) == {z for z in good if (x ^ z) & ~v == 0 and u & ~cores[z][0] == 0}
                    stats["thin" if min(F(len(ys), 1 << m), F(len(zs), 1 << bsize)) < F(2, 3)
                          else "thick"] += 1
                    if len(ys) > 1 and len(zs) > 1:
                        stats["two legs"] += 1
                        for y, z in product(ys, zs):
                            cross = x ^ y ^ z
                            assert cross in accepts
                            assert cores[cross] == (cores[z][0], v, cores[y][2])
                            for i, color in enumerate(colors):
                                assert traces[cross][i] == traces[(y, z, x)[color]][i]
                            stats["cross"] += 1
                            stats["outside group"] += cross not in good
                            stats["new full red"] += cores[z][0] != cores[x][0]
                    # Dropping the avoidance checks leaks spurious crosses.
                    if trial == 0:
                        loose_y = [x ^ mask for mask in range(1 << n)
                                   if not mask & ~u and (x ^ mask) in accepts]
                        loose_z = [x ^ mask for mask in range(1 << n)
                                   if not mask & ~v and (x ^ mask) in accepts]
                        stats["leak"] += sum((x ^ y ^ z) not in accepts for y, z in product(loose_y, loose_z))
    for name in ("rejected", "blue moves", "red moves", "thin", "thick", "two legs",
                 "outside group", "new full red", "leak", "enlarged envelope", "infeasible samples"):
        assert stats[name], (name, stats)
    print("adaptive replay", dict(stats))


def large_classes():
    # A symbolic incidence experiment. There are 192 red bits and eight blue
    # bits. Thinning G on the first 96 red bits and the eight blue bits gives
    # both very thin legs and very thick legs at the actual count thresholds.
    r, b, m = 192, 8, 96
    red, blue = 1 << m, 1 << b
    # All pairs with neither entry maximal, and the pair of maxima.
    good = (red-1)*(blue-1)+1
    rho = F(good, red*blue)
    cut_r = rho*red/(4*comb(r+b, b))
    cut_b = rho*blue/4
    assert 1 < cut_r < red-1 and 1 < cut_b < blue-1
    # For an m-sample overlapping the distinguished m-set in j places,
    # a nonmaximal blue entry leaves 2^m or (2^j-1)2^(m-j) red alternatives.
    # A maximal one forces the j bits. A maximal distinguished red entry
    # forces its blue partner. Count surviving incidences without listing x.
    by_kind = Counter()
    for j in range(m+1):
        multiplicity = comb(m, j)*comb(r-m, m-j)
        near = ((1 << j)-1)*(blue-1)
        classes = [(good-1-near, red, blue-1),
                   (near, ((1 << j)-1) << (m-j), blue-1),
                   (1, 1 << (m-j), 1)]
        for count, choices_r, choices_b in classes:
            by_kind[choices_r >= cut_r, choices_b >= cut_b] += multiplicity*count
    assert sum(by_kind.values()) == good*comb(r, m)
    assert by_kind[False, False] > 0 and by_kind[True, False] > 0
    assert 2*by_kind[True, True] >= good*comb(r, m)
    # All individual bits can vary while projection to word parity is frozen.
    for width in (2, 5, 8):
        word_leg = [i for i in range(1 << width) if i.bit_count() % 2 == 0]
        assert len(word_leg) == 1 << (width-1)
        assert all({w >> j & 1 for w in word_leg} == {0, 1} for j in range(width))
        assert {w.bit_count() % 2 for w in word_leg} == {0}
    print("sample thresholds", cut_r.numerator // cut_r.denominator, cut_b.numerator // cut_b.denominator,
          "outcome classes", len([v for v in by_kind.values() if v]))


def budgets():
    stats = Counter()
    # Power-of-two dimensions. d is the exponent gap after state and guesses.
    for k in (4, 8, 16, 32, 64):
        for exponent in (128, 512, 2048, 8192, 32768):
            d = exponent // 2
            D = 1 << exponent
            inv = k**(10*k)
            epochs = k**4 * inv
            b = D // (2*inv)
            overhead = epochs * ((1 << (exponent-d)) + exponent)
            stats["room" if b > k*overhead else "no room"] += 1
            old_epochs = k**(10*k*k)
            stats["gap"] += b > k*overhead and old_epochs > D
            stats["epoch overflow"] += epochs > D
    # Check exact combinatorial ratios, including unsafe choices of sample size.
    for r in range(8, 81, 4):
        for excess in range(1, r // 3 + 1):
            for m in (1, r//4, r//2, r):
                ratio = F(comb(r+excess, m), comb(r, m))
                estimate = (1+F(2*excess, r))**m
                if m <= r//2:
                    assert ratio <= estimate
                stats["ratio passes" if ratio <= estimate else "ratio fails"] += 1
    assert all(stats[t] for t in ("room", "no room", "gap", "epoch overflow", "ratio passes", "ratio fails"))
    print("budgets", dict(stats))


def batch():
    stats = Counter()
    cells = range(4)
    good_graph = None
    for first, second in product(permutations(cells), repeat=2):
        slots = [[order[2*b+i] for order in (first, second) for i in range(2)] for b in range(2)]
        neighbors = [{b for b in range(2) if i in slots[b]} for i in cells]
        adequate = True
        for size in (1, 2):
            for jobs in combinations(cells, size):
                matched = any(all(b in neighbors[i] for b, i in zip(assign, jobs))
                              for assign in permutations(range(2), size))
                hall = all(len(set().union(*(neighbors[j] for j in subset))) >= r
                           for r in range(1, size+1) for subset in combinations(jobs, r))
                assert hall == matched
                adequate &= matched
        stats["good" if adequate else "defect"] += 1
        if adequate:
            good_graph = slots
    assert stats["good"] == 480 and stats["defect"] == 96
    slots = good_graph

    def prefix(word):
        flags = [1]
        for j in (1, 0):
            flags = [b & int((word >> j & 1) == d) for b in flags for d in (0, 1)]
        return flags

    for word in cells:
        dictionary = prefix(word)
        for cellword, flag in product(cells, range(2)):
            named = dictionary[cellword]
            valid = ((not flag) or named) and ((not named) or flag)
            assert bool(valid) == (flag == (cellword == word))
            stats["valid CNF" if valid else "invalid CNF"] += 1
    # Reconstruct public names from high-slot indicators and low-slot tables.
    for row in slots:
        for idx in range(4):
            value = 0
            for bit in (0, 1):
                outputs = [(row[2*h] >> bit & 1) + 2*(row[2*h+1] >> bit & 1) for h in (0, 1)]
                got = any(h == (idx >> 1) and (outputs[h] >> (idx & 1)) & 1 for h in (0, 1))
                value |= int(got) << bit
            assert value == row[idx]
            stats["wrong order"] += value != row[idx ^ 1]
    # Exhaust all choices of slot and guessed bucket word, then compare the
    # resulting answer relation to direct access, even on duplicate requests.
    for words in product(cells, repeat=4):
        feasible = []
        for index, guess in product(product(cells, repeat=2), repeat=2):
            names = tuple(slots[b][index[b]] for b in (0, 1))
            if all(prefix(guess[b])[words[names[b]]] for b in (0, 1)):
                feasible.append(dict(zip(names, guess)))
            elif guess[0] != words[names[0]]:
                stats["false guess"] += 1
        for a, b in product(range(8), repeat=2):
            i, j = a//2, b//2
            allowed = {(rec[i] >> (a % 2) & 1, rec[j] >> (b % 2) & 1)
                       for rec in feasible if i in rec and j in rec}
            truth = (words[i] >> (a % 2) & 1, words[j] >> (b % 2) & 1)
            assert allowed == {truth}
            stats["repeat" if a == b else "same word" if i == j else "distinct"] += 1
    assert stats["wrong order"] and stats["false guess"] and stats["same word"]
    print("batched equality", dict(stats))


def challenges():
    stats = Counter()
    hits, sizes = Counter(), Counter()
    # H=8, ell=3, Q=1. Some words are forbidden at every fixed input.
    for x in range(256):
        image = set()
        for a, b in product(range(8), repeat=2):
            word = sum(((x >> (a ^ j)) & (x >> (b ^ j)) & 1) << j for j in range(8))
            image.add(word)
        sizes[len(image)] += 1
        hits.update(image)
        stats["present"] += len(image)
        stats["absent"] += 256-len(image)
    assert sizes == {1: 2, 3: 14, 5: 28, 9: 8, 10: 28, 21: 56, 26: 56, 33: 56, 36: 8}
    assert len(hits) == 256 and min(hits.values()) <= 64 < max(hits.values())
    # Addresses are XOR-shifted. A successful layout must cover all rows
    # and avoid collisions, neither of which may be inferred from the other.
    left = set(range(8))
    right = set(range(8, 16))
    for a, b, c, d in product(range(16), repeat=4):
        rows = [[u ^ i for u in (a, b, c, d)] for i in (0, 1)]
        good = all(any(row[j] in left and row[j+1] in right for j in (0, 2)) for row in rows)
        distinct = len(set(rows[0]+rows[1])) == 8
        stats[good, distinct] += 1
    assert all(stats[i, j] for i, j in product((False, True), repeat=2))
    print("challenges", dict(stats), "least and most hit", min(hits.values()), max(hits.values()))


def dense_leg():
    stats = Counter()
    for size in range(3, 9):
        for defect in range(size):
            source = [x << defect for x in range(1 << (size-defect))]
            remaining = (1 << size)-1
            dropped = 0
            while True:
                chosen = None
                for a in range(1, remaining.bit_count()+1):
                    for mask in subsets(remaining, a):
                        masses = Counter(x & mask for x in source)
                        pattern, count = max(masses.items(), key=lambda item: item[1])
                        # Raise the atom test to the eighth power.
                        if (count**8 << (7*a)) > len(source)**8:
                            chosen = (mask, pattern)
                            break
                    if chosen:
                        break
                if not chosen:
                    break
                mask, pattern = chosen
                dropped += mask.bit_count()
                remaining ^= mask
                source = [x for x in source if x & mask == pattern]
            assert dropped == defect and len(source) == 1 << remaining.bit_count()
            stats["pruned" if dropped else "unchanged"] += 1
    # Correlated uniform even-parity sources. Four disjoint crosses per row
    # and one local sign on each side. Row one reverses the cross orientation.
    source = [x for x in range(1024) if x.bit_count() % 2 == 0]
    for mask in range(1, 1024):
        peak = max(Counter(x & mask for x in source).values())
        assert (peak**8 << (7*mask.bit_count())) <= len(source)**8
    distribution = Counter()
    for x, y in product(source, repeat=2):
        bit0 = ((x & y & 15).bit_count() ^ (x >> 8 & x >> 9)) & 1
        bit1 = ((y & x & 240).bit_count() ^ (y >> 8 & y >> 9)) & 1
        distribution[bit0 + 2*bit1] += 1
    coeff = {0: len(source)**2}
    for choose in (1, 2, 3):
        mask = sum(15 << (4*i) for i in bits(choose))
        a = mask.bit_count()
        left, right = Counter(), Counter()
        for x in source:
            sign = -1 if x >> 8 == 3 else 1
            left[x & mask] += sign if choose & 1 else 1
            right[x & mask] += sign if choose & 2 else 1
        form = sum((1 if (x & y).bit_count() % 2 == 0 else -1)*u*v
                   for x, u in left.items() for y, v in right.items())
        actual = sum((-1 if (word & choose).bit_count() % 2 else 1)*c for word, c in distribution.items())
        assert form == actual
        assert form*form <= (1 << a)*sum(t*t for t in left.values())*sum(t*t for t in right.values())
        assert (form**8 << (3*a)) <= len(source)**16
        coeff[choose] = actual
    assert sum(abs(coeff[j]) for j in (1, 2, 3)) < coeff[0]
    for word in range(4):
        assert 4*distribution[word] == sum((-1 if (word & j).bit_count() % 2 else 1)*c
                                            for j, c in coeff.items())
        assert distribution[word] > 0
    # Tight marginal and immediately failing marginal for even parity.
    for n in (7, 8, 9):
        atom = F(1, 1 << (n-1))
        assert (atom**8 <= F(1, 1 << (7*n))) == (n >= 8)
        assert (atom**8 == F(1, 1 << (7*n))) == (n == 8)
    assert stats["pruned"] and stats["unchanged"] and len(set(distribution.values())) > 1
    print("pruning and Walsh", dict(stats), dict(distribution), coeff)


def differential():
    stats = Counter()
    for code in range(16):
        for x in range(4):
            for step in (1, 2, 3):
                final = (code >> x ^ code >> (x ^ step)) & 1
                changes = [((code >> x ^ code >> (x ^ (1 << i))) & 1) for i in bits(step)]
                if not final and all(changes):
                    stats["cancellation"] += 1
                    assert step == 3
                if final and not any(changes):
                    stats["joint only"] += 1
                    assert step == 3
                stats["live" if final else "dead"] += 1
    assert all(stats[t] for t in ("cancellation", "joint only", "live", "dead"))
    # All three-input functions. Feasible half-integral certificate weights
    # are sufficient for this experiment. No LP optimality assumption.
    n = 3
    for table in range(256):
        values = [(table >> x) & 1 for x in range(8)]
        total = F(0)
        for x in range(8):
            bad = [s for s in range(1, 8) if values[x] != values[x ^ s]]
            candidates = [weights for weights in product(range(3), repeat=3)
                          if all(sum(weights[i] for i in bits(s)) >= 2 for s in bad)]
            best = min(map(sum, candidates))
            total += F(best, 2)
            stats["fractional"] += best % 2
        unate = any(all(values[x ^ orient] <= values[(x | (1 << i)) ^ orient]
                        for x in range(8) for i in range(3)) for orient in range(8))
        stats["unate" if unate else "nonunate"] += 1
        for m in (1, 2):
            varying = sum(any(values[x] != values[x ^ s] for s in range(1, 8) if not s & ~mask)
                          for mask in subsets(7, m) for x in range(8))
            prob = F(varying, 8*comb(n, m))
            charge = prob*n/m
            assert charge <= total/8
            stats["tight" if charge == total/8 else "slack"] += 1
            if unate:
                assert prob <= F(m*comb(n-m, (n-m)//2), 1 << (n-m))
    # Direct chain identity and a failed endpoint test outside monotonicity.
    for n in (4, 6, 8):
        for m in range(1, n):
            for threshold in range(n+2):
                varying = sum(int(t < threshold <= t+m) for mask in subsets((1 << n)-1, m)
                              for x in range(1 << n) if not x & mask for t in [x.bit_count()])
                chains = sum(comb(n-m, j) for j in range(n-m+1) if j < threshold <= j+m)
                assert varying == chains*comb(n, m)
                assert chains <= m*comb(n-m, (n-m)//2)
                stats["constant interval" if not varying else "threshold"] += 1
            # Compare the actual parity fiber against the endpoint prediction.
            responses = [x.bit_count() % 2 for x in range(1 << m)]
            missed = responses[0] == responses[-1] and len(set(responses)) == 2
            assert missed == (m % 2 == 0)
            stats["endpoint misses"] += missed
    assert all(stats[key] for key in ("fractional", "unate", "nonunate", "tight", "slack",
                                     "threshold", "constant interval", "endpoint misses"))
    print("differential", dict(stats))


def make_column(values):
    return sum(x << i for i, x in enumerate(values))


def evaluate_table(code, columns, rows):
    return make_column((code >> sum((c >> t & 1) << j for j, c in enumerate(columns))) & 1
                       for t in range(rows))


def compression():
    rng = Random(3310)
    stats = Counter()
    n, m = 5, 3
    rows = 1 << m
    one = (1 << rows)-1

    def key(col):
        return min(col, one ^ col)

    for _ in range(12):
        oracle = {j: rng.getrandbits(1 << j) for j in range(2, 10)}
        # The first diamond cancels two signals. The second gate and the
        # wide stars have repeated arguments and signed occurrences.
        gates = [
            (6, [(0, 0), (0, 0)], 1),
            (6, [(0, 0), (1, 0)], 0),
            (None, [(6, 0), (6, 1), (3, 1), (2, 0), (5, 0), (5, 1), (6, 1), (5, 1), (5, 0)], 6),
            (None, [(0, 0), (1, 0), (2, 0)], 4),
        ]
        for index in range(n+len(gates), n+19):
            arity = rng.randrange(2, 10)
            pins = [(rng.randrange(index), rng.randrange(2)) for _ in range(arity)]
            ref = rng.choice([pins[0][0], rng.randrange(index)])
            gates.append((None if arity > 2 else rng.randrange(16), pins, ref))

        def actual(x):
            seq = [x >> i & 1 for i in range(n)]
            for code, pins, _ in gates:
                code = oracle[len(pins)] if code is None else code
                address = sum((seq[j] ^ neg) << i for i, (j, neg) in enumerate(pins))
                seq.append((code >> address) & 1)
            return seq

        truth = [actual(x) for x in range(1 << n)]
        for mask in subsets((1 << n)-1, m):
            for bg in range(1 << n):
                if mask & bg:
                    continue
                selected = [truth[x] for x in range(1 << n) if x & ~mask == bg]
                cols = list(map(make_column, zip(*selected)))
                store = [0] + cols[:n]

                def encode(col):
                    index = next(i for i, saved in enumerate(store) if key(saved) == key(col))
                    return (index, int(store[index] != col))

                def decode(rec):
                    i, neg = rec
                    return store[i] ^ (one if neg else 0)

                cost, count = 0, 0
                for g, (code, pins, ref) in enumerate(gates, start=n):
                    address = [cols[t] ^ (one if sign else 0) for t, sign in pins]
                    h = key(cols[ref])
                    exceptions = sum(key(c) not in (0, h) for c in address)
                    cost += exceptions
                    reps = sorted(set(map(key, address)) - {0})
                    assert len(reps) <= exceptions+1
                    target = cols[g]
                    if len(reps) <= 1:
                        stats["one signal"] += 1
                        assert key(target) in [0]+reps
                    elif key(target) in set(map(key, store)):
                        stats["reuse"] += 1
                    else:
                        assert exceptions > 0
                        count += 1
                        j = len(pins)
                        raw_code = oracle[j] if code is None else code
                        if (1 << len(reps)) <= j:
                            # A complete truth table on distinct signed classes.
                            table = 0
                            for pattern in range(1 << len(reps)):
                                env = {0: 0}
                                env.update({c: pattern >> j0 & 1 for j0, c in enumerate(reps)})
                                addr = sum((env[key(c)] ^ int(c != key(c))) << i for i, c in enumerate(address))
                                table |= (raw_code >> addr & 1) << pattern
                            names = [encode(c) for c in reps]
                            rebuilt = evaluate_table(table, [decode(name) for name in names], rows)
                            stats["short table"] += 1
                        else:
                            # Constant, common representative, or separate name.
                            common = encode(h) if h in reps else (0, 0)
                            tags = []
                            for c in address:
                                if key(c) == 0:
                                    tags.append(("const", int(bool(c))))
                                elif key(c) == h:
                                    tags.append(("copy", int(c != h)))
                                else:
                                    tags.append(("name", encode(c)))
                            assert sum(tag == "name" for tag, _ in tags) == exceptions
                            decoded = [one*val if tag == "const" else
                                       (decode(common) ^ (one*val)) if tag == "copy" else decode(val)
                                       for tag, val in tags]
                            assert decoded == address
                            rebuilt = evaluate_table(raw_code, decoded, rows)
                            stats["ordered call" if code is None else "binary"] += 1
                            if code is None and one in decoded:
                                wrong = evaluate_table(raw_code, [0 if c == one else c for c in decoded], rows)
                                stats["background damage" if wrong != target else "masked"] += 1
                        assert rebuilt == target
                        store.append(rebuilt)
                    assert decode(encode(target)) == target
                    stats["gates"] += 1
                assert count <= cost
                assert decode(encode(cols[-1])) == cols[-1]
    for keyname in ("one signal", "reuse", "short table", "ordered call", "binary", "background damage", "masked"):
        assert stats[keyname] > 0, stats
    print("junction records", dict(stats))


def splitter():
    # Split large fibers on a toy cube. The negative test adds a singleton
    # (both of its colors cannot be present) and checks conditional mass.
    n, size = 4, 16
    cells = set()
    for i, j in combinations(range(n), 2):
        for code in range(16):
            for bit in (0, 1):
                cell = frozenset(x for x in range(size)
                                 if (code >> ((x >> i & 1) + 2*(x >> j & 1))) & 1 == bit)
                if len(cell) >= 8:
                    cells.add(cell)

    def mass(assigned, family):
        total = F(0)
        for cell in family:
            seen = {assigned[x] for x in cell if x < len(assigned)}
            if len(seen) == 2:
                continue
            left = sum(x >= len(assigned) for x in cell)
            total += F(2-len(seen), 1 << left)
        return total

    initial = mass([], cells)
    assert 0 < initial < 1 < mass([], cells | {frozenset([0])})
    assigned = []
    strict = 0
    while len(assigned) < size:
        before = mass(assigned, cells)
        nxt = [mass(assigned + [b], cells) for b in (0, 1)]
        assert 2*before == sum(nxt)
        strict += nxt[0] != nxt[1]
        assigned.append(int(nxt[1] < nxt[0]))
    assert strict and all({assigned[x] for x in c} == {0, 1} for c in cells)
    assert mass(assigned, cells) == 0 and mass(assigned, cells | {frozenset([0])}) == 1
    print("splitter", len(cells), "cells, starting mass", initial, "strict steps", strict)


def schedules():
    stats = Counter()
    rng = Random(333300)
    for trial in range(41):
        n = rng.randrange(8, 32)
        consumers = [[i-1, rng.randrange(i)] for i in range(1, n)]+[[n-1]]
        if trial == 40:
            consumers = [[i-1] for i in range(1, n+1)]
        last = [max(i for i, row in enumerate(consumers, 1) if j in row) for j in range(n)]
        live = set()
        occupancy = []
        for v in range(n):
            live = {i for i in live if last[i] > v}
            live.add(v)
            assert set(consumers[v]) <= live
            occupancy.append(len(live))
        span = max(last[i]-i for i in range(n))
        assert max(occupancy) <= span and sum(occupancy) == sum(last[i]-i for i in range(n))
        total = sum(i-j for i, row in enumerate(consumers, 1) for j in row)
        assert (total == sum(occupancy)) == (trial == 40)
        stats["live below span" if max(occupancy) < span else "live equal span"] += 1
    # Adversarial prefix/suffix oracle forces all prefixes to have distinct rows.
    for width in range(1, 6):
        signatures = [tuple(int(x == y) for y in range(1 << width)) for x in range(1 << width)]
        assert len(set(signatures)) == 1 << width
        for x in range(1 << (width-1)):
            other = x + (1 << (width-1))
            assert signatures[x][other] != signatures[other][other]
            stats["indistinguishable after truncation"] += 1
    # Independent ways to obtain the root: explicit shared graph and
    # depth-first recomputation on its receiver tree.
    u = 12
    cycle = [(i, (i+1) % u) for i in range(u)]

    def minimum(edges):
        return min(sum(((mask >> i) ^ (mask >> j)) & 1 for i, j in edges)
                   for mask in range(1 << u) if u//4 <= mask.bit_count() <= 3*u//4)

    pi = [5, 8, 7, 10, 11, 1, 9, 4, 2, 0, 3, 6]
    edges = cycle + list(enumerate(pi))
    loose, costly = minimum(cycle), minimum(edges)
    assert loose == 2 < costly
    codes = [rng.choice((1, 2, 4, 6, 7, 8, 9, 11, 13, 14)) for _ in edges]
    for x in range(1 << u):
        parity = x.bit_count() & 1
        sites = [parity ^ (x >> i & 1) for i in range(u)]
        expected = sum(code >> (sites[i]+2*sites[j]) & 1 for code, (i, j) in zip(codes, edges)) & 1
        probes = Counter()
        p = 0
        for i in range(u):
            p ^= (x >> i) & 1
            probes["parity", i] += 1

        def evaluate(left, right):
            if right == left+1:
                i, j = edges[left]
                probes["site", i] += 1
                probes["site", j] += 1
                a, b = p ^ (x >> i & 1), p ^ (x >> j & 1)
                return codes[left] >> (a+2*b) & 1
            mid = (left+right)//2
            return evaluate(left, mid) ^ evaluate(mid, right)

        assert evaluate(0, len(edges)) == expected
        assert all(probes["site", i] == 4 and probes["parity", i] == 1 for i in range(u))
        stats["zero" if not expected else "one"] += 1
    assert stats["zero"] and stats["one"] and stats["live below span"] and stats["live equal span"]
    print("schedules", dict(stats), "minimum balanced costs", loose, costly)


if __name__ == "__main__":
    tree_stack()
    moments()
    replay()
    large_classes()
    budgets()
    batch()
    challenges()
    dense_leg()
    differential()
    compression()
    splitter()
    schedules()
