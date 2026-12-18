if not __debug__: raise RuntimeError("checks require assertions")

"""Seam 35C. Exact finite checks, with an independent small DPLL solver."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random

rng = Random(350350)


def positions(mask):
    return tuple(i for i in range(mask.bit_length()) if (mask >> i) & 1)


def choose(mask, number):
    for subset in combinations(positions(mask), number):
        yield sum(1 << i for i in subset)


def parity(mask):
    return mask.bit_count() & 1


def clog(n):
    assert n >= 1
    return (n - 1).bit_length()


def length(f, clauses):
    return f + 1 + 2 * clauses.bit_length() - 1 + 3 * clauses * (f + 1)


def dpll(clauses, order=(), units=()):
    # Each call uses signed literals. Remove tautologies and repeated literals.
    formula = []
    for cl in clauses:
        row = frozenset(cl)
        if not any(-x in row for x in row):
            formula.append(row)

    def search(rows, true):
        while True:
            if any(not row for row in rows):
                return None
            if not rows:
                return true
            new = {next(iter(row)) for row in rows if len(row) == 1}
            if not new:
                break
            false = {-x for x in new}
            if false & (true | new):
                return None
            true = true | new
            rows = [row - false for row in rows if not row & new]
        pick = next((v for v in order if v not in true and -v not in true),
                    min(min(rows, key=len), key=abs))
        for lit in (pick, -pick):
            ans = search(rows + [frozenset((lit,))], true)
            if ans is not None:
                return ans
        return None

    sol = search(formula + [frozenset((u,)) for u in units], set())
    if sol is None:
        return False
    assert all(u in sol for u in units) and all(-u not in sol for u in sol)
    # Complete unassigned variables with zero, then check the unmodified CNF.
    assert all(any((abs(v) in sol) == (v > 0) for v in row) for row in clauses)
    return True


class Formula:
    def __init__(self, reserved=0):
        self.n = reserved
        self.rows = []

    def wire(self):
        self.n += 1
        return self.n

    def add(self, *lits):
        assert 1 <= len(lits) <= 3 and all(0 < abs(v) <= self.n for v in lits)
        self.rows.append(lits + (lits[-1],) * (3 - len(lits)))

    def equal(self, a, b):
        self.add(-a, b)
        self.add(a, -b)

    def gate(self, a, b, truth, y=None):
        if y is None:
            y = self.wire()
        for i, j in product(range(2), repeat=2):
            val = (truth >> (2*i + j)) & 1
            self.add(-a if i else a, -b if j else b, y if val else -y)
        return y

    def mux(self, s, a, b):
        return self.gate(self.gate(-s, a, 8), self.gate(s, b, 8), 14)

    def fold(self, vals, truth):
        assert vals
        while len(vals) > 1:
            vals = [self.gate(a, b, truth) for a, b in zip(vals[::2], vals[1::2])] + (
                vals[-1:] if len(vals) & 1 else [])
        return vals[0]

    def encode(self, f=22, pad=13):
        assert self.n <= 1 << f
        c = len(self.rows)
        header = "1"*f + "0" + "0"*(c.bit_length()-1) + bin(c)[2:]
        body = "".join(str(int(v < 0)) + format(abs(v)-1, "0%db" % f)
                       for row in self.rows for v in row)
        assert len(header + body) == length(f, c)
        return header + body + "1"*pad


def decode(data):
    f = data.index("0")
    i = f+1
    z = data.index("1", i) - i
    c = int(data[i+z:i+2*z+1], 2)
    i += 2*z+1
    out = []
    for _ in range(c):
        row = []
        for _ in range(3):
            sign = 1 - 2*int(data[i])
            row.append(sign * (1+int(data[i+1:i+f+1], 2)))
            i += f+1
        out.append(tuple(row))
    assert i == length(f, c)
    return out, i


# Four two-bit words. Outputs are grouped as three vectors of length two.
COLUMNS = (0b001111, 0b111000, 0b100101, 0b010111)


def mix_formula(x):
    cnf = Formula(4)
    for i in range(4):
        cnf.add((i+1) if parity(i) else -(i+1))
    wires = []
    for i in range(4):
        v = cnf.wire()
        cnf.equal(v, 1 + ((x >> (2*i)) & 3))
        wires.append(v)
    outputs = [cnf.fold([w for w, c in zip(wires, COLUMNS) if (c >> j) & 1], 6)
               for j in range(6)]
    root = cnf.fold([cnf.fold(outputs[j::2], 8) for j in (0, 1)], 6)
    cnf.add(root)
    return cnf, root


def mix_value(x):
    val = 0
    for i, c in enumerate(COLUMNS):
        if parity((x >> (2*i)) & 3):
            val ^= c
    return parity(val & (val >> 2) & (val >> 4) & 3)


def missing_formula(x, y):
    # Two 2-bit words, two buckets, both slots present in both buckets.
    # One offset pair and three rows. The solver guesses the routing itself.
    cnf = Formula(8)
    words, slots = [], []
    for bucket in range(2):
        lo, hi, slot = cnf.wire(), cnf.wire(), cnf.wire()
        words.append((lo, hi))
        slots.append(slot)
        for j in range(4):
            cnf.gate(lo if j & 1 else -lo, hi if j & 2 else -hi, 8, 1+4*bucket+j)
        flags = [cnf.wire(), cnf.wire()]
        for i, flag in enumerate(flags):
            cnf.equal(flag, 1+4*bucket+((x >> (2*i)) & 3))
        cnf.add(cnf.mux(slot, *flags))
    offsets = [(cnf.wire(), cnf.wire()) for _ in range(2)]
    for j in range(3):
        pair = []
        for lo, hi in offsets:
            low = -lo if j & 1 else lo
            high = -hi if j & 2 else hi
            hits, values = [], []
            for slot, word in zip(slots, words):
                match = -cnf.gate(slot, high, 6)
                hits.append(match)
                values.append(cnf.gate(match, cnf.mux(low, *word), 8))
            cnf.add(*hits)
            pair.append(cnf.gate(*values, 14))
        root = cnf.gate(*pair, 8)
        cnf.add(root if (y >> j) & 1 else -root)
    return cnf, offsets, slots, words


def tiny_word(x, a, b):
    return sum((((x >> (a ^ j)) & (x >> (b ^ j))) & 1) << j for j in range(3))


def encoded_checks():
    for _ in range(150):
        rows = [tuple((1+rng.randrange(5)) * (1-2*rng.randrange(2)) for _ in range(3))
                for _ in range(26)]
        brute = any(all(any(((w >> (abs(v)-1)) & 1) == int(v > 0) for v in row)
                        for row in rows) for w in range(32))
        assert brute == dpll(rows)
    base = mix_formula(0)[0].encode()
    changed = set()
    for i in range(8):
        other = mix_formula(1 << i)[0].encode()
        diff = {j for j in range(len(base)) if base[j] != other[j]}
        assert len(diff) == 4 and not (diff & changed)
        changed |= diff
    plus = minus = 0
    for x in range(256):
        cnf, root = mix_formula(x)
        encoded = cnf.encode()
        rows, end = decode(encoded)
        assert end+13 == len(encoded) == len(base) and rows == cnf.rows
        assert dpll(rows) == bool(mix_value(x))
        assert dpll(rows[:-1], units=(-root,)) != bool(mix_value(x))
        plus += mix_value(x)
        minus += 1-mix_value(x)
    assert plus and minus
    sat = unsat = rejected = forced = 0
    for x in range(16):
        attainable = {tiny_word(x, a, b) for a in range(4) for b in range(4)}
        for y in range(8):
            cnf, off, slots, words = missing_formula(x, y)
            encoded = cnf.encode()
            rows, end = decode(encoded)
            assert rows == cnf.rows and end+13 == len(encoded)
            order = tuple(v for pair in off for v in pair) + tuple(slots)
            assert dpll(rows, order) == (y in attainable)
            sat += int(y in attainable)
            unsat += int(y not in attainable)
            if x in (0, 3, 6, 11):
                for a, b in product(range(4), repeat=2):
                    units = tuple(v if (val >> j) & 1 else -v
                                  for addr, val in zip(off, (a, b))
                                  for j, v in enumerate(addr))
                    ok = tiny_word(x, a, b) == y
                    assert dpll(rows, order, units) == ok
                    forced += 1
                    if ok:
                        bad = -words[0][0] if x & 1 else words[0][0]
                        assert not dpll(rows, order, units + (-slots[0], bad))
                        rejected += 1
    assert rejected and sat and unsat
    print("DPLL", len(base), plus, minus, len(encoded), sat, unsat, forced, rejected)


def large_ledgers():
    cases = 0
    for a in (131072, 196608, 262144):
        # lambda = 1/128, delta = gamma = 1/2. Powers are integers.
        n, l, d = 1 << a, a//128, 256
        u, p = 1 << l, 1 << (l.bit_length()-1)
        m, cols, loss = n >> (10*l), n >> (2*l), 1 << (l//2)
        dim = p*m
        b = 1 << ((clog(dim)+d-1)//d)
        assert (b//2)**d < dim <= b**d
        r = (16*b)**d
        assert u >= loss * (4**d)
        j = n >> (3*l+1)
        assert dim*loss + j*(l+3) < (loss-1)*j
        assert cols == j*2*u and n == cols*u*u
        gates = n+cols*u+d*r*b+dim
        clauses = 3*n + 4*gates + 3
        assert clauses <= 8*n and gates+2*n+3 < n*(1 << 20)
        budget = (1 << 20)*n*a
        raw = n*a
        assert length(a+20, clauses) <= budget
        assert budget == raw*(1 << 20) and (1 << 20)*4*n*(a+2) < raw*(1 << 23)
        assert length(a+20, raw) > 3*raw*a
        # Explicit joint discrepancy and endpoint budget including all levels.
        s = 1 << ((clog(budget)+1)//2)
        assert s*s >= budget
        h = (n >> (15*l))
        assert m > (p*loss+4*h)*4**p
        assert (1 << (5*l))*a**3*(s+a+50) < h
        assert s < h
        # Exact omission margin with d_max = floor(p*l/8).
        deg = p*l//8
        assert (p-1)**deg * (1 << (l//2)) >= p**deg
        minimum = raw//(3*p*(1 << (l//2)))
        assert minimum > 2*raw//u and 4*p*(1+deg*(raw//(u**4))) < minimum
        # Missing-word packing also includes the high/low name library.
        w = 1 << ((a//2).bit_length()-1)
        v = 1 << ((a//8).bit_length()-1)
        bucket = 1 << (a//2)
        q = 1 << (a//64)
        ell = a+clog(w)
        out = 4*ell*q
        req = 2*q*out
        assert req**8 <= n and 2*n*bucket*req**8 < bucket**8
        per = v*clog(v)+v*(1 << v) + 3*a*(8*bucket//v) + 24*bucket + 2*(1 << w)
        g = bucket*per + 64*req*bucket*(a+w+ell)
        c = 4*g + 16*n + out + 4*bucket + 4
        assert c < n*(1 << 16) and length(a+20, c) < budget
        assert g+bucket*((1 << w)+8*bucket+w+a)+2*q*ell+out+4 < n*(1 << 20)
        assert budget <= (1 << 22)*n*w
        # Two pointer fields per index, and one word per table entry.
        width = 1 << (a.bit_length()-1)
        assert 2*width > a and width <= a
        assert length(a+20, 4*12*n+9*n+4) < budget
        assert 2*n % (1 << width) == 0 and n % width == 0
        assert (1 << 21)*n*width >= budget
        assert 2*ell*q*2 == out and req*req*100 < n*w
        cases += 1
    print("two packing ledgers", cases)


def span(columns):
    values = {0}
    for c in columns:
        values |= {x ^ c for x in values}
    return values


def mixer_tests():
    # Repeated columns and two distinct private coordinates per word.
    cols = (1, 2, 3, 4, 5, 6, 7)*2
    tested = 0
    for sub in combinations(range(len(cols)), 7):
        assert len(span(cols[i] for i in sub)) == 8
        tested += 1
    bad = next(sub for sub in combinations(range(len(cols)), 6)
               if len(span(cols[i] for i in sub)) < 8)
    assert len(bad) == 6
    # Three 2-dimensional coordinate planes. Verify the basis lifting and
    # actual indicators on affine images, with kernels and shared words.
    checked = proper = 0
    for _ in range(480):
        a = [rng.randrange(1, 64) for _ in range(18)]
        raw = [v for v in a for _ in range(2)]
        rng.shuffle(raw)
        groups = [raw[12*i:12*i+12] for i in range(3)]
        spaces = [span(g) for g in groups]
        for i, s in enumerate(spaces):
            zero_else = {v for v in s if not v & ~(3 << (2*i))}
            assert 16*len(zero_else) >= len(s)
            proper += int(len(zero_else) < 4)
            # All lifts have equal multiplicity.
            if checked < 12:
                freq = Counter({0: 1})
                for c in groups[i]:
                    freq += Counter({x ^ c: mult for x, mult in freq.items()})
                assert set(freq) == s and len(set(freq.values())) == 1
            checked += 1
    assert proper
    # Exact Cauchy-Schwarz corner moment and all three-party one-bit
    # cylinders, including a non-cylinder control with excessive correlation
    # on the parity of several product columns.
    corners = 0
    for x, y in product(range(8), repeat=2):
        sign = 1
        for mask in range(8):
            v = (mask & x) | ((7 ^ mask) & y)
            sign *= -1 if v == 7 else 1
        assert sign == (-1 if x ^ y == 7 else 1)
        corners += sign
    assert F(corners, 64) == F(3, 4)
    peak = 0
    for preds in product(range(16), repeat=3):
        total = 0
        for x in range(8):
            if all((preds[i] >> ((x & ((1 << i)-1)) | ((x >> (i+1)) << i))) & 1
                   for i in range(3)):
                total += -1 if x == 7 else 1
        assert F(total, 8)**8 <= F(3, 4)
        peak = max(peak, abs(total))
    assert F(1, 2)**8 > F(3, 4)**24
    print("joint ranks, lifts and cylinders", tested, checked, proper, peak)


def multicolor():
    # Every bit label has <=2 readers. Splitting vertices permit arbitrary
    # local witnesses with distinct probe supports. Exhaust all paths.
    blocks = ((0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 8), (8, 0, 3))
    for choices in product(range(3), repeat=5):
        reads = [blocks[j][choices[j]] for j in range(5)]
        assert max(Counter(reads).values()) <= 2
    pools = (0b111, 0b111000, 0b111000000)
    supports = [sum(1 << i for i in b) for b in blocks]
    good = 0
    sums = [0]*3
    squares = [0]*3
    colorings = 3**5
    for colors in product(range(3), repeat=5):
        groups = list(pools)
        for s, c in zip(supports, colors):
            groups[c] &= ~s
        for i, g in enumerate(groups):
            sums[i] += g.bit_count()
            squares[i] += g.bit_count()**2
        if not all(groups):
            continue
        good += 1
        for x in range(512):
            for j, s in enumerate(supports):
                changed = groups[colors[j]]
                assert changed & s == 0
                y = x ^ changed
                # Guess any address in the support at this same endpoint.
                assert [i for i in blocks[j] if (x >> i) & 1] == [
                    i for i in blocks[j] if (y >> i) & 1]
    for i, pool in enumerate(pools):
        mean = sum(F(2, 3)**sum(j in b for b in blocks) for j in positions(pool))
        assert mean == F(sums[i], colorings)
        assert F(squares[i], colorings)-mean**2 <= (1+2*3)*mean
    assert 0 < good < colorings
    # Semantic control bit has been forgotten at the checkpoint.
    paths = [((0, 1 if not x else 2), (0, 2 if not x else 1)) for x in range(2)]
    assert all((a+b).count(1) == 1 for a, b in paths)
    assert (paths[0][0]+paths[1][1]).count(1) == 2
    print("many-color endpoint records", good, colorings, sums)


def obstruction():
    # Full finite version of the unseen-pattern counting step. For any
    # selected blocks with known seed strings, only uncovered bits can vary.
    d = 8
    blocks = ((0, 1), (2, 3), (4, 5), (6, 7), (0, 2), (1, 4), (3, 6), (5, 7))
    masks = [sum(1 << i for i in block) for block in blocks]
    seeds = [[x & s for s in masks] for x in range(256)]
    unseen = 0
    for earlier in ((0,), (0, 255), (5, 17, 133)):
        lists = [{seeds[x][i] for x in earlier} for i in range(len(masks))]
        cnt = Counter()
        for row in seeds:
            misses = sum((v not in known) << i for i, (v, known) in enumerate(zip(row, lists)))
            cnt[misses] += 1
        for misses, number in cnt.items():
            covered = 0
            cost = 1
            for i, m in enumerate(masks):
                if not (misses >> i) & 1:
                    covered |= m
                    cost *= len(lists[i])
            assert number <= cost*(1 << (d-covered.bit_count()))
            unseen += 1
    # Varying the avoided index is stronger than a single block coloring.
    tables = [{s: 1 << rng.randrange(8) for s in set(row[j] for row in seeds)}
              for j in range(8)]
    traces = [[masks[j] | tables[j][row[j]] for j in range(8)] for row in seeds]
    flexible = split = 0
    for a in choose(255, 2):
        for b in choose(255 ^ a, 2):
            for x in range(256):
                if x & a:
                    continue
                misses = [[int(bool(t & a) and bool(t & b)) for t in traces[x | z]]
                          for z in (0, a & -a, a ^ (a & -a), a)]
                flexible += sum(sum(row) == 0 for row in misses)
                split += sum(sum(row) == 1 for row in misses)
    assert flexible and split
    # Asymptotic barriers checked with integer upper bounds on logarithms.
    margin = 0
    for n in (32768, 65536, 131072):
        d = 1 << n
        b = 1 << (n//4)
        for k in (4096, 8192, 16384):
            z = clog(k)
            m0 = k*d//b
            num, den = d*(z**3)**k, k**k
            h = max(m0*n**3, (num+den-1)//den)
            j = (h+3)//4
            assert h < d//16 and j > m0*(3*n+2)
            # The bracket in the permutation union bound is below 1/2.
            assert 6*d*(2*z*z)**k < j*den
            assert 2*z*z < k and z*z >= 2
            # log of the seed-list and the fixed-sequence union bounds.
            assert (1+3*n)*m0*4+h < 4*h
            assert b*h >= 4*z*d*n and F(z*h, 8) > h+m0+1
            assert 4*d*d < d**3
            margin += 1
    assert margin
    print("seed lists, flexible avoids, one cut", unseen, flexible, split, margin)


PATTERNS = ("000*", "100*", "010*", "110*", "0*10", "1*1*", "0**1", "***0",
            "1*01", "**11")


def compatible(x, pattern):
    return all(c == "*" or ((x >> i) & 1) == int(c) for i, c in enumerate(pattern))


def witness_checks():
    covers = [sum(1 << x for x in range(16) if compatible(x, p)) for p in PATTERNS]
    assert all(sum((s >> x) & 1 for s in covers) == 2 for x in range(16))
    exact = 0
    for mask in range(1 << len(covers)):
        if all(sum((covers[j] >> x) & 1 for j in positions(mask)) == 1 for x in range(16)):
            exact += 1
    assert not exact
    # Hostile threshold with fixed red and blue endpoints. Every balanced x
    # has a unique compatible pair, but the red cones alone overlap.
    for b in range(2, 9):
        assert comb(2*b, b)*(2*b+1) >= 1 << (2*b)
        assert comb(2*b, b) * F(1, 1 << b) > 1
        if b > 5:
            continue
        domain = (1 << (2*b))-1
        volumes = Counter()
        for red in choose(domain, b):
            free = domain ^ red
            balanced = 0
            for size in range(b+1):
                for ext in choose(free, size):
                    x = red | ext
                    volumes[x] += 1
                    balanced += int(x.bit_count() == b)
            assert balanced == 1
        assert volumes[domain] == comb(2*b, b)
        assert sum(volumes.values()) == (1 << b)*comb(2*b, b)
        assert all(volumes[x] == 1 for x in choose(domain, b))
    print("fractional covers, disjoint subcovers, peak", len(covers), exact, volumes[domain])


def replay_formula(x):
    # Ordinary signs fix the nine inputs. UNSAT is the relation checked
    # by the nondeterministic paths in replay_tests.
    f = Formula(9)
    for i in range(9):
        f.add(i+1 if (x >> i) & 1 else -(i+1))
    selected = f.mux(1, 5, 6)
    red = -f.gate(2, selected, 6)
    blue = f.gate(f.gate(5, 6, 14), f.fold([7, 8, 9], 14), 8)
    f.add(-f.gate(red, blue, 8))
    return f


def replay_tests():
    # Local paths fix only the bits actually read. All meet the same pair
    # of checkpoints. Blue makes two free address guesses, paid nowhere.
    def red_paths(x):
        addr = 4 + (x & 1)
        if (x >> addr ^ x >> 1) & 1:
            return []
        out = []
        for j, p in enumerate(PATTERNS):
            if compatible(x, p):
                mask = 3 | (1 << addr)
                for i, c in enumerate(p):
                    if c != "*":
                        mask |= 1 << i
                out.append((j, mask, x & mask))
        return out

    def blue_paths(x):
        return [(i, j) for i in (4, 5) for j in (6, 7, 8) if (x >> i & x >> j) & 1]

    red = [red_paths(x) for x in range(512)]
    blue = [blue_paths(x) for x in range(512)]
    accepted = set()
    for x in range(512):
        formula = replay_formula(x)
        rows, _ = decode(formula.encode())
        if not dpll(rows):
            accepted.add(x)
        assert (x in accepted) == bool(red[x] and blue[x])
    assert 0 < len(accepted) < 512
    assert all(len(red[x]) == 2 for x in accepted)
    # One record. Use the weighted red tuple, an arbitrary deterministic
    # choice among successful blue witnesses, and all safe U samples.
    red_classes, blue_classes = defaultdict(set), defaultdict(set)
    incidence = []
    for x in accepted:
        pair = blue[x][(x >> 2) % len(blue[x])]
        blue_mask = sum(1 << i for i in pair)
        for path in red[x]:
            _, rm, _ = path
            priority = (4, 5, 6, 7, 8, 0, 1, 2, 3)
            free = [i for i in priority if not (rm >> i) & 1]
            v = sum(1 << i for i in free[:3])
            allow = 511 ^ (v | blue_mask)
            denom = comb(allow.bit_count(), 2)
            assert denom >= comb(4, 2)
            for u in choose(allow, 2):
                a = (u, v, x & ~u)
                b = (u, path, x & ~v)
                red_classes[a].add((x, path))
                blue_classes[b].add((x, pair))
                incidence.append((a, b, F(1, 2*512*denom)))
    assert sum(q for _, _, q in incidence) == F(len(accepted), 512)
    tuples = {t for row in red for t in row}
    assert sum(F(1, 2)*(1 << (9-rm.bit_count())) for _, rm, _ in tuples) <= 512
    varying = changed = crossed = 0
    for a, b, _ in incidence:
        u, v, _ = a
        assert not u & v
        for y, yp in red_classes[a]:
            for z, zp in blue_classes[b]:
                cross = (y & ~v) | (z & v)
                assert cross == ((z & ~u) | (y & u))
                assert yp in red[cross] and zp in blue[cross] and cross in accepted
                crossed += 1
                varying += int(cross != y and cross != z)
                changed += int(yp != b[1] and zp not in blue[y])
    unsafe = 0
    for x in accepted:
        for i in (4, 5, 6, 7, 8):
            y = x ^ (1 << i)
            if y not in accepted and any(not (mask >> i) & 1 for _, mask, _ in red[x]):
                unsafe += 1
    assert varying and changed and unsafe
    print("replay", len(accepted), len(incidence), crossed, varying, changed, unsafe)


def thin_checks():
    # A fixed red path per complementary assignment, all blue V paths
    # accepted. Select the pair of all zeros and every pair of nonzeros.
    # Both very thin legs occur with mass exactly 2^(-d).
    informative = negative = 0
    for d, b, m in ((512, 16, 110), (512, 20, 145), (1024, 32, 255), (2048, 40, 380)):
        b0 = comb(d-b-1, m)
        ratio = F(comb(d, m), b0)
        # Rounded costs plus two bits of slack. Over-count one blue read.
        dr = (comb(d, b)*comb(d, m)//b0).bit_length()+2
        db = (comb(d, m)//b0).bit_length()+2
        red = ratio*comb(d, b)*F(1, 1 << dr)
        blue = ratio*F(1, 1 << db)
        assert 0 < dr < m and 0 < db < b
        assert 1 < 1 << (m-dr) <= (1 << m)-1
        assert 1 < 1 << (b-db) <= (1 << b)-1
        spike = F(1, 1 << d)
        mass = F(1+((1 << (d-b))-1)*((1 << b)-1), 1 << d)
        assert spike < red < F(1, 4) and spike < blue < F(1, 4)
        assert red + blue < mass and mass-spike > F(1, 2)
        # Setting m=b would make the red guarantee vacuous.
        assert comb(d, b) > 1 << b
        informative += 1
        # Replacing the blue ratio by the price of revealing V also fails.
        assert ratio*comb(d, b) > (1 << b)
        negative += 1
    # Check the asymptotic ledger by upper bounds on the binary log costs.
    # beta=8/a^2 and b*=floor(D p^k/2). No gigantic binomials needed.
    passed = failed = 0
    for a in (4096, 8192, 16384, 32768):
        d = 1 << a
        for k in (4, 8, 16, 32, 64, 128, 256, 512):
            den = k*clog(k)**4*a*a
            e = k**4*den**k
            b = d//(2*den**k)
            m = b*a*clog(a)
            if not b or e > d or m*4 > d:
                failed += 1
                continue
            width_bits = 1 << (a//2)
            record = e*(width_bits + 2*a)
            loss = 1 << (a//3)
            # Each factor <= 1/(1-x), x <= 2*(8/a^2+(b+1)/D).
            num = 2*(8*d+(b+1)*a*a)
            div = d*a*a
            assert 2*num <= div
            l1 = (4*m*num+div-1)//div
            red_cost = record+b*(clog((d+b-1)//b)+2)+l1+a
            blue_cost = record+loss+l1+a
            if 8*red_cost < m and 8*blue_cost < b:
                assert 4*k*k*den**k*2 <= e
                assert ((k-2)*d+e-1)//e * e <= k*d
                assert 8*l1 < b and 8*record < b
                passed += 1
            else:
                failed += 1
    assert passed and failed
    print("strict thinning, controls, large fits and misses", informative, negative, passed, failed)


def color_moment():
    # Regular readers only. The last bit has no regular reader.
    blocks = (0b0000111, 0b0011100, 0b0110001, 0b0101010)
    d = 7
    k = 2
    p = F(1, 7)
    first = second = total = 0
    for mask in range(1 << len(blocks)):
        red = 0
        prob = F(1)
        for i, block in enumerate(blocks):
            if (mask >> i) & 1:
                prob *= p
            else:
                prob *= 1-p
                red |= block
        size = d-red.bit_count()
        first += prob*size
        second += prob*size*size
        total += prob
    counts = [sum((m >> i) & 1 for m in blocks) for i in range(d)]
    assert total == 1 and min(counts) == 0
    assert first == sum(p**j for j in counts) >= d*p**k
    derivative = sum(j*p**j for j in counts)
    assert 0 < second-first*first <= 3*derivative <= 3*k*first
    print("omissions mean and variance", first, second-first*first)


def fourier():
    # Seven free bits plus a parity completion in each leg. Verify
    # every marginal-atom bound and all signed inner-product estimates.
    src = [x for x in range(256) if not parity(x)]
    for mask in range(1, 256):
        high = max(Counter(x & mask for x in src).values())
        size = mask.bit_count()
        assert high**8 * (1 << (7*size)) <= len(src)**8
    checks = 0
    for mask in (3, 12, 48, 192, 15, 255):
        total = sum(1-2*(parity(x & y & mask) ^ parity(x & 17) ^ parity(y & 5))
                    for x in src for y in src)
        assert abs(total)**8 * (1 << (3*mask.bit_count())) <= len(src)**16
        checks += 1
    hist = Counter(sum(parity(x & y & (3 << (2*j))) << j for j in range(4))
                   for x in src for y in src)
    assert len(hist) == 16
    assert len({parity(x & y) for x in (0, 1) for y in (0, 2)}) == 1
    print("signed tests and targets", checks, len(hist))


def pointer_test(table, ptr, public):
    # Four pointers. Aligned row, offset and data dictionaries.
    f = Formula(12)
    root = f.wire()
    f.add(root)
    fields = []
    for start, width in ((0, 2), (4, 1), (8, 2)):
        bits = [f.wire() for _ in range(width)]
        fields.append(bits)
        layer = [root]
        for k in range(width-1, -1, -1):
            nxt = []
            for i, parent in enumerate(layer):
                for value in (0, 1):
                    y = None if k else start+1+2*i+value
                    nxt.append(f.gate(parent, bits[k] if value else -bits[k], 8, y))
            layer = nxt
    flags = []
    for i in range(4):
        selector = f.wire()
        f.add(selector if public == i else -selector)
        for leaf in (1+(ptr[i] >> 1), 5+(ptr[i] & 1)):
            test = f.wire()
            f.equal(test, leaf)
            f.add(-selector, test)
        flag = f.wire()
        f.equal(flag, 9+((table >> (2*i)) & 3))
        flags.append(flag)
    for bit in fields[0]:
        flags = [f.mux(bit, a, b) for a, b in zip(flags[::2], flags[1::2])]
    f.add(flags[0])
    f.add(f.mux(fields[1][0], *fields[2]))
    return f


def index_tests():
    zero = [0]*4
    base = pointer_test(0, zero, 0).encode()
    seen = set()
    for j in range(20):
        ptr = list(zero)
        table = 0
        if j < 8:
            table = 1 << j
        else:
            ptr[(j-8)//3] = 1 << ((j-8) % 3)
        changed = pointer_test(table, ptr, 0).encode()
        diff = {i for i in range(len(base)) if base[i] != changed[i]}
        assert len(diff) == 4 and not diff & seen
        seen |= diff
    functions = set()
    calls = 0
    for table in range(256):
        vals = 0
        for addr in range(8):
            ptr = [0, 0, addr, 0]
            f = pointer_test(table, ptr, 2)
            rows, _ = decode(f.encode())
            assert rows == f.rows
            vals |= int(dpll(rows)) << addr
            calls += 1
        assert vals == table
        functions.add(vals)
    for table in (0xA5, 0x1B, 0xCC):
        for i, addr in product(range(4), range(8)):
            ptr = [7, 6, 4, 3]
            ptr[i] = addr
            assert dpll(pointer_test(table, ptr, i).rows) == bool((table >> addr) & 1)
            calls += 1
    assert len(functions) == 256
    print("indexed SAT", len(base), len(seen), calls, len(functions))


def batch_test():
    # Address 0 or 1 is active. Others are fixed by the table holder.
    # Each successor word is a set of vertices, one bit per vertex.
    tested = empty = smaller = nondet = altered = 0
    for nd, w, steps in product((False, True), (1, 2, 4), (1, 5, 12)):
        for _ in range(28):
            graph = []
            for level in range(steps):
                layer = []
                for vertex in range(w):
                    out = tuple(rng.randrange(1 << w) if nd else 1 << rng.randrange(w)
                                for _ in range(2))
                    layer.append((rng.randrange(7), out))
                graph.append(layer)
            side = rng.randrange(32) << 2
            accept = rng.randrange(1 << w)
            num = sum(key < 2 for layer in graph for key, _ in layer)
            smaller += int(0 < num < w)
            empty += int(num == 0)
            cuts, count = [0], 0
            for l, layer in enumerate(graph):
                count += sum(key < 2 for key, _ in layer)
                if count >= w:
                    cuts.append(l+1)
                    count = 0
            if cuts[-1] != steps:
                cuts.append(steps)
            assert len(cuts)-1 <= 1 + num//w
            records = []
            for start, end in zip(cuts, cuts[1:]):
                active = [(l, j) for l in range(start, end) for j in range(w)
                          if graph[l][j][0] < 2]
                assert len(active) <= 2*w
                ids = {pair: i for i, pair in enumerate(active)}
                # Exit indices follow active vertices. Scan backwards.
                short = num < w
                exit_count = 2 if short else w
                dest = [1 << (len(active)+(((accept >> j) & 1) if short else j))
                        for j in range(w)]
                sources = {}
                for l in range(end-1, start-1, -1):
                    prev = []
                    for j, (key, out) in enumerate(graph[l]):
                        def follow(mask):
                            result = 0
                            for idx in positions(mask):
                                result |= dest[idx]
                            return result
                        if key < 2:
                            ix = ids[l, j]
                            sources[ix] = (key, follow(out[0]), follow(out[1]))
                            prev.append(1 << ix)
                        else:
                            prev.append(follow(out[(side >> key) & 1]))
                    dest = prev
                entrance = dest[:1] if short else dest
                src = entrance + [mask for row in sources.values() for mask in row[1:]]
                assert len(src) == (1 if short else w) + 2*len(active)
                assert all(mask.bit_length() <= exit_count+len(active) for mask in src)
                if not nd:
                    assert all(mask.bit_count() == 1 for mask in src)
                else:
                    nondet += sum(mask.bit_count() > 1 for mask in src)
                records.append((entrance, sources))
            for ptr in range(4):
                raw = side | ptr
                live = 1
                for layer in graph:
                    nxt = 0
                    for j in positions(live):
                        key, outs = layer[j]
                        nxt |= outs[(raw >> key) & 1]
                    live = nxt
                expected = bool(live & accept)
                for broken in (False, True):
                    live = 1
                    for entrance, sources in records:
                        reach = 0
                        for j in positions(live):
                            reach |= entrance[j]
                        for j in range(len(sources)):
                            if (reach >> j) & 1:
                                key, left, right = sources[j]
                                reach |= left if broken or not ((ptr >> key) & 1) else right
                        live = reach >> len(sources)
                    got = bool(live & (2 if num < w else accept))
                    if broken:
                        altered += int(got != expected)
                    else:
                        assert got == expected
                        tested += 1
    assert empty and smaller and nondet and altered
    # A constant chosen per table has zero signed correlation on this slice.
    for prefix in range(16):
        table = prefix | ((15 ^ prefix) << 4)
        assert sum(1-2*((table >> i) & 1) for i in range(8)) == 0
    assert sum(1-2*((0 >> i) & 1) for i in range(8)) == 8
    print("active vertices", tested, empty, smaller, nondet, altered)


if __name__ == "__main__":
    encoded_checks()
    large_ledgers()
    mixer_tests()
    multicolor()
    obstruction()
    witness_checks()
    replay_tests()
    thin_checks()
    color_moment()
    fourier()
    index_tests()
    batch_test()
    print("Seam 35C checks passed")
