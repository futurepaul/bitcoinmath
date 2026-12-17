"""Finite certificates and failure tests for Seam 31C. Standard library only."""
import os
import resource
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from random import Random

if not __debug__:
    raise RuntimeError("run without -O")


def check(condition, reason="finite certificate failed"):
    if not condition:
        raise RuntimeError(reason)


check(os.sched_getaffinity(0) == {4} and os.nice(0) >= 10, "use taskset and nice")
check(resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30, "set ulimit -v 1048576")
check(sys.flags.dont_write_bytecode and "error" in sys.warnoptions, "use -W error -B")
rng = Random(310031)


def words(k):
    return range(1 << k)


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() & 1


def pack(xs):
    return sum(b << i for i, b in enumerate(xs))


def logup(x):
    return (x - 1).bit_length()


def subsets(mask):
    a = mask
    while a:
        yield a
        a = (a - 1) & mask


def marginal(source, mask):
    return Counter(x & mask for x in source)


def restore(source, width):
    """Greedy density restoration. All logarithmic tests are raised to power eight."""
    live = (1 << width) - 1
    initial = len(source)
    while True:
        for mask in sorted(subsets(live), key=int.bit_count):
            value, count = marginal(source, mask).most_common(1)[0]
            if count**8 << (7 * mask.bit_count()) > len(source)**8:
                source = [x for x in source if x & mask == value]
                live ^= mask
                check(len(source)**8 >= initial**8 >> (7 * (width - live.bit_count())))
                break
        else:
            break
    fixed = width - live.bit_count()
    check(len(source)**8 << (7 * fixed) >= initial**8)
    check(initial**8 << fixed <= 1 << (8 * width))
    for mask in sorted(subsets(live), key=int.bit_count):
        check(max(marginal(source, mask).values())**8 << (7 * mask.bit_count())
              <= len(source)**8)
    return source, live


def decode(left, right, layout):
    return pack(parity(left & right & row) for row in layout)


def rectangle_tests():
    sources = 0
    for mask in range(1, 1 << 16, 13):
        xs = [x for x in words(4) if bit(mask, x)]
        keep, live = restore(xs, 4)
        check(set(keep) <= set(xs))
        check(len({x & ~live for x in keep}) == 1)
        sources += 1

    # Nonproduct uniform sources, fixed coordinates included. Test the actual
    # Walsh coefficients and reconstruct every point probability independently.
    comparisons = images = 0
    for _ in range(38):
        xs, ys = [], []
        for side in (xs, ys):
            for x in words(7):
                if rng.randrange(64) != 0:
                    side.append((x << 1) | (_ & 1))
        xs, a = restore(xs, 8)
        ys, b = restore(ys, 8)
        layout = (15, 240)
        hist = Counter(decode(x, y, layout) for x in xs for y in ys)
        biases = [len(xs) * len(ys)]
        total = biases[0]
        for t in range(1, 4):
            coords = sum(row for i, row in enumerate(layout) if bit(t, i))
            bias = sum(c * (-1)**parity(z & t) for z, c in hist.items())
            u = marginal(xs, coords)
            v = marginal(ys, coords)
            check(bias**2 <= (1 << coords.bit_count()) * sum(c*c for c in u.values())
                  * sum(c*c for c in v.values()))
            good = (coords & a).bit_count() + (coords & b).bit_count()
            check(bias**16 << (7 * good) <= total**16 << (8 * coords.bit_count()))
            biases.append(bias)
            comparisons += 1
        for z in words(2):
            check(4 * hist[z] == sum(w * (-1)**parity(z & t) for t, w in enumerate(biases)))
            check(hist[z] > 0)
            images += 1

    # Exhaustive layouts with identical prefixes on the two sides, shifts
    # without replacement of banks. Check joint support even after old fixes.
    layout_count = working = 0
    for i, j in combinations(range(5), 2):
        for l, r in product(range(2), repeat=2):
            layout = tuple((1 << (2*i + (x ^ l))) | (1 << (2*j + (x ^ r))) for x in range(2))
            left = [x for x in words(10) if x & 0b101 == 0]
            right = [y for y in words(10) if y & 0b100000 == 0]
            possible = {decode(x, y, layout) for x in left for y in right if x & ~sum(layout) == 0
                        and y & ~sum(layout) == 0}
            predicted = all(row & ~0b100101 for row in layout)
            check((len(possible) == 4) == predicted)
            layout_count += 1
            working += predicted
    check(0 < working < layout_count)
    # Worst conditional row-loss and Walsh union bounds, integer only.
    for n in range(1, 129):
        q = 16 * (n + 1)
        check((1 << n) * comb(q, q//4) < 256**(q//4))
        # (1+2^(-2(n+1)))^(2^n) - 1 < 1 via a geometric majorant.
        ratio = Q(1 << n, 1 << (2*(n+1)))
        check(ratio / (1-ratio) < 1)
    print("rectangles", sources, "sources", comparisons, "biases", images,
          "point masses", working, "of", layout_count, "layouts")


def choose_rectangle(xs, ys, rows):
    # One interactive deterministic transcript per row. Each player has the
    # entire private string, and later messages depend on earlier messages.
    def response(x, y, row):
        a = parity(x & (7 << row))
        b = bit(y, row + a) ^ parity(y >> 3)
        c = bit(x, 1 + b + row) ^ a
        return a, b, c

    paths = Counter(tuple(response(x, y, j) for j in range(rows)) for x in xs for y in ys)
    transcript, count = paths.most_common(1)[0]
    pairs = [(x, y) for x in xs for y in ys
             if tuple(response(x, y, j) for j in range(rows)) == transcript]
    left, right = {x for x, y in pairs}, {y for x, y in pairs}
    check(len(left)*len(right) == count and count << (3*rows) >= len(xs)*len(ys))
    return sorted(left), sorted(right), pack(c for a, b, c in transcript)


def seal_test():
    # Current and future coordinates on both sides. Preserve correlations
    # inside either side. Choose the storage slice by product fiber mass.
    tried = successes = 0
    for shift in range(8):
        xs = [x for x in words(8) if parity(x & (65 + shift)) == 0]
        ys = [y for y in words(8) if parity(y & (146 + shift)) == 1]
        left, right, target = choose_rectangle(xs, ys, 2)
        u, v = marginal(left, 63), marginal(right, 63)
        passed = False
        for shifts in product((0, 1), repeat=3):
            layout = tuple(sum(1 << (2*i + (x ^ s)) for i, s in enumerate(shifts)) for x in range(2))
            matches = [(u[a]*v[b], a, b) for a in u for b in v if decode(a, b, layout) == target]
            mass = sum(k for k, a, b in matches)
            tried += 1
            if mass*8 < len(left)*len(right):
                continue
            k, a, b = max(matches)
            next_l = [x >> 6 for x in left if x & 63 == a]
            next_r = [y >> 6 for y in right if y & 63 == b]
            check(k == len(next_l)*len(next_r) and k << 12 >= mass)
            for x, y in product(next_l, next_r):
                old_x, old_y = 64*x+a, 64*y+b
                check(old_x in left and old_y in right and decode(old_x, old_y, layout) == target)
            passed = True
        successes += passed
    check(successes > 0)
    print("storage", tried, "shift trials", successes, "transcripts sealed")


def sparse_and_dense():
    # A common address list may be spread across all prefixes.
    calls = {(i*5 + 1) % 32 for i in range(7)}
    targets = [parity(i & 5) for i in words(3)]
    fixed = {i: parity(i) for i in calls}
    works = failures = 0
    for a, b in combinations(range(4), 2):
        for u, v in product(words(3), repeat=2):
            cells = dict(fixed)
            pairs = [(8*a+(i ^ u), 8*b+(i ^ v)) for i in words(3)]
            if any(i in calls and j in calls for i, j in pairs):
                failures += 1
                continue
            for (i, j), target in zip(pairs, targets):
                if i in cells:
                    i, j = j, i
                cells[i] = target ^ cells.setdefault(j, 0)
            check([cells[i] ^ cells[j] for i, j in pairs] == targets)
            check(all(cells[i] == fixed[i] for i in calls))
            works += 1
    check(works and failures)
    # Failure of every one-bank literal decoder by a deterministic hole.
    defeated = 0
    for a in words(12):
        banks = [(a >> (3*i)) & 7 for i in range(4)]
        hole = min(set(words(3)) - set(banks))
        check(all(any(bit(hole, i) != bit(w, i) for i in range(3)) for w in banks))
        defeated += 1
    print("distinct reads", works, "layouts", failures, "obstructed", defeated, "literal escapes")


def canonical(table, h):
    """Reference evaluator. Record all completed nodes, even off the stop path."""
    height = h + 2
    labels = {}
    inverse = {}
    for i in reversed(range(len(table))):
        inverse[table[i]] = i

    def visit(path):
        if len(path) == height:
            pair = int(path[:-1], 2)
            labels[path] = pair >> h if path[-1] == "0" else pair & ((1 << h) - 1)
            return None
        failure = visit(path+"0")
        if failure is None:
            failure = visit(path+"1")
        if failure is not None:
            return failure
        y = labels[path+"0"] << h | labels[path+"1"]
        if y not in inverse:
            return path, y
        labels[path] = inverse[y]
        return None
    stop, y = visit("")
    return stop, y, labels


def roots(stop):
    return [stop[:i]+"0" for i, b in enumerate(stop) if b == "1"] + [stop+"0", stop+"1"]


def violation(table, h, stop, forest):
    if len(stop) > h+1 or len(forest) != 2+stop.count("1"):
        return "format"
    if any(v not in words(h) for v in forest):
        return "format"
    for path, label in zip(roots(stop), forest):
        for k in range(h+3-len(path)):
            for tail in product("01", repeat=k):
                v = label
                for b in tail:
                    v = table[v] >> h if b == "0" else table[v] % (1 << h)
                code = path+"".join(tail)
                if len(code) == h+2:
                    pos = int(code, 2)
                    if v != (pos//2 >> (h*(1-pos%2))) % (1 << h):
                        return "leaf"
                elif any(table[s] == table[v] for s in range(v)):
                    return "smaller"
    if any((z >> h, z % (1 << h)) == tuple(forest[-2:]) for z in table):
        return "stop"
    return None


def accepted_histories(table, h, tally):
    ok = []
    for k in range(h+2):
        for path in product("01", repeat=k):
            stop = "".join(path)
            for forest in product(words(h), repeat=len(roots(stop))):
                fail = violation(table, h, stop, forest)
                tally[fail] += 1
                if fail is None:
                    ok.append((stop, forest))
    return ok


def histories():
    tally = Counter()
    cases = list(product(words(2), repeat=2))
    cases += [(0, 1, 2, 3), (0, 1, 1, 2), (1, 3, 1, 0), (4, 0, 1, 8)]
    cases += [tuple(rng.randrange(16) for _ in range(4)) for _ in range(16)]
    for table in cases:
        h = len(table).bit_length()-1
        stop, y, labels = canonical(table, h)
        records = accepted_histories(table, h, tally)
        check(records == [(stop, tuple(labels[p] for p in roots(stop)))])
        # Independent outer SAT per bit, with the inner verdict simply a bit
        # hardwired in the finite Boolean relation.
        result = pack(any(bit((f[-2] << h) | f[-1], i) for p, f in records)
                      for i in range(2*h))
        check(result == y and result not in table)
        check(violation(table, h, stop, records[0][1][1:]) == "format")
    check(all(tally[k] for k in (None, "leaf", "smaller", "stop")))
    bad_word = pack(any(bit(y, i) for y in (1, 2)) for i in range(2))
    check(bad_word in (0, 3))
    print("postorder", dict(tally))


def largest_rect(rows):
    best = 0
    for subset in subsets((1 << len(rows)) - 1):
        common = -1
        for x in words(logup(len(rows))):
            if bit(subset, x):
                common &= rows[x]
        best = max(best, subset.bit_count() * common.bit_count())
    return best


def live_collision():
    # Every four-bit half gives two possible one-column IP decoders.
    # Tabulate all history rectangles, including zero-size rows.
    families = defaultdict(lambda: [0]*16)
    targets = defaultdict(lambda: [0]*16)
    for x, y in product(words(4), repeat=2):
        images = tuple(decode(x, y, layout) for layout in ((1, 2), (4, 8)))
        s, out, book = canonical(images, 1)
        cert = tuple(book[r] for r in roots(s))
        check(violation(images, 1, s, cert) is None)
        families[s, cert][x] |= 1 << y
        targets[out][x] |= 1 << y
    sizes = [largest_rect(rows) for rows in families.values()]
    raw = [largest_rect(rows) for rows in targets.values()]
    check(max(sizes) <= max(raw) < 256 and sum(sizes) < 256)
    # The hole rectangle cannot be an unconstrained Cartesian product.
    for z, rows in targets.items():
        for x, mask in enumerate(rows):
            check(all(z not in ((x & y) & 3, (x & y) >> 2) for y in words(4) if bit(mask, y)))
    print("live IP hole", len(sizes), "histories, maximum rectangle", max(sizes),
          "of 256, after merging", max(raw))


class Cnf:
    """Fixed topology. All varying oracle values occur in separate unit signs."""
    def __init__(self):
        self.count = 0
        self.clauses = []
        self.gates = []

    def var(self):
        self.count += 1
        return self.count

    def gate(self, a, b, code):
        out = self.var()
        self.gates.append((out, a, b, code))
        for u, v in product(range(2), repeat=2):
            z = bit(code, u + 2*v)
            self.clauses.append((-a if u else a, -b if v else b, out if z else -out))
        return out

    def mux(self, addr, cells):
        while len(cells) > 1:
            sel, *addr = addr
            cells = [self.gate(self.gate(sel, a, 4), self.gate(sel, b, 8), 14)
                     for a, b in zip(cells[::2], cells[1::2])]
        return cells[0]


def eval_cnf(clauses, values):
    return all(any(values[abs(k)] == int(k > 0) for k in clause) for clause in clauses)


def cnf_tests():
    for code in words(4):
        c = Cnf()
        c.gate(c.var(), c.var(), code)
        for x, y, z in product(range(2), repeat=3):
            check(eval_cnf(c.clauses, [0, x, y, z]) == (z == bit(code, x+2*y)))
    # Existentially guess a column and check two output bits simultaneously.
    c = Cnf()
    sel = c.var()
    l = [c.var() for _ in range(4)]
    r = [c.var() for _ in range(4)]
    public = c.var()
    out = [c.gate(c.mux([sel], l[i::2]), c.mux([sel], r[i::2]), 8) for i in range(2)]
    sat = unsat = 0
    for x, y, z in product(words(4), words(4), words(2)):
        units = lambda variables, w: [(v if bit(w, i) else -v,) for i, v in enumerate(variables)]
        ins = units(l, x) + [(public,)]*32 + units(r, y) + c.clauses + units(out, z)
        # Repeating a last literal pads each short clause to three positions.
        padded = [cl + (cl[-1],)*(3-len(cl)) for cl in ins]
        possible = False
        for guess in (0, 1):
            val = [0, guess] + [bit(w, i) for w in (x, y) for i in range(4)] + [1]
            for idx, a, b, code in c.gates:
                check(idx == len(val))
                val.append(bit(code, val[a]+2*val[b]))
            possible |= eval_cnf(padded, val)
            check(eval_cnf(padded, val) == eval_cnf(ins, val))
            for i, *_ in c.gates:
                val[i] ^= 1
                check(not eval_cnf(padded, val))
                val[i] ^= 1
        check(possible == (z in ((x & y) & 3, (x & y) >> 2)))
        sat += possible
        unsat += not possible
    print("ordinary CNF", sat, "sat", unsat, "unsat", len(c.gates), "gate constraints")


def crossing():
    checked = 0
    for n, gap in product(range(1, 6), (2, 7, 17)):
        for x, y in product(words(n), repeat=2):
            inp = [bit(x, i) for i in range(n)] + [0]*gap + [bit(y, i) for i in range(n)]
            # One head shuttles between corresponding positions, with one
            # bit of data in flight and a parity accumulator.
            pos = steps = carry = acc = 0
            messages = []
            for i in range(n):
                for part, goal in enumerate((i, n+gap+i)):
                    while pos != goal:
                        steps += 1
                        pos += 1 if goal > pos else -1
                        if (part == 1 and pos == n+gap) or (part == 0 and pos == n-1):
                            messages.append((i, part, carry, acc))
                    if part:
                        acc ^= carry & inp[pos]
                    else:
                        carry = inp[pos]
            check(acc == parity(x & y) and len(messages)*gap <= steps)
            check(all(msg[2] == bit(x, msg[0]) for msg in messages if msg[1]))
            checked += 1
    print("one-head simulations", checked)


def clocks():
    # Strict rational slack, including a solver exponent d, a communication
    # exponent beta, and an explicit interpreter overhead of 12v in this mesh.
    good = bad = 0
    for d, numer, scale in product(range(1, 6), range(10), range(1, 33)):
        beta = Q(numer, 10)
        k = d+1
        b = 1+Q(scale, 128)
        v = Q(1, 4096)
        if d*b < k and beta*b < 1 and 1+12*v < b:
            good += 1
            for n in (32768, 65536):
                h = (1 << int(n*v)) * n*n
                # Check a direct finite upper budget as well as the leading rates.
                covered = (1 << int(n*beta*b)) + h*h
                check(covered*2**18 < 1 << (n-1))
                check((1 << int(n*b))**d < 1 << (n*k))
        else:
            bad += 1
    check(good and bad)
    print("joint clock mesh", good, "inside", bad, "outside")


# Decision trees are triples (variable, zero child, one child), or terminal bits.
def height(tree):
    return 0 if isinstance(tree, int) else 1 + max(map(height, tree[1:]))


def nodes(tree):
    return 0 if isinstance(tree, int) else 1 + sum(map(nodes, tree[1:]))


def run(tree, x):
    while isinstance(tree, tuple):
        tree = tree[1 + bit(x, tree[0])]
    return tree


def restrict(tree, x, free):
    if isinstance(tree, int):
        return tree
    i, a, b = tree
    if not bit(free, i):
        return restrict(b if bit(x, i) else a, x, free)
    return i, restrict(a, x, free), restrict(b, x, free)


def canonical_dnf(dnf, fixed, stars):
    for term in dnf:
        if any(not bit(stars, i) and bit(fixed, i) != b for i, b in term):
            continue
        block = [(i, b) for i, b in term if bit(stars, i)]
        if not block:
            return 1

        def query(k, val, live, ok):
            if k == len(block):
                return 1 if ok else canonical_dnf(dnf, val, live)
            i, b = block[k]
            return (i, *(query(k+1, val | (z << i), live ^ (1 << i), ok and b == z)
                         for z in (0, 1)))
        return query(0, fixed, stars, True)
    return 0


def restrictions(n, p):
    for free in words(n):
        wt = p**free.bit_count() * ((1-p)/2)**(n-free.bit_count())
        for x in words(n):
            if not free & x:
                yield free, x, wt


def switching():
    n = 4
    checked = 0
    for width in (1, 2, 3):
        p = Q(1, 64*width)
        for _ in range(18):
            dnf = [[(i, rng.randrange(2)) for i in rng.sample(range(n), width)]
                   for j in range(1 + rng.randrange(6))]
            dist = Counter()
            for free, x, weight in restrictions(n, p):
                tree = canonical_dnf(dnf, x, free)
                dist[height(tree)] += weight
                for z in words(n):
                    y = x | (free & z)
                    check(run(tree, y) == any(all(bit(y, i) == b for i, b in term) for term in dnf))
                checked += 1
            check(sum(dist.values()) == 1)
            for s in range(1, n+1):
                check(sum(v for k, v in dist.items() if k >= s) <= (9*p*width)**s)

    # A two-level shared restriction, with evaluation on every completion.
    # OR of conjunctions represented by an OR of paths of the first trees.
    def paths(t, prefix):
        if isinstance(t, int):
            return [prefix] if t else []
        return paths(t[1], prefix+[(t[0], 0)]) + paths(t[2], prefix+[(t[0], 1)])

    count = 0
    for f1, x1, _ in restrictions(3, Q(1, 64)):
        leaves = [canonical_dnf([[(j, bit(i, j)) for j in range(3) if j != i]], x1, f1)
                  for i in range(3)]
        for f2, x2, _ in restrictions(3, Q(1, 128)):
            free = f1 & f2
            fixed = x1 | (x2 & f1)
            second = canonical_dnf(sum((paths(t, []) for t in leaves), []), fixed, free)
            for z in words(3):
                y = fixed | (z & free)
                check(run(second, y) == any(run(t, y) for t in leaves))
            count += 1
    print("switching", checked, "canonical restrictions", count, "two-level restrictions")


def shallow_storage():
    # Sparse surviving positions of a shared oracle slice. Stabilize two
    # particular rows by feasible decision paths, then code them by XOR.
    dnf = [[[(0, 0), (3, 1)], [(5, 1)]], [[(2, 1)], [(1, 1), (4, 0)]]]
    passed = failed = 0
    for unknown in words(6):
        fixed = 0b010101 & ~unknown
        vals = []
        for formula in dnf:
            t = canonical_dnf(formula, fixed, unknown)
            while isinstance(t, tuple):
                i = t[0]
                unknown ^= 1 << i
                fixed |= (i % 2) << i
                t = t[1 + i % 2]
            vals.append(t)
        for offsets in product(words(1), repeat=3):
            masks = [sum(1 << (2*i + (x ^ o)) for i, o in enumerate(offsets)) for x in range(2)]
            if not all(m & unknown for m in masks):
                failed += 1
                continue
            a = fixed
            for m, val in zip(masks, vals):
                if parity(a & m) != val:
                    a |= (m & unknown) & -(m & unknown)
            check([parity(a & m) for m in masks] == [
                int(any(all(bit(a, i) == b for i, b in term) for term in formula)) for formula in dnf])
            passed += 1
    check(passed and failed)
    print("shallow storage", passed, "successes", failed, "unavailable layouts")


def random_dt(available, d):
    if not d or rng.randrange(13) == 0:
        return rng.randrange(2)
    v = rng.choice(available)
    rest = [i for i in available if i != v]
    return v, random_dt(rest, d-1), random_dt(rest, d-1)


def tree_congestion():
    n = 6
    checked = 0
    for depth in range(1, n+1):
        for _ in range(5):
            t = random_dt(list(range(n)), depth)
            for x in words(n):
                cost = Counter()
                for mask in words(n):
                    small = restrict(t, x, mask)
                    cost[mask.bit_count()] += nodes(small)
                    z = rng.randrange(1 << n)
                    check(run(small, z) == run(t, (x & ~mask) | (z & mask)))
                for m in range(1, n+1):
                    p = Q(m, n)
                    check(cost[m] <= comb(n, m)*((1+p)**height(t)-1))
                    checked += 1
    # Check the maximum-height tail majorant including the infinite sum.
    # a=(1+p)^b and P(H>=j)<=min(1,2^(g-2j)).
    tails = 0
    for g, b, k in product(range(10), range(1, 9), (64, 256, 1024)):
        p = Q(1, k*b*(g+1))
        a = (1+p)**b
        upper = a**g-1 + (a-1)*a**g * Q(1, 1 << (g+2)) / (1-a/4)
        check(upper < 8*p*b*(g+1))
        tails += 1
    print("tree congestion", checked, "conditional averages", tails, "moment bounds")


def operator(code, arity, vals, oracle):
    check(len(vals) == arity)
    return bit(oracle[arity] if code is None else code, pack(vals))


def mixed(n, gates, x, oracle):
    v = [bit(x, i) for i in range(n)] + [0, 1]
    for code, pins in gates:
        v.append(operator(code, len(pins), [v[i] for i in pins], oracle))
    return v


def mixed_guesses():
    # Arbitrary order, repeated and constant pins, including earlier exceptions
    # feeding later ones. Test compressed forests against true fibers.
    n = 5
    trials = groups = damaged = 0
    for _ in range(80):
        oracle = {j: rng.getrandbits(1 << j) for j in range(1, 7)}
        gates = []
        for k in range(9):
            code = None if k in (1, 3, 5, 7) else rng.randrange(16)
            d = rng.randrange(1, 7) if code is None else 2
            pins = [rng.randrange(n+2+k) for i in range(d)]
            if k in (3, 5, 7):
                pins[0] = n+2+k-2
            gates.append((code, pins))
        exc = (1, 5)
        true = [mixed(n, gates, x, oracle) for x in words(n)]
        for guess in words(len(exc)):
            def substituted(x):
                v = [bit(x, i) for i in range(n)] + [0, 1]
                forest = []
                for k, (code, pins) in enumerate(gates):
                    args = [v[i] for i in pins]
                    if k in exc:
                        forest.extend(args)
                        v.append(bit(guess, exc.index(k)))
                    else:
                        v.append(operator(code, len(pins), args, oracle))
                return forest+[v[-1]]

            raw = [substituted(x) for x in words(n)]

            def make(i, x, k):
                if i == n or all(raw[z][k] == raw[x][k] for z in range(x, 1 << n, 1 << i)):
                    return raw[x][k]
                return i, make(i+1, x, k), make(i+1, x+(1 << i), k)
            trees = [make(0, 0, k) for k in range(len(raw[0]))]
            fixed, mask = rng.randrange(32), rng.choice([7, 11, 19, 22, 28])
            small = [restrict(t, fixed, mask) for t in trees]
            for color in (0, 1):
                for x in words(n):
                    if (x ^ fixed) & ~mask:
                        continue
                    expected = [true[x][n+2+k] for k in exc] == [bit(guess, i) for i in range(2)]
                    expected &= true[x][-1] == color
                    observed = [run(t, x) for t in small]
                    start = 0
                    actual = observed[-1] == color
                    for idx, k in enumerate(exc):
                        d = len(gates[k][1])
                        actual &= bit(oracle[d], pack(observed[start:start+d])) == bit(guess, idx)
                        start += d
                    check(actual == expected)
                    damaged += (observed[-1] == color and not expected)
                    trials += 1
                groups += 1
    check(damaged > 0)
    print("mixed fibers", trials, "points", groups, "groups", damaged, "unchecked false positives")


def splitter():
    # All 3-faces of the 4-cube. Cells specified by a one-call equality
    # and a constant output. Remove duplicate sets before conditional expectation.
    n = 4
    cells = set()
    for i, b in product(range(n), range(2)):
        face = [x for x in words(n) if bit(x, i) == b]
        names = [[bit(x, j) for x in face] for j in range(n)] + [[0]*8, [1]*8]
        oracle = {3: 0b00000100}
        for a, c, d, wanted in product(names, names, names, (0, 1)):
            cell = tuple(x for j, x in enumerate(face)
                         if bit(oracle[3], a[j]+2*c[j]+4*d[j]) == wanted)
            if len(cell) >= 7:
                cells.add(cell)
    check(any(len(c) == 7 for c in cells))
    labels = {}

    def potential():
        return sum(Q(1, 1 << sum(x not in labels for x in cell)) for cell in cells for b in (0, 1)
                   if all(labels.get(x, b) == b for x in cell))
    first = potential()
    check(0 < first < 1)
    for x in words(n):
        parent = potential()
        vals = []
        for b in range(2):
            labels[x] = b
            vals.append(potential())
        check(sum(vals) == 2*parent)
        labels[x] = vals.index(min(vals))
    check(all({labels[x] for x in cell} == {0, 1} for cell in cells))
    print("splitter", len(cells), "different heavy cells, initial mass", first)


def path_product():
    count = shared = 0
    for _ in range(240):
        n = rng.randrange(4, 50)
        arity = rng.randrange(2, min(8, n)+1)
        gates = [()] * n
        widths = [1]*n
        for i in range(20):
            pins = [rng.randrange(len(gates)) for k in range(rng.randint(2, arity))]
            if i:
                pins[-1] = len(gates)-1
            widths.append(len(pins)*max(widths[j] for j in pins))
            gates.append(pins)
        used = Counter()

        def unfold(j, weight):
            if weight*arity > n or not gates[j]:
                used[j] += 1
                check(weight <= n and weight * widths[j] <= widths[-1])
                if gates[j]:
                    check(n*widths[j] < arity*widths[-1])
                return 1, 0, Q(1, weight)
            child = [unfold(i, weight*len(gates[j])) for i in gates[j]]
            return (sum(c[0] for c in child), len(child)+sum(c[1] for c in child),
                    sum(c[2] for c in child))
        leaves, pins, mass = unfold(len(gates)-1, 1)
        check(mass == 1 and leaves <= n and pins <= 2*(leaves-1))
        shared += max(used.values()) > 1
        count += 1
    check(shared > 0)
    print("path products", count, "DAGs", shared, "with repeated frontier")


def stress():
    # One unrestricted oracle on a duplicated global binary signal.
    n = 6
    circuit = [(6, [0, 1])] + [(6, [n+2+i-2, i]) for i in range(2, n)]
    wide = (None, [n+2+n-2]*n)
    val = [mixed(n, circuit+[wide], x, {n: 1 << ((1 << n)-1)}) for x in words(n)]
    check(all(v[-1] == parity(x) for x, v in enumerate(val)))
    for i in range(n):
        for x in words(n):
            check(all(val[x][p] != val[x ^ (1 << i)][p] for p in wide[1]))
    # Store arbitrary words in a separate arity using prefix wiring only.
    stores = 0
    for table in words(8):
        oracle = {5: table << 16}
        for x in words(3):
            check(mixed(3, [(None, [0, 1, 2, 3, 4])], x, oracle)[-1] == bit(table, x))
        stores += 1

    # Simulate an oracle-dependent, single-stage bounded-query task. Pick a
    # truly untouched storage bank after recording every executed read.
    forced = 0
    for n in range(1, 6):
        length = 3*n+2

        def task(x, store, visits):
            u = x
            for j in words(n):
                addr = (13*u + 7*x + j) % (1 << length)
                visits.add(addr)
                u = (2*u + j + store.get(addr, 0)) % (1 << length)
            return parity(u)
        a = {i: rng.getrandbits(1) for i in range(75)}
        used = set()
        table = [task(x, a, used) for x in words(n)]
        check(len(used) <= 1 << (2*n))
        prefix = min(set(words(length-n)) - {i >> n for i in used})
        for x in words(n):
            a[(prefix << n) | x] = table[x]
        for x in words(n):
            check(task(x, a, set()) == a[(prefix << n) | x])
            forced += 1
    print("stress", len(wide[1]), "raw positions in duplicated parity,", stores,
          "direct tables,", forced, "self-dependent rows")



def grouped():
    # Two groups. Each has two banks of four bits. Compare the selector
    # network with direct evaluation, including row translations.
    trials = 0
    for _ in range(100):
        a, b = rng.getrandbits(16), rng.getrandbits(16)
        affected = set()
        for seed in words(6):
            out = [0]*4
            masks = [0]*4
            for group in range(2):
                addr = (seed >> (3*group)) & 7
                for i in range(4):
                    pos = group*8 + 4*(addr >> 2) + (i ^ (addr & 3))
                    masks[i] |= 1 << pos

                def mux_and_shift(z):
                    banks = [[bit(z, j+k) for k in range(4)] for j in (8*group, 8*group+4)]
                    v = [hi if bit(addr, 2) else lo for lo, hi in zip(*banks)]
                    for s in range(2):
                        v = [v[i ^ (1 << s)] if bit(addr, s) else v[i] for i in range(4)]
                    return v
                u, v = mux_and_shift(a), mux_and_shift(b)
                out = [value ^ (x & y) for value, x, y in zip(out, u, v)]
            check(pack(out) == decode(a, b, masks))
            affected.update(i for i in range(16) if bit(sum(masks), i))
            trials += 1
        check(len(affected) == 16)

    for t in (64, 96, 128, 256, 512, 1024):
        side = 1 << (t-1)
        ell = 3*logup(t)
        m = 1 << ell
        q = 1 << logup(16*(ell+1))
        seed_bits = q*(t-1-logup(q))
        check(seed_bits < m and m+(side >> 19) <= side >> 18)
        check(2*m*q*ell < side and m*(1 << q) < 256**(3*q//16))
        check(16*(side >> 18)*256*64 <= side)
        # Disjoint groups. Count all per-group mux nodes for both sides.
        muxes = 2*q*m*((side//q)//m-1)
        check(side < muxes < 2*side)
    print("grouped decoders", trials, "lookups and six large budgets")


def simultaneous_layout():
    # Decreasing suffix widths on a shared slice with previous coordinates
    # fixed. Enumerate the joint output support over surviving strings.
    trials = adequate = 0
    for damaged in combinations(range(8), 2):
        good = 255 ^ sum(1 << i for i in damaged)
        for u in words(2):
            top = tuple(1 << (i ^ u) for i in range(4))
            for v in words(1):
                bottom = tuple((1 << (4+(i ^ v))) | (1 << (6+i)) for i in range(2))
                layout = top+bottom
                if any(not (r & good) for r in layout):
                    continue
                left = list(subsets(good))+[0]
                # The right side is unconstrained. A single joint witness
                # per output is enough, so try all left strings against all-ones.
                check({decode(x, 255, layout) for x in left} == set(words(6)))
                adequate += 1
            trials += 2
    check(0 < adequate < trials)
    print("two-table layouts", adequate, "adequate of", trials)


def growth():
    # Test the finite hypothesis with the last round charged separately.
    passed = rejected = 0
    for k, g, layers, arity in product((12, 24, 40, 64), (0, 5, 70), range(4), (2, 32, 1024)):
        n = 1 << k
        m = g + 3*k
        s = 1 << (k*k)
        threshold = g + logup(8*(s+1))
        cost = 64**layers * threshold**max(0, layers-1) * arity**(layers+1)
        mu = Q(n*arity, cost)
        p = Q(2*m, mu)
        budget = 1 if not layers else g+1
        if p*arity*budget*64*logup(m+2) <= 1:
            passed += 1
            check(mu > 128 and 4/mu + Q(1, 8) + Q(1, n*n) < 1)
            check((1 << m) >= (1 << g)*n**3)
            if layers:
                check(s * (1 << g)*Q(9, 64)**threshold < Q(1, 8))
        else:
            rejected += 1
    check(passed and rejected)
    print("depth and size budgets", passed, "passing", rejected, "outside")



def routing():
    # A literal is (reference, complement), with constants addressed like
    # other inputs. An inactive wire carries a constant literal as well.
    checks = direct = tables = contractions = 0
    n = 6
    for _ in range(35):
        oracle = {j: rng.getrandbits(1 << j) for j in range(1, 11)}
        dag = []
        reach = [1 << i for i in range(n)] + [0, 0]
        base = len(reach)
        for i in range(11):
            op = None if i % 3 else rng.randrange(16)
            d = rng.randint(1, 10) if op is None else 2
            pins = [rng.randrange(len(reach)) for j in range(d)]
            if i:
                pins[0] = len(reach)-1
            ancestors = 0
            for j in pins:
                ancestors |= reach[j]
            reach.append(ancestors)
            dag.append((op, pins))
        terms = [len(reach)-1, n+3, n+3, n+5, rng.randrange(n)]
        fan = Counter(terms)
        for op, pins in dag:
            fan.update(pins)
        expected = [mixed(n, dag, x, oracle) for x in words(n)]
        for m in (1, 2, 4):
            bound = Q(m, n)*sum(fan[i] for i in range(n))
            for i in range(base, len(reach)):
                bound += max(0, fan[i]-1)*min(1, Q(m*reach[i].bit_count(), n))
            total = 0
            for indices in combinations(range(n), m):
                free = sum(1 << i for i in indices)
                fixed = rng.randrange(1 << n) & ~free
                active = [bool(free & r) for r in reach]
                credit = sum(fan[i] for i in indices) + sum(
                    max(fan[i]-1, 0) for i in range(base, len(reach)) if active[i])
                total += credit
                debit = sum(active[j] for j in terms)
                lit = [(i if active[i] else n+expected[fixed][i], 0) for i in range(base)]
                reduced = []
                for i, (op, pins) in enumerate(dag, base):
                    loc = [k for k, j in enumerate(pins) if active[j]]
                    args = [lit[pins[k]] for k in loc]
                    back = [expected[fixed][j] for j in pins]
                    a = len(loc)
                    check(bool(a) == active[i])
                    debit += max(0, a-1)
                    if not a:
                        lit.append((n+expected[fixed][i], 0))
                        continue
                    if a == 1 or 1 << a < len(pins):
                        table = []
                        for z in words(a):
                            v = back.copy()
                            for k, j in enumerate(loc):
                                v[j] = bit(z, k)
                            table.append(operator(op, len(pins), v, oracle))
                        if a == 1:
                            ref, sign = args[0]
                            lit.append((n+table[0], 0) if table[1] == table[0]
                                       else (ref, sign ^ table[0]))
                            contractions += 1
                            continue
                        record = pack(table), args, None, None
                        tables += 1
                    else:
                        record = op, args, loc, back
                        direct += 1
                    lit.append((base+len(reduced), 0))
                    reduced.append(record)
                check(debit <= credit)
                check(sum(len(rec[1]) for rec in reduced) <= 2*credit)
                for z in [0, *subsets(free)]:
                    x = fixed | z
                    vals = [bit(x, i) for i in range(n)] + [0, 1]
                    for op, args, loc, back in reduced:
                        args_v = [vals[ref] ^ sign for ref, sign in args]
                        if loc is None:
                            vals.append(bit(op, pack(args_v)))
                        else:
                            v = back.copy()
                            for k, j in enumerate(loc):
                                v[j] = args_v[k]
                            vals.append(operator(op, len(v), v, oracle))
                    check([vals[lit[j][0]] ^ lit[j][1] for j in terms] ==
                          [expected[x][j] for j in terms])
                    checks += 1
            check(total <= comb(n, m)*bound)
    check(min(tables, direct, contractions) > 0)
    pairs = 0
    for r in range(2, 513):
        for a in range(2, r+1):
            check(min(r, 1 << a)*logup(r+1) <= 4*(a-1)*r)
            pairs += 1
    print("routing", checks, "rows", direct, "addresses", tables, "tables",
          contractions, "unary reductions", pairs, "cost bounds")


def parity_layers():
    # Evaluate both the DNF and CNF forms, flattening equal consecutive
    # operations in the actual expression tree.
    def join(op, children):
        group = []
        for child in children:
            if child[0] == op:
                group.extend(child[1])
            else:
                group.append(child)
        return op, group

    def make(ids, b, op, goal):
        if len(ids) == 1:
            return "lit", ids[0], goal
        size = len(ids)//b
        opposite = "and" if op == "or" else "or"
        blocks = []
        for z in words(b):
            if (parity(z) == goal) != (op == "or"):
                continue
            # DNF matches a good pattern. CNF excludes a bad pattern.
            blocks.append(join(opposite, [make(ids[j*size:(j+1)*size], b, opposite,
                                                bit(z, j) ^ int(op == "and")) for j in range(b)]))
        return join(op, blocks)

    def evaluate(t, x):
        if t[0] == "lit":
            return bit(x, t[1]) == t[2]
        agg = any if t[0] == "or" else all
        return agg(evaluate(child, x) for child in t[1])

    def levels(t):
        return 0 if t[0] == "lit" else 1 + max(map(levels, t[1]))
    checked = 0
    for b, k in ((2, 1), (2, 2), (2, 3), (3, 2)):
        for op, target in product(("and", "or"), range(2)):
            tree = make(list(range(b**k)), b, op, target)
            check(levels(tree) == k+1)
            for x in words(b**k):
                check(evaluate(tree, x) == (parity(x) == target))
                checked += 1
    print("parity layer checks", checked)



def potential_experiment():
    # Exact 2^(-8*potential) on a tail of two four-cell slices per side.
    # The nonrectangular decoder constraint is imposed only when sealing.
    def score(sides, width, damaged):
        return Q((len(sides[0])*len(sides[1]))**8, 1 << (16*width-7*damaged))

    def thin(xs, width, old):
        coords = [i for i in range(width) if not bit(old, i)]
        compact = [pack(bit(x, i) for i in coords) for x in xs]
        chosen, mask = restore(compact, len(coords))
        live = sum(1 << i for j, i in enumerate(coords) if bit(mask, j))
        chosen_set = set(chosen)
        return [x for x, short in zip(xs, compact) if short in chosen_set], ((1 << width)-1) ^ live

    seals = existing = 0
    # Two slices first, so all restoration marginals can be checked.
    for value, side in product((0, 1), repeat=2):
        width = 8
        sets = [list(words(width)), list(words(width))]
        fixed = [0, 0]
        for step in range(2):
            initial = score(sets, width, sum(i.bit_count() for i in fixed))
            if step == 0:
                # Two bits of transcript. One pins a future coordinate,
                # the other correlates the first slice with the tail.
                sets[side] = [x for x in sets[side] if bit(x, 6) == value]
                sets[1-side] = [x for x in sets[1-side] if bit(x, 0) == bit(x, 5)]
                spent = 2
            else:
                existing += sum(i.bit_count() for i in fixed)
                spent = 0
            before = score(sets, width, sum(i.bit_count() for i in fixed))
            check(before >= initial / (1 << (8*spent)))
            for i in (0, 1):
                sets[i], fixed[i] = thin(sets[i], width, fixed[i])
            after = score(sets, width, sum(i.bit_count() for i in fixed))
            check(after >= before)
            masses = Counter()
            for x, y in product(*sets):
                masses[x & 15, y & 15] += 1
            counts = Counter()
            for (a, b), mass in masses.items():
                counts[parity(a & b)] += mass
            check(len(counts) == 2)
            target = min(counts, key=counts.get)
            check(4*counts[target] >= len(sets[0])*len(sets[1]))
            pair = max((key for key in masses if parity(key[0] & key[1]) == target), key=masses.get)
            for i in (0, 1):
                sets[i] = [x >> 4 for x in sets[i] if x & 15 == pair[i]]
                fixed[i] >>= 4
            width -= 4
            check(score(sets, width, sum(i.bit_count() for i in fixed)) >= after / (1 << 16))
            seals += 1
    check(existing > 0)
    print("tail potential", seals, "seals,", existing, "carried fixed bits")


def main():
    rectangle_tests()
    seal_test()
    sparse_and_dense()
    simultaneous_layout()
    grouped()
    histories()
    live_collision()
    cnf_tests()
    crossing()
    clocks()
    switching()
    shallow_storage()
    tree_congestion()
    mixed_guesses()
    splitter()
    path_product()
    growth()
    stress()
    routing()
    parity_layers()
    potential_experiment()
    print("Seam 31C finite checks passed")


if __name__ == "__main__":
    main()
