"""Finite checks for the product lattice, conditioning and matching walk."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb


def require(value, message):
    if not value:
        raise ValueError(message)


def strings(p, n):
    return tuple(product(range(p), repeat=n))


def dot(v, x, p):
    return sum(a * b for a, b in zip(v, x, strict=True)) % p


def dimension(n, p):
    d = 0
    while n > 1:
        n, r = divmod(n, p)
        require(r == 0, "not a subspace")
        d += 1
    return d


def spaces(p):
    cube = strings(p, 3)
    start = frozenset([cube[0]])
    seen = {start}
    queue = [start]
    for sub in queue:
        for x in cube:
            if x in sub:
                continue
            new = frozenset(tuple((a + t * b) % p for a, b in zip(y, x, strict=True))
                            for t in range(p) for y in sub)
            if new not in seen:
                seen.add(new)
                queue.append(new)
    return queue


def lattice():
    subs = {}
    for p in (2, 3):
        group = spaces(p)
        for x in group:
            dims = []
            for mask in range(8):
                n = sum(all(not a or mask & (1 << i) for i, a in enumerate(v))
                        for v in x)
                dims.append(dimension(n, p))
            subs[p, x] = dims
    closed = {}
    ties = 0
    for x, y in product(spaces(2), spaces(3)):
        dims = [a + b for a, b in zip(subs[2, x], subs[3, y], strict=True)]
        for t in (1, 2):
            scores = [t * d - m.bit_count() for m, d in enumerate(dims)]
            best = max(scores)
            opts = [i for i, value in enumerate(scores) if value == best]
            top = max(opts)
            ties += len(opts) > 1
            require(all(i & top == i for i in opts), "largest optimum")
            size = dims[7] + 2 * top.bit_count() - dims[top]
            require(size <= 2 * t * dims[7], "closure cost")
            for i in range(1, 8):
                if i & ~top:
                    require(0 <= t * (dims[top | i] - dims[top]) < (i & ~top).bit_count(), "strict")
            closed[t, x, y] = top
    links = 0
    for (t, x, y), a in closed.items():
        def erased(v):
            return tuple(0 if a & (1 << j) else b for j, b in enumerate(v))
        for p, space in ((2, x), (3, y)):
            cover = {erased(v) for v in space}
            for z in spaces_cached[p]:
                if all(erased(v) in cover for v in z):
                    b = closed[t, z, y] if p == 2 else closed[t, x, z]
                    require(b & a == b, "nesting")
                    links += 1
    return len(closed), ties, links


spaces_cached = {p: spaces(p) for p in (2, 3)}


def fibers():
    bits = strings(2, 3)
    worst = 0
    checks = 0
    # Squared pair distances of sixth roots in cyclic order.
    distance = (0, 1, 3, 4, 3, 1)
    for target in (0, 1):
        points = [x for x in bits if (sum(x) >= 2) == target]
        require(len(points) == 4, "fiber size")
        for row in strings(6, 3)[1:]:
            phases = [dot(row, x, 6) for x in points]
            norm = 16 - sum(distance[(i - j) % 6] for i, j in combinations(phases, 2))
            worst = max(worst, norm)
            checks += 1
    for b in (1, 2, 3):
        require((2 ** b >= 2 * (b + 1)) == (b == 3), "minimum block")
    return checks, worst


def basis_average():
    # One block per bit. Two old rows and two extra rows.
    rows = {2: ((1, 1, 1, 1, 0), (1, 0, 0, 0, 1)),
            3: ((1, 1, 2, 0, 1), (0, 1, 1, 1, 0))}
    tables = {}
    for p, (old, extra) in rows.items():
        bases = []
        for i, v in enumerate(old):
            if v:
                j = next(j for j, w in enumerate(extra) if (v * w - extra[i] * old[j]) % p)
                bases.append((i, j))
        require(len(bases) == 4, "marginal")
        tables[p] = []
        for a, b in strings(p, 2):
            word = tuple((a * v + b * w) % p for v, w in zip(old, extra, strict=True))
            powers = [4 * (word[i] != 0) + (word[j] != 0) for i, j in bases]
            tables[p].append((word, powers))
    total = 0
    alpha = F(7, 8)
    for (v, s), (w, t) in product(tables[2], tables[3]):
        weight = sum(bool(x or y) for x, y in zip(v, w, strict=True))
        powers = [i + j for i, j in product(s, t)]
        require(sum(powers) <= 4 * weight * len(powers), "average price")
        avg = sum(alpha ** i for i in powers) * F(1, len(powers))
        require(alpha ** (4 * weight) <= avg, "convex step")
        total += avg
    exact = (1 + alpha ** 4) * (1 + 2 * alpha ** 4) * (1 + alpha) * (1 + 2 * alpha)
    require(total == exact, "basis change")
    atoms = Counter()
    for x in strings(2, 5):
        label = tuple(dot(row, x, p) for p in rows for row in rows[p])
        atoms[label] += 1
    old_atoms = Counter()
    for (a, b, c, d), value in atoms.items():
        old_atoms[a, c] += value
    largest = max(F(v, old_atoms[a, c]) for (a, b, c, d), v in atoms.items())
    return len(atoms), min(old_atoms.values()), largest, total


def pivots():
    # Two different marked positions. Other three residues force majority.
    counts = Counter()
    for b in (0, 1):
        for rest in product(range(3 * b, 3 * b + 3), repeat=3):
            for a, c in product(range(3), range(2)):
                x = next(i for i in range(6) if i % 3 == a and
                         (i + c + sum(rest)) % 2 == 1)
                y = next(i for i in range(6) if i % 2 == c and
                         (i + x + sum(rest)) % 3 == 2)
                words = (x, y) + rest
                require((sum(i >= 3 for i in words) >= 3) == b, "forced output")
                require(sum(words) % 6 == 5, "CRT")
                counts[b, words] += 1
    return len(counts), max(counts.values())


def stars():
    odds = []
    for t in range(2, 15):
        levels = [sum(comb(t, i) for i in range(r, t + 1, 3)) for r in range(3)]
        require(max(levels) - min(levels) == 1, "Fourier residue gap")
        r = next(i for i in range(3) if levels[i] - levels[i - 1] == 1)
        odds.append(F(levels[r - 1], levels[r]))
    # A genuine violation of a proposed exponent on a product of stars.
    one = F(1, 1 + odds[2] ** 40)
    require(one ** 12 > F(4, 2 ** 3), "star control")
    return len(odds), odds[2], one ** 12 > F(99, 100)


def rectangular(points):
    sets = [frozenset(y for x, y in points if x == row) for row in range(6)]
    return all(x == y or not x & y for x, y in combinations(sets, 2))


def interpolation():
    cells = strings(6, 2)
    full = frozenset(cells)
    affine = {full}
    partitions = []
    for row in cells:
        parts = {}
        for cell in cells:
            parts.setdefault(dot(row, cell, 6), set()).add(cell)
        affine.update(frozenset(x) for x in parts.values())
        if len(parts) == 2:
            partitions.append(frozenset(parts[0]))
    affine.update(frozenset([x]) for x in cells)
    require(all(rectangular(x) for x in affine), "affine rectangles")
    # Every binary noncontainment cover among these affine sets.
    checked = 0
    for v in affine:
        options = {v & a for a in affine if len(v & a) * 2 == len(v)}
        cuts = {v & a for a in partitions} | {v - a for a in partitions}
        for u in options:
            if v - u in options:
                require(u in cuts, "split")
                checked += 1
    misses = {(x, y) for x, y in strings(2, 2) if not (x and y)}
    require(not rectangular(misses), "product hit")
    pairs = [(i, 31 ^ i) for i in range(32)]
    require(all(not i & j for i, j in pairs), "diagonal")
    cross = sum(bool(i & l or k & j) for (i, j), (k, l) in combinations(pairs, 2))
    return len(affine), checked, len(misses), cross


def semantic():
    # Eliminate the t array. The two Boolean axes must cover every point.
    rows = strings(2, 4)
    count = 0
    for x, y in product(rows, repeat=2):
        joint = all((i + j) % 3 < 2 for i, j in product(x, y))
        require(joint == (not any(x) or not any(y)), "two axes")
        count += joint
    queries = strings(6, 2) * 5 + ((2, 3),)
    col = next(word for word in queries if queries.count(word) >= 6)
    require(all((6 * value) % 6 == 0 for value in col), "axis collision")
    return count, len(queries), col


def compatible(e, matching):
    return e in matching or all(a != e[0] and b != e[1] for a, b in matching)


def endpoints(edges, side):
    return {e[side] for e in edges}


def recordings(board, terms, partial, threshold):
    def paths(now, path, plant, batches):
        term = next((t for t in terms if all(compatible(e, now) for e in t)), ())
        fresh = tuple(i for i, e in enumerate(term) if e not in now)
        if not fresh:
            return
        additions = tuple(term[i] for i in fresh)
        visits = tuple((s, e[s]) for e in additions for s in (0, 1))

        def batch(state, more, left):
            if not left:
                new_path = path + more
                new_plan = plant + additions
                new_log = batches + ((fresh, more),)
                if len(new_path) >= threshold:
                    yield new_plan, new_log
                else:
                    yield from paths(state, new_path, new_plan, new_log)
                return
            side, vertex = left[0]
            if vertex in endpoints(state, side):
                yield from batch(state, more, left[1:])
                return
            for partner in board[1 - side] - endpoints(state, 1 - side):
                e = (partner, vertex) if side else (vertex, partner)
                yield from batch(state.union({e}), more + (e,), left[1:])

        yield from batch(now, (), visits)

    yield from paths(partial, (), (), ())


def codec(board, terms, planted, plan, decode):
    state = set(planted)
    entries = []
    history = set()
    for fresh, data in plan:
        term = next(t for t in terms if set(t) <= state)
        removals = [term[i] for i in fresh]
        state.difference_update(removals)
        answers = iter(data)
        indices = []
        for e in removals:
            for side in (0, 1):
                if e[side] in endpoints(state, side):
                    continue
                others = sorted(board[1 - side] - endpoints(state, 1 - side))
                entry = next(answers)
                partner = others[entry] if decode else entry[1 - side]
                chosen = (partner, e[side]) if side else (e[side], partner)
                if not decode:
                    require(chosen == entry, "partner reconstruction")
                indices.append(others.index(partner))
                state.add(chosen)
                history.add(chosen)
        require(next(answers, None) is None, "record length")
        entries.append((fresh, tuple(indices)))
    return frozenset(state - history) if decode else tuple(entries)


def matching():
    board = (set(range(5)), set(range(6)))
    terms = (((0, 0),), ((1, 1), (2, 2)), ((2, 3),), ((3, 4),), ((4, 2),))
    counts = Counter()
    records = {}
    for x in combinations(range(5), 2):
        for y in permutations(range(6), 2):
            partial = frozenset(zip(x, y, strict=True))
            for additions, plan in recordings(board, terms, partial, 3):
                j = len(additions)
                planted = partial.union(additions)
                require(2 <= j <= 6 and len(planted) == 2 + j, "batch size")
                data = codec(board, terms, planted, plan, False)
                key = (planted, data)
                require(records.setdefault(key, partial) == partial, "injection")
                require(codec(board, terms, planted, data, True) == partial, "decoder")
                counts[len(plan), j] += 1
    return len(records), tuple(sorted(counts.items()))


def rank_test():
    # Direct-sum factorization over two primes on filtered Boolean functions.
    pts = strings(2, 4)
    mon = [tuple(int(all(not a or x for a, x in zip(sub, row, strict=True)))
                 for row in pts) for sub in pts if sum(sub) <= 1]
    indicators = [tuple(int(row[:2] == a) for row in pts) for a in strings(2, 2)]

    def rank(columns, p):
        piv = {}
        for col in columns:
            v = list(col)
            for i, x in enumerate(v):
                if x:
                    if i not in piv:
                        piv[i] = [(u * pow(x, -1, p)) % p for u in v]
                        break
                    v[:] = [(u - x * w) % p for u, w in zip(v, piv[i], strict=True)]
        return len(piv)

    require(rank([(2, 1), (1, 2)], 3) == 1, "ternary normalization")

    def restrict(cols, selector):
        return [tuple(x * y for x, y in zip(col, selector, strict=True)) for col in cols]

    results = []
    for p in (2, 3):
        spaces = [restrict(mon, e) for e in indicators]
        summed = sum(rank(cols, p) for cols in spaces)
        middle = rank(sum(spaces, []), p)
        duplicate = rank(sum(spaces + [spaces[0]], []), p)
        require(summed == middle and summed + rank(spaces[0], p) == duplicate + 3, "disjoint rank")
        results.append((summed, middle, duplicate))
    return tuple(results)


def rates():
    # Bernoulli upper bounds on the old product and new-coordinate rate.
    require(2 * 31 ** 1024 < 32 ** 1024, "block decay")
    require(2 * 767 ** 768 < 768 ** 768, "new exponent")
    require(31 * 384 ** 12 <= 32 * 383 ** 12, "concavity")
    require(2 ** 12 * 31 ** 1024 < 32 ** 1024, "old exponent")
    slack = []
    for h in range(2, 9):
        for w in range(h, 10):
            for beta, inv in ((1, 1), (10, 4), (6144, 768)):
                delta = (h + 2) * w * inv
                r = 4 * h * w * delta
                radius = 2 * beta * r
                nu = F(delta, 3 * h * radius)
                k = r * F(1, nu * delta)
                require(k == 96 * beta * h ** 3 * w ** 2, "preparation budget")
                room = r * (2 * h * (k + 1) + 6)
                slack.append(2048 * beta * h ** 6 * w ** 4 * inv - room)
    require(min(slack) > 0, "room bound")
    return len(slack), min(slack)


def collect():
    return dict(closure=lattice(), locality=fibers(), averaging=basis_average(),
                pivot=pivots(), star=stars(), rectangles=interpolation(),
                axes=semantic(), planting=matching(), disjoint=rank_test(), budget=rates())


EXPECTED = dict(
    closure=(896, 367, 30514),
    locality=(430, 13),
    averaging=(30, 5, F(1, 3), F(4769350245, 268435456)),
    pivot=(324, 1),
    star=(13, F(5, 6), True),
    rectangles=(127, 234, 3, 496),
    axes=(31, 181, (2, 3)),
    planting=(510, (((1, 2), 192), ((2, 2), 314), ((2, 3), 4))),
    disjoint=((12, 12, 12), (12, 12, 12)),
    budget=(105, 523008),
)


def data_checks():
    witness = collect()
    obligations = {k: (lambda value, key=k: value[key] == EXPECTED[key]) for k in EXPECTED}
    faults = {
        "omit one tie": ("closure", (896, 366, 30514)),
        "constant phase": ("locality", (430, 16)),
        "biased marginal treated as fair": ("averaging", (30, 5, F(1, 2), F(4769350245, 268435456))),
        "nonunique pivot": ("pivot", (324, 2)),
        "erase the shared bit bias": ("star", (13, F(1), False)),
        "miss a cross pair": ("rectangles", (127, 234, 3, 495)),
        "drop zero intersection": ("axes", (30, 181, (2, 3))),
        "ignore later batches": ("planting", (192, (((1, 2), 192),))),
        "repeat projector": ("disjoint", ((15, 12, 12), (12, 12, 12))),
        "no walk room": ("budget", (105, 0)),
    }
    tests = {}
    for label, (key, damaged) in faults.items():
        tests[label] = key, {**witness, key: damaged}
    return witness, obligations, tests


def main():
    result = collect()
    require(result == EXPECTED, "finite totals")
    for key in result:
        print(key, result[key])


if __name__ == "__main__":
    main()
