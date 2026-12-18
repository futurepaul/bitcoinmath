"""Finite exact checks for Seam 47S. Run from the repository root."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def crt(a, b):
    return (3 * a + 4 * b) % 6


def gates():
    for a, b in product(range(2), range(3)):
        value = crt(a, b)
        check((value % 2, value % 3) == (a, b), "CRT reconstruction")
    recurrences = wraps = 0
    for word in product(range(2), repeat=5):
        # Includes a negative literal, a repeated input, and an inner OR.
        items = (word[0], 1 - word[1], word[2] | word[3], word[4])
        for mult in product(range(7), repeat=len(items)):
            total = sum(x * m for x, m in zip(items, mult))
            bit = 0
            for x, m in zip(items, mult):
                if m % 2:
                    bit = (bit + x - 2 * bit * x) % 3
            check(crt(bit, total % 3) == total % 6, "odd-list evaluation")
            for p in (2, 3, 6):
                for j in range(p):
                    x = total % p == j
                    z = total % p == (j - 1) % p
                    b = word[1]
                    y = (total + b) % p == j
                    mux = (x and not b) or (z and b)
                    clauses = (b or x or not y, b or not x or y,
                               not b or not y or z, not b or y or not z)
                    check(y == mux and all(clauses), "recurrence or signed clause")
                    recurrences += 1
                    wraps += int(p == 6 and j == 0 and y and b and total >= 11)
    check(wraps > 0, "missing second wrap")
    for i, j, a, b, shift in product(range(6), repeat=5):
        out = a * i + b * j + shift
        check(crt(out % 2, out % 3) == out % 6, "combination")
        for mask in range(64):
            test = sum((mask >> q) % 2 * int(q % 2 == out % 2)
                       * ((1 - (out - q) ** 2) % 3) for q in range(6))
            check(test == (mask >> (out % 6)) % 2, "table indicator")
    for bits in product(range(2), repeat=5):
        group = any(bits[:3])
        delta = any(bits[2:])
        check((group or delta) == any(bits), "overlapping flat merge")
        left, right = any(bits[3:4]), any(bits[4:])
        check(not ((group or left) and (not group or right)) or left or right,
              "cut on grouped OR")
        check((sum(bits) % 6 == 0) == (not any(bits)), "semantic width five")
    check(sum([1] * 6) % 6 == 0, "semantic wrap at six")
    check(2 * 3 % 6 == 0 and all(i % 6 for i in (2, 3)), "zero divisors")
    check(all(any(i % p == 0 for i in (2, 3)) for p in (2, 3)), "split truths")
    print("recurrence instances", recurrences, "six wraps beyond one period", wraps)


def xor_closure(values):
    span = {0: ()}
    for i, x in enumerate(values):
        if x not in span:
            span.update({y ^ x: indices + (i,) for y, indices in list(span.items())})
    return span


def prism_circulations():
    # Two oriented triangles, then the three matching edges from left to right.
    for a, b, c, f in product(range(5), repeat=4):
        top = (a, b, c)
        bottom = tuple((f - j) % 5 for j in top)
        cross = tuple((top[i - 1] - top[i]) % 5 for i in range(3))
        yield top + bottom + cross


def correction():
    # H is a 13-rung circular ladder. G adds a triangle at every vertex.
    length = 13
    edges = []
    prisms = []
    for i in range(length):
        base = 6 * i
        prisms.append(tuple(range(len(edges), len(edges) + 9)))
        for offset in (0, 3):
            for j in range(3):
                edges.append((base + offset + j, base + offset + (j + 1) % 3))
        for j in range(3):
            edges.append((base + j, base + 3 + j))
    rail = []
    for i in range(length):
        rail.append(len(edges))
        for j in range(6):
            edges.append((6 * i + j, 6 * ((i + 1) % length) + j))
    vertices = range(6 * length)
    check(all(sum(v in edge for edge in edges) == 5 for v in vertices), "degree")
    circ = list(prism_circulations())
    check(len(set(circ)) == 625, "prism dimension")
    for z in circ:
        for i in range(3):
            check((z[i] - z[(i - 1) % 3] + z[6 + i]) % 5 == 0, "left triangle")
            check((z[3 + i] - z[3 + (i - 1) % 3] - z[6 + i]) % 5 == 0,
                  "right triangle")

    seed = 47
    rows = []
    for e in range(len(edges)):
        row = []
        for _ in range(5):
            seed = (1103515245 * seed + 12345) % (1 << 31)
            x = (seed >> 21) % 8
            if e >= 27:
                # On later prisms the third change is the sum of the first two.
                x = (x % 4) ^ (4 * ((x ^ (x >> 1) ^ e) & 1))
            row.append(x)
        rows.append(row)
    weights = [sum((x >> bit) & 1 for row in rows for x in row) for bit in range(3)]
    check(all(4 * w > 5 * len(edges) and 4 * w < 15 * len(edges)
              for w in weights), "row density")

    def change(indices, labels):
        out = 0
        for e, j in zip(indices, labels):
            out ^= rows[e][j] ^ rows[e][0]
        return out

    # For every prism verify the span implication of the mixed differences.
    changes = []
    for block in prisms:
        delta = [change(block, z) for z in circ]
        span = xor_closure(delta)
        check(all((x ^ rows[e][0]) in span for e in block for x in rows[e]),
              "individual changes outside circulation span")
        changes.append(delta)

    batches = []
    unused = iter(range(9))
    for rank in (3, 2, 2, 2):
        basis = []
        stored = []
        for _ in range(rank):
            i = next(unused)
            span = xor_closure(basis)
            j = next(j for j, x in enumerate(changes[i]) if x not in span)
            basis.append(changes[i][j])
            stored.append(tuple(zip(prisms[i], circ[j])))
        recipes = xor_closure(basis)
        check(len(recipes) == 2 ** rank, "wrong batch rank")
        check(all((v ^ rows[e][0]) in recipes
                  for e in rail[9:12] for v in rows[e]), "future edge span")
        batches.append((stored, recipes))

    hidden = list(combinations(range(4), 2))
    route = rail[9:12]
    fixed = [0] * len(edges)
    # Unit path from vertex 1 through vertex 0 and backwards to vertex 54.
    fixed[0] = 4
    for e in rail[9:13]:
        fixed[e] = 4
    kept = []
    for stored, recipes in batches:
        if not any(fixed[e] for pattern in stored for e, _ in pattern):
            kept.append((stored, recipes))
    check(kept == batches[1:] and all(fixed[e] for e in route),
          "collision filtering or baseline overlap")
    check(len(set(v for row in rows for v in row)) == 8, "degenerate dictionary")
    chosen_edges = [{e for pattern in stored for e, _ in pattern}
                    for stored, _ in batches]

    def incidence(listed):
        return sum(bool(group & listed) for group in chosen_edges)

    check(incidence(set(route)) == 0 and incidence({0, 27, 28, 45, 63}) == 4
          and incidence({27, 28, 29}) == 1, "residual-batch incidence")
    check(len({rows[e][0] for e in route}) > 1, "constant route columns")
    baseline = change(range(len(edges)), fixed)
    seen_before = set()
    seen_after = set()
    cancellations = mixed = defects = 0
    residuals = set()
    for y in product(range(5), repeat=len(hidden)):
        labels = fixed.copy()
        expected = [0] * len(vertices)
        expected[1] = 1
        expected[6 * 9] = -1
        totals = [fixed[e] for e in route]
        for (a, b), value in zip(hidden, y):
            expected[6 * (9 + a)] += value
            expected[6 * (9 + b)] -= value
            for i in range(a, b):
                totals[i] += value
        mixed += int(max(totals) >= 10)
        for i, e in enumerate(route):
            labels[e] = totals[i] % 5
        seen_before.add(change(range(len(edges)), labels))
        for e, (stored, recipes) in zip(route, kept):
            target = rows[e][fixed[e]] ^ rows[e][labels[e]]
            chosen = recipes[target]
            cancellations += int(len(chosen) >= 2)
            for j in chosen:
                for index, value in stored[j]:
                    labels[index] = value
        actual = [0] * len(vertices)
        for (a, b), value in zip(edges, labels):
            actual[a] += value
            actual[b] -= value
        check(all((x - z) % 5 == 0 for x, z in zip(actual, expected)), "imbalance")
        defects += int(all((x - int(v == 1)) % 5 == 0
                           for v, x in enumerate(actual) if v != 54))
        after = change(range(len(edges)), labels)
        check(after == baseline, "parity cancellation")
        seen_after.add(after)
        residuals.add((after & 1) ^ (labels[route[1]] == 3))
    check(len(seen_before) == 4 and len(seen_after) == 1, "vacuous correction")
    check(residuals == {0, 1} and cancellations and mixed and defects == 125,
          "residual, overlap, or defect count")
    check(len(xor_closure([x for delta in changes for x in delta])) == 8,
          "global change rank must be three")
    print("batch ranks 3 (discarded), 2, 2, 2. Fixed overlaps", len(route))
    print("K4 assignments", 5 ** len(hidden), "row weights", weights,
          "syndromes", len(seen_before), "->", len(seen_after),
          "multi-circulation corrections", cancellations, "double wraps", mixed)


def weighted_dag():
    # D_i = P_i or ... or P_last. The same D_i is used in two different
    # resolutions with (-P_i or +/-Y_i). Resolve Y_i to obtain D_(i+1).
    sizes = [2] * 72 + [4] * 48 + [1] * 8
    n = len(sizes)
    sizes += [1] * n
    dag = []
    uses = Counter()

    def line(atoms, parents=()):
        for parent in parents:
            uses[parent] += 1
        dag.append((frozenset(atoms), parents))
        return len(dag) - 1

    def resolve(a, b, pivot):
        left, right = dag[a][0], dag[b][0]
        check((pivot, 1) in left and (pivot, 0) in right, "bad pivot sign")
        out = (left - {(pivot, 1)}) | (right - {(pivot, 0)})
        check(len(left - out) == len(right - out) == 1, "nonpersistent context")
        return line(out, (a, b))

    spine = [line((i, 1) for i in range(n))]
    branches = []
    for i in range(n):
        y = i + n
        wing = []
        for sign in (1, 0):
            side = line([(i, 0), (y, sign)])
            wing.append(resolve(spine[-1], side, i))
        branches.append(wing)
        spine.append(resolve(*wing, y))
    check(not dag[-1][0] and all(uses[v] == 2 for v in spine[:-1]), "DAG reuse")
    check(all(uses[v] for v in range(len(dag) - 1)), "orphan line")
    # Each P_i is a conjunction of the negations of its own block of bits.
    fixed, charged = set(), set()
    details = []
    for start, z in ((0, 2), (24, 2), (48, 2), (72, 4), (88, 4), (104, 4)):
        def is_live(node):
            return not any(sign and i in fixed for i, sign in dag[node][0])

        live = {len(dag) - 1}
        for v in reversed(range(len(dag))):
            if v in live:
                live.update(p for p in dag[v][1] if is_live(p))
        root = spine[start]
        check(root in live, "unreachable wide clause")
        bucket = {i for i, sign in dag[root][0]
                  if sign and z <= sizes[i] < 2 * z and i not in fixed}
        count = len(bucket)
        w = sum(sizes[i] for i, _ in dag[root][0])
        check(8 * count * z * z >= w, "thin bucket")
        # Count a forward neighborhood, including both arms, once per node.
        radius = count // 2
        neighborhood = {root}
        for j in range(radius):
            i = start + j // 2
            if j % 2 == 0:
                neighborhood.update(branches[i])
            else:
                neighborhood.add(spine[i + 1])
        check(neighborhood <= live, "inactive branch")
        common = bucket.copy()
        mass = 0
        for node in neighborhood:
            alive = {i for i, sign in dag[node][0] if sign and i in bucket}
            common &= alive
            check(2 * len(alive) >= count, "vanishing bucket")
            mass += sum(sizes[i] ** 5 for i in alive)
        check(2 * len(common) >= count, "intersection")
        chosen = min(common)
        fixed.add(chosen)
        removed = {v for v in live if not is_live(v)}
        check(neighborhood <= removed and charged.isdisjoint(removed), "double charge")
        check(Fraction(mass, 1) >= Fraction(count * count * z ** 5, 4),
              "fifth-moment charge")
        charged.update(removed)
        details.append((z, len(neighborhood), mass))
    check({z for z, _, _ in details} == {2, 4}, "single bucket only")
    print("DAG lines", len(dag), "reused premises", n, "charges", details)


def affine_replacement():
    # Two heavy joint column types, two rare coordinates. b-a is forced
    # by a rare bit. The unrestricted prime must remain unchanged.
    for p in (2, 3):
        q = 6 // p
        columns = [(1, 1, 0, 0)] * 6 + [(1, 1, 0, 1)] * 6
        columns += [(0, 1, 1, 0), (0, 0, 0, 1)]
        offsets = (2, 2, 0, 5)
        attained = set()
        changes = 0
        updated = set()
        naive = set()
        for x in product(range(2), repeat=len(columns)):
            a, b, c, d = answers = tuple(
                (t + sum(v * y for v, y in zip(col, x))) % 6
                for t, col in zip(offsets, zip(*columns)))
            attained.add(answers)
            # Project the dense common summand to zero in the p-component.
            def lift(old, value):
                return crt(value, old) if p == 2 else crt(old, value)

            new = (lift(a, 2), lift(b, 2 + c), c, d)
            updated.add(new)
            naive.add((lift(a, 2), lift(b, 2), c, d))
            changes += int(new != answers)
            check(all((v - u) % q == 0 for v, u in zip(new, answers)), "q projection")
            check((new[1] - new[0] - new[2]) % 6 == 0, "mixed relation")
        failed_naive = len(naive - attained)
        check(updated <= attained and changes and failed_naive, "replacement witnesses")
        print("conditioned prime", p, "joint images", len(attained), len(updated),
              "changed inputs", changes, "invalid naive patterns", failed_naive)


def recurrence_offsets():
    # Unanchored connected component. A common multiset is subtracted only
    # from one prime, including a repeated child and a computed child.
    for p in (2, 3):
        changes = checks = 0
        for bits in product(range(2), repeat=7):
            children = bits + (bits[0] | bits[2],)
            anchor = tuple(range(8)) + (2, 5, 7)
            offset = sum(children[i] for i in anchor)
            total = offset
            for i in (7, 7, 3, 1, 3, 3):
                b = children[i]

                def modified(value):
                    return (crt(value - offset, value) if p == 2
                            else crt(value, value - offset))

                old, new = modified(total), modified(total + b)
                changes += int(new != (total + b) % 6)
                for j in range(6):
                    x, z, y = old == j, old == (j - 1) % 6, new == j
                    check(y == ((x and not b) or (z and b)), "offset mux")
                    check((b or x or not y) and (b or not x or y)
                          and (not b or not y or z) and (not b or y or not z),
                          "offset recurrence")
                    checks += 1
                total += b
        check(0 < changes < checks // 6, "unchanged or degenerate gate")
        print("offset prime", p, "checks", checks, "changed gates", changes)


def ternary_batches():
    # Rank two inside F_3^3. The last, discarded prism sees the third direction.
    zero = (0, 0, 0)
    a, b, c, d = (1, 0, 1), (0, 1, 1), (1, 1, 2), (1, 2, 0)
    bases = ((a, b), (c, d), (b, c), (d, a), (b, d), (a, c))
    columns = sum(bases, ())
    rare = (0, 0, 1)
    plane = {(i, j, (i + j) % 3) for i, j in product(range(3), repeat=2)}
    for v, w in bases:
        check({tuple((i * x + j * y) % 3 for x, y in zip(v, w))
               for i, j in product(range(3), repeat=2)} == plane, "slot basis")
    check(rare not in plane, "discarded direction")
    # Compute the actual maximizing dual subspace. Deduplicate spans, including
    # the zero space and the full dual, rather than checking single characters.
    vectors = list(product(range(3), repeat=3))
    spaces = {frozenset([zero])}
    for v in vectors:
        spaces.update(frozenset(tuple((x + t * y) % 3 for x, y in zip(u, v))
                                for u in sub for t in range(3))
                      for sub in tuple(spaces))
    check(len(spaces) == 28, "dual lattice")

    def support(subspace):
        return {i for i, col in enumerate(columns + (rare,))
                if any(sum(x * y for x, y in zip(u, col)) % 3 for u in subspace)}

    # Four slots for the maximization, then use all six available bases.
    best = max(spaces, key=lambda sub: 4 * field_rank(3, sub) - len(support(sub)))
    check(support(best) == {len(columns)} and field_rank(3, best) == 1,
          "rare support trimming")
    check(all(sum(x * y for x, y in zip(v, w)) % 3 == 0
              for v in best for w in plane), "annihilator plane")
    # Each selected change is attainable on its own prism by setting just the
    # first label-1 indicator's vector coefficient and choosing that circulation.
    cycle = next(z for z in prism_circulations() if z[0] == 1)
    totals = Counter()
    for picks in product(range(2), repeat=len(columns)):
        answer = tuple(sum(bit * cycle[0] * col[j] for bit, col in zip(picks, columns))
                       % 3 for j in range(3))
        totals[answer] += 1
    fourier = sum(Fraction(1, 2 ** sum((i * x + j * y) % 3 != 0
                                       for x, y, _ in columns))
                  for i, j in product(range(3), repeat=2) if i or j)
    bound = (1 + Fraction(2, 2 ** len(bases))) ** 2 - 1
    check(set(totals) == plane and 0 < fourier <= bound < 1, "ternary coverage")
    check(all(tuple((u - v) % 3 for u, v in zip(x, y)) in totals
              for x, y in product(plane, repeat=2)), "ternary subtraction")
    print("ternary batch counts", min(totals.values()), max(totals.values()),
          "Fourier sum", fourier, "bound", bound)


def field_rank(p, rows):
    pivots = {}
    for row in rows:
        v = list(row)
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = tuple(a * v[j] % p for a in v)
                break
            v = [(a - v[j] * b) % p for a, b in zip(v, pivots[j])]
    return len(pivots)


def rank_reduction(p):
    # V has a coordinate per four-bit pattern, W is the sum-zero hyperplane.
    # Each pattern projection has rank one on W, total 16 > dim W = 15.
    patterns = list(product(range(2), repeat=4))

    def restrict_basis(vectors, support):
        return [[a if pat in support else 0 for pat, a in zip(patterns, vec)]
                for vec in vectors]

    # Columns for the basis of W are differences from the last unit.
    basis = [[int(i == j) for j in range(15)] + [p - 1] for i in range(15)]
    check(field_rank(p, basis) == 15, "hyperplane")
    check(sum(field_rank(p, restrict_basis(basis, {pat})) for pat in patterns) == 16,
          "rank excess")
    half = {pat for pat in patterns if pat[0]}
    check(field_rank(p, basis + restrict_basis(basis, half)) == 16,
          "the first projector must leave W")
    alive = {pat for pat in patterns if any(pat)}
    ranks = [len(alive)]
    while alive:
        def detected(q):
            return {pat for pat in alive if sum(x * y for x, y in zip(q, pat)) % p}

        q = max(patterns, key=lambda v: len(detected(v)))
        hits = detected(q)
        old_rank = field_rank(p, restrict_basis(basis, alive))
        gain = field_rank(p, restrict_basis(basis, hits))
        check(old_rank == len(alive) and gain == len(hits), "projector image rank")
        check(2 * gain >= old_rank, "rank gain")
        for pat in alive:
            score = sum(x * y for x, y in zip(q, pat))
            check((1 - score ** (p - 1)) % p == int(pat not in hits), "field factor")
        alive -= hits
        ranks.append(len(alive))
    check(len(ranks) > 2 and ranks[-1] == 0, "OR rank iterations")
    print("OR prime", p, "stack ranks", ranks)


def scales():
    cases = Counter()
    for i in range(20):
        for j in range(20 - i):
            rho, sigma = Fraction(i, 20), Fraction(j, 20)
            epsilon = 1 - rho - sigma
            small = sigma <= epsilon / 5
            t = 1 - rho if small else 6 * epsilon / 5
            target = max(epsilon / 5, (epsilon - 2 * sigma) / 3)
            listed = min(sigma, max(target, t - epsilon))
            check(t <= 1 - rho and target + listed == t / 3,
                  "affine parameter balance")
            cases["small" if small else "large"] += 1
            for h in (2, 3, 6):
                power = min((1 - rho) / (3 * h), epsilon / (3 * h - 1))
                check(power >= epsilon / (3 * h) and 3 * h * power <= 1 - rho
                      and (3 * h - 1) * power <= epsilon, "Frege branches")
                cases["cap" if 3 * h * power == 1 - rho else "route"] += 1
    check(len(cases) == 4 and min(cases.values()) > 0, "untested branch")
    rho = sigma = Fraction(2, 3)
    improved = min((1 - rho) / 6, (1 - sigma) / 5)
    check(1 - rho - sigma < 0 and improved == Fraction(1, 18),
          "incidence gain")
    print("exact exponent cases", sorted(cases.items()), "incidence gain", improved)


def main():
    gates()
    weighted_dag()
    affine_replacement()
    recurrence_offsets()
    correction()
    ternary_batches()
    for p in (2, 3):
        rank_reduction(p)
    scales()
    print("seam47s exact checks passed")


if __name__ == "__main__":
    main()
