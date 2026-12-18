"""Finite tests for Seam 46N. All sizes below are counts or exact rationals."""

from fractions import Fraction
from itertools import combinations, permutations, product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def subsets(bits):
    value = bits
    while value:
        yield value
        value = (value - 1) & bits
    yield 0


def indices(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def cells(row):
    return frozenset(enumerate(row))


def rainbow(core, column):
    return len({column[cell] for cell in core}) == len(core)


def join(masks):
    result = 0
    for mask in masks:
        result |= mask
    return result


def pools(rows, r, t, minimum):
    """Exhaust all pools once. A receiving row need not lie in its pool."""
    selected = list(map(cells, rows))
    candidates = []
    for group in range(1, 1 << len(rows)):
        ids = list(indices(group))
        if len(ids) < minimum:
            continue
        common = frozenset.intersection(*(selected[i] for i in ids))
        for size in range(min(t, len(common) + 1)):
            for word in combinations(sorted(common), size):
                core = frozenset(word)
                residuals = [selected[i] - core for i in ids]
                counts = {}
                for part in residuals:
                    for width in range(1, len(part) + 1):
                        for pattern in combinations(sorted(part), width):
                            counts[pattern] = counts.get(pattern, 0) + 1
                if all(count * r ** len(pat) <= len(ids) for pat, count in counts.items()):
                    domain = sum(1 << i for i, row in enumerate(selected) if core <= row)
                    candidates.append((core, group, domain))
    candidates.sort(key=lambda entry: (len(entry[0]), sorted(entry[0]), entry[1]))
    operations = []
    for mask in range(1 << len(rows)):
        proposed = {}
        for core, group, domain in candidates:
            if group & ~mask:
                continue
            for i in indices(domain & mask):
                proposed.setdefault(i, (core, group))
        operations.append((sum(1 << i for i in proposed), proposed))
    return operations


def test_spread():
    rows = list(product(range(3), repeat=2))
    size = len(rows)
    full = (1 << size) - 1
    prefix_count = 0
    positive = 0
    for t in (1, 2):
        ops = pools(rows, 2, t, 2 * 3 ** (2 - t))
        limit = 2 ** t * 3 ** (2 - t)
        for mask, (offered, _) in enumerate(ops):
            check((mask ^ offered).bit_count() <= limit, "set seed bound")
            check(ops[offered][0] == offered, "idempotence")
            for i in indices(full ^ mask):
                check(not offered & ~ops[mask | (1 << i)][0], "monotonicity")
            positive += int(0 < offered < mask)
        # Exhaust prefix orders using subset DP, counting each permutation once.
        states = [{0: 1}] + [{} for _ in range(full)]
        for mask in range(1, full + 1):
            for i in indices(mask):
                lost = int(not (ops[mask][0] & (1 << i)))
                for value, count in states[mask ^ (1 << i)].items():
                    new = value + lost
                    states[mask][new] = states[mask].get(new, 0) + count
        check(max(states[full]) <= limit < size, "nontrivial prefix bound")
        check(sum(states[full].values()) == 362880, "prefix count")
        prefix_count += sum(states[full].values())
    check(positive > 0, "need partial operations")
    print("spread: set operations", 2 * (full + 1), "prefix orders by DP", prefix_count)


def test_layers():
    # Two cells fixed, two tail values per rectangle. Opposite prefix colors
    # force two distinct answers. Equal colors allow one answer on every slice.
    d = 6
    rowsets = [{(0, 0, 2 * i + j) for j in (0, 1)} for i in range(d)]
    columns = {}
    core = frozenset(((0, 0), (1, 0)))
    for i, rowset in enumerate(rowsets):
        ops = pools(sorted(rowset), 2, 3, 2)
        check(ops[3][0] == 3 and all(value == (core, 3) for value in ops[3][1].values()),
              "fixed witness pool")
        for a, b in product(range(2), repeat=2):
            col = {(0, 0): a, (1, 0): b}
            col.update({(2, j): (i + j) % 2 for j in range(2 * d)})
            for j in range(3):
                col[0, 1 + j] = (i >> j) & 1
            columns[i, a, b] = col
    hard = {}
    for i, rows in enumerate(rowsets):
        hard[i] = []
        for key, col in columns.items():
            if key[0] != i:
                continue
            common = set.intersection(*(answers(row, col) for row in rows))
            check(bool(common) == (not rainbow(core, col)), "hardness versus soft proposal")
            if not common:
                hard[i].append(key)
        check(0 < len(hard[i]) < 4, "hard mask must remove nonempty columns")
    count = chain_pairs = crosses = restored = 0
    for order in permutations(range(d)):
        # A common dyadic depth with one interval pair per index.
        def inside(row, col):
            return 8 * row + 1 < 8 * col + 6 and 8 * order[row] + 1 < 8 * order[col] + 6

        triples = [triple for triple in combinations(range(d), 3)
                   if all(order[x] > order[y] for x, y in combinations(triple, 2))]
        omitted = {idx for triple in triples for idx in triple}
        keep = sorted(set(range(d)) - omitted)
        if not triples or not any(inside(x, y) for x, y in combinations(keep, 2)):
            continue
        rank = {}
        for i in keep:
            rank[i] = 1 + max((rank[j] for j in keep if j < i and order[j] > order[i]),
                              default=0)
        check(0 < max(rank.values()) <= 2, "retained width")
        actual = 0
        for x, y in combinations(keep, 2):
            if rank[x] == rank[y]:
                check(inside(x, y) and not inside(y, x), "chain orientation")
                actual += 1
                for col in columns:
                    if col[0] == y and col not in hard[y]:
                        check(inside(x, col[0]), "restored soft column")
                        restored += 1
        if not actual:
            continue
        for triple in triples:
            for x, y in permutations(triple, 2):
                for key in hard[y]:
                    check(inside(x, x) and not inside(x, key[0]), "induced off-diagonal")
                    crosses += 1
        chain_pairs += actual
        count += 1
    check(count and chain_pairs and restored and crosses, "nonempty retained/omitted tests")
    print("layers: mixed permutations", count, "retained chain pairs", chain_pairs,
          "restored soft incidences", restored, "directed hard crosses", crosses)


def test_equality():
    # A missing block is represented by label 3. Blocks are restricted to A.
    full = 31
    families = {tuple(sum(1 << i for i, v in enumerate(word) if v == color)
                      for color in range(4)) for word in product(range(3), repeat=5)}
    counts = [0] * 4
    for left in sorted(families):
        for right in sorted(families):
            used = {}
            for x, y in product(left, right):
                if (x | y) != full:
                    continue
                if x == full:
                    mode, routed = 0, (full, 0)
                elif y == full:
                    mode, routed = 1, (0, full)
                else:
                    mode = 2 if x & 1 else 3
                    routed = (x, y & ~x)
                    first, second = (left, right) if mode == 2 else (right, left)
                    primary = next(piece for piece in first if piece & 1)
                    outside = (full ^ primary) & -(full ^ primary)
                    other = next(piece for piece in second if piece & outside)
                    check((primary, other) == ((x, y) if mode == 2 else (y, x)),
                          "reconstruction of both used blocks")
                check(used.setdefault(mode, routed) == routed, "ambiguous mode")
                counts[mode] += 1
    check(min(counts) > 0, "all four modes used")
    print("equality: covering label pairs per mode", *counts)


def answers(row, col):
    return {(i, row[i], j, row[j], col[i, row[i]])
            for i, j in combinations(range(len(row)), 2)
            if col[i, row[i]] == col[j, row[j]]}


def test_cancellation():
    rows = list(product(range(2), repeat=3))
    ops = pools(rows, 2, 3, 2)
    counts = [0, 0, 0]
    sibling_help = private = erased = 0
    for word in product(range(2), repeat=6):
        col = dict(zip(product(range(3), range(2)), word))
        valid_pairs = {}
        for i, row in enumerate(rows):
            for ans in answers(row, col):
                valid_pairs[ans] = valid_pairs.get(ans, 0) | (1 << i)
        public = [0] + sorted(set(valid_pairs.values()))
        valid = [all(not rainbow(core, col) for core, _ in data.values())
                 for _, data in ops]
        # Test actual pair maps for the sibling and the public choice.
        # Toy tolerance one, so check the auxiliary seed count explicitly.
        for sibling in public:
            for hole in range(256):
                base = [hole & ~(sibling | entry) for entry in public]
                candidates = [(part & ~blanket, blanket) for blanket in (0, 1)
                              for part in base]
                simple = [blanket for part, blanket in candidates if part.bit_count() <= 1]
                aux = [blanket for part, blanket in candidates if valid[part]
                       and (part ^ ops[part][0]).bit_count() <= 1]
                if simple:
                    counts[0] += 1
                    sibling_help += int(all((hole & ~(entry | 1)).bit_count() > 1 for entry in public))
                elif aux:
                    counts[1] += 1
                else:
                    counts[2] += 1
                    for part, blanket in candidates:
                        check(part.bit_count() > 1 and not part & (sibling | blanket),
                              "private residual")
                        if (part ^ ops[part][0]).bit_count() <= 1:
                            check(any(rainbow(core, col) and not group & ~part
                                      for core, group in ops[part][1].values()), "hole witness")
                            private += 1
                if simple or aux:
                    transmitted = (simple or aux)[0]
                    erased += int(transmitted != 0)
                    check(any(part.bit_count() <= 1 or
                              (valid[part] and (part ^ ops[part][0]).bit_count() <= 1)
                              for part, blanket in candidates if blanket == transmitted),
                          "cancellation uses only the selected erasure")
    check(min(counts) > 0 and private and sibling_help and erased, "all cancellation regimes")
    print("cancellation: direct, auxiliary, live", *counts, "sibling changes", sibling_help,
          "nonempty erasures", erased, "private witness tests", private)


def test_greedy():
    # Five disjoint three-cell rows with two colors. Each equality pattern
    # occurs twice among the eight colorings, so the 4**5 atoms are uniform.
    pairs = list(combinations(range(3), 2))
    words = [tuple(i for i, (a, b) in enumerate(pairs) if word[a] == word[b])
             for word in product(range(2), repeat=3)]
    patterns = sorted(set(words))
    check(len(patterns) == 4 and all(words.count(v) == 2 for v in patterns),
          "uniform binary equality patterns")
    atoms = list(product(patterns, repeat=5))
    full = (1 << len(atoms)) - 1
    trials = [[sum(1 << i for i, atom in enumerate(atoms) if pair in atom[row])
               for pair in range(3)] + [full] for row in range(5)]
    # A valid label must be a pair because smaller labels never repeat.
    # The digit 3 omits a row. Test all partial maps with at most one miss.
    domain = []
    for word in product(range(4), repeat=5):
        if word.count(3) > 1:
            continue
        win = full
        for row, pair in enumerate(word):
            win &= trials[row][pair]
        domain.append(win)
    check(len(domain) == 3 ** 5 + 5 * 3 ** 4, "partial map count")
    gains = []
    live = full
    for _ in range(8):
        best = max(domain, key=lambda win: (win & live).bit_count())
        gains.append((live & best).bit_count())
        live &= ~best
    check(gains == sorted(gains, reverse=True) and gains[-1] > 0, "greedy gains")
    check(0 < live.bit_count() < full.bit_count(), "live and canceled outcomes")
    check(max((live & win).bit_count() for win in domain) * 8 <= len(atoms), "before selection")
    # Two equally likely observed data values. Selection can depend on hidden
    # colors. One conditional event is large and the other is intentionally rare.
    selected = [live & sum(1 << i for i in range(len(atoms)) if i % 4 != 1), live & -live]
    discarded = 0
    checked = 0
    for event in selected:
        prob = Fraction(event.bit_count(), len(atoms))
        if prob < Fraction(1, 4):
            discarded += prob / 2
            continue
        for win in domain:
            check(Fraction((event & win).bit_count(), event.bit_count()) <= Fraction(1, 8) / prob
                  <= Fraction(1, 2), "after selection")
            checked += 1
    check(0 < discarded <= Fraction(1, 4) and checked == len(domain), "both selection regimes")
    print("greedy: atoms", len(atoms), "maps", checked, "live atoms", live.bit_count(),
          "discarded joint mass", discarded)


def test_cone():
    # Two different paths use vertex 2. At their shared child they request
    # disjoint portions, so repeated cost must not duplicate the seed set.
    children = {2: (0, 1), 3: (2, 0), 4: (2, 1), 5: (3, 4)}
    routes = {2: (15, 240), 3: (3, 12), 4: (48, 192), 5: (15, 240)}
    domain = {v: join(routes[v]) for v in children}
    total = shared = changed = 0
    for bits in range(256):
        live = {v: ((bits >> (2 * (v - 2))) & 3) for v in children}
        for zero, one in product((0, 1, 7, 15), (0, 16, 112, 240)):
            holes = {0: zero, 1: one}
            actual = {}
            seeds = {}
            # Fixed tiny erasures on canceled edges. The decoder sees only
            # the chosen index.
            picked = {v: ((zero ^ one ^ v) & 3) & ~live[v] for v in children}
            erasures = {}
            for v, pair in children.items():
                inherited = join(holes[w] & routes[v][i] for i, w in enumerate(pair)
                                 if live[v] & (1 << i))
                erasures[v] = join(routes[v][i] & -routes[v][i] for i in indices(picked[v]))
                inherited |= erasures[v]
                available = domain[v] & ~inherited
                seed = available & -available
                seeds[v] = seed
                actual[v] = inherited
                holes[v] = inherited | seed
            check(not join(holes.values()) & ~join([zero, one, *seeds.values(), *erasures.values()]),
                  "union charge on shared DAG")
            seen = set()
            visits = []
            code = []

            def encode(v):
                visits.append(v)
                if v in seen or v < 2:
                    return
                seen.add(v)
                code.append((live[v], picked[v]))
                for i in indices(live[v]):
                    encode(children[v][i])

            encode(5)
            stream = iter(code)
            decoded = {0: zero, 1: one}

            def recover(v):
                if v not in decoded:
                    flags, chosen = next(stream)
                    inherited = join(routes[v][i] & recover(children[v][i])
                                     for i in indices(flags))
                    inherited |= join(routes[v][i] & -routes[v][i] for i in indices(chosen))
                    available = domain[v] & ~inherited
                    decoded[v] = inherited | (available & -available)
                return decoded[v]

            check(recover(5) == holes[5] and next(stream, None) is None, "live-cone decoder")
            shared += int(visits.count(2) == 2)
            changed += int(actual[5] != 0 and holes[5] != actual[5])
            total += 1
    check(shared > 0 and changed > 0, "shared paths and fresh losses")
    print("cone: runs", total, "double visits to one encoded child", shared)


def test_promise():
    # q=4, k=5, d=2, c=2, n=8, b=1, m=128. This is a small structural test.
    n = 8
    codes = list(product(range(2), repeat=4))
    row_key = {}
    tags = {}
    groups = {}
    for code in codes:
        a, b, u, v = code
        tags[code] = {}
        for i in range(n):
            bulk = (a, b, u, v, i)
            band = [bulk]
            for z in range(n):
                tag = (a, b, 64 + (2 * u + v) * n + i, 64 + i, 64 + z)
                tags[code][i, z] = tag
                band.append(tag)
            groups[code, i] = band
            for row in band:
                check(row not in row_key, "code or band ambiguity")
                row_key[row] = (code, i)
    all_rows = sorted(row_key)
    check(len(all_rows) == 16 * (n + n ** 2), "promise domain")
    cols = {}
    for code in codes:
        for bits in product(range(2), repeat=2):
            col = {(i, v): (i + v) % 4 for i, v in product(range(5), range(128))}
            for i, goal in enumerate((0, 1, 0, 0)):
                col[i, 0] = goal if code[i] == 0 else (goal + 1) % 4
                col[i, 1] = goal
                check(next(x for x in range(2) if col[i, x] == goal) == code[i], "first cell")
            col[0, 2], col[0, 3] = (2 * bit for bit in bits)
            cols[code, bits] = col
    fallback = {cell: 0 for cell in next(iter(cols.values()))}
    zero = codes[0]
    check(1 not in [fallback[1, j] for j in range(2)], "fallback search must fail")
    fallback_answer = (0, 0, 1, 0, 0)
    for i in range(n):
        check(all(fallback_answer in answers(row, fallback) for row in groups[zero, i]),
              "actual soft column")
    tuples = {code: set() for code in codes}
    directed = splits = hard = switch_checks = 0
    for (code, bits), col in cols.items():
        lengths = []
        for stage, bit in enumerate(bits):
            left = 3 * stage
            middle = left + 1 + bit
            stop = left + 3
            for start, boundary in ((left, middle), (middle, stop)):
                lengths.append(n - start)
                before = {row for row in all_rows if (code, start) <= row_key[row] < (code, n)}
                retiring = {row for row in all_rows if (code, start) <= row_key[row] < (code, boundary)}
                after = {row for row in all_rows if (code, boundary) <= row_key[row] < (code, n)}
                check(before == retiring | after and retiring and after and not retiring & after,
                      "private split rows")
                check(all(answers(row, col) for row in before), "total on permitted rows")
                reps = [tags[code][i, i] for i in range(start, n)]
                lists = [answers(row, col) for row in reps]
                check(len(lists) >= 2 and all(not a & b for a, b in combinations(lists, 2)),
                      "hard matching")
                for other in codes:
                    sample = groups[other, n - 1]
                    check(all((row in before) == (other == code) for row in sample),
                          "both directed crosses of code blocks")
                    directed += int(other != code)
                splits += 1
                hard += 1
        tuples[code].add(tuple(lengths))
        # Equality switching between the two stages. Each row uses one continuation.
        for state in range(2):
            channel = state ^ bits[0]
            remain = {i for i in range(2, n) if i % 2 == channel}
            cont = [{i for i in range(2, n) if i % 2 == (u ^ bits[1])} for u in range(2)]
            check(sum(remain <= child for child in cont) == 1 and len(remain) >= 2,
                  "equality switch")
            switch_checks += 1
    check(all(len(t) == 4 for t in tuples.values()), "joint slice entropy")
    check(len(cols) == 64 and hard == 256 and splits == hard, "useful columns and splits")
    for code in codes:
        partition = []
        for shift in range(n):
            matching = [tags[code][i, (i + shift) % n] for i in range(n)]
            for place in range(2, 5):
                check(len({row[place] for row in matching}) == n, "fresh cells in matching")
            partition.extend(matching)
        check(len(set(partition)) == n ** 2, "matching partition")
        for place in range(2, 5):
            check(len({row[place] for row in partition}) == n < 9, "tag spread obstruction")
            bulk_values = {groups[code, i][0][place] for i in range(n)}
            check(not bulk_values & {row[place] for row in partition}, "tag isolation")
    # Given a fixed prefix, enumerate the independent one-row color choices.
    probs = []
    for i, j in combinations(range(5), 2):
        wins = sum(word[i] == word[j] for word in ((0, 1) + tail
                   for tail in product(range(4), repeat=3)))
        probs.append(Fraction(wins, 4 ** 3))
    check(max(probs) == Fraction(1, 4) and min(probs) == 0, "pair probability")
    check(8 * max(probs) ** (n // 2) == Fraction(1, 32), "small menu bound")
    print("promise: good columns", len(cols), "nonempty easy fallback", 1,
          "private splits", splits, "directed crosses", directed,
          "switch checks", switch_checks, "eight-map upper bound", Fraction(1, 32))


def budgets():
    # Store binary logarithms of huge powers. A headroom comparison in bits
    # below uses upper bounds for counts, never materializing q**q.
    cases = 0
    for ell, a in product((64, 96, 128), (16, 20, 32)):
        q = 1 << ell
        k = q + 1
        H = ell + 1
        m = q ** a
        r = m // q
        p = (r // 64) // ((1 << 18) * q ** 2 * H)
        h = p // 1024
        s = q // (8 * a)
        j = 3 * q // 16
        d = 3 * s // 4
        c = 2 * q * ell
        n = 1 << ((m // (16 * c * c)).bit_length() - 1)
        log_x = a * k * ell
        depth = log_x + 2
        log_l_upper = (s * ell + 3) // 4
        log_m_lower = s * ell // 2 - 1
        log_m_upper = (s * ell + 1) // 2
        log_r = (a - 1) * ell
        log_es = log_r - a * s * ell - 3
        log_lam_lower = log_es - 2 - log_l_upper
        check(64 * h + 10 < p // 2 and log_l_upper + k.bit_length() + 10 < log_m_lower,
              "probability and library budgets")
        check(16 * log_x < h and 64 * ((depth - 1).bit_length()) < 128 * ell,
              "overhead bounds")
        check((6 - a) * k * ell <= log_r - a * (k // 2) * ell - 4,
              "checked supplementary seeds")
        check(c * c * n <= m // 16 and n // 4 > h and n // 4 > p, "independent stages")
        check(n ** 3 > r * m and n ** 3 < 1 << (10 * a * ell), "polynomial loss comparison")
        check(3 * a < (a - 1) * k and 2 * h < n * ell, "erasure and copy bounds")
        check((d + 3) * a * ell + k + log_r < a * s * ell, "bulk thickness")
        check(7 * (d + 2) * ell + 1 < -log_es and d * ell > log_m_upper,
              "column thickness and code count")
        for width in (1, 2, s // 16):
            log_g_upper = 0 if width == 1 else width * (depth - 1).bit_length()
            check(8 * log_g_upper <= s * ell, "layers for wider tests")
            check(log_l_upper + log_g_upper + log_m_upper + 3 < s * ell, "common marks")
            check(log_g_upper - j * ell + 1 <= log_lam_lower, "soft seed bound")
            check(log_l_upper - q // 4 * ell + 2 <= log_es, "local hole bound")
            check(8 * log_l_upper + 20 * width * depth < h, "catalog overhead")
            check(h // (100 * (log_l_upper + width * depth + 2)) > 1, "positive cone size")
            for t in (q // 4, k // 2, k):
                check(a * (t - s - j) * ell > 3 + log_l_upper + k, "subblock class threshold")
                check(log_r - t * a * ell - 3 < log_lam_lower - 1, "two thicknesses")
                if t <= k // 2:
                    u = 7 * t // 4
                    check(u < k and (a - 6) * u > a * t, "large private pool parameters")
                cases += 1
    print("budgets: exponent cases", cases, "binary exponents of q", 64, 96, 128)


def main():
    test_spread()
    test_layers()
    test_equality()
    test_cancellation()
    test_greedy()
    test_cone()
    test_promise()
    budgets()
    print("PASS seam 46N")


if __name__ == "__main__":
    main()
