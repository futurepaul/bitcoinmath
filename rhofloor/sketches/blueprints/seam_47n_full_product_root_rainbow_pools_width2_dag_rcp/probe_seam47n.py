"""Exact finite checks for Seam 47N. No randomness or external packages."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


# Each row has one common cell and two independently chosen residual cells.
# The two residual alphabets are disjoint. B is 3-spread off the common cell.
ROWS = tuple((0, 1 + i, 4 + j) for i, j in product(range(3), repeat=2))
FULL = (1 << len(ROWS)) - 1
CELLS = tuple(sum(1 << c for c in row) for row in ROWS)


def spread(pool, core, rate):
    counts = {}
    size = pool.bit_count()
    for x in bits(pool):
        if core & ~CELLS[x]:
            return False
        extra = CELLS[x] & ~core
        pat = extra
        while pat:
            counts[pat] = counts.get(pat, 0) + 1
            pat = (pat - 1) & extra
    return all(n * rate ** pat.bit_count() <= size for pat, n in counts.items())


def row_test():
    check(spread(FULL, 1, 3), "relative universe")
    by_scale = {}
    qualified = 0
    seed_counts = []
    for scale in (1, 2):
        cores = [1] + ([1 | (1 << c) for c in range(1, 7)] if scale == 2 else [])
        witnesses = []
        for core in cores:
            for pool in range(1, FULL + 1):
                if pool.bit_count() * 3**scale >= 2 * 9 and spread(pool, core, 2):
                    witnesses.append((core, pool))
        qualified += len(witnesses)
        table = []
        total_seeds = 0
        for available in range(FULL + 1):
            eligible = {c for c, pool in witnesses if pool & ~available == 0}
            seeds = sum(1 << x for x in bits(available)
                        if not any(c & ~CELLS[x] == 0 for c in eligible))
            check(seeds.bit_count() * 3**scale <= 9 * 2**scale, "seed bound")
            table.append(seeds)
            total_seeds += seeds.bit_count()
        by_scale[scale] = tuple(table)
        seed_counts.append(total_seeds)
    check(min(seed_counts) > 0 and qualified > 0, "nonempty row tests")
    print("relative row sets", 2 * (FULL + 1), "core-pool witnesses", qualified,
          "seed incidences by scale", *seed_counts)
    return by_scale


def chain_test(seeds):
    # 3 -> 1,2 -> 0. Bags (0,3), (1), (2). Terminal supplements may
    # cover rows outside 0 at the middle vertices. Only marks matter here.
    paths = ((0, 3), (0, 3, 1), (0, 3, 2), (0, 3))
    levels = (1, 2, 2, 1)
    trials = deep = ignored = shared = 0
    for bottom in range(0, FULL + 1, 5):
        for left in range(1, FULL):
            right = FULL ^ left
            slices = (bottom, left, right, FULL)
            mark = seeds[1][bottom]
            global_seeds = (mark, seeds[2][left & ~mark],
                            seeds[2][right & ~mark], seeds[1][FULL & ~mark])
            for v, path in enumerate(paths):
                # The decoder receives only this chain and topological order.
                local = [(x, levels[x], slices[x]) for x in sorted(path) if x <= v]
                saved = []
                for x, level, domain in local:
                    forbidden = 0
                    for earlier_level, loss in saved:
                        if earlier_level <= level:
                            forbidden |= loss
                    saved.append((level, seeds[level][domain & ~forbidden]))
                check(saved[-1][1] == global_seeds[v], "chain decoding")
            loss_left = global_seeds[1]
            loss_right = global_seeds[2]
            covered = (left & ~(mark | loss_left)) | (right & ~(mark | loss_right))
            missing = FULL & ~mark & ~covered
            check(missing == loss_left | loss_right, "exact deep loss")
            check(missing.bit_count() <= 2 * 4, "sum of finer tolerances")
            shared += int(bool(mark & left) and bool(mark & right))
            deep += int(bool(missing))
            ignored += int(bool(missing) and 4 * missing.bit_count() < (FULL & ~mark).bit_count())
            trials += 1
    check(0 < ignored <= deep and 0 < shared < trials, "proper chain cases")
    print("diamond chain trials", trials, "both branches see shallow marks", shared,
          "nonempty deep losses", deep, "positive losses below one quarter", ignored)


def cancellation_test(seeds):
    # External terminals are valid pair maps, computed independently per row.
    # Internal domains come from the relative row table. In this scaled
    # test the parent tolerance is one row. We verify transmission of sets,
    # without assuming validity of internal proposed cores.
    trials = canceled = live = sibling_help = skipped = decoded = 0
    partial = 0
    for word in range(128):
        colors = tuple((word >> c) & 1 for c in range(7))
        valid_pairs = [tuple(pair for pair in combinations(row, 2)
                             if colors[pair[0]] == colors[pair[1]]) for row in ROWS]
        check(all(valid_pairs), "pair answer available")
        public = [sum(1 << x for x, pairs in enumerate(valid_pairs) if pair in pairs)
                  for pair in combinations(range(7), 2)]
        for split in range(1, FULL, 11):
            bottom = ((split * 53) ^ (word * 7)) & FULL
            # Source 0 is covered by terminal offers on its whole slice.
            slices = (bottom, split, FULL ^ split, FULL)
            terminals = ((split & ~bottom) | (split & bottom & word),
                         ((FULL ^ split) & ~bottom) | ((FULL ^ split) & bottom & (word << 2)))
            domains = [bottom & ~seeds[1][bottom]]
            records = [0]
            wire = {}
            for v in (1, 2, 3):
                if v == 3:
                    kids = (1, 2)
                    obligations = (slices[1], slices[2])
                    offers = (domains[1], domains[2])
                else:
                    kids = (0, None)
                    obligations = (slices[v] & bottom, slices[v] & ~bottom)
                    offers = (domains[0], terminals[v - 1])
                    if slices[v] & ~bottom and not (slices[v] & ~terminals[v - 1]):
                        obligations = (0, slices[v])
                record = 0
                outgoing = []
                for i, routed in enumerate(obligations):
                    own_loss = routed & ~offers[i]
                    target = own_loss & ~offers[1 - i]
                    witness = next((mask for mask in public
                                    if (target & ~mask).bit_count() <= 1), None)
                    if witness is None:
                        live += 1
                        check(kids[i] is not None, "external terminal cannot transmit")
                        record |= own_loss
                        outgoing.append((i, kids[i]))
                    else:
                        canceled += 1
                        check((routed & ~(offers[0] | offers[1] | witness)).bit_count() <= 1,
                              "actual cancellation coverage")
                        partial += int(target.bit_count() > 1 and bool(target & ~witness))
                        sibling_help += int(all((own_loss & ~f).bit_count() > 1 for f in public))
                records.append(record)
                available = slices[v] & ~record
                domains.append(available & ~seeds[1][available])
                wire[v] = tuple(outgoing)

            def decode(start, slice_table, edges):
                # No colors, witness indices, domains, terminal maps or sibling
                # records as input. Compute from the actual live subtable.
                seen = set()

                @lru_cache(None)
                def visit(v):
                    seen.add(v)
                    inherited = 0
                    for side, u in edges.get(v, ()):
                        route = (slice_table[side + 1] if v == 3
                                 else slice_table[v] & slice_table[0])
                        known, _ = visit(u)
                        inherited |= route & ~known
                    rest = slice_table[v] & ~inherited
                    return rest ^ seeds[1][rest], inherited

                return visit(start), seen

            for start in (1, 2, 3):
                reachable = {start}
                for v in (3, 2, 1):
                    if v in reachable:
                        reachable.update(u for _, u in wire[v])
                cut = {v: wire[v] for v in reachable if v in wire}
                result, seen = decode(start, slices, cut)
                check(seen == reachable, "only transmitted dependencies")
                check(result == (domains[start], records[start]), "independent decoding")
                decoded += 1
                skipped += int(start == 3 and len(seen) < 4)
            trials += 1
    check(min(partial, canceled, sibling_help, live, skipped) > 0, "cancellation variation")
    check(skipped < trials, "full cone occurs")
    print("cancellation diamonds", trials, "route tests canceled", canceled, "live", live,
          "useful one-miss witnesses", partial, "sibling-essential cancellations", sibling_help,
          "decoded records", decoded, "root tables skipping vertices", skipped)


def greedy_test():
    # Fifteen disjoint q=2 rows with words 001 and 010, hence exactly one
    # possible valid pair in each state. A one-omission map gives a cube edge,
    # a complete map gives a singleton. Other labels never succeed.
    rows = 15
    size = 1 << rows
    words = ((0, 0, 1), (0, 1, 0))
    pairs = [tuple(pair for pair in combinations(range(3), 2) if w[pair[0]] == w[pair[1]])
             for w in words]
    check(pairs == [((0, 1),), ((0, 2),)], "unique states")
    remaining = bytearray([1]) * size
    picks = 1 << 12
    for i in range(picks):
        # Each chosen edge reaches the maximum possible gain of two columns.
        check(remaining[2 * i] + remaining[2 * i + 1] == 2, "greedy maximizer")
        remaining[2 * i] = remaining[2 * i + 1] = 0
    check(sum(remaining) == size - 2 * picks, "residual size")
    start = 2 * picks
    lengths = (16, 128, 8192)
    maxima = [0] * len(lengths)
    count = best = 0
    for col in range(size):
        for bit in range(-1, rows):
            if bit >= 0 and (col >> bit) & 1:
                continue
            other = col ^ (1 << bit) if bit >= 0 else None
            gain = remaining[col] + (remaining[other] if other is not None else 0)
            best = max(best, gain)
            for i, length in enumerate(lengths):
                valid = int(start <= col < start + length)
                if other is not None:
                    valid += int(start <= other < start + length)
                maxima[i] = max(maxima[i], valid)
            count += 1
    check(count == size + rows * (size // 2), "all maps with positive validity")
    check(0 < Fraction(best, size) <= Fraction(1, picks), "greedy tail")
    probs = tuple(Fraction(x, n) for x, n in zip(maxima, lengths))
    check(Fraction(lengths[0], size) < Fraction(1, 256) == Fraction(lengths[1], size)
          < Fraction(lengths[2], size), "selection threshold crossed")
    check(probs[0] > Fraction(1, 16) >= max(probs[1:]), "discard really matters")
    print("greedy choices", picks, "potentially valid maps", count, "max tail", Fraction(best, size),
          "max conditional below/at/above cutoff", *(str(p) for p in probs))



def grid_test():
    # Full row ranks for q=4, m=8, k=5, z=1. Each column is represented
    # by its entrance code. The open boundary is deliberately not solved.
    q, m, k = 4, 8, 5
    r = m // q
    per_code = m**k // q
    band_size = per_code // 4
    universe = (1 << m**k) - 1
    spread_patterns = 0
    for subset in range(1, 1 << k):
        support = (r, m // 4, m, m, m)
        denom = 1
        for i in bits(subset):
            denom *= support[i]
        check(denom >= r**subset.bit_count(), "ordinary band spread")
        spread_patterns += 1
    check(band_size >= m * m, "star capacity")
    by_code = []
    entrance = 0
    routes = 0
    for code in range(q):
        base = code * per_code
        # Order 1,2,star,0, so the entrance includes exactly one star row.
        band = {j: ((1 << band_size) - 1) << (base + i * band_size)
                for i, j in enumerate((1, 2, 3, 0))}
        grid = {}
        for i, j in product(range(m), repeat=2):
            omitted = (i - j) % 3
            ordinary = sum(band[t] for t in range(3) if t != omitted)
            extra = ((1 << (1 + m*i + j)) - 1) << (base + 2 * band_size)
            grid[i, j] = ordinary | extra
        check(len(set(grid.values())) == m*m, "distinct grid slices")
        lower = (1 << base) - 1
        upper = universe ^ ((1 << (base + 2*band_size + 1)) - 1)
        check(lower + upper + grid[0, 0] == universe, "full entrance partition")
        entrance += (lower | upper | grid[0, 0]).bit_count()
        for i, j in product(range(m - 1), repeat=2):
            current = grid[i, j]
            one, two = grid[i+1, j], grid[i, j+1]
            check(current & ~(one | two) == 0, "grid coverage")
            for child, other in ((one, two), (two, one)):
                private = current & child & ~other
                check(any(private == band[t] for t in range(3)), "private ordinary band")
                routes += 1
        by_code.append(grid)
    off = 0
    for code, grid in enumerate(by_code):
        for other, off_grid in enumerate(by_code):
            if other == code:
                continue
            for position, domain in grid.items():
                check(not (domain & off_grid[position]), "off-code exclusion")
                off += 1
    check(entrance == q * m**k, "all row/code pairs")
    print("open grid entrance row/code pairs", entrance, "private routes", routes,
          "directed off-code checks", off, "spread position subsets", spread_patterns)


def separator_test():
    # Tree decompositions with bag i equal to {i, parent(i), grandparent(i)}
    # (when those ancestors exist). Use the full clique in every bag.
    trials = cuts = nontrivial = 0
    for choices in product(*(range(i) for i in range(1, 8))):
        parent = (-1,) + choices
        bags = []
        for v in range(8):
            anc = {v}
            if parent[v] >= 0:
                anc.add(parent[v])
                if parent[parent[v]] >= 0:
                    anc.add(parent[parent[v]])
            bags.append(anc)
        adj = [set() for _ in bags]
        for bag in bags:
            for v in bag:
                adj[v].update(bag - {v})
        for factor in (2, 3, 4, 8):
            saved = {}
            selected = []

            def solve(vertices, chain):
                weights = [int(v in vertices) for v in range(8)]
                cut = set()
                chosen = 0
                for v in reversed(range(8)):
                    if weights[v] * factor >= len(vertices):
                        cut.update(bags[v] & vertices)
                        chosen += 1
                    elif v:
                        weights[parent[v]] += weights[v]
                check(0 < chosen <= factor and len(cut) <= 3 * factor, "separator cost")
                selected.append(chosen)
                new_chain = chain + (frozenset(cut),)
                for v in cut:
                    saved[v] = new_chain
                rest = vertices - cut
                while rest:
                    front = {rest.pop()}
                    comp = set()
                    while front:
                        v = front.pop()
                        comp.add(v)
                        more = adj[v] & rest
                        rest -= more
                        front |= more
                    check(len(comp) * factor < len(vertices), "strict reduction")
                    solve(comp, new_chain)

            solve(set(range(8)), ())
            check(len(saved) == 8, "partition")
            depth = 1
            while factor**depth < 8:
                depth += 1
            for x in range(8):
                check(len(saved[x]) <= depth, "height")
                check(sum(map(len, saved[x])) <= 3 * depth * factor, "load")
                for y in adj[x]:
                    n = min(len(saved[x]), len(saved[y]))
                    check(saved[x][:n] == saved[y][:n], "comparable endpoints")
            cuts += sum(selected)
            nontrivial += int(len(selected) > 1)
            trials += 1
    check(0 < nontrivial < trials, "both single and recursive separators")
    print("tree decomposition/factor trials", trials, "selected decomposition bags", cuts,
          "recursive trials", nontrivial)


def clog(n):
    return (n - 1).bit_length()


def parameter_test():
    # Represent q powers by exponents. No construction of X, Y or M.
    cases = transitions = relative = whole = 0
    for power, a in product((64, 96, 128), (16, 24, 32)):
        q = 1 << power
        m = q**a
        k = q + 1
        H = power + 1
        r = m // q
        p = (r // 64) // ((1 << 18) * q * q * H)
        h = p // 1024
        log_x = a * power * k
        g = (log_x + 2)**2
        for variant in ("max-depth", "linear-z"):
            root = 1 << (power // 2)
            z = root if variant == "max-depth" else q // (8 * a * (2 * a)**4)
            check(z >= root, "starting scale")
            levels = [z]
            while 8 * a * (2 * a)**2 * levels[-1] <= q:
                levels.append(levels[-1] * 2 * a)
            j = levels[-1] * 2 * a
            check(len(levels) >= 2 and 8 * a * j <= q, "level budget")
            log_l = power * z // 4
            # An upper bound on ell for the largest allowed L.
            ell = log_l + 2 * log_x + 4
            b = h // (100 * ell)
            check(b > 1 and 10 * b * ell <= h and 1000 * ell < h, "descriptions")
            check(96 * h <= p // 4 and 80 * h + p // 3 <= p // 2 - 1, "union bounds")
            check(12 * h - 8 * h >= 4 * h and 8 * h - 6 * h - 20 * ell > h,
                  "greedy conditioning")
            check(log_l + clog(g + 1) + power * z // 2 + 2 < power * z, "static marks")
            check(clog(g) + 7 + a * power * levels[-1] <= power * j, "soft holes")
            check(log_l + a * power * j + 7 < power * k, "record union")
            for u, v in zip(levels, levels[1:]):
                check(clog(b) + 6 + a * power * u <= power * v, "level gap")
                transitions += 1
            u = root
            check(clog(b) + 1 < u, "relative first loss")
            while u * 2 * a * H <= q // 2:
                v = u * 2 * a * H
                check(clog(b) + 6 + (a - 1) * power * u <= v, "relative gap")
                u = v
                relative += 1
            check(j + u <= q, "core room")
            cases += 1
        # eta = 1/2, enlarged whole-proof budget. L = 2^(power^2).
        r1 = m >> (power // 4)
        p1 = (r1 // 64) // ((1 << 18) * q * q * H)
        b1 = (p1 // 1024) // (100 * (power**2 + 2 * log_x + 4))
        u = root
        check(clog(b1) + 1 < power * u // 4, "whole first loss")
        while u * 8 * a <= q // 2:
            v = u * 8 * a
            check(clog(b1) + 6 + a * power * u <= power * v // 4, "whole gap")
            u = v
            whole += 1
    check(min(transitions, relative, whole) > 0, "all regimes tested")
    print("parameter cases", cases, "local transitions", transitions,
          "pool restart transitions", relative, "whole-proof transitions", whole)


if __name__ == "__main__":
    seed_table = row_test()
    chain_test(seed_table)
    cancellation_test(seed_table)
    greedy_test()
    grid_test()
    separator_test()
    parameter_test()
    print("PASS seam 47N")
