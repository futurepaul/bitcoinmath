"""Seam 23C. Finite falsification tests. Run with assertions on a pinned core."""

import os
import resource
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random


def environment():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert len(os.sched_getaffinity(0)) == 1
    assert resource.getrlimit(resource.RLIMIT_AS)[0] == 1 << 30
    assert sys.dont_write_bytecode and "error" in sys.warnoptions
    assert os.nice(0) >= 10
    print("environment: one core, 1 GiB, warnings fatal, no bytecode, nice >= 10")


rng = Random(2303)


def ceil_log(n):
    assert n >= 1
    return (n - 1).bit_length()


def ceil_div(n, m):
    return (n + m - 1) // m


def parameters(n, s):
    a = ceil_log(s + n + 2)
    b = (2 * s + 1) * a + 4 * s
    d = ceil_log(2 * b)
    return a, b, d, 1 << d


def pivots(rows):
    basis = {}
    for x in rows:
        while x:
            i = x.bit_length() - 1
            if i not in basis:
                basis[i] = x
                break
            x ^= basis[i]
    return list(basis.values())


def span(columns):
    ans = [0]
    for col in pivots(columns):
        ans += [x ^ col for x in ans]
    return ans


def parity(x):
    return x.bit_count() % 2


def edge_word(shifts, matrix, labels, other):
    h = len(shifts)
    return sum(parity(mask & (labels[u] ^ other[u ^ shifts[i]])) << (u * h + i)
               for u in range(len(labels)) for i, mask in enumerate(matrix))


def tiny_code():
    # Complete bipartite graph. Its shortest cycle has length four.
    shifts, matrix = list(range(4)), [1] * 4
    assert all(sum((-1) ** parity(a & t) for t in shifts) == 0 for a in (1, 2, 3))
    words = Counter(edge_word(shifts, matrix, z[:4], z[4:])
                    for z in product(range(2), repeat=8))
    assert set(words.values()) == {2} and len(words) == 128
    seen = Counter()
    for j in range(1, 5):
        for positions in combinations(range(16), j):
            mask = sum(1 << i for i in positions)
            histogram = Counter(x & mask for x in words)
            assert len(set(histogram.values())) == 1
            if j <= 3:
                assert len(histogram) == 1 << j
            elif len(histogram) < 16:
                assert len(histogram) == 8
                seen["cycles"] += 1
            seen[j] += 1
    assert seen["cycles"] == comb(4, 2) ** 2
    print("complete bipartite code:", len(words), "words,",
          sum(seen[i] for i in range(1, 4)), "uniform projections,",
          seen["cycles"], "dependent quadruples")
    return list(words)


def field_product(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a & 256:
            a ^= 0x11B
        b >>= 1
    return c


def small_seed_tests():
    # D=8, q=2, m=8. Check inverses instead of assuming irreducibility.
    labels = Counter()
    outputs = Counter()
    for b in range(256):
        if b:
            assert any(field_product(a, b) == 1 for a in range(1, 256))
        powers = [1]
        for _ in range(7):
            powers.append(field_product(powers[-1], b))
        for a in range(256):
            z = sum(parity(a & x) << i for i, x in enumerate(powers))
            labels[z] += 1
    for z, count in labels.items():
        bits = [(z >> i) & 1 for i in range(8)]
        word = edge_word(range(4), [1] * 4, bits[:4], bits[4:])
        outputs[word] += count
    bias = max(abs(sum(c * (-1)**parity(z & mask) for z, c in labels.items()))
               for mask in range(1, 256))
    assert bias <= 7 * 256
    largest = 0
    for i, j in combinations(range(16), 2):
        mask = (1 << i) | (1 << j)
        counts = Counter()
        for word, count in outputs.items():
            counts[word & mask] += count
        largest = max(largest, *counts.values())
    assert sum(outputs.values()) == 65536 and largest <= 65536 // 4 + 65536 // 16
    print("small seeds: max parity bias", Fraction(bias, 65536),
          "largest pair atom", Fraction(largest, 65536))


def adaptive_graph(length, chunk, trial):
    # A chunk chooses positions online. Boundary state includes the visited set.
    # Only outgoing transitions are stored. Sets discard parallel realizations.
    states = {(0, 0)}
    layers = []
    for stage in range(length // chunk):
        edges = defaultdict(set)
        for start in sorted(states):
            for coin in range(2):  # A nondeterministic hidden choice.
                for bits in range(1 << chunk):
                    visited, flag = start
                    values = 0
                    legal = True
                    for step in range(chunk):
                        unseen = [i for i in range(length) if not (visited >> i) & 1]
                        where = (coin + stage + (step + 1) * flag + trial) % len(unseen)
                        bit = (bits >> step) & 1
                        if (trial + 2 * stage + step + coin + flag) % 5 == 0 and bit:
                            legal = False
                            break
                        index = unseen[where]
                        values |= bit << index
                        visited |= 1 << index
                        flag = bit
                    if legal:
                        end = visited, flag
                        edges[start, end].add(values)
        layers.append(edges)
        states = {end for _, end in edges}
    return layers


def graph_words(layers):
    reached = {(0, 0): {0}}
    for layer in layers:
        new = defaultdict(set)
        for (a, b), labels in layer.items():
            assert a[0] & b[0] == a[0]
            assert all((x & ~(a[0] ^ b[0])) == 0 for x in labels)
            assert all((prefix & ~a[0]) == 0 for prefix in reached[a])
            new[b].update(prefix | x for prefix in reached[a] for x in labels)
        reached = new
    return set().union(*reached.values())


def check_graph(layers, source, chunk):
    words = graph_words(layers)
    pieces = len(layers)
    # cap^(pieces) <= language size is the small-pair test, without logs.
    rare, union_sum = set(), 0
    for layer in layers:
        for (a, b), labels in layer.items():
            mask = b[0] ^ a[0]
            assert mask.bit_count() == chunk
            event = {x for x in source if x & mask in labels}
            assert len(event) * (1 << chunk) == len(labels) * len(source)
            if len(labels) ** pieces <= len(words):
                rare |= event
                union_sum += len(event)
    assert (set(source) & words) <= rare and len(rare) <= union_sum
    return words


def adaptive_tests(code):
    hits = []
    for trial in range(10):
        graph = adaptive_graph(16, 2, trial)
        assert len({b[0] for _, b in graph[0]}) > 1
        words = check_graph(graph, code, 2)
        hits.append(len(set(code) & words))
    # Deterministic adaptivity with large pieces on a second uniform source.
    even = [x for x in range(1 << 12) if parity(x) == 0]
    for trial in range(10):
        graph = adaptive_graph(12, 6, trial)
        check_graph(graph, even, 6)
    # One merged state with differing past sets admits a bad splice.
    past = ({0, 1}, {0, 2})
    suffix = {2, 3}
    assert not past[0] & suffix and past[1] & suffix
    print("adaptive DAGs: 20, accepted codewords (out of 128):", hits)


def early_paths_and_bad_chunks():
    # A common suffix may skip a coordinate seen on a different prefix.
    # The accepted subcubes are completed at the merge.
    before = [(1, 1), (3, 0), (5, 4)]
    after = [(8, 8), (24, 0)]
    sink_union = 31
    def accepts(x):
        return any(x & mask == val for mask, val in before) and any(
            x & mask == val for mask, val in after)
    covered = {x for x in range(64) if accepts(x)}
    complete = set()
    for m, v in before:
        for a, b in after:
            assert m & a == 0 and (a & 7) == 0
            pre = [x for x in range(8) if x & m == v]
            post = [x for x in (0, 8, 16, 24) if x & a == b]
            for x, y, z in product(pre, post, (0, 32)):
                assert ((x | y) & ~sink_union) == 0
                complete.add(x | y | z)
    assert complete == covered
    # K=16, M=1024, q=4. A rectangle of one vertex on each side suffices.
    for _ in range(100):
        edges = Counter((rng.randrange(16), rng.randrange(16)) for _ in range(1024))
        (i, j), mult = max(edges.items(), key=lambda p: p[1])
        assert mult >= 4 and len(pivots([(1 << i) | (1 << (16 + j))] * 4)) == 1
    print("early-path completion:", len(covered), "words, 100 two-hash obstructions")


def masks_to_words(data, v, k):
    # The packet implementation of (3), returning k-bit integers for all rows.
    a, b = 1 << ceil_div(v, 2), 1 << (v // 2)
    length = v // 4
    assert len(data) == a * b
    packets = []
    for start in range(0, b, length):
        columns = [1 << j for j in range(start, min(b, start + length))]
        masks = [0]
        for col in columns:
            masks += [x ^ col for x in masks]
        packets.append((start, len(columns), masks))
    outputs = [0] * len(data)
    for hi in range(a):
        for j in range(k):
            mask = 0
            for start, size, masks in packets:
                addr = sum(((data[hi * b + start + t] >> j) & 1) << t
                           for t in range(size))
                mask ^= masks[addr]
            for low in range(b):
                outputs[hi * b + low] ^= ((mask >> low) & 1) << j
    return outputs


def affine_tests():
    trials = 0
    for v in range(4, 11):
        r = 1 << v
        h, k = 8, 3
        for _ in range(12):
            matrix = [rng.randrange(1, 1 << k) for _ in range(h)]
            shifts = [rng.randrange(r) for _ in range(h)]
            z, other = ([rng.randrange(1 << k) for _ in range(r)] for _ in range(2))
            expected = edge_word(shifts, matrix, z, other)
            lookups = [masks_to_words(x, v, k) for x in (z, other)]
            assert lookups == [z, other]
            assert expected == edge_word(shifts, matrix, *lookups)
            # Independent column expansion for each side, without packet routing.
            got = 0
            for u in range(r):
                for i, column in enumerate(matrix):
                    for side, addr in enumerate((u, u ^ shifts[i])):
                        high, low = divmod(addr, 1 << (v // 2))
                        for j in range(k):
                            row = (high << (v // 2)) + low
                            if ((column & (z, other)[side][row]) >> j) & 1:
                                got ^= 1 << (u * h + i)
            assert got == expected
            trials += 1
    # A charged chain. Every gate remains nonconstant in every high block.
    for size in (16, 80, 98, 512):
        columns = [sum(((row >> j) & 1) << row for row in range(16)) for j in range(4)]
        live = columns[0]
        mask = 1
        for gate in range(size):
            i = 1 + gate % 3
            live ^= columns[i]
            mask ^= 1 << i
            assert live not in (0, 65535)
            assert live == sum(parity(mask & x) << x for x in range(16))
    print("affine layers:", trials, "vector-lookup and product checks, four live XOR chains")


def mass(columns, prefix, count):
    mask = (1 << count) - 1
    basis = pivots(columns)
    reduced = [x & mask for x in basis]
    rank = len(pivots(reduced))
    if len(pivots(reduced + [prefix])) > rank:
        return 0
    return 1 << (len(basis) - rank)


def local_library_test():
    # Three blocks of four rows, a fixed affine library tap and a binary readout.
    # Test local constant overrides independently of literal gate replay.
    trials = 0
    for x, y in product((10, 12), repeat=2):
        for length in (5, 20, 80, 98):
            z = 10
            mask = 1
            for _ in range(length):
                # Keep the first variable to exclude a constant stop.
                z ^= 12
                mask ^= 2
                assert z and z != 15
            assert z == sum(parity(mask & t) << t for t in range(4))
            for op in range(16):
                for raw in product((0, 15, x, y), repeat=3):
                    direct = 0
                    replay = 0
                    for i, other in enumerate(raw):
                        for t in range(4):
                            a = z >> t & 1
                            b = other >> t & 1
                            direct |= ((op >> (2 * a + b)) & 1) << (4 * i + t)
                            override = int(other == 15) if other in (0, 15) else b
                            pin = 2 * parity(mask & t) + override
                            replay |= ((op >> pin) & 1) << (4 * i + t)
                    assert direct == replay
                    trials += 1
    print("affine library replays:", trials)


def prefix_tests():
    # Span + arbitrary exceptions + local paths. Keep path multiplicities.
    width = 12
    checked = 0
    for _ in range(24):
        subspaces = []
        for _ in range(5):
            columns = [rng.randrange(1 << width) for _ in range(5)]
            exc = 3 * rng.randrange(4)
            columns += [1 << (exc + j) for j in range(3)]
            subspaces.append(columns)
        local = [rng.randrange(1 << width) for _ in range(100)]
        explicit = local + [x for cols in subspaces for x in span(cols)]
        assert len(explicit) < 1 << width
        p = 0
        old = len(explicit)
        for j in range(width):
            counts = []
            for nxt in (p, p | (1 << j)):
                mask = (2 << j) - 1
                ways = sum((x & mask) == nxt for x in local)
                ways += sum(mass(c, nxt, j + 1) for c in subspaces)
                assert ways == sum((x & mask) == nxt for x in explicit)
                counts.append(ways)
                checked += 1
            assert sum(counts) == old
            p |= (counts[1] < counts[0]) << j
            old = min(counts)
        assert old == 0 and p not in explicit
    print("algebraic + local prefix child counts:", checked)


def finite_ledgers():
    cases = []
    for e in (1020, 1280, 2040):
        n = 1 << e
        for s in (5 * n, 1 << (11 * e // 10)):
            a, b, d, M = parameters(n, s)
            assert 4 * a * s < M < 4 * b and M <= 16 * s * d
            h = 1 << (48 + ceil_log(d * d))
            v = d - ceil_log(h)
            k = h >> 12
            # 2(R-1) exp(-h delta^2/8) < 2^(v+1-h/2^43).
            assert (v + 1) << 43 < h
            assert 22 * h < k << 20  # e/δ < 2^22.
            A, B, L = 1 << ceil_div(v, 2), 1 << (v // 2), v // 4
            J = ceil_div(B, L)
            G = 2 * (A + B) + v + J * L * (1 << L) + k * A * (J + 1)
            nonlinear = 2 * (A + B) + k * A
            extra = 2 * h + d + (v + k) * h + v + 3 * k + 1
            assert h * A * B == M
            assert 2 * G + extra + 2 * k * A < s
            assert (v + k) * h + 100 * d * d < n
            assert 2 * (A + 1) * (B * k + 1) <= M // 2
            log_orders = d * d + d
            for shift, wshift in ((0, 0), (48, 64)):
                Q = n >> shift
                P = M // Q
                w = (n >> wshift) // a
                assert 2 * nonlinear + extra + 2 * k * A <= w
                assert 3 * ceil_log(P) <= w
                D0 = (3 * a + 10) * s + 6 * w * (P - 1) + (2 * a + 1) * P
                D1 = P + M // 2 + (P // 4) * Q
                assert max(D0, D1) + n + 1 + log_orders + 1 < M
                r = ceil_log(Q)
                ll = 1 << ceil_log(256 * r)
                j = r // 64
                masks = sum((i - 1) * comb(ll, i) for i in range(1, j + 1))
                sparse = P * (4 * (Q // ll) + 2 * ll + r + masks)
                sparse += 2 * ((M >> 18) // j) + 3 * (P - 1)
                assert 2 * (sparse + 1) <= s
                if shift:
                    # Smaller blocks and state constants let the strict
                    # separation inequality hold at these finite exponents.
                    T = 1 << 42
                    W = (3 * a + 4) * w + ceil_log(w + 1) + ceil_log(s + 1) + 2
                    assert (M // T) % Q == 0
                    assert T * (2 * W + log_orders + 42) < M - D0
            # Pair bound crossing and unary hierarchy cost.
            assert 10_000_019 * 524287 < 10_000_000 * 524288
            assert b * d > M and 2287 * s > 2766 * d
            u = s // (4 * d)
            assert d * (u + 3 * u) <= s and 4 * d * (u + 1) > s
            assert (u > n) == (s > 5 * n)
            assert d * n * (n + 3) > s
            # Exact comparator rank/degree test and the two competing bills.
            deg = a * (s // 2)
            assert deg * 6 > b and 755 * (deg - 1) > 2000 * n
            assert 2 * b <= M and 2 * 7**2 < 10**2
            cases.append((e, d, (2 * G + extra) * 10000 // s))
    print("finite scales (log N, d, floor(10000 * lookup cost / s)):", cases)


def counting_tests():
    # Enumerate comparator over all descriptions in the N=6, s=1 convention.
    n, s = 6, 1
    a, b, d, M = parameters(n, s)
    assert (a, b, d, M) == (4, 16, 5, 32)
    ones = (1 << M) - 1
    sources = [0, ones] + [sum(((row >> i) & 1) << row for row in range(M))
                            for i in range(d)]
    hist = Counter()
    valid_pointers = []
    for u, v, truth, out in product(range(16), repeat=4):
        word = 0
        if u < len(sources) and v < len(sources) and out <= len(sources):
            gate = 0
            for x, y in product(range(2), repeat=2):
                if truth >> (2 * x + y) & 1:
                    gate |= (sources[u] ^ (0 if x else ones)) & (sources[v] ^ (0 if y else ones))
            word = (sources + [gate])[out]
        if (v, truth, out) == (0, 0, 1):
            valid_pointers.append(word & 1)
        hist[word] += 1
    assert len(hist) == 112 and hist[0] == 60200
    assert sum(valid_pointers) == 7
    # Independent ANF computation of the literal-pointer lower bound.
    for i in range(a):
        for j in range(1 << a):
            if j >> i & 1:
                valid_pointers[j] ^= valid_pointers[j ^ (1 << i)]
    assert valid_pointers[-1] == 1
    word = 0
    survivors = 1 << b
    for depth in range(M):
        mask = (2 << depth) - 1
        children = [sum(c for y, c in hist.items() if y & mask == p)
                    for p in (word, word | (1 << depth))]
        assert sum(children) == survivors
        survivors = min(children)
        word |= children.index(survivors) << depth
    assert word not in hist and not survivors
    # For each split use the worst opposed additive errors, and adverse ties.
    tests = 0
    for total in range(1, 300):
        for heavier in range(ceil_div(total, 2), total + 1):
            smaller = total - heavier
            for e, tau in ((Fraction(1, 5), 0), (0, Fraction(1, 4))):
                err = e * total + tau
                picked = heavier if heavier - err <= smaller + err else smaller
                assert picked <= Fraction(total, 2) + err
                tests += 1
    for b in range(2, 90):
        for M in (2 * b, 4 * b - 1):
            assert (1 << b) * 7**M < 10**M
            assert (1 << b) * 3**(2 * b) >= 4**(2 * b)
            h = b // 2
            steps = b - h + 1
            error = Fraction(2**h, 4)
            end = Fraction(1 << b, 1 << steps) + 2 * error * (1 - Fraction(1, 1 << steps))
            assert end < (1 << h) and M - steps > h
    print("universal map:", len(hist), "words, hole", hex(word), "adverse splits", tests)


def projected_candidate(oracle, j, pins, complement, k):
    result = 0
    for x in range(1 << k):
        addr = 0
        for a in pins:
            if a < 2:
                bit = a
            else:
                z, neg = divmod(a - 2, 2)
                bit = (x >> z & 1) ^ neg
            addr = (addr << 1) | bit
        assert addr < 1 << j
        result |= (oracle[j][addr] ^ complement) << x
    return result


def projection_tests():
    # A finite k-variable version of the large merger test.
    k = 4
    alphabet = range(2 + 2 * k)
    count = 0
    results = []
    for _ in range(6):
        oracle = {j: [rng.randrange(2) for x in range(1 << j)] for j in range(1, 5)}
        candidates = {0, (1 << (1 << k)) - 1}
        for j in range(1, 5):
            for pins in product(alphabet, repeat=j):
                for flip in range(2):
                    candidates.add(projected_candidate(oracle, j, pins, flip, k))
                    count += 1
        hole = next(x for x in range(1 << (1 << k)) if x not in candidates)
        results.append((len(candidates), hole))
    # Binary unary-orbits cannot contain both AND and XOR.
    for op in range(16):
        orbit = set()
        for u, v, w in product(range(4), repeat=3):
            val = 0
            for x, y in product(range(2), repeat=2):
                addr = 2 * ((u >> x) & 1) + ((v >> y) & 1)
                val |= ((w >> ((op >> addr) & 1)) & 1) << (2 * x + y)
            orbit.add(val)
        assert not {6, 8} <= orbit
    print("signed projection menus:", count, "programs, (distinct, first hole)", results)


def prefix_oracle_tests():
    # Every pair of Boolean oracle tables at arities two and three.
    n, k, price = 2, 1, 3
    blocks = 1 << (n - k)
    candidates = [(j, prefix) for j in range(n, price + 1) for prefix in range(1 << (j - n))]
    hits = 0
    for tape in range(1 << ((1 << n) + (1 << price))):
        oracle = {n: tape & 15, price: tape >> 4}
        words = [(oracle[j] >> (prefix << n)) & 15 for j, prefix in candidates]
        out = 0
        for block in range(blocks):
            restrictions = {(w >> (block << k)) & 3 for w in words[block::blocks]}
            absent = next(x for x in range(4) if x not in restrictions)
            out |= absent << (block << k)
        assert out not in words
        hits += 1
    for c in (1, 2, 3, 6):
        for n in (64, 256, 1024):
            r = (2 + c) * n
            # Geometric sum <= 2 * last term, with schedule <= sqrt(n).
            tasks = 1 << (ceil_log(n) // 2)
            assert (2 * tasks * (1 << ((1 + c) * n)) + r * tasks) < r * (1 << (r - n))
    print("literal-prefix diagonalizations:", hits, "oracle pairs, 12 endpoint bills")


def forcing_tests():
    # Sixteen cells arranged by two-bit suffix, at most two forbidden prefixes.
    # One possible positive path is a conjunction of address-value pairs.
    questions = 0
    verified = 0
    for _ in range(40):
        fixed = {}
        forced = []
        for x in range(4):
            paths = []
            for _ in range(3):
                path = [(rng.randrange(8), rng.randrange(2)) for _ in range(3)]
                paths.append(path)
            def accepts(tape, choices=paths):
                return any(all(tape >> i & 1 == val for i, val in terms)
                           for terms in choices)
            possible = [t for t in range(256) if all(t >> i & 1 == y for i, y in fixed.items())]
            yes = next((t for t in possible if accepts(t)), None)
            if yes is not None:
                terms = next(p for p in paths if all(yes >> i & 1 == y for i, y in p))
                fixed.update(terms)
            forced.append((accepts, yes is not None))
            questions += 1
        prefix = next(p for p in range(4) if all(i >> 2 != p for i in fixed))
        value = sum(y << i for i, (_, y) in enumerate(forced))
        for tape in range(1 << 16):
            if (tape >> (prefix << 2)) & 15 != value:
                continue
            if any(tape >> i & 1 != y for i, y in fixed.items()):
                continue
            assert all(test(tape) == y for test, y in forced)
            verified += 1
    # A public one-bit cell storing its own complement has no completion.
    assert not any(x == 1 - x for x in range(2))
    print("forcing:", questions, "questions,", verified, "stored-table completions")


def merger_ledger(gates, n):
    # Gate IDs n onward. ID -1 means a literal. Discard vertices off the cone.
    live = set()
    todo = [n + len(gates) - 1]
    while todo:
        node = todo.pop()
        if node in live or node < 0:
            continue
        live.add(node)
        if node >= n:
            todo.extend(gates[node - n][1])
    inputs = [x for x in live if x < n]
    active = sorted(x for x in live if x >= n)
    fanout = Counter(x for v in active for x in gates[v - n][1])
    g = sum(gates[v - n][0] for v in active)
    s = sum(len(pins) if is_a else 1 for is_a, pins in (gates[v - n] for v in active))
    r = fanout[-1] + sum(max(0, fanout[x] - 1) for x in live)
    assert r == s - g - len(inputs) + 1
    marks = {x: (x, 0) for x in inputs if fanout[x] == 1}
    lost = len(inputs) - len(marks)
    deps = {x: {x} for x in inputs}
    deps[-1] = set()
    mergers = []
    for v in active:
        is_a, pins = gates[v - n]
        deps[v] = set().union(*(deps[x] for x in pins))
        incoming = [marks[x] for x in pins if x in marks]
        origins = [x for x, _ in incoming]
        assert len(set(origins)) == len(origins)
        assert all(not deps[x].intersection(origins) for x in pins if x not in marks)
        j = len(incoming)
        side = len(pins) - j + sum(b for _, b in incoming)
        if j == 1:
            if fanout[v] == 1:
                marks[v] = origins[0], side
            else:
                lost += 1
        if j >= 2:
            mergers.append((j, side, is_a))
    assert lost <= r + 1
    assert sum(j for j, _, _ in mergers) + lost == len(inputs)
    assert sum(side for _, side, _ in mergers) <= 2 * r + len(mergers)
    if all(is_a and side >= (1 << j) - 1 for j, side, is_a in mergers):
        assert 3 * s >= 5 * len(inputs) - 5
    return len(mergers)


def merger_tests():
    total = 0
    for n in range(2, 15):
        for _ in range(300):
            gates = []
            for i in range(rng.randint(1, 3 * n)):
                is_a = bool(rng.randrange(2))
                arity = rng.randint(1, n) if is_a else 2
                pins = [rng.randrange(-1, n + i) for _ in range(arity)]
                gates.append((is_a, pins))
            total += merger_ledger(gates, n)
    for n in (1024, 4096, 16384, 65536):
        h = n.bit_length() - 1 - 3
        k = ceil_log(4 * n)
        menu = 4 * (2 * n + 1) * (1 << (2 * n)) * (1 + 4 * n * k) ** (k + 1)
        assert menu < 1 << (1 << k)
        points = sum(comb(n, j) * (1 << (1 << j)) * (1 << j) for j in range(1, h + 1))
        points += comb(n, k) * (1 << k)
        assert points < 1 << (n - k)
        for j in range(2, k):
            side = (1 << min(h, j)) - 1 - max(j - h, 0)
            assert 4 * j <= 6 + side - 1
    print("merger accounting: 3900 random mixed DAGs,", total, "mergers, four large menu bills")


def recursion_tests():
    # Construct all suffix descriptions from a tiny projection library and compile.
    n, m, C = 5, 2, 3
    price = C * m
    # All sixteen two-variable functions live in the four-bit prefixes.
    oracle = {j: 0 for j in range(1, price)}
    oracle[price] = sum(i << (4 * i) for i in range(16))
    table = [0] * (1 << (price + 1))
    for j, bits in oracle.items():
        for addr in range(1 << j):
            table[(1 << j) | addr] = bits >> addr & 1
    for _ in range(500):
        word = rng.getrandbits(1 << n)
        descriptors = []
        for y in range(1 << (n - m)):
            sub = (word >> (y << m)) & 15
            code = next((j, a) for j in range(m, price + 1) for a in range(1 << (j - m))
                        if (oracle[j] >> (a << m)) & 15 == sub)
            descriptors.append(code)
        rebuilt = 0
        for x in range(1 << n):
            j, a = descriptors[x >> m]
            addr = (1 << j) | (a << m) | (x & 3)
            rebuilt |= table[addr] << x
        assert rebuilt == word
    for C in (1, 2, 5, 11, 100):
        for m in (1000, 10000):
            u = (2 * C - 1) * m + 2 * C + ceil_log(2 * C) + ceil_log((m + 2)**4)
            assert 4 * C * max(u, C * m + 1) <= (4 * C - 1) * (2 * C * m)
    print("slice reassembly: 500 tables, 10 width contractions")


def main():
    environment()
    code = tiny_code()
    small_seed_tests()
    adaptive_tests(code)
    early_paths_and_bad_chunks()
    affine_tests()
    local_library_test()
    prefix_tests()
    finite_ledgers()
    counting_tests()
    projection_tests()
    prefix_oracle_tests()
    forcing_tests()
    merger_tests()
    recursion_tests()
    print("PASS")


if __name__ == "__main__":
    main()
