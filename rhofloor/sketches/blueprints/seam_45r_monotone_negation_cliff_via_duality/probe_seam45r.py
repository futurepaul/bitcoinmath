"""Finite audit for Seam 45R. Uses only integer and exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod


def check(cond, message):
    if not cond:
        raise AssertionError(message)


def ceil_log(n):
    check(n > 0, "positive log argument")
    return (n - 1).bit_length()


def subsets(mask):
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & mask


def hit(x, dnf):
    return any(x & t == t for t in dnf)


def partition_transfer():
    # Odd dimension, uniform even parity, (n-1)-wise independent.
    # Use a smaller cutoff than 100L and the corresponding unrounded bound.
    n, cutoff, width = 9, 4, 2
    d = cutoff - width
    universe = range(1 << n)
    support = [x for x in universe if x.bit_count() % 2 == 0]
    check(2 * cutoff <= n - 1, "independence order")
    basis = [s for s in universe if s.bit_count() <= cutoff]
    signs = {s: [(-1) ** ((s & ~x).bit_count()) for x in support] for s in basis}
    check(all(sum(signs[s]) == 0 for s in basis if s), "vanishing moments")
    # z_s times 127^cutoff is integral.
    zs = [[(-1) ** ((s & ~v).bit_count()) * 127 ** (cutoff - (s & ~v).bit_count())
           for s in basis] for v in universe]
    weights = [127 ** (n - v.bit_count()) for v in universe]
    denominator = 128 ** n
    scale = len(support) * 127 ** cutoff
    check(sum(weights) == denominator, "product normalization")
    lam = Q(1 << (3 * width + cutoff), 127 ** d)
    families = [
        ((3,), (12,), (48,), (192,), (256,)),
        ((3, 5), (12, 20), (48, 80), (192, 320)),
        ((3,), (4, 8), (16, 32), (64, 128, 256)),
    ]
    adaptive = 0
    for case, dnfs in enumerate(families):
        def cell(x):
            return next((i for i, terms in enumerate(dnfs, 1) if not hit(x, terms)), 0)

        b = len(dnfs)
        check(all(0 < t.bit_count() <= width for terms in dnfs for t in terms),
              "width condition")
        cells = [[i for i, x in enumerate(support) if cell(x) == j] for j in range(b + 1)]
        check(all(cells[1:]) and bool(cells[0]) == (case != 0), "partition is used")
        total = [0] * len(universe)
        for j, indexes in enumerate(cells):
            coeff = [sum(signs[s][i] for i in indexes) for s in basis]
            norm = sum(a*a for a in coeff)
            check(norm <= len(support)*len(indexes), "Bessel inequality")
            energy = 0
            for v in universe:
                row = [a*z for a, z in zip(coeff, zs[v])]
                value = sum(row)
                total[v] += value
                if not j:
                    energy += weights[v]*value**2
                    continue
                term = next((t for t in dnfs[j-1] if t & v == t), None)
                if term is None:
                    continue
                high = sum(r for s, r in zip(basis, row) if (s & ~term).bit_count() > d)
                check(high == value, "low-degree cancellation")
                adaptive += int(term != dnfs[j-1][0])
                energy += weights[v]*value**2
            bound = Q(norm, len(support)**2) * (lam if j else 1)
            check(Q(energy, denominator*scale**2) <= bound, "adaptive remainder bound")
        check(all(t == scale for t in total), "partition polynomials sum to one")
        pi = Q(sum(weights[v] for v in universe if cell(v) == 0), denominator)
        nu = Q(len(cells[0]), len(support))
        upper = 2*nu + 2*b*lam
        marginals = [Q(sum(weights[v] for v in universe if hit(v, terms)), denominator)
                     for terms in dnfs]
        check(0 < prod(marginals) <= pi <= upper < 1, "nontrivial transfer and correlation")
        if case == 0:
            check(pi == Q(1, denominator) and nu == 0, "excluded full set")
    check(adaptive > 0, "term must depend on the product sample")
    print("partition cases", len(families), "basis", len(basis), "later hits", adaptive)


def one_gate_tests(n):
    bits = [1 << i for i in range(n)]
    # DNF terms. Include both constants and arbitrary repeated fan-ins.
    return [(), (0,)] + [(b,) for b in bits] + [
        term for a, b in combinations(bits, 2) for term in ((a | b,), (a, b))]


def tests_at(law, tests):
    return tuple(Q(sum(hit(x, f) for x in law), len(law)) for f in tests)


def gap(p, q):
    return max(a-b for a, b in zip(p, q))


def mean(p, q):
    return tuple((a+b)/2 for a, b in zip(p, q))


def span_and_stages():
    # Six availability bits, shared columns from Seam 38G.
    columns = (1, 2, 5, 11, 6, 12)
    target = 7

    def span(x):
        values = {0}
        for i, col in enumerate(columns):
            if (x >> i) & 1:
                values |= {v ^ col for v in values}
        return target in values

    yes = [x for x in range(64) if x.bit_count() == 2 and span(x)]
    no = [sum(1 << i for i, col in enumerate(columns) if (u & col).bit_count() % 2 == 0)
          for u in range(16) if (u & target).bit_count() % 2]
    check(len(yes) == 3 and len(no) == 8 and not any(map(span, no)), "span witnesses")
    check(all(sum((x >> i) & 1 for x in no) == 4 for i in range(6)), "balanced law")
    tests = one_gate_tests(12)
    p0, q0, p1, q1 = laws = [
        yes, no, [x | y << 6 for x, y in product(no, yes)],
        [x | z << 6 for x, z in product(no, no)]]
    for i, law in enumerate(laws):
        for x in law:
            labels = (span(x & 63), span(x >> 6))
            check(labels[i//2] == (i % 2 == 0) == any(labels), "scalar and system labels")
    p, z, u, v = [tests_at(law, tests) for law in laws]
    costs = gap(p, z), gap(z, u), gap(u, v)
    check(costs == (Q(1, 3), 0, Q(1, 3)), "two-stage test costs")
    a, b = mean(p, u), mean(z, v)
    score = 2*gap(a, b) + gap(b, a)
    check(score == Q(2, 3) and sum(costs) < 1, "averaged scalar witness")
    # Mix the two possible block orders, preserving the within-stage label.
    def swap(x):
        return (x & 63) << 6 | x >> 6

    previous = tests_at(q0 + list(map(swap, q0)), tests)
    following = tests_at(p1 + list(map(swap, p1)), tests)
    check(gap(previous, following) == 0, "forgotten-label bridge")
    check(gap(z, tests_at(list(map(swap, p1)), tests)) > 0, "label-aware bridge differs")
    weight = lambda law: Q(sum(x.bit_count() for x in law), len(law))
    check(weight(q0)-weight(p0) == weight(q1)-weight(p1) == 1, "stage weight rises")
    check(weight(p1) >= weight(q0), "bridge weight orientation")
    print("span one-gate tests", len(tests), "list", sum(costs), "scalar score", score)


def recoded_graphs():
    # Two rows and two symbols, constant polynomials. Independent 1/4 input
    # with repair. Enumerate recodings by four distinct nonconstant gates/wires.
    yes = (5, 10)
    universe = range(16)
    raw = [Q(3**(4-x.bit_count()), 4**4) for x in universe]
    repaired = [0 if hit(x, yes) else x for x in universe]
    repair = sum(raw[x] for x in universe if repaired[x] != x)
    check(0 < repair == Q(31, 256) < Q(1, 8), "repair probability")
    tests = one_gate_tests(4)[2:]
    count = compressed = 0
    best = None
    for code in combinations(tests, 4):
        image = [sum(int(hit(x, t)) << i for i, t in enumerate(code)) for x in universe]
        if any(image[y] & ~image[z] == 0 for y, z in product(yes, repaired)):
            continue
        count += 1
        compressed += int(len(set(image)) < len(image))
        q = [sum(raw[x] for x in universe if hit(x, t)) for t in code]
        for y in yes:
            required = image[y]
            joint = sum(raw[x] for x in universe if required & ~image[x] == 0)
            lower = prod(q[i] for i in range(4) if (required >> i) & 1)
            check(0 < lower <= joint <= repair, "simultaneous product success")
        rise = (sum(raw[x]*image[repaired[x]].bit_count() for x in universe)
                - Q(sum(image[y].bit_count() for y in yes), 2))
        best = rise if best is None else min(best, rise)
    check((compressed, count, best) == (120, 121, Q(-175, 64)), "tiny graph control")
    print("separating graph codes", count, "noninjective", compressed, "minimum rise", best)



def core_peeling():
    # Greedy step of (3), with exact rational conditional masses. Toy stars
    # use their actual spread threshold rather than the asymptotic constants.
    blocks, leaves, spread = 3, 6, 5
    terms = [(1 << i) | (1 << (blocks+i*leaves+j))
             for i in range(blocks) for j in range(leaves)]
    residual = terms[:]
    centers = []
    while residual:
        counts = {}
        for term in residual:
            for u in subsets(term):
                counts[u] = counts.get(u, 0) + 1
        core = max(counts, key=lambda u: (spread**u.bit_count()*counts[u], -u))
        check(core.bit_count() == 1, "one heavy center")
        chosen = [t ^ core for t in residual if t & core == core]
        for u in counts:
            if core & u == 0:
                check(sum(t & u == u for t in chosen)*spread**u.bit_count() <= len(chosen),
                      "conditional spread")
        centers.append(core)
        residual = [t for t in residual if t & core != core]
    check(len(set(centers)) == blocks, "distinct centers")
    theta = Q(1, 4)
    alpha = (1-theta)**leaves
    miss = (1-theta*(1-alpha))**blocks
    check(miss <= (1-theta)**blocks + blocks*theta*alpha < 1, "singleton union bound")
    print("peeled centers", len(centers), "product miss", miss)


def capacity_check():
    # All nonempty graphs on five vertices, compressing two-element terms.
    edges = [(1 << i) | (1 << j) for i, j in combinations(range(5), 2)]
    rank = 2
    tested = 0
    for family in range(1, 1 << len(edges)):
        terms = [e for i, e in enumerate(edges) if family & (1 << i)]
        counts = {}
        for t in terms:
            if all(counts.get(u, 0) < rank**(2-u.bit_count()) for u in subsets(t)):
                for u in subsets(t):
                    counts[u] = counts.get(u, 0) + 1
        cores = [u for u, c in counts.items() if c == rank**(2-u.bit_count())]
        check(all(hit(t, cores) for t in terms), "core coverage")
        for j in range(3):
            check(sum(t.bit_count() == j for t in cores) <= comb(2, j)*rank**j,
                  "number of cores by size")
        for u in cores:
            for v in range(32):
                if not (v & u):
                    check(counts.get(u | v, 0)*rank**v.bit_count() <= counts[u],
                          "spread of the residuals")
        tested += 1
    print("capacity families", tested)


def invert(values):
    if not values:
        return [], 0
    half = len(values)//2
    left, mid, right = values[:half], values[half], values[half+1:]
    p = 1-mid
    result, cost = invert([b | (a & p) for a, b in zip(left, right)])
    return [p & t for t in result] + [p] + [p | t for t in result], cost+1


def windows():
    cases = 0
    # Every monotone Boolean table on four bits, tested on the full cube.
    masks = range(16)
    edges = [(x, x | (1 << j)) for x in masks for j in range(4) if not (x >> j) & 1]
    tables = [t for t in range(1 << 16)
              if all((t >> x) & 1 <= (t >> y) & 1 for x, y in edges)]
    check(len(tables) == 168, "four-bit monotone tables")
    for w in range(5):
        for t in tables:
            for x in masks:
                f = (t >> x) & 1
                windows_sum = sum(int(x.bit_count() > a+w or (a <= x.bit_count() and f))
                                  for a in range(-w, 5))
                check(windows_sum == x.bit_count()+(w+1)*f, "guard sum")
                cases += 1
    partitions = 0
    for n in range(1, 65):
        for d in range(ceil_log(n+1)+1):
            b = 1 << d
            starts = list(range(0, n+1, n//b+1))
            check(1 <= len(starts) <= b, "valid partition")
            shifted = []
            for t in range(n+1):
                thresholds = [int(t >= a) for a in starts[1:]] + [0]*(b-len(starts))
                inverse, cost = invert(thresholds)
                check(cost == d and all(x+y == 1 for x, y in zip(thresholds, inverse)),
                      "one shared threshold inverter")
                shifted.append(t+sum((r-l)*bit for l, r, bit in zip(starts, starts[1:], inverse)))
            check(max(shifted)-min(shifted) == n//b, "attained residual width")
            partitions += 1
    print("window sums", cases, "balanced partitions", partitions)


def numeric_bounds(k, m, beta, n):
    check(k >= 2**16 and 0 < m <= k**8 and 1 <= n and ceil_log(n) <= 2*k,
          "source regime")
    check(Q(1, 2**43*k*k) <= beta <= Q(1, 2**43*k), "positive sparsity")
    logk = ceil_log(k)
    r = 2**20*logk
    tau = r*beta
    check(tau*tau <= beta/8 and 4*tau <= Q(1, 8), "small core parameter")
    check(r >= 256*128*(1+13*logk), "polynomial accuracy spread")
    check(2**20*k >= 256*128*(1+logk+12*k), "exponential accuracy spread")
    check(256*255*(2+logk+360*k) <= 2**25*k, "compression accuracy")
    check(2**25*k*beta <= Q(1, 2**18), "discarded cores")
    check(1440*tau**2 <= 180*beta and Q(4, 128*k**4) <= 64*beta,
          "coordinate constants")
    check(6*128*8*10 < 2**16 and 4*Q(1, k**12) <= beta, "singleton costs")
    # Check powers via exponents, with all factors retained as upper bounds.
    check(3*k+101*k-6*99*k <= -490*k, "truncated polynomial exponent")
    check(118*k+1-490*k <= -370*k, "comparison error")
    check(2*k+2+2*k+1-18*k <= -10*k and 2*k+1+logk-90*k <= -10*k,
          "two total gate errors")
    check(2-10*k+ceil_log(n) <= -6*k, "joint product upper bound")
    check(n >= m > 0, "room for positive-size source")
    stages = n//m
    b = 1 << (stages.bit_length()-1)
    check(stages >= b > 1 and b*m <= n and 2*b > stages, "stage rounding")
    check(ceil_log(n) <= 3*k and 2*ceil_log(b) < 6*k, "averaging criterion")
    return b


def parameters():
    span_count = graph_count = 0
    for f in (4096, 8192, 16384, 32768, 65536):
        n = (1 << f) - 1
        u = 2**100*f*f*ceil_log(f)
        for degree in (1, 2, 3, 7, 15):
            k = 1 << ceil_log(max(2**16, (degree+1)*f))
            ell = 44 + ceil_log(k)
            a = 1 << ell
            m, r = a*a, a*ell
            beta = Q(2*a, m)
            numeric_bounds(k, m, beta, n)
            code = 2*(m+2*r)
            check(ell >= 60 and m <= u and f+code+m <= n and k >= degree*f,
                  "explicit family includes branch")
            check(2*ell*(404*k+1) <= r//2-5, "Toeplitz union bounds")
            check(Q(k, 2**16)/beta == Q(m, 2**61) < Q(m, 2)-2*a,
                  "image bound and identity rise")
            stages = (n-f-code)//m
            check(stages >= 8, "room for many full blocks")
            b = 1 << ((stages//4).bit_length()-1)
            check(0 < b <= stages//4 and b*m+f+code <= n, "explicit stage count")
            check(ceil_log(b)-6*k <= -4 and stages*(Q(1, 3)-Q(1, 16)) > b-1,
                  "randomized contradiction")
            span_count += 1

    for e in (80, 96, 128, 192, 256):
        ell = 1 << e
        k = ell//2**44
        h = ell.bit_length()-1+14
        v = 3+ceil_log(24*ell*(h+h.bit_length()-1))
        q = 1 << v
        rows = 2*ell*v
        m = rows*q
        n = (1 << 4096)-1
        numeric_bounds(k, m, Q(1, q), n)
        check(2*k <= 2*ell <= rows < q and rows >= 10*k, "interpolation and repair")
        check(2*ell*v-2*rows == -rows, "repair exponent")
        check(Q(rows*q, 4*2**16) < Q(m, 4)-rows-1, "graph identity rise after repair")
        check(m.bit_length() <= rows, "repair affects mean by less than one")
        graph_count += 1
    # At the full graph exponent k = ell = 2^e use N = k^3.
    # Store Q/k and M/k explicitly. No integer with 2^e bits is allocated.
    full = 0
    for e in (2**38, 2**42, 2**50):
        h = e+14
        v = e+3+ceil_log(24*(h+h.bit_length()-1))
        q_ratio, row_ratio = 1 << (v-e), 2*v
        check(10 <= row_ratio < q_ratio, "positive interpolation lengths")
        check(2**43 <= q_ratio and ceil_log(q_ratio) <= 43+e, "both beta bounds")
        factor = q_ratio*row_ratio
        # m = factor*k^2 <= N/8 and hence m <= k^8.
        check(ceil_log(factor)+3 <= e, "many full graph stages")
        check(ceil_log(3*e) <= e+1, "N <= 2^(2k)")
        check(2*row_ratio+4 <= factor, "identity has weight margin")
        check(ceil_log(1+13*e) <= 5+ceil_log(e), "peeling threshold")
        check(2*ceil_log(e) <= e, "squared log bound")
        full += 1
    print("full graph exponent layouts", full)
    print("admissible span layouts", span_count, "polynomial graph layouts", graph_count)


def main():
    partition_transfer()
    span_and_stages()
    recoded_graphs()
    core_peeling()
    capacity_check()
    windows()
    parameters()
    print("Seam 45R PASS")


if __name__ == "__main__":
    main()
