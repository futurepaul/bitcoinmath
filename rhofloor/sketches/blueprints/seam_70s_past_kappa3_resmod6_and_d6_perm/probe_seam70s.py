"""Exact finite diagnostics for Seam 70S. Zero floats, zero asserts."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def check(condition, name):
    if not condition:
        raise ValueError(name)


def rank_mod(rows, p):
    pivots = {}
    for raw in rows:
        row = [v % p for v in raw]
        for i, a in enumerate(row):
            if not a:
                continue
            if i not in pivots:
                inv = pow(a, -1, p)
                pivots[i] = [(x * inv) % p for x in row]
                break
            row[:] = [(x - a * y) % p for x, y in zip(row, pivots[i], strict=True)]
    return len(pivots)


def spine_compression():
    # Indegree-two DAG contrasting distinct-loss edges with shared-spine same-loss edges.
    labels = [set(s) for s in (
        "abcy", "abc", "abc", "abc",
        "abc", "abc", "abc",
        "abcy", "abcz",
        "abc", "abc", "abc", "abc", "bc"
    )]
    parents = (
        (), (0,), (0,), (0,),
        (1, 2), (4, 3), (5,),
        (6,), (6,),
        (7,), (7,), (7,), (8,), (12,)
    )
    children = [[] for _ in labels]
    marks = [set() for _ in labels]
    for v, ps in enumerate(parents):
        check(len(ps) <= 2, "indegree two")
        for u in ps:
            dropped = labels[u] - labels[v]
            check(len(dropped) <= 1, "unit edge loss")
            marks[v].update(dropped)
            children[u].append(v)
        check(not (marks[v] & labels[v]), "disjoint loss and live")

    universe = sorted(set().union(*labels))
    n_masks = 1 << len(universe)
    vertices = set(range(len(labels)))
    indep_checks = 0
    stats = Counter()
    term_hits = Counter()
    poor_hits = Counter()
    joint_hits = Counter()

    for mask in range(n_masks):
        selected = {x for i, x in enumerate(universe) if (mask >> i) & 1}
        terminals = {v for v, m in enumerate(marks) if m & selected}
        anchors = [sorted(s & selected)[:2] for s in labels]
        rich = {v for v in vertices if len(anchors[v]) == 2}
        poor = vertices - rich
        for v in vertices:
            t_in = int(v in terminals)
            p_in = int(v in poor)
            term_hits[v] += t_in
            poor_hits[v] += p_in
            joint_hits[v] += t_in * p_in
        stats["poor_terms"] += len(terminals & poor)
        live = vertices - (terminals & poor)
        t_rich = terminals & rich
        first = {}
        for u in sorted(live, reverse=True):
            hits = set()
            for v in set(children[u]) & live:
                hits.update({v} if v in t_rich else first[v])
            first[u] = hits
        for t in t_rich:
            for w in first[t]:
                check(any(x in labels[w] and bool((marks[w] & selected) - {x})
                          for x in anchors[t]), "anchor survives to terminal")
                if marks[t] & marks[w] & selected:
                    stats["same_loss"] += 1
                else:
                    stats["distinct_loss"] += 1
        if "y" in selected and 6 in rich:
            t_rel = t_rich | {6}
            first_rel = {}
            for u in sorted(live, reverse=True):
                hits = set()
                for v in set(children[u]) & live:
                    hits.update({v} if v in t_rel else first_rel[v])
                first_rel[u] = hits
            raw_edges = sum(len(first[t]) for t in t_rich)
            rel_edges = sum(len(first_rel[t]) for t in t_rel)
            check(raw_edges - rel_edges >= 3, "relay shrinks shared-spine clique")
            stats["raw_y"] += raw_edges
            stats["rel_y"] += rel_edges

    for v in vertices:
        check(Fraction(joint_hits[v], n_masks) ==
              Fraction(term_hits[v], n_masks) * Fraction(poor_hits[v], n_masks),
              "exact terminal-poor independence")
        indep_checks += 1

    # Earliest-witness reduced trace rank on 49S diamond-padded decoy vs closed cut-out slice.
    words = list(range(8))
    raw_diamond_rows = [[1]*8] + [[1 - ((w >> j) & 1) for w in words] for j in range(3)]
    raw_rank = rank_mod(raw_diamond_rows, 2)
    blocked = [{w for w in words if ((w >> j) & 1) == 0} for j in range(3)] + [set(words), set()]
    check(all(0 in blocked[j] and (1 << j) not in blocked[j] for j in range(3)),
          "zero word blocks every diamond pivot")
    search_desc = ({3, 4}, {3, 4}, {3, 4}, {4}, set())
    eligible_open = [u for u in range(4)
                     if any(w in blocked[u] and all(w not in blocked[d] for d in search_desc[u])
                            for w in words)]
    check(eligible_open == [3], "only empty join eligible")
    red_open_rows = [[1]*8] + [[int(w in blocked[u]) for w in words] for u in eligible_open]
    red_open_rank = rank_mod(red_open_rows, 2)
    piv_rows = [[int(j >= i) for j in range(4)] for i in range(4)]
    for i in range(4):
        check(piv_rows[i][i] == 1 and all(piv_rows[i][j] == 0 for j in range(i)),
              "witness blocks own pivot and hits earlier siblings")
    closed_rank = rank_mod([[1, 1, 1, 1]] + piv_rows, 2)
    check((raw_rank, red_open_rank, closed_rank) == (4, 1, 4), "trace rank separation")

    return (indep_checks, stats["poor_terms"], stats["distinct_loss"], stats["same_loss"],
            stats["raw_y"], stats["rel_y"], (raw_rank, red_open_rank, closed_rank))


def multiply_forms(forms, cap):
    poly = {(0,)*len(forms[0]): 1}
    for form in forms:
        out = Counter()
        for mon, coeff in poly.items():
            for i, x in enumerate(form):
                if x and mon[i] < cap:
                    key = mon[:i] + (mon[i] + 1,) + mon[i+1:]
                    out[key] += coeff * x
        poly = {t: a % 3 for t, a in out.items() if a % 3}
    return poly


def derivative(poly, i):
    return {m[:i] + (m[i] - 1,) + m[i+1:]: (v * m[i]) % 3
            for m, v in poly.items() if m[i]}


def span_f3(polys):
    keys = sorted(set().union(*polys))
    return rank_mod(([p.get(k, 0) for k in keys] for p in polys), 3)


def perm_d6():
    h2_3 = (
        (1, 1, 0, 0, 0, 0), (1, 2, 0, 0, 0, 0),
        (0, 0, 1, 1, 0, 0), (0, 0, 1, 2, 0, 0),
        (0, 0, 0, 0, 1, 1), (0, 0, 0, 0, 1, 2),
    )
    h2_h4inv = (
        (2, 1, 0, 0, 0, 0), (1, 1, 0, 0, 0, 0),
        (0, 0, 1, 0, 0, 2), (0, 0, 0, 1, 2, 0),
        (0, 0, 0, 0, 2, 1), (0, 0, 1, 1, 0, 0),
    )
    m9 = h2_3[:4] + ((0, 0, 0, 1, 1, 2), (0, 0, 0, 2, 2, 2))
    i6_minus_j6 = tuple(tuple(0 if i == j else 2 for i in range(6)) for j in range(6))

    f_h = multiply_forms(h2_3, 2)
    check(len(f_h) == 8 and all(m.count(2) == 3 for m in f_h), "purely 3-doubled H2^3")
    d1 = [derivative(f_h, i) for i in range(6)]
    d2 = [derivative(g, i) for g in d1 for i in range(6)]
    d3 = [derivative(g, k) for g in d2 for k in range(6)]
    proj3 = [{m: v for m, v in g.items() if max(m) == 1} for g in d3]
    p3_h = [multiply_forms(t, 1) for t in combinations(h2_3, 3)]
    check(span_f3(proj3 + p3_h) == span_f3(proj3) == span_f3(p3_h) == 8, "cubic projection d=6")
    deriv_dims = (span_f3(d1), span_f3(d2), span_f3(d3), span_f3(proj3))

    profiles = []
    for cols in (h2_3, m9, h2_h4inv, i6_minus_j6):
        check(rank_mod(cols, 3) == 6, "invertible d=6 block")
        prof = tuple(span_f3([multiply_forms(t, 1) for t in combinations(cols, j)])
                     for j in range(1, 7))
        profiles.append(prof)

    # All 15 perfect matchings of K_6 share >= 2 complementary transversals with H2^3.
    matchings = []

    def gen_match(rem, cur):
        if not rem:
            matchings.append(cur)
            return
        first = rem[0]
        for idx in range(1, len(rem)):
            gen_match(rem[1:idx] + rem[idx+1:], cur + ((first, rem[idx]),))

    gen_match(tuple(range(6)), ())
    check(len(matchings) == 15, "fifteen matchings of K6")
    base_trans = {tuple(sorted(t)) for t in product((0, 1), (2, 3), (4, 5))}
    shared_counts = []
    for m in matchings:
        m_trans = {tuple(sorted(t)) for t in product(*m)}
        common = base_trans & m_trans
        check(len(common) >= 2, "even-cycle common transversal")
        for t in common:
            comp = tuple(i for i in range(6) if i not in t)
            check(comp in common, "complement is common transversal")
        shared_counts.append(len(common))

    # A^(4) = F_3[z_1..z_4]/(z_k^2) annihilator spectrum for s = |supp(w_tilde)| in 0..4.
    pairs4 = list(combinations(range(4), 2))
    triples4 = list(combinations(range(4), 3))
    ann_dims = []
    for s in range(5):
        w = tuple(int(i < s) for i in range(4))
        w2 = {pq: (2 * w[pq[0]] * w[pq[1]]) % 3 for pq in pairs4}
        valid_hw = []
        for lam in product(range(3), repeat=4):
            if all((lam[p]*w2[(q, r)] + lam[q]*w2[(p, r)] + lam[r]*w2[(p, q)]) % 3 == 0
                   for p, q, r in triples4):
                valid_hw.append([(lam[p]*w[q] + lam[q]*w[p]) % 3 for p, q in pairs4])
        ann_dims.append(rank_mod(valid_hw, 3))
    check(tuple(ann_dims) == (0, 3, 1, 2, 1), "A^(4) annihilator spectrum")

    for a3, a4, b1, b2 in product(range(3), repeat=4):
        u = (1, 0, a3, a4)
        v = (b1, b2, 1, 0)
        uv = [(u[p]*v[q] + u[q]*v[p]) % 3 for p, q in pairs4]
        check(uv != [1]*6 and uv != [2]*6, "s=4 product never proportional to w^2")

    # All-d rank <= 2 {0,1}^6 support pools: max size 3 across all pairs of nonzero 0-1 vectors.
    zo = [v for v in product((0, 1), repeat=6) if any(v)]
    zo_set = set(zo)
    pools = set()
    for u, v in combinations(zo, 2):
        sp = tuple(sorted({tuple((a*u[i] + b*v[i]) % 3 for i in range(6))
                           for a in range(3) for b in range(3) if a or b} & zo_set))
        if all(any(w[i] for w in sp) for i in range(6)):
            check(len(sp) <= 3, "at most three 0-1 supports in rank 2")
            if len(sp) == 3:
                check(tuple(sp[0][i] + sp[1][i] for i in range(6)) == (1,)*6 and sp[2] == (1,)*6,
                      "size-3 pool partitions coordinates")
            pools.add(sp)

    eye6 = tuple(tuple(int(i == j) for i in range(6)) for j in range(6))
    s_twisted = tuple(tuple(c[(i + 1) % 6] for i in range(6)) for c in m9)
    comp_hist = Counter()
    for cols in combinations(h2_3 + s_twisted, 6):
        sqfree = multiply_forms(cols, 1).get((1,)*6, 0)
        doubled = multiply_forms(eye6 + cols, 2).get((2,)*6, 0)
        check(sqfree == doubled, "2^6 == 1 mod 3 identity completion")
        comp_hist[sqfree] += 1
    check(comp_hist[1] + comp_hist[2] == 64, "exact nonzero d=6 completions")

    return (deriv_dims, tuple(profiles), tuple(sorted(Counter(shared_counts).items())),
            tuple(ann_dims), len(pools), (comp_hist[0], comp_hist[1], comp_hist[2]))


def gf8_mul(a, b):
    res = 0
    for i in range(3):
        if (b >> i) & 1:
            res ^= a << i
    for i in (4, 3):
        if (res >> i) & 1:
            res ^= 11 << (i - 3)
    return res & 7


def highdiff_stop():
    append_checks = 0
    weighted_append = 0
    for q in (2, 3, 6):
        for mask in range(64):
            x0, y0, x1, y1, w0, x2 = ((mask >> i) & 1 for i in range(6))
            y2 = (x0 ^ y1) & 1
            terms = (1 - int((not x0) or (not y0) or (not w0)),
                     1 - int((not x1) or (not y1) or (not w0)),
                     1 - int((not x2) or (not y2) or (not w0)))
            pref = 0
            for idx, bit in enumerate(terms):
                nxt = (pref + bit) % q
                for j in range(q):
                    xj, zj, yj = (pref == j), (pref == (j - 1) % q), (nxt == j)
                    check(yj == (zj if bit else xj), "depth-3 append multiplexer")
                    check(all((bit or xj or not yj, bit or not xj or yj,
                               not bit or not yj or zj, not bit or yj or not zj)),
                          "depth-3 signed append clauses")
                    append_checks += 1
                    weighted_append += (idx + 1) * (j + 1) * q * int(yj)
                pref = nxt

    for v in range(1, 8):
        mat_v = [[(-1)**(gf8_mul(gf8_mul(x, y), v) & 1) for y in range(8)] for x in range(8)]
        check(rank_mod(mat_v, 3) == 8, "universal GF(8) difference sign rank")
        check(sum(sum(r) for r in mat_v) == 8, "GF(8) difference character sum")

    corr_num = sum((-1)**(gf8_mul(gf8_mul(x, y), w) & 1) * (1 - ((w & 1) & ((x & y).bit_count() & 1)))
                   for x in range(8) for y in range(8) for w in range(8))
    corr = Fraction(corr_num, 512)
    cs_rhs = Fraction(0)
    collisions = 0
    total_pairs = 0
    for s_msg in (0, 1):
        fib = [w for w in range(8) if (w & 1) == s_msg]
        for w0 in fib:
            for w1 in fib:
                total_pairs += 1
                v = w0 ^ w1
                if v == 0:
                    collisions += 1
                cs_rhs += Fraction(sum((-1)**(gf8_mul(gf8_mul(x, y), v) & 1)
                                       for x in range(8) for y in range(8)), 2048)
    coll_rate = Fraction(collisions, total_pairs)
    check(coll_rate == Fraction(1, 4), "exact 2^(c-h) collision rate")
    check(cs_rhs == coll_rate + (1 - coll_rate) * Fraction(1, 8), "exact CS decomposition")
    check(cs_rhs - corr * corr == Fraction(4407, 16384), "CS higher-difference slack")

    sign8 = [[(-1)**((x & y).bit_count()) for y in range(8)] for x in range(8)]
    f3_rank = rank_mod(sign8, 3)

    def mono_area(r_mask):
        rows_sel = [x for x in range(8) if (r_mask >> x) & 1]
        c_pos = sum(all(sign8[x][y] == 1 for x in rows_sel) for y in range(8))
        c_neg = sum(all(sign8[x][y] == -1 for x in rows_sel) for y in range(8))
        return len(rows_sel) * max(c_pos, c_neg)

    max_mono = max(mono_area(r_mask) for r_mask in range(1, 1 << 8))
    check(f3_rank == 8 and max_mono == 8, "Walsh fiber rank 8 and max mono rectangle 8")

    affine_checksum = 0
    for f0, f1 in product(range(6), repeat=2):
        slope = (f1 - f0) % 6
        for u in (0, 1):
            val = f1 if u else f0
            check(val == (f0 + slope * u) % 6, "unary group table is affine mod 6")
            affine_checksum += (f0 + 1) * (f1 + 2) * (u + 1) * val

    idx_messages = {tuple(((x & w).bit_count() & 1) for x in range(8)) for w in range(8)}
    check(len(idx_messages) == 8, "indexed endpoint requires full h-bit message")

    return (append_checks, weighted_append, corr, cs_rhs, f3_rank, max_mono,
            affine_checksum, len(idx_messages))


def evidence():
    return dict(spine=spine_compression(), perm6=perm_d6(), stop=highdiff_stop())


EXPECTED = {
    "spine": (14, 68, 17, 72, 88, 54, (4, 1, 4)),
    "perm6": (
        (6, 15, 20, 8),
        ((6, 12, 8, 0, 0, 0), (6, 12, 9, 2, 0, 0),
         (6, 11, 10, 8, 0, 0), (6, 10, 20, 15, 1, 1)),
        ((2, 8), (4, 6), (8, 1)),
        (0, 3, 1, 2, 1),
        301,
        (860, 40, 24),
    ),
    "stop": (2112, 5368, Fraction(35, 128), Fraction(11, 32), 8, 8, 5460, 8),
}


def data_checks():
    w = evidence()
    tests = {key: (lambda z, k=key: z[k] == EXPECTED[k]) for key in EXPECTED}
    corrupt = {}

    def damage(label, key, pos, value):
        part = list(w[key])
        part[pos] = value
        corrupt[label] = key, {**w, key: tuple(part)}

    damage("coupled poor and terminal", "spine", 0, 13)
    damage("uncounted poor terminal", "spine", 1, 67)
    damage("dropped distinct-loss edge", "spine", 2, 16)
    damage("collapsed same-loss clique", "spine", 3, 0)
    damage("understated raw spine clique", "spine", 4, 87)
    damage("no relay compression", "spine", 5, 88)
    damage("diamond decoy passes earliest test", "spine", 6, (4, 4, 4))

    damage("truncated third-derivative span", "perm6", 0, (6, 15, 19, 8))
    damage("rank-1 squared inverse kills P5", "perm6", 1,
           EXPECTED["perm6"][1][:3] + ((6, 10, 20, 15, 0, 0),))
    damage("disjoint matchings without transversal", "perm6", 2, ((0, 1), (2, 8), (4, 6)))
    damage("wrong A^(4) annihilator spectrum", "perm6", 3, (0, 3, 1, 2, 2))
    damage("four-support rank-2 pool", "perm6", 4, 302)
    damage("missing identity completion", "perm6", 5, (924, 0, 0))

    damage("omitted append modulus", "stop", 0, 2111)
    damage("shifted multiplexer wrap", "stop", 1, 5367)
    damage("zero cubic correlation", "stop", 2, Fraction(0))
    damage("dropped collision penalty", "stop", 3, Fraction(3, 32))
    damage("low ternary Walsh rank", "stop", 4, 7)
    damage("oversized monochromatic rectangle", "stop", 5, 16)
    damage("nonlinear unary group table", "stop", 6, 5459)
    damage("compressed indexed w-message", "stop", 7, 4)

    check(len(corrupt) == 21, "unique corruptions")
    return w, tests, corrupt


def main():
    w, tests, corrupt = data_checks()
    for key, test in tests.items():
        check(test(w), key)
    for expected, candidate in corrupt.values():
        failure = next((k for k, fn in tests.items() if not fn(candidate)), None)
        check(failure == expected, "first failing obligation")
    for key, value in w.items():
        print(key, value)
    print("targeted", len(corrupt))


if __name__ == "__main__":
    main()
