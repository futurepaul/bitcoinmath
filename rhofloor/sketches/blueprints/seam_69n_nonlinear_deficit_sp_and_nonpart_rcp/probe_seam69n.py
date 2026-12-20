#!/usr/bin/env python3
"""Seam 69N. Exact finite checks for nonlinear-deficit SP, matroid R(CP), and N=9..10 W_b."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial, lcm


def check(condition, name):
    if condition is not True:
        raise RuntimeError(name)


def same(observed, expected, name):
    if observed != expected:
        raise ValueError((name, observed, expected))


def ceil_div(n, d):
    return -(-n // d)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def det_rat(matrix):
    n = len(matrix)
    total = Q(0)
    for perm in permutations(range(n)):
        inv = sum(perm[i] > perm[j] for i in range(n) for j in range(i + 1, n))
        term = Q(-1 if inv % 2 else 1)
        for i in range(n):
            term *= Q(matrix[i][perm[i]])
        total += term
    return total


def q_rank(rows):
    if not rows:
        return 0
    ncols = len(rows[0])
    basis = {}
    for row in rows:
        cur = [Q(v) for v in row]
        for piv_c in sorted(basis):
            factor = cur[piv_c]
            if factor != 0:
                prow = basis[piv_c]
                for c in range(piv_c, ncols):
                    cur[c] -= factor * prow[c]
        nz = next((c for c, val in enumerate(cur) if val != 0), -1)
        if nz >= 0:
            inv = Q(1) / cur[nz]
            basis[nz] = tuple(val * inv for val in cur)
    return len(basis)


def mat_mul(a, b):
    m = len(a)
    k_len = len(b)
    n = len(b[0])
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(k_len)) for j in range(n))
        for i in range(m)
    )


def mat_tr(a):
    return sum(a[i][i] for i in range(len(a)))


def rank1_psd(vec, weight=Q(1)):
    n = len(vec)
    return tuple(
        tuple(weight * Q(vec[i]) * Q(vec[j]) for j in range(n))
        for i in range(n)
    )


def kronecker_psd(a, b):
    da = len(a)
    db = len(b)
    return tuple(
        tuple(a[i // db][j // db] * b[i % db][j % db] for j in range(da * db))
        for i in range(da * db)
    )


def poly_beta_coeffs(beta_val, u_plus):
    # Expand prod_{c=0}^{u_plus} (X + (beta_val - c)) = sum_{j=0}^{u_plus+1} g_j(beta_val) X^j
    coeffs = [Q(1)]
    for c in range(u_plus + 1):
        shift = Q(beta_val - c)
        nxt = [Q(0)] * (len(coeffs) + 1)
        for j, val in enumerate(coeffs):
            nxt[j] += val * shift
            nxt[j + 1] += val
        coeffs = nxt
    return tuple(coeffs)


@cache
def bounded_slack_and_schur_merges():
    # Loop 1: Theorem 1.1 bounded-upper-slack PSD rank <= U_+ + 2, Family65N rank<=4 store deficits, and Theorem 1.2 Schur merges.
    grid_checks = zero_hits = margin_ties = rect_cov_checks = 0
    for u_plus in (0, 1, 2):
        dim_psd = u_plus + 2
        min_neg = factorial(u_plus + 1) ** 2
        alphas = tuple(range(-5, 3))
        betas = tuple(range(-5, u_plus - 2 + 1))
        a_max = max(alphas)
        rects = tuple(
            (
                frozenset(ax for ax in alphas if a_max - ax <= c),
                frozenset(by for by in betas if u_plus - a_max - by <= u_plus - c),
            )
            for c in range(u_plus + 1)
        )
        same(len(rects), u_plus + 1, "bounded upper slack rectangle count")
        for ax in alphas:
            f_vec = tuple(Q(ax) ** j for j in range(dim_psd))
            fx = rank1_psd(f_vec)
            same(len(fx), dim_psd, "PSD factor dimension")
            for by in betas:
                g_vec = poly_beta_coeffs(by, u_plus)
                gy = rank1_psd(g_vec)
                tr_val = mat_tr(mat_mul(fx, gy))
                u_val = ax + by
                same(u_val <= u_plus, True, "product upper slack bound")
                poly_sq = Q(1)
                for c in range(u_plus + 1):
                    poly_sq *= Q(u_val - c) ** 2
                same(tr_val, poly_sq, "rank-(U_+ + 2) PSD polynomial deficit")
                in_rect_union = any((ax in rx) and (by in ry) for rx, ry in rects)
                same(in_rect_union, u_val >= 0, "U_+ + 1 rectangle cover equivalence")
                rect_cov_checks += 1
                same(tr_val == 0, 0 <= u_val <= u_plus, "polynomial deficit zero locus")
                if u_val >= 0:
                    zero_hits += 1
                else:
                    check(tr_val >= min_neg, "factorial squared negative margin")
                    margin_ties += int(tr_val == min_neg)
                grid_checks += 1
    same((grid_checks, zero_hits, margin_ties, rect_cov_checks), (120, 10, 9, 120), "bounded upper slack PSD census")

    # Family65N merged Copy-0 store {-g_i, t, -t} and late store {-D, -g_i, t, -t, a-1} across all 64 Boolean states.
    fam65_states = copy0_true = late_true = 0
    false_c0_defs = []
    false_late_defs = []
    for s_sel, tab_a, ai, bi, l1, l2 in product((0, 1), repeat=6):
        fam65_states += 1
        g_i = (1 - s_sel) + tab_a
        d_cl = l1 + l2
        t_diag = ai - bi
        # Copy-0 merged store after dropping extreme answers {-1-u, u-1}: slacks (-g_i, t, -t)
        slacks_c0 = (-g_i, t_diag, -t_diag)
        promise_c0 = sum(min(0, u) for u in slacks_c0) >= 0
        # Rank-<=4 conical/PSD deficit on (s_sel, ai | tab_a, bi): (1 - s_sel) + tab_a + ai*(1 - bi) + (1 - ai)*bi
        def_c0 = (1 - s_sel) + tab_a + ai * (1 - bi) + (1 - ai) * bi
        same(def_c0 == 0, promise_c0, "Family65N merged Copy-0 store exact deficit")
        if promise_c0:
            copy0_true += 1
        else:
            false_c0_defs.append(def_c0)
        # Late store after forgetting private bit answers and splitting on a_i = 1 (slack ai - 1 <= 0):
        slacks_late = (-d_cl, -g_i, t_diag, -t_diag, ai - 1)
        promise_late = sum(min(0, u) for u in slacks_late) >= 0
        def_late = l1 + l2 + (1 - s_sel) + tab_a + ai * (1 - bi) + (1 - ai) * bi + (1 - ai)
        same(def_late == 0, promise_late, "Family65N late store exact deficit")
        if promise_late:
            late_true += 1
        else:
            false_late_defs.append(def_late)
    same(
        (fam65_states, copy0_true, late_true, min(false_c0_defs), max(false_c0_defs), min(false_late_defs), max(false_late_defs)),
        (64, 8, 1, 1, 3, 1, 6),
        "Family65N store deficit census",
    )

    # Theorem 1.2: Schur-product PSD rank <= 4 on 2-branch nonlinear occurrence-dropping X-diagonal merge (x==y or x==7-y) on [8]x[8].
    x_merge_true = x_merge_pairs = 0
    x_truth_rows = []
    false_x_vals = []
    for x in range(8):
        f1 = rank1_psd((Q(x), Q(1)))
        f2 = rank1_psd((Q(x), Q(1)))
        fkron = kronecker_psd(f1, f2)
        same(len(fkron), 4, "4x4 Schur PSD factor")
        t_row = []
        for y in range(8):
            g1 = rank1_psd((Q(1), Q(-y)))
            g2 = rank1_psd((Q(1), Q(-(7 - y))))
            gkron = kronecker_psd(g1, g2)
            val = mat_tr(mat_mul(fkron, gkron))
            is_true = (x == y) or (x == 7 - y)
            t_row.append(int(is_true))
            same(val, Q(((x - y) ** 2) * ((x + y - 7) ** 2)), "Schur product equality-merge deficit")
            same(val == 0, is_true, "Schur product zero locus")
            if is_true:
                x_merge_true += 1
            else:
                false_x_vals.append(val)
            x_merge_pairs += 1
        x_truth_rows.append(tuple(t_row))
    # X-pattern truth matrix on [8]x[8] has Q-rank 4 (pairs i and 7-i identical), whereas 9x9 X-pattern has Q-rank 5; check exact rank 4 here and 5 on [9]x[9].
    x9_rows = tuple(tuple(int(x == y or x == 8 - y) for y in range(9)) for x in range(9))
    same(
        (x_merge_pairs, x_merge_true, min(false_x_vals), max(false_x_vals), q_rank(x_truth_rows), q_rank(x9_rows)),
        (64, 16, Q(4), Q(144), 4, 5),
        "Schur X-merge summary",
    )
    return grid_checks, copy0_true, late_true, x_merge_true


def matchings_k6():
    verts = tuple(range(6))

    def rec(rem):
        if not rem:
            return ((),)
        v0 = rem[0]
        out = []
        for idx in range(1, len(rem)):
            v1 = rem[idx]
            rest = rem[1:idx] + rem[idx + 1:]
            for sub in rec(rest):
                out.append(((v0, v1),) + sub)
        return tuple(out)

    return rec(verts)


def greedy_quantile_blocks(values_weights, delta):
    # Partition sorted distinct values with probability weights summing to 1 into <= 2/delta + 1 blocks.
    blocks = []
    cur_vals = []
    cur_mass = Q(0)
    heavy_atoms = 0
    for val, w in values_weights:
        if w > delta:
            if cur_vals:
                blocks.append((tuple(cur_vals), cur_mass, False))
                cur_vals = []
                cur_mass = Q(0)
            blocks.append(((val,), w, True))
            heavy_atoms += 1
        elif cur_mass + w <= delta:
            cur_vals.append(val)
            cur_mass += w
        else:
            blocks.append((tuple(cur_vals), cur_mass, False))
            cur_vals = [val]
            cur_mass = w
    if cur_vals:
        blocks.append((tuple(cur_vals), cur_mass, False))
    return tuple(blocks), heavy_atoms


@cache
def piecewise_matching_and_rect_extract():
    # Loop 2: Theorem 2.1 width-1 15-leaf Stored-SP collapse of A_6(rho) & Theorem 2.2 dominance+equality rectangle extraction.
    m6 = matchings_k6()
    o6 = tuple(frozenset(u) for r in (1, 3, 5) for u in combinations(range(6), r))
    edges6 = tuple(combinations(range(6), 2))
    same((len(o6), len(m6), len(edges6)), (32, 15, 15), "K_6 matching dimensions")

    leaf_sizes = [0] * len(edges6)
    first_leaf_hits = [0] * len(edges6)
    overlap_hist = Counter()
    unreached_neg = 0
    rhos = (Q(0), Q(1, 3), Q(1))
    env_checks = leaf_fact_hits = 0
    for u_cut in o6:
        for pm in m6:
            cross_edges = tuple(e_idx for e_idx, (a, b) in enumerate(edges6) if ((a in u_cut) ^ (b in u_cut)) and ((a, b) in pm))
            ov = len(cross_edges)
            overlap_hist[ov] += 1
            if not cross_edges:
                unreached_neg += 1
            else:
                first_leaf_hits[cross_edges[0]] += 1
            for e_idx in cross_edges:
                leaf_sizes[e_idx] += 1
            for rho in rhos:
                true_val = Q(ov - 1) + rho
                env_vals = []
                for e_idx, (a, b) in enumerate(edges6):
                    u_e = int((a in u_cut) ^ (b in u_cut)) + int((a, b) in pm) - 2
                    d_e = Q(-u_e)
                    local_f = rho + Q(sum(
                        int((a2 in u_cut) ^ (b2 in u_cut)) * int((a2, b2) in pm)
                        for j_idx, (a2, b2) in enumerate(edges6) if j_idx != e_idx
                    ))
                    if u_e >= 0:
                        same((d_e, local_f), (Q(0), true_val), "local width-1 leaf exact factorization")
                        leaf_fact_hits += 1
                    env_vals.append(local_f + Q(3) * d_e)
                    env_checks += 1
                same(min(env_vals), true_val, "pointwise-minimum Stored-SP envelope")
    same((unreached_neg, overlap_hist[1], overlap_hist[3], min(leaf_sizes), max(leaf_sizes)), (0, 360, 120, 48, 48), "K_6 width-1 Stored-SP cover census")
    same((sum(first_leaf_hits), first_leaf_hits[0], first_leaf_hits[-1], leaf_fact_hits, env_checks), (480, 48, 24, 2160, 21600), "decision-list routing & envelope checks")

    # Theorem 2.2(a): Cauchy-Schwarz multi-equality rectangle extraction (sharp eps^2 on uniform I_6, strict excess on skewed).
    eps_unif = sum(Q(1, 6) * Q(1, 6) for _ in range(6))
    rect_unif = max(Q(1, 6) * Q(1, 6) for _ in range(6))
    same((eps_unif, rect_unif, rect_unif == eps_unif ** 2), (Q(1, 6), Q(1, 36), True), "sharp eps^2 equality rectangle")
    px_skew = (Q(1, 2), Q(1, 4), Q(1, 8), Q(1, 8))
    qy_skew = (Q(1, 2), Q(1, 8), Q(1, 4), Q(1, 8))
    eps_skew = sum(p * q for p, q in zip(px_skew, qy_skew, strict=True))
    rect_skew = max(p * q for p, q in zip(px_skew, qy_skew, strict=True))
    same((eps_skew, rect_skew, rect_skew > eps_skew ** 2), (Q(21, 64), Q(1, 4), True), "skewed equality rectangle beats eps^2")

    # Theorem 2.2(b): Width-2 diagonal band {0 <= x - y <= 3} on [12]x[12] + greedy quantile-grid rectangle extraction.
    n_grid = 12
    band_w = 3
    band_pairs = tuple((x, y) for x in range(n_grid) for y in range(n_grid) if 0 <= x - y <= band_w)
    band_set = frozenset(band_pairs)
    eps_band = Q(len(band_pairs), n_grid * n_grid)
    same(eps_band, Q(42, 144), "diagonal band density 7/24")
    # Exact largest monochromatic rectangle inside {0 <= x - y <= 3} on [12]x[12]:
    max_band_rect = Q(0)
    for t1 in range(n_grid):
        for t2 in range(-n_grid, n_grid + 1):
            rx = tuple(x for x in range(n_grid) if x >= t1 and -x >= t2)
            ry = tuple(y for y in range(n_grid) if y <= t1 and -(y + band_w) <= t2)
            for x in rx:
                for y in ry:
                    check((x, y) in band_set, "dominance rectangle inside band")
            max_band_rect = max(max_band_rect, Q(len(rx) * len(ry), n_grid * n_grid))
    same(max_band_rect, Q(1, 24), "exact max rectangle in width-2 band is 1/24")

    # Greedy quantile-grid partition check with light prefix, heavy atom, exact tie w == delta, and 2-point exact tie:
    mixed_weights = ((0, Q(1, 10)), (1, Q(2, 5)), (2, Q(1, 4)), (3, Q(1, 20)), (4, Q(1, 5)))
    same(sum(w for _, w in mixed_weights), Q(1), "mixed marginal normalized")
    delta_q = Q(1, 4)
    blocks_q, heavy_q = greedy_quantile_blocks(mixed_weights, delta_q)
    same(
        (blocks_q, heavy_q),
        (
            (
                ((0,), Q(1, 10), False),
                ((1,), Q(2, 5), True),
                ((2,), Q(1, 4), False),
                ((3, 4), Q(1, 4), False),
            ),
            1,
        ),
        "exact greedy quantile block structure",
    )

    # Theorem 2.2(c): Positively shifted inner-product matrix M_IP(1/3) on {0,1}^4 x {0,1}^4 (support all-ones, submatrix rank >= eta*16 - 1).
    h4 = tuple(
        tuple(Q(1 if ((x & y).bit_count() % 2 == 0) else -1) for y in range(16))
        for x in range(16)
    )
    ident16 = tuple(tuple(Q(16 if i == j else 0) for j in range(16)) for i in range(16))
    same(mat_mul(h4, h4), ident16, "H_4 orthogonality ||H_4||_op^2 = 16")
    same((sum(h4[0]), h4[3][5]), (Q(16), Q(-1)), "H_4 top row and (3,5) entry")
    same(q_rank(tuple(row[:4] for row in h4)), 4, "tight 16x4 Hadamard Lindsey rank")
    mip = tuple(
        tuple(Q((x & y).bit_count() % 2) + Q(1, 3) for y in range(16))
        for x in range(16)
    )
    same(
        tuple(tuple(Q(5, 3) - 2 * mip[x][y] for y in range(16)) for x in range(16)),
        h4,
        "shifted IP affine Hadamard identity",
    )
    rect_ranks = []
    lindsey_floors = []
    for sz in (4, 8, 12, 16):
        sub_m = tuple(tuple(mip[i][j] for j in range(sz)) for i in range(sz))
        rk = q_rank(sub_m)
        eta = Q(sz * sz, 256)
        rect_ranks.append(rk)
        lindsey_floors.append(eta * 16 - 1)
    same(
        (tuple(rect_ranks), tuple(lindsey_floors)),
        ((4, 8, 12, 16), (Q(0), Q(3), Q(8), Q(15))),
        "shifted M_IP(1/3) subrectangle Q-ranks and Lindsey floors",
    )
    return overlap_hist[3], max_band_rect, len(blocks_q), tuple(rect_ranks)


def sweep_shifted_ledger(lams, a_param, delta_star):
    nu = Q(1, (a_param + 3) // 2 + 1)
    gains = tuple(x - nu for x in lams)
    tolls = tuple(lams[i + 1] + nu for i in range(len(lams) - 1)) + (2 * nu,)
    init_cost = Q(4) + nu
    target = Q(a_param) + Q(1, 8) + delta_star
    denom = 1
    for val in gains + tolls + (init_cost, target):
        denom = lcm(denom, val.denominator)
    ig = tuple(int(g * denom) for g in gains)
    it = tuple(int(t * denom) for t in tolls)
    itgt = int(target * denom)
    iinit = int(init_cost * denom)
    ways = [1] + [0] * (itgt - 1)
    mlen = [0] * len(ways)
    mtoll = [0] * len(ways)
    for step_g, step_t in zip(ig, it, strict=True):
        for g_sum in range(step_g, len(ways)):
            prev = g_sum - step_g
            if ways[prev]:
                ways[g_sum] += ways[prev]
                mlen[g_sum] = max(mlen[g_sum], mlen[prev] + 1)
                mtoll[g_sum] = max(mtoll[g_sum], mtoll[prev] + step_t)
    horizon = ceil_div(itgt, ig[-1])
    return sum(ways), horizon, max(mlen), Q(iinit + max(mtoll), denom)


def in_q_span(vec, basis_rows):
    if not basis_rows:
        return all(v == 0 for v in vec)
    return q_rank(tuple(basis_rows) + (vec,)) == q_rank(tuple(basis_rows))


def is_forest_edges(n_verts, edge_list):
    comp = list(range(n_verts))
    for u, v in edge_list:
        cu, cv = comp[u], comp[v]
        if cu == cv:
            return False
        for w in range(n_verts):
            if comp[w] == cv:
                comp[w] = cu
    return True


@cache
def matroid_greedy_nonpart_rcp():
    # Loop 3: Downward-nested spans V_1 <= ... <= V_L, level-ordered Rado-Edmonds greedy volume_bound, shifted ledger, and girth vs short-cycle guardrails.
    lams4 = (Q(4), Q(2), Q(15, 16), Q(3, 8))
    tri_vecs = (
        (1, -1, 0, 0),
        (0, 1, -1, 0),
        (1, 0, -1, 0),
    )

    def simulate_downward_nested(seq):
        spans = {1: [], 2: [], 3: [], 4: []}
        accepted = []
        for vec, lev in seq:
            if not in_q_span(vec, spans[lev]):
                accepted.append((vec, lev))
                for r_lev in range(lev, 5):
                    spans[r_lev].append(vec)
        return tuple(accepted)

    # Finer-before-coarser (1, 4, 4) blocks the 3rd triangle edge in V_4, while coarsest-first (4, 4, 1) accepts all 3!
    acc_fine_first = simulate_downward_nested(((tri_vecs[2], 1), (tri_vecs[0], 4), (tri_vecs[1], 4)))
    acc_coarse_first = simulate_downward_nested(((tri_vecs[0], 4), (tri_vecs[1], 4), (tri_vecs[2], 1)))
    same((len(acc_fine_first), len(acc_coarse_first)), (2, 3), "downward-nested blocks forward dependency only")

    # Compare naive time-order greedy vs level-ordered Rado-Edmonds greedy on coarsest-first (4, 4, 1):
    time_basis = []
    time_weight = Q(0)
    for vec, lev in acc_coarse_first:
        if not in_q_span(vec, time_basis):
            time_basis.append(vec)
            time_weight += lams4[lev - 1]
    level_order = tuple(sorted(range(len(acc_coarse_first)), key=lambda idx: (acc_coarse_first[idx][1], idx)))
    lev_basis = []
    lev_indices = []
    lev_weight = Q(0)
    for idx in level_order:
        vec, lev = acc_coarse_first[idx]
        if not in_q_span(vec, lev_basis):
            lev_basis.append(vec)
            lev_indices.append(idx)
            lev_weight += lams4[lev - 1]
    # Exhaustive maximum independent weight over all subsets of acc_coarse_first:
    opt_weight = max(
        sum((lams4[acc_coarse_first[i][1] - 1] for i in sub), Q(0))
        for r in range(4) for sub in combinations(range(3), r)
        if q_rank(tuple(acc_coarse_first[i][0] for i in sub)) == len(sub)
    )
    same((time_weight, lev_weight, opt_weight, tuple(lev_indices)), (Q(3, 4), Q(35, 8), Q(35, 8), (2, 0)), "Rado-Edmonds level-ordered greedy vs time-ordered")

    # Sheared 3-event lattice volume check on {0..7}^3 for dependent triangle at types (4, 4, 1):
    # Level-1 event on (w0 - w2) has step s1=1 (center 2); level-4 events on (w0 - w1) and (w1 - w2) have step s4=2 with centers sheared by level-1 dot (w0 - w2)!
    s1_step, s4_step = 1, 2
    tri_hits = basis_hits = checked_pts = 0
    for w0, w1, w2 in product(range(8), repeat=3):
        checked_pts += 1
        d_lev1 = w0 - w2
        c1 = 2
        e_lev1 = -s1_step <= d_lev1 - c1 < 2 * s1_step
        c4_a = 1 + 3 * (d_lev1 - c1)
        c4_b = -1 - 2 * (d_lev1 - c1)
        e_4a = -s4_step <= (w0 - w1) - c4_a < 2 * s4_step
        e_4b = -s4_step <= (w1 - w2) - c4_b < 2 * s4_step
        if e_lev1 and e_4a:
            basis_hits += 1
            if e_4b:
                tri_hits += 1
    vol_cap = (3 * s1_step) * (3 * s4_step) * 8
    same((checked_pts, tri_hits, basis_hits, vol_cap), (512, 71, 84, 144), "exact sheared triangle lattice counts")

    # Shifted 7/13 ledger at a=21 (L=4, free slack 265/56 > 4): closes both d_0=2 triangles (Delta_*=4) and |C_0|=1 Levi-girth core (Delta_*=53/16)!
    free_slack_21 = Q(6, 7) * 21 - 13 - Q(1, 8) - Q(13, 7) * Q(1, 13)
    same(free_slack_21, Q(265, 56), "exact a=21 free stopping slack 265/56")
    sw_d4 = sweep_shifted_ledger(lams4, 21, Q(4))
    sw_c1 = sweep_shifted_ledger(lams4, 21, Q(53, 16))
    same((sw_d4, sw_c1), ((14279, 85, 84, Q(451, 26)), (12950, 82, 81, Q(17))), "shifted a=21 ledger sweeps")

    # High-girth Petersen graph (10 vertices, 15 edges, girth 5, global beta_1 = 6): all 1365 4-edge subsets have full rank 4!
    path9 = tuple((i, i + 1) for i in range(9))
    same((is_forest_edges(10, path9), is_forest_edges(10, path9 + ((0, 9),))), (True, False), "spanning path vs 10-cycle")
    petersen = (
        tuple((i, (i + 1) % 5) for i in range(5))
        + tuple((i, i + 5) for i in range(5))
        + tuple((5 + i, 5 + (i + 2) % 5) for i in range(5))
    )
    forests_4 = sum(is_forest_edges(10, sub) for sub in combinations(petersen, 4))
    forests_5 = sum(is_forest_edges(10, sub) for sub in combinations(petersen, 5))
    same((len(petersen), forests_4, comb(15, 4), comb(15, 5) - forests_5), (15, 1365, 1365, 12), "Petersen girth-5 forest vs 5-cycle census")

    # Cross-sunflower Levi-girth peeling modulo |C_0|=1 (coord 0 shared core; outside coord 0, bipartite Levi girth = 8 > 6):
    levi_vecs = (
        (9, 2, -3, 0, 0),
        (-7, 0, 4, -5, 0),
        (11, 0, 0, 2, 3),
        (6, 0, 0, 0, 0),
    )
    # Out-of-core vectors (first 3) have unique-neighbor triangular minor on cols (1, 2, 3) with det = 2*4*2 = 16 != 0, rank = 3!
    levi_minor = tuple(tuple(levi_vecs[r][c] for c in (1, 2, 3)) for r in range(3))
    same((det_rat(levi_minor), q_rank(levi_vecs)), (Q(16), 4), "Levi-girth cross-sunflower nonsingular minor")

    # Adversarial short-cycle guardrails: K_{3,3} (girth 4, 9 edges, beta_1 = 4 > floor(9/4)=2) and K_4 coarsest-first 2-tree collapse.
    k33_vecs = tuple(
        tuple(1 if k == u else (-1 if k == 3 + v else 0) for k in range(6))
        for u in range(3) for v in range(3)
    )
    for row in k33_vecs:
        same((sum(row), sum(abs(x) for x in row)), (0, 2), "K_{3,3} graphic edge-difference row")
    beta_k33 = len(k33_vecs) - q_rank(k33_vecs)
    same((len(k33_vecs), q_rank(k33_vecs), beta_k33, beta_k33 > len(k33_vecs) // 4), (9, 5, 4, True), "K_{3,3} girth-4 cyclomatic excess")
    k4_tree2 = (((1, -1, 0, 0), 2), ((0, 1, -1, 0), 2), ((0, 0, 1, -1), 2))
    k4_tree1 = (((1, 0, -1, 0), 1), ((1, 0, 0, -1), 1), ((0, 1, 0, -1), 1))
    acc_k4 = simulate_downward_nested(k4_tree2 + k4_tree1)
    same((len(acc_k4), q_rank(tuple(v for v, _ in acc_k4))), (6, 3), "K_4 coarsest-first two-tree rank collapse")
    return lev_weight, tri_hits, sw_d4[3], forests_4, beta_k33


@cache
def nucmargin_stop_audit():
    # Loop 4: STOP 68W.nucmargin -> 68N.nucsp (zero-float Bose-Mesner K_6 witness, Family65N sqrt(3) ceiling, equality ceiling < 3, and (17a)/(17b) overlap blowup).
    m6 = matchings_k6()
    o6 = tuple(frozenset(u) for r in (1, 3, 5) for u in combinations(range(6), r))
    edges6 = tuple(combinations(range(6), 2))
    a0 = tuple(tuple(sum((a in u) ^ (b in u) for a, b in m) - 1 for m in m6) for u in o6)
    f_mat = tuple(tuple(Q(1 if x >= 1 else -1) for x in row) for row in a0)
    qt_mat = tuple(tuple(Q(2 * x - 1) for x in row) for row in a0)
    margins = {qt_mat[r][c] * f_mat[r][c] for r in range(32) for c in range(15)}
    same(margins, {Q(1), Q(3)}, "exact tie-shifted odd-integer margins {1, 3}")

    # 15x15 Gram matrices G_F = F^T F and G_Qt = Qt^T Qt, and exact rational Bose-Mesner orthogonal projectors E0, E1, E2:
    f_t = tuple(tuple(f_mat[r][c] for r in range(32)) for c in range(15))
    qt_t = tuple(tuple(qt_mat[r][c] for r in range(32)) for c in range(15))
    gf = mat_mul(f_t, f_mat)
    gqt = mat_mul(qt_t, qt_mat)
    e0 = tuple(tuple(Q(1, 15) for _ in range(15)) for _ in range(15))
    e1 = tuple(tuple(gf[i][j] / 32 - Q(2, 5) for j in range(15)) for i in range(15))
    e2 = tuple(tuple(Q(int(i == j)) - e0[i][j] - e1[i][j] for j in range(15)) for i in range(15))
    ident15 = tuple(tuple(Q(int(i == j)) for j in range(15)) for i in range(15))
    projs = (e0, e1, e2)
    for idx, pr in enumerate(projs):
        same(pr, tuple(tuple(pr[j][i] for j in range(15)) for i in range(15)), "Bose-Mesner projector symmetric")
        same(mat_mul(pr, pr), pr, "Bose-Mesner projector idempotent")
        for idx2 in range(idx + 1, 3):
            same(mat_mul(pr, projs[idx2]), tuple(tuple(Q(0) for _ in range(15)) for _ in range(15)), "Bose-Mesner orthogonal")
    sum_e = tuple(tuple(e0[i][j] + e1[i][j] + e2[i][j] for j in range(15)) for i in range(15))
    same(sum_e, ident15, "Bose-Mesner resolution of identity")
    same((mat_tr(e0), mat_tr(e1), mat_tr(e2)), (Q(1), Q(9), Q(5)), "Bose-Mesner multiplicities (1, 9, 5)")
    for i in range(15):
        for j in range(15):
            same(192 * e0[i][j] + 32 * e1[i][j], gf[i][j], "exact G_F = 192 E0 + 32 E1")
            same(288 * e0[i][j] + 128 * e1[i][j], gqt[i][j], "exact G_Qt = 288 E0 + 128 E1")
    # Normalized operator & nuclear invariants on 32x15 (N_L * N_R = 480):
    # ||A_F||_op^2 = 192/480 = 2/5 => ||A_F||_op^{-2} = 5/2;
    # ||A_Qt||_* = sqrt(288/480) + 9*sqrt(128/480) = sqrt(3/5) + 9*sqrt(4/15) = (7/5)*sqrt(15) => ||A_Qt||_*^2 = 147/5!
    inv_op_sq_f = Q(480, 192)
    # Cross-verify (sqrt(3/5) + 9*sqrt(4/15))^2 = 3/5 + 81*(4/15) + 18*sqrt((3/5)*(4/15)) = 3/5 + 108/5 + 18*(2/5) = 147/5:
    rad_prod_sq = Q(288, 480) * Q(128, 480)
    same(rad_prod_sq, Q(2, 5) ** 2, "rational cross-product square (2/5)^2")
    nuc_sq_qt = Q(288, 480) + 81 * Q(128, 480) + 18 * Q(2, 5)
    same((inv_op_sq_f, nuc_sq_qt), (Q(5, 2), Q(147, 5)), "exact K_6 nuclear-margin invariants")

    # At positive shift rho = 1/3, A_6(1/3) >= 1/3 > 0 everywhere so F_pos == +1 and ||A_{F_pos}||_op^{-2} == 1!
    f_pos_ones = sum((sum((a in u) ^ (b in u) for a, b in m) - 1 + Q(1, 3)) > 0 for u in o6 for m in m6)
    same(f_pos_ones, 480, "A_6(1/3) strictly positive all-ones sign")

    # Family65N 2-rectangle disjoint-union extremum ||A_F||_* = ||A_F||_op^{-1} = sqrt(3) on the 3x4 control-store matrix:
    f_fam65 = (
        (Q(-1), Q(1), Q(-1), Q(1)),
        (Q(-1), Q(-1), Q(1), Q(1)),
        (Q(-1), Q(-1), Q(-1), Q(-1)),
    )
    f_fam65_t = tuple(tuple(f_fam65[r][c] for r in range(3)) for c in range(4))
    gram_fam65 = mat_mul(f_fam65, f_fam65_t)
    same(gram_fam65, ((Q(4), Q(0), Q(0)), (Q(0), Q(4), Q(0)), (Q(0), Q(0), Q(4))), "Family65N 3x4 orthogonal row Gram 4*I_3")
    # Normalized A_{F_65} = F_65 / sqrt(12) has A A^T = (1/3) I_3 => all 3 singular values = 1/sqrt(3) => ||A||_*^2 = 3, ||A||_op^{-2} = 3!
    fam65_nuc_sq = Q(9) * Q(4, 12)
    same(fam65_nuc_sq, Q(3), "Family65N exact nuclear extremum squared = 3")

    # Equality F_eq = 2 I_N - J_N: at N=4, (2 I_4 - J_4)^2 = 4 I_4 so ||A||_op^{-1} = ||A||_* = 2; at N=8, ||A||_* = 3 - 4/8 = 5/2 < 3 vs theta = 8.
    feq4 = tuple(tuple(Q(1 if i == j else -1) for j in range(4)) for i in range(4))
    same(mat_mul(feq4, feq4), tuple(tuple(Q(4 if i == j else 0) for j in range(4)) for i in range(4)), "F_eq(4)^2 = 4*I_4")
    nuc_feq8 = Q(1 - Q(2, 8)) + 7 * Q(2, 8)
    same(nuc_feq8, Q(5, 2), "exact ||A_{F_eq(8)}||_* = 5/2 < 3")

    # #126 pinching 68W (17a)/(17b) overlap blowup across the L=15 overlapping edge-rectangle indicators M_e = 1_{T_e} of A_6(0):
    # Each M_e = u_e v_e^T with |u_e|_2^2 = 16, |v_e|_2^2 = 3 => ||M_e||_*^2 = 48 (unnormalized), sum_e ||M_e||_* = 15 * sqrt(48).
    # Left Gram A_e = M_e M_e^T = 3 (u_e u_e^T), so tr(A_e A_{e'}) = 9 (u_e^T u_{e'})^2!
    u_vecs = tuple(tuple(int((a in u) ^ (b in u)) for u in o6) for a, b in edges6)
    off_gram_a = 0
    for i in range(15):
        same(sum(u_vecs[i]), 16, "16 odd cuts per edge")
        for j in range(15):
            if i != j:
                ip = dot(u_vecs[i], u_vecs[j])
                off_gram_a += 9 * ip * ip
    # Compare (sum_{i=1}^{15} ||M_i||_*)^4 = 15^4 * 48^2 = 50625 * 2304 = 116640000 against (17a) 4th-power error term:
    # (2 * (15*14*1)^(3/4) * 2^(14/4) * off_gram_a^(1/4))^4 = 16 * (210)^3 * 2^14 * off_gram_a!
    lhs_sum_4th = (15 ** 4) * (48 ** 2)
    err_17a_4th = 16 * (210 ** 3) * (1 << 14) * off_gram_a
    same((off_gram_a, Q(err_17a_4th, lhs_sum_4th)), (120960, Q(2517630976)), "exact K_6 15-branch Gram overlap & error ratio")
    return nuc_sq_qt, fam65_nuc_sq, nuc_feq8, off_gram_a


def lit_true(mask, lit):
    bit = (mask >> (abs(lit) - 1)) & 1
    return bool(bit) if lit + abs(lit) else not bool(bit)


def violates_ban(mask, word):
    return all(lit_true(mask, lit) for lit in word)


def solve_w_oracle(n_vars, bans, extra_quats=0, custom_seeds=None):
    models = tuple(range(1 << n_vars))
    if any(not any(violates_ban(m, w) for w in bans) for m in models):
        raise RuntimeError("expected unsatisfiable ban system")
    lits = tuple(v for i in range(1, n_vars + 1) for v in (i, -i))
    if custom_seeds is None:
        seeds = (
            (frozenset(),)
            + tuple(frozenset((a,)) for a in lits)
            + tuple(frozenset((a, b)) for idx, a in enumerate(lits) for b in lits[idx + 1:] if a != -b)
        )
    else:
        seeds = tuple(frozenset(s) for s in custom_seeds)
    lmask = {lit: sum(1 << m for m in models if lit_true(m, lit)) for lit in lits}
    bmask = {w: sum(1 << m for m in models if violates_ban(m, w)) for w in bans}
    full_mask = (1 << (1 << n_vars)) - 1
    short_bans = tuple(w for w in bans if len(w) <= 2)
    pass_hist = Counter()
    eligible = empty_fails = clash_fails = 0
    for seed in seeds:
        if any(w <= seed for w in short_bans):
            continue
        eligible += 1
        pins = set(seed)
        for passes in range(1, len(lits) + 1):
            pm = full_mask
            for p in pins:
                pm &= lmask[p]
            base_kill = 0
            quats = []
            hit_empty = False
            for w in bans:
                if any(-lit in pins for lit in w):
                    continue
                rem_len = len(w - pins)
                if rem_len == 0:
                    hit_empty = True
                    break
                if rem_len <= 3:
                    base_kill |= bmask[w]
                elif rem_len == 4:
                    quats.append(bmask[w])
            if hit_empty:
                empty_fails += 1
                break
            base_surv = pm & ~base_kill
            if base_surv == 0:
                empty_fails += 1
                break
            k_pick = min(extra_quats, len(quats))
            exports = set()
            query_unsat = False
            for extra in combinations(quats, k_pick):
                q_kill = 0
                for qm in extra:
                    q_kill |= qm
                sv = base_surv & ~q_kill
                if sv == 0:
                    query_unsat = True
                else:
                    for lit in lits:
                        if lit not in pins and -lit not in pins:
                            if (sv & ~lmask[lit]) == 0:
                                exports.add(lit)
            if query_unsat:
                empty_fails += 1
                break
            if any(-lit in exports for lit in exports):
                clash_fails += 1
                break
            if not exports:
                pass_hist[passes] += 1
                break
            pins |= exports
        else:
            raise RuntimeError("pass bound exceeded")
    return eligible, empty_fails, clash_fails, tuple(pass_hist[p] for p in (1, 2, 3))


def parity_bans_from_rows(row_tuples):
    bans = []
    m_len = len(row_tuples)
    for idx, blk in enumerate(row_tuples):
        rhs = int(idx == m_len - 1)
        for signs in product((-1, 1), repeat=len(blk)):
            if (signs.count(1) % 2) != rhs:
                bans.append(frozenset(s * v for s, v in zip(signs, blk, strict=True)))
    return tuple(bans)


@cache
def four_xor_exact_threshold():
    # Loop 5: Unconditional W_0 closure of all N <= 9 4-XORs vs sharp N = 10 K_5 Tseitin W_0..W_3 stall and W_4 closure!
    killed_by_missed_pairs = []
    for n_v in (7, 8, 9):
        for m_eq in range((n_v + 1) // 2, n_v + 1):
            have = m_eq * comb(n_v - 4, 2)
            need = comb(n_v, 2) * max(1, m_eq - n_v + 3)
            if have < need:
                killed_by_missed_pairs.append((n_v, m_eq))
    same(
        tuple(killed_by_missed_pairs),
        ((7, 4), (7, 5), (7, 6), (7, 7), (8, 4), (8, 7), (8, 8), (9, 9)),
        "exact 4-XOR missed-pair elimination table",
    )
    # [9, 6, 4] punctured sphere-packing obstruction: 2^6 * (1 + 8) = 576 > 256 = 2^8!
    same(((1 << 6) * (1 + 8), 1 << 8, (1 << 6) * 9 > (1 << 8)), (576, 256, True), "[9,6,4] Hamming sphere-packing impossibility")

    # Concrete N=8 (AG(3,2) / RM(1,3) 4-plane dependency + extremal m=5 (4^2, 2^6)) and N=9 (extremal m=5, m=6, m=7) 4-XOR W_0 closures:
    xor8_ag32 = ((1, 2, 3, 4), (1, 2, 5, 6), (3, 4, 7, 8), (5, 6, 7, 8))
    xor8_m5 = ((1, 2, 3, 4), (1, 2, 5, 6), (1, 2, 7, 8), (1, 2, 3, 5), (4, 6, 7, 8))
    xor9_m5 = ((1, 2, 3, 4), (1, 2, 5, 6), (1, 3, 7, 8), (1, 4, 5, 9), (6, 7, 8, 9))
    xor9_m6 = ((1, 2, 4, 5), (1, 2, 6, 7), (1, 3, 4, 8), (1, 3, 6, 9), (2, 3, 5, 8), (2, 3, 7, 9))
    xor9_m7 = ((1, 2, 3, 6), (1, 2, 4, 7), (1, 3, 5, 8), (2, 4, 5, 9), (3, 4, 5, 6), (1, 4, 8, 9), (2, 3, 5, 7))
    closure_fails = []
    for n_v, rows in ((8, xor8_ag32), (8, xor8_m5), (9, xor9_m5), (9, xor9_m6), (9, xor9_m7)):
        # Verify valid minimal 4-XOR dependency (every column has even positive degree, rows have weight 4):
        col_cnt = Counter(v for r in rows for v in r)
        same((len(col_cnt), all(len(r) == 4 for r in rows), all(c % 2 == 0 for c in col_cnt.values())), (n_v, True, True), "4-XOR even column weights")
        bans = parity_bans_from_rows(rows)
        _, emp, cl, _ = solve_w_oracle(n_v, bans, 0)
        closure_fails.append(emp + cl)
    same(tuple(closure_fails), (32, 68, 16, 48, 56), "N=8 and N=9 extremal 4-XOR W_0 failure counts")

    # N=10 sharp threshold: K_5 odd-charge Tseitin 4-XOR (10 edge vars, 5 equations, 40 bans, 0 binary consequences).
    edges5 = tuple(combinations(range(5), 2))
    k5_rows = tuple(tuple(idx + 1 for idx, e in enumerate(edges5) if v in e) for v in range(5))
    k5_bans = parity_bans_from_rows(k5_rows)
    same(len(k5_bans), 40, "K_5 Tseitin 40 quaternary bans")

    # Verify combinatorial boundary expansion |delta_{K_5 \ P}(U)| >= 2 for EVERY |P| <= 2 and nonempty U <= V(P):
    cut_vals = []
    for r_p in (1, 2):
        for p_edges in combinations(range(10), r_p):
            p_set = set(p_edges)
            vp = sorted({v for e_idx in p_edges for v in edges5[e_idx]})
            for r_u in range(1, len(vp) + 1):
                for u_sub in combinations(vp, r_u):
                    u_set = set(u_sub)
                    bd = sum(
                        (edges5[e_idx][0] in u_set) ^ (edges5[e_idx][1] in u_set)
                        for e_idx in range(10) if e_idx not in p_set
                    )
                    cut_vals.append(bd)
    min_cut_free = min(cut_vals)
    same((len(cut_vals), min_cut_free, max(cut_vals)), (465, 2, 6), "K_5\\P boundary expansion >= 2 across all 465 vertex subsets")

    wb_ledger = []
    for b_win in (0, 1, 2, 3, 4):
        el_b, emp_b, cl_b, hist_b = solve_w_oracle(10, k5_bans, b_win)
        same(el_b, 201, "all 201 seeds eligible (empty binary closure)")
        if b_win <= 3:
            same((emp_b, cl_b, hist_b), (0, 0, (201, 0, 0)), "K_5 Tseitin stalls W_0..W_3 in 1 pass")
        else:
            same((emp_b, cl_b), (0, 60), "K_5 Tseitin closes at W_4 with 60 matching-seed clashes")
        wb_ledger.append((emp_b, cl_b))
    return tuple(closure_fails), min_cut_free, tuple(wb_ledger)


@cache
def pure_guard_nine_audit():
    # Loop 6: p=1 exact guard-projection isomorphism, p=2 pair-incidence ratio law, and g=6 p=3 (N=9) K_4 / DoubleEdge 108/160 source collapse!
    # 1) p=1 exact pass-by-pass isomorphism at g=6, p=1 (N=7) vs resolved 6-variable pure-guard system I':
    b_plus7 = (1, -2, 3)
    b_minus7 = (-1, 4, -5)
    i_base = (
        frozenset((-1, 2, -3, 6)),
        frozenset((-1, 2, -3, -6)),
        frozenset((1, -4, 5, 6)),
        frozenset((1, -4, 5, -6)),
    )
    p_bins = tuple(frozenset((u, 7)) for u in b_plus7) + tuple(frozenset((w, -7)) for w in b_minus7)
    res_bins = tuple(frozenset((u, w)) for u in b_plus7 for w in b_minus7 if u != -w)
    sys_p1_raw = i_base + p_bins
    sys_p1 = i_base + res_bins + p_bins
    sys_g6 = i_base + res_bins
    glits6 = tuple(v for i in range(1, 7) for v in (i, -i))
    gseeds6 = ((),) + tuple((a,) for a in glits6) + tuple((a, b) for idx, a in enumerate(glits6) for b in glits6[idx + 1:] if a != -b)
    r_p1_raw = solve_w_oracle(7, sys_p1_raw, 0, gseeds6)
    r_p1 = solve_w_oracle(7, sys_p1, 0, gseeds6)
    r_g6 = solve_w_oracle(6, sys_g6, 0, gseeds6)
    same(
        (r_p1_raw, r_p1, r_g6),
        ((73, 72, 0, (1, 0, 0)), (65, 64, 0, (1, 0, 0)), (65, 64, 0, (1, 0, 0))),
        "p=1 exact pure-guard seed W_0 isomorphism",
    )

    # 2) p=2 pair-seed incidence ratio C(g,2) / (2^(g-3) * C(g-4, 2)): > 1 for g=6 (15/8), < 1 for g=7 (7/16).
    ratios_p2 = tuple(Q(comb(g, 2), (1 << (g - 3)) * comb(g - 4, 2)) for g in (6, 7, 8))
    same(ratios_p2, (Q(15, 8), Q(7, 16), Q(7, 48)), "p=2 pure-guard pair-incidence ratios")

    # 3) g=6, p=3 (N=9): K_4 and DoubleEdge 3-regular multigraph classification & 108/160 arbitrary-depth source-triple collapse!
    triples6 = tuple(
        tuple(c * s for c, s in zip(comb_v, sgns, strict=True))
        for comb_v in combinations(range(1, 7), 3)
        for sgns in product((1, -1), repeat=3)
    )
    same(len(triples6), 160, "160 signed guard triples on g=6")
    endings = (
        ("K4", ((1, 2, 3), (-1, 4, 5), (-2, -4, 6), (-3, -5, -6))),
        ("DoubleEdge", ((1, 2, 3), (-1, -2, 4), (5, 6, -3), (-5, -6, -4))),
    )
    killed_counts = []
    multi_step_fails = []
    for label, finals in endings:
        used_lits = tuple(u for f in finals for u in f)
        same(len(set(used_lits)), 12, f"{label} partitions all 12 signed literals")
        neg_cubes = tuple(
            frozenset(m for m in range(64) if all(not lit_true(m, u) for u in f))
            for f in finals
        )
        pair_ov = sum(len(c1 & c2) for c1, c2 in combinations(neg_cubes, 2))
        for cb in neg_cubes:
            same(len(cb), 8, "8-point negated triple subcube")
        sg = tuple(m for m in range(64) if all(any(lit_true(m, u) for u in f) for f in finals))
        same((pair_ov, len(sg)), (0, 32) if label == "K4" else (2, 34), f"{label} negated-cube overlap and |S_good|")
        corners = tuple(product((7, -7), (8, -8), (9, -9)))
        b_corners = tuple(finals[2 * int(z[0] * 8 != z[1] * 7) + int(z[0] * 9 != z[2] * 7)] for z in corners)
        killed_src = surv_class = surv_cycle = 0
        f_var_sets = tuple(frozenset(abs(u) for u in f) for f in finals)
        for s0 in triples6:
            s1, s2, s3 = s0
            dies = False
            for p2 in ((-s1, -s2, s3), (-s1, s2, -s3), (s1, -s2, -s3)):
                m2 = tuple(m for m in sg if all(lit_true(m, l) for l in p2))
                if not m2:
                    dies = True
                    break
                pins = set(p2)
                for gv in range(1, 7):
                    for gl in (gv, -gv):
                        if all(lit_true(m, gl) for m in m2):
                            pins.add(gl)
                alive_z = tuple(z for z, bz in zip(corners, b_corners, strict=True) if not (set(bz) & pins))
                if not alive_z or any(len({z[c] for z in alive_z}) == 1 for c in range(3)):
                    dies = True
                    break
            if dies:
                killed_src += 1
            else:
                vset = frozenset(abs(u) for u in s0)
                if vset in f_var_sets:
                    surv_class += 1
                else:
                    surv_cycle += 1
        same((killed_src, surv_class, surv_cycle), (108, 20, 32), f"{label} 108/160 arbitrary-depth source collapse")
        killed_counts.append(killed_src)

        # Concrete 2-step DAG rooted at a surviving 3-cycle source s0 = (1, 2, 4) (on K4) or (1, 3, 5) (on DoubleEdge) still closes via mixed seeds!
        if label == "K4":
            src0 = (1, 2, 4)
            mids = ((1, 2, 5), (2, 4, 5), (1, 5, 6), (1, -3, -5))
        else:
            src0 = (1, 3, 5)
            mids = ((1, 3, 4), (3, 4, 5), (1, 5, 6), (1, 3, -4))
        dag_bans = [frozenset(-x for x in src0)]
        for mid_t, fin_t in zip(mids, finals, strict=True):
            for g_cl, d_cl in ((src0, mid_t), (mid_t, fin_t)):
                check(not any(-u in d_cl for u in g_cl), "link free of opposite literals")
                for u in g_cl:
                    if u not in d_cl:
                        dag_bans.append(frozenset((u, *(-x for x in d_cl))))
        for z, bz in zip(corners, b_corners, strict=True):
            for u in bz:
                dag_bans.append(frozenset((u, *z)))
        _, emp_d, cl_d, _ = solve_w_oracle(9, tuple(set(dag_bans)), 0)
        multi_step_fails.append(emp_d + cl_d)
    same((tuple(killed_counts), tuple(multi_step_fails)), ((108, 108), (59, 56)), "K_4 & DoubleEdge source audit")
    return r_p1[1] + r_p1[2], ratios_p2[0], ratios_p2[1], tuple(killed_counts), tuple(multi_step_fails)


def negative_controls(witness):
    changes = (
        ("underprice_uplus1_psd", "uplus1_psd_rank", "uplus1_psd", 2),
        ("overstate_uplus1_margin", "uplus1_neg_margin", "uplus1_min_neg", 9),
        ("inflate_fam65_copy0_true", "fam65_copy0_census", "fam65_copy0", 48),
        ("inflate_fam65_late_true", "fam65_late_census", "fam65_late", 8),
        ("underprice_schur_xmerge", "schur_xmerge_rank9", "x9_rank", 4),
        ("claim_a6_no_piecewise_cover", "a6_piecewise_leaves", "a6_leaves", 32),
        ("drop_a6_three_cross_overlap", "a6_three_cross_count", "a6_three_cross", 0),
        ("claim_linear_eq_rect_density", "eq_rect_sharp_sq", "eq_rect_unif6", Q(1, 6)),
        ("overstate_band_max_rect", "band_max_rect_val", "band_rect", Q(7, 24)),
        ("break_quantile_block_cap", "quantile_blocks_cnt", "q_blocks", 9),
        ("collapse_shifted_ip_rank", "shifted_ip_rank16", "mip16_rank", 2),
        ("use_time_greedy_on_triangle", "rado_edmonds_triangle", "tri_opt_wt", Q(3, 4)),
        ("violate_sheared_tri_volume", "sheared_tri_hits", "tri_sheared_hits", 200),
        ("corrupt_a21_free_slack", "a21_free_ledger_slack", "a21_slack", Q(4)),
        ("exceed_a21_shifted_cap", "a21_delta4_max_price", "a21_d4_price", Q(18)),
        ("miss_petersen_girth5_forests", "petersen_4edge_forests", "pet_forests4", 1364),
        ("singular_levi_cross_minor", "levi_minor_det", "levi_det", Q(0)),
        ("assume_naive_girth_div_k33", "k33_cyclomatic_four", "k33_beta1", 2),
        ("ignore_k4_two_tree_collapse", "k4_two_tree_rank", "k4_rank2", 6),
        ("inflate_k6_nuclear_norm", "k6_bose_mesner_nuc", "k6_nuc_sq", Q(256)),
        ("corrupt_k6_bose_mults", "k6_bose_multiplicities", "k6_bose_tr", (Q(1), Q(10), Q(4))),
        ("inflate_fam65_nuclear_bound", "fam65_sqrt3_ceiling", "fam65_nuc2", Q(9)),
        ("inflate_eq8_nuclear_norm", "eq8_nuclear_val", "feq8_nuc", Q(8)),
        ("claim_17a_pinches_overlap", "pinching_17a_overlap", "off_gram_15", 0),
        ("allow_9_6_4_code", "hamming_9_6_4_sphere", "sphere_9_6", 256),
        ("claim_n8_ag32_4xor_stalls", "n8_ag32_closure", "xor8_ag32_fails", 0),
        ("claim_n9_m7_4xor_stalls", "n9_m7_closure", "xor9_m7_fails", 0),
        ("understate_k5_cut_expansion", "k5_boundary_three", "k5_min_bd", 1),
        ("claim_k5_closes_at_w1", "k5_tseitin_w_threshold", "k5_min_wb", 1),
        ("claim_k5_closes_at_w3", "k5_tseitin_w_threshold", "k5_min_wb", 3),
        ("wrong_k5_w4_clash_count", "k5_w4_sixty_clashes", "k5_w4_clashes", 90),
        ("break_p1_guard_isomorphism", "p1_resolution_fails", "p1_g6_fails", 0),
        ("flip_p2_g6_g7_threshold", "p2_ratio_g6_gt_1", "p2_g6_ratio", Q(7, 16)),
        ("Flip_p2_g7_above_1", "p2_ratio_g7_lt_1", "p2_g7_ratio", Q(15, 8)),
        ("miss_k4_108_source_kills", "g6_p3_source_kills", "k4_de_killed", (0, 0)),
        ("claim_2step_g6_dag_stalls", "g6_p3_2step_closure", "g6_2step_fails", (0, 0)),
    )
    return {name: (key, {**witness, field: value}) for name, key, field, value in changes}


def data_checks():
    witness = dict(
        uplus1_psd=3,
        uplus1_min_neg=4,
        fam65_copy0=8,
        fam65_late=1,
        x9_rank=5,
        a6_leaves=15,
        a6_three_cross=120,
        eq_rect_unif6=Q(1, 36),
        band_rect=Q(1, 24),
        q_blocks=4,
        mip16_rank=16,
        tri_opt_wt=Q(35, 8),
        tri_sheared_hits=71,
        a21_slack=Q(265, 56),
        a21_d4_price=Q(451, 26),
        pet_forests4=1365,
        levi_det=Q(16),
        k33_beta1=4,
        k4_rank2=3,
        k6_nuc_sq=Q(147, 5),
        k6_bose_tr=(Q(1), Q(9), Q(5)),
        fam65_nuc2=Q(3),
        feq8_nuc=Q(5, 2),
        off_gram_15=120960,
        sphere_9_6=576,
        xor8_ag32_fails=32,
        xor9_m7_fails=56,
        k5_min_bd=2,
        k5_min_wb=4,
        k5_w4_clashes=60,
        p1_g6_fails=pure_guard_nine_audit()[0],
        p2_g6_ratio=Q(15, 8),
        p2_g7_ratio=Q(7, 16),
        k4_de_killed=(108, 108),
        g6_2step_fails=(59, 56),
    )
    rules = {
        "uplus1_psd_rank": lambda w: w["uplus1_psd"] == 1 + 2,
        "uplus1_neg_margin": lambda w: w["uplus1_min_neg"] == factorial(2) ** 2,
        "fam65_copy0_census": lambda w: w["fam65_copy0"] == bounded_slack_and_schur_merges()[1],
        "fam65_late_census": lambda w: w["fam65_late"] == bounded_slack_and_schur_merges()[2],
        "schur_xmerge_rank9": lambda w: w["x9_rank"] == 5,
        "a6_piecewise_leaves": lambda w: w["a6_leaves"] == comb(6, 2),
        "a6_three_cross_count": lambda w: w["a6_three_cross"] == piecewise_matching_and_rect_extract()[0],
        "eq_rect_sharp_sq": lambda w: w["eq_rect_unif6"] == Q(1, 6) ** 2,
        "band_max_rect_val": lambda w: w["band_rect"] == piecewise_matching_and_rect_extract()[1],
        "quantile_blocks_cnt": lambda w: w["q_blocks"] == piecewise_matching_and_rect_extract()[2],
        "shifted_ip_rank16": lambda w: w["mip16_rank"] == piecewise_matching_and_rect_extract()[3][-1],
        "rado_edmonds_triangle": lambda w: w["tri_opt_wt"] == matroid_greedy_nonpart_rcp()[0],
        "sheared_tri_hits": lambda w: w["tri_sheared_hits"] == matroid_greedy_nonpart_rcp()[1],
        "a21_free_ledger_slack": lambda w: w["a21_slack"] == Q(6, 7) * 21 - 13 - Q(1, 8) - Q(1, 7),
        "a21_delta4_max_price": lambda w: w["a21_d4_price"] == matroid_greedy_nonpart_rcp()[2],
        "petersen_4edge_forests": lambda w: w["pet_forests4"] == matroid_greedy_nonpart_rcp()[3],
        "levi_minor_det": lambda w: w["levi_det"] == Q(16),
        "k33_cyclomatic_four": lambda w: w["k33_beta1"] == matroid_greedy_nonpart_rcp()[4],
        "k4_two_tree_rank": lambda w: w["k4_rank2"] == 4 - 1,
        "k6_bose_mesner_nuc": lambda w: w["k6_nuc_sq"] == nucmargin_stop_audit()[0],
        "k6_bose_multiplicities": lambda w: w["k6_bose_tr"] == (Q(1), Q(9), Q(5)),
        "fam65_sqrt3_ceiling": lambda w: w["fam65_nuc2"] == nucmargin_stop_audit()[1],
        "eq8_nuclear_val": lambda w: w["feq8_nuc"] == nucmargin_stop_audit()[2],
        "pinching_17a_overlap": lambda w: w["off_gram_15"] == nucmargin_stop_audit()[3],
        "hamming_9_6_4_sphere": lambda w: w["sphere_9_6"] == (1 << 6) * 9,
        "n8_ag32_closure": lambda w: w["xor8_ag32_fails"] == four_xor_exact_threshold()[0][0],
        "n9_m7_closure": lambda w: w["xor9_m7_fails"] == four_xor_exact_threshold()[0][4],
        "k5_boundary_three": lambda w: w["k5_min_bd"] == four_xor_exact_threshold()[1],
        "k5_tseitin_w_threshold": lambda w: four_xor_exact_threshold()[2][w["k5_min_wb"]] == (0, 60),
        "k5_w4_sixty_clashes": lambda w: w["k5_w4_clashes"] == four_xor_exact_threshold()[2][4][1],
        "p1_resolution_fails": lambda w: w["p1_g6_fails"] == pure_guard_nine_audit()[0],
        "p2_ratio_g6_gt_1": lambda w: w["p2_g6_ratio"] == pure_guard_nine_audit()[1],
        "p2_ratio_g7_lt_1": lambda w: w["p2_g7_ratio"] == pure_guard_nine_audit()[2],
        "g6_p3_source_kills": lambda w: w["k4_de_killed"] == pure_guard_nine_audit()[3],
        "g6_p3_2step_closure": lambda w: w["g6_2step_fails"] == pure_guard_nine_audit()[4],
    }
    return witness, rules, negative_controls(witness)


def main():
    print("schur", bounded_slack_and_schur_merges(), "piecewise", piecewise_matching_and_rect_extract())
    print("matroid_rcp", matroid_greedy_nonpart_rcp(), "nuc_stop", nucmargin_stop_audit())
    print("xor10", four_xor_exact_threshold(), "guard9", pure_guard_nine_audit())
    good, rules, damage = data_checks()
    same(len(damage), 36, "corruptions")
    for name, rule in rules.items():
        check(rule(good), name)
    for name, (key, obj) in damage.items():
        same(next((k for k, test in rules.items() if not test(obj)), None), key, name)
    print("targeted", len(damage))


if __name__ == "__main__":
    main()
