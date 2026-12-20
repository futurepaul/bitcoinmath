"""Seam 69W. Exact rational audits of signedtri STOP, dense CAPP, B^2 entropy, and FEQ rank."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(tag, actual, expected):
    if actual != expected:
        raise RuntimeError(f"{tag}: got {actual!r}, expected {expected!r}")


def record(log, tag, actual, expected):
    check(tag, actual, expected)
    check("duplicate " + tag, tag in log, False)
    log[tag] = actual


def avg(xs):
    items = tuple(xs)
    return F(sum(items), len(items))


def dot(a, b):
    return F(sum(x * y for x, y in zip(a, b, strict=True)))


def sgn(x):
    return 1 if x >= 0 else -1


def cube(k):
    return tuple(product((0, 1), repeat=k))


def signs_cube(k):
    return tuple(product((1, -1), repeat=k))


def fwht(vals):
    w = [F(v) for v in vals]
    n = len(w)
    step = 1
    merges = 0
    while step < n:
        for base in range(0, n, 2 * step):
            for idx in range(base, base + step):
                u, v = w[idx], w[idx + step]
                w[idx], w[idx + step] = u + v, u - v
                merges += 1
        step = step * 2
    check("fwht butterfly count", 2 * merges, n * (n.bit_length() - 1))
    return [v / n for v in w]


def solve_lsq(rows):
    feats, ys = zip(*rows, strict=True)
    d = len(feats[0])
    cols = tuple(zip(*feats, strict=True))
    mat = [[dot(c1, c2) for c2 in cols + (ys,)] for c1 in cols]
    ans = [F(0)] * d
    pivots = []
    for col in range(d):
        rank_now = len(pivots)
        piv = next((r for r in range(rank_now, d) if mat[r][col] != 0), None)
        if piv is None:
            continue
        mat[rank_now], mat[piv] = mat[piv], mat[rank_now]
        pv = mat[rank_now][col]
        mat[rank_now] = [v / pv for v in mat[rank_now]]
        for r in range(d):
            if r != rank_now and mat[r][col] != 0:
                fac = mat[r][col]
                mat[r] = [a - fac * b for a, b in zip(mat[r], mat[rank_now], strict=True)]
        pivots.append(col)
    for idx, col in enumerate(pivots):
        ans[col] = mat[idx][-1]
    errs = [dot(ans, x) - y for x, y in rows]
    orth_checks = 0
    for c in cols:
        check("normal eq orthogonality", dot(errs, c), F(0))
        orth_checks += 1
    check("normal eq column count", orth_checks, d)
    mse = avg(e ** 2 for e in errs)
    return ans, mse, len(pivots)


def mat_mul(a, b):
    rows_a, cols_a = len(a), len(a[0])
    rows_b, cols_b = len(b), len(b[0])
    check("mat_mul dims", cols_a, rows_b)
    return [[F(sum(a[i][k] * b[k][j] for k in range(cols_a)))
             for j in range(cols_b)] for i in range(rows_a)]


def mat_transpose(a):
    return [list(col) for col in zip(*a, strict=True)]


def mat_rank(a):
    m = [[F(v) for v in row] for row in a]
    rows, cols = len(m), len(m[0])
    rk = 0
    visited_cols = 0
    for col in range(cols):
        visited_cols += 1
        piv = next((r for r in range(rk, rows) if m[r][col] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        pv = m[rk][col]
        m[rk] = [v / pv for v in m[rk]]
        for r in range(rows):
            if r != rk and m[r][col] != 0:
                fac = m[r][col]
                m[r] = [u - fac * v for u, v in zip(m[r], m[rk], strict=True)]
        rk += 1
    check("mat_rank visited cols", visited_cols, cols)
    return rk


def maj3(a, b, c):
    return int(a + b + c >= 2)


def loop1_signedtri_stop(log):
    # Target C: TRY 68F.signedtri -> 68W.tridigit => STOP (Proposition 1.1).
    check("sgn tie and sign boundaries", (sgn(-1), sgn(0), sgn(2)), (-1, 1, 1))
    check("maj3 threshold boundaries", (maj3(1, 0, 0), maj3(1, 1, 0), maj3(1, 1, 1)), (0, 1, 1))

    # 1. Disjoint MAJ_3 cubic-parity bank on {0,1}^9 (m=3 triples, decreasing weights w=(4, -1, 1)):
    xs9 = cube(9)
    w_dec = (4, -1, 1)

    def digit9(x, wts):
        return (wts[0] * maj3(x[0], x[1], x[2])
                + wts[1] * maj3(x[3], x[4], x[5])
                + wts[2] * maj3(x[6], x[7], x[8]))

    fit_raw9, mse_raw9, rk_raw9 = solve_lsq([((1,) + x, digit9(x, w_dec)) for x in xs9])
    record(log, "maj3 raw affine mse and rank", (mse_raw9, rk_raw9), (F(9, 8), 10))

    cubic_checks = 0
    atom_sq_total = F(0)
    for x in xs9:
        pred = dot(fit_raw9, (1,) + x)
        cubic_rad = F(1, 4) * (
            4 * ((-1) ** (x[0] ^ x[1] ^ x[2]))
            - ((-1) ** (x[3] ^ x[4] ^ x[5]))
            + ((-1) ** (x[6] ^ x[7] ^ x[8]))
        )
        check("maj3 cubic parity residual", F(digit9(x, w_dec)) - pred, cubic_rad)
        for blk in (0, 3, 6):
            atom = F(maj3(x[blk], x[blk + 1], x[blk + 2])) - F(x[blk] + x[blk + 1] + x[blk + 2], 2) + F(1, 4)
            atom_sq_total += atom ** 2
        cubic_checks += 1
    check("maj3 cubic check count", cubic_checks, 512)
    record(log, "maj3 flat atom squared sum", atom_sq_total, F(96))

    # Adjoining ALL comb(6, 2) = 15 pairwise MOD_2 parities on 2 triples (6 bits, w=(4,-1))
    # yields zero MSE drop (17/16 -> 17/16), contrasting 68W's paired AND_2 collapse!
    xs6 = cube(6)
    rows_p2 = [
        ((1,) + x + tuple(x[i] ^ x[j] for i, j in combinations(range(6), 2)),
         4 * maj3(x[0], x[1], x[2]) - maj3(x[3], x[4], x[5]))
        for x in xs6
    ]
    _, mse_p2_6, rk_p2_6 = solve_lsq(rows_p2)
    record(log, "maj3 pairwise mod2 zero drop", (mse_p2_6, rk_p2_6), (F(17, 16), 22))

    # 2. Coding-theoretic adaptive MOD_2-parity isolation audit:
    # Exhaustively test all 511 nonzero dim-1 parity subspaces V = {0, mask} in F_2^9,
    # verifying |(m - c) + c_aff| <= 1 and |[3] \ I_iso(V)| <= 2 * dim(V) = 2 (attained on 3 Form-B masks).
    tri_masks = (7, 7 << 3, 7 << 6)
    aff_ball = (0,) + tuple(1 << b for b in range(9))
    hist_non_iso = [0, 0, 0, 0]
    subspace_visits = 0
    for mask in range(1, 512):
        v_sub = (0, mask)
        non_iso = 0
        for i in range(3):
            cls_i = [j for j in range(3) if (tri_masks[i] ^ tri_masks[j]) in v_sub]
            aff_hit = any((tri_masks[j] ^ u) in v_sub for j in cls_i for u in aff_ball)
            if len(cls_i) > 1 or aff_hit:
                non_iso += 1
        hist_non_iso[non_iso] += 1
        subspace_visits += 1
    check("dim1 parity subspace count", subspace_visits, 511)
    record(log, "dim1 parity isolation histogram", tuple(hist_non_iso), (478, 30, 3, 0))

    # Verify leaf raw-bit affine MSE on Form-A leaf (x1 ^ x2 == 1, absorbs T_0 via raw x0 -> MSE 1/8, rank 9)
    # and Form-B leaf ((T_1 ^ T_2)(x) == 1 on w=(1, 4, 4) -> cancels BOTH heavy triples on odd leaf, MSE 1/16,
    # proving |[m] \ I_iso| <= 2Q is sharp on worst-case leaves while even leaf jumps to 65/16!).
    dom_fa = [x for x in xs9 if (x[1] ^ x[2]) == 1]
    _, mse_fa, rk_fa = solve_lsq([((1,) + x, digit9(x, w_dec)) for x in dom_fa])
    w_heavy2 = (1, 4, 4)
    dom_fb_odd = [x for x in xs9 if (x[3] ^ x[4] ^ x[5] ^ x[6] ^ x[7] ^ x[8]) == 1]
    dom_fb_even = [x for x in xs9 if (x[3] ^ x[4] ^ x[5] ^ x[6] ^ x[7] ^ x[8]) == 0]
    check("leaf domain sizes", (len(dom_fa), len(dom_fb_odd), len(dom_fb_even)), (256, 256, 256))
    _, mse_fb_odd, rk_fb_odd = solve_lsq([((1,) + x, digit9(x, w_heavy2)) for x in dom_fb_odd])
    _, mse_fb_even, _ = solve_lsq([((1,) + x, digit9(x, w_heavy2)) for x in dom_fb_even])
    record(log, "adaptive parity leaf sharpness",
           (mse_fa, rk_fa, mse_fb_odd, rk_fb_odd, mse_fb_even),
           (F(1, 8), 9, F(1, 16), 10, F(65, 16)))

    # 3. 68F (6) decreasing-multiplicity branch-dependent ordered trimming (w1=4 > w2=1, L1=4, L2=1, s=3)
    # on 66W (2) bank (m=3, l=2, 64 inputs) + Pythagoras excess on MAJ_3:
    def bank_row(w):
        x0, x1, x2, c0, c1, b = w
        z = c0 * c1
        return (x0, x1, x2, (1 - x0) * (1 - z), (1 - x1) * (1 - z), (1 - x2) * (1 - z), b)

    scores6 = {w: sum(bank_row(w)) for w in xs6}
    z0_pts = [w for w in xs6 if w[3] * w[4] == 0]
    check("z0 count 66w bank", len(z0_pts), 48)
    pool1 = set(z0_pts[:12])
    s_wt, l1_cut, l2_cut = F(3), F(4), F(1)
    u_unif = F(1, len(xs6))

    lhs_ord = F(0)
    rel1_ord = F(0)
    rel2_ord = F(0)
    ord_pairs = 0
    boundary_band_hits = 0
    for u in xs6:
        lu = s_wt * u_unif + F(int(u in pool1))
        off = 12 + 6 * (u[0] + 2 * u[1])
        pool2_u = set(z0_pts[off:off + 12])
        check("branch pool2 size", len(pool2_u), 12)
        for v in xs6:
            lv = s_wt * u_unif + F(int(v in pool2_u))
            diff_uv = abs(scores6[u] - scores6[v])
            if diff_uv == 1:
                boundary_band_hits += 1
            kv = F(int(diff_uv <= 1))
            lhs_ord += lu * lv * kv
            rel1_ord += u_unif * lv * kv
            rel2_ord += lu * u_unif * kv
            ord_pairs += 1
    check("ordered trimming grid and diff1 hits", (ord_pairs, boundary_band_hits), (4096, 1792))
    rhs_ord = 6 * s_wt * (rel1_ord + rel2_ord) + (6 * l1_cut) * (6 * l2_cut)
    record(log, "ordered trimming band slack", (lhs_ord, rhs_ord), (F(438579, 2048), F(311193, 512)))

    def maj3_pair_digit(x):
        return 4 * maj3(x[0], x[1], x[2]) - maj3(x[3], x[4], x[5])

    emp_pool = [x for x in xs6 if maj3_pair_digit(x) >= 3]
    check("emp_pool boundary count", len(emp_pool), 32)
    fit_opt6, mse_opt6, _ = solve_lsq([((1,) + x, maj3_pair_digit(x)) for x in xs6])
    fit_emp6, _, _ = solve_lsq([((1,) + x, maj3_pair_digit(x)) for x in xs6 + tuple(emp_pool)])
    mse_emp6 = avg((F(maj3_pair_digit(x)) - dot(fit_emp6, (1,) + x)) ** 2 for x in xs6)
    diff_emp6 = avg((dot(fit_emp6, (1,) + x) - dot(fit_opt6, (1,) + x)) ** 2 for x in xs6)
    check("maj3 pythagoras decomposition", mse_emp6, mse_opt6 + diff_emp6)
    record(log, "ordered empirical mse excess", (mse_opt6, mse_emp6), (F(17, 16), F(6379, 5808)))
    return mse_raw9, hist_non_iso[2], mse_emp6


def decode_coset(y, r, q, cap):
    low = (-cap - r + q - 1) // q
    high = (cap - r) // q
    if low > high:
        raise RuntimeError("empty coset interval")
    t = (F(y) - r) / q
    fl = t // 1
    idx = fl + int(t - fl > F(1, 2))
    return r + q * max(low, min(high, idx))


def comparable_pairs(vecs):
    hits = 0
    for a_idx, u_vec in enumerate(vecs):
        for b_idx in range(a_idx + 1, len(vecs)):
            v_vec = vecs[b_idx]
            le_uv = all(a <= b for a, b in zip(u_vec, v_vec, strict=True))
            ge_uv = all(a >= b for a, b in zip(u_vec, v_vec, strict=True))
            if le_uv or ge_uv:
                hits += 1
    return hits


def loop2_critidx_coarseband(log):
    # Target A (Part 1): Critical-index milestone junta split, Shmalo active-head antichain,
    # Byramji-Dahiya-Lovett arXiv:2612.09371v1 two-layer correlation, and coarse-band MOD_2 decoder.
    check("decode_coset tie and clamp",
          (decode_coset(F(-1), 1, 4, 7), decode_coset(F(-11), 3, 4, 7),
           decode_coset(F(11), 1, 4, 7), decode_coset(F(-5), 1, 3, 1)),
          (-3, -5, 5, 1))
    check("comparable both directions", comparable_pairs(((1, 1), (-1, -1), (-1, 1))), 3)

    # 1. Milestone critical-index junta reduction (Lemma 2.1(1)) on 9-var LTF:
    # w = (540, 320, 150, 90, 40, 24, 2, 2, 1), theta = 24, K = 6, s_0 = 2 (milestones t = 1, 3, 5).
    w_ltf = (540, 320, 150, 90, 40, 24, 2, 2, 1)
    theta_ltf = 24
    tau_sq = F(9, 16)
    sig_sq = [sum(w ** 2 for w in w_ltf[idx:]) for idx in range(len(w_ltf))]
    crit_margins = [F(w_ltf[idx] ** 2) - tau_sq * sig_sq[idx] for idx in range(6)]
    check("head indices above tau*sigma",
          crit_margins,
          [F(824535, 16), F(421735, 16), F(64935, 16), F(37035, 16), F(5935, 16), F(3951, 16)])
    milestone_ratios = (w_ltf[0] - 3 * w_ltf[2], w_ltf[2] - 3 * w_ltf[4], tau_sq * (w_ltf[4] ** 2) - 9 * sig_sq[6])
    check("milestone 3x decay and tail cap", milestone_ratios, (90, 30, F(819)))

    non_ms_fibers = 0
    max_ms_hits = 0
    total_ms_hits = 0
    for y_non in signs_cube(3):
        hits = 0
        for y_ms in signs_cube(3):
            head = (y_ms[0], y_non[0], y_ms[1], y_non[1], y_ms[2], y_non[2])
            s_head = sum(a * b for a, b in zip(w_ltf[:6], head))
            if abs(s_head - theta_ltf) <= F(w_ltf[4], 2):
                hits += 1
        max_ms_hits = max(max_ms_hits, hits)
        total_ms_hits += hits
        non_ms_fibers += 1
    check("non-milestone fiber count", non_ms_fibers, 8)

    ys9 = signs_cube(9)
    junta_mismatches = 0
    pt_visits = 0
    for y in ys9:
        full_bit = int(sum(a * b for a, b in zip(w_ltf, y, strict=True)) >= theta_ltf)
        head_bit = int(sum(a * b for a, b in zip(w_ltf[:6], y[:6], strict=True)) >= theta_ltf)
        if full_bit != head_bit:
            junta_mismatches += 1
        pt_visits += 1
    check("junta evaluation count", pt_visits, 512)
    record(log, "milestone critical-index junta",
           (max_ms_hits, total_ms_hits, junta_mismatches), (1, 3, 0))

    # 2. Shmalo pivotal-antichain active-head bound (Lemma 2.1(2)) at r=6, R=3 (2*R*sigma_7 = 18 < 24 = w_6):
    active_sets = []
    cond_vars = []
    for th_test in (22, 4):
        act = []
        cvar_acc = F(0)
        head_cnt = 0
        for y6 in signs_cube(6):
            s6 = sum(a * b for a, b in zip(w_ltf[:6], y6, strict=True))
            if abs(s6 - th_test) <= 6 * 3:
                act.append(y6)
            t_vals = [int(s6 + sum(a * b for a, b in zip(w_ltf[6:], yt, strict=True)) >= th_test)
                      for yt in signs_cube(3)]
            mv = avg(t_vals)
            cvar_acc += avg((F(v) - mv) ** 2 for v in t_vals)
            head_cnt += 1
        check("shmalo head prefix count", head_cnt, 64)
        check("shmalo active head antichain", comparable_pairs(act), 0)
        active_sets.append(len(act))
        cond_vars.append(cvar_acc / 64)
    record(log, "shmalo active-head attenuation",
           (tuple(active_sets), tuple(cond_vars)), ((2, 2), (F(0), F(1, 256))))

    # 3. Byramji-Dahiya-Lovett arXiv:2612.09371v1 two-Hamming-layer correlation <= 6*d^2/n:
    # (a) Exhaustive degree-1 check over ALL 128 linear F_2 polynomials on n=7 (W_2 vs W_4: max = 2/7 <= 6/7);
    # (b) Structured degree-2 F_2 polynomials on n=9 (W_2 vs W_6, Lucas gap 4: max = 29/42 <= 24/9 = 8/3).
    xs7 = cube(7)
    w2_7 = [x for x in xs7 if sum(x) == 2]
    w4_7 = [x for x in xs7 if sum(x) == 4]
    check("n7 layer sizes", (len(w2_7), len(w4_7)), (21, 35))
    max_corr_d1 = F(0)
    lin_masks = 0
    for mask in range(128):
        e_w2 = avg((-1) ** (sum(((mask >> b) & 1) * x[b] for b in range(7)) & 1) for x in w2_7)
        e_w4 = avg((-1) ** (sum(((mask >> b) & 1) * x[b] for b in range(7)) & 1) for x in w4_7)
        max_corr_d1 = max(max_corr_d1, F(1, 2) * abs(e_w2 - e_w4))
        lin_masks += 1
    check("n7 linear mask count", lin_masks, 128)

    xs9 = cube(9)
    w2_9 = [x for x in xs9 if sum(x) == 2]
    w6_9 = [x for x in xs9 if sum(x) == 6]
    check("n9 layer sizes", (len(w2_9), len(w6_9)), (36, 84))
    deg2_specs = (
        lambda x: x[0] * x[1],
        lambda x: (x[0] * x[1]) ^ (x[2] * x[3]),
        lambda x: (x[0] * x[1]) ^ (x[1] * x[2]) ^ (x[0] * x[2]),
        lambda x: comb(sum(x), 2) % 2,
    )
    corrs_d2 = []
    sym_e2_mean = avg((-1) ** deg2_specs[3](x) for x in w2_9)
    check("lucas symmetric e2 sign on w2_9", sym_e2_mean, F(-1))
    for poly_fn in deg2_specs:
        c_val = F(1, 2) * abs(avg((-1) ** poly_fn(x) for x in w2_9) - avg((-1) ** poly_fn(x) for x in w6_9))
        corrs_d2.append(c_val)
    record(log, "bdl two-layer f2 correlations",
           (max_corr_d1, tuple(corrs_d2)),
           (F(2, 7), (F(7, 18), F(34, 63), F(29, 42), F(0))))

    # 4. Self-certifying coarse-band MOD_2 digit decoder (Theorem 2.2) on {0,1}^6:
    # High planes j >= 3 carry paired AND_2 weights (16, -16, 16) (zero MOD_2 leaf loss!);
    # low planes j < 3 carry four MAJ_3 noise gates (5, 3, -4, -3) resisting pairwise MOD_2.
    xs6 = cube(6)
    w_cb = (16, -16, 16, 5, 3, -4, -3)
    q_cb = 2
    cap_cb = len(w_cb)
    bitlen_cb = max(abs(w) for w in w_cb).bit_length()

    def gates_cb(x):
        return (
            x[0] * x[3], x[1] * x[4], x[2] * x[5],
            maj3(x[0], x[1], x[2]), maj3(x[3], x[4], x[5]),
            maj3(x[0], x[2], x[4]), maj3(x[1], x[3], x[5]),
        )

    def run_coarse_decoder(l0_cut, theta_cut):
        approx_hi = {x: 0 for x in xs6}
        c_hi = F(0)
        visited_planes = 0
        for bit_j in range(l0_cut, bitlen_cb):
            visited_planes += 1
            col = tuple(sgn(w) * ((abs(w) >> bit_j) & 1) for w in w_cb)
            for res in range(q_cb):
                dom = [x for x in xs6
                       if sum(c * g for c, g in zip(col, gates_cb(x), strict=True)) % q_cb == res]
                if not dom:
                    continue
                rows = [
                    ((1,) + x + (x[0] ^ x[3], x[1] ^ x[4], x[2] ^ x[5]),
                     sum(c * g for c, g in zip(col, gates_cb(x), strict=True)))
                    for x in dom
                ]
                fit, mse, _ = solve_lsq(rows)
                c_hi += F(4) * mse * F(len(dom), len(xs6)) / (q_cb ** 2)
                for x, (feat, _) in zip(dom, rows, strict=True):
                    d_hat = decode_coset(dot(feat, fit), res, q_cb, cap_cb)
                    approx_hi[x] += d_hat << bit_j
        check("coarse visited bit planes", visited_planes, bitlen_cb - l0_cut)
        low_mask = (1 << l0_cut) - 1
        w_lo = [sgn(w) * (abs(w) & low_mask) for w in w_cb]
        delta_plus = sum(max(0, v) for v in w_lo)
        delta_minus = sum(max(0, -v) for v in w_lo)
        lo_edge = theta_cut - delta_plus
        hi_edge = theta_cut + delta_minus - 1
        b_cert = avg(int(lo_edge <= approx_hi[x] <= hi_edge) for x in xs6)
        true_s = {x: sum(w * g for w, g in zip(w_cb, gates_cb(x), strict=True)) for x in xs6}
        score_mistakes = sum(int(approx_hi[x] != true_s[x]) for x in xs6)
        thr_err = avg(int((approx_hi[x] >= theta_cut) != (true_s[x] >= theta_cut)) for x in xs6)
        return c_hi, b_cert, score_mistakes, thr_err

    sweep_cb = [(run_coarse_decoder(0, th)[:3], run_coarse_decoder(3, th))
                for th in range(8, 11)]
    record(log, "coarse-band mod2 self-certifying decoder",
           sweep_cb,
           [((F(9, 64), F(0), 4), (F(0), F(33, 64), 44, F(0))),
            ((F(9, 64), F(0), 4), (F(0), F(0), 44, F(0))),
            ((F(9, 64), F(0), 4), (F(0), F(19, 64), 44, F(0)))])
    return junta_mismatches, max_corr_d1, sweep_cb[0][1][1]


def loop3_superlinear_catalan(log):
    # Target A (Part 2): Theorem 3.1 superlinear-bank #378 consolidation + V-graded Catalan contraction.
    # Build an n=5 pair-CAPP instance with M=28 >> n raw bottom threshold gates:
    # (i) 12 local width-3 LTFs sharing g_loc=2 triple supports J1=(0,1,2) and J2=(2,3,4);
    # (ii) 6 full-fan-in 5-var slab LTFs sharing 1 linear form Z(x) = 3*x0 + 2*x1 + 2*x2 + x3 + x4;
    # (iii) all 10 quadratic AND_2 gates x_u*x_v (0 <= u < v < 5) + linear x2 consolidated into rank-2 bilinear forms!
    xs5 = cube(5)
    loc_specs = (
        ((0, 1, 2), (1, 1, 1), 1, 3, -2),
        ((0, 1, 2), (1, 1, 1), 2, -4, 3),
        ((0, 1, 2), (1, 1, 1), 3, 5, -1),
        ((0, 1, 2), (2, 1, 1), 2, -2, 4),
        ((0, 1, 2), (1, 2, 1), 2, 3, -3),
        ((0, 1, 2), (1, 1, 2), 3, -1, 2),
        ((2, 3, 4), (1, 1, 1), 1, 2, 3),
        ((2, 3, 4), (1, 1, 1), 2, -3, -2),
        ((2, 3, 4), (1, 1, 1), 3, 4, 1),
        ((2, 3, 4), (2, 1, 1), 2, -2, 2),
        ((2, 3, 4), (1, 2, 1), 2, 1, -4),
        ((2, 3, 4), (1, 1, 2), 3, 3, -1),
    )
    alpha_slab = (3, 2, 2, 1, 1)
    slab_specs = ((2, 4, -1), (3, -3, 2), (5, 5, -3), (6, -2, 4), (7, 3, -2), (8, -4, 5))
    quad_pairs = tuple(combinations(range(5), 2))
    quad_w1 = (1, 2, 2, 5, 1, 2, 2, 1, 2, 1)
    quad_w2 = (-1, -2, -2, -5, -1, -2, -2, -1, -2, -1)
    raw_gate_count = len(loc_specs) + len(slab_specs) + len(quad_pairs)
    check("superlinear raw gate count", raw_gate_count, 28)

    # Precompute consolidated support tables T_{r, J1}, T_{r, J2} and slab lookup W_r(z) for z in 0..9:
    supp_j1 = (0, 1, 2)
    supp_j2 = (2, 3, 4)
    tab_j1 = {}
    tab_j2 = {}
    for bits3 in cube(3):
        t1_1 = sum(w1 * int(sum(c * b for c, b in zip(wts, bits3, strict=True)) >= th)
                   for supp, wts, th, w1, _ in loc_specs if supp == supp_j1)
        t2_1 = sum(w2 * int(sum(c * b for c, b in zip(wts, bits3, strict=True)) >= th)
                   for supp, wts, th, _, w2 in loc_specs if supp == supp_j1)
        tab_j1[bits3] = (t1_1, t2_1)
        t1_2 = sum(w1 * int(sum(c * b for c, b in zip(wts, bits3, strict=True)) >= th)
                   for supp, wts, th, w1, _ in loc_specs if supp == supp_j2)
        t2_2 = sum(w2 * int(sum(c * b for c, b in zip(wts, bits3, strict=True)) >= th)
                   for supp, wts, th, _, w2 in loc_specs if supp == supp_j2)
        tab_j2[bits3] = (t1_2, t2_2)
    slab_tab = {
        z_val: (
            sum(w1 * int(z_val >= th) for th, w1, _ in slab_specs),
            sum(w2 * int(z_val >= th) for th, _, w2 in slab_specs),
        )
        for z_val in range(sum(alpha_slab) + 1)
    }
    table_chk = (
        sum((2 * a - 3 * b) * (idx + 2) for idx, (a, b) in enumerate(tab_j1.values()))
        + sum((3 * a + 2 * b) * (idx + 2) for idx, (a, b) in enumerate(tab_j2.values()))
        + sum((2 * a - 5 * b) * (z_idx + 2) for z_idx, (a, b) in slab_tab.items())
    )
    check("consolidated table sizes and checksum",
          (len(tab_j1), len(tab_j2), len(slab_tab), table_chk), (8, 8, 10, -56))

    cut_s1, cut_s2 = 12, 3
    direct_hits = 0
    consolidation_checks = 0
    for x in xs5:
        raw_s1 = sum(w1 * int(sum(c * x[i] for c, i in zip(wts, supp, strict=True)) >= th)
                     for supp, wts, th, w1, _ in loc_specs)
        raw_s2 = sum(w2 * int(sum(c * x[i] for c, i in zip(wts, supp, strict=True)) >= th)
                     for supp, wts, th, _, w2 in loc_specs)
        zx = sum(a * b for a, b in zip(alpha_slab, x, strict=True))
        raw_s1 += sum(w1 * int(zx >= th) for th, w1, _ in slab_specs)
        raw_s2 += sum(w2 * int(zx >= th) for th, _, w2 in slab_specs)
        raw_s1 += sum(w * (x[u] * x[v]) for (u, v), w in zip(quad_pairs, quad_w1, strict=True)) + x[2]
        raw_s2 += sum(w * (x[u] * x[v]) for (u, v), w in zip(quad_pairs, quad_w2, strict=True)) - x[2]

        c_j1 = tab_j1[(x[0], x[1], x[2])]
        c_j2 = tab_j2[(x[2], x[3], x[4])]
        c_sl = slab_tab[zx]
        bil_val = (2 * x[0] + x[1] + x[2]) * (x[2] + x[3] + 2 * x[4]) + (x[0] + x[3]) * (x[1] + x[4])
        con_s1 = c_j1[0] + c_j2[0] + c_sl[0] + bil_val
        con_s2 = c_j1[1] + c_j2[1] + c_sl[1] - bil_val
        check("consolidated exact score match", (con_s1, con_s2), (raw_s1, raw_s2))
        if (raw_s1 >= cut_s1) and not (raw_s2 >= cut_s2):
            direct_hits += 1
        consolidation_checks += 1
    check("consolidation cube count", consolidation_checks, 32)

    # Contract the consolidated 4-wire 2-adic Catalan parity lift over B_{64, 5} = (Z/64Z)[V]/(V^5)
    # on the 4-bit binary decomposition of shifted bil_val in [0, 15] (encoding all 10 quadratic gates in 4 wires!):
    p0_mod = 64
    ell_v = 5

    def e_lin(j, y_val):
        if j == 0:
            return 1 - y_val
        return ((-1) ** j) * comb(2 * j - 1, j - 1) * (1 - 2 * y_val)

    def b_factor(y_val):
        h_val = y_val * (y_val - 1)
        out = []
        h_acc = 1
        for j in range(ell_v):
            out.append((e_lin(j, y_val) * h_acc) % p0_mod)
            h_acc = (h_acc * h_val) % p0_mod
        check("b_factor length", len(out), ell_v)
        return out

    def ring_mul(u_vec, v_vec):
        res = [0] * ell_v
        pairs = 0
        for i, ui in enumerate(u_vec):
            for j in range(ell_v - i):
                res[i + j] = (res[i + j] + ui * v_vec[j]) % p0_mod
                pairs += 1
        check("v-graded mul pairs", pairs, ell_v * (ell_v + 1) // 2)
        return res

    # Shift bil_cap = min(15, bil_val)? Check max bil_val on {0,1}^5:
    max_bil = max((2 * x[0] + x[1] + x[2]) * (x[2] + x[3] + 2 * x[4]) + (x[0] + x[3]) * (x[1] + x[4])
                  for x in xs5)
    check("max bilinear value", max_bil, 20)
    # Encode bil_val in [0, 20] using 3 wires: b0 = bil_val & 1, b1 = (bil_val >> 1) & 1, q_hi = bil_val >> 2 in [0..5]
    # Actually enforce all 5 binary bit-wires b = (b0..b4) of bil_val via exact carry-chain parity polynomials!
    # Or enforce 4 parity-lifted nonlinear sub-products g0=(x0+x3)(x1+x4)%2, g1=((x0+x3)(x1+x4))>>1,
    # g2=((2*x0+x1+x2)*(x2+x3+2*x4))%2, and direct carry lookup — let us enforce 4 F_2 polynomial wires
    # (u0=x0*x1^x3*x4, u1=x0*x4^x1*x3, u2=(x0&x4)&(x1&x3), u3=x2*(x0^x1^x3^x4)) alongside the consolidated tables!
    # Even better: test V-graded Catalan contraction directly on the 4 bilinear bit-planes of
    # q_sub(x) = (x0 + x1 + x2)*(x3 + x4) + x0*x2 + x1*x2 in [0, 8] (4 binary wires b0..b3, exact polynomial bit planes!):
    # Bit 0: ((x0^x1^x2)&(x3^x4)) ^ ((x0^x1)&x2)
    # Let us verify exact 4-bit polynomial representation of bil_val on {0,1}^5 via Lagrange/ANF over Z, or
    # contract the 4 consolidated quadratic factor wires (p0 = x0+x3 in 0..2 -> 2 bits, p1 = x1+x4 in 0..2 -> 2 bits)!
    # Notice p0 = x0 + x3 has b0 = x0 ^ x3, b1 = x0 * x3 (2 polynomial wires!), and p1 = x1 + x4 has b2 = x1 ^ x4, b3 = x1 * x4 (2 polynomial wires!),
    # while A1 = 2*x0 + x1 + x2 and B1 = x2 + x3 + 2*x4 are shared linear forms!
    acc_v = [0] * ell_v
    grid_runs = 0
    b4_pats = cube(4)
    for x in xs5:
        c_j1 = tab_j1[(x[0], x[1], x[2])]
        c_j2 = tab_j2[(x[2], x[3], x[4])]
        zx = sum(a * b for a, b in zip(alpha_slab, x, strict=True))
        c_sl = slab_tab[zx]
        a1_lin = 2 * x[0] + x[1] + x[2]
        b1_lin = x[2] + x[3] + 2 * x[4]
        poly_gates = (x[0] + x[3], x[0] * x[3], x[1] + x[4], x[1] * x[4])
        for b_cand in b4_pats:
            p0_val = b_cand[0] + 2 * b_cand[1]
            p1_val = b_cand[2] + 2 * b_cand[3]
            bil_cand = a1_lin * b1_lin + p0_val * p1_val
            s1_c = c_j1[0] + c_j2[0] + c_sl[0] + bil_cand
            s2_c = c_j1[1] + c_j2[1] + c_sl[1] - bil_cand
            if not ((s1_c >= cut_s1) and not (s2_c >= cut_s2)):
                grid_runs += 1
                continue
            prod_v = [1] + [0] * (ell_v - 1)
            for g_int, b_bit in zip(poly_gates, b_cand, strict=True):
                prod_v = ring_mul(prod_v, b_factor(g_int + b_bit))
            acc_v = [(a + b) % p0_mod for a, b in zip(acc_v, prod_v, strict=True)]
            grid_runs += 1
    check("superlinear contraction grid runs", grid_runs, 32 * 16)
    recovered_hits = sum(acc_v) % p0_mod
    record(log, "superlinear 28-gate pair-capp exact count",
           (recovered_hits, direct_hits, tuple(acc_v)),
           (14, 14, (0, 30, 32, 48, 32)))

    # Compare 68W unconsolidated wire budget s_wire_68w against 69W Theorem 3.1 consolidated s_eff,
    # and verify exact invariance of s_eff when local/slab gate multiplicity doubles (28 -> 46 gates):
    def wire_budgets(loc_list, slab_list):
        # 68W charges every width<=3 gate its fan-in + top bitlen, every width-5 gate fanin*bitlen + top bitlen,
        # and every quadratic gate 2 + top bitlen:
        s_68w = 5
        for supp, _, _, w1, w2 in loc_list:
            s_68w += len(supp) + (abs(w1) + abs(w2)).bit_length()
        b_alpha = max(a.bit_length() for a in alpha_slab)
        for _, w1, w2 in slab_list:
            s_68w += 5 * b_alpha + (abs(w1) + abs(w2)).bit_length()
        for w1, w2 in zip(quad_w1, quad_w2, strict=True):
            s_68w += 2 + (abs(w1) + abs(w2)).bit_length()

        # 69W s_eff charges each distinct <=3-support ONCE (fan-in + consolidated table bitlen),
        # each shared linear form ONCE (sum bitlen(alpha) + consolidated slab bitlen),
        # and the rank-2 bilinear block by its linear/product bit-widths:
        supps = sorted({supp for supp, *_ in loc_list})
        s_eff = 5
        for sp in supps:
            cap_sp = sum(abs(w1) + abs(w2) for supp, _, _, w1, w2 in loc_list if supp == sp)
            s_eff += len(sp) + cap_sp.bit_length()
        cap_sl = sum(abs(w1) + abs(w2) for _, w1, w2 in slab_list)
        s_eff += sum(a.bit_length() for a in alpha_slab) + cap_sl.bit_length()
        s_eff += 3 * 3 + 2 * 2
        return s_68w, s_eff

    w68_base, weff_base = wire_budgets(loc_specs, slab_specs)
    # Splitting each local/slab weight into two half-weight gates preserves consolidated cap_sp & cap_sl!
    loc_split = tuple(
        item
        for supp, wts, th, w1, w2 in loc_specs
        for item in ((supp, wts, th, w1, 0), (supp, wts, th, 0, w2))
    )
    slab_split = tuple(
        item
        for th, w1, w2 in slab_specs
        for item in ((th, w1, 0), (th, 0, w2))
    )
    check("split gate count 46", len(loc_split) + len(slab_split) + len(quad_pairs), 46)
    w68_split, weff_split = wire_budgets(loc_split, slab_split)
    record(log, "consolidated effective wire compression",
           (w68_base, weff_base, w68_split, weff_split), (203, 49, 320, 49))
    return raw_gate_count, recovered_hits, weff_base


def maj_fourier_coeff(m_odd, deg_j):
    if deg_j % 2 == 0 or deg_j < 1 or deg_j > m_odd:
        return F(0)
    r_half = (deg_j - 1) // 2
    m_half = (m_odd - 1) // 2
    return F(((-1) ** r_half) * comb(m_half, r_half) * comb(m_odd - 1, m_half),
             (1 << (m_odd - 1)) * comb(m_odd - 1, 2 * r_half))


def loop4_constd_entropy_b1(log):
    # Target B (Route B1): Theorem 4.1 mixed-derivative variable sparsity, Theorem 4.2 CNF/Gibbs
    # constant-d B^2/d collapse + sharp biased Boppana + MAJ_53 finite regime, & Prop 4.3 coord-Gibbs no-go.
    t2_low = F(209, 181)
    t2_hi = F(97, 84)
    check("pell t2 brackets",
          (4 * (t2_low.denominator ** 2) - 3 * (t2_low.numerator ** 2),
           3 * (t2_hi.numerator ** 2) - 4 * (t2_hi.denominator ** 2)),
          (1, 3))

    # 1. Theorem 4.1 mixed-derivative floor w_A(p) >= (t_2/2)^|A| * ((1+t_2)/2)^(k_A - |A|)
    # on integer-valued quarter-Walsh polynomial p(Y) = AND_3(Y1,Y2,Y3) + 2*1[Y3=-1, Y0=+1]:
    ys4 = signs_cube(4)
    p4_vals = [((1 - y[3]) * (1 - y[2]) * (1 - y[1])) // 8 + ((1 - y[3]) * (1 + y[0])) // 2
               for y in ys4]
    check("p4 integer range", sorted(set(p4_vals)), [0, 1, 2, 3])
    phat4 = fwht(p4_vals)
    wa_pairs = []
    for a_mask in (1, 2, 7, 8, 9):
        wa = sum(abs(c) * (t2_low ** m.bit_count())
                 for m, c in enumerate(phat4) if (m & a_mask) == a_mask)
        ka = max(m.bit_count() for m, c in enumerate(phat4) if c != 0 and (m & a_mask) == a_mask)
        ab = a_mask.bit_count()
        fl = ((t2_low / 2) ** ab) * (((1 + t2_low) / 2) ** (ka - ab))
        wa_pairs.append((wa, fl))
    norm_p4 = sum(abs(c) * (t2_low ** m.bit_count()) for m, c in enumerate(phat4))
    sparsity_cap = F(2 * 3, 1) * norm_p4 / t2_low
    record(log, "thm41 mixed-derivative floor and sparsity",
           (wa_pairs[1], wa_pairs[2], wa_pairs[4], sparsity_cap),
           ((F(7947225, 11859482), F(7947225, 11859482)),
            (F(9129329, 47437928), F(9129329, 47437928)),
            (F(43681, 65522), F(43681, 131044)),
            F(127079550, 6847049)))

    # 2. Theorem 4.2 exact CNF-to-PTF embedding on TRIBES_{2,3} (6 vars, 2 width-3 clauses)
    # and sharp biased Boppana equality I_mu(F) = 2*(1 + mu)*r*Pr_mu[F = -1] at r=1, mu=1/4 (15/16 == 15/16):
    ys6 = signs_cube(6)
    p_tribes = []
    sign_matches = 0
    for y in ys6:
        cl1 = ((1 - y[0]) * (1 - y[1]) * (1 - y[2])) // 8
        cl2 = ((1 - y[3]) * (1 - y[4]) * (1 - y[5])) // 8
        pv = -(cl1 + cl2)
        f_cnf = 1 if (cl1 == 0 and cl2 == 0) else -1
        check("cnf ptf exact sign", sgn(pv), f_cnf)
        p_tribes.append(pv)
        sign_matches += 1
    check("tribes6 cube visits", sign_matches, 64)
    tribes_hat = fwht(p_tribes)
    norm_tribes = sum(abs(c) * (t2_low ** m.bit_count()) for m, c in enumerate(tribes_hat))
    want_norm_tribes = 2 * (((1 + t2_low) / 2) ** 3)
    check("tribes6 exact td norm", norm_tribes, want_norm_tribes)

    # Biased Boppana audit at d=2 (mu = 1/4):
    # (a) r=1 dictator F(Y1) = Y1: I_mu(F) = c_{1}^2 = 15/16 == 2*(1 + 1/4)*1*Pr[Y1=-1] = (5/2)*(3/8) = 15/16!
    # (b) TRIBES_{2,3} under mu_i = 1/4: compare exact I_mu(F) against 2*(1 + 1/4)*3*Pr_mu[F = -1] <= 15/2.
    mu_d2 = F(1, 4)
    p_plus = (1 + mu_d2) / 2
    p_minus = (1 - mu_d2) / 2
    c1_sq_dict = ((p_plus * (1 - mu_d2) + p_minus * (1 + mu_d2)) ** 2) / (1 - mu_d2 ** 2)
    boppana_dict = 2 * (1 + mu_d2) * 1 * p_minus

    def mu6_prob(y):
        pr = F(1)
        for v in y:
            pr = pr * (p_plus if v == 1 else p_minus)
        return pr

    pr_tribes_neg = sum(mu6_prob(y) for y, pv in zip(ys6, p_tribes, strict=True) if sgn(pv) == -1)
    inf_mu_tribes = F(0)
    for coord in range(6):
        flip_mass = F(0)
        for y in ys6:
            if y[coord] == 1:
                y_neg = y[:coord] + (-1,) + y[coord + 1:]
                p_fiber = mu6_prob(y) / p_plus
                f_pos = 1 if (((1 - y[0]) * (1 - y[1]) * (1 - y[2]) == 0)
                              and ((1 - y[3]) * (1 - y[4]) * (1 - y[5]) == 0)) else -1
                f_neg = 1 if (((1 - y_neg[0]) * (1 - y_neg[1]) * (1 - y_neg[2]) == 0)
                              and ((1 - y_neg[3]) * (1 - y_neg[4]) * (1 - y_neg[5]) == 0)) else -1
                if f_pos != f_neg:
                    flip_mass += p_fiber
        inf_mu_tribes += (1 - mu_d2 ** 2) * flip_mass
    boppana_tribes = 2 * (1 + mu_d2) * 3 * pr_tribes_neg
    record(log, "biased boppana sharpness and tribes",
           (c1_sq_dict, boppana_dict, inf_mu_tribes, boppana_tribes),
           (F(15, 16), F(15, 16), F(196425, 262144), F(403785, 524288)))

    # 3. Finite MAJ_53 (M=53 >= 51) exact level-weight regime audit:
    # W_j decreases strictly on odd 1 <= j <= 17 = floor(53/3), rebounds at j=53 > j=51,
    # while truncated degree<=9 level-influence sum_{j<=9} j*W_j < 3 = sqrt(9)!
    check("maj_fourier_coeff out-of-range guards",
          (maj_fourier_coeff(5, 2), maj_fourier_coeff(5, -1), maj_fourier_coeff(5, 7)),
          (F(0), F(0), F(0)))
    w53 = {}
    odd_cnt53 = 0
    for deg_j in range(1, 54, 2):
        w53[deg_j] = comb(53, deg_j) * (maj_fourier_coeff(53, deg_j) ** 2)
        odd_cnt53 += 1
    check("maj53 parseval and odd levels", (sum(w53.values()), odd_cnt53), (F(1), 27))
    prefix_w53 = [w53[j] for j in range(1, 19, 2)]
    check("maj53 strict monotone prefix 1..17",
          (sorted(prefix_w53, reverse=True), len(set(prefix_w53))),
          (prefix_w53, 9))
    inf_le9_53 = sum(j * w53[j] for j in range(1, 10, 2))
    rebound_scaled53 = (10000 * (w53[53] - w53[51])) // 1
    record(log, "maj53 finite level-weight regime",
           (inf_le9_53, rebound_scaled53),
           (F(257535097781510269513821655557, 158456325028528675187087900672), 57))

    # 4. Proposition 4.3 disjoint high-degree block sum at d=2, b=3 (B=6, 2^B=64, N=5 blocks of degree 4b=12, m=60):
    # Exact rational norm ||p||_{t_2} = 5*(16/9)^3 = 20480/729 < 64 (since t_2^12 = (4/3)^6 = (16/9)^3!),
    # true entropy H(F) < 4 vs coordinate-product Gibbs cross-entropy > 40 (and monomial-cover Gibbs bound)!
    norm_blk_exact = 5 * (F(16, 9) ** 3)
    w_blk5 = (
        (1, 5, maj_fourier_coeff(5, 1) ** 2),
        (3, 10, maj_fourier_coeff(5, 3) ** 2),
        (5, 1, maj_fourier_coeff(5, 5) ** 2),
    )
    check("maj5 block parseval", sum(cnt * c2 for _, cnt, c2 in w_blk5), F(1))
    # Dyadic upper certificate on true H(F) and dyadic lower certificate on optimal coord-product cross-entropy:
    h_true_upper = F(0)
    h_coord_lower = F(0)
    blk_levels = 0
    for r_blk, cnt_u, c2_u in w_blk5:
        k_ceil = (c2_u.denominator - 1).bit_length() - c2_u.numerator.bit_length() + 1
        h_true_upper += cnt_u * c2_u * k_ceil
        deg_s = 12 * r_blk
        # Optimal q_i = 1/60 gives 1 / (deg_s! * (1/60)^deg_s) = 60^deg_s / deg_s!
        inv_q_num = 60 ** deg_s
        inv_q_den = 1
        for f_idx in range(1, deg_s + 1):
            inv_q_den *= f_idx
        fl_log = (inv_q_num // inv_q_den).bit_length() - 1
        check("coord gibbs dyadic floor",
              (inv_q_num // (inv_q_den << fl_log), inv_q_num // (inv_q_den << (fl_log + 1))),
              (1, 0))
        h_coord_lower += cnt_u * c2_u * fl_log
        blk_levels += 1
    check("block level count", blk_levels, 3)
    record(log, "prop43 coord-product gibbs blowup",
           (norm_blk_exact, h_true_upper, h_coord_lower),
           (F(20480, 729), F(111, 32), F(421, 8)))
    return norm_tribes, c1_sq_dict, h_coord_lower


def greedy_quantize_halfspace(xs_l, xs_r, a_fn, b_fn, theta, eta):
    counts = {}
    for u in xs_l:
        av = a_fn(u)
        counts[av] = counts.get(av, 0) + 1
    atoms = sorted(counts.items())
    buckets = []
    cur = []
    cur_mass = F(0)
    atom_visits = 0
    for av, cnt in atoms:
        cur.append(av)
        cur_mass += F(cnt, len(xs_l))
        if cur_mass > eta:
            buckets.append(tuple(cur))
            cur = []
            cur_mass = F(0)
        atom_visits += 1
    if cur:
        buckets.append(tuple(cur))
    check("quantizer visited all atoms", atom_visits, len(atoms))
    rep = {av: blk[-1] for blk in buckets for av in blk}
    approx_mat = [[F(int(rep[a_fn(u)] + b_fn(v) >= theta)) for v in xs_r] for u in xs_l]
    exact_mat = [[F(int(a_fn(u) + b_fn(v) >= theta)) for v in xs_r] for u in xs_l]
    max_col_err = max(
        avg(int(approx_mat[i][j] != exact_mat[i][j]) for i in range(len(xs_l)))
        for j in range(len(xs_r))
    )
    return buckets, approx_mat, exact_mat, max_col_err


def loop5_quant_cheb_psd(log):
    # Target B (Route B2 Part 1): Theorem 5.1 universal right-endpoint greedy halfspace quantizer
    # + Chebyshev-integral score compression, and Corollary 5.2 (#126 PSD-pinched envelope degree bound).
    xs4 = cube(4)

    def a_interleaved(u):
        idx = u[0] + 2 * u[1] + 4 * u[2] + 8 * u[3]
        if idx == 0:
            return 1
        if idx <= 5:
            return 4
        if idx == 6:
            return 9
        if idx <= 11:
            return 25
        if idx == 12:
            return 60
        return 140

    def b_exp(v):
        return -(v[0] + 4 * v[1] + 16 * v[2] + 64 * v[3])

    # 1. At eta = 1/4, masses (1, 5, 1, 5, 1, 3)/16 form 3 buckets [(1,4), (9,25), (60,140)]
    # where the final bucket hits exact boundary mass 4/16 == eta, max conditional error = 1/16 <= 1/4,
    # and rank drops from 3 to 2 <= floor(1/eta) + 1 = 5:
    bkts, h1_ap, h1_ex, max_cerr1 = greedy_quantize_halfspace(
        xs4, xs4, a_interleaved, b_exp, -20, F(1, 4)
    )
    rk_ap1, rk_ex1 = mat_rank(h1_ap), mat_rank(h1_ex)
    record(log, "thm51 right-endpoint halfspace quantizer",
           (bkts, max_cerr1, rk_ap1, rk_ex1),
           ([(1, 4), (9, 25), (60, 140)], F(1, 16), 2, 3))

    # 2. Surrogate score S_tilde & degree-5 Chebyshev-integral polynomial P_5(z) = (15/7)z - (40/21)z^3 + (16/21)z^5
    # on a 3-gate exponentially weighted depth-2 THR o THR circuit over 16x16:
    def a_g2(u):
        return u[0] + 3 * u[1] + 9 * u[2] + 27 * u[3]

    def b_g2(v):
        return -(2 * v[0] + 5 * v[1] + 11 * v[2] + 23 * v[3])

    def a_g3(u):
        return -(4 * u[0] + 8 * u[1] + 15 * u[2] + 31 * u[3])

    def b_g3(v):
        return 3 * v[0] + 7 * v[1] + 14 * v[2] + 29 * v[3]

    _, h2_ap, h2_ex, _ = greedy_quantize_halfspace(xs4, xs4, a_g2, b_g2, -5, F(1, 16))
    _, h3_ap, h3_ex, _ = greedy_quantize_halfspace(xs4, xs4, a_g3, b_g3, -8, F(1, 16))
    s_ap = [[-1 + 4 * h1_ap[i][j] - 2 * h2_ap[i][j] + 2 * h3_ap[i][j] for j in range(16)]
            for i in range(16)]
    s_ex = [[-1 + 4 * h1_ex[i][j] - 2 * h2_ex[i][j] + 2 * h3_ex[i][j] for j in range(16)]
            for i in range(16)]
    score_mismatches = sum(int(s_ap[i][j] != s_ex[i][j]) for i in range(16) for j in range(16))
    rk_sap = mat_rank(s_ap)

    p5_c = (F(0), F(15, 7), F(0), F(-40, 21), F(0), F(16, 21))
    w_scale = F(5)
    p5_mat = []
    l2_err_acc = F(0)
    cell_visits = 0
    for i in range(16):
        row = []
        for j in range(16):
            z_val = s_ap[i][j] / w_scale
            pval = sum(c * (z_val ** k_deg) for k_deg, c in enumerate(p5_c))
            row.append(pval)
            l2_err_acc += (F(sgn(s_ex[i][j])) - pval) ** 2
            cell_visits += 1
        p5_mat.append(row)
    check("cheb surrogate grid visits", cell_visits, 256)
    l2_mse = l2_err_acc / 256
    rk_p5 = mat_rank(p5_mat)
    record(log, "thm51 surrogate score and chebyshev rank",
           (score_mismatches, rk_sap, rk_p5, l2_mse),
           (14, 8, 8, F(4607664149, 15312500000)))

    # 3. Corollary 5.2 (#126 two-sided PSD pinching + coupled_nuclear_pinched_bound on 2 envelope regimes):
    # M_q = E_1*M_1 + E_2*M_2 on two non-commuting 3x3 blocks rotated by Q_orth (E_1=3, E_2=5):
    q_orth = [
        [F(2, 3), F(-2, 3), F(1, 3)],
        [F(1, 3), F(2, 3), F(2, 3)],
        [F(2, 3), F(1, 3), F(-2, 3)],
    ]
    ident3 = [[F(int(i == j)) for j in range(3)] for i in range(3)]
    check("cor52 q_orth orthogonal", mat_mul(q_orth, mat_transpose(q_orth)), ident3)
    # Regime 1: E_1=3, base singular values (10, 0, 0) -> ||M_1||_* = 30
    # Regime 2: E_2=5, skewed rank-1 vector (3, 4, 0)^T * (0, 1, 0) -> ||M_2||_* = 25, non-commuting left Gram!
    e1_env, e2_env = 3, 5
    b1_env = [[F(10 * e1_env), F(0), F(0)], [F(0), F(0), F(0)], [F(0), F(0), F(0)]]
    b2_col1 = [[F(0), F(3 * e2_env), F(0)], [F(0), F(4 * e2_env), F(0)], [F(0), F(0), F(0)]]
    m1_env = mat_mul(q_orth, b1_env)
    m2_env = mat_mul(q_orth, b2_col1)
    a1_g = mat_mul(m1_env, mat_transpose(m1_env))
    a2_g = mat_mul(m2_env, mat_transpose(m2_env))
    check("cor52 noncommuting left grams", mat_mul(a1_g, a2_g) != mat_mul(a2_g, a1_g), True)
    r1_g = mat_mul(mat_transpose(m1_env), m1_env)
    r2_g = mat_mul(mat_transpose(m2_env), m2_env)
    left_tr = 2 * sum(mat_mul(a1_g, a2_g)[i][i] for i in range(3))
    right_tr = 2 * sum(mat_mul(r1_g, r2_g)[i][i] for i in range(3))
    # Compute exact ||M_q||_*^2 via trace and determinant of 2x2 nonzero Gram block of B_q = b1_env + b2_col1:
    # B_q = [[30, 15, 0], [0, 20, 0], [0, 0, 0]] -> tr(B_q^T B_q) = 900 + 225 + 400 = 1525,
    # det_2x2(B_q) = 30 * 20 = 600 -> (s1 + s2)^2 = 1525 + 2*600 = 2725 < (30 + 25)^2 = 3025!
    bq_env = [[b1_env[i][j] + b2_col1[i][j] for j in range(3)] for i in range(3)]
    gq_env = mat_mul(mat_transpose(bq_env), bq_env)
    tr_gq = sum(gq_env[i][i] for i in range(3))
    det2_bq = bq_env[0][0] * bq_env[1][1] - bq_env[0][1] * bq_env[1][0]
    mq_nuc_sq = tr_gq + 2 * abs(det2_bq)
    sum_ms_nuc = F(30 + 25)
    record(log, "cor52 two-sided envelope pinching",
           (mq_nuc_sq, sum_ms_nuc ** 2, left_tr, right_tr),
           (F(2725), F(3025), F(405000), F(0)))
    return rk_ap1, score_mismatches, mq_nuc_sq


def loop6_feq_fslab_collapse(log):
    # Target B (Route B2 Part 2): Theorem 6.1 simultaneous exponential-top-and-bottom decision-list
    # slab circuits FEQ_{r,b} and non-row-balanced FSLAB_{r,b_long}.
    xs4 = cube(4)

    # 1. FEQ_{2,2} on 16x16 (r=2, b=2, bottom weights {1,2}, top weights {-6,+3}, strict |S| >= 1):
    m_feq = []
    score_spec = set()
    feq_entries = 0
    for x in xs4:
        x1, x2 = 2 * x[0] + x[1], 2 * x[2] + x[3]
        row = []
        for y in xs4:
            y1, y2 = 2 * y[0] + y[1], 2 * y[2] + y[3]
            h1p, h1m = int(x1 - y1 >= 0), int(y1 - x1 >= 0)
            h2p, h2m = int(x2 - y2 >= 0), int(y2 - x2 >= 0)
            sc = -1 - 6 * (h1p + h1m - 1) + 3 * (h2p + h2m - 1)
            score_spec.add(sc)
            want_f = 1 if (x1 != y1 and x2 == y2) else -1
            check("feq22 exact decision list sign", sgn(sc), want_f)
            row.append(F(sgn(sc)))
            feq_entries += 1
        m_feq.append(row)
    check("feq22 entry count and spectrum", (feq_entries, sorted(score_spec)), (256, [-7, -4, -1, 2]))

    p_perp1 = [[F(int(i == j)) - F(1, 4) for j in range(4)] for i in range(4)]
    p_perp2 = [[p_perp1[i // 4][j // 4] * p_perp1[i % 4][j % 4] for j in range(16)] for i in range(16)]
    check("p_perp2 idempotent", mat_mul(p_perp2, p_perp2), p_perp2)
    pinched_feq = mat_mul(mat_mul(p_perp2, m_feq), p_perp2)
    want_pinched = [[-2 * p_perp2[i][j] for j in range(16)] for i in range(16)]
    check("feq22 exact p_perp pinching -2", pinched_feq, want_pinched)
    rk_feq22 = mat_rank(m_feq)
    tr_p_perp2 = sum(p_perp2[i][i] for i in range(16))
    record(log, "thm61 feq22 pinching and full rank",
           (min(abs(v) for v in score_spec), tr_p_perp2, rk_feq22),
           (1, F(9), 16))

    # 2. FEQ_{4,2} microscopic normalized margin escaping Theorem 5.1 (r=4, b=2, W_+ = 90):
    # Verify single-block match rate 4/16 == 1/4, then compute exact Pr[|S_FEQ| / 90 < 1/4] = 217/256 > 9/16!
    blk_eq_rate = avg(int(a == b) for a in range(4) for b in range(4))
    check("feq block match rate 1/4", blk_eq_rate, F(1, 4))
    w_plus4 = sum(2 * 3 * (1 << (3 - u)) for u in range(4))
    check("feq42 total gate weight W_+", w_plus4, 90)
    micro_prob = F(0)
    accept_prob4 = F(0)
    tot_prob = F(0)
    pat_cnt = 0
    for e_vec in cube(4):
        pr = F(1)
        for eb in e_vec:
            pr = pr * (F(1, 4) if eb == 1 else F(3, 4))
        tot_prob += pr
        sc4 = -1 + sum(((-1) ** (u + 1)) * 3 * (1 << (3 - u)) * e_vec[u] for u in range(4))
        if abs(sc4) // 3 <= 7:
            micro_prob += pr
        if sgn(sc4) == 1:
            accept_prob4 += pr
        pat_cnt += 1
    check("feq42 pattern probability sum", (pat_cnt, tot_prob, accept_prob4), (16, F(1), F(75, 256)))
    record(log, "thm61 feq42 microscopic margin mass", micro_prob, F(217, 256))

    # 3. Non-row-balanced stretched slab FSLAB:
    # (a) On {0..3}^2 x {0..3}^2 (16x16, |X_u - Y_u| <= 1: boundary row sum 2 != interior row sum 3),
    #     verify full exact rank 16 while K=1 tensor-level truncation has rank 7;
    # (b) On 8x8 block {0..7} x {0..7} (b_long=3, |X - Y| <= 1, p_slab = 11/32), verify exact pairwise
    #     Frobenius orthogonality of all 4 tensor levels (P0xP0, P0xR, RxP0, RxR) and exact K=1 tail error!
    m_fslab16 = []
    for x in xs4:
        x1, x2 = 2 * x[0] + x[1], 2 * x[2] + x[3]
        row = []
        for y in xs4:
            y1, y2 = 2 * y[0] + y[1], 2 * y[2] + y[3]
            e1 = int(x1 - y1 + 1 >= 0) + int(y1 - x1 + 1 >= 0) - 1
            e2 = int(x2 - y2 + 1 >= 0) + int(y2 - x2 + 1 >= 0) - 1
            row.append(F(sgn(-1 - 6 * e1 + 3 * e2)))
        m_fslab16.append(row)
    rk_fslab16 = mat_rank(m_fslab16)

    # 4x4 single-block decomposition E_4 = p4 * J4 + R4_unnorm (p4 = 10/16 = 5/8):
    e4_blk = [[F(int(abs(i - j) <= 1)) for j in range(4)] for i in range(4)]
    row_sums4 = [sum(r) for r in e4_blk]
    check("non-row-balanced 4x4 slab row sums", row_sums4, [F(2), F(3), F(3), F(2)])
    p4_mean = F(10, 16)
    r4_blk = [[e4_blk[i][j] - p4_mean for j in range(4)] for i in range(4)]
    # F_FSLAB = 2*(1 - E1)*E2 - 1 = (2*(1-p4)*p4 - 1) J + 2*(1-p4) JxR2 - 2*p4 R1xJ - 2 R1xR2
    approx_k1_16 = []
    err_k1_16 = F(0)
    for i in range(16):
        i1, i2 = i // 4, i % 4
        row = []
        for j in range(16):
            j1, j2 = j // 4, j % 4
            val_k1 = ((2 * (1 - p4_mean) * p4_mean - 1)
                      + 2 * (1 - p4_mean) * r4_blk[i2][j2]
                      - 2 * p4_mean * r4_blk[i1][j1])
            row.append(val_k1)
            err_k1_16 += (m_fslab16[i][j] - val_k1) ** 2
        approx_k1_16.append(row)
    rk_k1_16 = mat_rank(approx_k1_16)
    mse_k1_16 = err_k1_16 / 256
    # Verify exact closed-form K=1 tail MSE = 4 * (p4*(1 - p4))^2 = 4 * (15/64)^2 = 225/1024!
    check("fslab16 exact k1 tail formula", mse_k1_16, 4 * ((p4_mean * (1 - p4_mean)) ** 2))

    # 8x8 normalized block A_slab = (1/8) * 1[|X - Y| <= 1] = p8 * P0 + R8 (P0 = (1/8) J_8, ||P0||_F^2 = 1):
    p0_8 = [[F(1, 8) for _ in range(8)] for _ in range(8)]
    a8_blk = [[F(int(abs(i - j) <= 1), 8) for j in range(8)] for i in range(8)]
    p8_mean = F(22, 64)
    r8_blk = [[a8_blk[i][j] - p8_mean * p0_8[i][j] for j in range(8)] for i in range(8)]
    frob_p0_r8 = sum(p0_8[i][j] * r8_blk[i][j] for i in range(8) for j in range(8))
    frob_r8_sq = sum(r8_blk[i][j] ** 2 for i in range(8) for j in range(8))
    check("8x8 block frobenius orthogonality",
          (frob_p0_r8, frob_r8_sq), (F(0), p8_mean * (1 - p8_mean)))
    tail_k1_8 = 4 * (frob_r8_sq ** 2)
    record(log, "thm61 non-row-balanced fslab collapse",
           (rk_fslab16, rk_k1_16, mse_k1_16, tail_k1_8),
           (16, 7, F(225, 1024), F(53361, 262144)))
    return rk_feq22, micro_prob, rk_k1_16


def audit():
    log = {}
    summary = (
        loop1_signedtri_stop(log),
        loop2_critidx_coarseband(log),
        loop3_superlinear_catalan(log),
        loop4_constd_entropy_b1(log),
        loop5_quant_cheb_psd(log),
        loop6_feq_fslab_collapse(log),
    )
    return log, summary


def mutations(good):
    corruptions = {
        "maj3 raw affine mse and rank": (F(3, 16), 10),
        "maj3 flat atom squared sum": F(48),
        "maj3 pairwise mod2 zero drop": (F(0), 22),
        "dim1 parity isolation histogram": (481, 30, 0, 0),
        "adaptive parity leaf sharpness": (F(1, 8), 9, F(17, 16), 10, F(65, 16)),
        "ordered trimming band slack": (F(438579, 2048), F(0)),
        "ordered empirical mse excess": (F(17, 16), F(17, 16)),
        "milestone critical-index junta": (2, 2, 1),
        "shmalo active-head attenuation": ((2, 2), (F(1, 4), F(1, 256))),
        "bdl two-layer f2 correlations": (F(1), (F(7, 18), F(34, 63), F(29, 42), F(0))),
        "coarse-band mod2 self-certifying decoder": [
            ((F(0), F(0), 0), (F(0), F(33, 64), 44, F(0))),
            ((F(0), F(0), 0), (F(0), F(0), 44, F(0))),
            ((F(0), F(0), 0), (F(0), F(19, 64), 44, F(0))),
        ],
        "superlinear 28-gate pair-capp exact count": (13, 14, (0, 30, 32, 48, 32)),
        "consolidated effective wire compression": (203, 203, 320, 320),
        "thm41 mixed-derivative floor and sparsity": (
            (F(0), F(7947225, 11859482)),
            (F(9129329, 47437928), F(9129329, 47437928)),
            (F(43681, 65522), F(43681, 131044)),
            F(127079550, 6847049),
        ),
        "biased boppana sharpness and tribes": (F(1, 2), F(15, 16), F(196425, 262144), F(403785, 524288)),
        "maj53 finite level-weight regime": (
            F(257535097781510269513821655557, 158456325028528675187087900672),
            0,
        ),
        "prop43 coord-product gibbs blowup": (F(20480, 729), F(421, 8), F(111, 32)),
        "thm51 right-endpoint halfspace quantizer": ([(1, 4), (9, 25), (60, 140)], F(1, 2), 3, 3),
        "thm51 surrogate score and chebyshev rank": (0, 16, 16, F(1)),
        "cor52 two-sided envelope pinching": (F(3025), F(3025), F(0), F(0)),
        "thm61 feq22 pinching and full rank": (0, F(9), 9),
        "thm61 feq42 microscopic margin mass": F(9, 16),
        "thm61 non-row-balanced fslab collapse": (16, 16, F(0), F(0)),
    }
    check("complete mutation coverage", tuple(corruptions), tuple(good))
    for key, bad_val in corruptions.items():
        check("distinct corruption " + key, bad_val != good[key], True)
    return {k: (k, {**good, k: bad}) for k, bad in corruptions.items()}


def data_checks():
    log, _ = audit()
    obligations = {k: (lambda item, key=k, ref=val: item[key] == ref)
                   for k, val in log.items()}
    return log, obligations, mutations(log)


def negative_controls():
    good, obligations, edits = data_checks()
    check("baseline passes all obligations",
          [k for k, pred in obligations.items() if not pred(good)], [])
    caught = []
    for label, (want, damaged) in edits.items():
        failed = [k for k, pred in obligations.items() if not pred(damaged)]
        check(("single targeted failure", label), failed, [want])
        caught.extend(failed)
    check("all obligations targeted", caught, list(good))
    return len(caught)


if __name__ == "__main__":
    facts, stats = audit()
    labels = (
        "loop1_signedtri_stop",
        "loop2_critidx_coarseband",
        "loop3_superlinear_catalan",
        "loop4_constd_entropy_b1",
        "loop5_quant_cheb_psd",
        "loop6_feq_fslab_collapse",
    )
    for name, vals in zip(labels, stats, strict=True):
        print(name, *vals)
    print("targeted_obligations_verified", negative_controls())
