"""Seam 68W. Exact rational audits of precolor STOP, MOD2/378 CAPP and B^2 rank."""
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
    return sum(F(x) * y for x, y in zip(a, b, strict=True))


def sgn(x):
    return 1 if x >= 0 else -1


def ip_sign(u, v, shift=0):
    return (-1) ** (((u & v).bit_count() + shift) & 1)


def cube(k):
    return tuple(product((0, 1), repeat=k))


def signs_cube(k):
    return tuple(product((-1, 1), repeat=k))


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
    return [[sum(F(a[i][k]) * b[k][j] for k in range(cols_a))
             for j in range(cols_b)] for i in range(rows_a)]


def mat_transpose(a):
    return [list(col) for col in zip(*a, strict=True)]


def mat_inv(m):
    dim = len(m)
    aug = [[F(m[i][j]) for j in range(dim)] + [F(int(i == j)) for j in range(dim)]
           for i in range(dim)]
    for col in range(dim):
        piv = next((r for r in range(col, dim) if aug[r][col] != 0), None)
        if piv is None:
            raise RuntimeError("singular matrix in mat_inv")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [v / pv for v in aug[col]]
        for r in range(dim):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [u - fac * v for u, v in zip(aug[r], aug[col], strict=True)]
    inv = [row[dim:] for row in aug]
    prod = mat_mul(m, inv)
    ident = [[F(int(i == j)) for j in range(dim)] for i in range(dim)]
    check("mat_inv identity", prod, ident)
    return inv


def loop1_precolor_stop(log):
    # Target C: TRY 66F.precolor -> 66W.precolortop => STOP.
    # Witness A: 66W (2) bank with m=3, l=2 (64 inputs, 7 gates) under pre-colored
    # disjoint pools A1, A2 subset {z=0} and decoupled measures Lambda_h = s*U + M_h.
    xs6 = cube(6)

    def bank_row(w):
        x0, x1, x2, c0, c1, b = w
        z = c0 * c1
        return (x0, x1, x2, (1 - x0) * (1 - z), (1 - x1) * (1 - z), (1 - x2) * (1 - z), b)

    design = [((1,) + bank_row(w), w[0]) for w in xs6]
    _, _, affine_rank = solve_lsq(design)
    record(log, "precolor bank affine rank", affine_rank, 8)

    z0_pts = [w for w in xs6 if w[3] * w[4] == 0]
    record(log, "precolor z0 mass", F(len(z0_pts), len(xs6)), F(3, 4))

    # Disjoint pre-colored anchor pools A1, A2 inside z=0 with geometric spread.
    pool1 = tuple(w for idx, w in enumerate(z0_pts) if idx % 3 == 0)
    pool2 = tuple(w for idx, w in enumerate(z0_pts) if idx % 3 == 1)
    check("disjoint precolored pools", len(set(pool1) & set(pool2)), 0)
    check("pool sizes", (len(pool1), len(pool2)), (16, 16))

    scores = {w: sum(bank_row(w)) for w in xs6}
    far_collisions = 0
    band_hits = 0
    pair_count = 0
    for u in pool1:
        for v in pool2:
            band_hits += int(abs(scores[u] - scores[v]) <= 1)
            ham = sum(a != b for a, b in zip(bank_row(u), bank_row(v), strict=True))
            if ham >= 5:
                far_collisions += 1
            pair_count += 1
    check("pool pair and band saturation", (band_hits, pair_count), (256, 256))
    record(log, "precolor far band collisions", far_collisions, 80)

    # Evaluate 66F (6) and (13): Lambda_h = s*U + M_h on full cube xs6 (s=4, L=3; z=0 density 3/4).
    s_wt, l_cut = F(4), F(3)

    def k_band(u, v):
        return F(int(abs(scores[u] - scores[v]) <= 1))

    lam1 = {w: s_wt / len(xs6) + F(int(w in pool1)) for w in xs6}
    lam2 = {w: s_wt / len(xs6) + F(int(w in pool2)) for w in xs6}
    u_unif = {w: F(1, len(xs6)) for w in xs6}

    lhs_13 = F(0)
    rel1 = F(0)
    rel2 = F(0)
    grid_steps = 0
    for u in xs6:
        lu, uu = lam1[u], u_unif[u]
        for v in xs6:
            kv = k_band(u, v)
            lhs_13 += lu * lam2[v] * kv
            rel1 += uu * lam2[v] * kv
            rel2 += lu * u_unif[v] * kv
            grid_steps += 1
    check("grid steps", grid_steps, 4096)

    def tag_count(vals, limit):
        return sum(1 for val in vals if val > limit)

    check("tag strict boundary", tag_count((F(2), F(3), F(4)), F(3)), 1)
    b1 = {u: sum(lam2[v] * k_band(u, v) for v in xs6) for u in xs6}
    m1 = s_wt * sum(u_unif[u] * b1[u] for u in xs6)
    cutoff_m1 = m1 / l_cut
    # At L=3, m1/L = 8795/384 > 315/16 tags 0 positions; at L=7/2, m1/(7/2) sits strictly
    # between the two z=0 levels (309/16 and 315/16), tagging exactly 8 positions.
    tagged_pool1 = tag_count([b1[u] for u in pool1], cutoff_m1)
    tagged_mid = tag_count([b1[u] for u in pool1], m1 / F(7, 2))
    eq_check = sum(1 for u in pool1 if b1[u] == b1[pool1[0]])
    check("two-level z0 section on pool1", (eq_check, tagged_mid), (8, 8))
    record(log, "precolor tagged outliers", (m1, cutoff_m1, tagged_pool1),
           (F(8795, 128), F(8795, 384), 0))
    rhs_13 = 6 * s_wt * (rel1 + rel2) + (6 * l_cut) ** 2
    record(log, "precolor trimming slack", rhs_13, F(36753, 32))
    record(log, "precolor decoupled mass", lhs_13, F(48731, 128))

    # Witness B: Paired quadratic digit D(x,y) = x0*y0 + x1*y1 + x2*y2 on {0,1}^6.
    def paired_digit(w):
        return w[0] * w[3] + w[1] * w[4] + w[2] * w[5]

    opt_fit, opt_mse, _ = solve_lsq([((1,) + w, paired_digit(w)) for w in xs6])
    record(log, "paired digit optimal affine mse", opt_mse, F(3, 16))
    check("paired optimal fit coeffs", opt_fit,
          [F(-3, 4), F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(1, 2), F(1, 2)])

    rad_checks = 0
    atom_sq_sum = F(0)
    for w in xs6:
        d_val = paired_digit(w)
        pred = dot(opt_fit, (1,) + w)
        rad = F(1, 4) * sum((-1) ** (w[i] ^ w[i + 3]) for i in range(3))
        check("rademacher residual identity", F(d_val) - pred, rad)
        atom_sq_sum += sum((F(w[i] * w[i + 3]) - F(w[i] + w[i + 3], 2) + F(1, 4)) ** 2
                           for i in range(3))
        rad_checks += 1
    check("rademacher check count", rad_checks, 64)
    record(log, "flat atom squared total", atom_sq_sum, F(12))

    # Fit an affine predictor weighted by a pre-colored cell sample pool M_cell + s*U.
    anchor_sample = [w for w in xs6 if paired_digit(w) == 2][:6]
    weighted_rows = [((1,) + w, paired_digit(w)) for w in xs6 + tuple(anchor_sample)]
    lam_fit, _, _ = solve_lsq(weighted_rows)
    lam_mse = avg((F(paired_digit(w)) - dot(lam_fit, (1,) + w)) ** 2 for w in xs6)
    diff_mse = avg((dot(lam_fit, (1,) + w) - dot(opt_fit, (1,) + w)) ** 2 for w in xs6)
    check("pythagoras empirical decomposition", lam_mse, opt_mse + diff_mse)
    record(log, "precolor empirical mse worse", lam_mse, F(164889, 865928))

    # Exact finite single-residue conditional affine MSE at m'=3, Q=2 (243/1496 < 3/16;
    # invariant under pre-coloring the 3 pairs since D = D_V + D_A1 is unchanged!).
    res_mse = F(0)
    res_cells = 0
    for res in (0, 1):
        dom = [w for w in xs6 if paired_digit(w) % 2 == res]
        _, cell_mse, _ = solve_lsq([((1,) + w, paired_digit(w)) for w in dom])
        res_mse += cell_mse * F(len(dom), len(xs6))
        res_cells += 1
    check("single residue cell count", res_cells, 2)
    record(log, "single residue conditional mse", res_mse, F(243, 1496))
    return len(z0_pts), far_collisions, opt_mse


def decode_coset(y, r, q, cap):
    low = (-cap - r + q - 1) // q
    high = (cap - r) // q
    if low > high:
        raise RuntimeError("empty coset interval")
    t = (F(y) - r) / q
    fl = t // 1
    idx = fl + int(t - fl > F(1, 2))
    return r + q * max(low, min(high, idx))


def pack_two_words(ds, cap, width):
    base = 1 << width
    if base <= 2 * cap:
        raise RuntimeError("insufficient packing width")
    lo = 0
    hi = 0
    blocks = 0
    for off in range(0, len(ds), width):
        chunk = ds[off:off + width]
        blk = sum((d + cap) << j for j, d in enumerate(chunk))
        check("carry-free two-word block range", 0 <= blk < base * base, True)
        lo += (blk % base) << off
        hi += (blk // base) << (off + width)
        blocks += 1
    check("packed block count", blocks, (len(ds) + width - 1) // width)
    return lo, hi, lo + hi - cap * ((1 << len(ds)) - 1)


def loop2_mod2_shmalo_decoder(log):
    # Target A (Regime 1): MOD2-enriched residue-tree digit decoder + Shmalo FEI antichains.
    # 1. Exact coset boundary checks (midpoint downward tie + low/high saturation + two-word carry split).
    record(log, "coset midpoint tie", decode_coset(F(-1), 1, 4, 7), -3)
    record(log, "coset saturation pair",
           (decode_coset(F(-11), 3, 4, 7), decode_coset(F(11), 1, 4, 7)), (-5, 5))
    record(log, "two-word carry split",
           pack_two_words((3, 4, 3, 4, -3, 2), 4, 4), (211, 112, 71))

    # 2. Multi-bit signed weights on 4-pair quadratic bank (8 bits, Q=2, m=4 >= 2Q):
    # compare raw-bit affine leaf decoder (16 errors!) vs MOD2-enriched leaf decoder (0 error!).
    xs8 = cube(8)
    weights = (29, -51, 43, -19)
    q_mod = 2
    cap = len(weights)
    bit_len = max(abs(w) for w in weights).bit_length()

    def gates(w):
        return (w[0] * w[4], w[1] * w[5], w[2] * w[6], w[3] * w[7])

    true_scores = [sum(wt * g for wt, g in zip(weights, gates(w), strict=True)) for w in xs8]

    def run_decoder(use_mod2):
        per_input_digits = {w: [] for w in xs8}
        total_reg_loss = F(0)
        cell_runs = 0
        for bit_j in range(bit_len):
            col_c = tuple(sgn(wt) * ((abs(wt) >> bit_j) & 1) for wt in weights)
            for res in range(q_mod):
                dom = [w for w in xs8
                       if sum(c * g for c, g in zip(col_c, gates(w), strict=True)) % q_mod == res]
                if not dom:
                    continue
                cell_runs += 1
                rows = []
                for w in dom:
                    feat = (1,) + w
                    if use_mod2:
                        feat = feat + (w[0] ^ w[4], w[1] ^ w[5], w[2] ^ w[6], w[3] ^ w[7])
                    d_true = sum(c * g for c, g in zip(col_c, gates(w), strict=True))
                    rows.append((feat, d_true))
                fit, mse, _ = solve_lsq(rows)
                total_reg_loss += mse * F(len(dom), len(xs8))
                for w, (feat, _) in zip(dom, rows, strict=True):
                    per_input_digits[w].append(decode_coset(dot(feat, fit), res, q_mod, cap))
        check("nonempty residue cells", cell_runs, 2 * bit_len)
        reconstructed = [pack_two_words(per_input_digits[w], cap, 4)[2] for w in xs8]
        mistakes = sum(int(a != b) for a, b in zip(reconstructed, true_scores, strict=True))
        return total_reg_loss, mistakes, cell_runs

    loss_aff, err_aff, cells_aff = run_decoder(False)
    loss_m2, err_m2, cells_m2 = run_decoder(True)
    check("same cell partition", cells_aff, cells_m2)
    record(log, "raw affine signed-digit mistakes", (loss_aff, err_aff), (F(177467, 255255), 16))
    record(log, "mod2 signed-digit zero loss", (loss_m2, err_m2), (F(0), 0))

    # 3. Exact rational MSE table across AND_2, MAJ_3, and asymmetric LTF_4.
    mse_table = []
    for w_vec, cut in (((1, 1), 2), ((1, 1, 1), 2), ((1, 2, 3, 4), 5)):
        dim = len(w_vec)
        pts = cube(dim)
        yb = [int(sum(a * b for a, b in zip(w_vec, p, strict=True)) >= cut) for p in pts]
        _, m_aff, _ = solve_lsq([((1,) + p, y) for p, y in zip(pts, yb, strict=True)])
        _, m_p2, _ = solve_lsq([
            ((1,) + p + tuple(p[i] ^ p[j] for i, j in combinations(range(dim), 2)), y)
            for p, y in zip(pts, yb, strict=True)
        ])
        _, m_p3, _ = solve_lsq([
            ((1,) + p + tuple(p[i] ^ p[j] for i, j in combinations(range(dim), 2))
             + tuple(p[i] ^ p[j] ^ p[k] for i, j, k in combinations(range(dim), 3)), y)
            for p, y in zip(pts, yb, strict=True)
        ])
        mse_table.append((m_aff, m_p2, m_p3))
    record(log, "mod2 ltf residual table", mse_table, [
        (F(1, 16), F(0), F(0)),
        (F(1, 16), F(1, 16), F(0)),
        (F(19, 256), F(13, 256), F(1, 256)),
    ])

    # 4. Shmalo arXiv:2610.16069v1 Lemmas 3.1-3.2 pivotal antichain audit on
    # exponentially weighted Fibonacci LTF (w = (13, 8, 5, 3, 2, 1), theta = 16).
    fib_w = (13, 8, 5, 3, 2, 1)
    fib_cut = 16

    def fib_ltf(y):
        return 1 if sum(a * b for a, b in zip(fib_w, y, strict=True)) >= 2 * fib_cut - sum(fib_w) else -1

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

    check("comparable both directions",
          comparable_pairs(((1, 1), (-1, -1), (-1, 1))), 3)

    total_pivots = 0
    comparable_violations = 0
    fiber_checks = 0
    max_sperner_slack = -1
    for coord in range(6):
        pred_len = coord
        succ_len = 5 - coord
        sperner_cap = comb(pred_len, pred_len // 2)
        for succ in signs_cube(succ_len):
            piv_set = []
            for pred in signs_cube(pred_len):
                y_plus = pred + (1,) + succ
                y_minus = pred + (-1,) + succ
                if fib_ltf(y_plus) != fib_ltf(y_minus):
                    piv_set.append(pred)
                    total_pivots += 1
            max_sperner_slack = max(max_sperner_slack, len(piv_set) - sperner_cap)
            comparable_violations += comparable_pairs(piv_set)
            fiber_checks += 1
    check("sperner tight attainment", max_sperner_slack, 0)
    check("shmalo fiber count", fiber_checks, 63)
    record(log, "shmalo pivotal antichain", (total_pivots, comparable_violations), (50, 0))
    return err_aff, err_m2, total_pivots


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    ops = 0
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] += ai * bj
            ops += 1
    check("poly_mul ops", ops, len(a) * len(b))
    while len(out) > 1 and out[-1] == 0:
        out.pop()
    return out


def poly_eval(coeffs, y):
    total = 0
    power = 1
    visited = 0
    for c in coeffs:
        total += c * power
        power = power * y
        visited += 1
    check("poly_eval terms", visited, len(coeffs))
    return total


def loop3_parity_lift_contraction(log):
    # Target A (Regime 2): OpenAI #378 Lemma 5.1 closed-form Catalan parity lift
    # & Lemma 5.2 / Theorem D.1 V-graded ring B_{P0, ell} = (Z/2^{P0} Z)[V]/(V^ell).
    congruence_checks = 0
    neg_eval_checks = 0
    signed_y_acc = 0
    max_deg_seen = 0
    for ell in (1, 2, 3, 5, 7):
        bt_left = [((-1) ** i) * comb(ell, i) for i in range(ell + 1)]
        bt_right = [comb(ell + j - 1, j) for j in range(ell)]
        bt_poly = poly_mul(bt_left, bt_right)

        # Closed-form identity: (1 - Y) + (1 - 2Y) * sum_{j=1}^{ell-1} (-1)^j C(2j-1, j-1) (Y^2 - Y)^j
        cf_poly = [1, -1] + [0] * (2 * ell)
        h_pow = [1]
        for j in range(1, ell):
            h_pow = poly_mul(h_pow, [0, -1, 1])
            piece = poly_mul([1, -2], h_pow)
            coeff = ((-1) ** j) * comb(2 * j - 1, j - 1)
            for deg_k, val in enumerate(piece):
                cf_poly[deg_k] += coeff * val
        while len(cf_poly) > 1 and cf_poly[-1] == 0:
            cf_poly.pop()
        check(("closed form #378 Lem 5.1", ell), cf_poly, bt_poly)
        max_deg_seen = max(max_deg_seen, len(cf_poly) - 1)
        mod_2ell = 1 << ell
        for y in range(-10, 19):
            got = poly_eval(cf_poly, y) % mod_2ell
            want = int(y % 2 == 0)
            check(("mod 2^ell parity", ell, y), got, want)
            if y < 0:
                neg_eval_checks += 1
            signed_y_acc += y * (2 * got - 1) * ell
            congruence_checks += 1
    check("congruence check count", (congruence_checks, neg_eval_checks), (5 * 29, 50))
    record(log, "catalan parity lift max deg", (max_deg_seen, signed_y_acc), (13, 72))

    # Exact V-graded contraction in B_{6, 6} = (Z/64Z)[V]/(V^6) for pair-CAPP on n=5 bits
    # with m=4 overlapping quadratic/MOD2 gates and signed top weights (zero error!).
    p0_mod = 64
    ell_v = 6
    xs5 = cube(5)
    w_top1, cut1 = (3, -2, 5, -1), 2
    w_top2, cut2 = (-1, 4, -2, 3), 1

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
        check("b_factor len", len(out), ell_v)
        return out

    def ring_mul(u_vec, v_vec):
        res = [0] * ell_v
        pairs = 0
        for i, ui in enumerate(u_vec):
            for j in range(ell_v - i):
                res[i + j] = (res[i + j] + ui * v_vec[j]) % p0_mod
                pairs += 1
        check("truncated V pairs", pairs, ell_v * (ell_v + 1) // 2)
        return res

    # Gate polynomials over Z (whose parity is the Boolean gate value):
    # g0 = x0*x1 + x2, g1 = x1*x3 + x4, g2 = x0*x2*x4 + x3, g3 = x2*x3 + x0*x4.
    def raw_gates(x):
        return (
            x[0] * x[1] + x[2],
            x[1] * x[3] + x[4],
            x[0] * x[2] * x[4] + x[3],
            x[2] * x[3] + x[0] * x[4],
        )

    direct_pair_hits = 0
    contracted_acc = [0] * ell_v
    b_patterns = cube(4)
    total_evals = 0
    for x in xs5:
        rg = raw_gates(x)
        bg_true = tuple(v % 2 for v in rg)
        c1 = sum(w * b for w, b in zip(w_top1, bg_true, strict=True)) >= cut1
        c2 = sum(w * b for w, b in zip(w_top2, bg_true, strict=True)) >= cut2
        if c1 and not c2:
            direct_pair_hits += 1
        for b_cand in b_patterns:
            t1 = sum(w * b for w, b in zip(w_top1, b_cand, strict=True)) >= cut1
            t2 = sum(w * b for w, b in zip(w_top2, b_cand, strict=True)) >= cut2
            if not (t1 and not t2):
                total_evals += 1
                continue
            prod_v = [1] + [0] * (ell_v - 1)
            for g_val, b_bit in zip(rg, b_cand, strict=True):
                prod_v = ring_mul(prod_v, b_factor(g_val + b_bit))
            contracted_acc = [(a + b) % p0_mod for a, b in zip(contracted_acc, prod_v, strict=True)]
            total_evals += 1
    check("contraction grid evaluations", total_evals, 32 * 16)
    recovered_count = sum(contracted_acc) % p0_mod
    record(log, "v-graded pair-capp exact count",
           (recovered_count, tuple(contracted_acc)),
           (direct_pair_hits, (9, 38, 36, 24, 0, 32)))
    # Linear-degree cap Lemma 5.2: k*(m + 2*(ell-1)) = 3*(4 + 10) = 42 vs ungraded 3*4*(2*6-1) = 132.
    ungraded_deg = 3 * 4 * (2 * ell_v - 1)
    graded_deg = 3 * (4 + 2 * (ell_v - 1))
    record(log, "v-graded degree compression", (graded_deg, ungraded_deg), (42, 132))
    return congruence_checks, recovered_count, graded_deg


def proj_from_cols(cols, dim):
    if not cols:
        return [[F(0)] * dim for _ in range(dim)]
    a_mat = mat_transpose(cols)
    gram_inv = mat_inv(mat_mul(mat_transpose(a_mat), a_mat))
    proj = mat_mul(mat_mul(a_mat, gram_inv), mat_transpose(a_mat))
    check("projection idempotent", mat_mul(proj, proj), proj)
    return proj


def maj_fourier_coeff(m_odd, deg_j):
    if deg_j % 2 == 0 or deg_j < 1 or deg_j > m_odd:
        return F(0)
    r_half = (deg_j - 1) // 2
    m_half = (m_odd - 1) // 2
    return F(((-1) ** r_half) * comb(m_half, r_half) * comb(m_odd - 1, m_half),
             (1 << (m_odd - 1)) * comb(m_odd - 1, 2 * r_half))


def loop4_b1_sensitivity_and_entropy(log):
    # Target B (Route B1):
    # 1. OpenAI #127 Lemma 2 (one-sided coupling) & Lemma 3 / Section 5 exact rational grading.
    joint_uv = (((0, 1), F(1, 3)), ((1, 2), F(1, 3)), ((2, 0), F(1, 3)))
    marg_u = {k: sum(p for (u, _), p in joint_uv if u == k) for k in range(3)}
    marg_v = {k: sum(p for (_, v), p in joint_uv if v == k) for k in range(3)}
    check("equal marginals", marg_u, marg_v)
    mean_u = sum(k * p for k, p in marg_u.items())
    var_u = sum(((F(k) - mean_u) ** 2) * p for k, p in marg_u.items())
    max_up = max(v - u for (u, v), _ in joint_uv)
    min_down = min(v - u for (u, v), _ in joint_uv)
    check("asymmetric jump", (max_up, min_down), (1, -2))
    mse_uv = sum(((F(u - v)) ** 2) * p for (u, v), p in joint_uv)
    record(log, "one-sided coupling bound", (mse_uv, var_u), (F(2), F(2, 3)))

    # Exact rational #127 weighted grading M on n=3 for p(x) = -3*x0 - 2*x2 + 2*x0*x1 + 2*x1*x2.
    def p_quad3(x):
        return -3 * x[0] - 2 * x[2] + 2 * x[0] * x[1] + 2 * x[1] * x[2]

    def twist3(x, f_bit):
        return x[0] * x[1] * x[2] * f_bit

    check("nonunit p_quad3", p_quad3((3, 2, -5)), -7)
    check("nonunit twist3", twist3((2, 3, 5), 7), 210)

    pts3 = signs_cube(3)
    n_pts = len(pts3)
    p_vals = [p_quad3(x) for x in pts3]
    root_w = [3 if abs(v) == 9 else 1 for v in p_vals]
    check("perfect square modulus", [r ** 2 for r in root_w], [abs(v) for v in p_vals])
    f_vals = [sgn(v) for v in p_vals]
    h_vals = [twist3(x, f) for x, f in zip(pts3, f_vals, strict=True)]

    k_projs = []
    for deg_k in range(4):
        cols = []
        for mask in range(n_pts):
            if mask.bit_count() <= deg_k:
                col = [F(root_w[idx]) * ((-1) ** sum(
                    1 for b in range(3) if ((mask >> b) & 1) and pts3[idx][b] == -1
                )) for idx in range(n_pts)]
                cols.append(col)
        k_projs.append(proj_from_cols(cols, n_pts))

    pi_grades = [k_projs[0]] + [
        [[k_projs[k][i][j] - k_projs[k - 1][i][j] for j in range(n_pts)] for i in range(n_pts)]
        for k in range(1, 4)
    ]
    m_op = [[sum((F(k) - F(3, 2)) * pi_grades[k][i][j] for k in range(4))
             for j in range(n_pts)] for i in range(n_pts)]
    hs_m = sum(m_op[i][j] ** 2 for i in range(n_pts) for j in range(n_pts))
    record(log, "grading fixed hs norm", hs_m, F(6))

    a0_diag = sum(m_op[i][i] ** 2 for i in range(n_pts))
    f_far = F(0)
    eh_edges = 0
    pair_visits = 0
    for i in range(n_pts):
        for j in range(n_pts):
            dist = sum(int(pts3[i][b] != pts3[j][b]) for b in range(3))
            if dist >= 2:
                f_far += m_op[i][j] ** 2
            elif dist == 1 and h_vals[i] == h_vals[j]:
                eh_edges += 1
            pair_visits += 1
    check("grading pair visits", pair_visits, 64)
    record(log, "grading far vs diagonal", (f_far, a0_diag),
           (F(2, 3), F(1938, 1225)))

    h_op = [[F(h_vals[i] if i == j else 0) for j in range(n_pts)] for i in range(n_pts)]
    mh = mat_mul(m_op, h_op)
    hm = mat_mul(h_op, m_op)
    hs_anti = sum((mh[i][j] + hm[i][j]) ** 2 for i in range(n_pts) for j in range(n_pts))
    blk00 = mat_mul(mat_mul(pi_grades[0], h_op), pi_grades[0])
    blk00_norm = sum(blk00[i][j] ** 2 for i in range(n_pts) for j in range(n_pts))
    record(log, "grading zero block and edge bound",
           (blk00_norm, eh_edges, hs_anti), (F(0), 8, F(6136, 525)))

    # 2. Central-oscillation counterexample family P_a (Prop 4.1): record SIGNED top Walsh
    # correlation shat[-1] > 0 so (-1)**r_cut orientation is verified directly.
    osc_stats = []
    for m_len, l_cut, r_cut in ((4, 1, 3), (6, 1, 5), (8, 1, 7)):
        cube_m = signs_cube(m_len)
        n_m = len(cube_m)
        p_tab = []
        for y in cube_m:
            negs = sum(1 for v in y if v == -1)
            val = (-1) ** r_cut
            for j in range(l_cut, r_cut):
                val = val * (2 * negs - 2 * j - 1)
            p_tab.append(val)
        s_tab = [sgn(v) for v in p_tab]
        edge_flips = 0
        for idx in range(n_m):
            for bit in range(m_len):
                if s_tab[idx] != s_tab[idx ^ (1 << bit)]:
                    edge_flips += 1
        inf_p = F(edge_flips, n_m)
        shat = fwht(s_tab)
        osc_stats.append((inf_p, shat[-1]))
    record(log, "central oscillation parity dominance", osc_stats, [
        (F(3), F(3, 4)),
        (F(45, 8), F(15, 16)),
        (F(63, 8), F(63, 64)),
    ])

    # 3. 65W Loop 5 singleton-padded B^3 attack slain by truncated Fourier-entropy pruning:
    # (a) 9-var product P_{4,1,3}(Y0..Y3) * MAJ_5(Z0..Z4) at tau = 1/256 genuinely prunes
    # 70 positive-energy tail modes (keeping 58 of 128 nonzero modes vs 502 naive subsets,
    # capturing 477/512 energy, with signed top Walsh mode +9/32);
    def p_prod9(w):
        negs_y = sum(1 for v in w[:4] if v == -1)
        py = ((-1) ** 3) * (2 * negs_y - 3) * (2 * negs_y - 5)
        pz = sum(w[4:])
        return py * pz

    check("p_prod9 nonunit magnitude", p_prod9((1,) * 9), -75)
    pts9 = list(product((1, -1), repeat=9))
    prod_sign = [sgn(p_prod9(w)) for w in pts9]
    chat = fwht(prod_sign)
    check("parseval 9-var product", sum(c ** 2 for c in chat), F(1))
    # Cross-check exact MAJ_5 Fourier formula against direct FWHT on 5 variables:
    pts5_std = list(product((1, -1), repeat=5))
    maj5_hat = fwht([sgn(sum(z)) for z in pts5_std])
    maj5_checks = 0
    for mask, c_val in enumerate(maj5_hat):
        check("maj5 closed form mode", c_val, maj_fourier_coeff(5, mask.bit_count()))
        maj5_checks += 1
    check("maj5 mode count", maj5_checks, 32)

    naive_subsets = sum(comb(9, j) for j in range(8))
    tau_prune = F(1, 256)
    heavy_modes = [c for c in chat if c ** 2 >= tau_prune]
    pruned_modes = [c for c in chat if F(0) < c ** 2 < tau_prune]
    check("nontrivial positive modes pruned", len(pruned_modes), 70)
    captured_energy = sum(c ** 2 for c in heavy_modes)
    record(log, "entropy pruning sparsity compression",
           (len(heavy_modes), naive_subsets, captured_energy, chat[-1]),
           (58, 502, F(477, 512), F(9, 32)))

    # (b) Exact rational dyadic certificates comparing degree <= 3 truncated entropy
    # H_{<=3}(MAJ_M) = O(log M) against full H(MAJ_M) = Theta(sqrt(M)) for M in (3, 9, 25, 101).
    maj_entropy_certs = []
    for m_odd in (3, 9, 25, 101):
        parseval_m = F(0)
        h_full_low = F(0)
        h_le3_high = F(0)
        odd_levels = 0
        for deg_j in range(1, m_odd + 1, 2):
            c2 = maj_fourier_coeff(m_odd, deg_j) ** 2
            wj = comb(m_odd, deg_j) * c2
            parseval_m += wj
            k_fl = (c2.denominator // c2.numerator).bit_length() - 1
            check("dyadic log2 bracket",
                  (c2.numerator << k_fl) <= c2.denominator < (c2.numerator << (k_fl + 1)), True)
            h_full_low += wj * k_fl
            if deg_j <= 3:
                h_le3_high += wj * (k_fl + 1)
            odd_levels += 1
        check("maj parseval and levels", (parseval_m, odd_levels), (F(1), (m_odd + 1) // 2))
        if m_odd <= 25:
            maj_entropy_certs.append((h_le3_high, h_full_low))
        else:
            # At M=101: H_{<=3}(MAJ_101) < 8 while full H(MAJ_101) > 21!
            check("maj101 truncated vs sqrt separation",
                  (h_le3_high < F(8), h_full_low > F(21)), (True, True))
    record(log, "maj truncated vs full entropy", maj_entropy_certs, [
        (F(3), F(2)),
        (F(16275, 4096), F(37545, 8192)),
        (F(49180265459325, 8796093022208), F(85753275445665, 8796093022208)),
    ])
    return eh_edges, osc_stats[-1][0], len(heavy_modes)


def loop5_envelopes_and_psd_splitting(log):
    # Target B (Route B2 Part 1):
    # 1. Positive odd-integer envelope E(Y) >= 1 breaking 66W (10) on AND_4 at d=4
    # (certified rational t4_low = 18/5 < 14/sqrt(15)), exact closed-form ||p||_{t_d},
    # and exact rational nuclear norm ||M_q||_* certificates at k=1, d=2.
    t4_low = F(18, 5)
    check("certified t4 numerator gap",
          t4_low.denominator ** 2 * 196 - 15 * t4_low.numerator ** 2, 40)
    pts4 = signs_cube(4)
    p_and4 = [2 * int(all(v == -1 for v in y)) - 1 for y in pts4]
    q_env4 = [-7 - 2 * sum(y) for y in pts4]
    env_vals = [abs(v) for v in q_env4]
    check("exact envelope spectrum", sorted(set(env_vals)), [1, 3, 7, 11, 15])
    sign_checks = 0
    for pv, qv, ev in zip(p_and4, q_env4, env_vals, strict=True):
        check("envelope sign preservation", (sgn(qv), F(qv, pv)), (pv, F(ev)))
        sign_checks += 1
    check("and4 cube visits", sign_checks, 16)
    phat4 = fwht(p_and4)
    qhat4 = fwht(q_env4)
    norm_p = sum(abs(c) * (t4_low ** (idx.bit_count())) for idx, c in enumerate(phat4))
    norm_p_closed = 2 * (((1 + t4_low) / 2) ** 4) + 1 - F(1, 1 << (4 - 2))
    check("prop51 closed form norm_p", norm_p, norm_p_closed)
    norm_q = sum(abs(c) * (t4_low ** (idx.bit_count())) for idx, c in enumerate(qhat4))

    # Direct exact rational ||M_q||_* audit at k=1, d=2 (q(Y1) = -1 - 2*Y1):
    # - Untagged 4x4 matrix M_q has two unit singular values (eigenvectors (0,1,-1,0), (0,1,1,-2))
    #   and a 2D block with s1^2 + s4^2 = 4, (s1*s4)^2 = 9/4 => (s1 + s4)^2 = 7 => ||M_q||_* = 2 + sqrt(7),
    #   strictly satisfying ||q||_{t_2} = 1 + 4/sqrt(3) < 2 + sqrt(7) = ||M_q||_* < 5 = (2k-1) + 2k*2^{d/2}.
    # - Tagged 8x8 matrix M_{q,tag} has rank <= 5 and tr(G_tag) = tr(G_tag^2) = 5, so Cauchy-Schwarz
    #   forces five unit singular values and exact nuclear norm ||M_{q,tag}||_* = 5 = (2k-1) + 2k*2^{d/2}.
    check("ip_sign table and shift",
          ([ip_sign(u, v) for u in range(4) for v in range(4)], ip_sign(3, 3, 1)),
          ([1, 1, 1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1], -1))
    mq_untag = [[F(-1 - 2 * ip_sign(u, v), 4) for v in range(4)] for u in range(4)]
    g_untag = mat_mul(mq_untag, mat_transpose(mq_untag))
    for e_vec in ([[F(0)], [F(1)], [F(-1)], [F(0)]], [[F(0)], [F(1)], [F(1)], [F(-2)]]):
        check("untagged unit singular mode", mat_mul(g_untag, e_vec), e_vec)
    tr_gu = sum(g_untag[i][i] for i in range(4))
    tr_gu2 = sum(g_untag[i][j] * g_untag[j][i] for i in range(4) for j in range(4))
    s_pair_sq = (tr_gu - 2) + 2 * F(3, 2)
    check("untagged 2d block invariants",
          (tr_gu - 2, ((tr_gu - 2) ** 2 - (tr_gu2 - 2)) / 2, s_pair_sq), (F(4), F(9, 4), F(7)))

    pts_tag = tuple(product(range(4), (0, 1)))
    mq_tag = [[F(-1 - 2 * ip_sign(u, v, a + b), 8)
               for v, b in pts_tag] for u, a in pts_tag]
    g_tag = mat_mul(mq_tag, mat_transpose(mq_tag))
    tr_gt = sum(g_tag[i][i] for i in range(8))
    tr_gt2 = sum(g_tag[i][j] * g_tag[j][i] for i in range(8) for j in range(8))
    check("tagged nuclear norm attains upper bound", (tr_gt, tr_gt2), (F(5), F(5)))
    record(log, "positive envelope breaks eq10",
           (norm_p, norm_q, s_pair_sq, tr_gt), (F(283591, 5000), F(179, 5), F(7), F(5)))

    # 2. Raw-coordinate strictly positive envelope E(u,v) >= 1 on 16x16 Hadamard IP_4:
    n_side = 16
    f_had = [[ip_sign(u, v) for v in range(n_side)] for u in range(n_side)]
    e_raw = [[1 + 2 * ((u ^ (2 * v)) % 3) for v in range(n_side)] for u in range(n_side)]
    min_env = min(e_raw[u][v] for u in range(n_side) for v in range(n_side))
    a_ef = [[F(f_had[u][v] * e_raw[u][v], n_side) for v in range(n_side)] for u in range(n_side)]
    aligned_entries = sum(int(sgn(a_ef[u][v]) == f_had[u][v])
                          for u in range(n_side) for v in range(n_side))
    check("strictly positive sign-aligned envelope", (min_env, aligned_entries), (1, 256))
    q_dual = [[F(f_had[u][v], 4) for v in range(n_side)] for u in range(n_side)]
    check("dual witness orthogonal",
          mat_mul(q_dual, mat_transpose(q_dual)),
          [[F(int(i == j)) for j in range(n_side)] for i in range(n_side)])
    a_unit = [[F(f_had[u][v], n_side) for v in range(n_side)] for u in range(n_side)]
    trace_unit = sum(q_dual[u][v] * a_unit[u][v] for u in range(n_side) for v in range(n_side))
    trace_dual = sum(q_dual[u][v] * a_ef[u][v] for u in range(n_side) for v in range(n_side))
    mean_env = avg(e_raw[u][v] for u in range(n_side) for v in range(n_side))
    check("von neumann envelope identity", trace_dual, trace_unit * mean_env)
    record(log, "envelope immune margin bound", (trace_unit, trace_dual),
           (F(4), F(47, 4)))

    # 3. OpenAI #112 Definition 5.1 finite Hankel + F_2[Z]/(Z^3 + Z + 1) hard slice (r=3, t=2, d0=5):
    u_seed = (0, 0, 1, 0, 0, 0, 0)

    def gf8_mul(a, b):
        # Elements 0..7 represent a0 + a1*Z + a2*Z^2 mod (Z^3 + Z + 1).
        p = 0
        cur = a
        for bit in range(3):
            if (b >> bit) & 1:
                p ^= cur
            carry = (cur >> 2) & 1
            cur = ((cur << 1) & 7) ^ (3 * carry)
        return p

    # Verify F_8 = F_2[Z]/(Z^3 + Z + 1) field structure & primitive root Z=2 of order 7:
    z_pows = []
    acc_z = 1
    for _ in range(7):
        acc_z = gf8_mul(acc_z, 2)
        z_pows.append(acc_z)
    check("gf8 primitive root and Z^3=Z+1",
          (gf8_mul(4, 2), len(set(z_pows)), z_pows[-1]), (3, 7, 1))

    hashes = []
    for x_short in cube(3):
        x_full = x_short + (0, 0)
        h_bits = [sum(u_seed[i + s] * x_full[s] for s in range(5)) % 2 for i in range(3)]
        hashes.append(h_bits[0] + 2 * h_bits[1] + 4 * h_bits[2])
    check("hankel seed bijection onto F_8", sorted(hashes), list(range(8)))

    slice_mat = []
    for h_val in hashes:
        row = []
        for b0 in range(8):
            for b1 in range(8):
                poly_val = b0 ^ gf8_mul(b1, h_val)
                lam0 = poly_val & 1
                row.append((-1) ** lam0)
        slice_mat.append(row)
    gram_slice = mat_mul(slice_mat, mat_transpose(slice_mat))
    off_diag_abs = sum(abs(gram_slice[i][j]) for i in range(8) for j in range(8) if i != j)
    diag_vals = [gram_slice[i][i] for i in range(8)]
    check("hankel slice exact row orthogonality",
          (off_diag_abs, min(diag_vals), max(diag_vals)), (F(0), F(64), F(64)))
    norm2_slice = F(max(diag_vals), 8 * 64)
    col_balance = sum(slice_mat[0])
    record(log, "oai112 hankel slice norm2", (norm2_slice, col_balance), (F(1, 8), 0))

    # 4. OpenAI #126 Lemma 3.1 exact rational PSD splitting & Theorem 5.3 pinching bounds:
    q_orth = [
        [F(2, 3), F(-2, 3), F(1, 3)],
        [F(1, 3), F(2, 3), F(2, 3)],
        [F(2, 3), F(1, 3), F(-2, 3)],
    ]
    qt_orth = mat_transpose(q_orth)
    ident3 = [[F(int(i == j)) for j in range(3)] for i in range(3)]
    check("q_orth orthogonal", mat_mul(q_orth, qt_orth), ident3)

    m1_base = [[F(5), F(4), F(6)], [F(0), F(3), F(0)], [F(0), F(0), F(2)]]
    m2_base = [[F(3), F(0), F(0)], [F(4), F(0), F(0)], [F(0), F(0), F(0)]]
    m3_base = [[F(4), F(0), F(0)], [F(0), F(0), F(0)], [F(3), F(0), F(0)]]
    ms = [mat_mul(q_orth, m_b) for m_b in (m1_base, m2_base, m3_base)]
    as_psd = [mat_mul(m_z, mat_transpose(m_z)) for m_z in ms]
    check("psd matrices noncommuting",
          mat_mul(as_psd[0], as_psd[1]) != mat_mul(as_psd[1], as_psd[0]), True)

    p_projs = []
    for s_idx in range(3):
        e_diag = [[F(int(i == j == s_idx)) for j in range(3)] for i in range(3)]
        p_projs.append(mat_mul(mat_mul(q_orth, e_diag), qt_orth))

    sum_p = [[sum(p_projs[s][i][j] for s in range(3)) for j in range(3)] for i in range(3)]
    check("projections sum to identity", sum_p, ident3)

    lhs_split = F(0)
    rhs_tr = F(0)
    split_pairs = 0
    for z in range(3):
        for s in range(3):
            if s != z:
                comp = mat_mul(mat_mul(p_projs[s], as_psd[z]), p_projs[s])
                lhs_split += sum(comp[i][j] ** 2 for i in range(3) for j in range(3))
                prod_aa = mat_mul(as_psd[z], as_psd[s])
                rhs_tr += sum(prod_aa[i][i] for i in range(3))
                split_pairs += 1
    check("psd split ordered off-diagonal pairs", split_pairs, 6)
    record(log, "oai126 psd splitting ratio",
           (lhs_split, rhs_tr), (F(434), F(5650)))

    # 5. Direct exact-rational audit of Theorem 5.3 ((17a) one-sided sqrt(L)||M_q||_* and
    # (17b) two-sided ||M_q||_* with left + right Gram overlaps):
    # (a) L=4 sharpness witness M_s = e_s e_1^T: zero left overlap, sum ||M_s||_* = 4 = sqrt(4)*2,
    #     right overlap sum_{z!=z'} tr(B_z B_{z'}) = 12 supplies the two-sided slack!
    ms4 = [[[F(int(r == s and c == 0)) for c in range(4)] for r in range(4)] for s in range(4)]
    left_ov4 = F(0)
    right_ov4 = F(0)
    for z in range(4):
        az = mat_mul(ms4[z], mat_transpose(ms4[z]))
        bz = mat_mul(mat_transpose(ms4[z]), ms4[z])
        for zp in range(4):
            if zp != z:
                azp = mat_mul(ms4[zp], mat_transpose(ms4[zp]))
                bzp = mat_mul(mat_transpose(ms4[zp]), ms4[zp])
                left_ov4 += sum(mat_mul(az, azp)[i][i] for i in range(4))
                right_ov4 += sum(mat_mul(bz, bzp)[i][i] for i in range(4))
    # Exact nuclear norms: ||M_s||_* = 1 (sum = 4), ||M_q||_* = ||1_4 e_1^T||_* = 2.
    check("thm53 l4 sharpness witness", (left_ov4, right_ov4, 4 == 2 * 2), (F(0), F(12), True))

    # (b) Full-rank-3 non-commuting exact-integer-SVD decomposition M_q = M_1 + M_2 + M_3:
    #     M_q = (Q_orth * R_9) * diag(63, 18, 63) => ||M_q||_* = 144, while
    #     sum_{s=1}^3 ||P_s M_q||_* = 57 + 42 + 57 = 156 > 144 <= sqrt(3)*144,
    #     and (||M_1||_*, ||M_2||_*, ||M_3||_*) = (78, 41, 81) => sum ||M_s||_* = 200.
    r9_orth = [
        [F(-1, 9), F(4, 9), F(8, 9)],
        [F(4, 9), F(-7, 9), F(4, 9)],
        [F(8, 9), F(4, 9), F(-1, 9)],
    ]
    check("r9_orth orthogonal", mat_mul(r9_orth, mat_transpose(r9_orth)), ident3)
    b1_int = [[F(26), F(0), F(0)], [F(52), F(0), F(0)], [F(52), F(0), F(0)]]
    b2_int = [[F(-33), F(0), F(0)], [F(-24), F(0), F(0)], [F(4), F(0), F(0)]]
    b3_int = [[F(0), F(8), F(56)], [F(0), F(-14), F(28)], [F(0), F(8), F(-7)]]
    bq_int = [[b1_int[i][j] + b2_int[i][j] + b3_int[i][j] for j in range(3)] for i in range(3)]
    check("bq_int exact svd factorization",
          bq_int, mat_mul(r9_orth, [[F(63), F(0), F(0)], [F(0), F(18), F(0)], [F(0), F(0), F(63)]]))
    # Certify exact integer row norms of B_q (||P_s M_q||_* = 57, 42, 57) and summand norms (78, 41, 81):
    pinched_norms = [57, 42, 57]
    for s_idx, want_r in enumerate(pinched_norms):
        row_sq = sum(bq_int[s_idx][j] ** 2 for j in range(3))
        check("exact pinched row norm", row_sq, F(want_r ** 2))
    check("b1 b2 exact pythagorean norms",
          (sum(b1_int[i][0] ** 2 for i in range(3)), sum(b2_int[i][0] ** 2 for i in range(3))),
          (F(78 ** 2), F(41 ** 2)))
    check("b3 orthogonal columns 18 and 63",
          mat_mul(mat_transpose(b3_int), b3_int),
          [[F(0), F(0), F(0)], [F(0), F(18 ** 2), F(0)], [F(0), F(0), F(63 ** 2)]])
    ms_int = [mat_mul(q_orth, b_m) for b_m in (b1_int, b2_int, b3_int)]
    as_int = [mat_mul(m_z, mat_transpose(m_z)) for m_z in ms_int]
    check("int svd psd noncommuting",
          mat_mul(as_int[0], as_int[1]) != mat_mul(as_int[1], as_int[0]), True)
    tr_aa_int = F(0)
    for z in range(3):
        for zp in range(3):
            if zp != z:
                prod_i = mat_mul(as_int[z], as_int[zp])
                tr_aa_int += sum(prod_i[i][i] for i in range(3))
    sum_ms_nuc = F(78 + 41 + 81)
    mq_nuc = F(63 + 18 + 63)
    sum_pinched = F(sum(pinched_norms))
    # Verify (sum ||P_s M_q||_*) > ||M_q||_*, (sum ||P_s M_q||_*)^2 <= 3 * ||M_q||_*^2,
    # and 4th-power slack (sum ||M_s||_* - ||M_q||_*)^4 <= (L(L-1)r)^3 * 2^(L-1) * 16 * tr_aa_int (r=2, L=3):
    check("thm53 repaired inequalities hold",
          (sum_pinched > mq_nuc,
           sum_pinched ** 2 <= 3 * (mq_nuc ** 2),
           (sum_ms_nuc - mq_nuc) ** 4 <= (12 ** 3) * 4 * 16 * tr_aa_int),
          (True, True, True))
    record(log, "thm53 exact pinching audit",
           (mq_nuc, sum_pinched, sum_ms_nuc, tr_aa_int),
           (F(144), F(156), F(200), F(33217288)))
    return norm_p, trace_dual, lhs_split


def f3_inv_mat(m):
    dim = len(m)
    aug = [[m[i][j] % 3 for j in range(dim)] + [int(i == j) for j in range(dim)]
           for i in range(dim)]
    for col in range(dim):
        piv = next((r for r in range(col, dim) if aug[r][col] % 3 != 0), None)
        if piv is None:
            raise RuntimeError("singular F_3 matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv_pv = 1 if aug[col][col] % 3 == 1 else 2
        aug[col] = [(v * inv_pv) % 3 for v in aug[col]]
        for r in range(dim):
            if r != col and aug[r][col] % 3 != 0:
                fac = aug[r][col] % 3
                aug[r] = [(u - fac * v) % 3 for u, v in zip(aug[r], aug[col], strict=True)]
    return [row[dim:] for row in aug]


def loop6_hs_collapse_and_cqw_carry(log):
    # Target B (Route B2 Part 2):
    # 1. Bun-Juvekar arXiv:2610.37634v1:
    # (a) Homogeneous parity obstruction to strict polynomial sign-representation of Q2;
    # (b) Exact rational Chebyshev-integral sign approximant (Theorem 6.1) & bucket quantization.
    quad_pts = ((-1, -1, -1), (-1, 1, -1), (1, -1, -1), (1, 1, 1))

    def homog_eval(c_vec, deg, s1, s2):
        return sum(c * (s1 ** i) * (s2 ** (deg - i))
                   for c, i in zip(c_vec, range(deg + 1), strict=True))

    def strict_homog_rep(c_vec, deg, pts):
        for s1, s2, q_sign in pts:
            val = homog_eval(c_vec, deg, s1, s2)
            if val == 0 or sgn(val) != q_sign:
                return False
        return True

    check("homog_eval nonunit", homog_eval((2, 3, 5), 2, 2, 3), 56)
    # Positive control where val == 0 at (1, 1) is the SOLE reason strict representation fails
    # (for -s2 + s1: at (1,1) val=0 -> sgn(0)=+1==1, at (-1,1) val=-2 -> sgn(-2)=-1==-1!):
    check("zero tie rejected in strict sign rep",
          strict_homog_rep((-1, 1), 1, ((1, 1, 1), (-1, 1, -1))), False)
    check("strict sign rep positive control",
          strict_homog_rep((0, 1), 1, ((1, 1, 1), (-1, 1, -1))), True)

    homog_failures = 0
    for deg in range(1, 7):
        for c_vec in product(range(-2, 3), repeat=deg + 1):
            if not any(c_vec):
                continue
            if not strict_homog_rep(c_vec, deg, quad_pts):
                homog_failures += 1
    expected_nonzero = sum((5 ** (deg + 1)) - 1 for deg in range(1, 7))
    record(log, "bun-juvekar quadrant homog obstruction", homog_failures, expected_nonzero)

    # Exact rational univariate Chebyshev-integral sign polynomial P_5(z) = 2*H_3(z/R) - 1
    # (degree 5, rank <= comb(2+5, 2) = 21 vs 49 on HS_{3,2}) & layer-cake E[1_{b!=0}/||b||_inf] < 3/M:
    p5_coeffs = (F(0), F(15, 7), F(0), F(-40, 21), F(0), F(16, 21))
    check("chebyshev sign poly endpoints",
          (sum(p5_coeffs), sum(((-1) ** i) * c for i, c in enumerate(p5_coeffs))), (F(1), F(-1)))
    vecs_m3 = tuple(product(range(-3, 4), repeat=2))
    r_scale = F(19)
    cheb_sq_err = F(0)
    cheb_pairs = 0
    for a in vecs_m3:
        for b in vecs_m3:
            ip_val = a[0] * b[0] + a[1] * b[1]
            z_arg = (F(ip_val) - F(1, 2)) / r_scale
            p_val = sum(c * (z_arg ** idx) for idx, c in enumerate(p5_coeffs))
            cheb_sq_err += (F(sgn(ip_val - F(1, 2))) - p_val) ** 2
            cheb_pairs += 1
    check("cheb hs32 pair count", cheb_pairs, 49 * 49)
    cheb_mse = cheb_sq_err / cheb_pairs
    recip_inf_m3 = sum(F(1, max(abs(b[0]), abs(b[1]))) for b in vecs_m3 if b != (0, 0)) / len(vecs_m3)
    record(log, "thm61 chebyshev poly and layercake",
           (cheb_mse, recip_inf_m3),
           (F(41098816151800503, 103044830594861407), F(24, 49)))

    # Pure exact-rational bucket quantization on {-7..7}^2 (ZERO float division: round(F(c, 3))):
    grid1d = tuple(range(-7, 8))
    vecs2d = tuple(product(grid1d, repeat=2))

    def quant(v):
        return tuple(3 * round(F(c, 3)) for c in v)

    q_states = len({quant(v) for v in vecs2d})
    check("quantized state compression", q_states, 25)
    hs_mismatches = 0
    hs_pairs = 0
    for a in vecs2d:
        qa = quant(a)
        for b in vecs2d:
            qb = quant(b)
            exact_hs = sgn(a[0] * b[0] + a[1] * b[1] - F(1, 2))
            approx_hs = sgn(qa[0] * qb[0] + qa[1] * qb[1] - F(1, 2))
            if exact_hs != approx_hs:
                hs_mismatches += 1
            hs_pairs += 1
    check("hs2d pair count", hs_pairs, 225 * 225)
    err_hs1 = F(hs_mismatches, hs_pairs)
    record(log, "hs quantization l2 collapse",
           (q_states, err_hs1), (25, F(4904, 50625)))

    # 2. Cao-Qi-Wang arXiv:2612.21418v1 Lemma 4.1 (81-ary carry tree mod 3) & Lemma 3.2 (bisector curve):
    carry_checks = 0
    parity_matches = 0
    for u_sum in range(82):
        quo, rem = divmod(u_sum, 3)
        y_round = quo + int(rem == 1)
        check("carry parity and drift",
              (y_round % 2 == u_sum % 2, abs(3 * y_round - u_sum) <= 2), (True, True))
        parity_matches += 1
        for j_idx in range(1, 13):
            lhs_b = comb(y_round, j_idx) % 3
            rhs_b = (comb(u_sum, 3 * j_idx) + comb(u_sum, 3 * j_idx - 2)
                     + comb(u_sum, 3 * j_idx - 1)) % 3
            check(("cqw eq10", u_sum, j_idx), lhs_b, rhs_b)
            carry_checks += 1
    check("cqw total carry checks", (parity_matches, carry_checks), (82, 82 * 12))

    interval = (0, 1, 2, 3, 4)
    eval_mat = [[comb(v, j) % 3 for j in range(5)] for v in interval]
    inv_eval = f3_inv_mat(eval_mat)
    prod_f3 = [[sum(eval_mat[i][k] * inv_eval[k][j] for k in range(5)) % 3
                for j in range(5)] for i in range(5)]
    check("f3 binomial basis invertible", prod_f3,
          [[int(i == j) for j in range(5)] for i in range(5)])
    target_par = [(1 if v % 2 == 0 else 2) for v in interval]
    c_f3 = [sum(inv_eval[j][i] * target_par[i] for i in range(5)) % 3 for j in range(5)]

    def center_mod3(r_val):
        return r_val - 3 if r_val == 2 else r_val

    check("center_mod3 reps", [center_mod3(r) for r in (0, 1, 2)], [0, 1, -1])
    c_int = [center_mod3(c) for c in c_f3]
    interval_checks = 0
    for v in interval:
        val_mod3 = sum(c_f3[j] * comb(v, j) for j in range(5)) % 3
        check("f3 exact on likely interval", val_mod3, target_par[v])
        interval_checks += 1
    check("f3 likely interval count", interval_checks, 5)
    outlier_real = sum(c_int[j] * comb(9, j) for j in range(5))
    record(log, "cqw f3 vs real outlier blowup",
           (c_int, outlier_real), ([1, 1, 1, 1, 1], 256))

    u_pt = (F(4, 5), F(3, 5))
    v_pt = (F(5, 13), F(12, 13))
    check("unit circle points",
          (u_pt[0] ** 2 + u_pt[1] ** 2, v_pt[0] ** 2 + v_pt[1] ** 2), (F(1), F(1)))
    pq_sum = u_pt[1] ** 2 + v_pt[0] ** 2
    uv_dist2 = (u_pt[0] - v_pt[0]) ** 2 + (u_pt[1] - v_pt[1]) ** 2
    uv_plus2 = (u_pt[0] + v_pt[0]) ** 2 + (u_pt[1] + v_pt[1]) ** 2
    check("circle bisector parallelogram", uv_dist2 + uv_plus2, F(4))
    record(log, "cqw bisector arc gap",
           (pq_sum, uv_dist2), (F(2146, 4225), F(18, 65)))
    return carry_checks, abs(outlier_real), pq_sum


def audit():
    log = {}
    summary = (
        loop1_precolor_stop(log),
        loop2_mod2_shmalo_decoder(log),
        loop3_parity_lift_contraction(log),
        loop4_b1_sensitivity_and_entropy(log),
        loop5_envelopes_and_psd_splitting(log),
        loop6_hs_collapse_and_cqw_carry(log),
    )
    return log, summary


def mutations(good):
    corruptions = {
        "precolor bank affine rank": 7,
        "precolor z0 mass": F(1, 2),
        "precolor far band collisions": 0,
        "precolor tagged outliers": (F(8795, 128), F(8795, 384), 1),
        "precolor trimming slack": F(0),
        "precolor decoupled mass": F(48730, 128),
        "paired digit optimal affine mse": F(1, 8),
        "flat atom squared total": F(6),
        "precolor empirical mse worse": F(3, 16),
        "single residue conditional mse": F(3, 16),
        "coset midpoint tie": 1,
        "coset saturation pair": (-9, 9),
        "two-word carry split": (211, 0, 71),
        "raw affine signed-digit mistakes": (F(0), 0),
        "mod2 signed-digit zero loss": (F(1, 16), 1),
        "mod2 ltf residual table": [
            (F(1, 16), F(1, 16), F(0)),
            (F(1, 16), F(1, 16), F(0)),
            (F(19, 256), F(13, 256), F(1, 256)),
        ],
        "shmalo pivotal antichain": (50, 1),
        "catalan parity lift max deg": (13, 252),
        "v-graded pair-capp exact count": (12, (9, 38, 36, 24, 0, 32)),
        "v-graded degree compression": (132, 132),
        "one-sided coupling bound": (F(2), F(1, 3)),
        "grading fixed hs norm": F(5),
        "grading far vs diagonal": (F(2, 3), F(1, 2)),
        "grading zero block and edge bound": (F(1, 8), 8, F(6136, 525)),
        "central oscillation parity dominance": [
            (F(3), F(-3, 4)),
            (F(45, 8), F(-15, 16)),
            (F(63, 8), F(-63, 64)),
        ],
        "entropy pruning sparsity compression": (128, 502, F(1), F(-9, 32)),
        "maj truncated vs full entropy": [
            (F(3), F(2)),
            (F(37545, 8192), F(37545, 8192)),
            (F(85753275445665, 8796093022208), F(85753275445665, 8796093022208)),
        ],
        "positive envelope breaks eq10": (F(179, 5), F(179, 5), F(7), F(5)),
        "envelope immune margin bound": (F(4), F(3)),
        "oai112 hankel slice norm2": (F(1, 4), 0),
        "oai126 psd splitting ratio": (F(22601), F(5650)),
        "thm53 exact pinching audit": (F(144), F(144), F(144), F(0)),
        "bun-juvekar quadrant homog obstruction": good["bun-juvekar quadrant homog obstruction"] - 1,
        "thm61 chebyshev poly and layercake": (F(1), F(1)),
        "hs quantization l2 collapse": (225, F(1, 2)),
        "cqw f3 vs real outlier blowup": ([1, 1, 1, 1, 1], 1),
        "cqw bisector arc gap": (F(1), F(0)),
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
        "loop1_precolor_stop",
        "loop2_mod2_shmalo",
        "loop3_oai378_lift",
        "loop4_b1_grading_entropy",
        "loop5_envelope_psd_112",
        "loop6_hs_cqw_rigidity",
    )
    for name, vals in zip(labels, stats, strict=True):
        print(name, *vals)
    print("targeted_obligations_verified", negative_controls())
