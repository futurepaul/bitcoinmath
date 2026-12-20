#!/usr/bin/env python3
"""Seam 71N exact probe: #177 coboundary SP, unbounded-L R(CP), N<=9 mixed XOR."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb


def check(cond, name):
    if cond is not True:
        raise RuntimeError(name)


def same(obs, exp, name):
    if obs != exp:
        raise ValueError((name, obs, exp))


def f2_rank(masks):
    basis = []
    for m in masks:
        x = m
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x != 0:
            basis.append(x)
    return len(basis)


def q_rank(rows):
    nc = len(rows[0])
    basis = {}
    for row in rows:
        cur = [Q(v) for v in row]
        for pc in sorted(basis):
            f = cur[pc]
            if f != 0:
                pr = basis[pc]
                for c in range(pc, nc):
                    cur[c] -= f * pr[c]
        nz = -1
        for c, v in enumerate(cur):
            if v != 0:
                nz = c
                break
        if nz >= 0:
            inv = Q(1) / cur[nz]
            basis[nz] = tuple(v * inv for v in cur)
    return len(basis)


def probe_loop1_coboundary_and_conical():
    # Thm 1.1: (d+1)-simplex local-collapse obstruction on Delta_4 (d=2 skeleton)
    edges = list(combinations(range(5), 2))
    tris = list(combinations(range(5), 3))
    tets = list(combinations(range(5), 4))
    e_idx = {e: i for i, e in enumerate(edges)}
    t_idx = {t: i for i, t in enumerate(tris)}

    d1_rows = [
        (1 << e_idx[(a, b)]) | (1 << e_idx[(a, c)]) | (1 << e_idx[(b, c)])
        for a, b, c in tris
    ]
    d2_rows = []
    for tet in tets:
        m = 0
        for face in combinations(tet, 3):
            m |= 1 << t_idx[face]
        d2_rows.append(m)

    for dm in d2_rows:
        comp = 0
        for ti in range(len(tris)):
            if (dm >> ti) & 1:
                comp ^= d1_rows[ti]
        same(comp, 0, "d2_d1_zero")
    rk_d1 = f2_rank(d1_rows)
    rk_d2 = f2_rank(d2_rows)
    same(rk_d1, 6, "rk_d1_delta4")
    same(rk_d2, 4, "rk_d2_delta4")

    # Single-tetrahedron local slack s_sigma(beta, f) >= 0 (conical/PSD rank <= 8)
    even4 = [x for x in range(16) if x.bit_count() % 2 == 0]
    same(len(even4), 8, "even4_count")
    s_mat = []
    for beta in range(16):
        odd_b = beta.bit_count() % 2
        row = []
        for y in even4:
            val = (beta ^ y).bit_count() - odd_b
            check(val >= 0, "local_tet_nonneg")
            row.append(val)
        s_mat.append(row)
    same(q_rank(s_mat), 5, "s_mat_real_rank")

    # Thm 1.2(1): Forced-violation threshold on [6, 3] parity matrix H (gamma = 1/3, offset = 2)
    h_masks = (0b011, 0b110, 0b101, 0b111, 0b001, 0b010)
    code = []
    for x in range(8):
        cw = 0
        for j, hm in enumerate(h_masks):
            if (hm & x).bit_count() % 2 == 1:
                cw |= 1 << j
        code.append(cw)
    unsat_ge2 = [b for b in range(64) if min((b ^ c).bit_count() for c in code) >= 2]
    same(len(unsat_ge2), 8, "unsat_ge2_count")
    m_csp = [[(b ^ c).bit_count() - 2 for c in code] for b in unsat_ge2]
    check(all(v >= 0 for row in m_csp for v in row), "m_csp_nonneg")
    same(q_rank(m_csp), 7, "m_csp_real_rank")
    # Forced-violation rectangle T_S on S={0,1} (|S|=2, rank=2): density 2^(-2-2) = 1/16
    s_beta_all = [b for b in range(64) if (b & 0b11) == 0b11]
    s_x = [x for x in range(8) if (code[x] & 0b11) == 0]
    same(Q(len(s_beta_all) * len(s_x), 64 * 8), Q(1, 16), "forced_viol_density")
    hit_collapse = 0
    for b in unsat_ge2:
        if (b & 0b11) == 0b11:
            for x in s_x:
                same((b ^ code[x]).bit_count() - 2, ((b ^ code[x]) >> 2).bit_count(), "forced_viol_collapse")
                hit_collapse += 1
    same(hit_collapse, 4, "forced_viol_hits")

    # Thm 1.3: Rational Gaussian-entropy eigenvalue-overlap inequality (zero floats!)
    two_pi_e_hi = 2 * Q(355, 113) * Q(27182819, 10000000)
    lhs_ent = (two_pi_e_hi * Q(53, 600)) ** 49 * (two_pi_e_hi * Q(39, 68)) ** 51
    rhs_ent = Q(2 ** 198)
    check(lhs_ent < rhs_ent, "gauss_ent_overlap_strict")
    two_pi_e_lo = 2 * Q(314159, 100000) * Q(271828, 100000)
    lhs_bad = (two_pi_e_lo * (Q(1, 10) + Q(1, 12))) ** 50 * (two_pi_e_lo * (Q(1, 2) + Q(1, 12))) ** 50
    check(lhs_bad > rhs_ent, "gauss_ent_bad_eta_fails")

    # Exact variance-covariance identity on S_1(x,y) = (<x,y> - 1)^2 over {0,1}^4 x {0,1}^4
    pts4 = list(product((0, 1), repeat=4))
    set_a = [x for x in pts4 if sum(x) in (1, 2, 3) and x != (1, 1, 1, 0) and x != (0, 1, 1, 1)]
    set_b = [y for y in pts4 if sum(y) in (1, 2, 3) and y != (1, 0, 1, 1) and y != (1, 1, 0, 1)]
    same((len(set_a), len(set_b)), (12, 12), "dense_rect_sizes")

    def mean_cov(pts_s):
        sz = len(pts_s)
        mu = [Q(sum(p[i] for p in pts_s), sz) for i in range(4)]
        cov = [
            [Q(sum((p[i] - mu[i]) * (p[j] - mu[j]) for p in pts_s), sz) for j in range(4)]
            for i in range(4)
        ]
        return mu, cov

    mu_a, sig_a = mean_cov(set_a)
    mu_b, sig_b = mean_cov(set_b)
    tr_ab = sum(sig_a[i][j] * sig_b[j][i] for i in range(4) for j in range(4))
    quad_a = sum(mu_a[i] * sig_b[i][j] * mu_a[j] for i in range(4) for j in range(4))
    quad_b = sum(mu_b[i] * sig_a[i][j] * mu_b[j] for i in range(4) for j in range(4))
    ips = [sum(x[i] * y[i] for i in range(4)) for x in set_a for y in set_b]
    mean_ip = Q(sum(ips), len(ips))
    var_ip = Q(sum((v - mean_ip) ** 2 for v in ips), len(ips))
    same(var_ip, tr_ab + quad_a + quad_b, "exact_var_cov_identity")
    same(tr_ab, Q(37, 144), "tr_sig_a_sig_b")
    mean_s1 = Q(sum((v - 1) ** 2 for v in ips), len(ips))
    check(mean_s1 >= var_ip, "s1_mean_ge_var")
    check(var_ip >= tr_ab, "var_ge_tr")
    s1_full = [[(sum(x[i] * y[i] for i in range(4)) - 1) ** 2 for y in pts4] for x in pts4]
    same(q_rank(s1_full), 11, "s1_full_real_rank")

    return (rk_d1, rk_d2, len(unsat_ge2), tr_ab, var_ip, mean_s1)


def probe_loop2_stop_tallkern():
    # Prop 2.1: STOP 70X.tallkern -> 70N.rcpcont
    def nu_star(layers, gam, rho):
        num = 4 * (rho ** layers) * (1 - rho)
        den = 2 + (gam - 1) * rho - (rho ** layers) * (rho * gam + 1)
        return num / den

    rho = Q(1, 2)
    gam = Q(3, 2)
    nus = []
    for layers in (2, 4, 8):
        nv = nu_star(layers, gam, rho)
        check(nv > 0, f"nu_pos_{layers}")
        check(nv < 2 * (rho ** layers), f"nu_decay_{layers}")
        check((Q(4) + nv) / (Q(4) - gam * nv) > 1, f"unif_ratio_gt1_{layers}")
        tau_unif = Q(4 * layers, 4)
        same(tau_unif, Q(layers), f"tau_unif_{layers}")
        check(rho * tau_unif >= 1, f"abel_breaks_{layers}")
        nus.append(nv)
    same(nus, [Q(8, 29), Q(8, 137), Q(8, 2297)], "nu_exact_table")
    return tuple(nus)


def probe_loop3_critheadtail_adaptive_benchmarks():
    # Thm 2.2(1): L0-grid antichain middle-rank density N(h, L0)/L0^h
    def mid_rank_density(h, l0):
        poly = [1]
        for _ in range(h):
            nxt = [0] * (len(poly) + l0 - 1)
            for i, c in enumerate(poly):
                for d in range(l0):
                    nxt[i + d] += c
            poly = nxt
        return Q(max(poly), l0 ** h)

    same(mid_rank_density(1, 4), Q(1, 4), "antichain_h1_L4")
    same(mid_rank_density(2, 4), Q(1, 4), "antichain_h2_L4")
    same(mid_rank_density(3, 4), Q(3, 16), "antichain_h3_L4")
    pts3 = list(product(range(4), repeat=3))
    scores = [7 * a + 5 * b + 4 * c for a, b, c in pts3]
    max_band = max(sum(1 for s in scores if abs(s - c0) <= 1) for c0 in range(min(scores), max(scores) + 1))
    same(Q(max_band, 64), Q(7, 64), "exact_grid_band_hit")
    check(Q(max_band, 64) <= mid_rank_density(3, 4), "grid_band_le_midrank")

    # Thm 2.2(2): Critical-index split t_*(b, tau) on base-3 vs mixed regular tail
    b_base3 = [3 ** (7 - i) for i in range(8)]
    tau_sq = Q(1, 16)

    def crit_index(vec):
        s2 = sum(w * w for w in vec)
        for i, w in enumerate(vec):
            if Q(w * w, s2) <= tau_sq:
                return i + 1
            s2 -= w * w
        return len(vec) + 1

    same(crit_index(b_base3), 9, "base3_crit_index_all_head")
    tail_sum_b3 = sum(b_base3[4:])
    same(tail_sum_b3, 40, "base3_tail_sum")
    check(2 * tail_sum_b3 < b_base3[3], "base3_tail_absorbed")
    same(crit_index([100, 30] + [1] * 18), 3, "mixed_crit_index_3")

    # l2-normalized minor det^2: transverse base-3 vs collinear-head guardrail
    n1_sq = sum(v * v for v in (27, 9, 3, 1))
    n2_sq = sum(v * v for v in (0, 27, 9, 3))
    det_trans_sq = Q((27 * 27) ** 2, n1_sq * n2_sq)
    same(det_trans_sq, Q(59049, 74620), "base3_transverse_det_sq")
    check(det_trans_sq > Q(3, 4), "base3_transverse_well_cond")
    n2_bad_sq = sum(v * v for v in (27, 9, 3, 2))
    det_bad_sq = Q(27 * 27, n1_sq * n2_bad_sq)
    same(det_bad_sq, Q(729, 674860), "collinear_head_det_collapse")
    check(det_bad_sq < Q(1, 900), "collinear_head_ill_cond")

    # Thm 2.3(2): 2-step continuous-coarse leak counterexample (L0=16, T_2=4, T_1=16)
    l0_ad = 16
    p_transcript = Q(sum(1 for w1 in range(l0_ad) if w1 < 4 and w1 == 1), l0_ad)
    p_unpaid_leak = Q(sum(1 for w1 in range(l0_ad) if w1 < 4), l0_ad)
    same((p_transcript, p_unpaid_leak, p_unpaid_leak / p_transcript), (Q(1, 16), Q(1, 4), Q(4)), "adaptive_leak_4x")

    # Prop 2.4: #380 Lem 4.2 clock elimination & Werby IP_2 / IP_3 exact witnesses
    for a, c, s, u, w in ((3, 2, 2, 1, 1), (4, 2, 2, 1, 1), (3, 3, 2, 1, 1)):
        ua, uc, vr = a - 3 * u, c - 2 * w, u + w - s
        comb_val = 2 * a + 3 * c - 6 * s
        same(comb_val, 2 * ua + 3 * uc + 6 * vr, "oai380_clock_identity")
        if a == 3 and c == 2:
            same((ua, uc, vr, comb_val), (0, 0, 0, 0), "oai380_tight_iff")
        else:
            check(comb_val > 0, "oai380_strict_pos")

    for x1, x2, y1, y2 in product((0, 1), repeat=4):
        ip2 = (x1 * y1) ^ (x2 * y2)
        if x1 + x2 + y1 + y2 == 4:
            pred = 0
        elif x1 + y1 == 2 or x2 + y2 == 2:
            pred = 1
        else:
            pred = 0
        same(pred, ip2, "werby_ip2_3query_dl")
    hit_ip3 = [
        (x[0] * y[0]) ^ (x[1] * y[1]) ^ (x[2] * y[2])
        for x in product((0, 1), repeat=3)
        for y in product((0, 1), repeat=3)
        if 2 * (x[0] + y[0]) + (x[1] + y[1]) + (x[2] + y[2]) == 5
    ]
    same(len(hit_ip3), 12, "werby_ip3_hyp_hits")
    check(all(v == 1 for v in hit_ip3), "werby_ip3_hyp_mono")

    return (max_band, tail_sum_b3, det_trans_sq, det_bad_sq, p_unpaid_leak / p_transcript, len(hit_ip3))


def probe_loop4_mixed_xor_pass1():
    # Thm 3.1: Zero-search algebraic eliminations for ALL N' <= 9 mixed (<=4)-XOR
    check(comb(4, 2) < 7, "c952_ge5")
    check(2 * 3 < 8, "n8_62_odd_cols")
    check(6 * 7 < 2 * comb(8, 2), "n8_72_double_miss")
    check(10 * 7 < 2 * comb(9, 2), "n9_dual_singleton_72")

    # N'=9 (8,2) Hadamard-Parseval check
    sols_40 = [(a, b) for a in range(2, 9, 4) for b in range(a, 9, 4) if a * a + b * b == 40]
    same(sols_40, [(2, 6)], "hadamard_parseval_40")
    lin5 = [sum(((bin(a & x).count("1") % 2) << x) for x in range(8)) for a in range(1, 6)]
    g_cols = [[1] * 8] + [[1 if (m >> r) & 1 else -1 for r in range(8)] for m in lin5]
    q_mat = [
        [(8 if i == j else 0) - sum(g_cols[c][i] * g_cols[c][j] for c in range(6)) for j in range(8)]
        for i in range(8)
    ]
    same(q_rank(q_mat), 2, "hadamard_comp_rank2")
    check(all(q_mat[i][i] == 2 for i in range(8)), "hadamard_comp_diag2")

    # N'=9 (6,2): Bucket pair-miss conservation over all Venn partitions
    n_f24 = 0
    n_deg30 = 0
    surv_buckets = []
    for a0 in range(10):
        for a1 in range(10 - a0):
            for a2 in range(a1 + 1):
                a3 = 9 - a0 - a1 - a2
                if a3 < 0 or a3 > a2 or a2 == 0 or (a0 == 0 and a3 == 0):
                    continue
                a = (a0, a1, a2, a3)
                f_cnt = comb(a0, 2) + a0 * (9 - a0) + comb(a1, 2) + comb(a2, 2) + comb(a3, 2)
                if f_cnt > 24:
                    continue
                n_f24 += 1
                deg_lb = a0 * 4 + sum(ai * ((7 + a0 + ai + 3) // 4) for ai in (a1, a2, a3))
                if deg_lb > 30:
                    continue
                n_deg30 += 1
                types4 = [
                    (r0, r1, r2, 4 - r0 - r1 - r2)
                    for r0 in range(min(4, a0) + 1)
                    for r1 in range(min(4 - r0, a1) + 1)
                    for r2 in range(min(4 - r0 - r1, a2) + 1)
                    if 0 <= 4 - r0 - r1 - r2 <= a3 and (r1 % 2 == r2 % 2 == (4 - r0 - r1 - r2) % 2)
                ]
                ok_ms = 0
                for ms in combinations_with_replacement(types4, 6):
                    ok = True
                    for t in set(ms):
                        mx = 1
                        nonfull = []
                        for i in range(4):
                            mx *= comb(a[i], t[i])
                            if 0 < t[i] < a[i]:
                                nonfull.append(i)
                        if ms.count(t) > mx:
                            ok = False
                            break
                        if len(nonfull) == 1 and (t[nonfull[0]] == 1 or t[nonfull[0]] == a[nonfull[0]] - 1):
                            if ms.count(t) > 1:
                                ok = False
                                break
                    if not ok or sum(a0 - t[0] for t in ms) < 4 * a0:
                        continue
                    for i in range(4):
                        if sum(comb(a[i] - t[i], 2) for t in ms) < 2 * comb(a[i], 2):
                            ok = False
                            break
                        for j in range(i + 1, 4):
                            req = (2 if i == 0 else 1) * a[i] * a[j]
                            if sum((a[i] - t[i]) * (a[j] - t[j]) for t in ms) < req:
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        ok_ms += 1
                if ok_ms > 0:
                    surv_buckets.append((a, ok_ms))
    same(n_f24, 20, "n9_62_f24_count")
    same(n_deg30, 12, "n9_62_deg30_count")
    same(surv_buckets, [((0, 3, 3, 3), 1), ((0, 5, 2, 2), 1), ((1, 4, 2, 2), 1)], "n9_62_surviving_3")

    # Prop 3.2(1): Exact N'=10 sharp mixed-arity (6,2) Pass-1 stall witness + Pass-2 closure
    def bits(s):
        v = 0
        for i in s:
            v |= 1 << i
        return v

    h4_10 = [bits(r) for r in ((0, 3, 6, 7), (1, 5, 6, 8), (0, 1, 4, 5), (1, 2, 4, 7), (2, 4, 8, 9), (0, 2, 5, 9))]
    l3_10 = [bits((0, 1, 2)), bits((3, 4, 5))]
    all_10 = h4_10 + l3_10
    xor_10 = 0
    for r in all_10:
        xor_10 ^= r
    same(xor_10, 0, "n10_mixed_sum0")
    same(f2_rank(all_10), 7, "n10_mixed_minimal")
    p1_kills = 0
    p2_closes = 0
    for u, v in combinations(range(10), 2):
        uv = (1 << u) | (1 << v)
        vis1 = [r for r in all_10 if (r & ~uv).bit_count() <= 3]
        proj1 = [r & ~uv for r in vis1]
        if len(vis1) == 8 or f2_rank(proj1) < len(vis1):
            p1_kills += 1
        pinned = uv
        closed = False
        for _ in range(4):
            vis = [r for r in all_10 if (r & ~pinned).bit_count() <= 3]
            proj = [r & ~pinned for r in vis]
            if len(vis) == 8 or f2_rank(proj) < len(vis):
                closed = True
                break
            nxt = pinned
            for w in range(10):
                if not ((pinned >> w) & 1) and f2_rank(proj + [1 << w]) == f2_rank(proj):
                    nxt |= 1 << w
            pinned = nxt
        if closed:
            p2_closes += 1
    same(p1_kills, 0, "n10_mixed_pass1_stall_45_of_45")
    same(p2_closes, 29, "n10_mixed_multipass_closes_29")

    # Prop 3.2(2): N'=13 (5,2) graphic mixed-arity witness (stalls Pass 1 on all 78/78 pairs)
    e13 = [e for e in combinations(range(5), 2) if e not in ((0, 1), (2, 3))] + [(0, 5), (1, 5), (2, 6), (3, 6), (5, 6)]
    all_13 = [bits([i for i, e in enumerate(e13) if v in e]) for v in range(7)]
    same(f2_rank(all_13), 6, "n13_mixed_minimal")
    p1_13 = 0
    for u, v in combinations(range(13), 2):
        uv = (1 << u) | (1 << v)
        vis = [r for r in all_13 if (r & ~uv).bit_count() <= 3]
        if len(vis) == 7 or f2_rank([r & ~uv for r in vis]) < len(vis):
            p1_13 += 1
    same(p1_13, 0, "n13_mixed_pass1_stall_78_of_78")

    return (len(surv_buckets), p1_kills, p2_closes, p1_13)


def negative_controls(w):
    ch = (
        ("bad_rk1", "rk_d1", 5), ("bad_rk2", "rk_d2", 5), ("bad_u2", "unsat2", 9),
        ("bad_tr", "tr_ab", Q(1, 4)), ("bad_var", "var_ip", Q(1, 2)), ("bad_s1", "mean_s1", Q(1, 2)),
        ("bad_nu2", "nu_l2", Q(8, 25)), ("bad_nu4", "nu_l4", Q(1, 16)), ("bad_nu8", "nu_l8", Q(1, 256)),
        ("bad_mb", "max_band", 9), ("bad_tb3", "tail_b3", 41), ("bad_dt", "det_tr", Q(3, 4)),
        ("bad_db", "det_bad", Q(1, 900)), ("bad_lk", "leak_rat", Q(1)), ("bad_ip3", "ip3_hits", 10),
        ("bad_sv", "surv_62", 4), ("bad_p10", "p1_n10", 1), ("bad_p20", "p2_n10", 0), ("bad_p13", "p1_n13", 1),
    )
    return {n: (k, {**w, k: v}) for n, k, v in ch}


def data_checks():
    l1 = probe_loop1_coboundary_and_conical()
    l2 = probe_loop2_stop_tallkern()
    l3 = probe_loop3_critheadtail_adaptive_benchmarks()
    l4 = probe_loop4_mixed_xor_pass1()
    w = dict(
        rk_d1=l1[0], rk_d2=l1[1], unsat2=l1[2], tr_ab=l1[3], var_ip=l1[4], mean_s1=l1[5],
        nu_l2=l2[0], nu_l4=l2[1], nu_l8=l2[2],
        max_band=l3[0], tail_b3=l3[1], det_tr=l3[2], det_bad=l3[3], leak_rat=l3[4], ip3_hits=l3[5],
        surv_62=l4[0], p1_n10=l4[1], p2_n10=l4[2], p1_n13=l4[3],
    )
    exp = dict(
        rk_d1=6, rk_d2=4, unsat2=8, tr_ab=Q(37, 144), var_ip=Q(4, 9), mean_s1=Q(17, 36),
        nu_l2=Q(8, 29), nu_l4=Q(8, 137), nu_l8=Q(8, 2297),
        max_band=7, tail_b3=40, det_tr=Q(59049, 74620), det_bad=Q(729, 674860), leak_rat=Q(4), ip3_hits=12,
        surv_62=3, p1_n10=0, p2_n10=29, p1_n13=0,
    )
    rules = {k: (lambda d, kk=k, vv=v: d[kk] == vv) for k, v in exp.items()}
    return w, rules, negative_controls(w)


def main():
    good, rules, dmg = data_checks()
    same(len(dmg), 19, "dmg_count")
    for name, rule in rules.items():
        check(rule(good), name)
    for name, (key, obj) in dmg.items():
        same(next((k for k, t in rules.items() if not t(obj)), None), key, name)
    print(f"L1:{(good['rk_d1'], good['rk_d2'], good['unsat2'], good['tr_ab'], good['var_ip'], good['mean_s1'])}")
    print(f"L2:{(good['nu_l2'], good['nu_l4'], good['nu_l8'])}")
    print(f"L3:{(good['max_band'], good['tail_b3'], good['det_tr'], good['det_bad'], good['leak_rat'], good['ip3_hits'])}")
    print(f"L4:{(good['surv_62'], good['p1_n10'], good['p2_n10'], good['p1_n13'])} targeted:{len(dmg)}")


if __name__ == "__main__":
    main()
