#!/usr/bin/env python3
"""Seam 72N v2 exact probe: subrectangle PSD SP, Lyapunov R(CP) barrier, N=10 Pass-2 XOR."""
from fractions import Fraction as Q
from itertools import combinations, permutations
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
        nz = next((c for c, v in enumerate(cur) if v != 0), -1)
        if nz >= 0:
            inv = Q(1) / cur[nz]
            basis[nz] = tuple(v * inv for v in cur)
    return len(basis)


def solve2(a, b):
    det = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    check(det != 0, "solve2_sing")
    return ((b[0] * a[1][1] - a[0][1] * b[1]) / det, (a[0][0] * b[1] - b[0] * a[1][0]) / det)


def probe_loop1():
    # Thm 1.1(1): Linear-real-rank Hamming-slack M_{C,gamma} on [6,2,4] code
    code6 = (0b000000, 0b001111, 0b110011, 0b111100)
    same(min(c.bit_count() for c in code6[1:]), 4, "code6_dmin_4")
    far6 = tuple(x for x in range(64) if min((x ^ c).bit_count() for c in code6) >= 2)
    same(len(far6), 36, "far6_size")
    m_mat = []
    for x in far6:
        xb = tuple((x >> i) & 1 for i in range(6))
        ax = tuple(1 - 2 * b for b in xb) + (sum(xb) - 1,)
        row = []
        for y in code6:
            by = tuple((y >> i) & 1 for i in range(6)) + (1,)
            val = (x ^ y).bit_count() - 1
            same(val, sum(a * b for a, b in zip(ax, by, strict=True)), "hamming_ip")
            check(val >= 1, "strict_pos_slack")
            row.append(val)
        m_mat.append(row)
    rk_mc = q_rank(m_mat)
    same(rk_mc, 4, "mc_real_rank")

    # Thm 1.1(2): Whitening, Markov B', Auerbach basis, self-adjoint P_V on S^2
    def fip(u, v):
        return u[0] * v[0] + u[1] * v[1] + 2 * u[2] * v[2]

    def is_psd2(s):
        return s[0] >= 0 and s[1] >= 0 and s[0] * s[1] - s[2] * s[2] >= 0

    vs2 = ((Q(3, 2), Q(1, 2), Q(1, 2)), (Q(1, 2), Q(3, 2), Q(-1, 2)), (Q(1), Q(1), Q(0)))
    for v in vs2:
        check(is_psd2(v), "v_psd")
    same(tuple(sum(v[k] for v in vs2) / Q(3) for k in range(3)), (Q(1), Q(1), Q(0)), "vs2_whiten")
    same(sum(1 for v in vs2 if v[0] + v[1] <= Q(4)), 3, "markov_bp")

    e1, e2 = (Q(1), Q(1), Q(0)), (Q(1), Q(-1), Q(1))
    same(fip(e1, e2), Q(0), "e1_e2_ortho")

    def proj_v(u):
        c1, c2 = fip(u, e1) / fip(e1, e1), fip(u, e2) / fip(e2, e2)
        return tuple(c1 * e1[k] + c2 * e2[k] for k in range(3))

    for v in vs2:
        same(proj_v(v), v, "v_in_subspace")

    us = ((Q(5, 2), Q(1, 2), Q(1)), (Q(1), Q(3), Q(1)), (Q(3, 2), Q(3, 2), Q(-1, 2)), (Q(5, 4), Q(7, 4), Q(1, 4)))
    for u in us:
        check(is_psd2(u), "u_psd")
        same(proj_v(proj_v(u)), proj_v(u), "pv_idemp")
        same(u[0] + u[1], sum(fip(u, v) for v in vs2) / Q(3), "tr_u_eq_mean")
        for v in vs2:
            same(fip(proj_v(u), v), fip(u, v), "pv_selfadj")

    coords = tuple((fip(u, e1), fip(u, e2)) for u in us)
    best_det, best_pair = Q(0), (0, 1)
    for i, j in combinations(range(4), 2):
        d = abs(coords[i][0] * coords[j][1] - coords[i][1] * coords[j][0])
        if d > best_det:
            best_det, best_pair = d, (i, j)
    same(best_det, Q(16), "max_vol_det")
    bi, bj = best_pair
    for idx in range(4):
        al = solve2(((coords[bi][0], coords[bj][0]), (coords[bi][1], coords[bj][1])), coords[idx])
        check(abs(al[0]) <= Q(1), "auerbach_a0")
        check(abs(al[1]) <= Q(1), "auerbach_a1")
        same(tuple(al[0] * proj_v(us[bi])[k] + al[1] * proj_v(us[bj])[k] for k in range(3)), proj_v(us[idx]), "proj_u_recon")

    # Thm 1.1(2): Exact rational constants & h = 374/1500
    s_ln2 = sum(Q(2, (2 * k + 1) * (3 ** (2 * k + 1))) for k in range(7))
    ln2_hi = s_ln2 + Q(2, 15 * (3 ** 15)) * Q(9, 8)
    check(Q(693147, 1000000) < s_ln2, "ln2_lo")
    check(ln2_hi < Q(693148, 1000000), "ln2_hi")
    check(10 ** 10 < 32 * (9 ** 9), "h2_01_lt_half")
    gamma, rate, delta = Q(1, 10), Q(1, 4), Q(1, 1500)
    h_exp = rate - delta
    same(h_exp, Q(374, 1500), "h_exp_exact")
    check((ln2_hi / Q(2)) * delta < (gamma / Q(4)) ** 2, "marton_headroom")
    c1_lo = Q(1) / (Q(800) * ln2_hi)
    check(c1_lo > Q(1, 560), "c1_gt_1_560")
    check(c1_lo - delta > Q(1, 900), "c1_minus_delta")
    net_gap = h_exp - Q(4, 17)
    same(net_gap, Q(179, 12750), "net_exponent_gap")
    check(net_gap > Q(1, 72), "net_gap_pos")

    eps = Q(1, 4)
    pinsk_4 = sum(((2 * eps) ** (2 * k)) / Q(2 * k * (2 * k - 1)) for k in range(1, 5))
    same(pinsk_4, Q(1, 8) + Q(1, 192) + Q(1, 1920) + Q(1, 14336), "pinsker_taylor")
    check(pinsk_4 > 2 * eps * eps, "pinsker_strict")

    # Prop 1.2(1): O(1)-shift collapse (n=6) + 2^k*C(n,k) mismatch cover (k=2)
    even6 = tuple(y for y in range(64) if y.bit_count() % 2 == 0)
    odd6 = tuple(x for x in range(64) if x.bit_count() % 2 == 1)
    rx, ry = tuple(x for x in odd6 if (x & 1) == 0), tuple(y for y in even6 if (y & 1) == 1)
    dens_col = Q(len(rx) * len(ry), len(odd6) * len(even6))
    same(dens_col, Q(1, 4), "o1_shift_dens")
    for x in rx:
        for y in ry:
            same((x ^ y).bit_count() - 1, ((x ^ y) >> 1).bit_count(), "o1_shift_collapse")

    best_cov = 0
    for s0, s1 in combinations(range(6), 2):
        smask = (1 << s0) + (1 << s1)
        for sig in range(4):
            pat = ((sig & 1) << s0) + (((sig >> 1) & 1) << s1)
            ax_s = tuple(x for x in far6 if (x & smask) == pat)
            by_s = tuple(y for y in code6 if (y & smask) == (smask ^ pat))
            area = len(ax_s) * len(by_s)
            if area > best_cov:
                best_cov = area
            for x in ax_s:
                for y in by_s:
                    same((x ^ y).bit_count() - 2, ((x ^ y) & ~smask).bit_count(), "k2_cover_collapse")
    same(4 * comb(6, 2), 60, "mismatch_cover_cnt")
    check(Q(best_cov, len(far6) * len(code6)) >= Q(1, 60), "mismatch_pigeonhole")
    same(best_cov, 12, "mismatch_best_area")
    return (len(far6), rk_mc, best_det, net_gap, dens_col, best_cov)


def nu_lyap(layers, rho):
    return (Q(4) * (rho ** layers)) / (
        (rho * rho + 2 * rho + 2) * ((1 + rho) ** (layers - 1)) - (rho ** layers) * (1 + rho)
    )


def min_first_tier(layers, rho, nu):
    lam = (1 + Q(2) / rho) * nu
    for _ in range(layers - 1):
        lam = (1 + Q(1) / rho) * (lam + nu)
    return lam


def opt_lyap_lams(layers, rho, nu):
    lams = [Q(0)] * layers
    lams[layers - 1] = (1 + Q(2) / rho) * nu
    for i in range(layers - 2, -1, -1):
        lams[i] = (1 + Q(1) / rho) * (lams[i + 1] + nu)
    check(lams[0] <= Q(4), "opt_lams_le4")
    lams[0] = Q(4)
    return tuple(lams)


def cert_lyap(layers, rho, a_p, lams, cross=False):
    s = (a_p + 3) // 2 + 1
    nu = Q(1, s)
    check(nu <= nu_lyap(layers, rho), "lyap_nu_le")
    same(lams[0], Q(4), "lyap_lam1")
    for i in range(layers - 1):
        w_i = lams[i] - lams[i + 1] - nu
        check(w_i > Q(0), "lyap_wi_pos")
        check((lams[i + 1] + nu) / w_i <= rho, "lyap_ratio")
    w_last = lams[-1] - nu
    check(w_last > Q(0), "lyap_wlast_pos")
    check((2 * nu) / w_last <= rho, "lyap_end")
    margin = Q(a_p - 3) - (Q(4) + nu + rho * (Q(a_p) + Q(1, 8)))
    check(margin > Q(0), "lyap_pre_margin")
    if cross:
        check(margin > lams[1] + nu, "lyap_cross_margin")
    return s, margin


def cert_pred_infeas(layers, a_prev, b_cut, cross):
    nu = Q(1, (a_prev + 3) // 2 + 1)
    check(min_first_tier(layers, b_cut, nu) > Q(4), "pred_lam1_gt4")
    mb = Q(a_prev - 3) - (Q(4) + nu + b_cut * (Q(a_prev) + Q(1, 8)))
    if not cross:
        check(mb < Q(0), "pred_pre_neg")
    else:
        l2b = min_first_tier(layers - 1, b_cut, nu)
        check(mb - l2b - nu < Q(0), "pred_cross_neg")
        check((layers - 1) * l2b / b_cut < Q(a_prev) + Q(1, 8), "pred_cross_dec")


def probe_loop2():
    # Prop 2.1: STOP 71S.peelcut -> 72N.rcpcont cutoff at J_* = 7
    same((35 // (4 * (7 + 2)), 36 // (4 * (7 + 2))), (0, 1), "peel_a0_thresh")

    # Thm 2.2(1): Exact minimum Telescoping Lyapunov tables at L=2..5 (pre & cross)
    l2p = opt_lyap_lams(2, Q(1, 3), Q(1, 8))
    same(l2p, (Q(4), Q(7, 8)), "l2p_tight")
    s2p, m2p = cert_lyap(2, Q(1, 3), 11, l2p, False)
    s2c, m2c = cert_lyap(2, Q(1, 3), 13, (Q(4), Q(7, 8)), True)
    same((s2p, m2p, s2c, m2c), (8, Q(1, 6), 9, Q(109, 72)), "lyap_l2")

    s3p, m3p = cert_lyap(3, Q(15, 26), 17, opt_lyap_lams(3, Q(15, 26), Q(1, 11)), False)
    s3c, _ = cert_lyap(3, Q(17, 31), 19, opt_lyap_lams(3, Q(17, 31), Q(1, 12)), True)
    same((s3p, m3p, s3c), (11, Q(67, 2288), 12), "lyap_l3")

    l4p = opt_lyap_lams(4, Q(3, 4), Q(1, 17))
    s4p, m4p = cert_lyap(4, Q(3, 4), 29, l4p, False)
    s4c, _ = cert_lyap(4, Q(5, 7), 33, opt_lyap_lams(4, Q(5, 7), Q(1, 19)), True)
    same((s4p, m4p, s4c), (17, Q(53, 544), 19), "lyap_l4")

    s5p, m5p = cert_lyap(5, Q(49, 57), 51, opt_lyap_lams(5, Q(49, 57), Q(1, 28)), False)
    s5c, _ = cert_lyap(5, Q(36, 43), 55, opt_lyap_lams(5, Q(36, 43), Q(1, 30)), True)
    same((s5p, m5p, s5c), (28, Q(47, 3192), 30), "lyap_l5_min")

    for layers, ap, bp, ac, bc in (
        (2, 10, Q(9, 25), 12, Q(33, 100)),
        (3, 16, Q(3, 5), 18, Q(57, 100)),
        (4, 28, Q(19, 25), 32, Q(29, 40)),
        (5, 50, Q(87, 100), 54, Q(21, 25)),
    ):
        cert_pred_infeas(layers, ap, bp, False)
        cert_pred_infeas(layers, ac, bc, True)

    # P1.3 sign witness: w_1 = -1/4 < 0 allows ratios <= 1/2 at nu = 1/2 > 2/9
    w1_neg = Q(4) - Q(15, 4) - Q(1, 2)
    same(w1_neg, Q(-1, 4), "p13_neg_w1")
    check((Q(15, 4) + Q(1, 2)) / w1_neg <= Q(1, 2), "p13_neg_ratio")

    # Telescoping Abel identity on multi-repeat Q^3 chain
    chain = (((1, 0, 0), 4), ((0, 1, 0), 4), ((0, 0, 1), 4), ((1, 0, 0), 3), ((0, 0, 1), 3), ((1, 0, 0), 2), ((0, 1, 0), 2), ((1, 0, 0), 1))
    nu4 = Q(1, 17)
    w4 = tuple(l4p[i] - (l4p[i + 1] if i < 3 else Q(0)) - nu4 for i in range(4))
    phi_val = sum(w4[lev - 1] for _, lev in chain)
    same((l4p[0] + l4p[1] + l4p[2] - len(chain) * nu4) - phi_val, l4p[2] - l4p[3], "telescoping_slack")

    # Thm 2.2(2): Exact staircase identity nu_stair == nu_lyap <= 2*q^(-L) < 2^{-(L-1)} (L>=2)
    for layers in (2, 3, 4, 5, 8):
        for rho in (Q(1, 3), Q(1, 2), Q(3, 4), Q(19, 20)):
            q = 1 + Q(1) / rho
            nu_st = Q(4) / (2 * (q ** layers) + sum(q ** i for i in range(1, layers - 1)))
            same(nu_st, nu_lyap(layers, rho), "stair_eq_lyap")
            check(nu_st <= Q(2) / (q ** layers), "stair_le_2qL")
            check(Q(2) / (q ** layers) < Q(1, 1 << (layers - 1)), "2qL_lt_2mL")
    nl4 = nu_lyap(4, Q(1, 2))
    same(nl4, Q(2, 87), "nu_lyap_l4_half")
    check(Q(1) <= nu_lyap(1, Q(3, 4)), "l1_nu1_feasible")

    # Step-by-step affine-prefix staircase keeping exact M_j = lam_j - (L-j+1)*nu
    r_st = 5
    c_st = tuple(l4p[i + 1] + nu4 for i in range(3)) + (2 * nu4,)
    m_vals = tuple(l4p[j] - (4 - j) * nu4 for j in range(4))
    for j in range(3):
        check(m_vals[j] > m_vals[j + 1], "stair_mj_dec")
    for j in range(4):
        max_pref, counts = Q(0), [0, 0, 0, 0]
        for t in range(3, j - 1, -1):
            for step in range(1, r_st + 1):
                counts[t] = step
                d_prev, l_cur = 0, Q(0)
                for idx in range(4):
                    d_cur = max(d_prev, counts[idx])
                    l_cur += (d_cur - d_prev) * l4p[idx]
                    d_prev = d_cur
                nv = l_cur - sum(counts) * nu4
                if nv > max_pref:
                    max_pref = nv
        same(max_pref, r_st * m_vals[j], f"stair_pref_{j}")
        check(r_st * sum(c_st[j:]) <= Q(3, 4) * r_st * m_vals[j], f"stair_cost_{j}")

    same(Q(2) * Q(1, 4) / (Q(4) - Q(1, 4)), Q(2, 15), "amgm_l1_eq")
    check(Q(2) * (Q(3, 16) ** 4) < nu_lyap(4, Q(3, 4)), "max_pot_amgm_worse")
    return (s2p, s2c, s3p, s4p, s5p, m5p, nl4)


def close_pair(rows, n, uv):
    m = len(rows)
    pin = uv
    exp1 = 0
    for step in range(1, n):
        vis = [r for r in rows if (r & ~pin).bit_count() <= 3]
        if len(vis) == m or f2_rank([r & ~uv for r in vis]) < len(vis):
            return step, exp1, len(vis)
        pp = [r & ~pin for r in vis]
        rk = f2_rank(pp)
        nxt = pin
        for w in range(n):
            if not ((pin >> w) & 1) and f2_rank(pp + [1 << w]) == rk:
                nxt |= 1 << w
        if step == 1:
            exp1 = (nxt ^ uv).bit_count()
        if nxt == pin:
            return 0, exp1, len(vis)
        pin = nxt
    return 0, exp1, len([r for r in rows if (r & ~pin).bit_count() <= 3])


def eval_true_passes(rows, n):
    p1 = p2 = pinf = exp1 = 0
    for u, v in combinations(range(n), 2):
        st, e1, _ = close_pair(rows, n, (1 << u) + (1 << v))
        exp1 += e1
        if st > 0:
            if st == 1:
                p1 += 1
            if st <= 2:
                p2 += 1
            pinf += 1
    return p1, p2, pinf, exp1


def bits(seq):
    v = 0
    for i in seq:
        v |= 1 << i
    return v


def probe_loop3():
    # Thm 3.1(1): Audit fix of 71N Prop 3.2 (true ~uv vs tautological ~pinned)
    w71_10 = tuple(bits(r) for r in ((0, 3, 6, 7), (1, 5, 6, 8), (0, 1, 4, 5), (1, 2, 4, 7), (2, 4, 8, 9), (0, 2, 5, 9), (0, 1, 2), (3, 4, 5)))
    ev71_10 = eval_true_passes(w71_10, 10)
    same(ev71_10[:3], (0, 21, 24), "audit_71n_n10")

    e13 = [e for e in combinations(range(5), 2) if e not in ((0, 1), (2, 3))] + [(0, 5), (1, 5), (2, 6), (3, 6), (5, 6)]
    w71_13 = tuple(bits(i for i, e in enumerate(e13) if v in e) for v in range(7))
    same(eval_true_passes(w71_13, 13)[:3], (0, 0, 0), "audit_71n_n13")

    # Thm 3.1(2): Zero-search eliminations on N'=10
    k13_m = (bits((0, 1, 2, 3)), bits((6, 7, 8, 9)), bits((4, 5, 8, 9)), bits((4, 5, 6, 7)))
    same(k13_m[1] ^ k13_m[2] ^ k13_m[3], 0, "m4_k13_dep")
    p4_m = (bits((0, 1, 2, 3)), bits((0, 1, 4, 5)), bits((4, 5, 6, 7)), bits((6, 7, 8, 9)))
    uncov = [(u, v) for u, v in combinations(range(10), 2) if all(((1 << u) + (1 << v)) & r for r in p4_m)]
    same(uncov, [(0, 6), (0, 7), (1, 6), (1, 7)], "m4_p4_uncov")
    check(Q(18, 5).denominator != 1, "bibd_64_nonint")
    check(15 * 5 < 90, "m56_cap_fail")

    # Thm 3.1(3): Complete (10,5) classification (158 = 10 disconn + 148 conn)
    e5 = tuple(combinations(range(5), 2))
    e5_idx = {e: i for i, e in enumerate(e5)}
    graphs = []

    def bt(idx, degs, mults):
        if idx == 10:
            if all(d == 4 for d in degs):
                graphs.append(tuple(mults))
            return
        u, v = e5[idx]
        for k in range(min(4 - degs[u], 4 - degs[v]) + 1):
            degs[u] += k; degs[v] += k; mults.append(k)
            bt(idx + 1, degs, mults)
            mults.pop(); degs[u] -= k; degs[v] -= k

    bt(0, [0, 0, 0, 0, 0], [])
    same(len(graphs), 158, "n10_m5_total")
    perms5 = tuple(permutations(range(5)))
    iso = {}
    for g in graphs:
        c = min(tuple(g[e5_idx[(min(p[u], p[v]), max(p[u], p[v]))]] for u, v in e5) for p in perms5)
        iso[c] = iso.get(c, 0) + 1
    same(len(iso), 7, "n10_m5_orbits")

    disconn = conn = stall_iso = stall_lab = simple = 0
    for c, cnt in sorted(iso.items()):
        edges = tuple(e5[ei] for ei, k in enumerate(c) for _ in range(k))
        rows = tuple(bits(i for i, e in enumerate(edges) if v in e) for v in range(5))
        if f2_rank(rows) < 4:
            disconn += cnt
            continue
        conn += cnt
        mincut = min(sum(c[ei] for ei, (u, v) in enumerate(e5) if ((s >> u) & 1) != ((s >> v) & 1)) for s in range(1, 31))
        ev = eval_true_passes(rows, 10)
        if mincut == 4:
            same(ev, (0, 0, 0, 0), "m5_mincut4_stall")
            stall_iso += 1
            stall_lab += cnt
            if max(c) == 1:
                simple += cnt
            if c.count(2) == 3:
                dd, sd = [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]
                for ei, k in enumerate(c):
                    u, v = e5[ei]
                    if k == 2:
                        dd[u] += 1
                        dd[v] += 1
                    elif k == 1:
                        sd[u] += 1
                        sd[v] += 1
                same(sorted(dd), [1, 1, 1, 1, 2], "p3_k2_dbl")
                same(sorted(sd), [0, 2, 2, 2, 2], "p3_k2_c4")
        else:
            same(mincut, 2, "m5_mincut2")
            check(ev[0] >= 1, "m5_mincut2_kills")
    same((disconn, conn, stall_iso, stall_lab, simple), (10, 148, 4, 73, 1), "m5_class")

    # Thm 3.1(4): W_6, W_7, mixed W_{6,2} stalls + 15-exterior shield & 45-seed breakdown
    w6 = tuple(bits(r) for r in ((0, 5, 6, 8), (1, 4, 5, 7), (2, 3, 8, 9), (0, 3, 6, 7), (0, 4, 6, 9), (0, 1, 2, 6)))
    w7 = tuple(bits(r) for r in ((1, 2, 3, 7), (5, 7, 8, 9), (1, 2, 4, 5), (2, 3, 5, 9), (0, 4, 8, 9), (2, 6, 7, 9), (0, 5, 6, 7)))
    w62 = tuple(bits(r) for r in ((0, 1, 6, 9), (0, 1, 3, 5), (3, 5, 6, 7), (4, 7, 8, 9), (0, 5, 6, 8), (1, 2, 3, 6), (0, 1, 2), (3, 4, 5)))
    for name, rows in (("w6", w6), ("w7", w7), ("w62", w62)):
        xs = um = 0
        for r in rows:
            xs ^= r
            um |= r
        same((xs, um, f2_rank(rows)), (0, 0x3FF, len(rows) - 1), f"{name}_min")

    ev_w6, ev_w7, ev_w62 = eval_true_passes(w6, 10), eval_true_passes(w7, 10), eval_true_passes(w62, 10)
    same((ev_w6, ev_w7, ev_w62), ((0, 0, 0, 0), (0, 0, 0, 14), (0, 0, 0, 68)), "higher_m")

    r_star = bits((0, 1, 3, 5))
    check(r_star in w62, "r_star_row")
    check(all((r & r_star).bit_count() % 2 == 0 for r in w62), "r_star_dual")
    ext_t = 0x3FF ^ r_star
    vis_ext = [r for r in w62 if (r & ~ext_t).bit_count() <= 3]
    same(len(vis_ext), 7, "shield_7_vis")
    proj_rs = [r & r_star for r in vis_ext]
    same(f2_rank(proj_rs), 3, "shield_e4_rk3")
    for w in (0, 1, 3, 5):
        same(f2_rank(proj_rs + [1 << w]), 4, "shield_no_unit")

    bk = [[0, 0, 0, 0] for _ in range(3)]
    for u, v in combinations(range(10), 2):
        uv = (1 << u) + (1 << v)
        st, _, nvf = close_pair(w62, 10, uv)
        same(st, 0, "w62_fin_indep")
        bk[(uv & r_star).bit_count()][nvf - 4] += 1
    same(tuple(tuple(row) for row in bk), ((3, 5, 0, 7), (0, 0, 4, 20), (0, 0, 1, 5)), "w62_bk")
    return (ev71_10[1], ev71_10[2], conn, stall_lab, ev_w7[3], ev_w62[3])


def negative_controls(w):
    ch = (
        ("bad_far6", "far6", 35), ("bad_rkmc", "rk_mc", 5), ("bad_mdet", "max_det", Q(15)),
        ("bad_ngap", "net_gap", Q(1, 72)), ("bad_o1d", "o1_dens", Q(1, 2)), ("bad_mbest", "m_best", 11),
        ("bad_s2p", "s2p", 10), ("bad_s2c", "s2c", 17), ("bad_s3p", "s3p", 13),
        ("bad_s4p", "s4p", 22), ("bad_s5p", "s5p", 29), ("bad_m5p", "m5p", Q(47, 1624)),
        ("bad_nl4", "nl4", Q(2, 85)),
        ("bad_a71p2", "a71_p2", 29), ("bad_a71pi", "a71_pinf", 29),
        ("bad_conn", "m5_conn", 158), ("bad_m5l", "m5_lab", 1),
        ("bad_w7e", "w7_exp", 0), ("bad_w62e", "w62_exp", 0),
    )
    return {n: (k, {**w, k: v}) for n, k, v in ch}


def data_checks():
    l1, l2, l3 = probe_loop1(), probe_loop2(), probe_loop3()
    w = dict(
        far6=l1[0], rk_mc=l1[1], max_det=l1[2], net_gap=l1[3], o1_dens=l1[4], m_best=l1[5],
        s2p=l2[0], s2c=l2[1], s3p=l2[2], s4p=l2[3], s5p=l2[4], m5p=l2[5], nl4=l2[6],
        a71_p2=l3[0], a71_pinf=l3[1], m5_conn=l3[2], m5_lab=l3[3], w7_exp=l3[4], w62_exp=l3[5],
    )
    exp = dict(
        far6=36, rk_mc=4, max_det=Q(16), net_gap=Q(179, 12750), o1_dens=Q(1, 4), m_best=12,
        s2p=8, s2c=9, s3p=11, s4p=17, s5p=28, m5p=Q(47, 3192), nl4=Q(2, 87),
        a71_p2=21, a71_pinf=24, m5_conn=148, m5_lab=73, w7_exp=14, w62_exp=68,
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
    print(f"L1:{(good['far6'],good['rk_mc'],good['max_det'],good['net_gap'],good['o1_dens'],good['m_best'])}")
    print(f"L2:{(good['s2p'],good['s2c'],good['s3p'],good['s4p'],good['s5p'],good['m5p'],good['nl4'])}")
    print(f"L3:{(good['a71_p2'],good['a71_pinf'],good['m5_conn'],good['m5_lab'],good['w7_exp'],good['w62_exp'])} targeted:{len(dmg)}")


if __name__ == "__main__":
    main()
