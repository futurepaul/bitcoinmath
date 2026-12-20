#!/usr/bin/env python3
"""Seam 74N v2 probe: unbounded-L R(CP), Dual-Auerbach PSD SP, N=11 LCD hulls."""
from fractions import Fraction as Q
from itertools import combinations, permutations


def check(cond, name):
    if cond is not True:
        raise RuntimeError(name)


def same(obs, exp, name):
    if obs != exp:
        raise ValueError((name, obs, exp))


def is_pos(q):
    return q > 0


def pos(q, name):
    check(is_pos(q), name)


def bits(seq):
    v = 0
    for i in seq:
        v += 1 << i
    return v


def span_f2(masks):
    sp = {0}
    for m in masks:
        sp |= {x ^ m for x in sp}
    return sp


def f2_rank(masks):
    basis = []
    for m in masks:
        x = m
        for b in basis:
            if (x >> (b.bit_length() - 1)) & 1:
                x ^= b
        if x != 0:
            basis.append(x)
    return len(basis)


def dual_basis_f2(rows, nc):
    mat, pivs = list(rows), []
    for col in range(nc):
        piv = next((i for i in range(len(pivs), len(mat)) if (mat[i] >> col) & 1), -1)
        if piv < 0:
            continue
        r = len(pivs)
        mat[r], mat[piv] = mat[piv], mat[r]
        for i in range(len(mat)):
            if i != r and ((mat[i] >> col) & 1):
                mat[i] ^= mat[r]
        pivs.append(col)
    return tuple((1 << f) + sum(1 << pc for i, pc in enumerate(pivs) if (mat[i] >> f) & 1)
                 for f in range(nc) if f not in pivs)


def q_rank(rows):
    nc, basis = len(rows[0]), {}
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


def had_sq(mat, mod):
    return tuple(tuple((v * v) % mod for v in row) for row in mat)


def a_tr(L, rho):
    a = Q(1) + Q(2) / rho
    for _ in range(L - 1):
        a = (a + 1 + rho) / rho
    return a


def nu_tr(L, rho):
    return Q(4) / a_tr(L, rho)


def nu_kb(L, k, rho):
    kr = Q(k) * rho
    return Q(4) / ((kr + 2 + Q(2) / kr) * ((Q(1) + Q(1) / kr) ** (L - 1)) - (kr + 1))


def pre_m(a, s, rho):
    return Q(a) - 7 - Q(1, s) - rho * (Q(a) + Q(1, 8))


def cross_m_half(a, s):
    return Q(a, 2) - 11 - Q(1, 16) - Q(2, s)


def ceil_q(q):
    n = int(q)
    return n if q == n else n + 1


def probe_loop1():
    # Thm 1.1: A_1(L,rho), pre (8L/9L) & cross (12L/13L) schedules
    for L in range(1, 9):
        for rho in (Q(1, 3), Q(1, 2), Q(3, 4), Q(9, 10)):
            same(a_tr(L, rho), Q(1) + 2 * sum(rho ** (-j) for j in range(1, L + 1)), "atr_id")
            rL = rho ** L
            same(nu_tr(L, rho), Q(4) * rL * (1 - rho) / (2 - rL * (1 + rho)), "nutr_cf")

    prev_p, t10 = Q(0), [0, 0, 0, 0]
    for L in range(2, 51):
        rho = Q(L - 1, L)
        pL = rho ** L
        pos(pL - prev_p, "mono_pow")
        prev_p = pL
        check(pL >= Q(1, 4), "pow_qtr")
        nt = nu_tr(L, rho)
        check(nt >= Q(4, 6 * L + 1), "nutr_lb")
        pos(nt - Q(1, 2 * L), "nutr_halfL")
        sched = ((8 * L, False, Q(31, 40), 16), (9 * L, False, Q(7, 4), 21),
                 (12 * L, True, Q(41, 56), 36), (13 * L, True, Q(3, 2), 43))
        for idx, (a, is_cr, mlb, tmul) in enumerate(sched):
            s = (a + 3) // 2 + 1
            nu = Q(1, s)
            check(nu <= nt, "sched_feas")
            m = pre_m(a, s, rho)
            if is_cr:
                l2 = a_tr(L - 1, rho) * nu
                pos(Q(4) - l2, "lam2_lt4")
                m = m - nu - l2
            pos(m - mlb, "sched_mlb")
            tc = ceil_q((Q(a) + Q(1, 8)) / ((Q(2) / rho) * nu))
            check(tc <= tmul * L * L, "sched_tcap")
            if L == 10:
                t10[idx] = tc
                if idx == 0:
                    same(m, Q(1451, 1680), "mp10_8L")
                elif idx == 1:
                    same(m, Q(7017, 3760), "mp10_9L")

    same(tuple(t10), (1515, 1907, 3352, 3924), "t10_caps")
    same(Q(7, 8) - Q(15, 16), Q(-1, 16), "astra_8L_gap")
    same(Q(15, 8) - Q(15, 16), Q(15, 16), "rebudget_9L_gap")

    # Certified exact minima L=2..6 & predecessor kills
    certs = (
        (2, 11, 8, Q(1, 3), 12, 8, Q(3, 10), Q(1, 6), Q(37, 240)),
        (3, 14, 9, Q(6, 13), 16, 10, Q(4, 9), Q(173, 468), Q(17, 240)),
        (4, 17, 11, Q(4, 7), 21, 13, Q(4, 7), Q(19, 154), Q(387, 2912)),
        (5, 20, 12, Q(16, 25), 25, 15, Q(5, 8), Q(11, 300), Q(73357, 600000)),
        (6, 23, 14, Q(11, 16), 29, 17, Q(2, 3), Q(27, 896), Q(65, 816)),
    )
    for L, ap, sp, rp, ac, sc, rc, emp, emc in certs:
        same((ap + 3) // 2 + 1, sp, "sp_def")
        same((ac + 3) // 2 + 1, sc, "sc_def")
        nup, nuc = Q(1, sp), Q(1, sc)
        check(nup <= nu_tr(L, rp) and nuc <= nu_tr(L, rc), "cert_feas")
        same(pre_m(ap, sp, rp), emp, "cert_mp")
        same(pre_m(ac, sc, rc) - nuc - a_tr(L - 1, rc) * nuc, emc, "cert_mc")

    preds = ((2, 10, 11, Q(271, 940)), (3, 13, 15, Q(117, 268)), (4, 16, 20, Q(786, 1459)),
             (5, 19, 24, Q(558, 913)), (6, 22, 28, Q(1205, 1813)))
    for L, ap, ac, bc in preds:
        nup = Q(1, (ap + 3) // 2 + 1)
        rho0 = (Q(ap) - 7 - nup) / (Q(ap) + Q(1, 8))
        pos(a_tr(L, rho0) * nup - 4, "pred_p")
        sc = (ac + 3) // 2 + 1
        nuc = Q(1, sc)
        pos(a_tr(L, bc) * nuc - 4, "pred_c_lo")
        l2b = a_tr(L - 1, bc) * nuc
        pos(-(pre_m(ac, sc, bc) - nuc - l2b), "pred_c_hi")
        pos(Q(ac) + Q(1, 8) - Q(L - 1) * (a_tr(L - 1, bc) - 1) * nuc / bc, "pred_c_sl")

    # Thm 1.2: 3-strip bound, non-uniform sum, fixed-grid vs movable cover
    uncov = 16 - 3 * 4
    same(uncov, 4, "mark_lb")
    same(Q(sum(1 for w2 in range(4) for w3 in range(4) if w2 + w3 < 2), 16), Q(3, 16), "nonunif_sum")
    hits_fifths = sum(1 for j in range(5) if Q(j + 1, 5) > Q(1, 3) and Q(j, 5) < Q(2, 3))
    same(hits_fifths, 3, "fixed_grid_3")
    same(ceil_q(Q(5, 3)), 2, "movable_2")

    nuly4 = nu_kb(4, 1, Q(1, 2))
    same(nuly4, Q(2, 87), "k1_72n")
    nu_pg = Q(12) / (Q(13, 2) * 27 - Q(3, 2))
    same(nu_pg, 3 * nuly4, "pg_cancel")

    e_ub = Q(1) + Q(1) + Q(1, 2) + Q(1, 6) + Q(1, 24) + Q(1, 120) + Q(7, 4320)
    same(e_ub, Q(11743, 4320), "e_ub_val")
    pos(Q(68, 25) - e_ub, "e_ub")
    pos(Q(37, 5) - Q(68, 25) ** 2, "e2_ub")
    same(2 * 10 * 10 - 12 * 10 - 69, 11, "kb_poly_10")
    for L in range(1, 51):
        nb = nu_kb(L, L, Q(1, 2))
        if L >= 2:
            check(nb >= Q(1, L), "kb_ge_1L")
        ap_b, ac_b = max(15, 2 * L + 2), max(23, 2 * L + 2)
        sp_b, sc_b = (ap_b + 3) // 2 + 1, (ac_b + 3) // 2 + 1
        check(Q(1, sp_b) <= nb and Q(1, sc_b) <= nb, "kb_feas")
        pm_v, cm_v = pre_m(ap_b, sp_b, Q(1, 2)), cross_m_half(ac_b, sc_b)
        pos(pm_v, "kb_pm")
        pos(cm_v, "kb_cm")
        if L == 1:
            same(pm_v, Q(27, 80), "kb_pm1")
            same(cm_v, Q(33, 112), "kb_cm1")
    nb10 = nu_kb(10, 10, Q(1, 2))
    same(nb10, Q(19531250, 157140501), "nb10_exact")
    return (certs[4][1], certs[4][7], t10[2], uncov, nu_pg, nb10)


def probe_loop2():
    # Thm 2.1: gamma=1/4, R=1/200, Dual-Auerbach constants & P2-1/P1-5 checks
    same(3 ** 12 - 2 ** 19, 7153, "h2_cert")
    h2_ub = Q(2) - Q(3, 4) * Q(19, 12)
    same(h2_ub, Q(13, 16), "h2_13_16")
    r_code = Q(1, 200)
    same(Q(1) - (r_code + h2_ub), Q(73, 400), "dom_half")
    pos(Q(19, 7) ** 7 - 2 ** 10, "ln2_ub")
    c1_lb = Q(1, 128) / Q(7, 10)
    same(c1_lb, Q(5, 448), "c1_lb")
    same(Q(1, 256) - Q(7, 20) * r_code, Q(69, 32000), "t1_slack")
    gap_lin = (c1_lb - r_code) * r_code
    same(gap_lin, Q(69, 2240000), "gap_lin")
    net_lead = Q(3, 8) * (Q(1, 100) ** 4) + 3 * Q(1, 10 ** 6)
    same(net_lead, Q(2403, 800000000), "net_lead")
    pos(gap_lin - 10 * net_lead, "margin_10x")

    # P2-1 & P1-5 checks
    same(Q(1, 6) + Q(1, 6) + Q(1, 12), Q(5, 12), "loss_5_12")
    pos(Q(1, 2) - Q(5, 12), "loss_lt_half")
    pos(Q(1551 * 1551 - 384 * 384 * 6), "epsq_n2_pack")
    same(7 ** 4 - 2 ** 11, 353, "h2_eighth_cert")
    same(Q(3) - Q(7, 8) * Q(11, 4) + Q(1, 4), Q(27, 32), "rs_dom_lt1")
    pos(Q(1, 512) / Q(7, 10) - Q(1, 1500), "rs_c1_gt_delta")
    a_rows = tuple(tuple(Q(1 - 2 * ((x >> i) & 1)) for i in range(6)) + (Q(x.bit_count()) - Q(3, 2),)
                   for x in range(64) if (x & 1) == 0)
    same(len(a_rows), 32, "a_sz_32")
    rk_wa = q_rank(a_rows)
    same(rk_wa, 6, "wa_rk_6")
    q_ann = (Q(-2), Q(1), Q(1), Q(1), Q(1), Q(1), Q(2))
    for ax in a_rows:
        same(sum(u * v for u, v in zip(ax, q_ann)), Q(0), "ann_orth")
    q_norm2 = sum(v * v for v in q_ann)
    same(q_norm2, Q(13), "ann_n2")

    # Thm 2.2 & P0-2: F_2^{4x2} full-rank rate, 2/3-wise ceilings & basis indep
    dep3 = ind2 = rank_def = 0
    s_set = {0, 1, 2, 3}
    for g0 in range(16):
        for g1 in range(16):
            if g0 == 0 or g1 == 0 or g0 == g1:
                rank_def += 1
            if (g0 ^ g1 ^ (g0 ^ g1)) == 0:
                dep3 += 1
            if g0 in s_set and g1 in s_set:
                ind2 += 1
    same(Q(rank_def, 256), Q(1) - Q(15, 16) * Q(14, 16), "rk_def_exact")
    pos(Q(rank_def, 256) - Q(1, 8), "rk_def_ge_2k1n")
    same(dep3, 256, "lin_2w")
    same(Q(ind2, 256), Q(1, 16), "lin_ind2")
    dep4 = hit3 = 0
    for y0 in range(16):
        for g0 in range(16):
            for g1 in range(16):
                if (y0 ^ (y0 ^ g0) ^ (y0 ^ g1) ^ (y0 ^ g0 ^ g1)) == 0:
                    dep4 += 1
                if y0 in s_set and (y0 ^ g0) in s_set and (y0 ^ g1) in s_set:
                    hit3 += 1
    same(dep4, 4096, "aff_3w")
    same(Q(hit3, 4096), Q(1, 64), "aff_ind3")

    c50_3 = 50 * 49 * 48 // 6
    same(c50_3, 19600, "c50_3")
    same((1 << 15) - c50_3, 13168, "c50_lt")
    same(10000 * 50 - 10000 * 15, 350000, "e3_wall")
    return (gap_lin, net_lead, rk_wa, q_norm2, ind2, c50_3)


def eval_w0_inf(rows, nc):
    m, tot_exp, max_p = len(rows), 0, 0
    for u, v in combinations(range(nc), 2):
        p0 = bits((u, v))
        p = p0
        for _ in range(nc):
            vis = [r for r in rows if (r & ~p).bit_count() <= 3]
            if len(vis) == m or f2_rank([r & ~p0 for r in vis]) < len(vis):
                return (-1, 0)
            sp = span_f2([r & ~p for r in vis])
            np = p
            for w in range(nc):
                if (1 << w) in sp:
                    np += 1 << w
            if np == p:
                break
            p = np
        tot_exp += p.bit_count() - 2
        if p.bit_count() > max_p:
            max_p = p.bit_count()
    return (tot_exp, max_p)


def probe_loop3():
    # STOP 73S.alldperm -> 74N.hull11 obstructions
    same(1 ** 3, 1, "f2_sf")
    same(2 ** 3 - 4, 4, "f3_sf")
    b3 = ((1, 1, 1), (1, 2, 1), (1, 1, 2))
    same(had_sq(b3, 3), ((1, 1, 1), (1, 1, 1), (1, 1, 1)), "f3_sq")
    b2 = ((1, 0, 1), (0, 1, 1), (1, 1, 1))
    same(had_sq(b2, 2), b2, "f2_sq")
    same(f2_rank([bits([j for j in range(3) if row[j]]) for row in b2]), 3, "b2_inv")
    same(3 % 2, 1, "char2_c3")

    rp_all = tuple(hp + lp for hp in permutations(range(5)) for lp in ((5, 6), (6, 5)))

    def canon(rows):
        return min(tuple(sorted(sum(((rows[oi] >> c) & 1) << ni for ni, oi in enumerate(rp))
                                for c in range(11))) for rp in rp_all)

    # Unordered 1-wire Steiner splits across all 7 N'=10 stallers
    n10 = (
        ((0,1,2,3),(0,4,5,6),(1,4,7,8),(2,5,7,9),(3,6,8,9)),
        ((0,1,2,3),(0,1,4,5),(2,3,6,7),(4,5,8,9),(6,7,8,9)),
        ((0,1,2,3),(0,1,4,5),(2,4,6,7),(3,6,8,9),(5,7,8,9)),
        ((0,1,2,3),(4,5,6,7),(4,5,8,9),(0,1,6,8),(2,3,7,9)),
        ((0,5,6,8),(1,4,5,7),(2,3,8,9),(0,3,6,7),(0,4,6,9),(0,1,2,6)),
        ((1,2,3,7),(5,7,8,9),(1,2,4,5),(2,3,5,9),(0,4,8,9),(2,6,7,9),(0,5,6,7)),
        ((0,1,6,9),(0,1,3,5),(3,5,6,7),(4,7,8,9),(0,5,6,8),(1,2,3,6),(0,1,2),(3,4,5)),
    )
    sp_unord, w6_orbs = [], set()
    for si, sys in enumerate(n10):
        r0 = [bits(r) for r in sys]
        c = 0
        for ri, r in enumerate(sys):
            if len(r) == 4:
                for b in r[1:]:
                    a = r[0]
                    rst = [x for x in r if x not in (a, b)]
                    nr = r0[:ri] + r0[ri + 1:] + [bits((a, b, 10)), bits((rst[0], rst[1], 10))]
                    if eval_w0_inf(nr, 11)[0] >= 0:
                        c += 1
                        if si == 4:
                            w6_orbs.add(canon(nr))
        sp_unord.append(c)
    same(tuple(sp_unord), (0, 0, 0, 0, 12, 0, 0), "n10_unord_splits")
    same(len(w6_orbs), 2, "w6_split_2orbs")

    # Thm 3.1: 39-orbit classification of minimal (11;5,2) W0_inf stallers
    seen_u, u_reps = set(), []
    subs4 = tuple(combinations(range(7), 4))
    for i, s1 in enumerate(subs4):
        for s2 in subs4[i:]:
            b1, b2 = set(s1), set(s2)
            k1 = (tuple(sorted(((v in b1) << 1) + (v in b2) for v in range(5))),
                  tuple(sorted(((v in b1) << 1) + (v in b2) for v in range(5, 7))))
            k2 = (tuple(sorted(((v in b2) << 1) + (v in b1) for v in range(5))),
                  tuple(sorted(((v in b2) << 1) + (v in b1) for v in range(5, 7))))
            key = k1 if k1 <= k2 else k2
            if key not in seen_u:
                seen_u.add(key)
                u_reps.append((s1, s2))
    same(len(u_reps), 18, "ureps_18")

    def gen_mg(degs):
        res = []

        def bt(rem, su, edges):
            u = next((i for i in range(su, 7) if rem[i] > 0), -1)
            if u < 0:
                res.append(edges)
                return
            av = tuple(v for v in range(u + 1, 7) if rem[v] > 0)
            if sum(rem[v] for v in av) < rem[u]:
                return

            def pick(idx, need, ch):
                if need == 0:
                    nr = list(rem)
                    nr[u] = 0
                    for v, c in ch:
                        nr[v] -= c
                    bt(nr, u + 1, edges + tuple((u, v) for v, c in ch for _ in range(c)))
                    return
                if idx == len(av):
                    return
                v = av[idx]
                for c in range(min(need, rem[v], 2), -1, -1):
                    pick(idx + 1, need - c, ch + ((v, c),) if c else ch)

            pick(0, rem[u], ())

        bt(list(degs), 0, ())
        return res

    orbs, tot_mg = {}, 0
    for s1, s2 in u_reps:
        degs = tuple(4 - (v in s1) - (v in s2) for v in range(5)) + tuple(3 - (v in s1) - (v in s2) for v in range(5, 7))
        if any(d < 0 for d in degs) or len((set(s1) | set(s2)) & {0, 1, 2, 3, 4}) == 5:
            continue
        for edges in gen_mg(degs):
            tot_mg += 1
            rows = [0] * 7
            for v in s1:
                rows[v] += 1
            for v in s2:
                rows[v] += 2
            for ci, (a, b) in enumerate(edges):
                rows[a] += 1 << (ci + 2)
                rows[b] += 1 << (ci + 2)
            if f2_rank(rows) != 6:
                continue
            ev = eval_w0_inf(rows, 11)
            if ev[0] >= 0:
                ck = canon(rows)
                if ck not in orbs:
                    orbs[ck] = (tuple(rows), ev[0], ev[1])

    same(tot_mg, 15722, "mg_15722")
    same(len(orbs), 39, "orbs_39")

    sd0_hd, sd_pos, lcd_dd, min_exp = [0, 0, 0, 0], [0, 0], [0, 0, 0], 99
    for rows, tot_exp, max_p in orbs.values():
        c_sp = span_f2(rows)
        d_sp = span_f2(dual_basis_f2(rows, 11))
        h_dim = len(c_sp & d_sp).bit_length() - 1
        sd = sum(1 for r in rows if r in d_sp)
        dmin_c = min(x.bit_count() for x in c_sp if x)
        dmin_d = min(x.bit_count() for x in d_sp if x)
        if sd == 0:
            same(dmin_c, 3, "sd0_dc3")
            same(max_p, 3, "sd0_mp3")
            sd0_hd[h_dim] += 1
            c3 = tuple(x for x in c_sp if x.bit_count() == 3)
            for t1, t2 in combinations(c3, 2):
                check((t1 & t2).bit_count() <= 1, "steiner")
            check(tot_exp <= 3 * len(c3), "exp_3c3")
            if tot_exp < min_exp:
                min_exp = tot_exp
            if h_dim == 0:
                lcd_dd[dmin_d - 2] += 1
        else:
            same(dmin_c, 2, "sdp_dc2")
            same(max_p, 4, "sdp_mp4")
            sd_pos[sd - 1] += 1

    same(tuple(sd0_hd), (14, 9, 7, 1), "sd0_hd")
    same(tuple(sd_pos), (6, 2), "sd_pos")
    same(tuple(lcd_dd), (12, 1, 1), "lcd_dd_split")
    same(min_exp, 6, "min_exp")

    # LCD dual-distance-4 witness audit on all 55 pairs
    lcd = tuple(bits(r) for r in ((0,1,2,3),(0,1,4,5),(0,2,6,7),(1,4,6,8),(3,5,9,10),(0,7,9),(1,8,10)))
    c_l, d_l = span_f2(lcd), span_f2(dual_basis_f2(lcd, 11))
    same(len(c_l & d_l), 1, "lcd_triv")
    same(min(x.bit_count() for x in d_l if x), 4, "lcd_dd4")
    same(eval_w0_inf(lcd, 11), (12, 3), "lcd_ev")
    min_ad, lcd_exp = 11, 0
    for u, v in combinations(range(11), 2):
        p = bits((u, v))
        for _ in range(11):
            sp = span_f2([r & ~p for r in lcd if (r & ~p).bit_count() <= 3])
            np = p
            for w in range(11):
                if (1 << w) in sp:
                    np += 1 << w
            if np == p:
                break
            p = np
        lcd_exp += p.bit_count() - 2
        ad = len([d for d in d_l if (d & p) == 0]).bit_length() - 1
        if ad < min_ad:
            min_ad = ad
    same(lcd_exp, 12, "lcd_exp12")
    same(min_ad, 3, "lcd_ad3")
    return (sp_unord[4], len(orbs), sd0_hd[0], lcd_dd[2], min_exp, min_ad)


def negative_controls(w):
    ch = (
        ("bad_a6p", "a6p", 22), ("bad_m6p", "m6p", Q(1, 32)), ("bad_t10c", "t10c", 1700),
        ("bad_uncov", "uncov", 0), ("bad_nupg", "nupg", Q(1, 8)), ("bad_nb10", "nb10", Q(1, 512)),
        ("bad_gap", "gap_lin", Q(1, 100000)), ("bad_net", "net_lead", Q(1, 10000)),
        ("bad_rkwa", "rk_wa", 7), ("bad_qnorm", "q_norm2", Q(12)),
        ("bad_ind2", "indep2", 32), ("bad_c50", "c50_3", 20000),
        ("bad_w6u", "w6_unord", 24), ("bad_orb39", "orbs39", 38),
        ("bad_lcd14", "lcd14", 0), ("bad_lcdd4", "lcd_d4", 2),
        ("bad_minexp", "min_exp", 15), ("bad_annd", "ann_dim", 2),
    )
    return {n: (k, {**w, k: v}) for n, k, v in ch}


def data_checks():
    l1, l2, l3 = probe_loop1(), probe_loop2(), probe_loop3()
    w = dict(
        a6p=l1[0], m6p=l1[1], t10c=l1[2], uncov=l1[3], nupg=l1[4], nb10=l1[5],
        gap_lin=l2[0], net_lead=l2[1], rk_wa=l2[2], q_norm2=l2[3], indep2=l2[4], c50_3=l2[5],
        w6_unord=l3[0], orbs39=l3[1], lcd14=l3[2], lcd_d4=l3[3], min_exp=l3[4], ann_dim=l3[5],
    )
    exp = dict(
        a6p=23, m6p=Q(27, 896), t10c=3352, uncov=4, nupg=Q(2, 29),
        nb10=Q(19531250, 157140501),
        gap_lin=Q(69, 2240000), net_lead=Q(2403, 800000000), rk_wa=6, q_norm2=Q(13),
        indep2=16, c50_3=19600,
        w6_unord=12, orbs39=39, lcd14=14, lcd_d4=1, min_exp=6, ann_dim=3,
    )
    rules = {k: (lambda d, kk=k, vv=v: d[kk] == vv) for k, v in exp.items()}
    return w, rules, negative_controls(w)


def main():
    same((is_pos(Q(0)), is_pos(Q(-1))), (False, False), "pos_strict")
    good, rules, dmg = data_checks()
    same(len(dmg), 18, "dmg_count")
    for name, rule in rules.items():
        check(rule(good), name)
    for name, (key, obj) in dmg.items():
        same(next((k for k, t in rules.items() if not t(obj)), None), key, name)
    print(f"L1:{(good['a6p'],good['m6p'],good['t10c'],good['uncov'],good['nupg'],good['nb10'])}")
    print(f"L2:{(good['gap_lin'],good['net_lead'],good['rk_wa'],good['q_norm2'],good['indep2'],good['c50_3'])}")
    print(f"L3:{(good['w6_unord'],good['orbs39'],good['lcd14'],good['lcd_d4'],good['min_exp'],good['ann_dim'])} targeted:{len(dmg)}")


if __name__ == "__main__":
    main()
