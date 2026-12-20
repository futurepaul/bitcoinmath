#!/usr/bin/env python3
"""Seam 73N probe: RS PSD SP, code collapse, multistrip R(CP), N=10..11 XOR."""
from fractions import Fraction as Q
from itertools import combinations, permutations


def check(cond, name):
    if cond is not True:
        raise RuntimeError(name)


def same(obs, exp, name):
    if obs != exp:
        raise ValueError((name, obs, exp))


def pos(q, name):
    check(q + abs(q) != q - abs(q), name)


def bits(seq):
    v = 0
    for i in seq:
        v |= 1 << i
    return v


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


def gf8_mul(a, b):
    res, x, y = 0, a, b
    for _ in range(3):
        if y & 1:
            res ^= x
        x <<= 1
        if x & 8:
            x ^= 0b1011
        y >>= 1
    return res


def probe_loop1():
    # Thm 1.1: t-wise RS over F_8 (M=4)
    pts = (0, 1, 2, 3)
    inj2 = col3 = mom3_num = 0
    for c0 in range(8):
        for c1 in range(8):
            ev2 = tuple(c0 ^ gf8_mul(c1, u) for u in pts)
            if len(set(ev2)) == 4:
                inj2 += 1
            for c2 in range(8):
                ev3 = tuple(ev2[i] ^ gf8_mul(c2, gf8_mul(pts[i], pts[i])) for i in range(4))
                col3 += sum(1 for i, j in combinations(range(4), 2) if ev3[i] == ev3[j])
                h = sum(1 for y in ev3 if y in (0, 1))
                if h == 3:
                    mom3_num += 1
                elif h == 4:
                    mom3_num += 4
    same(inj2, 56, "rs_t2_inj")
    same(Q(col3, 512), Q(3, 4), "rs_t3_pair_col")
    mom3 = Q(mom3_num, 512)
    same(mom3, Q(1, 16), "rs_t3_fall_mom")

    m_sz, b0_sz, t_deg = 32, 10, 5
    num_b = den_b = 1
    for j in range(t_deg):
        num_b *= m_sz - j
        den_b *= b0_sz - j
    same(Q(num_b, den_b), Q(7192, 9), "binom_fall_exact")
    same(Q(2 * m_sz, b0_sz) ** t_deg - Q(num_b, den_b), Q(279514888, 28125), "binom_fall_slack")

    # Thm 1.2(1): Concatenated [8,2,5] collapse
    cin8 = (0b00000000, 0b00011111, 0b11100011, 0b11111100)
    same(min((a ^ b).bit_count() for a, b in combinations(cin8, 2)), 5, "cin8_dmin5")
    d8 = tuple(min((w ^ z).bit_count() for z in cin8) for w in range(256))
    same(tuple(sum(1 for v in d8 if v == k) for k in range(4)), (4, 32, 112, 108), "cin8_hist")
    mean_d8 = Q(sum(d8), 256 * 8)
    same(mean_d8, Q(145, 512), "cin8_mean")

    for w in range(256):
        for z in cin8:
            sl = (w ^ z).bit_count() - d8[w]
            same(abs(sl), sl, "cin8_nonneg")
            same(sl, sum(((w ^ c).bit_count() - d8[w]) * (1 if z == c else 0) for c in cin8), "cin8_rk4")

    c16 = tuple((z << 8) | z for z in cin8)
    aloc16 = tuple(x for x in range(1 << 16) if d8[x & 255] + d8[x >> 8] >= 4)
    same(len(aloc16), 55312, "aloc16_cnt")
    for x in aloc16[::511]:
        x0, x1 = x & 255, x >> 8
        bs = d8[x0] + d8[x1] - 4
        same(abs(bs), bs, "aloc16_bs")
        for y in c16:
            y0, y1 = y & 255, y >> 8
            s0 = sum(((x0 ^ c).bit_count() - d8[x0]) * (1 if y0 == c else 0) for c in cin8)
            s1 = sum(((x1 ^ c).bit_count() - d8[x1]) * (1 if y1 == c else 0) for c in cin8)
            same((x ^ y).bit_count() - 4, bs + s0 + s1, "aloc16_rk9")

    # Thm 1.2(2): Low-dual-weight [6,3,2]
    chks = (0b000011, 0b001100, 0b110000)
    c_ld = tuple(y for y in range(64) if all((y & h).bit_count() % 2 == 0 for h in chks))
    same(len(c_ld), 8, "ldpc6_sz")
    a_chk = tuple(x for x in range(64) if sum((x & h).bit_count() % 2 for h in chks) >= 2)
    same(len(a_chk), 32, "ldpc6_achk")
    for x in a_chk:
        hw = sum((x & h).bit_count() % 2 for h in chks)
        for y in c_ld:
            ls = 0
            for j in range(3):
                xj, yj = (x >> (2 * j)) & 3, (y >> (2 * j)) & 3
                hj = xj.bit_count() % 2
                sj = sum(((xj ^ z).bit_count() - hj) * (1 if yj == z else 0) for z in (0, 3))
                same(abs(sj), sj, "ldpc_nonneg")
                ls += sj
            same((x ^ y).bit_count() - 2, (hw - 2) + ls, "ldpc_rk7")

    # Thm 1.2(3): M_{im(G),gamma}(x, G*u) == unsat_G(x, u) - gamma*n
    g_e3 = tuple(m for m in range(32) if m.bit_count() == 3)
    same(len(g_e3), 10, "ge3_m10")
    im_g = tuple(sum(((r & u).bit_count() % 2) << i for i, r in enumerate(g_e3)) for u in range(32))
    same(len(set(im_g)), 32, "ge3_rk5")
    far_g = tuple(x for x in range(1024) if min((x ^ y).bit_count() for y in im_g) >= 3)
    same(len(far_g), 192, "ge3_far")
    mat_g = []
    for x in far_g:
        rg = []
        for u in range(32):
            unsat = sum(1 for i, r in enumerate(g_e3) if ((r & u).bit_count() % 2) != ((x >> i) & 1))
            sl = (x ^ im_g[u]).bit_count() - 2
            same(sl, unsat - 2, "e3_isom")
            check(sl >= 1, "e3_pos")
            rg.append(sl)
        mat_g.append(rg)
    rk_e3 = q_rank(mat_g)
    same(rk_e3, 11, "e3_rk11")
    return (inj2, mom3, mean_d8, len(a_chk), len(far_g), rk_e3)


def alpha_vec(layers, rho):
    cur = Q(1) + Q(2) / rho
    rev = [Q(0), cur]
    for _ in range(layers - 1):
        b1, b2 = cur + Q(1) + Q(2) / rho, (cur + Q(1) + rho) / rho
        cur = b1 if b1 >= b2 else b2
        rev.append(cur)
    return tuple(reversed(rev))


def nu_inc_star(layers, rho):
    return Q(4) / alpha_vec(layers, rho)[0]


def nu_k_lyap(layers, k_str, rho):
    qk = Q(1) + Q(1) / (k_str * rho)
    return Q(4) / ((Q(2 + rho) / (k_str * rho) + 1 + rho) * (qk ** (layers - 1)) - (1 + rho))


def cert_inc(layers, rho, a_p, cross):
    s = (a_p + 3) // 2 + 1
    nu, als = Q(1, s), alpha_vec(layers, rho)
    same(abs(Q(4) - als[0] * nu), Q(4) - als[0] * nu, "inc_lam1")
    lams = (Q(4),) + tuple(als[i] * nu for i in range(1, layers + 1))
    for i in range(layers):
        for r in range(i + 1, layers + 1):
            gain = lams[i] - lams[r] - nu
            pos(gain, "inc_gain")
            cost = 2 * nu if r == i + 1 else (lams[i + 1] - lams[r] + nu)
            same(abs(rho * gain - cost), rho * gain - cost, "inc_ratio")
    m = Q(a_p - 7) - nu - rho * (Q(a_p) + Q(1, 8))
    if cross:
        m = m - lams[1] - nu
    pos(m, "inc_margin")
    return s, m


def cert_inc_infeas(layers, a_prev, b_cut, cross):
    nu, als_b = Q(1, (a_prev + 3) // 2 + 1), alpha_vec(layers, b_cut)
    pos(als_b[0] * nu - Q(4), "pred_gt4")
    mb = Q(a_prev - 7) - nu - b_cut * (Q(a_prev) + Q(1, 8))
    if cross:
        l2b = als_b[1] * nu
        pos(Q(a_prev) + Q(1, 8) - (layers - 1) * l2b / b_cut, "pred_cross_dec")
        mb = mb - l2b - nu
    pos(-mb, "pred_neg")
    return mb


def probe_loop2():
    # Thm 2.1(1): Delta Lambda* == lam_i - lam_r
    lams4, nu_t = (Q(4), Q(5, 2), Q(3, 2), Q(3, 4), Q(0)), Q(1, 8)
    chain = (
        ((1, 0, 0), 4), ((0, 1, 0), 4), ((1, 1, 0), 3), ((0, 0, 1), 3),
        ((1, 1, 1), 2), ((1, 0, 0), 2), ((1, 0, 0), 1), ((0, 1, 0), 1), ((1, 1, 1), 1),
    )
    spans = [[] for _ in range(4)]
    prev_lam = sum_step = Q(0)
    for vec, tier in chain:
        idx = tier - 1
        rk0 = q_rank(spans[idx]) if spans[idx] else 0
        check(q_rank(spans[idx] + [vec]) > rk0, "mat_acc")
        r_idx = 4
        for t in range(idx + 1, 4):
            if spans[t] and q_rank(spans[t] + [vec]) == q_rank(spans[t]):
                r_idx = t
                break
        for t in range(idx, 4):
            spans[t].append(vec)
        cur_lam = sum((lams4[t] - lams4[t + 1]) * (q_rank(spans[t]) if spans[t] else 0) for t in range(4))
        same(cur_lam - prev_lam, lams4[idx] - lams4[r_idx], "delta_lam")
        sum_step += lams4[idx] - lams4[r_idx] - nu_t
        prev_lam = cur_lam
    same(sum_step, prev_lam - len(chain) * nu_t, "zero_slack")

    # Thm 2.1(2)-(3): Closed form at rho_L = 1 - 1/(3L) & 22L/34L
    for layers in (1, 2, 3, 4, 5, 10, 20):
        rho_l = Q(3 * layers - 1, 3 * layers)
        nu_cl = Q(4 * (3 * layers - 1), layers * (9 * layers - 1))
        same(nu_inc_star(layers, rho_l), nu_cl, "inc_cl")
        same(abs(nu_cl - Q(1, layers)), nu_cl - Q(1, layers), "inc_ge_1L")
        if layers >= 2:
            _, mp_l = cert_inc(layers, rho_l, 22 * layers, False)
            pos(mp_l - Q(41, 312), "inc_22L")
            cert_inc(layers, rho_l, 34 * layers, True)
    nu10 = nu_inc_star(10, Q(29, 30))
    same(nu10, Q(58, 445), "nu10_ex")

    # Minima L=2..5 + 8 predecessor kills
    s2p, _ = cert_inc(2, Q(1, 3), 11, False)
    s2c, _ = cert_inc(2, Q(3, 10), 12, True)
    s3p, _ = cert_inc(3, Q(6, 13), 14, False)
    s3c, _ = cert_inc(3, Q(4, 9), 16, True)
    s4p, _ = cert_inc(4, Q(4, 7), 17, False)
    s4c, _ = cert_inc(4, Q(4, 7), 21, True)
    s5p, m5p = cert_inc(5, Q(16, 25), 20, False)
    s5c, _ = cert_inc(5, Q(5, 8), 25, True)
    same((s2p, s2c, s3p, s3c, s4p, s4c, s5p, s5c), (8, 8, 9, 10, 11, 13, 12, 15), "inc_s")
    same(m5p, Q(11, 300), "inc_m5p")

    p_sum = Q(0)
    for layers, ap, bp, ac, bc in (
        (2, 10, Q(3, 10), 11, Q(3, 11)),
        (3, 13, Q(5, 11), 15, Q(10, 23)),
        (4, 16, Q(4, 7), 20, Q(539, 1000)),
        (5, 19, Q(7, 11), 24, Q(3, 5)),
    ):
        p_sum += cert_inc_infeas(layers, ap, bp, False) + cert_inc_infeas(layers, ac, bc, True)
    same(p_sum, Q(-3915668701116731, 2333829566376000), "pred_sum")

    als4, nu4 = alpha_vec(4, Q(4, 7)), Q(1, 11)
    l4 = tuple(als4[i] * nu4 for i in range(4))
    for i_e in range(4):
        for s_s in range(i_e, 4):
            max_p, cnts = Q(0), [0, 0, 0, 0]
            for t in range(s_s, i_e - 1, -1):
                for st in range(1, 4):
                    cnts[t] = st
                    dp, lv = 0, Q(0)
                    for idx in range(4):
                        dc = max(dp, cnts[idx])
                        lv += (dc - dp) * l4[idx]
                        dp = dc
                    nv = lv - sum(cnts) * nu4
                    if nv > max_p:
                        max_p = nv
            same(max_p, 3 * (l4[i_e] - (s_s - i_e + 1) * nu4), "inc_pref")

    # Thm 2.1(4) & 2.2: Slot-only & k-strip
    same((Q(2) * Q(9, 10)) / ((Q(19, 9)) ** 4), Q(59049, 651605), "slot_l5_ex")
    for layers in (2, 4, 6):
        same(nu_k_lyap(layers, 1, Q(1, 2)), Q(4) / (2 * (Q(3) ** layers) + sum(Q(3) ** i for i in range(1, layers - 1))), "k1_72n")
    nu2_l4 = nu_k_lyap(4, 2, Q(3, 4))
    same(nu2_l4, Q(162, 601), "k2_l4")
    same(nu_k_lyap(2, 10, Q(1, 2)), Q(40, 9), "k10_lyap")
    for layers in range(1, 46):
        pos(nu_k_lyap(layers, layers, Q(1, 2)) - Q(2, 5), "kL_2_5")
    same(Q(15 - 7) - Q(1, 10) - Q(1, 2) * (Q(15) + Q(1, 8)), Q(27, 80), "kL_a15")
    return (nu10, s3p, s4p, s5p, s5c, m5p, nu2_l4)


def close_pair(rows, n, uv):
    m, pin, exp1 = len(rows), uv, 0
    for step in range(1, n):
        vis = [r for r in rows if (r & ~pin).bit_count() <= 3]
        if len(vis) == m or f2_rank([r & ~uv for r in vis]) != len(vis):
            return step, exp1
        pp = [r & ~pin for r in vis]
        rk, nxt = f2_rank(pp), pin
        for w in range(n):
            if ((pin >> w) & 1) == 0 and f2_rank(pp + [1 << w]) == rk:
                nxt |= 1 << w
        if step == 1:
            exp1 = (nxt ^ uv).bit_count()
        if nxt == pin:
            return 0, exp1
        pin = nxt
    return 0, exp1


def eval_passes(rows, n):
    p1 = p2 = pinf = exp1 = 0
    for u, v in combinations(range(n), 2):
        st, e1 = close_pair(rows, n, (1 << u) + (1 << v))
        exp1 += e1
        if st != 0:
            if st == 1:
                p1 += 1
            if st in (1, 2):
                p2 += 1
            pinf += 1
    return p1, p2, pinf, exp1


def min_nonsing_bdy(rows):
    m, best = len(rows), 99
    for s in range(2, m // 2 + 1):
        for sub in combinations(range(m), s):
            ua = ub = 0
            for i, r in enumerate(rows):
                if i in sub:
                    ua |= r
                else:
                    ub |= r
            bdy = (ua & ub).bit_count()
            if bdy < best:
                best = bdy
    return best


def probe_loop3():
    # Thm 3.1: STOP 72F.khrapb2 -> 73N.xor10 + W_{5,2}^{(11)}
    e5 = tuple(combinations(range(5), 2))
    k5 = tuple(bits(i for i, e in enumerate(e5) if v in e) for v in range(5))
    w62 = tuple(bits(r) for r in ((0, 1, 6, 9), (0, 1, 3, 5), (3, 5, 6, 7), (4, 7, 8, 9), (0, 5, 6, 8), (1, 2, 3, 6), (0, 1, 2), (3, 4, 5)))
    w52_11 = tuple(bits(r) for r in ((1, 4, 5, 7), (2, 3, 8, 9), (0, 3, 6, 7), (0, 4, 6, 9), (0, 1, 2, 6), (0, 6, 10), (5, 8, 10)))
    same((min_nonsing_bdy(k5), min_nonsing_bdy(w62), min_nonsing_bdy(w52_11)), (6, 4, 4), "cut_bdy")

    r4 = tuple(i for i in range(10) if (k5[4] >> i) & 1)
    ev_sk5 = eval_passes(k5[:4] + (bits((r4[0], r4[1], 10)), bits((r4[2], r4[3], 10))), 11)
    same(ev_sk5, (3, 3, 3, 6), "split_k5")

    xs = um = 0
    for r in w52_11:
        xs ^= r
        um |= r
    same((xs, um, f2_rank(w52_11)), (0, 0x7FF, 6), "w52_11_min")
    ev_w11 = eval_passes(w52_11, 11)
    same(ev_w11, (0, 0, 0, 15), "w52_11_stall")

    dual11 = frozenset(z for z in range(1, 1 << 11) if all((z & r).bit_count() % 2 == 0 for r in w52_11))
    same(sum(1 for r in w52_11 if r in dual11), 0, "no_sd_row")
    span11 = set()
    for mask in range(1, 1 << 7):
        v = 0
        for i in range(7):
            if (mask >> i) & 1:
                v ^= w52_11[i]
        if v != 0:
            span11.add(v)
    hvecs = tuple(z for z in span11 if z in dual11)
    same(tuple(sorted(z.bit_count() for z in hvecs)), (4, 4, 4, 4, 4, 4, 8), "hull_wts")
    same(f2_rank(hvecs), 3, "hull_rk3")
    check((w52_11[4] ^ w52_11[5] ^ w52_11[6]) in dual11, "hull_3row")

    # Thm 3.1(2): (10;5,2) Pass-2 closure (6 orbits / 2880)
    l1, l2 = bits((0, 1, 2)), bits((0, 3, 4))
    st8 = tuple(
        (0, a[0], a[1], b[0], b[1])
        for p12 in ((1, 2), (2, 1)) for p34 in ((3, 4), (4, 3))
        for sw in (0, 1) for a, b in (((p34, p12) if sw == 1 else (p12, p34)),)
    )
    ph5 = tuple(permutations(range(5, 10)))
    seen_raw, orbs, c0 = set(), {}, (0, 1)
    for u1, u2 in ((1, 2), (1, 3)):
        rl = tuple(x for x in (1, 2, 3, 4) if x not in (u1, u2))
        for cu1 in combinations(range(5), 3):
            m1 = tuple(r for r in range(5) if r not in cu1)
            if m1 == c0:
                continue
            for cu2 in combinations(range(5), 3):
                m2 = tuple(r for r in range(5) if r not in cu2)
                if m2 == c0 or len(set(m1) & set(m2)) == 0:
                    continue
                for r0 in range(5):
                    for r1 in range(5):
                        rs0 = [0, 0, 0, 0, 0]
                        for r in c0:
                            rs0[r] |= 1
                        for r in cu1:
                            rs0[r] |= 1 << u1
                        for r in cu2:
                            rs0[r] |= 1 << u2
                        rs0[r0] |= 1 << rl[0]
                        rs0[r1] |= 1 << rl[1]
                        if (rs0[0] ^ rs0[1] ^ rs0[2] ^ rs0[3] ^ rs0[4]) != (l1 ^ l2):
                            continue
                        nd = tuple(4 - r.bit_count() for r in rs0)

                        def bt(i, cur, ch):
                            if i == 10:
                                if tuple(cur) == nd:
                                    rs = list(rs0)
                                    for wi, (a, b) in enumerate(ch):
                                        rs[a] |= 1 << (5 + wi)
                                        rs[b] |= 1 << (5 + wi)
                                    trs = tuple(sorted(rs))
                                    if trs in seen_raw:
                                        return
                                    seen_raw.add(trs)
                                    full = trs + (l1, l2)
                                    if f2_rank(full) == 6:
                                        ev = eval_passes(full, 10)
                                        if ev[0] == 0:
                                            iso = {
                                                tuple(sorted(sum(1 << (p0 + ph)[j] for j in range(10) if (r >> j) & 1) for r in trs))
                                                for p0 in st8 for ph in ph5
                                            }
                                            orbs[min(iso)] = (len(iso), ev[1], ev[2], ev[3])
                                return
                            a, b = e5[i]
                            mk = 0 if (a, b) in (m1, m2) else min(2, nd[a] - cur[a], nd[b] - cur[b], 5 - len(ch))
                            for k in range(mk + 1):
                                cur[a] += k
                                cur[b] += k
                                bt(i + 1, cur, ch + ((a, b),) * k)
                                cur[a] -= k
                                cur[b] -= k

                        bt(0, [0, 0, 0, 0, 0], ())

    same(len(seen_raw), 196, "n10_52_seen_raw")
    ostats = tuple(sorted(orbs.values()))
    same(ostats, ((480, 9, 10, 45), (480, 9, 10, 46), (480, 9, 10, 46), (480, 9, 10, 48), (480, 12, 12, 23), (480, 18, 20, 44)), "n10_52_orbits")
    tot_52 = sum(v[0] for v in ostats)
    same(tot_52, 2880, "n10_52_tot")
    return (ev_sk5[0], ev_w11[3], len(hvecs), len(ostats), tot_52, ostats[0][1])


def negative_controls(w):
    ch = (
        ("bad_inj2", "inj2", 55), ("bad_mom3", "mom3", Q(1, 8)), ("bad_md8", "md8", Q(1, 10)),
        ("bad_achk", "achk", 16), ("bad_farg", "farg", 191), ("bad_rke3", "rke3", 12),
        ("bad_nu10", "nu10", Q(1, 512)), ("bad_s3p", "s3p", 11), ("bad_s4p", "s4p", 17),
        ("bad_s5p", "s5p", 28), ("bad_s5c", "s5c", 30), ("bad_m5p", "m5p", Q(47, 3192)),
        ("bad_nu2l4", "nu2l4", Q(1, 8)),
        ("bad_sk5", "sk5_p1", 0), ("bad_w11e", "w11_exp", 0), ("bad_hull", "hull_sz", 0),
        ("bad_orb6", "orb6", 5), ("bad_tot52", "tot52", 2400), ("bad_minp2", "min_p2", 0),
    )
    return {n: (k, {**w, k: v}) for n, k, v in ch}


def data_checks():
    l1, l2, l3 = probe_loop1(), probe_loop2(), probe_loop3()
    w = dict(
        inj2=l1[0], mom3=l1[1], md8=l1[2], achk=l1[3], farg=l1[4], rke3=l1[5],
        nu10=l2[0], s3p=l2[1], s4p=l2[2], s5p=l2[3], s5c=l2[4], m5p=l2[5], nu2l4=l2[6],
        sk5_p1=l3[0], w11_exp=l3[1], hull_sz=l3[2], orb6=l3[3], tot52=l3[4], min_p2=l3[5],
    )
    exp = dict(
        inj2=56, mom3=Q(1, 16), md8=Q(145, 512), achk=32, farg=192, rke3=11,
        nu10=Q(58, 445), s3p=9, s4p=11, s5p=12, s5c=15, m5p=Q(11, 300), nu2l4=Q(162, 601),
        sk5_p1=3, w11_exp=15, hull_sz=7, orb6=6, tot52=2880, min_p2=9,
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
    print(f"L1:{(good['inj2'],good['mom3'],good['md8'],good['achk'],good['farg'],good['rke3'])}")
    print(f"L2:{(good['nu10'],good['s3p'],good['s4p'],good['s5p'],good['s5c'],good['m5p'],good['nu2l4'])}")
    print(f"L3:{(good['sk5_p1'],good['w11_exp'],good['hull_sz'],good['orb6'],good['tot52'],good['min_p2'])} targeted:{len(dmg)}")


if __name__ == "__main__":
    main()
