"""Exact rational finite replays for Seam 74F. Zero external dependencies."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def equal(a, b, w):
    if a != b:
        raise ArithmeticError((w, a, b))


def require(t, w):
    if not t:
        raise ArithmeticError(w)


def pos_list(slacks):
    equal(sum(1 for s in (F(-1), F(0), F(1), F(2)) + slacks if s <= 0), 2, "pos")


def bit(x, j):
    return (x >> j) & 1


def maj3_bit(a, b, c):
    return 1 if (a + b + c) >= 2 else 0


def poly2_add(a, b):
    out = dict(a)
    for k, v in b.items():
        nv = out.get(k, F(0)) + v
        if nv == 0:
            out.pop(k, None)
        else:
            out[k] = nv
    return out


def poly2_mul(a, b):
    out = {}
    for (i1, j1), v1 in a.items():
        for (i2, j2), v2 in b.items():
            k = (i1 + i2, j1 + j2)
            nv = out.get(k, F(0)) + v1 * v2
            if nv == 0:
                out.pop(k, None)
            else:
                out[k] = nv
    return out


def es_transform(ps, fn):
    n = len(ps)
    tv = []
    for mask in range(1 << n):
        pr = F(1)
        for i in range(n):
            pr *= ps[i] if bit(mask, i) else (F(1) - ps[i])
        tv.append(pr * F(fn(mask)))
    for i in range(n):
        step, pi, qi = 1 << i, ps[i], F(1) - ps[i]
        nxt = [F(0)] * (1 << n)
        for base in range(1 << n):
            if not (base & step):
                a0, a1 = tv[base], tv[base + step]
                nxt[base], nxt[base + step] = a0 + a1, (-pi) * a0 + qi * a1
        tv = nxt
    es = [F(0)] * (n + 1)
    for sm in range(1 << n):
        den = F(1)
        for i in range(n):
            if bit(sm, i):
                den *= ps[i] * (F(1) - ps[i])
        es[sm.bit_count()] += (tv[sm] * tv[sm]) / den
    return es, tv


def all_matchings(items):
    if not items:
        return [()]
    first = items[0]
    out = []
    for i in range(1, len(items)):
        pair = (first, items[i])
        rest = items[1:i] + items[i + 1:]
        for sub in all_matchings(rest):
            out.append((pair,) + sub)
    return out


def equal_block_inf(n, blks, fn):
    b = n // len(blks)
    choices = [tuple(combinations(blk, b // 2)) for blk in blks]
    sts = (0,)
    for ch in choices:
        sts = tuple(s + sum(1 << i for i in sub) for s in sts for sub in ch)
    flips = 0
    tot = 0
    for p in sts:
        vp = fn(p)
        for blk in blks:
            for i in blk:
                if bit(p, i):
                    for j in blk:
                        if not bit(p, j):
                            tot += 1
                            if vp != fn(p ^ (1 << i) ^ (1 << j)):
                                flips += 1
    return F(n, 2) * F(flips, tot)


def ro_exp_tail(w):
    alg_vals = []
    for u in (F(0), F(1, 3), F(1, 2), F(1)):
        for v in (F(0), F(1, 5), F(1, 2), F(1)):
            xv, dv = u * u, v * v
            lhs = (u ** 3 + F(3, 2) * u * dv + v ** 3) ** 2 - (xv + dv) ** 3
            rhs = u * (v ** 3) * (2 * xv + 3 * dv - F(3, 4) * u * v)
            equal(lhs, rhs, "alg-3/2")
            alg_vals.append(rhs)
    equal(min(alg_vals), F(0), "alg-min0")

    one, neg1 = {(0, 0): F(1)}, {(0, 0): F(-1)}
    mu = poly2_add(one, {(1, 0): F(-1)})
    nu = poly2_add(one, {(0, 1): F(-1)})
    mu2, nu2 = poly2_mul(mu, mu), poly2_mul(nu, nu)
    q_pol = poly2_add(one, poly2_mul(neg1, poly2_mul(mu2, nu2)))
    a_num = poly2_add(one, poly2_mul(neg1, mu2))
    b_num = poly2_add(one, poly2_mul(neg1, nu2))
    h_num = poly2_add(
        poly2_add(
            poly2_mul({(0, 0): F(6)}, poly2_mul(q_pol, poly2_add(poly2_mul(nu, a_num), poly2_mul(mu, b_num)))),
            poly2_mul(q_pol, poly2_add(a_num, b_num)),
        ),
        poly2_add(poly2_mul(a_num, a_num), poly2_mul(b_num, b_num)),
    )
    diff_pol = poly2_add(poly2_mul({(0, 0): F(8)}, poly2_mul(q_pol, q_pol)), poly2_mul(neg1, h_num))
    equal((min(i for i, _ in diff_pol), min(j for _, j in diff_pol)), (1, 1), "xy-div")
    r_pol = {(i - 1, j - 1): val for (i, j), val in diff_pol.items()}
    equal((r_pol[(0, 0)], r_pol[(1, 1)], r_pol[(2, 2)], r_pol[(3, 3)]), (F(8), F(82), F(80), F(8)), "R-diag")

    min_bern = min(
        sum(
            coeff * F(comb(a, i), comb(8, i)) * F(comb(c, j), comb(8, j))
            for (i, j), coeff in r_pol.items()
        )
        for a in range(9)
        for c in range(9)
    )
    equal(min_bern, F(125, 1568), "R-bern88")

    napkin_lo = F(6) * F(80, 81) * F(8, 9) - F(4) * (F(10, 9) ** 2)
    equal(napkin_lo, F(80, 243), "napkin-lo")
    rtt_vals = []
    for tv in (F(1, 3), F(1, 2), F(2, 3), F(4, 5), F(1)):
        uv = 3 * tv - 2
        rtt = 6 * (1 - tv ** 4) * (1 - tv ** 2) + 2 * ((1 + tv) ** 2) * (tv ** 4 + tv ** 2 - 1)
        sos_u = (
            350 + 150 * ((1 + uv) ** 2) + 736 * (uv ** 2) + 1724 * (uv ** 2) * (1 + uv)
            + 474 * (uv ** 4) + 108 * (uv ** 4) * (1 + uv) + 8 * (uv ** 6)
        )
        equal(729 * rtt, sos_u, "729-Rtt")
        rtt_vals.append(rtt)
    equal(min(rtt_vals) - F(350, 729), F(50, 243), "min-Rtt-grid")

    equal((5 ** 4) - (2 ** 9), 113, "5^4-2^9")
    c0, rt_c0 = F(1, 400), F(1, 20)
    equal(rt_c0 * rt_c0, c0, "sqrt-c0")
    quad_budget = 15 * c0 + 8 * c0 * rt_c0
    lin_floor = napkin_lo / 8
    equal((quad_budget, lin_floor, lin_floor - quad_budget), (F(77, 2000), F(10, 243), F(1289, 486000)), "c0-gap")

    ps7 = (F(2, 5), F(1, 3), F(3, 4), F(1, 5), F(2, 3), F(3, 5), F(1, 4))
    eval_t7 = lambda m: ((bit(m, 0) & (1 - bit(m, 1))) | (1 - (bit(m, 2) & (bit(m, 3) | (1 - bit(m, 4)))))) & ((1 - bit(m, 5)) | bit(m, 6))
    es7, _ = es_transform(ps7, eval_t7)
    eps7 = F(1, 800)
    p7_bf = sum(es7)
    equal(es7[0], p7_bf * p7_bf, "W0=p^2")
    d7_bf = sum((((1 + eps7) ** j) - 1) * es7[j] for j in range(1, 8))

    lf = [(1, p, eps7 * p * (1 - p)) for p in ps7]
    g_not = lambda c: (c[0], 1 - c[1], c[2])
    g_and = lambda c1, c2: (c1[0] + c2[0], c1[1] * c2[1], c2[1] * c1[2] + c1[1] * c2[2] + c1[2] * c2[2])
    g_or = lambda c1, c2: (c1[0] + c2[0], 1 - (1 - c1[1]) * (1 - c2[1]), (1 - c2[1]) * c1[2] + (1 - c1[1]) * c2[2] + c1[2] * c2[2])

    na = g_and(lf[0], g_not(lf[1]))
    nb = g_or(lf[3], g_not(lf[4]))
    nc = g_not(g_and(lf[2], nb))
    nd = g_or(na, nc)
    ne = g_or(g_not(lf[5]), lf[6])
    nf = g_and(nd, ne)
    nodes = (na, nb, nc, nd, ne, nf)
    equal(nf, (7, p7_bf, d7_bf), "tree-excess")
    equal(tuple(nd_v[0] for nd_v in nodes), (2, 2, 3, 5, 2, 7), "node-sizes")
    vqs = tuple(pv * (1 - pv) for _, pv, _ in nodes)
    equal(sum(sv * vq for (sv, _, _), vq in zip(nodes, vqs)), F(169637537, 36000000), "node-var-sum")
    psi_slacks = tuple((eps7 ** 12) * (F(sv) ** 4) * (vq ** 9) - (dv ** 12) for (sv, _, dv), vq in zip(nodes, vqs))

    ps6 = (F(1, 3), F(2, 5), F(1, 4), F(3, 5), F(1, 2), F(2, 3))
    eval_t3_p2 = lambda m: ((bit(m, 0) ^ bit(m, 1)) & (bit(m, 2) ^ bit(m, 3))) | (1 - (bit(m, 4) ^ bit(m, 5)))
    es6, _ = es_transform(ps6, eval_t3_p2)
    eps6 = F(1, 3200)
    p6_bf = sum(es6)
    vq6 = p6_bf * (1 - p6_bf)
    d6_bf = sum((((1 + eps6) ** j) - 1) * es6[j] for j in range(1, 7))
    equal((p6_bf, vq6, d6_bf), (F(377, 600), F(84071, 360000), F(204572400577798432009, 1132462080000000000000000)), "T3oPAR2-exact")
    pos_list(psi_slacks + (((4 * eps6) ** 12) * (F(3) ** 4) * (vq6 ** 9) - (d6_bf ** 12),))

    v_ro = F(3, 1) / (F(4, 1) + F(1, 3))
    v_ro_par = F(3, 1) / (F(4, 1) + F(4, 9))
    equal((v_ro, v_ro_par, v_ro - v_ro_par, v_ro_par - F(2, 3)), (F(9, 13), F(27, 40), F(9, 520), F(1, 120)), "v-gaps")

    w["ro_exp_tail"] = (min_bern, quad_budget, p7_bf, d7_bf, v_ro, v_ro_par)


def unequal_jk_venn_b2(w):
    blks = ((0, 1, 2, 3, 4), (5, 6), (7,))
    sq_w = (2, 1, 0)
    equal(tuple(w_q * (len(b_q) - w_q) for b_q, w_q in zip(blks, (1, 1, 1))), (4, 1, 0), "wq(bq-wq)")
    sts = tuple((1 << i0) + (1 << i1) + (1 << 7) for i0 in blks[0] for i1 in blks[1])
    equal(len(sts), 10, "|S_uneq|=10")

    def i_uneq(fn):
        tot = F(0)
        for q in (0, 1):
            blk = blks[q]
            flips = 0
            pairs = 0
            for p in sts:
                vp = fn(p)
                for i in blk:
                    if bit(p, i):
                        for j in blk:
                            if not bit(p, j):
                                pairs += 1
                                if vp != fn(p ^ (1 << i) ^ (1 << j)):
                                    flips += 1
            tot += F(sq_w[q]) * F(flips, pairs)
        return tot

    d0 = i_uneq(lambda p: bit(p, 0))
    d5 = i_uneq(lambda p: bit(p, 5))
    d7 = i_uneq(lambda p: bit(p, 7))
    equal((d0, d5, d7), (F(4, 5), F(1), F(0)), "uneq-dicts")
    equal((d0 * d0, (d0 + d5) ** 2), (4 * F(1, 5) * F(4, 5), F(81, 25)), "uneq-sharp")

    eval_g8 = lambda p: (((bit(p, 0) | bit(p, 5)) & (1 - bit(p, 1))) | (bit(p, 2) & bit(p, 7)))
    a_set = [p for p in sts if eval_g8(p) == 1]
    b_set = [p for p in sts if eval_g8(p) == 0]
    rects = [(set(), set()) for _ in range(5)]
    for x in a_set:
        for y in b_set:
            ux = (bit(x, 0) | bit(x, 5)) & (1 - bit(x, 1))
            if ux == 1:
                ell = (0 if bit(x, 0) == 1 else 1) if (bit(y, 0) + bit(y, 5)) == 0 else 2
            else:
                ell = 3 if bit(y, 2) == 0 else 4
            rects[ell][0].add(x)
            rects[ell][1].add(y)
    equal(tuple((len(ra), len(rb)) for ra, rb in rects), ((2, 3), (3, 3), (5, 1), (1, 4), (0, 0)), "KW-5-rects")
    equal(sum(len(ra) * len(rb) for ra, rb in rects), len(a_set) * len(b_set), "KW-uneq-area")
    ig8 = i_uneq(eval_g8)
    al8 = F(len(a_set), len(sts))
    equal((al8, ig8, 4 * al8 * (1 - al8) * 5 - ig8 * ig8), (F(3, 5), F(7, 5), F(71, 25)), "G8-JK-slack")

    def eval_v8(p):
        c1 = (p & 15).bit_count()
        c2 = (p & 51).bit_count()
        return (c1 & 1) ^ ((1 if c1 >= 2 else 0) & (c2 & 1))

    v_sl = equal_block_inf(8, ((0, 1, 2, 3, 4, 5, 6, 7),), eval_v8)
    v_b1 = equal_block_inf(8, ((0, 1, 2, 3), (4, 5, 6, 7)), eval_v8)
    v_b2 = equal_block_inf(8, ((0, 1, 4, 5), (2, 3, 6, 7)), eval_v8)
    v_venn = equal_block_inf(8, ((0, 1), (2, 3), (4, 5), (6, 7)), eval_v8)
    equal((v_sl, v_b1, v_b2, v_venn), (F(76, 35), F(8, 3), F(8, 3), F(0)), "Venn-crush")

    w["unequal_jk_venn_b2"] = (d0, ig8, v_sl, v_b1, v_venn)


def randpart_crt_paley(w):
    p2_8 = tuple(((0,) + c, tuple(x for x in range(8) if x not in ((0,) + c))) for c in combinations(range(1, 8), 3))
    ms8 = all_matchings(tuple(range(8)))
    equal((len(p2_8), len(ms8)), (35, 105), "part-counts-8")

    h4b = lambda p: (bit(p, 0) + bit(p, 1) + bit(p, 2) + bit(p, 3)) & 1
    gasym = lambda p: (bit(p, 0) & bit(p, 1)) ^ bit(p, 2) ^ (bit(p, 3) | bit(p, 4))

    sl_h4 = equal_block_inf(8, (tuple(range(8)),), h4b)
    avg2_h4 = sum(equal_block_inf(8, pt, h4b) for pt in p2_8) / len(p2_8)
    avg4_h4 = sum(equal_block_inf(8, m, h4b) for m in ms8) / len(ms8)
    equal((sl_h4, avg2_h4, avg4_h4), (F(16, 7), F(16, 7), F(16, 7)), "H4-collapse")

    sl_ga = equal_block_inf(8, (tuple(range(8)),), gasym)
    avg2_ga = sum(equal_block_inf(8, pt, gasym) for pt in p2_8) / len(p2_8)
    avg4_ga = sum(equal_block_inf(8, m, gasym) for m in ms8) / len(ms8)
    equal((sl_ga, avg2_ga, avg4_ga), (F(9, 5), F(9, 5), F(9, 5)), "Gasym-collapse")

    ref_ms = [m0 + m1 for m0 in all_matchings((0, 1, 2, 3)) for m1 in all_matchings((4, 5, 6, 7))]
    equal(len(ref_ms), 9, "9-refs")
    pi0_ga = equal_block_inf(8, ((0, 1, 2, 3), (4, 5, 6, 7)), gasym)
    equal((pi0_ga, sum(equal_block_inf(8, m, gasym) for m in ref_ms) / 9), (F(4, 3), F(4, 3)), "M<=Pi")

    for pr in (3, 7, 11):
        qrs = {(x * x) % pr for x in range(1, pr)}
        for d in range(1, pr):
            td = sum(1 for x in range(pr) if ((x in qrs) != (((x + d) % pr) in qrs)))
            equal(td, (pr + 1) // 2, "Jacobsthal")

    def make_gmon(pr, qrs):
        def fn(p):
            wt = p.bit_count()
            if wt >= 5:
                return 1
            if wt <= 3:
                return 0
            return 1 if (sum(j for j in range(8) if bit(p, j)) % pr) in qrs else 0
        return fn

    gm3, gm7 = make_gmon(3, {1}), make_gmon(7, {1, 2, 4})
    ic_pair = []
    mon_viol = 0
    for fn in (gm3, gm7):
        flips = 0
        for p in range(256):
            v0 = fn(p)
            for i in range(8):
                if not bit(p, i):
                    v1 = fn(p + (1 << i))
                    if v0 > v1:
                        mon_viol += 1
                    if v0 != v1:
                        flips += 1
        ic_pair.append(F(flips, 128))
    equal((mon_viol, ic_pair[0], ic_pair[1]), (0, F(35, 16), F(35, 16)), "CRT-mon-inf")

    min_m_max = min(max(equal_block_inf(8, m, gm3), equal_block_inf(8, m, gm7)) for m in ms8)
    min_p2_max = min(max(equal_block_inf(8, pt, gm3), equal_block_inf(8, pt, gm7)) for pt in p2_8)
    sl_max = max(equal_block_inf(8, (tuple(range(8)),), gm3), equal_block_inf(8, (tuple(range(8)),), gm7))
    equal((min_m_max, min_p2_max, sl_max), (F(3, 2), F(37, 18), F(153, 70)), "CRT-evade")

    w["randpart_crt_paley"] = (avg4_h4, pi0_ga, ic_pair[0], min_m_max, min_p2_max)


def stop_shearer_mixed(w):
    u9 = (F(1, 2),) * 9

    def maj9_pm1(m):
        g0 = maj3_bit(bit(m, 0), bit(m, 1), bit(m, 2))
        g1 = maj3_bit(bit(m, 3), bit(m, 4), bit(m, 5))
        g2 = maj3_bit(bit(m, 6), bit(m, 7), bit(m, 8))
        return 1 if maj3_bit(g0, g1, g2) else -1

    pm9_pm1 = lambda m: (-maj9_pm1(m)) if (m.bit_count() & 1) else maj9_pm1(m)
    w_m9, _ = es_transform(u9, maj9_pm1)
    w_pm9, _ = es_transform(u9, pm9_pm1)
    equal(tuple(reversed(w_pm9)), tuple(w_m9), "deg-inv-9")
    tail_gt4 = sum(w_pm9[5:])
    equal((sum(w_pm9[:5]), tail_gt4), (F(37, 256), F(219, 256)), "pm9-tail")

    u3 = (F(1, 2),) * 3
    m3_pm1 = lambda m: 1 if maj3_bit(bit(m, 0), bit(m, 1), bit(m, 2)) else -1
    pm3_pm1 = lambda m: (-m3_pm1(m)) if (m.bit_count() & 1) else m3_pm1(m)
    w_pm3, _ = es_transform(u3, pm3_pm1)
    equal(tuple(w_pm3), (F(1, 4), F(0), F(3, 4), F(0)), "pm3-w")
    w_le1 = w_pm3[0] + w_pm3[1]
    h_le1 = w_le1 * 2
    equal((h_le1, h_le1 + 3 * (w_le1 * 2), w_pm3[2] + w_pm3[3]), (F(1, 2), F(2), F(3, 4)), "Shearer-D1")

    bags = (frozenset(range(9)), frozenset((0, 1, 2)), frozenset((3, 4, 5)), frozenset((6, 7, 8)))
    equal(sum(1 for j in range(1, 4) if bags[0] & bags[j]), 3, "v0-clique")
    b_idx = (1, 2, 4, 5, 7, 8)
    pu_deg = [F(0)] * 4
    for bm in range(64):
        base = sum((1 << bi) for k, bi in enumerate(b_idx) if bit(bm, k))
        vals = [F(pm9_pm1(base + (bit(um, 0) << 0) + (bit(um, 1) << 3) + (bit(um, 2) << 6))) for um in range(8)]
        for i in range(3):
            st = 1 << i
            for s in range(8):
                if not (s & st):
                    vals[s], vals[s + st] = (vals[s] + vals[s + st]) / 2, (vals[s] - vals[s + st]) / 2
        for s in range(8):
            pu_deg[s.bit_count()] += (vals[s] * vals[s]) / 64
    equal((tuple(pu_deg), pu_deg[2] + pu_deg[3]), ((F(1, 32), F(3, 32), F(15, 32), F(13, 32)), F(7, 8)), "PU-7/8")

    ps3_b = (F(2, 3), F(1, 4), F(5, 8))
    wb_m3, _ = es_transform(ps3_b, m3_pm1)
    wb_pm3, _ = es_transform(ps3_b, pm3_pm1)
    equal(sum(1 for k in range(4) if wb_pm3[k] == wb_m3[3 - k]), 0, "tilt-breaks-4")
    equal(wb_pm3[0], F(841, 2304), "biased-W0")
    ps3_c = (F(2, 3), F(2, 3), F(49, 50))
    wc_m3, _ = es_transform(ps3_c, m3_pm1)
    wc_pm3, _ = es_transform(ps3_c, pm3_pm1)
    equal((wc_pm3[0], wc_m3[3], wc_pm3[1] - wc_m3[2]), (F(784, 50625), F(784, 50625), F(28665, 50625)), "coinc-vs-break")

    w["stop_shearer_mixed"] = (tail_gt4, h_le1, pu_deg[2] + pu_deg[3], wb_pm3[0])


def samevar_z2_collapse(w):
    ms5 = (F(1, 4), F(-1, 3), F(1, 5), F(-1, 4), F(1, 3))
    ps5 = tuple((1 + m) / 2 for m in ms5)
    t5_fn = lambda m: ((bit(m, 0) & (1 - bit(m, 1))) | bit(m, 2)) & (bit(m, 3) | (1 - bit(m, 4)))
    z5_fn = lambda m: -1 if (m.bit_count() & 1) else 1

    exp_tz = F(0)
    for mask in range(32):
        pr = F(1)
        for i in range(5):
            pr *= ps5[i] if bit(mask, i) else (1 - ps5[i])
        exp_tz += pr * t5_fn(mask) * z5_fn(mask)

    w_t5, tv_t5 = es_transform(ps5, t5_fn)
    w_z5, tv_z5 = es_transform(ps5, z5_fn)
    low_ip = F(0)
    high_ip = F(0)
    for sm in range(32):
        den = F(1)
        for i in range(5):
            if bit(sm, i):
                den *= ps5[i] * (1 - ps5[i])
        term = (tv_t5[sm] * tv_z5[sm]) / den
        if sm.bit_count() <= 2:
            low_ip += term
        else:
            high_ip += term
    equal((exp_tz, low_ip + high_ip, low_ip), (F(-7, 180), F(-7, 180), F(7, 576)), "orth-split-5")
    cs_lo_gap = sum(w_t5[:3]) * sum(w_z5[:3]) - low_ip * low_ip
    cs_hi_gap = sum(w_t5[3:]) * sum(w_z5[3:]) - high_ip * high_ip
    equal((cs_lo_gap, cs_hi_gap), (F(118673, 82944000), F(217481, 9216000)), "CS-gaps")

    qch_cap = F(16)
    for m in ms5:
        qch_cap *= 1 - F(3, 4) * (1 - m * m)
    w_z5_le2 = sum(w_z5[:3])
    equal((w_z5_le2, qch_cap, qch_cap - w_z5_le2), (F(3, 800), F(2527, 57600), F(2311, 57600)), "Z5-qch-gap")

    exp_u5 = F(sum(t5_fn(mask) * z5_fn(mask) for mask in range(32)), 32)
    equal(exp_u5, F(-1, 32), "E_U[T5*Z5]")

    v_pm_ro = F(3, 1) / (F(4, 1) + F(1, 6))
    equal((v_pm_ro, v_pm_ro - F(9, 13)), (F(18, 25), F(9, 325)), "v_pm_RO=18/25")
    pos_list((cs_lo_gap, cs_hi_gap, (2 ** 179) - (3 ** 111), (3 ** 453) - (2 ** 717), (3 ** 353) - (2 ** 353) * (5 ** 88)))

    w["samevar_z2_collapse"] = (exp_tz, w_z5_le2, qch_cap, exp_u5, v_pm_ro)


REFERENCE = {
    "ro_exp_tail": (
        F(125, 1568),
        F(77, 2000),
        F(2453, 6000),
        F(57055343925120300246809, 117964800000000000000000000),
        F(9, 13),
        F(27, 40),
    ),
    "unequal_jk_venn_b2": (F(4, 5), F(7, 5), F(76, 35), F(8, 3), F(0)),
    "randpart_crt_paley": (F(16, 7), F(4, 3), F(35, 16), F(3, 2), F(37, 18)),
    "stop_shearer_mixed": (F(219, 256), F(1, 2), F(7, 8), F(841, 2304)),
    "samevar_z2_collapse": (F(-7, 180), F(3, 800), F(2527, 57600), F(-1, 32), F(18, 25)),
}


def witness():
    r = {}
    for fn in (ro_exp_tail, unequal_jk_venn_b2, randpart_crt_paley, stop_shearer_mixed, samevar_z2_collapse):
        fn(r)
    return r


def data_checks():
    rec = witness()
    tests = {k: (lambda obj, key=k: obj[key] == REFERENCE[key]) for k in REFERENCE}
    damages = {}
    for k, orig in rec.items():
        for i, val in enumerate(orig):
            alt = orig[:i] + (val + 1,) + orig[i + 1:]
            equal((type(alt), len(alt)), (tuple, len(orig)), "shape")
            damages[f"{k}-{i}"] = k, {**rec, k: alt}
    return rec, tests, damages


def main():
    rec, tests, damages = data_checks()
    equal(rec.keys(), REFERENCE.keys(), "obligations")
    for k, fn in tests.items():
        require(fn(rec), k)
    for lab, (k, damage) in damages.items():
        require(not tests[k](damage), lab)
    print("74F exact replay")
    print("1  All-RO exp-tail: Bern88=125/1568, 77/2000<10/243, T7 exact excess<=Psi, v_RO=9/13, v_RO_PAR=27/40>2/3")
    print("2  Unequal-JK & Venn B2: (5,2,1) dicts=(4/5,1,0) sharp, G8=7/5, Venn crushes (76/35,8/3)->0")
    print("3  RandPart & CRT-Paley: E_Pi[I_blk]==I_slice (16/7,9/5), monotone (p=3,7) I_cube=35/16, min max=3/2")
    print("4  STOP 73W.shearer->74F.mixedcomp: deg-inv W_>4=219/256, H_<=1=1/2 vs W_>1=3/4, PU>=2=7/8, tilt break")
    print("5  Same-var Z2 collapse: E_P=-7/180, W_<=2=3/800<=2527/57600, v_pm_RO=18/25, v_pm_MAJ3>0.716>v_MAJ3>9/13")
    print("named damages", len(damages))


if __name__ == "__main__":
    main()
