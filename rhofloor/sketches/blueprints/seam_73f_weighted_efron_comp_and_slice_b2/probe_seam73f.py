"""Exact finite replays for Seam 73F. No project dependencies."""
from fractions import Fraction as F
from itertools import combinations


def equal(a, b, w):
    if a != b:
        raise ArithmeticError((w, a, b))


def require(t, w):
    if not t:
        raise ArithmeticError(w)


def bit(x, j):
    return (x >> j) & 1


def parity(x):
    return x.bit_count() & 1


def maj3_bit(a, b, c):
    return 1 if (a + b + c) >= 2 else 0


def p_add(a, b):
    return [(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0)) for i in range(max(len(a), len(b)))]


def p_scale(c, a):
    return [c * x for x in a]


def p_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def mat_op(a, b, sgn):
    return [[a[i][j] + sgn * b[i][j] for j in range(len(a))] for i in range(len(a))]


def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(a))) for j in range(len(a))] for i in range(len(a))]


def mat_t(a):
    return [[a[j][i] for j in range(len(a))] for i in range(len(a))]


def mat_scale(c, a):
    return [[c * x for x in row] for row in a]


def mat_tr(a):
    return sum(a[i][i] for i in range(len(a)))


def es_weights_pm1(ms, fn):
    n = len(ms)
    ps = [(F(1) + m) / 2 for m in ms]
    t_vec = []
    for mask in range(1 << n):
        pr = F(1)
        for i in range(n):
            pr *= ps[i] if bit(mask, i) else (F(1) - ps[i])
        t_vec.append(pr * fn(mask))
    for i in range(n):
        step, pi, qi = 1 << i, ps[i], F(1) - ps[i]
        nxt = [F(0)] * (1 << n)
        for base in range(1 << n):
            if not (base & step):
                a0, a1 = t_vec[base], t_vec[base + step]
                nxt[base], nxt[base + step] = a0 + a1, (-pi) * a0 + qi * a1
        t_vec = nxt
    es = [F(0)] * (n + 1)
    for sm in range(1 << n):
        den = F(1)
        for i in range(n):
            if bit(sm, i):
                den *= ps[i] * (F(1) - ps[i])
        es[sm.bit_count()] += (t_vec[sm] * t_vec[sm]) / den
    return es


def maj3_exp_tail(w):
    u = [F(1), F(-3)]
    u2 = p_mul(u, u)
    u3 = p_mul(u2, u)
    lhs = p_scale(F(6), u3)
    inner = p_add(p_add(p_scale(F(3), u2), p_mul([F(0), F(3)], u)), [F(0), F(0), F(1)])
    rhs = p_mul([F(2), F(-9)], inner)
    diff = p_add(lhs, p_scale(F(-1), rhs))
    equal(diff, [F(0), F(3), F(-11), F(9)], "poly")
    b0, b1, b2 = diff[1], 2 * diff[1] + diff[2] / 6, diff[1] + diff[2] / 6 + diff[3] / 36
    equal((b0, b1, b2), (F(3), F(25, 6), F(17, 12)), "bern")
    require(min(b0, b1, b2) > 0, "bern>0")

    grid = (F(-1), F(-1, 2), F(0), F(1, 2), F(1))
    min_gap = F(10)
    for m1 in grid:
        for m2 in grid:
            for m3 in grid:
                a1, a2, a3 = F(1) - m1, F(1) - m2, F(1) - m3
                b1g, b2g, b3g = F(1) + m1, F(1) + m2, F(1) + m3
                mv = (m1 + m2 + m3 - m1 * m2 * m3) / 2
                equal(4 * (F(1) - mv), 2 * a1 * a2 + a1 * b2g * a3 + b1g * a2 * a3, "fac-")
                equal(4 * (F(1) + mv), 2 * b1g * b2g + b1g * a2 * b3g + a1 * b2g * b3g, "fac+")
                gap = 16 * (F(1) - mv * mv) - 4 * (F(1) - m1 * m1) * (F(1) - m2 * m2)
                require(gap >= 0, "phi2")
                if gap < min_gap:
                    min_gap = gap
    equal(min_gap, F(0), "phi0")

    ms = (F(1, 3), F(-1, 2), F(1, 5), F(2, 3), F(0), F(-1, 3), F(1, 2), F(-2, 5), F(1, 4))

    def eval_m32(mask):
        return 2 * maj3_bit(
            maj3_bit(bit(mask, 0), bit(mask, 1), bit(mask, 2)),
            maj3_bit(bit(mask, 3), bit(mask, 4), bit(mask, 5)),
            maj3_bit(bit(mask, 6), bit(mask, 7), bit(mask, 8)),
        ) - 1

    es9 = es_weights_pm1(ms, eval_m32)
    equal((len(es9), sum(es9)), (10, F(1)), "MAJ3^2 Parseval")
    rho2 = F(29, 27)
    g2_direct = sum(es9[j] * (rho2 ** j) for j in range(10))

    def d_gate(m_list, d_list):
        m1, m2, m3 = m_list
        d1, d2, d3 = d_list
        mv = (m1 + m2 + m3 - m1 * m2 * m3) / 2
        dv = (
            (F(1) - m2 * m3) * d1 / 2
            + (F(1) - m1 * m3) * d2 / 2
            + (F(1) - m1 * m2) * d3 / 2
            + (d1 * d2 + d1 * d3 + d2 * d3 + d1 * d2 * d3) / 4
        )
        return mv, dv

    r0 = rho2 - F(1)
    c_ms, c_ds = [], []
    for blk in range(3):
        sub_m = ms[3 * blk:3 * blk + 3]
        sub_d = [r0 * (F(1) - m * m) for m in sub_m]
        mv, dv = d_gate(sub_m, sub_d)
        c_ms.append(mv)
        c_ds.append(dv)
    m_root, d_root = d_gate(c_ms, c_ds)
    equal(F(1) + d_root, g2_direct, "D_v")
    require(g2_direct < F(4, 3), "G2<4/3")
    require(9 * d_root * d_root < F(1) - m_root * m_root, "D<phi/3")

    ms6 = (F(1, 2), F(-1, 3), F(2, 5), F(-1, 4), F(1, 3), F(1, 5))

    def eval_m3_par2(mask):
        return 2 * maj3_bit(bit(mask, 0) ^ bit(mask, 1), bit(mask, 2) ^ bit(mask, 3), bit(mask, 4) ^ bit(mask, 5)) - 1

    es6 = es_weights_pm1(ms6, eval_m3_par2)
    equal((len(es6), sum(es6)), (7, F(1)), "MAJ3 o PAR2 Parseval")
    eps_mix = F(1, 54)
    g_mix = sum(es6[j] * ((F(1) + eps_mix) ** j) for j in range(7))
    for blk in range(3):
        a0 = F(1) - ms6[2 * blk] ** 2
        a1 = F(1) - ms6[2 * blk + 1] ** 2
        d_par = (F(1) + eps_mix * a0) * (F(1) + eps_mix * a1) - F(1)
        phi_sq = F(1) - (ms6[2 * blk] * ms6[2 * blk + 1]) ** 2
        require(d_par * d_par < (6 * eps_mix) ** 2 * phi_sq, "PAR2 leaf D bound")
    require(g_mix < F(4, 3), "MAJ3 o PAR2 tail < 4/3")

    def cert_v(num, den, base, p_num, p_den, gt):
        q = 3 * den - 4 * num
        lhs_p, rhs_p = p_num ** num, (p_den ** num) * (base ** q)
        require(lhs_p < rhs_p if gt else lhs_p > rhs_p, ("cert_v", num, den))

    cert_v(141, 200, 5, 3, 2, True)
    cert_v(353, 500, 5, 3, 2, False)
    cert_v(9, 13, 5, 3, 2, True)
    cert_v(341, 500, 45, 9, 2, True)
    cert_v(683, 1000, 45, 9, 2, False)
    cert_v(2, 3, 45, 9, 2, True)

    w["maj3_exp_tail"] = (b1, b2, d_root, g2_direct, g_mix)


def weighted_khrap_ro_bins(w):
    def infs_01(ps, fn):
        n = len(ps)
        probs = []
        vals = []
        for m in range(1 << n):
            pr = F(1)
            for i in range(n):
                pr *= ps[i] if bit(m, i) else (F(1) - ps[i])
            probs.append(pr)
            vals.append(fn(m))
        mean = sum(probs[m] * vals[m] for m in range(1 << n))
        out = []
        for i in range(n):
            tot = F(0)
            for m in range(1 << n):
                if vals[m] != vals[m ^ (1 << i)]:
                    flip_p = ps[i] if not bit(m, i) else (F(1) - ps[i])
                    tot += probs[m] * flip_p
            out.append(tot / 2)
        return mean, out

    ps3 = (F(1, 3), F(2, 5), F(3, 4))
    p_m3, inf_m3 = infs_01(ps3, lambda m: 1 if (bit(m, 0) + bit(m, 1) + bit(m, 2)) >= 2 else 0)
    var_m3 = p_m3 * (F(1) - p_m3)
    hs3 = (2, 2, 1)
    wkhrap = sum(inf_m3[i] * inf_m3[i] / hs3[i] for i in range(3))
    equal((var_m3, wkhrap), (F(899, 3600), F(323033, 12960000)), "weighted Khrap")
    require(wkhrap < var_m3, "weighted Khrap < Var")

    uv_grid = (F(0), F(1, 4), F(1, 2), F(3, 4), F(1))
    for u in uv_grid:
        for v in uv_grid:
            p1, p2 = u * u, v * v
            lhs_id = F(1) - p1 * p2 - (v * (F(1) - p1) + u * (F(1) - p2))
            rhs_id = (F(1) - u) * (F(1) - v) * (F(1) - u * v)
            equal(lhs_id, rhs_id, "RO cubic identity")
            require(rhs_id >= 0, "RO identity >= 0")

    ps4 = (F(1, 3), F(2, 5), F(3, 4), F(1, 5))
    p_ro, inf_ro = infs_01(ps4, lambda m: ((bit(m, 0) & bit(m, 1)) | bit(m, 2)) & bit(m, 3))
    i_ro = sum(inf_ro)
    var_ro = p_ro * (F(1) - p_ro)
    equal((p_ro, i_ro), (F(47, 300), F(2993, 18000)), "RO4 exact")
    require(i_ro ** 3 < var_ro ** 2, "RO4 I^3 < (s/4) Var^2")

    v_w, x_w, d_w = F(7, 12), F(7, 24), F(7, 24)
    v_unbin = (F(3) - d_w) / 4
    sing_exp = (v_w + d_w - F(1)) / 2
    rel_shift = d_w - x_w
    v_bin = (F(3) - rel_shift) / 4
    equal((v_unbin, sing_exp, v_bin), (F(65, 96), F(-1, 16), F(3, 4)), "bin-retained jump")
    require(sing_exp < 0, "sing neg")
    require(v_bin > v_unbin, "bin gain strict")

    def f_pm_same(mask):
        return parity(mask) ^ maj3_bit(
            maj3_bit(bit(mask, 0), bit(mask, 1), bit(mask, 2)),
            maj3_bit(bit(mask, 3), bit(mask, 4), bit(mask, 5)),
            maj3_bit(bit(mask, 6), bit(mask, 7), bit(mask, 8)),
        )

    flips_pm = [0] * 9
    for m in range(512):
        fm = f_pm_same(m)
        for i in range(9):
            if f_pm_same(m ^ (1 << i)) != fm:
                flips_pm[i] += 1
    infs_pm = [F(c, 512) for c in flips_pm]
    equal(infs_pm, [F(3, 4)] * 9, "PAR9^MAJ3^2 inf=3/4")
    h_pm = (26, 26, 22, 26, 26, 22, 22, 22, 20)
    equal(sum(h_pm), 212, "L=2(81+25)=212")
    w_energy_pm = sum(h_pm[i] * infs_pm[i] for i in range(9))
    equal(w_energy_pm, F(159), "h-energy = (3/4)L")

    w["weighted_khrap_ro"] = (wkhrap, i_ro, v_unbin, v_bin, w_energy_pm)


def slice_swap_inf(n, wt, fn):
    verts = [sum(1 << i for i in c) for c in combinations(range(n), wt)]
    tot = len(verts) * wt * (n - wt)
    flips = 0
    ones = 0
    for x in verts:
        fx = fn(x)
        ones += fx
        for i in range(n):
            if bit(x, i):
                for j in range(n):
                    if not bit(x, j):
                        if fn(x ^ (1 << i) ^ (1 << j)) != fx:
                            flips += 1
    return F(ones, len(verts)), F(n, 2) * F(flips, tot)


def cube_inf(n, fn):
    flips = 0
    for x in range(1 << n):
        fx = fn(x)
        for i in range(n):
            if fn(x ^ (1 << i)) != fx:
                flips += 1
    return F(flips, 1 << n)


def blk2_swap_inf(fn):
    va = [sum(1 << i for i in c) for c in combinations(range(4), 2)]
    vb = [sum(1 << (i + 4) for i in c) for c in combinations(range(4), 2)]
    verts = [a + b for a in va for b in vb]
    tot = len(verts) * 8
    flips = 0
    ones = 0
    for x in verts:
        fx = fn(x)
        ones += fx
        for off in (0, 4):
            for i in range(off, off + 4):
                if bit(x, i):
                    for j in range(off, off + 4):
                        if not bit(x, j):
                            if fn(x ^ (1 << i) ^ (1 << j)) != fx:
                                flips += 1
    return F(ones, len(verts)), F(4) * F(flips, tot)


def johnson_khrap_b2(w):
    a_d6, i_d6 = slice_swap_inf(6, 3, lambda x: bit(x, 0))
    equal((a_d6, i_d6), (F(1, 2), F(1)), "N=6 dictator sharp")

    def s3(x):
        c = x.bit_count()
        return (c >= 2) ^ (c >= 3) ^ (c >= 4)

    _, i_s3_sl = slice_swap_inf(6, 3, s3)
    i_s3_cu = cube_inf(6, s3)
    equal((i_s3_sl, i_s3_cu), (F(0), F(75, 16)), "S3 annihilated")

    def g6_dm(x):
        return (bit(x, 0) & (1 - bit(x, 1))) | (bit(x, 2) & bit(x, 3)) | ((1 - bit(x, 4)) & bit(x, 5))

    a_g6, i_g6 = slice_swap_inf(6, 3, g6_dm)
    equal(4 * a_g6 * (F(1) - a_g6) * 6 - i_g6 * i_g6, F(896, 225), "Johnson-Khrap G6 slack")

    verts6 = [sum(1 << i for i in c) for c in combinations(range(6), 3)]
    a_set, b_set = [x for x in verts6 if g6_dm(x) == 1], [x for x in verts6 if g6_dm(x) == 0]
    clauses = ((0, 1, 1, 0), (2, 1, 3, 1), (4, 0, 5, 1))
    leaf_a, leaf_b, leaf_e, total_pairs = [set() for _ in range(6)], [set() for _ in range(6)], [0] * 6, 0
    for x in a_set:
        c_idx = next(ci for ci, (i0, v0, i1, v1) in enumerate(clauses) if (bit(x, i0), bit(x, i1)) == (v0, v1))
        i0, v0, i1, v1 = clauses[c_idx]
        for y in b_set:
            if bit(y, i0) != v0:
                ell, li, lv = 2 * c_idx, i0, v0
            else:
                ell, li, lv = 2 * c_idx + 1, i1, v1
            equal((bit(x, li), bit(y, li)), (lv, 1 - lv), "KW sep")
            leaf_a[ell].add(x)
            leaf_b[ell].add(y)
            total_pairs += 1
            if (x ^ y).bit_count() == 2:
                leaf_e[ell] += 1
    equal(total_pairs, len(a_set) * len(b_set), "KW partition full")
    for ell in range(6):
        require(leaf_e[ell] * leaf_e[ell] < 9 * len(leaf_a[ell]) * len(leaf_b[ell]), "leaf JK bound")
    equal(F(6, 2) * F(2 * sum(leaf_e), 20 * 9), i_g6, "edge sum exact")

    _, i_d8 = blk2_swap_inf(lambda x: bit(x, 0))
    _, i_h4_a = blk2_swap_inf(lambda x: (x & 15).bit_count() & 1)
    equal((i_d8, i_h4_a), (F(1), F(0)), "t=2 dictator & kill")

    def g4(x):
        return (bit(x, 0) & bit(x, 1)) | bit(x, 2)

    def g4_xor_sym(x):
        c = x.bit_count()
        return g4(x) ^ ((c >= 2) ^ (c >= 3))

    def avg_swap4(fn):
        tot = F(0)
        for wt in (1, 2, 3):
            p_wt = F(len(list(combinations(range(4), wt))), 16)
            _, isw = slice_swap_inf(4, wt, fn)
            tot += p_wt * isw
        return tot

    isw_g4 = avg_swap4(g4)
    isw_g4_sym = avg_swap4(g4_xor_sym)
    ic_g4 = cube_inf(4, g4)
    equal((isw_g4, cube_inf(4, g4_xor_sym)), (isw_g4_sym, F(2)), "sym XOR invariant")
    equal(6 * ic_g4 - isw_g4, F(55, 8), "I_swap < 6 I_cube")

    w["johnson_khrap"] = (i_s3_cu, a_g6, i_g6, sum(leaf_e), isw_g4)


def halfslice_monotone_barrier(w):
    def h3(x):
        c = (x & 7).bit_count()
        return (c >= 1) ^ (c >= 2) ^ (c >= 3)

    a_h3, i_h3 = slice_swap_inf(6, 3, h3)
    equal((a_h3, i_h3), (F(1, 2), F(9, 5)), "H3 exact 9/5")

    def g_mon(x):
        c = x.bit_count()
        if c > 3:
            return 1
        if c < 3:
            return 0
        return (x & 7).bit_count() & 1

    for x in range(64):
        for j in range(6):
            require(g_mon(x) <= g_mon(x | (1 << j)), "G_H monotone")
    a_gm, i_gm = slice_swap_inf(6, 3, g_mon)
    ic_gm = cube_inf(6, g_mon)
    equal((a_gm, i_gm, ic_gm), (F(1, 2), F(9, 5), F(15, 8)), "monotone slice sep")

    def h4_trans(x):
        c = (x & 0x33).bit_count()
        return (c >= 1) ^ (c >= 2) ^ (c >= 3) ^ (c >= 4)

    a_ht, i_ht = blk2_swap_inf(h4_trans)
    equal((a_ht, i_ht), (F(4, 9), F(8, 3)), "t=2 transverse 8/3")

    i_n16 = F(16 * 16, 4 * 15)
    equal(i_n16, F(64, 15), "N=16 closed form")
    require(i_n16 > F(4), "exceeds sqrt(16)")
    require(i_n16 * i_n16 > F(18), "L>=19")

    w["halfslice_barrier"] = (i_h3, ic_gm, i_ht, i_n16)


def stop_mpo_and_rank1_qch(w):
    a5_classes = (1, 15, 20, 12, 12)
    equal(sum(a5_classes), 60, "|A_5|=60")
    normal_orders = set()
    for mask in range(1, 1 << 5):
        if not (mask & 1):
            continue
        s = sum(a5_classes[i] for i in range(5) if bit(mask, i))
        if 60 % s == 0:
            normal_orders.add(s)
    equal(sorted(normal_orders), [1, 60], "A5 simple")
    s5_classes = (1, 10, 15, 20, 20, 24, 30)
    equal((sum(s5_classes), min(s5_classes[1:])), (120, 10), "S5 trivial center")

    def comp_p(p, q):
        return tuple(p[q[i]] for i in range(5))

    p_a, p_b, p_ai, p_bi = (1, 2, 0, 3, 4), (1, 3, 2, 0, 4), (2, 0, 1, 3, 4), (3, 0, 2, 1, 4)
    require(comp_p(comp_p(p_a, p_b), comp_p(p_ai, p_bi)) != (0, 1, 2, 3, 4), "A5 nonab")

    i2, r1, r3, s0 = [[F(1), F(0)], [F(0), F(1)]], [[F(0), F(-1)], [F(1), F(0)]], [[F(0), F(1)], [F(-1), F(0)]], [[F(1), F(0)], [F(0), F(-1)]]
    law_sym = ((F(1, 2), i2), (F(1, 4), r1), (F(1, 4), r3))
    law_asym = ((F(1, 4), i2), (F(1, 2), r1), (F(1, 4), s0))

    m_sym = [[F(0), F(0)], [F(0), F(0)]]
    for pr, u in law_sym:
        m_sym = mat_op(m_sym, mat_scale(pr, u), 1)
    equal(m_sym, [[F(1, 2), F(0)], [F(0), F(1, 2)]], "M_sym = (1/2)I")
    m_sym3 = mat_mul(mat_mul(m_sym, m_sym), m_sym)
    frob0_sym = mat_tr(mat_mul(mat_t(m_sym3), m_sym3))
    equal(frob0_sym, F(1, 32), "d_rho=2 attained at d=0")

    t_tilt = F(1, 2)

    def g3(x0, x1, y):
        return 1 if (y ^ (x0 & x1)) == 0 else -1

    bal = sum(g3(x0, x1, y) for x0 in (0, 1) for x1 in (0, 1) for y in (0, 1))
    equal((bal, g3(0, 0, 0), g3(1, 0, 0), g3(1, 0, 1), g3(1, 1, 0)), (0, 1, 1, -1, -1), "g3")
    off_ov = sum(F(1 + t_tilt * g3(0, 0, y), 8) * (1 if y == 0 else -1) for y in (0, 1))
    equal(off_ov, F(1, 8), "tilt")

    h4 = [[F(1 if not parity(x & y) else -1, 4) for y in range(4)] for x in range(4)]
    gram4 = mat_mul(h4, mat_t(h4))
    for i in range(4):
        for j in range(4):
            equal(gram4[i][j], F(1, 4) if i == j else F(0), "H4")
    nuc_h4 = F(4) * F(1, 2)
    equal(nuc_h4, F(2), "nuc")

    laws = (law_sym, law_asym, law_sym)
    ms = []
    for law in laws:
        mm = [[F(0), F(0)], [F(0), F(0)]]
        for pr, u in law:
            mm = mat_op(mm, mat_scale(pr, u), 1)
        ms.append(mm)

    w_proj = [[F(1), F(0)], [F(0), F(0)]]
    es_vec = [F(0)] * 4
    es_frob = [F(0)] * 4
    for sm in range(8):
        av, af = w_proj, i2
        for idx in (2, 1, 0):
            mm = ms[idx]
            if bit(sm, idx):
                nv = [[F(0), F(0)], [F(0), F(0)]]
                nf = [[F(0), F(0)], [F(0), F(0)]]
                for pr, u in laws[idx]:
                    dd = mat_op(u, mm, -1)
                    nv = mat_op(nv, mat_scale(pr, mat_mul(mat_mul(dd, av), mat_t(dd))), 1)
                    nf = mat_op(nf, mat_scale(pr, mat_mul(mat_mul(dd, af), mat_t(dd))), 1)
                av, af = nv, nf
            else:
                av = mat_mul(mat_mul(mm, av), mat_t(mm))
                af = mat_mul(mat_mul(mm, af), mat_t(mm))
        es_vec[sm.bit_count()] += mat_tr(av)
        es_frob[sm.bit_count()] += mat_tr(af)

    equal(tuple(es_vec), (F(1, 32), F(3, 16), F(13, 32), F(3, 8)), "D4 rank-1 ES")
    equal(tuple(es_frob), (F(3, 64), F(23, 64), F(57, 64), F(45, 64)), "D4 Frob ES")
    equal((sum(es_vec), sum(es_frob)), (F(1), F(2)), "rank-1 vs d_rho Parseval")

    b_old = F(4) * (F(7, 16) ** 4)
    b_opt = F(9) * (F(1, 3) ** 4)
    equal((b_old, b_opt), (F(2401, 16384), F(1, 9)), "opt alpha beats 1/4")
    require(b_opt < b_old, "1/9 < 2401/16384")

    w["stop_mpo_rank1"] = (frob0_sym, off_ov, nuc_h4, es_vec[0] + es_vec[1], b_old, b_opt)


REFERENCE = {
    "maj3_exp_tail": (
        F(25, 6),
        F(17, 12),
        F(47214363746022641, 292822943423500800),
        F(340037307169523441, 292822943423500800),
        F(520673155157033, 495898225920000),
    ),
    "weighted_khrap_ro": (F(323033, 12960000), F(2993, 18000), F(65, 96), F(3, 4), F(159)),
    "johnson_khrap": (F(75, 16), F(3, 5), F(4, 3), 40, F(5, 8)),
    "halfslice_barrier": (F(9, 5), F(15, 8), F(8, 3), F(64, 15)),
    "stop_mpo_rank1": (F(1, 32), F(1, 8), F(2), F(7, 32), F(2401, 16384), F(1, 9)),
}


def witness():
    r = {}
    for fn in (maj3_exp_tail, weighted_khrap_ro_bins, johnson_khrap_b2, halfslice_monotone_barrier, stop_mpo_and_rank1_qch):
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
    print("73F exact replay")
    print("1  MAJ3^t exp-tail: Bernstein=(3,25/6,17/12); G2(29/27)<=4/3; v_MAJ3>0.705>9/13; v_mix>0.682>2/3")
    print("2  WKhrap 323033/12960000<=899/3600; RO4 I=2993/18000; bin-68F 65/96->3/4; PAR9^MAJ3^2 E_h=159")
    print("3  Johnson-Khrap: dict=1; S3 75/16->0; G6 I=4/3 (40 edges); t=2 dict=1,H4=0; swap=5/8")
    print("4  Barriers: H3=9/5; monotone G_H I_sl=9/5 vs I_cu=15/8; t=2 trans=8/3; N=16 64/15>4")
    print("5  STOP 72W.mpo->73F.qchannel: A5 simple, d0=1/32, tilt=1/8, ||H4||*=2; Rank-1 D4=7/32, 1/9<2401/16384")
    print("named damages", len(damages))


if __name__ == "__main__":
    main()
