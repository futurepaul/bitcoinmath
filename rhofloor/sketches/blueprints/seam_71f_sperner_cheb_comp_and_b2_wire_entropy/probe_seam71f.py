"""Exact finite replays for Seam 71F. No project dependencies."""
from fractions import Fraction as F


def equal(actual, expected, where):
    if actual != expected:
        raise ArithmeticError((where, actual, expected))


def require(truth, where):
    if not truth:
        raise ArithmeticError(where)


def bit(x, j):
    return (x >> j) & 1


def parity(x):
    return x.bit_count() % 2


def comb_pos(n, r):
    num, den = 1, 1
    for j in range(1, r + 1):
        num *= n - r + j
        den *= j
    return num // den


def tribes_tilted_l2(w):
    g = (1, 1, -1, -1)
    t = F(3, 4)
    z = (1, -1, 1)
    rhos = tuple(tuple(F(1 + t * z[i] * g[x], 4) for x in range(4)) for i in range(3))
    for i in range(3):
        equal(sum(rhos[i]), F(1), "rho sum")
        equal((min(rhos[i]), max(rhos[i])), (F(1, 16), F(7, 16)), "rho extremes")

    def H_val(x0, x1, x2):
        sp = F(1) if (x0 == 3 and x1 == 0 and x2 == 3) else F(0)
        return sp + F(1, 2) * F((x0 & 1) * (x1 & 1) * (x2 & 1))

    full_l2 = sum(
        rhos[0][x0] * rhos[1][x1] * rhos[2][x2] * (H_val(x0, x1, x2) ** 2)
        for x0 in range(4) for x1 in range(4) for x2 in range(4)
    )

    def proj_sub(mask, x0, x1, x2):
        tot = F(0)
        for y0 in ((x0,) if bit(mask, 0) else range(4)):
            p0 = F(1) if bit(mask, 0) else rhos[0][y0]
            for y1 in ((x1,) if bit(mask, 1) else range(4)):
                p1 = F(1) if bit(mask, 1) else rhos[1][y1]
                for y2 in ((x2,) if bit(mask, 2) else range(4)):
                    p2 = F(1) if bit(mask, 2) else rhos[2][y2]
                    tot += p0 * p1 * p2 * H_val(y0, y1, y2)
        return tot

    es = {
        sm: tuple(
            sum((-1 if parity(sm ^ sub) else 1) * proj_sub(sub, x0, x1, x2) for sub in range(8) if (sub & sm) == sub)
            for x0 in range(4) for x1 in range(4) for x2 in range(4)
        )
        for sm in range(8)
    }

    weights = []
    p3 = tuple(
        rhos[0][x0] * rhos[1][x1] * rhos[2][x2]
        for x0 in range(4) for x1 in range(4) for x2 in range(4)
    )
    for m1 in range(8):
        for m2 in range(8):
            ip = sum(p3[idx] * es[m1][idx] * es[m2][idx] for idx in range(64))
            if m1 != m2:
                equal(ip, F(0), "ES ortho")
            else:
                weights.append(ip)
    equal(sum(weights), full_l2, "3-row Parseval")
    tail_3 = weights[3] + weights[5] + weights[6] + weights[7]

    cond_tail_2 = F(0)
    for x2 in range(4):
        sl = F(0)
        for x0 in range(4):
            for x1 in range(4):
                v01 = (
                    H_val(x0, x1, x2)
                    - sum(rhos[0][u0] * H_val(u0, x1, x2) for u0 in range(4))
                    - sum(rhos[1][u1] * H_val(x0, u1, x2) for u1 in range(4))
                    + sum(rhos[0][u0] * rhos[1][u1] * H_val(u0, u1, x2) for u0 in range(4) for u1 in range(4))
                )
                sl += rhos[0][x0] * rhos[1][x1] * v01 * v01
        cond_tail_2 += rhos[2][x2] * sl
    equal(cond_tail_2, weights[3] + weights[7], "cond tail subset")
    equal(tail_3 - cond_tail_2, F(65761, 8388608), "projection tail gap")

    def spike(x0, x1, x2):
        return F(1) if (x0 == 3 and x1 == 0 and x2 == 3) else F(0)

    sp_full = sum(
        rhos[0][x0] * rhos[1][x1] * rhos[2][x2] * spike(x0, x1, x2)
        for x0 in range(4) for x1 in range(4) for x2 in range(4)
    )
    sp_pin = max(
        sum(rhos[0][x0] * rhos[1][x1] * spike(x0, x1, w2) for x0 in range(4) for x1 in range(4))
        for w2 in range(4)
    )
    rescale = F(4) / (F(1) - t)
    equal((sp_full, rescale, sp_pin), (F(1, 4096), F(16), rescale * sp_full), "sharp p=1 rescaling")

    row_f = ((F(1, 2), F(2, 3)), (F(1, 2), F(1, 2)), (F(2, 5), F(1, 2)))
    q = tuple(rf[0] * rf[1] for rf in row_f)
    p_acc = (1 - q[0]) * (1 - q[1]) * (1 - q[2])
    equal((q, p_acc), ((F(1, 3), F(1, 4), F(1, 5)), F(2, 5)), "Tribes probs")

    pts = []
    for mask in range(64):
        pr = F(1)
        cl = []
        for u in range(3):
            b0, b1 = bit(mask, 2 * u), bit(mask, 2 * u + 1)
            pr *= (1 - row_f[u][0] if b0 else row_f[u][0]) * (1 - row_f[u][1] if b1 else row_f[u][1])
            cl.append(b0 | b1)
        pts.append((pr, tuple(cl)))
    equal(sum(p for p, _ in pts), F(1), "Tribes law")

    phi = {}
    for sm in range(8):
        vals = []
        for _, cl in pts:
            v = F(1)
            for u in range(3):
                v *= (F(cl[u]) - (1 - q[u])) if bit(sm, u) else (1 - q[u])
            vals.append(v)
        phi[sm] = tuple(vals)

    deg_w = [F(0)] * 4
    for s1 in range(8):
        for s2 in range(8):
            ip = sum(pts[idx][0] * phi[s1][idx] * phi[s2][idx] for idx in range(64))
            if s1 != s2:
                equal(ip, F(0), "Tribes ortho")
            else:
                cl_w = p_acc
                for u in range(3):
                    cl_w *= q[u] if bit(s1, u) else (1 - q[u])
                equal(ip, cl_w, "Tribes weight")
                deg_w[s1.bit_count()] += ip
    equal(sum(deg_w), p_acc, "Tribes norm^2")
    tail_gt2 = deg_w[3]
    linf_deg2 = F(1, 8)
    equal((tail_gt2, linf_deg2), (F(1, 150), F(75, 4) * tail_gt2), "Tribes tail & Linf ratio")

    for d0 in range(4):
        for _, cl in pts:
            zf = tuple(1 - c for c in cl)
            nc = sum(zf)
            ft = 1 if nc == 0 else 0
            bonf = 0
            for j in range(d0 + 1):
                ej = sum(
                    (zf[0] if bit(sub, 0) else 1) * (zf[1] if bit(sub, 1) else 1) * (zf[2] if bit(sub, 2) else 1)
                    for sub in range(8) if sub.bit_count() == j
                )
                bonf += ((-1) ** j) * ej
            rem = ((-1) ** (d0 + 1)) * comb_pos(nc - 1, d0) if nc >= d0 + 1 else 0
            equal(ft - bonf, rem, "Bonferroni identity")

    w["tribes"] = (cond_tail_2, tail_3, rescale, p_acc, tail_gt2, linf_deg2)


def sperner_cheb_sandwich(w):
    def P3(z):
        return (16 * (z ** 5) - 40 * (z ** 3) + 45 * z) * F(1, 21)

    def S_poly(z):
        u = P3(z)
        return (3 * u - (u ** 3)) * F(1, 2)

    def P_plus(z):
        return (F(1) + S_poly(z)) * F(1, 2)

    equal((P3(F(-1)), P3(F(0)), P3(F(1))), (F(-1), F(0), F(1)), "P3 endpoints")
    vals_pp, pos_cnt = [], F(0)
    for num in range(-4, 5):
        z = F(num, 4)
        pp = P_plus(z)
        pm = F(1) - pp
        qb = F(1) - (S_poly(z) ** 2)
        vals_pp.append(pp)
        require(F(0) <= pp <= F(1), "P_plus in [0,1]")
        equal(qb, 4 * pp * pm, "Q_band == 4 p (1-p)")
        equal(pp + qb - F(1), (F(1) - pp) * (4 * pp - F(1)), "algebraic margin")
        ind_pos = F(1) if num >= 0 else F(0)
        pos_cnt += ind_pos
        require(ind_pos <= pp + qb, "upper sandwich")
        require((F(1) - ind_pos) <= pm + qb, "lower sandwich")
    equal((vals_pp[4], pos_cnt), (F(1, 2), F(5)), "P_plus(0) & nonneg count")
    for idx in range(8):
        equal(vals_pp[idx] + vals_pp[8 - idx], F(1), "odd symmetry")
        require(vals_pp[idx + 1] != vals_pp[idx], "distinct grid steps")

    band_half = F(1) - (S_poly(F(1, 2)) ** 2)
    equal((band_half, P_plus(F(2))), (F(6760, 117649), F(-204020, 343)), "band & overflow")

    ratios = []
    for k_ones in (1, 2, 3, 4):
        p_u = F(k_ones, 8)
        var_u = p_u * (F(1) - p_u)
        for t_tilt in (F(0), F(1, 2), F(3, 4), F(1)):
            p_t = (F(1) + t_tilt) * p_u
            ratios.append(p_t * (F(1) - p_t) / var_u)
    max_vr = max(ratios)
    equal((max_vr, F(4) - max_vr), (F(12, 7), F(16, 7)), "tilted var ratio")

    def incomp(a1, a2):
        return ((a1 & ~a2) != 0) and ((a2 & ~a1) != 0)

    equal((incomp(1, 2), incomp(1, 3), incomp(3, 1)), (True, False, False), "incomp check")
    w_ltf = (7, -7, 5, -5)
    p_ltf = (F(1, 2), F(1, 2), F(1, 3), F(1, 3))
    equal((sum(w_ltf), sum(v * v for v in w_ltf)), (0, 148), "head weights")
    head_band, sperner_bd = F(0), F(0)
    for xi in range(16):
        pr_xi = F(1)
        ka = xi.bit_count()
        for u in range(4):
            qx = 2 * p_ltf[u]
            pr_xi *= qx if bit(xi, u) else (F(1) - qx)
        if pr_xi == 0:
            continue
        sperner_bd += pr_xi * F(comb_pos(ka, ka // 2), 1 << ka)
        hits = []
        for em in range(1 << ka):
            sv, psum, nsh, pos, tilde = 0, 0, 0, 0, 0
            for u in range(4):
                if bit(xi, u):
                    eb = bit(em, pos)
                    if eb:
                        sv += w_ltf[u]
                    neg = u & 1
                    tb = (1 - eb) if neg else eb
                    psum += abs(w_ltf[u]) * tb
                    if neg:
                        nsh += w_ltf[u]
                    tilde |= tb << pos
                    pos += 1
            equal(psum + nsh, sv, "monotone reparam")
            if -2 <= sv <= 2:
                hits.append(tilde)
        for i1 in range(len(hits)):
            for i2 in range(i1 + 1, len(hits)):
                require(incomp(hits[i1], hits[i2]), "antichain")
        head_band += pr_xi * F(len(hits), 1 << ka)

    direct_band, var_h = F(0), F(0)
    for zm in range(16):
        pz = F(1)
        sv = 0
        for u in range(4):
            zb = bit(zm, u)
            pz *= p_ltf[u] if zb else (F(1) - p_ltf[u])
            if zb:
                sv += w_ltf[u]
        var_h += pz * sv * sv
        if -2 <= sv <= 2:
            direct_band += pz
    equal((var_h, head_band, direct_band, sperner_bd), (F(641, 18), F(7, 18), F(7, 18), F(7, 18)), "Sperner")

    w["sandwich"] = (band_half, max_vr, direct_band, var_h)


def thorp_vs_itermaj3(w):
    p01, p23, p02, p13 = F(1, 3), F(2, 5), F(3, 8), F(4, 9)
    m1 = ((1 - p01, p01, F(0), F(0)), (p01, 1 - p01, F(0), F(0)), (F(0), F(0), 1 - p23, p23), (F(0), F(0), p23, 1 - p23))
    m2 = ((1 - p02, F(0), p02, F(0)), (F(0), 1 - p13, F(0), p13), (p02, F(0), 1 - p02, F(0)), (F(0), p13, F(0), 1 - p13))
    mp = tuple(tuple(sum(m2[i][r] * m1[r][j] for r in range(4)) for j in range(4)) for i in range(4))
    for i in range(4):
        equal((sum(mp[i]), sum(mp[r][i] for r in range(4))), (F(1), F(1)), "doubly stochastic")
    frob1 = sum((mp[i][j] - F(1, 4)) ** 2 for i in range(4) for j in range(4))
    m2p = tuple(tuple(sum(mp[i][r] * mp[r][j] for r in range(4)) for j in range(4)) for i in range(4))
    frob2 = sum((m2p[i][j] - F(1, 4)) ** 2 for i in range(4) for j in range(4))
    equal((frob1, frob2), (F(33769, 291600), F(96543433, 13604889600)), "Thorp Frob^2 contraction")

    mu0 = F(1, 4)
    equal((3 * mu0 - (mu0 ** 3)) * F(1, 2) - mu0, F(15, 128), "MAJ3 bias gain")

    def maj3(a, b, c):
        return (a + b + c - a * b * c) // 2

    def g_st(rho):
        return (3 * rho + (rho ** 3)) * F(1, 4)

    fwht = []
    for x in range(512):
        s = tuple(1 if bit(x, j) else -1 for j in range(9))
        fwht.append(maj3(maj3(s[0], s[1], s[2]), maj3(s[3], s[4], s[5]), maj3(s[6], s[7], s[8])))
    step = 1
    while step <= 256:
        for base in range(0, 512, 2 * step):
            for off in range(step):
                u_v, v_v = fwht[base + off], fwht[base + off + step]
                fwht[base + off], fwht[base + off + step] = u_v + v_v, u_v - v_v
        step *= 2

    wd = [F(0)] * 10
    for um in range(512):
        ch = F(fwht[um], 512)
        wd[um.bit_count()] += ch * ch
    for ed in (0, 2, 4, 6, 8):
        equal(wd[ed], F(0), "even 0")
    odd_w2 = (wd[1], wd[3], wd[5], wd[7], wd[9])
    equal((odd_w2, sum(odd_w2)), ((F(9, 16), F(75, 256), F(27, 256), F(9, 256), F(1, 256)), F(1)), "MAJ3^o2 profile")
    for rt in (F(0), F(1, 3), F(1, 2), F(3, 5), F(1)):
        equal(sum((rt ** d) * wd[d] for d in range(10)), g_st(g_st(rt)), "S2 == g o g")

    w1_t3, inf_t3 = F(3, 4) ** 3, F(3, 2) ** 3
    cband = F(sum(1 for m in range(8) if abs(sum(1 if bit(m, j) else -1 for j in range(3))) == 1), 8)
    equal((w1_t3, inf_t3, cband), (F(27, 64), F(27, 8), F(3, 4)), "MAJ3^o3 straddle")

    rh = F(3, 5)
    t_eq, t_mx = (3 * rh - (rh ** 3)) * F(1, 2), (rh + (rh ** 3)) * F(1, 2)
    equal((t_eq, t_mx), (F(99, 125), F(51, 125)), "T_{3/5} MAJ3")
    equal((F(1) - t_eq ** 2) - F(76, 125) ** 2, F(48, 15625), "sq lo 99")
    equal(F(77, 125) ** 2 - (F(1) - t_eq ** 2), F(105, 15625), "sq hi 99")
    equal((F(1) - t_mx ** 2) - F(114, 125) ** 2, F(28, 15625), "sq lo 51")
    equal(F(115, 125) ** 2 - (F(1) - t_mx ** 2), F(201, 15625), "sq hi 51")
    maj_h_up = F(1) - (F(1, 4) * F(76, 125) + F(3, 4) * F(114, 125))
    equal((maj_h_up, (F(1) - F(4, 5)) - maj_h_up), (F(41, 250), F(9, 250)), "#119 gap")

    w["itermaj"] = (frob1, odd_w2, w1_t3, cband, maj_h_up)


def dual_bch_signed_cover(w):
    def gf16_mul(a, b):
        res = 0
        for j in range(4):
            if bit(b, j):
                res ^= a << j
        for j in (6, 5, 4):
            if bit(res, j):
                res ^= 0b10011 << (j - 4)
        return res

    def gf16_pow(a, e):
        res = 1
        for _ in range(e):
            res = gf16_mul(res, a)
        return res

    equal(gf16_pow(2, 15), 1, "GF16 order")
    h_rows = []
    for re in (1, 3):
        for bi in range(4):
            mk = 0
            for j in range(15):
                if bit(gf16_pow(2, (re * j) % 15), bi):
                    mk |= 1 << j
            h_rows.append(mk)

    dual_w = set()
    for cf in range(256):
        cw = 0
        for ri in range(8):
            if bit(cf, ri):
                cw ^= h_rows[ri]
        dual_w.add(cw)
    equal(len(dual_w), 256, "dual size")
    d_perp = min(cw.bit_count() for cw in dual_w if cw != 0)
    equal((d_perp, 8 * d_perp - 15), ((1 << 3) - (1 << 2), 17), "Carlitz-Uchiyama")

    p_cnt, d_prim = 0, 16
    for v in range(1 << 15):
        if all(parity(v & hr) == 0 for hr in h_rows):
            p_cnt += 1
            if v != 0 and v.bit_count() < d_prim:
                d_prim = v.bit_count()
    equal((p_cnt, d_prim), (128, 5), "BCH(15,5)")

    def T2(z):
        return 2 * z * z - F(1)

    den = T2(F(5, 3))
    equal(den, F(41, 9), "T2(5/3)")
    p2_vals = tuple(F(1) - T2(F(5 - 2 * n_ov, 3)) / den for n_ov in range(5))
    equal(p2_vals[0], F(0), "P2*(0)")
    cheb_err = max(abs(F(1) - p2_vals[n_ov]) for n_ov in (1, 2, 3, 4))
    bonf_err = F(comb_pos(3, 2))
    equal((cheb_err, bonf_err), (F(9, 41), F(3)), "Chebyshev vs Bonf")

    w["bch_signed"] = (len(dual_w), d_perp, d_prim, cheb_err, bonf_err)


def b2_piece_entropy_and_escapes(w):
    g2 = (0, 1, 1, 0)

    def tree3(x0, x1, P):
        p0, p1, p2, p3 = bit(P, 0), bit(P, 1), bit(P, 2), bit(P, 3)
        w1 = p0 ^ (g2[x0] & (p0 ^ p1))
        w2 = p2
        r_hi = y2_mux(x0, w2, p3)
        w0 = w1 ^ (g2[x1] & (w1 ^ r_hi))
        return w0, w1, w2

    def y2_mux(x0, y2, p3):
        return y2 ^ (g2[x0] & (y2 ^ p3))

    def piece3(vid, x0, x1, P, y1, y2):
        p0, p1, p2, p3 = bit(P, 0), bit(P, 1), bit(P, 2), bit(P, 3)
        if vid == 1:
            return p0 ^ (g2[x0] & (p0 ^ p1))
        if vid == 2:
            return p2
        return y1 ^ (g2[x1] & (y1 ^ y2_mux(x0, y2, p3)))

    c1, c2, c0 = 0, 0, 0
    for x0 in range(4):
        for x1 in range(4):
            cn = g2[x0] + 2 * g2[x1]
            for P in range(16):
                w0a, w1a, w2a = tree3(x0, x1, P)
                equal(w0a, bit(P, cn), "selector")
                Pf = P ^ (1 << cn)
                w0b, w1b, w2b = tree3(x0, x1, Pf)
                equal(w0a ^ w0b, 1, "root flip")
                if piece3(1, x0, x1, P, 0, 0) != piece3(1, x0, x1, Pf, 0, 0):
                    c1 += 1
                if piece3(2, x0, x1, P, 0, 0) != piece3(2, x0, x1, Pf, 0, 0):
                    c2 += 1
                if w1a == w1b and w2a == w2b and piece3(0, x0, x1, P, w1a, w2a) != piece3(0, x0, x1, Pf, w1a, w2a):
                    c0 += 1
    cov = c1 + c2 + c0
    equal((c1, c2, c0, cov), (128, 64, 64, 256), "bottom-most partition")

    m_cnt, max_mi = 0, F(0)
    for tt in range(1 << 16):
        ok = True
        for pi in range(16):
            if bit(tt, pi):
                for j in range(4):
                    if not bit(pi, j) and not bit(tt, pi | (1 << j)):
                        ok = False
                        break
            if not ok:
                break
        if ok:
            m_cnt += 1
            edg = sum(1 for pi in range(16) for j in range(4) if bit(tt, pi) != bit(tt, pi ^ (1 << j)))
            inf_v = F(edg, 16)
            if inf_v > max_mi:
                max_mi = inf_v
    equal((m_cnt, max_mi), (168, F(3, 2)), "Dedekind M(4)")

    cm1_inf = sum(F(sum(1 for pi in range(16) if parity(pi) != parity(pi ^ (1 << j))), 16) for j in range(4))
    equal(cm1_inf, F(4), "CM1 parity inf")

    g4 = tuple(bit(x, 0) ^ (bit(x, 1) & bit(x, 2)) for x in range(16))
    equal(sum(g4), 8, "g4 balance")
    code_I = (0, 3, 12, 15)
    dual_I = tuple(u for u in range(16) if all(parity(u & i) == 0 for i in code_I))
    equal(min(u.bit_count() for u in dual_I if u), 2, "d_perp 2")

    d_vecs, costs = [], []
    slabs = ((0, 1, 2, 3), (4, 5, 6, 7), (8, 9, 10, 11), (12, 13, 14, 15))
    equal(sum(1 for pb in range(16) if parity(pb) == 1), 8, "1-bit marginal")
    for i in code_I:
        ut = (bit(i, 0), bit(i, 2))
        dv = tuple(1 if (g4[x0], g4[x2]) == ut else 0 for x0 in range(16) for x2 in range(16))
        ci = sum(
            F(sum(1 for x2 in range(16) if (g4[x0], g4[x2]) == ut), 256)
            for x0 in range(16) for sl in slabs if x0 in sl
        )
        d_vecs.append(dv)
        costs.append(ci)
    for a in range(4):
        equal(sum(d_vecs[a]), 64, "deriv mass")
        for bi in range(a + 1, 4):
            equal(sum(d_vecs[a][t_i] * d_vecs[bi][t_i] for t_i in range(256)), 0, "1-wire ortho")
    equal(tuple(costs), (F(1, 4), F(1, 4), F(1, 4), F(1, 4)), "1-wire cost 1/4")

    w["b2_wire"] = (cov, m_cnt, max_mi, cm1_inf, costs[0])


REFERENCE = {
    "tribes": (F(8353, 1048576), F(132585, 8388608), F(16), F(2, 5), F(1, 150), F(1, 8)),
    "sandwich": (F(6760, 117649), F(12, 7), F(7, 18), F(641, 18)),
    "itermaj": (
        F(33769, 291600),
        (F(9, 16), F(75, 256), F(27, 256), F(9, 256), F(1, 256)),
        F(27, 64),
        F(3, 4),
        F(41, 250),
    ),
    "bch_signed": (256, 4, 5, F(9, 41), F(3)),
    "b2_wire": (256, 168, F(3, 2), F(4), F(1, 4)),
}


def witness():
    rec = {}
    for fn in (tribes_tilted_l2, sperner_cheb_sandwich, thorp_vs_itermaj3, dual_bch_signed_cover, b2_piece_entropy_and_escapes):
        fn(rec)
    return rec


def data_checks():
    rec = witness()
    tests = {k: (lambda obj, key=k: obj[key] == REFERENCE[key]) for k in REFERENCE}
    damages = {}
    for k, orig in rec.items():
        for i, val in enumerate(orig):
            bad = val[::-1] if isinstance(val, tuple) else val + 1
            alt = orig[:i] + (bad,) + orig[i + 1:]
            equal((type(alt), len(alt)), (tuple, len(orig)), "shape")
            damages[f"{k}-{i}"] = k, {**rec, k: alt}
    return rec, tests, damages


def main():
    record, tests, damages = data_checks()
    equal(record.keys(), REFERENCE.keys(), "obligations")
    for key, test in tests.items():
        require(test(record), key)
    for label, (key, damage) in damages.items():
        require(not tests[key](damage), label)
    print("71F exact replay")
    print("1  tilted-L2 rescale=16; Tribes(3,2) L2_gt2=1/150 vs Linf=1/8; Bonf=64/64")
    print("2  PORT 70W.erdossperner -> 70F.majband; var_ratio=12/7<=4; band=7/18==7/18")
    print("3  Thorp Frob^2=33769/291600 contracts; MAJ3^o2 odd=1; #119 MAJ3<=41/250<1/5")
    print("4  PORT 70X.bonfcheb -> 71F.signedb2; BCH(15,5) d_perp=4; Cheb=9/41 vs Bonf=3")
    print("5  bottom-piece=256/256; Mono4=168 maxI=3/2<4; 1-wire M=4 cost=1/4")
    print("named damages", len(damages))


if __name__ == "__main__":
    main()
