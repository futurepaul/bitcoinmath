"""Exact finite replays for Seam 72F. No project dependencies."""
from fractions import Fraction as F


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


def sgn_bit(x, j):
    return 2 * bit(x, j) - 1


def p_add(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else F(0)) + (b[i] if i < len(b) else F(0)) for i in range(n)]


def p_scale(c, a):
    return [c * x for x in a]


def p_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def ac0_ortho_cluster(w):
    ps = (F(1, 2), F(2, 3), F(3, 4), F(2, 5), F(3, 5), F(1, 3), F(4, 5), F(1, 4))
    probs, vals = [], []
    for mask in range(256):
        pr = F(1)
        for i in range(8):
            pr *= ps[i] if bit(mask, i) else (F(1) - ps[i])
        probs.append(pr)
        d0, d1 = bit(mask, 0) & bit(mask, 1), bit(mask, 2) & bit(mask, 3)
        d2, d3 = bit(mask, 4) & bit(mask, 5), bit(mask, 6) & bit(mask, 7)
        vals.append((d0 | d1) & (d2 | d3))
    mean_t = sum(probs[m] * vals[m] for m in range(256))
    equal((sum(probs), mean_t), (F(1), F(24, 125)), "ac0 law")

    t_vec = [probs[m] * vals[m] for m in range(256)]
    for i in range(8):
        step = 1 << i
        nxt = [F(0)] * 256
        qi = F(1) - ps[i]
        for base in range(256):
            if not (base & step):
                a0, a1 = t_vec[base], t_vec[base + step]
                nxt[base] = a0 + a1
                nxt[base + step] = (-ps[i]) * a0 + qi * a1
        t_vec = nxt

    es_w = [F(0)] * 9
    for sm in range(256):
        den = F(1)
        for i in range(8):
            if bit(sm, i):
                den *= ps[i] * (F(1) - ps[i])
        es_w[sm.bit_count()] += (t_vec[sm] * t_vec[sm]) / den
    equal(sum(es_w), mean_t, "ac0 Parseval")
    tail_gt4 = es_w[5] + es_w[6] + es_w[7] + es_w[8]
    equal(tail_gt4, F(509, 168750), "ac0 tail gt4")

    def child_proj2(off):
        p4 = ps[off:off + 4]
        pr4, v4 = [], []
        for m in range(16):
            pr = F(1)
            for i in range(4):
                pr *= p4[i] if bit(m, i) else (F(1) - p4[i])
            pr4.append(pr)
            v4.append((bit(m, 0) & bit(m, 1)) | (bit(m, 2) & bit(m, 3)))
        mu = sum(pr4[m] * v4[m] for m in range(16))
        m_u = []
        for u in range(16):
            comp = 15 ^ u
            arr = [F(0)] * 16
            for su in range(16):
                if (su & u) != su:
                    continue
                tot = F(0)
                for sc in range(16):
                    if (sc & comp) != sc:
                        continue
                    prc = F(1)
                    for i in range(4):
                        if not bit(u, i):
                            prc *= p4[i] if bit(sc, i) else (F(1) - p4[i])
                    if v4[su + sc]:
                        tot += prc
                arr[su] = tot
            m_u.append(arr)
        p2 = [F(0)] * 16
        for sm in range(16):
            if sm.bit_count() in (0, 1, 2):
                for x in range(16):
                    tot = F(0)
                    for sub in range(16):
                        if (sub & sm) == sub:
                            tot += (-1 if parity(sm ^ sub) else 1) * m_u[sub][x & sub]
                    p2[x] += tot
        equal(sum(pr4[x] * p2[x] for x in range(16)), mu, "proj mean")
        e2 = sum(pr4[x] * (F(v4[x]) - p2[x]) ** 2 for x in range(16))
        vg = sum(pr4[x] * (F(v4[x]) - mu) ** 2 for x in range(16))
        vp = sum(pr4[x] * (p2[x] - mu) ** 2 for x in range(16))
        equal(vp + e2, vg, "child Pythagoras")
        return p2, mu, vg, vp, e2

    p0, mu0, vg0, vp0, e0 = child_proj2(0)
    p1, mu1, vg1, vp1, e1 = child_proj2(4)
    prod_err2 = sum(probs[x] * (F(vals[x]) - p0[x & 15] * p1[x >> 4]) ** 2 for x in range(256))
    block_id = (mu1 * mu1) * e0 + (mu0 * mu0) * e1 + (vg0 * vg1 - vp0 * vp1)
    equal((prod_err2, block_id, e0 + e1), (F(29099, 2250000), F(29099, 2250000), F(309, 10000)), "ortho telescope")
    equal(((e0 + e1) - prod_err2, prod_err2 - tail_gt4), (F(40426, 2250000), F(66937, 6750000)), "tail order")
    w["ac0_cluster"] = (mean_t, es_w[1], tail_gt4, prod_err2, e0 + e1)


def itermaj3_lyapunov(w):
    ms = (F(1, 2), F(-1, 3), F(1, 4), F(2, 5), F(1, 6), F(-1, 2), F(1, 3), F(-2, 3), F(1, 5))

    def maj3_gf(g1, m1, g2, m2, g3, m3):
        c0 = [F(2) * (m1 * m2 + m1 * m3 + m2 * m3)]
        l1 = p_scale(F(1) - F(2) * m2 * m3, g1)
        l2 = p_scale(F(1) - F(2) * m1 * m3, g2)
        l3 = p_scale(F(1) - F(2) * m1 * m2, g3)
        gv = p_scale(F(1, 4), p_add(c0, p_add(p_add(l1, l2), p_add(l3, p_mul(p_mul(g1, g2), g3)))))
        mv = (m1 + m2 + m3 - m1 * m2 * m3) * F(1, 2)
        i1 = sum(j * g1[j] for j in range(len(g1)))
        i2 = sum(j * g2[j] for j in range(len(g2)))
        i3 = sum(j * g3[j] for j in range(len(g3)))
        iv = ((F(1) - m2 * m3) * i1 + (F(1) - m1 * m3) * i2 + (F(1) - m1 * m2) * i3) * F(1, 2)
        equal(sum(j * gv[j] for j in range(len(gv))), iv, "gate inf rule")
        return gv, mv

    leaves = [([m * m, F(1) - m * m], m) for m in ms]
    for u in range(3):
        m1, m2, m3 = ms[3 * u], ms[3 * u + 1], ms[3 * u + 2]
        mv = (m1 + m2 + m3 - m1 * m2 * m3) * F(1, 2)
        inf1 = ((F(1) - m2 * m3) * (F(1) - m1 * m1) + (F(1) - m1 * m3) * (F(1) - m2 * m2) + (F(1) - m1 * m2) * (F(1) - m3 * m3)) * F(1, 2)
        equal(F(2) * (F(1) - mv * mv) - inf1, (F(1) - m1 * m2) * (F(1) - m1 * m3) * (F(1) - m2 * m3) * F(1, 2), "3-factor id")

    m_sym = F(11, 12)
    mv_sym = (F(3) * m_sym - m_sym ** 3) * F(1, 2)
    equal((F(3, 2) * ((F(1) - m_sym * m_sym) ** 2)) / (F(1) - mv_sym * mv_sym), F(864, 455), "near-2 tilt ratio")

    lvl1 = [maj3_gf(leaves[3 * u][0], leaves[3 * u][1], leaves[3 * u + 1][0], leaves[3 * u + 1][1], leaves[3 * u + 2][0], leaves[3 * u + 2][1]) for u in range(3)]
    g_root, m_root = maj3_gf(lvl1[0][0], lvl1[0][1], lvl1[1][0], lvl1[1][1], lvl1[2][0], lvl1[2][1])
    equal((sum(g_root), g_root[0]), (F(1), m_root * m_root), "root gf norm")

    ps9 = [(F(1) + m) * F(1, 2) for m in ms]
    fw = []
    for mask in range(512):
        pr = F(1)
        for i in range(9):
            pr *= ps9[i] if bit(mask, i) else (F(1) - ps9[i])
        u0 = 1 if (bit(mask, 0) + bit(mask, 1) + bit(mask, 2)) in (2, 3) else -1
        u1 = 1 if (bit(mask, 3) + bit(mask, 4) + bit(mask, 5)) in (2, 3) else -1
        u2 = 1 if (bit(mask, 6) + bit(mask, 7) + bit(mask, 8)) in (2, 3) else -1
        fw.append(pr * (1 if (u0 + u1 + u2) in (1, 3) else -1))
    for i in range(9):
        step = 1 << i
        nxt = [F(0)] * 512
        for base in range(512):
            if not (base & step):
                t0, t1 = fw[base], fw[base + step]
                nxt[base] = t0 + t1
                nxt[base + step] = (F(-1) - ms[i]) * t0 + (F(1) - ms[i]) * t1
        fw = nxt
    direct_g = [F(0)] * 10
    for sm in range(512):
        den = F(1)
        for i in range(9):
            if bit(sm, i):
                den *= F(1) - ms[i] * ms[i]
        direct_g[sm.bit_count()] += (fw[sm] * fw[sm]) / den
    equal(direct_g, g_root, "biased ES==GF")
    inf_root = sum(j * g_root[j] for j in range(10))

    def h_var(idx):
        ex = [0, 0, 0, 0]
        ex[idx] = 1
        return {tuple(ex): F(1)}

    def h_add(a, b, s=F(1)):
        out = dict(a)
        for k, val in b.items():
            nv = out.get(k, F(0)) + s * val
            if nv == F(0):
                out.pop(k, None)
            else:
                out[k] = nv
        return out

    def h_mul(a, b):
        out = {}
        for k1, v1 in a.items():
            for k2, v2 in b.items():
                k = (k1[0] + k2[0], k1[1] + k2[1], k1[2] + k2[2], k1[3] + k2[3])
                nv = out.get(k, F(0)) + v1 * v2
                if nv == F(0):
                    out.pop(k, None)
                else:
                    out[k] = nv
        return out

    def h_scale(c, a):
        return {k: c * val for k, val in a.items()}

    x0, x1, x2, x3 = h_var(0), h_var(1), h_var(2), h_var(3)
    one = h_add(h_add(x0, x1), h_add(x2, x3))
    one2 = h_mul(one, one)
    one4 = h_mul(one2, one2)

    def q4_hom(m1, m2, m3):
        e1 = h_add(h_add(m1, m2), m3)
        e2 = h_add(h_add(h_mul(m1, m2), h_mul(m1, m3)), h_mul(m2, m3))
        e3 = h_mul(h_mul(m1, m2), m3)
        t1 = h_scale(F(4), h_mul(h_mul(e2, e2), one2))
        t2 = h_scale(F(-4), h_mul(e2, h_add(h_mul(h_mul(e1, e1), one2), h_mul(e1, e3), F(-1))))
        t3 = h_scale(F(3), h_mul(h_mul(e1, e1), one4))
        t4 = h_scale(F(6), h_mul(h_mul(e1, e3), one2))
        t5 = h_scale(F(-9), h_mul(e3, e3))
        return h_add(h_add(h_add(t1, t2), h_add(t3, t4)), t5)

    simplices = (
        (h_add(h_add(x0, x1), x2), h_add(x0, x1), x0),
        (h_add(h_add(x0, x1), x2), h_add(x0, x1), h_scale(F(-1), x0)),
        (h_add(h_add(x0, x1), x2), x0, h_scale(F(-1), h_add(x0, x1))),
        (h_add(h_add(h_scale(F(1, 2), x0), x1), x2), h_add(h_scale(F(1, 2), x0), x1), h_scale(F(-1), h_add(h_add(x0, x1), x2))),
        (h_add(h_add(x0, x1), x2), h_scale(F(-1), x0), h_scale(F(-1), x1)),
    )
    exps84 = [(i, j, k, 6 - i - j - k) for i in range(7) for j in range(7 - i) for k in range(7 - i - j)]
    equal(len(exps84), 84, "84 deg-6 monomials")
    simp_stats = []
    for m1, m2, m3 in simplices:
        poly = q4_hom(m1, m2, m3)
        cfs = [poly.get(ex, F(0)) for ex in exps84]
        simp_stats.append((min(cfs), max(cfs), sum(cfs), sum(1 for v in cfs if v != F(0))))
    equal(
        tuple(simp_stats),
        ((F(0), F(904), F(14764), 71), (F(0), F(540), F(8604), 73), (F(0), F(252), F(4716), 73), (F(0), F(224), F(60867, 16), 67), (F(0), F(149), F(2835), 68)),
        "5-simplex Q4>=0",
    )

    pos_orbs = ((1, 1, 1), (1, 1, 3), (1, 3, 3), (3, 3, 3), (-3, 1, 1), (-3, 1, 3), (-3, 3, 3), (-1, 1, 1), (-1, 1, 3), (-1, 3, 3))
    b_fn = (lambda s: F(1), lambda s: F(s), lambda s: F(s * s - 3, 2), lambda s: F(s ** 3 - 7 * s, 6))

    def sym_eval(d1, d2, d3, orb):
        a, b, c = orb
        perms = ((a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a))
        return sum(b_fn[d1](p[0]) * b_fn[d2](p[1]) * b_fn[d3](p[2]) for p in perms) / F(6)

    b3 = ((0, 0, 1), (0, 0, 3), (0, 1, 2), (1, 1, 1))
    c3 = (F(87, 112), F(-159, 224), F(-3, 224), F(-1, 28))
    err3 = max(abs(sum(c3[j] * sym_eval(*b3[j], orb) for j in range(4)) - F(1)) for orb in pos_orbs)
    b5 = ((0, 0, 1), (0, 0, 3), (0, 1, 2), (0, 2, 3), (1, 1, 1), (1, 1, 3), (1, 2, 2))
    c5 = (F(51, 76), F(-33, 38), F(5, 76), F(3, 76), F(-5, 76), F(13, 76), F(-1, 76))
    err5 = max(abs(sum(c5[j] * sym_eval(*b5[j], orb) for j in range(7)) - F(1)) for orb in pos_orbs)
    err7 = max(abs((F(1) - F(1, 16) * b_fn[3](orb[0]) * b_fn[3](orb[1]) * b_fn[3](orb[2])) - F(1)) for orb in pos_orbs)
    equal((err3, err5, err7), (F(13, 28), F(5, 19), F(1, 16)), "MAJ3^2 minimax Linf")
    equal(((5 ** 292) // (2 ** 677), (2 ** 113) // (5 ** 48)), (2, 2), "v_* bounds")
    w["itermaj3_lyap"] = (inf_root, F(864, 455), F(60867, 16), err3, err5, err7)


def sandwich_duality_barrier(w):
    def g_step(poly):
        return p_add(p_scale(F(3, 4), poly), p_scale(F(1, 4), p_mul(p_mul(poly, poly), poly)))

    s1 = g_step([F(0), F(1)])
    s2 = g_step(s1)
    s3 = g_step(s2)
    equal((s3[1], s3[3], s3[5], s3[27], sum(s3)), (F(27, 64), F(4329, 16384), F(38961, 262144), F(1, 67108864), F(1)), "MAJ3^3 spectrum")
    w_le1_s2, rho_d1 = s2[1], F(1, 2)
    mk_ub = sum(s2[j] * (rho_d1 ** j) for j in range(10)) / rho_d1
    w_le3_s3 = s3[1] + s3[3]
    equal((w_le1_s2, mk_ub - w_le1_s2, w_le3_s3), (F(9, 16), F(5269, 65536), F(11241, 16384)), "Markov low-deg bound")

    f2, up, um = [], [], []
    for mask in range(512):
        xs = [sgn_bit(mask, i) for i in range(9)]
        b0 = 1 if (xs[0] + xs[1] + xs[2]) in (1, 3) else -1
        b1 = 1 if (xs[3] + xs[4] + xs[5]) in (1, 3) else -1
        b2 = 1 if (xs[6] + xs[7] + xs[8]) in (1, 3) else -1
        fv = 1 if (b0 + b1 + b2) in (1, 3) else -1
        sm = sum(xs)
        up_v = F(1) if sm in (-1, 1, 3, 5, 7, 9) else (F(1, 2) if sm == -3 else F(0))
        um_v = F(1) if sm in (-9, -7, -5, -3, -1, 1) else (F(1, 2) if sm == 3 else F(0))
        equal((up_v - (F(1) if fv == 1 else F(0))) in (F(0), F(1, 2), F(1)), True, "upper+")
        equal((um_v - (F(1) if fv == -1 else F(0))) in (F(0), F(1, 2), F(1)), True, "upper-")
        f2.append(fv)
        up.append(up_v)
        um.append(um_v)

    e_sum = sum(up[m] + um[m] for m in range(512)) / F(512)
    ip_diff = sum((up[m] - um[m]) * f2[m] for m in range(512)) / F(512)
    mu_up = sum(up) / F(512)
    c1_up = sum(up[m] * sgn_bit(m, 0) for m in range(512)) / F(512)
    eta2_sq = sum((up[m] - (mu_up + c1_up * sum(sgn_bit(m, i) for i in range(9)))) ** 2 for m in range(512)) / F(512)
    equal((e_sum, ip_diff, e_sum + ip_diff, eta2_sq), (F(53, 32), F(11, 32), F(2), F(2671, 65536)), "duality")

    mults9 = [a * b for a in (2, 2, 1) for b in (2, 2, 1)]
    inf9 = [sum(F(1, 512) for m in range(512) if f2[m] != f2[m ^ (1 << i)]) for i in range(9)]
    w_inf_maj, w_inf_par5 = sum(mults9[i] * inf9[i] for i in range(9)), 5 * 5 * F(1)
    equal((sum(mults9), sum(inf9), w_inf_maj, w_inf_par5), (25, F(9, 4), F(25, 4), F(25)), "h_i-weighted inf gap")
    w["duality_barrier"] = (w_le3_s3, e_sum, eta2_sq, w_inf_maj, w_inf_par5)


def fanout1_b2_steiner_khrap(w):
    def g_dm(p):
        b0, b1, b2, b3 = bit(p, 0), bit(p, 1), bit(p, 2), bit(p, 3)
        return ((b0 | (1 ^ b1)) & ((1 ^ b0) | b2)) | (b1 & (1 ^ b3))

    inf_dm = sum(F(1, 16) for p in range(16) for j in range(4) if g_dm(p) != g_dm(p ^ (1 << j)))
    equal((sum(g_dm(p) for p in range(16)), inf_dm, F(6) - inf_dm * inf_dm), (11, F(3, 2), F(15, 4)), "Khrap L=6")

    def w1_fn(p):
        return (bit(p, 0) & bit(p, 1)) ^ bit(p, 2)

    def w2_fn(p):
        return (1 ^ (bit(p, 3) | bit(p, 4))) | bit(p, 5)

    def f1_hole(p, y1, y2):
        return (y1 | bit(p, 0)) & (y2 | bit(p, 5))

    def root_fn(p):
        return f1_hole(p, w1_fn(p), w2_fn(p))

    bot_hits = [0, 0, 0]
    total_flips = 0
    for p in range(64):
        for j in range(6):
            q = p ^ (1 << j)
            if root_fn(p) != root_fn(q):
                total_flips += 1
                if w1_fn(p) != w1_fn(q):
                    bot_hits[1] += 1
                elif w2_fn(p) != w2_fn(q):
                    bot_hits[2] += 1
                else:
                    require(f1_hole(p, w1_fn(p), w2_fn(p)) != f1_hole(q, w1_fn(p), w2_fn(p)), "root bottom flip")
                    bot_hits[0] += 1
    equal((total_flips, sum(bot_hits), tuple(bot_hits)), (100, 100, (10, 30, 60)), "3-piece cover")

    def inf_n(nbits, fn):
        sc = F(1, 1 << nbits)
        return sum(sc for p in range(1 << nbits) for j in range(nbits) if fn(p) != fn(p ^ (1 << j)))

    def thr8(p, t):
        return 1 if p.bit_count() in tuple(range(t, 9)) else 0

    inf_t4 = inf_n(8, lambda p: thr8(p, 4))
    inf_slice3 = inf_n(8, lambda p: thr8(p, 3) ^ thr8(p, 4) ^ thr8(p, 5))
    inf_slice5 = inf_n(8, lambda p: thr8(p, 2) ^ thr8(p, 3) ^ thr8(p, 4) ^ thr8(p, 5) ^ thr8(p, 6))
    inf_ro6 = inf_n(6, lambda p: (1 if (bit(p, 0) + bit(p, 1) + bit(p, 2)) in (2, 3) else 0) ^ (1 if (bit(p, 3) + bit(p, 4) + bit(p, 5)) in (2, 3) else 0))
    equal((inf_t4, inf_slice3, inf_slice5, inf_ro6), (F(35, 16), F(91, 16), F(119, 16), F(3)), "slice vs RO")
    w["fanout1_b2"] = (inf_dm, total_flips, inf_t4, inf_slice3, inf_slice5, inf_ro6)


def stop_71w_b2gamma2(w):
    h_cols = (1, 2, 3, 4, 5, 6, 7)
    i_simp = [sum(parity(u & h_cols[j]) << j for j in range(7)) for u in range(8)]
    d_perp = min(x.bit_count() for x in range(1, 128) if all(parity(x & cw) == 0 for cw in i_simp))
    proj_counts = tuple(sum(1 for cw in i_simp if (bit(cw, 0) + 2 * bit(cw, 1)) == u) for u in range(4))
    equal((len(i_simp), d_perp, proj_counts), (8, 3, (2, 2, 2, 2)), "simplex code d_perp=3")

    g4 = tuple(bit(x, 0) ^ (bit(x, 1) & bit(x, 2)) for x in range(16))
    a_fibers = tuple(sum(1 for x0 in range(16) for x1 in range(16) if (g4[x0] + 2 * g4[x1]) == u) for u in range(4))
    equal((sum(g4), a_fibers), (8, (64, 64, 64, 64)), "4 balanced X-fibers")

    rad_mat = [[F(0)] * 4 for _ in range(4)]
    for sig in range(16):
        sv = tuple(sgn_bit(sig, u) for u in range(4))
        for u in range(4):
            for v in range(4):
                rad_mat[u][v] += F(sv[u] * sv[v], 16)
    i4 = (F(1), F(0), F(0), F(0), F(0), F(1), F(0), F(0), F(0), F(0), F(1), F(0), F(0), F(0), F(0), F(1))
    equal(tuple(rad_mat[u][v] for u in range(4) for v in range(4)), i4, "Rademacher norm 1")
    nuc_slab = sum(F(a_fibers[u], 256) * F(proj_counts[u], 8) for u in range(4)) * F(4)
    sv_blocks = tuple(F(1, 4) for _ in range(4))
    nuc_exact, mse_zero = sum(sv_blocks), sum(s * s for s in sv_blocks)
    equal((nuc_slab, nuc_exact, mse_zero), (F(1), F(1), F(1, 4)), "Domain 1 blind")

    m_wire = [[1 - 2 * parity(bit(p, 2 * u) ^ bit(p, 2 * u + 1)) for p in range(256)] for u in range(4)]
    gram = [[sum(F(1, 1024) * m_wire[u][p] * m_wire[v][p] for p in range(256)) for v in range(4)] for u in range(4)]
    equal(tuple(F(4) * gram[u][v] for u in range(4) for v in range(4)), i4, "4 sv 1/2")
    nuc_wire_b2 = F(4) * F(1, 2)
    gamma2_sq_b2 = F(2) * max(sum(F(m_wire[u][p] * m_wire[u][p], 2) for u in range(4)) for p in range(256))
    overlap_sum_b2 = sum(sum(F(1, 256) for p in range(256) if m_wire[u][p] == -1) for u in range(4))
    ey_tails = tuple((4 - r) * F(1, 4) for r in range(5))
    rk_zeta_quarter = min(r for r in range(5) if ey_tails[r] in (F(0), F(1, 4)))
    equal((nuc_wire_b2, gamma2_sq_b2, overlap_sum_b2, rk_zeta_quarter), (F(2), F(4), F(2), 3), "Domain 2 1-wire gamma2=2")
    w["stop_b2gamma2"] = (d_perp, nuc_exact, mse_zero, nuc_wire_b2, overlap_sum_b2, rk_zeta_quarter)


REFERENCE = {
    "ac0_cluster": (F(24, 125), F(42641, 675000), F(509, 168750), F(29099, 2250000), F(309, 10000)),
    "itermaj3_lyap": (F(5289799, 2592000), F(864, 455), F(60867, 16), F(13, 28), F(5, 19), F(1, 16)),
    "duality_barrier": (F(11241, 16384), F(53, 32), F(2671, 65536), F(25, 4), F(25)),
    "fanout1_b2": (F(3, 2), 100, F(35, 16), F(91, 16), F(119, 16), F(3)),
    "stop_b2gamma2": (3, F(1), F(1, 4), F(2), F(2), 3),
}


def witness():
    r = {}
    for fn in (ac0_ortho_cluster, itermaj3_lyapunov, sandwich_duality_barrier, fanout1_b2_steiner_khrap, stop_71w_b2gamma2):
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
    print("72F exact replay")
    print("1  AC0 depth-3 ortho: tail_gt4=509/168750 <= tele=29099/2250000 <= e0+e1=309/10000")
    print("2  MAJ3^t GF=512-ES; 5-simplex Q4>=0 (420 cfs); MAJ3^2=(13/28,5/19,1/16); v*>0.677")
    print("3  Duality: E[U++U-]=53/32, <U+-U-,f>=11/32 (sum=2); h-inf MAJ3^2=25/4 vs PAR5=25")
    print("4  Fanout-1 B2: Khrap I=3/2; 3-piece=100/100; sqrt(N)-XOR=35/16->91/16->119/16")
    print("5  STOP 71W.gatefree -> 72F.b2gamma2: M=4 ||A||*=gamma2=1 vs 1-wire gamma2=2")
    print("named damages", len(damages))


if __name__ == "__main__":
    main()
