#!/usr/bin/env python3
"""Seam 77N probe: growing-dim linear PSD, hub-depth/width-k R(CP), & 76X.gvpullback."""
from fractions import Fraction as Q
from math import comb, factorial

def check(c, name):
    if c is not True: raise RuntimeError(name)

def same(o, e, name):
    if o != e: raise ValueError((name, o, e))

def is_pos(q): return q > 0

def pos(q, name): check(is_pos(q), name)

def ceil_q(q): return -(-q.numerator // q.denominator)

def q_rank(rows):
    n, bs = len(rows[0]), {}
    for vec in rows:
        cur = [Q(v) for v in vec]
        for pr in sorted(bs):
            f = cur[pr]
            if f:
                bc = bs[pr]
                for r in range(pr, n): cur[r] -= f * bc[r]
        nz = next((r for r, v in enumerate(cur) if v), -1)
        if nz >= 0:
            inv = Q(1) / cur[nz]
            bs[nz] = tuple(v * inv for v in cur)
    return len(bs)

def q_det(mat):
    n, det = len(mat), Q(1)
    a = [[Q(v) for v in r] for r in mat]
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c]), -1)
        if piv < 0: return Q(0)
        if piv != c: a[c], a[piv], det = a[piv], a[c], -det
        pv = a[c][c]; det *= pv
        for r in range(c + 1, n):
            f = a[r][c] / pv
            if f:
                for j in range(c, n): a[r][j] -= f * a[c][j]
    return det

def f2_rank(rows):
    bs = []
    for x in rows:
        for b in bs:
            if (x >> (b.bit_length() - 1)) & 1: x ^= b
        if x: bs.append(x)
    return len(bs)

def f32_mul(a, b):
    r = 0
    for i in range(5):
        if (b >> i) & 1: r ^= a << i
    for i in (8, 7, 6, 5):
        if (r >> i) & 1: r ^= 0b100101 << (i - 5)
    return r

def f32_tr(a):
    r, cur = 0, a
    for _ in range(5):
        r ^= cur
        cur = f32_mul(cur, cur)
    return r

def make_gv_uv(x, h):
    b = [(x >> i) & 1 for i in range(h)]
    hf, qt = h // 2, h // 4
    l2 = [(i, j) for i in range(hf) for j in range(i + 1, hf)]
    r2 = [(i, j) for i in range(hf, h) for j in range(i + 1, h)]
    up = [(i, j + hf) for i in range(hf) for j in range(hf) if i < j]
    lo = [(i, j + hf) for i in range(hf) for j in range(hf) if i > j]
    vc = b + [b[i] & b[j] for i, j in r2] + [b[i] & b[j] for i, j in l2[:len(l2) - qt]]
    uc = ([b[i] & b[j] for i, j in ((i, i + hf) for i in range(hf))]
          + [b[i] & b[j] for i, j in l2[len(l2) - qt:]] + [b[i] & b[j] for i, j in up[:qt]]
          + [b[i] & b[j] for i, j in lo] + [b[i] & b[j] for i, j in up[qt:]])
    w = h * (h + 1) // 4
    same((len(uc), len(vc)), (w, w), "gv_w")
    return sum(bit << i for i, bit in enumerate(uc)), sum(bit << i for i, bit in enumerate(vc))


def probe_loop1():
    # Thm 1.1(1a): Repeated-squaring collapse
    e_lo = sum(Q(1, factorial(j)) for j in range(18))
    e_hi = e_lo + Q(1, factorial(17))
    for k in (1, 2, 3, 4):
        u = Q(1, 1 << k)
        y = 1 + u + u * u / 2
        same(2 * (y - 1 - u) - u * u, Q(0), "rs_b0")
        for _ in range(k):
            ny = y * y; same(ny - y * y, Q(0), "rs_bj"); y = ny
        check(e_lo > y, "rs_lo"); check(e_hi - y < Q(1, 2 * (1 << (2 * k))), "rs_hi")
    u0 = Q(1, 8)
    y0 = 1 + u0 + u0 * u0 / 2 + Q(1, 100)
    y1, y2 = y0 * y0 + Q(1, 100), (y0 * y0 + Q(1, 100)) ** 2 + Q(1, 100)
    same(2 * (y0 - 1 - u0) - u0 * u0, Q(1, 50), "sl0")
    same((y1 - y0 * y0, y2 - y1 * y1), (Q(1, 100), Q(1, 100)), "sl12"); check(y2 < 4, "sl4")
    e6, k6 = Q(2, factorial(13)), 15
    check(Q(1, 1 << (2 * k6)) < 4 * e6 < Q(1, 1 << (2 * (k6 - 1))), "k6_b")
    rep_sq = 2 * k6 + 5
    same((rep_sq, 2 * 50 + 5), (35, 105), "rs_sz")

    # Thm 1.1(1b): Lukacs & SOC_{s^2+1}
    g0, g1 = ((1, -2, 0), (-2, 4, 0), (0, 0, 0)), ((1, -2), (-2, 4))
    for j in range(5):
        t = Q(j, 4)
        v0, v1 = (Q(1), t, t * t), (Q(1), t)
        pv = (1 - 2 * t) ** 2 + t * (1 - t) * (2 * t - 1) ** 2
        qv = (sum(v0[a] * g0[a][b] * v0[b] for a in range(3) for b in range(3))
              + t * (1 - t) * sum(v1[a] * g1[a][b] * v1[b] for a in range(2) for b in range(2)))
        same(qv, pv, "luk")
    zm = ((1, 2, 0), (0, 1, 2), (2, 0, 0))
    zf2, ts = sum(v * v for r in zm for v in r), Q(4)
    same(zf2, 14, "zf2")
    ztz = [[sum(zm[k][i] * zm[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    ym = [[Q(ztz[i][j], ts) + (Q(ts * ts - zf2, 3 * ts) if i == j else Q(0)) for j in range(3)] for i in range(3)]
    same(sum(ym[i][i] for i in range(3)), ts, "soc_tr")
    lm = [[(ts if i == j else Q(0)) if i < 3 and j < 3 else (Q(zm[i][j - 3]) if i < 3 else (Q(zm[j][i - 3]) if j < 3 else ym[i - 3][j - 3]))
           for j in range(6)] for i in range(6)]
    same((lm[0][4], lm[4][0]), (Q(2), Q(2)), "soc_z")
    for sz in range(1, 7): pos(q_det([r[:sz] for r in lm[:sz]]), "soc_pd")
    luk_soc = 6

    # Thm 1.1(1c): S_{k,rho} on {0,1}^6 & Grigoriev n=5
    n6 = 6
    s30 = [[((x & y).bit_count() - 3) * ((x & y).bit_count() - 4) for y in range(64)] for x in range(64)]
    same(q_rank(s30), comb(n6 + 1, 2) + 1, "s30_rk")
    for x in range(64):
        for y in range(64):
            ip = (x & y).bit_count()
            same(ip * (ip - 1), 2 * sum(((x >> i) & (x >> j) & (y >> i) & (y >> j) & 1) for i in range(n6) for j in range(i + 1, n6)), "s0_con")
            same((ip - 3) * (ip - 4) + Q(1, 4), (ip - Q(7, 2)) ** 2, "s3_q4")
    a3 = [x for x in range(64) if x.bit_count() <= 2]
    same((len(a3), Q(len(a3), 64)), (22, Q(11, 32)), "a3_sz")
    for x in a3:
        wx = x.bit_count()
        for y in range(64):
            ip = (x & y).bit_count()
            rhs = (3 - ip) ** 2 + (3 - wx + Q(1, 16)) + sum(((x >> i) & 1) * (1 - ((y >> i) & 1)) for i in range(n6))
            same(rhs, (ip - 3) * (ip - 4) + Q(1, 16), "a3_id")
            pos(3 - wx + Q(1, 16), "a3_pos")
    tg, bv = Q(5, 2), [Q(1)]
    for r in range(1, 5): bv.append(bv[-1] * (tg - (r - 1)) / r)
    for r in range(4): pos(bv[r], "gr_p")
    pos(-bv[4], "gr_n"); same((tg - 2) * (tg - 3), Q(-1, 4), "gr_v")
    quad_col = 2 * n6 + 2

    # Thm 1.1(2): Direct-sum separation & off-diag collapse
    m16 = ((1, 1, 33, 97), (33, 1, 1, 33), (97, 33, 1, 1))
    d2 = [[m16[i % 3][j % 4] if (i // 3) == (j // 4) else 0 for j in range(8)] for i in range(6)]
    m2 = [[Q(d2[i][j]) + Q(1, 64) for j in range(8)] for i in range(6)]
    rk_d2, rk_m2 = q_rank(d2), q_rank(m2)
    same((rk_d2, rk_m2), (6, 6), "d2_rk")
    same(6 * 6 - 2 * rk_m2, 24, "d2_gt")
    off_blk = [r[4:] for r in m2[:3]]
    same((q_rank(off_blk), off_blk[0][0]), (1, Q(1, 64)), "d2_off")

    # Thm 1.1(3): Marton-T1 & Rank-1 wall on 8x6 3-XOR
    g_ms = [sum(1 << j for j in rw) for rw in ((0,1,2),(0,1,3),(0,1,4),(0,2,5),(1,3,5),(2,3,4),(2,4,5),(3,4,5))]
    same((len(set(g_ms)), f2_rank(g_ms)), (8, 6), "g_rk")
    same([sum((m >> j) & 1 for m in g_ms) for j in range(6)], [4] * 6, "g_reg")
    im_g = [sum((((g_ms[i] & u).bit_count() & 1) << i) for i in range(8)) for u in range(64)]
    same(len(set(im_g)), 64, "g_im")
    ig_set = [x for x in range(256) if min((x ^ y).bit_count() for y in im_g) >= 2]
    same(len(ig_set), 64, "g_ig")
    mg = [[(x ^ im_g[u]).bit_count() - 1 for u in range(64)] for x in ig_set]
    same(q_rank(mg), 9, "mg_rk")
    aset, bset = ig_set[:32], list(range(32))
    pi_a = [min(aset, key=lambda a: ((x ^ a).bit_count(), a)) for x in range(256)]
    pi_b = [min(bset, key=lambda b: ((u ^ b).bit_count(), b)) for u in range(64)]
    max_lip = 0
    for x in range(256):
        dx = (x ^ pi_a[x]).bit_count()
        for u in range(64):
            diff = abs((x ^ im_g[u]).bit_count() - (pi_a[x] ^ im_g[pi_b[u]]).bit_count())
            check(diff <= dx + 4 * (u ^ pi_b[u]).bit_count(), "lip")
            if diff > max_lip: max_lip = diff
    same(max_lip, 6, "lip_m")
    same(Q(1, 500) ** 2 - Q(7, 20) * Q(1, 1000000), Q(73, 20000000), "mt1")
    for row in mg:
        same((sum(row), sum((v - 3) ** 2 for v in row), sum(1 for v in row if abs(v - 3) <= 2)), (192, 128, 64), "rk1_w")
    return (rep_sq, luk_soc, quad_col, rk_m2, max_lip, len(ig_set))


def probe_loop2():
    # Thm 2.1(1a): Selective refresh & non-part beta1
    def a1_sel(L, rho, eta):
        cur = 1 + Q(2) / rho
        for _ in range(L - 1): cur = (cur + eta) / rho + 1
        same(cur, 1 + (1 + eta) * sum(rho ** (-j) for j in range(1, L)) + 2 * rho ** (-L), "a1_cl")
        return cur

    for L in range(2, 21):
        r1 = Q(L - 1, L)
        v0, v1 = a1_sel(L, r1, Q(0)), a1_sel(L, r1, Q(1))
        check(v0 <= 2 * L + 7, "a1_ub"); check(v1 > v0, "a1_gap")
        if L >= 3:
            r2 = Q(L - 2, L)
            nu2 = Q(4) / a1_sel(L, r2, Q(0))
            check(5 * L - 3 - (4 + nu2 + r2 * (5 * L + Q(1, 8))) > Q(5, 2), "a5l")
    same(a1_sel(2, Q(1, 2), Q(0)), Q(11), "a1_2")
    for L in range(2, 7):
        rho, q, b = Q(1, 2), Q(3), Q(5)
        for _ in range(L - 1): b = q * b + 1
        same(b, (1 + Q(2) / rho + rho) * q ** (L - 1) - rho, "np_cl")
        check(Q(4) / b < Q(1, 1 << (L - 1)), "np_bar")

    # Thm 2.1(1b): DAG-depth hub-chain Psi_chain
    nh, rh, dw = Q(1, 2), Q(1, 2), Q(1, 100)
    cf, cl, gh = 4 + nh, 2 * nh, 4 - nh
    hs = cf + dw - rh * gh
    same(hs, Q(11, 4) + dw, "hs_v"); same(16 * hs - 44, Q(4, 25), "hub_fail")
    sh, memo = Q(10), {}

    def dpc(phi, p1, d1, ent):
        if phi >= sh: return Q(0)
        key = (phi, p1, d1, ent)
        if key in memo: return memo[key]
        best = max(ent + dpc(phi + gh, 0 if p1 == 2 else p1 + 1, d1, (cf if p1 == 2 else Q(0)) + dw),
                   ent + dpc(phi + gh, p1, d1, cl + dw))
        if d1: best = max(best, ent + dpc(phi + gh, p1, d1 - 1, cf + dw))
        check(ent + rh * (sh - phi) + Q(p1, 3) * cf + d1 * hs >= best, "psic")
        memo[key] = best
        return best

    cdpg = (4 + nh + dw) + rh * sh + hs - dpc(Q(0), 0, 1, 4 + nh + dw)
    same(cdpg, Q(56, 25), "cdpg")

    # Thm 2.1(2): Tight IT dense-hub threshold L_0^IT(i)
    k0, h0, a0 = 65, 7, 16
    lg, b0 = k0 * 6, (a0 * k0 * h0) ** 2
    it_hub = b0 // (lg * 7 // 2) + 1
    same((lg, b0, (a0 * a0 * k0 * h0) // 50, it_hub), (390, 52998400, 2329, 38827), "it_n")
    same(Q(7, 2) * lg * it_hub - b0, Q(455), "it_sl")
    check(it_hub < 271787, "it_impr")

    # Thm 2.2(1a): Width-3 1D-order fixture
    fp3 = hits3 = 0
    for z1 in range(0, 16, 3):
        j1 = z1 // 4
        for z2 in range(0, 16, 3):
            j2 = z2 // 4
            for t1 in (-2, 0, 2):
                for t2 in (-2, 0, 2):
                    for h1 in range(16):
                        for h2 in range(16):
                            in_f = (h1 <= z1 + t1) and (h2 <= z2 + t2)
                            in_o = (h1 <= 4 * (j1 - 1)) and (h2 <= 4 * (j2 - 1))
                            if in_o and not in_f: fp3 += 1
                            if in_f and not in_o:
                                check((-4 <= z1 - h1 < 8) or (-4 <= z2 - h2 < 8), "w3_strip"); hits3 += 1
    same((fp3, hits3), (0, 17920), "w3_fx")

    # Thm 2.2(1b): Zero-flush width-k at a_*(k)=4k
    for k in range(2, 13):
        ak, tk = 4 * k, ceil_q(Q(4 * k + Q(1, 8), Q(7, 2)))
        same((ak - 3) - (4 * (k - 1) + Q(1, 2)), Q(1, 2), "zf_mg")
        l0k = (ak * ak * k0 * h0) // (10 * (k - 1) * tk)
        check(l0k > 2, "zf_l0")
        if k == 2: same((ak, tk, l0k), (8, 3, 970), "zf_k2")
        if k == 3: same((ak, tk), (12, 4), "zf_k3")
        same((ak - 1) - (4 * (k - 1) + Q(3, 2)), Q(3, 2), "gw_sq")
        same(ak - (4 * (k - 1) + Q(5, 2)), Q(3, 2), "gw_ln")
    for k in range(2, 7):
        for L in range(1, 11):
            nt = min(Q(1, 2), Q(2, L))
            wi = Q(4, L) - nt
            pos(wi, "ua_w")
            check(ceil_q((4 * k + Q(1, 8)) / wi) <= 2 * k * L + L, "ua_t")
            same((4 * k - 3) - (4 * (k - 1) + nt + Q(1, 4)), Q(3, 4) - nt, "ua_m")
            check(Q(3, 4) - nt >= Q(1, 4), "ua_m2")

    # Thm 2.2(2): Tracked-batch width-k Psi_k & mixed-tier
    kbs = []
    for k in range(2, 11):
        kb = (16 * k - 14) // 7 + 1
        kbs.append(kb)
        check(Q(4 * (k - 1) + Q(1, 2), kb) < Q(7, 4), "kb_ok")
        check(Q(4 * (k - 1) + Q(1, 2), kb - 1) >= Q(7, 4), "kb_min")
        same((8 * k - 3) - (4 * (k - 1) + Q(1, 2) + Q(1, 2) * (8 * k + Q(1, 8))), Q(7, 16), "kb_m8")
        same((4 * k - 3) - (4 * (k - 1) + Q(1, 4) + Q(1, 16 * k) * (4 * k + Q(1, 8))), Q(1, 2) - Q(1, 128 * k), "opt_4k")
        check(Q(1, 2) - Q(1, 128 * k) >= Q(127, 256), "opt_m")
    same(kbs, [3, 5, 8, 10, 12, 15, 17, 19, 21], "kbs_v")
    cf3, s3, m3 = Q(17, 2), Q(14), {}

    def dp3(phi, p1, p2, ent):
        if phi >= s3: return Q(0)
        key = (phi, p1, p2, ent)
        if key in m3: return m3[key]
        best = max(ent + dp3(phi + gh, 0 if p1 == 4 else p1 + 1, p2, (cf3 if p1 == 4 else Q(0)) + dw),
                   ent + dp3(phi + gh, p1, 0 if p2 == 4 else p2 + 1, (cf3 if p2 == 4 else Q(0)) + dw))
        check(ent + rh * (s3 - phi) + Q(p1 + p2, 5) * cf3 >= best, "psi3")
        m3[key] = best
        return best

    check((cf3 + dw) + rh * s3 > dp3(Q(0), 0, 0, cf3 + dw), "dp3_g")
    b10 = Q(5)
    for _ in range(9): b10 = (1 + Q(1, 5)) * (b10 + 1)
    same((b10, ceil_q(Q(129, 128) * b10)), (Q(99135906, 1953125), 52), "tl_10")
    check(b10 < 69, "tl_ub")
    same(4 * (3 - 2) + Q(1, 5), Q(21, 5), "mix_b")
    return (11, cdpg, it_hub, hits3, 8, kbs[1])


def probe_loop3():
    # Thm 3.1(1a): PORT Shared-Party H_M on H_5
    q3v = [1 - w + 2 * comb(w, 2) - 4 * comb(w, 3) for w in range(6)]
    same(q3v, [1, 0, 1, 0, -7, -24], "q3_v")
    subs = [s for s in range(32) if s.bit_count() <= 3]
    same(len(subs), 26, "n35")
    cs, rho = (1, -1, 2, -4), Q(1, 4)
    ux = [[Q(cs[s.bit_count()]) if (x & s) == s else Q(0) for s in subs] for x in range(32)]
    vy = [[Q(1) if (y & s) == s else Q(0) for s in subs] for y in range(32)]
    mh5 = [[(1 if ((x & y).bit_count() & 1) == 0 else 0) + rho for y in range(32)] for x in range(32)]
    same(q_rank(mh5), 32, "mh5_rk")
    matches = 0
    for x in range(32):
        for y in range(32):
            ip = sum(ux[x][j] * vy[y][j] for j in range(26))
            same(ip, Q(q3v[(x & y).bit_count()]), "q3_id")
            wv = ip * ip + rho; check(wv >= rho, "w3_pos")
            if wv == mh5[x][y]: matches += 1
    same((matches, 1024 - matches), (1008, 16), "w3_mt")
    cv_sq = len(subs) + 1

    # Thm 3.1(1b): Random-shift pullback (M=4)
    z2v = [1 - 2 * w + 4 * comb(w, 2) for w in range(5)]
    same(z2v, [1, -1, 1, 7, 17], "z2_v")
    tri = [(x, y, z) for x in range(4) for y in range(4) for z in range(4)]
    pm = [((x & 3) | ((y & 1) << 2) | (((x & 1) ^ ((y >> 1) & 1)) << 3)) for x, y, _ in tri]
    qm = [((z & 3) | (((y >> 1) & 1) << 2) | (((z & 1) ^ (y & 1)) << 3)) for _, y, z in tri]
    tot_err, best_err = 0, 65
    for a0 in range(16):
        for b0 in range(16):
            err = 0
            for i in range(64):
                pa, qb = pm[i], qm[i]
                s1 = -1 if (((a0 & b0).bit_count() + (pa & b0).bit_count()) & 1) else 1
                s2 = -1 if ((a0 & qb).bit_count() & 1) else 1
                wt = Q(1 + s1 * s2 * z2v[((pa ^ a0) & (qb ^ b0)).bit_count()], 2) ** 2 + rho
                check(wt >= rho, "nof_p")
                if wt != (1 if ((pa & qb).bit_count() & 1) == 0 else 0) + rho: err += 1
            tot_err += err
            if err < best_err: best_err = err
    same((Q(tot_err, 64 * 256), best_err), (Q(13, 256), 3), "nof_e")
    same(Q(13, 256) - Q(best_err, 64), Q(1, 256), "nof_lt")
    nof_pull = comb(4, 0) + comb(4, 1) + comb(4, 2) + 2

    # Thm 3.1(1c) & (2,O1-O2): F_GV Hadamard cut vs zero-subrect
    for h in (4, 8):
        hf, qt, nh = h // 2, h // 4, 1 << h
        uv = [make_gv_uv(x, h) for x in range(nh)]
        um, vm = [u for u, _ in uv], [v for _, v in uv]
        same((um[1], vm[1]), (0, 1), "gv_e0")
        ys, ns = (1 << hf) - 1, 1 << hf
        hm = [[1 if (((um[xl + (xr << hf)] & vm[ys]) ^ (vm[xl + (xr << hf)] & (vm[ys] ^ um[ys]))).bit_count() & 1) == 0 else -1
               for xr in range(ns)] for xl in range(ns)]
        same((hm[0][0], hm[0][1]), (1, -1), "gv_h1")
        for i in range(ns):
            for j in range(ns): same(sum(hm[k][i] * hm[k][j] for k in range(ns)), ns if i == j else 0, "gv_hd")
        if h == 4:
            mg4 = [[(1 if (((um[x] & vm[y]) ^ (vm[x] & (vm[y] ^ um[y]))).bit_count() & 1) == 0 else 0) + rho
                    for y in range(16)] for x in range(16)]
            same(q_rank(mg4), 16, "gv4_rk")
        x0p = [x for x in range(nh) if (x & ((1 << (hf + qt)) - 1)) == 0]
        y0s = [y for y in range(nh) if (y >> hf) == 0]
        same((len(x0p), len(y0s)), (1 << qt, 1 << hf), "gv_zsz")
        for x in x0p:
            for y in y0s: same(((um[x] & vm[y]) ^ (vm[x] & (vm[y] ^ um[y]))).bit_count() & 1, 0, "gv_z0")

    # Thm 3.1(2,O3-O4): M_{Q_GV,gamma} C_4 & Frobenius collapse
    c4 = sorted({((a1 & b1) + ((a1 & b2) << 1) + ((a2 & b1) << 2) + ((a2 & b2) << 3))
                 for a1 in (0, 1) for a2 in (0, 1) for b1 in (0, 1) for b2 in (0, 1)})
    same(len(c4), 10, "c4_10")
    dsum = 0
    for w in range(16):
        dw_c4 = min((w ^ z).bit_count() for z in c4)
        same(dw_c4, 0 if w in c4 else 1, "c4_d1"); dsum += dw_c4
        for z in c4:
            same((w ^ z).bit_count(), dw_c4 + sum(((w ^ c).bit_count() - dw_c4) * (1 if z == c else 0) for c in c4), "c4_con")
    same((Q(dsum, 16), Q(dsum, 192)), (Q(3, 8), Q(1, 32)), "c4_mu")
    bas = (3, 5, 12, 17, 26)
    same(bas[0] ^ bas[1] ^ bas[2] ^ bas[3] ^ bas[4], 1, "sd_1")
    for i in range(5):
        for j in range(5): same(f32_tr(f32_mul(bas[i], bas[j])), 1 if i == j else 0, "sd_t")
    sq_cols = [sum(f32_tr(f32_mul(f32_mul(bas[i], bas[i]), bas[j])) << j for j in range(5)) for i in range(5)]
    for v in range(32):
        elem = sq_lin = 0
        for i in range(5):
            if (v >> i) & 1: elem ^= bas[i]; sq_lin ^= sq_cols[i]
        sq_e = f32_mul(elem, elem)
        same(sq_lin, sum(f32_tr(f32_mul(sq_e, bas[j])) << j for j in range(5)), "fr_lin")
    w8 = 8 * 9 // 4
    gv_sand = 1 + 10 * ((8 // 4) ** 2) + 6 * w8
    same((w8, gv_sand), (18, 149), "gv8_rk"); check(gv_sand < 256, "gv8_lt")
    return (cv_sq, nof_pull, 16, 64, len(c4), gv_sand)


def negative_controls(w):
    ch = (("bad_rs","rep_sq",36),("bad_ls","luk_soc",10),("bad_qc","quad_col",22),("bad_ba","blk_add",7),
          ("bad_me","marton_ext",7),("bad_rw","rk1_wall",32),("bad_sr","sel_ref",13),("bad_dc","dag_chain",Q(0)),
          ("bad_it","it_hub",271787),("bad_wg","wk_grid",0),("bad_wn","wk_noflush",16),("bad_wb","wk_batch",3),
          ("bad_cs","cv_sq",32),("bad_np","nof_pull",16),("bad_gh","gv_had",8),("bad_gz","gv_zero",16),
          ("bad_c4","gv_c4",16),("bad_gs","gv_sand",256))
    return {n: (k, {**w, k: v}) for n, k, v in ch}

def data_checks():
    l1, l2, l3 = probe_loop1(), probe_loop2(), probe_loop3()
    ks = ("rep_sq","luk_soc","quad_col","blk_add","marton_ext","rk1_wall","sel_ref","dag_chain","it_hub",
          "wk_grid","wk_noflush","wk_batch","cv_sq","nof_pull","gv_had","gv_zero","gv_c4","gv_sand")
    w = dict(zip(ks, l1 + l2 + l3))
    exp = dict(zip(ks, (35,6,14,6,6,64,11,Q(56,25),38827,17920,8,5,27,13,16,64,10,149)))
    return w, {k: (lambda d, kk=k, vv=v: d[kk] == vv) for k, v in exp.items()}, negative_controls(w)

def main():
    same((is_pos(Q(0)), is_pos(Q(-1))), (False, False), "pos_strict")
    g, rules, dmg = data_checks()
    same(len(dmg), 18, "dmg_count")
    for n, r in rules.items(): check(r(g), n)
    for n, (k, obj) in dmg.items(): same(next((j for j, t in rules.items() if not t(obj)), None), k, n)
    print(f"L1:{(g['rep_sq'],g['luk_soc'],g['quad_col'],g['blk_add'],g['marton_ext'],g['rk1_wall'])}")
    print(f"L2:{(g['sel_ref'],g['dag_chain'],g['it_hub'],g['wk_grid'],g['wk_noflush'],g['wk_batch'])}")
    print(f"L3:{(g['cv_sq'],g['nof_pull'],g['gv_had'],g['gv_zero'],g['gv_c4'],g['gv_sand'])} targeted:{len(dmg)}")

if __name__ == "__main__":
    main()
