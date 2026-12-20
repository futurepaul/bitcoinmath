#!/usr/bin/env python3
"""Seam 75N probe: linear-L/k-batch R(CP), zero-seed PSD SP, 74W SPLIT PORT & all-m LCD."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def check(c, name):
    if c is not True:
        raise RuntimeError(name)


def same(o, e, name):
    if o != e:
        raise ValueError((name, o, e))


def is_pos(q):
    return q > 0


def pos(q, name):
    check(is_pos(q), name)


def ceil_q(q):
    return -(-q.numerator // q.denominator)


def bits(seq):
    v = 0
    for i in seq:
        v += 1 << i
    return v


def f2_rank(rows):
    bs = []
    for r in rows:
        x = r
        for b in bs:
            if (x >> (b.bit_length() - 1)) & 1:
                x ^= b
        if x != 0:
            bs.append(x)
    return len(bs)


def gram_rank(rows):
    m = len(rows)
    return f2_rank([sum((1 << j) for j in range(m) if (rows[i] & rows[j]).bit_count() & 1)
                    for i in range(m)])


def q_pivots(vecs):
    n, bs, pivs = len(vecs[0]), {}, []
    for idx, vec in enumerate(vecs):
        cur = [Q(v) for v in vec]
        for pr in sorted(bs):
            f = cur[pr]
            if f != 0:
                bc = bs[pr]
                for r in range(pr, n):
                    cur[r] -= f * bc[r]
        nz = next((r for r, v in enumerate(cur) if v != 0), -1)
        if nz >= 0:
            inv = Q(1) / cur[nz]
            bs[nz] = tuple(v * inv for v in cur)
            pivs.append(idx)
    return pivs


def q_rank(rows):
    return len(q_pivots(rows))


def a_tr(L, rho):
    a = Q(1) + Q(2) / rho
    for _ in range(L - 1):
        a = (a + 1 + rho) / rho
    return a


def probe_loop1():
    # Thm 1.1: amortized linear-L schedule (a=10L, rho_L=1-1/L, nu_t=4/(6L+1))
    m10_lin, t10_uni = Q(0), 0
    for L in range(2, 21):
        rho, nu_t = Q(L - 1, L), Q(4, 6 * L + 1)
        gap_nu = Q(4) / a_tr(L, rho) - nu_t
        if L == 2:
            same(gap_nu, Q(0), "nu_tr2")
        else:
            pos(gap_nu, "nu_tr")
        d0 = Q(1, 4 * L)
        pos(nu_t / 2 - d0, "d0_half")
        pos((nu_t - d0) - Q(1, 3 * L), "nu_lb")
        m_lin = Q(10 * L) - 3 - (4 + nu_t + rho * (Q(10 * L) + Q(1, 8)))
        pos(m_lin - Q(267, 104), "mlin_lb")
        t_val = ceil_q((Q(10 * L) + Q(1, 8)) / (Q(2) * nu_t / rho))
        pos(Q(15 * L * L, 2) - t_val, "t_ub")
        if L == 10:
            m10_lin, t10_uni = m_lin, t_val
    same((m10_lin, t10_uni), (Q(13771, 4880), 688), "l1_10")

    # Exact backward-DP crossing elimination on L=3 (zero crossing penalty)
    rho3, nu3, lam3 = Q(2, 3), Q(4, 19), (Q(4), Q(34, 19), Q(16, 19))
    g3 = tuple(x - nu3 for x in lam3)
    c3 = (lam3[1] + nu3, lam3[2] + nu3, Q(2) * nu3)
    same(tuple(c3[i] - rho3 * g3[i] for i in range(3)), (Q(-10, 19), Q(0), Q(0)), "c_le_rg")
    a_stop, memo = Q(11, 2), {}

    def dp_w(phi, pi):
        if phi >= a_stop:
            return Q(0)
        key = (phi, pi)
        if key in memo:
            return memo[key]
        ent = (Q(4) + nu3) if pi < 0 else c3[pi]
        res = ent + max(dp_w(phi + g3[nxt], nxt) for nxt in range(3))
        pos(ent + rho3 * (a_stop - phi) - res + Q(1, 1000), "dp_ind")
        memo[key] = res
        return res

    dp_gap = (Q(4) + nu3 + rho3 * a_stop) - dp_w(Q(0), -1)
    same(dp_gap, Q(5, 57), "dp_gap")

    # Thm 1.2(1a): transverse k=3, rho=1/2, equal tiers lam_i=4, nu_t=1/2, a_*=16
    rho_h, nu_eq, d_wt = Q(1, 2), Q(1, 2), Q(1, 100)
    nu_eff = nu_eq - 3 * d_wt
    c_fl, c_last, g_b = Q(4) + nu_eff, 2 * nu_eff, Q(4) - nu_eq
    pos(rho_h - (d_wt + c_fl / 3) / g_b, "k3_rat")
    pos(rho_h - (d_wt + c_last) / g_b, "k3_last")
    k3_m16 = Q(16) - 3 - (Q(4) + nu_eq + rho_h * (Q(16) + Q(1, 8)))
    same((k3_m16, ceil_q((Q(16) + Q(1, 8)) / g_b)), (Q(7, 16), 5), "k3_16")
    same(d_wt + c_fl / 3, (c_fl + d_wt) - Q(2, 3) * c_fl, "toll_eq")

    # Tracked-batch invariant potential on finite (k=3, L=3) machine
    stop_b, memo_b = Q(10), {}

    def dp_b(phi, p1, p2, ent):
        if phi >= stop_b:
            return Q(0)
        key = (phi, p1, p2, ent)
        if key in memo_b:
            return memo_b[key]
        best = Q(0)
        for nxt in range(3):
            if nxt == 0:
                np1, np2, nc = (0, p2, c_fl + d_wt) if p1 == 2 else (p1 + 1, p2, d_wt)
            elif nxt == 1:
                np1, np2, nc = (p1, 0, c_fl + d_wt) if p2 == 2 else (p1, p2 + 1, d_wt)
            else:
                np1, np2, nc = p1, p2, c_last + d_wt
            cand = dp_b(phi + g_b, np1, np2, nc)
            if cand > best:
                best = cand
        res = ent + best
        pos(ent + rho_h * (stop_b - phi) + Q(p1 + p2, 3) * c_fl - res, "psi_inv")
        memo_b[key] = res
        return res

    b_ent = Q(4) + nu_eff + d_wt
    pos(b_ent + rho_h * stop_b - dp_b(Q(0), 0, 0, b_ent), "b_root")

    # Thm 1.2(1b): non-partitioned semi-batched (i<L k=L, i=L unbatched, rho=1/2)
    sb10_t = 0
    for L in range(1, 26):
        b = Q(5)
        for _ in range(L - 1):
            b = (1 + Q(2, L)) * (b + 1)
        same(b, (1 + Q(2, L)) ** (L - 1) * (Q(L, 2) + 6) - (Q(L, 2) + 1), "beta_cl")
        pos(Q(16, 5) * L + 37 - b, "beta_ub")
        nu_s = Q(4) / b
        m16 = Q(16) - 3 - (Q(4) + nu_s + Q(1, 2) * (Q(16) + Q(1, 8)))
        if L == 1:
            same(m16, Q(11, 80), "sb_l1")
        elif L == 2:
            same(m16, Q(29, 48), "sb_l2")
        else:
            pos(m16 - Q(29, 48), "sb_m16")
        if L == 10:
            sb10_t = ceil_q((Q(16) + Q(1, 8)) / (4 * nu_s))
    same(sb10_t, 52, "sb10_t")

    # Thm 1.2(2): General-position Pigeonhole ceiling in [-P0, P0]^k (k=3, P0=1 -> 18)
    pig_cap = (3 - 1) * (2 * 1 + 1) ** 2
    same(pig_cap, 18, "pig_cap")
    v19 = [(a, b, c) for a in (-1, 0, 1) for b in (-1, 0, 1) for c in (-1, 0, 1)
           if (a, b, c) != (0, 0, 0)][:19]
    by12 = {}
    for v in v19:
        by12.setdefault((v[0], v[1]), []).append(v)
    same(q_rank(next(vs for vs in by12.values() if len(vs) >= 3)[:3]), 2, "pig_dep")
    return (m10_lin, t10_uni, dp_gap, k3_m16, sb10_t, pig_cap)


C6 = (0, 0b000111, 0b111000, 0b111111)


def c6_iset():
    return [x for x in range(64) if min((x ^ y).bit_count() for y in C6) >= 2]


def probe_loop2():
    # Thm 2.1(1): Zero-seed Cube-Slice + Sylvester on [6, 2, 3] code M_{C, 1/4}
    iset = c6_iset()
    same(len(iset), 36, "c6_iset")
    asub = [x for x in iset if (x & 1) == 0][:16]
    av = [tuple(1 - 2 * ((x >> i) & 1) for i in range(6)) + (Q(x.bit_count()) - Q(3, 2),)
          for x in asub]
    bv = [tuple((y >> i) & 1 for i in range(6)) + (1,) for y in C6]
    da, db = q_rank(av), q_rank(bv)
    sm = [[Q((x ^ y).bit_count()) - Q(3, 2) for y in C6] for x in asub]
    same(sum(av[0][k] * bv[1][k] for k in range(7)), sm[0][1], "ab_dot")
    rk_sub = q_rank(sm)
    same((da, db, da + db - 7, rk_sub), (6, 3, 2, 3), "sylv_c6")
    same(Q(1, 4) - 2 * Q(1, 16), Q(1, 8), "r_2d")

    # Thm 2.1(2): Krawtchouk M_{<=2} on n=6 + Graded-Lex Groebner footprint
    n, d = 6, 2
    s2 = [s for j in range(d + 1) for s in combinations(range(n), j)]
    nd = len(s2)
    same(nd, 22, "nd_22")

    def chi(s, x):
        p = 0
        for i in s:
            p ^= (x >> i) & 1
        return -1 if p else 1

    kraw = [sum(sum(((-1) ** t) * comb(h, t) * comb(n - h, j - t)
                    for t in range(j + 1)) for j in range(d + 1)) for h in range(n + 1)]
    m_mat = [[nd + 1 + sum(chi(s, x) * chi(s, y) for s in s2) for y in range(64)]
             for x in range(64)]
    m2_min = 999
    for x in range(64):
        for y in range(64):
            val = m_mat[x][y]
            same(val, nd + 1 + kraw[(x ^ y).bit_count()], "kraw_id")
            if val < m2_min:
                m2_min = val
    same((m2_min, q_rank(m_mat)), (21, nd), "m2_min_rk")

    all_s = [s for j in range(n + 1) for s in combinations(range(n), j)]
    aset = [x for x in range(64) if x.bit_count() <= 3][:36]
    bset = [x for x in range(64) if x.bit_count() >= 3][:36]
    sa = {all_s[i] for i in q_pivots([tuple(1 if all((x >> i) & 1 for i in s) else 0
                                            for x in aset) for s in all_s])}
    sb = {all_s[i] for i in q_pivots([tuple(1 if all((y >> i) & 1 for i in s) else 0
                                            for y in bset) for s in all_s])}
    same((len(sa), len(sb)), (36, 36), "grob_sz")
    for fam in (sa, sb):
        for s in fam:
            for i in s:
                check(tuple(u for u in s if u != i) in fam, "down_cl")
    rka, rkb = sum(1 for s in sa if len(s) <= 2), sum(1 for s in sb if len(s) <= 2)
    grob_rk = q_rank([[m_mat[x][y] for y in bset] for x in aset])
    same((rka, rkb, rka + rkb - nd, grob_rk), (21, 22, 21, 21), "grob_rk")

    kk_rat = Q(2 * comb(55, 4), comb(60, 4)) - 1
    same(kk_rat, Q(12965, 32509), "kk_rat")
    pos(kk_rat - Q(1, 4), "kk_qtr")
    same(Q(2) * (1 - Q(10, 27)) - 1, Q(7, 27), "kk_lb")

    # Thm 2.2(1): Rectangular constant-weight-3 10x5 Toeplitz & Hankel period-k collapse
    s14 = ((1, 1, 0, 1, 0) * 3)[:14]
    toep = [[s14[i - j + 4] for j in range(5)] for i in range(10)]
    hank = [[s14[i + j] for j in range(5)] for i in range(10)]
    for mat in (toep, hank):
        for i in range(10):
            same(sum(mat[i]), 3, "cw3")
        for i in range(5):
            same(mat[i], mat[i + 5], "per_k")
    for i in range(5):
        for j in range(5):
            same(toep[i][j], toep[(i + 1) % 5][(j + 1) % 5], "circ5")

    # Thm 2.2(2): Abelian-Cayley Max-E3-LIN-2 collapse on Z_7 (14x7) & F_2^3 (16x8)
    g1 = [[1 if (j - i) % 7 in (0, 1, 3) else 0 for j in range(7)] for i in range(7)]
    g2 = [[1 if (j - i) % 7 in (0, 2, 5) else 0 for j in range(7)] for i in range(7)]
    gz7 = g1 + g2
    hz7 = [[g2[j][i] for i in range(7)] + [g1[j][i] for i in range(7)] for j in range(7)]
    f1 = [[1 if (i ^ j) in (0, 1, 2) else 0 for j in range(8)] for i in range(8)]
    f2 = [[1 if (i ^ j) in (0, 4, 7) else 0 for j in range(8)] for i in range(8)]
    gf8 = f1 + f2
    hf8 = [[f2[j][i] for i in range(8)] + [f1[j][i] for i in range(8)] for j in range(8)]
    for gm, hm, k in ((gz7, hz7, 7), (gf8, hf8, 8)):
        for h in hm:
            same(sum(h), 6, "cay_w6")
            for c in range(k):
                same(sum(gm[r][c] * h[r] for r in range(2 * k)) & 1, 0, "cay_dual")
        for c in range(2 * k):
            same(sum(hm[r][c] for r in range(k)), 3, "cay_deg3")

    xv, gam = [0] * 13 + [1], Q(1, 16)
    hx_wt = sum(sum(h[i] * xv[i] for i in range(14)) & 1 for h in hz7)
    lead = Q(hx_wt, 3) - gam * 14
    same((hx_wt, lead), (3, Q(1, 8)), "hx_lead")
    for u in range(128):
        y = [sum(gz7[r][c] * ((u >> c) & 1) for c in range(7)) & 1 for r in range(14)]
        lhs = Q(sum(xv[i] ^ y[i] for i in range(14))) - gam * 14
        rhs = lead
        for h in hz7:
            syn = sum(h[i] * xv[i] for i in range(14)) & 1
            loc = sum(xv[i] ^ y[i] for i in range(14) if h[i]) - syn
            check(loc >= 0, "loc_nn")
            rhs += Q(loc, 3)
        same(lhs, rhs, "conic_id")
    return (rk_sub, m2_min, grob_rk, kk_rat, 5, len(hz7) + len(hf8))


def eval_w0_inf(rows, nc):
    m, te, mp = len(rows), 0, 2
    for u, v in combinations(range(nc), 2):
        p0 = (1 << u) + (1 << v)
        p = p0
        for _ in range(nc):
            vis = [r for r in rows if (r & ~p).bit_count() <= 3]
            if len(vis) == m or f2_rank([r & ~p0 for r in vis]) < len(vis):
                return (-1, -1)
            proj = [r & ~p for r in vis]
            rk, np = f2_rank(proj), p
            for w in range(nc):
                if ((p >> w) & 1) == 0 and f2_rank(proj + [1 << w]) == rk:
                    np += 1 << w
            if np == p:
                break
            p = np
        te += p.bit_count() - 2
        if p.bit_count() > mp:
            mp = p.bit_count()
    return (te, mp)


def e2r(m, edges):
    rows = [0] * m
    for idx, (u, v) in enumerate(edges):
        rows[u] += 1 << idx
        rows[v] += 1 << idx
    return rows


def gm_edges(m):
    e = {(min(i, (i + d) % m), max(i, (i + d) % m)) for i in range(m) for d in (1, 2)}
    if m % 3 == 0 and m >= 9:
        e.remove((0, 1))
        e.remove((3, 5))
        e.add((0, 3))
        e.add((1, 5))
    return sorted(e)


def mmul(a, b):
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def msub(a, c):
    n = len(a)
    return [[a[i][j] - (c if i == j else 0) for j in range(n)] for i in range(n)]


def probe_loop3():
    # Thm 3.1: SPLIT PORT 74W.bilatmpo -> 75N.psdsp exact m=2 (192x64) witness
    def s3(v, s):
        bs = (v & 1, (v >> 1) & 1, (v >> 2) & 1)
        return bs[s % 3] + 2 * bs[(1 + s) % 3] + 4 * bs[(2 + s) % 3]

    def p0(u, v):
        return ((u & 1) & ((v >> 1) & 1)) ^ (((u >> 1) & 1) & (v & 1))

    f2 = [[-1 if (p0(u1, v1) ^ p0(s3(u2, s1), s3(v2, s1))) else 1
           for v1 in range(8) for v2 in range(8)]
          for s1 in range(3) for u1 in range(8) for u2 in range(8)]
    m_mpo = [[(3 - v) // 2 for v in r] for r in f2]
    same((min(min(r) for r in m_mpo), max(max(r) for r in m_mpo), m_mpo[0][0]), (1, 2, 1), "mpo_pos")
    mpo_rk = q_rank(m_mpo)
    same(mpo_rk, 28, "mpo_rk")

    g2 = [[sum(f2[r][c1] * f2[r][c2] for r in range(192)) for c2 in range(64)] for c1 in range(64)]
    sc = 192 * 64
    same(Q(sum(g2[i][i] for i in range(64)), sc), Q(1), "g2_tr1")
    pm = mmul(mmul(mmul(g2, msub(g2, sc // 16)), msub(g2, sc // 24)), msub(g2, sc // 48))
    same(sum(abs(x) for r in pm for x in r), 0, "g2_poly")
    same(64 - q_rank(msub(g2, sc // 16)), 4, "eig16")
    same(q_rank([[m_mpo[x][y] for y in range(32)] for x in range(96)]), 24, "mpo_sub")

    # Negative half: low-real-rank [6,2,3] M_{C,1/4} spectral cap
    mlr = [[Q((x ^ y).bit_count()) - Q(3, 2) for y in C6] for x in c6_iset()]
    rk_lr = q_rank(mlr)
    glr = [[sum(mlr[r][c1] * mlr[r][c2] for r in range(36)) for c2 in range(4)] for c1 in range(4)]
    tr1 = sum(glr[i][i] for i in range(4))
    tr2 = sum(glr[i][k] * glr[k][i] for i in range(4) for k in range(4))
    same((rk_lr, tr1, tr2), (3, Q(396), Q(107568)), "lr_tr")
    pos(rk_lr * tr2 - tr1 * tr1, "lr_cap")

    # Thm 3.2(1): Alternating-Gram Parity Law + 1-wire hull-drop
    w6 = tuple(bits(r) for r in ((0,5,6,8),(1,4,5,7),(2,3,8,9),(0,3,6,7),(0,4,6,9),(0,1,2,6)))
    w7 = tuple(bits(r) for r in ((1,2,3,7),(5,7,8,9),(1,2,4,5),(2,3,5,9),(0,4,8,9),(2,6,7,9),(0,5,6,7)))
    par_w6 = f2_rank(w6) - gram_rank(w6)
    same((par_w6, f2_rank(w7) - gram_rank(w7)), (3, 0), "par_w67")
    ro = e2r(6, gm_edges(6))
    same(f2_rank(ro) - gram_rank(ro), 3, "oct_h3")
    io = [i for i in range(12) if (ro[0] >> i) & 1]
    for p2 in ((0, 1), (0, 2), (0, 3)):
        a = (1 << io[p2[0]]) + (1 << io[p2[1]])
        nr = ro[1:] + [a + (1 << 12), (ro[0] ^ a) + (1 << 12)]
        same(f2_rank(nr) - gram_rank(nr), 2, "oct_drop")

    e6 = ((0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,2),(0,3),(1,3),(1,4),(2,5),(4,5))
    same(min(sum(1 for u, v in e6 if ((mk >> u) & 1) != ((mk >> v) & 1))
             for mk in range(1, 63)), 4, "g6_mc4")
    r6 = e2r(6, e6)
    same(f2_rank(r6) - gram_rank(r6), 1, "g6_h1")
    i6 = [i for i in range(12) if (r6[0] >> i) & 1]
    a6 = (1 << i6[0]) + (1 << i6[1])
    nr6 = r6[1:] + [a6 + (1 << 12), (r6[0] ^ a6) + (1 << 12)]
    same((f2_rank(nr6) - gram_rank(nr6), eval_w0_inf(nr6, 13)), (0, (6, 3)), "g6_lcd")

    # Thm 3.2(2-3): 2-Ham decomp, odd pure LCD, all-m mixed LCD, alt-inv
    ham_ok = 0
    for m in (9, 12, 15, 18):
        el = set(gm_edges(m))
        hv = [0, 3, 4, 2, 1, 5] + list(range(6, m))
        h1 = {(min(hv[i], hv[(i + 1) % m]), max(hv[i], hv[(i + 1) % m])) for i in range(m)}
        check(h1.issubset(el), "h1_sub")
        same(len(h1), m, "h1_len")
        adj = {i: [] for i in range(m)}
        for u, v in el - h1:
            adj[u].append(v)
            adj[v].append(u)
        vis, prev, cur = {0}, 0, adj[0][0]
        for _ in range(m):
            if cur == 0:
                break
            vis.add(cur)
            prev, cur = cur, adj[cur][0] if adj[cur][1] == prev else adj[cur][1]
        same(len(vis), m, "h2_ham")
        ham_ok += 1
    for m in range(5, 20, 2):
        rm = e2r(m, gm_edges(m))
        same(f2_rank(rm) - gram_rank(rm), 0, "odd_lcd")

    allm_cnt = 1
    for m in range(7, 19):
        el = gm_edges(m)
        rm, nc = e2r(m, el), len(el)
        ea = ((0, 2), (0, m - 2)) if m % 6 == 0 else (((0, 2), (0, 3)) if m % 3 == 0 else ((0, 1), (0, 2)))
        am = (1 << el.index(ea[0])) + (1 << el.index(ea[1]))
        nrm = rm[1:] + [am + (1 << nc), (rm[0] ^ am) + (1 << nc)]
        same(f2_rank(nrm) - gram_rank(nrm), 0, "allm_lcd")
        cols = [sum(((nrm[r] >> c) & 1) << r for r in range(len(nrm))) for c in range(nc + 1)]
        same(len(set(cols)), nc + 1, "twin_free")
        if m <= 10:
            same(eval_w0_inf(nrm, nc + 1), (6, 3), "allm_w0")
        allm_cnt += 1

    r7 = e2r(7, gm_edges(7))
    ared = [sum((1 << j) for j in range(6) if (r7[i + 1] & r7[j + 1]).bit_count() & 1) for i in range(6)]
    aug = [(ared[i], 1 << i) for i in range(6)]
    for col in range(6):
        piv = next(i for i in range(col, 6) if (aug[i][0] >> col) & 1)
        aug[col], aug[piv] = aug[piv], aug[col]
        for i in range(6):
            if i != col and ((aug[i][0] >> col) & 1):
                aug[i] = (aug[i][0] ^ aug[col][0], aug[i][1] ^ aug[col][1])
    ainv = [aug[i][1] for i in range(6)]
    for i in range(6):
        same(sum((1 << j) for j in range(6)
                 if sum(((ared[i] >> k) & 1) & ((ainv[k] >> j) & 1) for k in range(6)) & 1),
             1 << i, "ainv_id")
    alt_zeros = 0
    for a in range(64):
        qf = 0
        for i in range(6):
            if (a >> i) & 1:
                qf ^= (ainv[i] & a).bit_count() & 1
        same(qf, 0, "alt_qf0")
        alt_zeros += 1
    return (mpo_rk, rk_lr, par_w6, ham_ok, allm_cnt, alt_zeros)


def negative_controls(w):
    ch = (("bad_m10","m10_lin",Q(2)),("bad_t10","t10_uni",1907),("bad_dp","dp_gap",Q(0)),
          ("bad_k3m","k3_m16",Q(1,2)),("bad_sb10","sb10_t",100),("bad_pig","pig_cap",19),
          ("bad_sylv","sylv_c6",1),("bad_m2min","m2_min",0),("bad_grob","grob_rk",16),
          ("bad_kk","kk_rat",Q(1,4)),("bad_toep","toep_d2",4),("bad_cay","cay_w6",14),
          ("bad_mpo","mpo_rk",16),("bad_neg","mpo_neg",7),("bad_par","par_w6",0),
          ("bad_ham","ham_g9",3),("bad_allm","allm_lcd",12),("bad_alt","alt_inv",63))
    return {n: (k, {**w, k: v}) for n, k, v in ch}

def data_checks():
    l1, l2, l3 = probe_loop1(), probe_loop2(), probe_loop3()
    ks = ("m10_lin","t10_uni","dp_gap","k3_m16","sb10_t","pig_cap",
          "sylv_c6","m2_min","grob_rk","kk_rat","toep_d2","cay_w6",
          "mpo_rk","mpo_neg","par_w6","ham_g9","allm_lcd","alt_inv")
    w = dict(zip(ks, l1 + l2 + l3))
    exp = dict(zip(ks, (Q(13771,4880),688,Q(5,57),Q(7,16),52,18,3,21,21,Q(12965,32509),5,15,28,3,3,4,13,64)))
    rules = {k: (lambda d, kk=k, vv=v: d[kk] == vv) for k, v in exp.items()}
    return w, rules, negative_controls(w)

def main():
    same((is_pos(Q(0)), is_pos(Q(-1))), (False, False), "pos_strict")
    g, rules, dmg = data_checks()
    same(len(dmg), 18, "dmg_count")
    for n, r in rules.items():
        check(r(g), n)
    for n, (k, obj) in dmg.items():
        same(next((j for j, t in rules.items() if not t(obj)), None), k, n)
    print(f"L1:{(g['m10_lin'],g['t10_uni'],g['dp_gap'],g['k3_m16'],g['sb10_t'],g['pig_cap'])}")
    print(f"L2:{(g['sylv_c6'],g['m2_min'],g['grob_rk'],g['kk_rat'],g['toep_d2'],g['cay_w6'])}")
    print(f"L3:{(g['mpo_rk'],g['mpo_neg'],g['par_w6'],g['ham_g9'],g['allm_lcd'],g['alt_inv'])} targeted:{len(dmg)}")


if __name__ == "__main__":
    main()
