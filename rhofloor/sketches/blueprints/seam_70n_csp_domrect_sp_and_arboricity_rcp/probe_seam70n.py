#!/usr/bin/env python3
"""Seam 70N exact probe: dyadic CSP SP, arboricity R(CP), N<=9 4-XOR, STOP 69S->70N."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, lcm


def check(cond, name):
    if cond is not True:
        raise RuntimeError(name)


def same(obs, exp, name):
    if obs != exp:
        raise ValueError((name, obs, exp))


def ceil_log2_frac(frac):
    p = 2
    for d in range(1, 256):
        if Q(p) >= frac:
            return d
        p *= 2
    raise RuntimeError("ceil_log2_frac")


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


def f2_basis(rows):
    basis = []
    for r in rows:
        x = r
        for b in basis:
            if (x ^ b) < x:
                x ^= b
        if x:
            basis.append(x)
            basis.sort(reverse=True)
    return tuple(basis)


def in_f2_span(x, basis):
    for b in basis:
        if (x ^ b) < x:
            x ^= b
    return x == 0


def in_q_span(vec, rows):
    if not rows:
        return all(v == 0 for v in vec)
    return q_rank(tuple(rows) + (vec,)) == q_rank(tuple(rows))


def in_open(val, lo, hi):
    return (lo is None or val > lo) and (hi is None or val < hi)


def build_median_tree(avals, mx, depth):
    levels = [[] for _ in range(depth)]
    leaves = []

    def rec(d, lo, hi, xs):
        if not xs:
            return
        if d == depth:
            leaves.append((lo, hi, tuple(xs)))
            return
        wt = sum((mx[x] for x in xs), Q(0))
        acc, med = Q(0), 0
        for z in sorted(set(avals[x] for x in xs)):
            acc += sum((mx[x] for x in xs if avals[x] == z), Q(0))
            if acc * 2 >= wt:
                med = z
                break
        lxs = tuple(x for x in xs if avals[x] < med)
        rxs = tuple(x for x in xs if avals[x] > med)
        check(sum((mx[x] for x in lxs), Q(0)) * 2 < wt, "left<1/2")
        check(sum((mx[x] for x in rxs), Q(0)) * 2 <= wt, "right<=1/2")
        levels[d].append((lo, hi, med, tuple(x for x in xs if avals[x] >= med)))
        rec(d + 1, lo, med, lxs)
        rec(d + 1, med, hi, rxs)

    rec(0, None, None, tuple(range(len(avals))))
    return tuple(tuple(lv) for lv in levels), tuple(leaves)


def dyadic_extract(alphas, betas, eq_x, eq_y, mx, my):
    w, nx, ny = len(alphas), len(mx), len(my)
    truth = tuple(
        (x, y) for x in range(nx) for y in range(ny)
        if eq_x[x] == eq_y[y] and all(alphas[r][x] + betas[r][y] >= 0 for r in range(w))
    )
    eps = sum((mx[x] * my[y] for x, y in truth), Q(0))
    depth = ceil_log2_frac(Q(2 * w) / eps)
    trees = tuple(build_median_tree(alphas[r], mx, depth) for r in range(w))
    bad = set()
    for r in range(w):
        lbad = Q(0)
        for lo, hi, xs in trees[r][1]:
            xm = sum((mx[x] for x in xs), Q(0))
            check(xm <= Q(1, 1 << depth), "leaf<=2^-D")
            ys = tuple(y for y in range(ny) if in_open(-betas[r][y], lo, hi))
            lbad += xm * sum((my[y] for y in ys), Q(0))
            for x in xs:
                for y in ys:
                    bad.add((x, y))
        check(lbad <= Q(1, 1 << depth), "bad<=2^-D")
    cov, best_r, best_s = {}, Q(0), Q(0)
    eq_vals = sorted(set(eq_x) & set(eq_y))
    for dv in product(range(depth), repeat=w):
        sm, sx, sy = Q(0), set(), set()
        for ns in product(*(trees[r][0][dv[r]] for r in range(w))):
            ab = set(ns[0][3])
            for r in range(1, w):
                ab &= set(ns[r][3])
            bb = {y for y in range(ny) if all(in_open(-betas[r][y], ns[r][0], ns[r][1]) and -betas[r][y] <= ns[r][2] for r in range(w))}
            for cv in eq_vals:
                aset = frozenset(x for x in ab if eq_x[x] == cv)
                bset = frozenset(y for y in bb if eq_y[y] == cv)
                if not aset or not bset:
                    continue
                check(sx.isdisjoint(aset), "sx_disj")
                check(sy.isdisjoint(bset), "sy_disj")
                sx |= aset
                sy |= bset
                rm = sum((mx[x] for x in aset), Q(0)) * sum((my[y] for y in bset), Q(0))
                sm += rm
                if rm > best_r:
                    best_r = rm
                for x in aset:
                    for y in bset:
                        same(eq_x[x], eq_y[y], "rect_eq")
                        check(all(alphas[r][x] + betas[r][y] >= 0 for r in range(w)), "in_T")
                        check((x, y) not in cov, "glob_disj")
                        cov[(x, y)] = dv
        if sm > best_s:
            best_s = sm
    check(set(truth) - bad <= set(cov), "covered")
    b70 = (eps * eps) / Q(4 * (depth ** (2 * w)))
    check(best_s * (depth ** w) * 2 >= eps, "slice_lb")
    check(best_r >= b70, "dyadic_lb")
    return eps, depth, best_r, b70, len(cov)


def max_rect_bip(nx, ny, masks):
    best, fy = 0, (1 << ny) - 1
    for r in range(1, nx + 1):
        for rows in combinations(range(nx), r):
            c = fy
            for row in rows:
                c &= masks[row]
            area = r * c.bit_count()
            if area > best:
                best = area
    return best


@cache
def loop1_dyadic_csp():
    mx = (Q(3, 16), Q(1, 16), Q(1, 8), Q(1, 8), Q(1, 4), Q(1, 8), Q(1, 16), Q(1, 16))
    my = (Q(1, 8),) * 8
    same((sum(mx), sum(my)), (Q(1), Q(1)), "prob")
    alphas = ((0, 1, 1, 2, 3, 4, 5, 6), (6, 5, 4, 4, 3, 2, 1, 0))
    betas = ((0, -1, -1, -2, -3, -4, -5, -6), (-4, -3, -3, -2, -1, -1, 0, 0))
    eq_x, eq_y = (0, 1, 0, 1, 0, 1, 0, 1), (0, 1, 0, 1, 0, 1, 0, 1)
    eps, depth, br, b70, ncov = dyadic_extract(alphas, betas, eq_x, eq_y, mx, my)
    same((eps, depth, br, ncov), (Q(27, 128), 5, Q(5, 128), 13), "dyadic_ex")
    same(b70, (eps * eps) / Q(4 * (depth ** 4)), "dyadic_b70")
    d_sc = ceil_log2_frac(Q(20) * (1 << 100))
    same(d_sc, 105, "D_sc")
    check(Q(1, 4 * (1 << 200) * (d_sc ** 20)) > Q(1, 2 * (1 << 1100) * (50 ** 10)) * (1 << 820), "70N>>69N")
    u0 = tuple((x, y) for x in range(4) for y in range(4) if (0, -1, -2, 0)[x] + (0, -3, 0, -1)[y] >= 0)
    same(u0, ((0, 0), (0, 2), (3, 0), (3, 2)), "U0_rect")

    hyp12 = tuple(sum(1 << (b - 1) for b in range(1, 13) if a * b <= 12) for a in range(1, 13))
    h12_sz, h12_rc = sum(m.bit_count() for m in hyp12), max_rect_bip(12, 12, hyp12)
    same((h12_sz, h12_rc), (35, 12), "hyp12")
    check(Q(35, 576) < Q(1, 12) < Q(35, 144), "hyp_law")
    same((sum(6 // a for a in range(1, 7)), 14 * 14, 36), (14, 196, 36), "hyp6_sq")

    pts4 = tuple(product(range(4), repeat=2))
    t2 = tuple(sum(1 << j for j, (y1, y2) in enumerate(pts4) if x1 >= y1 and x2 >= y2 and x1 + x2 <= y1 + y2 + 1) for x1, x2 in pts4)
    t2_sz, t2_rc = sum(m.bit_count() for m in t2), max_rect_bip(16, 16, t2)
    t2_rat = Q(t2_rc, 256) / (Q(t2_sz, 256) ** 2)
    same((t2_sz, t2_rc, t2_rat), (40, 3, Q(12, 25)), "T2_4")

    ek4 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))

    def cpar(um, xm):
        t = 0
        for i, (a, b) in enumerate(ek4):
            if ((xm >> i) & 1) and (((um >> a) & 1) ^ ((um >> b) & 1)):
                t ^= 1
        return t

    hg = tuple(tuple(1 - 2 * cpar(u, x) for x in range(64)) for u in range(16))
    for u in range(16):
        for u2 in range(16):
            same(sum(a * b for a, b in zip(hg[u], hg[u2], strict=True)), 64 if (u ^ u2) in (0, 15) else 0, "k4_gram")
    rk_ts = q_rank(tuple(tuple(Q(cpar(u, x)) + Q(1, 3) for x in range(32)) for u in range(8)))
    same(rk_ts, 8, "rk_ts")

    t3 = (0b0111, 0b1011, 0b1101, 0b1110)
    same(len(f2_basis(t3)), 4, "3xor_rk")
    synd = tuple(sum(((t & x).bit_count() & 1) << i for i, t in enumerate(t3)) for x in range(16))
    same(len(set(synd)), 16, "synd_bij")
    hm = tuple(tuple(1 - 2 * ((a & synd[x]).bit_count() & 1) for x in range(16)) for a in range(16))
    for i in range(16):
        for j in range(16):
            same(sum(u * v for u, v in zip(hm[i], hm[j], strict=True)), 16 if i == j else 0, "3xor_ortho")
    rk_3x = q_rank(tuple(tuple(Q((a & synd[x]).bit_count() & 1) + Q(1, 3) for x in range(8)) for a in range(8)))
    same(rk_3x, 8, "rk_3x")

    e6 = tuple((i, j) for i in range(6) for j in range(i + 1, 6))
    o6 = tuple(frozenset(u) for sz in (1, 3, 5) for u in combinations(range(6), sz))

    def gpm(vs):
        if not vs:
            return ((),)
        return tuple(((vs[0], vs[i]),) + s for i in range(1, len(vs)) for s in gpm(vs[1:i] + vs[i + 1:]))

    m6, e0 = gpm(tuple(range(6))), e6[0]
    ue0 = tuple(u for u in o6 if (e0[0] in u) ^ (e0[1] in u))
    me0 = tuple(m for m in m6 if e0 in m)
    a6_d = Q(len(ue0) * len(me0), len(o6) * len(m6))
    same((len(ue0), len(me0), a6_d), (16, 3, Q(1, 10)), "a6_dens")
    for u in ue0:
        for m in me0:
            lhs = Q(sum(((a in u) ^ (b in u)) for a, b in m) - 1) + Q(1, 3)
            rhs = Q(1, 3) + sum(Q(1) for e in e6[1:] if ((e[0] in u) ^ (e[1] in u)) and (e in m))
            same(lhs, rhs, "a6_col")
    # Non-parity arity-9 guardrail (P2.1): AND vs not-AND on 9 IP_1 vars uses S=3, w_1=1 yet 4*3^2*ceil(log2(6))^2 = 324 < 512.
    same((4 * 9 * (ceil_log2_frac(Q(6)) ** 2), 1 << 9), (324, 512), "non_parity_guard")
    return eps, depth, h12_sz, t2_rat, rk_ts, rk_3x, a6_d


def nu_star(layers, gamma, rho):
    return (Q(4) * (rho ** layers) * (1 - rho)) / (Q(2) + (gamma - 1) * rho - (rho ** layers) * (rho * gamma + 1))


def cert_tab(layers, gamma, rho, a_p, lams):
    s = (a_p + 3) // 2 + 1
    nu = Q(1, s)
    check(nu <= nu_star(layers, gamma, rho), "nu_le")
    check(Q(4) + nu + rho * gamma * (Q(a_p) + Q(1, 8)) < Q(a_p - 3), "init_lt")
    same(lams[0], Q(4), "lam1")
    for i in range(layers - 1):
        check(lams[i] > lams[i + 1] > gamma * nu, "lam_dec")
        check(lams[i + 1] + nu <= rho * (lams[i] - gamma * nu), "tab_step")
    check(2 * nu <= rho * (lams[-1] - gamma * nu), "tab_end")
    return s


def sweep_gen(lams, a_p, gamma):
    nu = Q(1, (a_p + 3) // 2 + 1)
    gains = tuple(lam - gamma * nu for lam in lams)
    tolls = tuple(lams[i + 1] + nu for i in range(len(lams) - 1)) + (2 * nu,)
    ic, tgt = Q(4) + nu, gamma * (Q(a_p) + Q(1, 8))
    den = 1
    for v in gains + tolls + (ic, tgt):
        den = lcm(den, v.denominator)
    ig, it, itgt = tuple(int(g * den) for g in gains), tuple(int(t * den) for t in tolls), int(tgt * den)
    ways, mt = [1] + [0] * (itgt - 1), [0] * itgt
    for sg, st in zip(ig, it, strict=True):
        for gs in range(sg, itgt):
            pv = gs - sg
            if ways[pv]:
                ways[gs] += ways[pv]
                if mt[pv] + st > mt[gs]:
                    mt[gs] = mt[pv] + st
    return sum(ways), Q(int(ic * den) + max(mt), den), -(-itgt // ig[-1])


def rado_greedy(chain, lams):
    basis, wt = [], Q(0)
    for idx in sorted(range(len(chain)), key=lambda i: (chain[i][1], i)):
        vec, lev = chain[idx]
        if not in_q_span(vec, basis):
            basis.append(vec)
            wt += lams[lev - 1]
    return wt, len(basis)


def cert_abel(layers, gamma, rho, a_p, lams, check_cross=False):
    s = cert_tab(layers, gamma, rho, a_p, lams)
    mt = max(sum(lams[i:]) / lams[i] for i in range(layers))
    check(mt <= gamma, "abel_tail")
    nu = Q(1, s)
    margin = Q(a_p - 3) - (Q(4) + nu + rho * gamma * (Q(a_p) + Q(1, 8)))
    check(margin > Q(0), "root_margin")
    if check_cross:
        check(margin > lams[1] + nu, "cross_margin")
    return s, mt, margin


@cache
def loop2_arboricity_rcp():
    k33 = tuple(tuple(1 if k == u else (-1 if k == 3 + v else 0) for k in range(6)) for u in range(3) for v in range(3))
    g_k33 = max(Q(len(s), q_rank(tuple(k33[i] for i in s))) for r in range(1, 10) for s in combinations(range(9), r))
    k4 = tuple(tuple(1 if k == u else (-1 if k == v else 0) for k in range(4)) for u, v in combinations(range(4), 2))
    g_k4 = max(Q(len(s), q_rank(tuple(k4[i] for i in s))) for r in range(1, 7) for s in combinations(range(6), r))
    same((g_k33, g_k4), (Q(9, 5), Q(2)), "arbor")

    # Universal Abel-summation ledgers (bank-independent, arbitrary repeats): L=3 (a=21 pre / a=27 cross), L=4 (a=39 pre / a=49 cross)!
    s3, mt3, m3 = cert_abel(3, Q(14, 9), Q(5, 12), 21, (Q(4), Q(49, 32), Q(1, 2)))
    same((s3, mt3, m3), (13, Q(193, 128), Q(1297, 5616)), "abel_l3_21")
    same(cert_abel(3, Q(14, 9), Q(5, 12), 27, (Q(4), Q(49, 32), Q(1, 2)), True)[0], 16, "abel_l3_27_cross")
    s4, mt4, m4 = cert_abel(4, Q(12, 7), Q(8, 17), 39, (Q(4), Q(115, 64), Q(97, 128), Q(35, 128)))
    same((s4, mt4, m4), (22, Q(437, 256), Q(1025, 2618)), "abel_l4_39")
    same(cert_abel(4, Q(12, 7), Q(8, 17), 49, (Q(4), Q(115, 64), Q(97, 128), Q(35, 128)), True)[0], 27, "abel_l4_49_cross")

    # L=2 crossing-charged clean integer table (a=29, DP max 339/17 + 18/17 = 21 < 26) vs a=16 preterminal overshoot witness:
    same(cert_tab(2, Q(2), Q(3, 8), 29, (Q(4), Q(1))), 17, "l2_29")
    sw2 = sweep_gen((Q(4), Q(1)), 29, Q(2))
    same(sw2, (538, Q(339, 17), 67), "sw_l2")
    check(sw2[1] + Q(1) + Q(1, 17) < Q(26), "sw_cross_lt_26")
    same(cert_tab(2, Q(2), Q(3, 11), 16, (Q(4), Q(239, 256))), 10, "l2_16")
    # 43 level-2 steps (gain 40377/1280 < 129/4) + 1 level-1 crossing step gives root 17579/1280 > 13 = a - 3:
    same((43 * (Q(239, 256) - Q(1, 5)), Q(4) + Q(1, 10) + 43 * Q(1, 5) + Q(239, 256) + Q(1, 10)), (Q(40377, 1280), Q(17579, 1280)), "a16_cross_overshoot")

    lk33 = (Q(4), Q(113, 64), Q(47, 64), Q(33, 128))
    same(cert_abel(4, Q(9, 5), Q(6, 13), 43, lk33)[1], Q(865, 512), "l4_k33_univ_tail")
    lrep = (Q(4), Q(335, 256), Q(421, 1024), Q(115, 1024))
    same(cert_tab(4, Q(27, 10), Q(1, 3), 151, lrep), 78, "l4_k33_rep")
    same(cert_tab(4, Q(2), Q(3, 7), 57, (Q(4), Q(847, 512), Q(83, 128), Q(111, 512))), 31, "l4_out")
    same(cert_tab(4, Q(3), Q(6, 19), 187, (Q(4), Q(20363, 16384), Q(3049, 8192), Q(1593, 16384))), 96, "l4_pl")
    same(cert_tab(4, Q(4), Q(4, 17), 571, (Q(4), Q(61239, 65536), Q(13967, 65536), Q(5689, 131072))), 288, "l4_unr")

    spans, acc = {1: [], 2: [], 3: [], 4: []}, []
    for vec, lev in zip(k33, (4, 4, 3, 3, 2, 2, 1, 1, 1), strict=True):
        if not in_q_span(vec, spans[lev]):
            acc.append((vec, lev))
            for rl in range(lev, 5):
                spans[rl].append(vec)
    same(len(acc), 9, "k33_acc9")
    tot = sum((lk33[lev - 1] for _, lev in acc), Q(0))
    lstar, bsz = rado_greedy(acc, lk33)
    same((bsz, lstar), (5, Q(29, 2)), "k33_re")
    check(lstar * 9 >= tot * 5, "edmonds_lb")
    check(lstar * 865 >= tot * 512, "abel_lb")

    rchain = tuple((k33[0], lev) for lev in (4, 3, 2, 1))
    rtot = sum((lrep[lev - 1] for _, lev in rchain), Q(0))
    rstar, rsz = rado_greedy(rchain, lrep)
    same((rsz, rstar, rtot), (1, Q(4), Q(1493, 256)), "rep_comp")
    check(rtot * 2 < rstar * 3, "rep_geom")
    return g_k33, g_k4, sw2[1], lstar, rtot, mt3, mt4


def p1_kills(nv, rows):
    m, full, k = len(rows), (1 << nv) - 1, 0
    for u in range(nv):
        for v in range(u + 1, nv):
            pin = (1 << u) | (1 << v)
            vis = tuple(r for r in rows if r & pin)
            if len(vis) == m or len(f2_basis(tuple(r & (full ^ pin) for r in vis))) < len(vis):
                k += 1
    return k


@cache
def loop3_4xor_n8_n9():
    r86 = (0b01101001, 0b01010101, 0b01001101, 0b11000110, 0b10101001, 0b00011110)
    x = 0
    for r in r86:
        x ^= r
    same((x, len(f2_basis(r86)), sum(r.bit_count() == 4 for r in r86)), (0, 5, 6), "86_min")
    k86 = p1_kills(8, r86)
    same(k86, 8, "86_k")
    specs = (
        (((0, 1), (0, 1), (0, 1)), (0, 1), (2, 3, 4, 5)), (((0, 1), (0, 1), (0, 2)), (0,), (3, 4, 5)),
        (((0, 1), (0, 2), (0, 3)), (0,), (4, 5)), (((0, 1), (1, 2), (0, 2)), (0, 1, 2), (3, 4, 5)),
    )
    defs = []
    for bars, li, ri in specs:
        need = tuple(4 - sum(r not in b for b in bars) for r in range(6))
        lhs, rhs = sum(need[i] for i in li), sum(need[i] for i in ri)
        check(rhs < lhs, "96_def")
        defs.append((rhs, lhs))
    same(tuple(defs), ((4, 8), (3, 4), (2, 4), (3, 9)), "96_defs")
    r96 = (0b101001010, 0b000010111, 0b011010100, 0b101100010, 0b000111001, 0b011010010)
    x = 0
    for r in r96:
        x ^= r
    same((x, len(f2_basis(r96)), sum(r.bit_count() == 4 for r in r96)), (0, 5, 6), "96_min")
    k96 = p1_kills(9, r96)
    same(k96, 7, "96_k")

    for k in (3, 4, 5):
        check(Q(comb(k, 2)) <= Q(3) + Q(7, 2) * (k - 3), "98_conv")
    same((Q(24) + Q(7, 2) * 4, Q(2 * comb(7, 2))), (Q(38), Q(42)), "98_38_42")
    r98 = (0b110100010, 0b111010000, 0b101010010, 0b111000100, 0b001100101, 0b000101101, 0b000101011, 0b010000111)
    x = 0
    for r in r98:
        x ^= r
    same((x, len(f2_basis(r98)), sum(r.bit_count() == 4 for r in r98)), (0, 7, 8), "98_min")
    k98 = p1_kills(9, r98)
    same(k98, 9, "98_k")

    r97 = (0b001111000, 0b110000110, 0b000011110, 0b000110101, 0b010001101, 0b100010011, 0b001001011)
    x = 0
    for r in r97:
        x ^= r
    same((x, len(f2_basis(r97))), (0, 6), "97_min")
    cw = tuple(sum((r >> j) & 1 for r in r97) for j in range(9))
    same(tuple(sorted(cw)), (2, 2, 2, 2, 4, 4, 4, 4, 4), "97_cw")
    check(all((a ^ b).bit_count() >= 4 for a, b in combinations(r97, 2)), "97_nos2")
    dual = tuple(v for v in range(512) if all((v & r).bit_count() % 2 == 0 for r in r97))
    same(len(dual), 8, "97_dual")
    w1, w2 = next((a, b) for a in dual[1:] for b in dual[1:] if a != 511 and b != 511 and a != b and (a ^ b) != 511)
    atoms = {}
    for j in range(9):
        atoms.setdefault(((w1 >> j) & 1, (w2 >> j) & 1), []).append(j)
    uc = tuple(j for j in range(9) if cw[j] == 4)
    rb = f2_basis(r97)
    up = tuple((a, b) for g in atoms.values() for a, b in combinations(g, 2) if a in uc and b in uc)
    same(len(up), 2, "97_up")
    for a, b in up:
        check(in_f2_span((1 << a) | (1 << b), rb), "97_span")
    k97 = p1_kills(9, r97)
    same(k97, 2, "97_k")
    return k86, k96, k98, k97, tuple(defs)


@cache
def loop4_headloss_stop():
    s1 = s12 = r3 = r31 = r34 = Q(0)
    for mask in range(16):
        picked = tuple(i for i in range(4) if (mask >> i) & 1)
        wt = Q(1, 3) ** len(picked) * Q(2, 3) ** (4 - len(picked))
        s_iv = picked[:2] if len(picked) >= 2 else ()
        r_iv = picked[:2]
        if 0 in s_iv:
            s1 += wt
            if 1 in picked:
                s12 += wt
        if 2 in r_iv:
            r3 += wt
            if 0 in picked:
                r31 += wt
            if 3 in picked:
                r34 += wt
    ps, pre, prl = s12 / s1, r31 / r3, r34 / r3
    same((ps, pre, prl), (Q(9, 19), Q(1, 4), Q(1, 3)), "fkg_p13")
    same((len(frozenset(("L1", "L2")) - frozenset(("L3", "L4"))), 2 < 3), (2, True), "w2_poor")
    same(len(frozenset(range(9)) - frozenset((0,))), 8, "sem_weak")
    t1, t2 = frozenset(x for x in range(64) if x & 1), frozenset(x for x in range(64) if x & 2)
    tv = frozenset(x for x in range(64) if (x & 1) and (x & 2))
    loss = len((t1 - tv) | (t2 - tv))
    same((len(t1), len(tv), loss), (32, 16, 32), "cp_loss")
    return ps, pre, prl, loss


def negative_controls(w):
    ch = (
        ("bad_dy_eps", "dy_eps", Q(1, 8)), ("bad_dy_dep", "dy_depth", 3),
        ("bad_hyp12", "hyp12_sz", 36), ("bad_t2_rat", "t2_rat", Q(1)),
        ("bad_rk_ts", "rk_ts", 2), ("bad_rk_3x", "rk_3x", 2),
        ("bad_a6_d", "a6_d", Q(1, 2)), ("bad_g_k33", "g_k33", Q(3, 2)),
        ("bad_g_k4", "g_k4", Q(3, 2)), ("bad_l2_pr", "l2_pr", Q(26)),
        ("bad_k33_st", "k33_st", Q(10)), ("bad_rep_t", "rep_t", Q(6)),
        ("bad_k86", "k86", 0), ("bad_k96", "k96", 0),
        ("bad_def96", "def96", ((4, 8), (3, 4), (2, 4), (9, 9))),
        ("bad_k98", "k98", 0), ("bad_k97", "k97", 0),
        ("bad_mt3", "mt3", Q(2)), ("bad_mt4", "mt4", Q(2)),
        ("bad_ps", "ps", Q(1, 3)), ("bad_pre", "pre", Q(9, 19)), ("bad_loss", "loss", 2),
    )
    return {n: (k, {**w, k: v}) for n, k, v in ch}


def data_checks():
    l1, l2, l3, l4 = loop1_dyadic_csp(), loop2_arboricity_rcp(), loop3_4xor_n8_n9(), loop4_headloss_stop()
    w = dict(
        dy_eps=l1[0], dy_depth=l1[1], hyp12_sz=l1[2], t2_rat=l1[3], rk_ts=l1[4], rk_3x=l1[5], a6_d=l1[6],
        g_k33=l2[0], g_k4=l2[1], l2_pr=l2[2], k33_st=l2[3], rep_t=l2[4], mt3=l2[5], mt4=l2[6],
        k86=l3[0], k96=l3[1], def96=l3[4], k98=l3[2], k97=l3[3],
        ps=l4[0], pre=l4[1], loss=l4[3],
    )
    exp = dict(
        dy_eps=Q(27, 128), dy_depth=5, hyp12_sz=35, t2_rat=Q(12, 25), rk_ts=8, rk_3x=8, a6_d=Q(1, 10),
        g_k33=Q(9, 5), g_k4=Q(2), l2_pr=Q(339, 17), k33_st=Q(29, 2), rep_t=Q(1493, 256),
        mt3=Q(193, 128), mt4=Q(437, 256),
        k86=8, k96=7, def96=((4, 8), (3, 4), (2, 4), (3, 9)), k98=9, k97=2,
        ps=Q(9, 19), pre=Q(1, 4), loss=32,
    )
    rules = {k: (lambda d, kk=k, vv=v: d[kk] == vv) for k, v in exp.items()}
    return w, rules, negative_controls(w)


def main():
    r1, r2, r3, r4 = loop1_dyadic_csp(), loop2_arboricity_rcp(), loop3_4xor_n8_n9(), loop4_headloss_stop()
    print("L1", r1[:5], "L2", (r2[0], r2[2], r2[5], r2[6]))
    print("L3", r3[:4], "L4", r4)
    good, rules, dmg = data_checks()
    same(len(dmg), 22, "dmg")
    for name, rule in rules.items():
        check(rule(good), name)
    for name, (key, obj) in dmg.items():
        same(next((k for k, t in rules.items() if not t(obj)), None), key, name)
    print("targeted", len(dmg))


if __name__ == "__main__":
    main()
