#!/usr/bin/env python3
"""Seam 76N probe: B7 linear-rank PSD, T10/B9 shared-vec R(CP), T7 Frob MPO & (10;8,0) XOR."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations
from math import factorial

def check(c, name):
    if c is not True: raise RuntimeError(name)

def same(o, e, name):
    if o != e: raise ValueError((name, o, e))

def is_pos(q): return q > 0

def pos(q, name): check(is_pos(q), name)

def ceil_q(q): return -(-q.numerator // q.denominator)

def f2_basis(rows):
    bs = []
    for x in rows:
        for b in bs:
            if (x >> (b.bit_length() - 1)) & 1: x ^= b
        if x: bs.append(x)
    return bs

def f2_rank(rows): return len(f2_basis(rows))

def f2_exp(p, bs):
    out = p
    for w in range(10):
        if not ((p >> w) & 1):
            x = 1 << w
            for b in bs:
                if (x >> (b.bit_length() - 1)) & 1: x ^= b
            if not x: out |= 1 << w
    return out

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

def f8_mul(x, y):
    r = 0
    for i in range(3):
        if (y >> i) & 1: r ^= x << i
    for i in (4, 3):
        if (r >> i) & 1: r ^= 0b1011 << (i - 3)
    return r

def f8_tr(x):
    z = f8_mul(x, x)
    return x ^ z ^ f8_mul(z, z)

def make_blks(pt):
    blks, i = [], 0
    for sz in pt:
        blks.append(list(range(i, i + sz))); i += sz
    return blks

def has_p2_kill(rows):
    m = len(rows)
    full = (1 << m) - 1
    cols = [sum(((rows[r] >> j) & 1) << r for r in range(m)) for j in range(10)]
    if any((cols[u] | cols[v]) == full for u in range(10) for v in range(u + 1, 10)): return True
    for u in range(10):
        for v in range(u + 1, 10):
            p0 = (1 << u) | (1 << v)
            vis = [r for r in rows if r & p0]
            bs = f2_basis([r & ~p0 for r in vis])
            if len(bs) < len(vis): return True
            p = f2_exp(p0, bs)
            if p != p0:
                v2 = [r for r in rows if (r & ~p).bit_count() <= 3]
                if f2_rank([r & ~p0 for r in v2]) < len(v2): return True
    return False

def eval_w0(rows):
    p1 = p2 = inf = 0
    for u in range(10):
        for v in range(u + 1, 10):
            p0 = (1 << u) | (1 << v)
            p, k = p0, 0
            for step in range(1, 12):
                vis = [r for r in rows if (r & ~p).bit_count() <= 3]
                if f2_rank([r & ~p0 for r in vis]) < len(vis):
                    k = step; break
                np = f2_exp(p, f2_basis([r & ~p for r in vis]))
                if np == p: break
                p = np
            p1, p2, inf = p1 + (k == 1), p2 + (1 <= k <= 2), inf + (k >= 1)
    return (p1, p2, inf)


def audit_xor_pt(pt):
    pc = {(2,2):1,(3,2):1,(4,2):2,(5,2):2,(6,2):3,(3,3):3,(4,3):6,(5,3):6,(4,4):8}
    qc = {4:1,5:1,6:3,7:7}
    blks = make_blks(pt)
    rts = ([(1,1,1,1)] if pt[3] else []) + [tuple(4 if k == i else 0 for k in range(4)) for i in range(4) if pt[i] >= 4]
    rts += [tuple(2 if k in (i,j) else 0 for k in range(4)) for i in range(4) for j in range(i+1,4) if pt[i] >= 2 and pt[j] >= 2]
    rbt = {rt: sorted(sum(1 << x for x in c0+c1+c2+c3) for c0 in combinations(blks[0],rt[0]) for c1 in combinations(blks[1],rt[1])
                      for c2 in combinations(blks[2],rt[2]) for c3 in combinations(blks[3],rt[3])) for rt in rts}
    perms = [p for p in permutations(range(4)) if tuple(pt[p[i]] for i in range(4)) == pt]
    orbs = set()

    def gen(i, rem, cur):
        if i == len(rts):
            if rem or (pt[3] and (not cur[0] or (cur[0] & 1))): return
            for a, ba in enumerate(pt):
                if ba:
                    wa = sum(cur[t]*rts[t][a] for t in range(len(rts)))
                    if not (2*ba <= wa <= 6*ba) or (ba == 1 and wa not in (2,4,6)): return
                    if ba >= 2 and sum(cur[t]*((ba-rts[t][a])*(ba-rts[t][a]-1)//2) for t in range(len(rts))) < ba*(ba-1): return
            for a in range(4):
                for b in range(a+1, 4):
                    if pt[a] and pt[b]:
                        nd = sum(cur[t] for t in range(len(rts)) if not rts[t][a] and not rts[t][b])
                        sh = sum(cur[t]*(pt[a]-rts[t][a])*(pt[b]-rts[t][b]) for t in range(len(rts)))
                        if sh < pt[a]*pt[b] or (not nd and sh < 2*pt[a]*pt[b]): return
            orbs.add(min(tuple({tuple(rt[p[j]] for j in range(4)): c for rt,c in zip(rts,cur)}[rt] for rt in rts) for p in perms))
            return
        if not i and pt[3]:
            for c in (2, 4, 6):
                if c <= rem: gen(1, rem - c, [c])
            return
        rt = rts[i]
        cap = min(rem, qc[pt[rt.index(4)]] if max(rt) == 4 else pc[tuple(sorted((pt[j] for j in range(4) if rt[j] == 2), reverse=True))])
        for c in range(cap + 1): gen(i + 1, rem - c, cur + [c])

    gen(0, 8, [])
    bm = [sum(1 << x for x in b) for b in blks]
    bp = [[sum(1 << b[j] for j in range(k)) for k in range(len(b)+1)] for b in blks]
    rk7 = p2s = 0
    for tv in sorted(orbs):
        sl = sorted([rt for rt,cnt in zip(rts,tv) for _ in range(cnt)], key=lambda rt: (len(rbt[rt]), rt))
        r6, r7, s67 = rbt[sl[6]], rbt[sl[7]], sl[6] == sl[7]
        mitm = {}
        for i6, a in enumerate(r6):
            for j7 in range(i6+1 if s67 else 0, len(r7)):
                b = r7[j7]
                if (a & b).bit_count() <= 2: mitm.setdefault(a ^ b, []).append((a, b))
        ch = [0]*8

        def bt(idx, mpos, xsum, ucnt, cor):
            nonlocal rk7, p2s
            if idx == 6:
                mr6 = ch[5] if sl[6] == sl[5] else -1
                for a, b in mitm.get(xsum, ()):
                    if (mr6 >= 0 and a <= mr6) or (cor | a | b) != 1023 or any((a & ch[k]).bit_count() > 2 or (b & ch[k]).bit_count() > 2 for k in range(6)): continue
                    ch[6], ch[7] = a, b
                    if f2_rank(ch) == 7: rk7 += 1; p2s += not has_p2_kill(ch)
                return
            rt, cl = sl[idx], rbt[sl[idx]]
            for pi in range((mpos + 1) if (idx and sl[idx] == sl[idx-1]) else 0, len(cl)):
                r = cl[pi]
                if any((r & ch[k]).bit_count() > 2 for k in range(idx)): continue
                nu, ok = list(ucnt), True
                for a in range(4):
                    if rt[a] and ucnt[a] < pt[a]:
                        u = ucnt[a]
                        nb = (r & bm[a]) & ~bp[a][u]
                        if nb:
                            nc = nb.bit_count()
                            if nb != (bp[a][u+nc] ^ bp[a][u]): ok = False; break
                            nu[a] = u + nc
                if ok: ch[idx] = r; bt(idx + 1, pi, xsum ^ r, tuple(nu), cor | r)

        bt(0, -1, 0, (0,0,0,0), 0)
    return (len(orbs), rk7, p2s)


def probe_loop1():
    # Thm 1.1(1-2a): M_{1/16} & S_M^exp
    e = Q(1, 16)
    s4 = [[Q((j - i)*(j - i - 1)) + e for j in range(4)] for i in range(3)]
    same(q_rank(s4), 3, "s4_rk")
    check(all(r[0]-3*r[1]+3*r[2]-r[3] == 0 and all(is_pos(v) for v in r) for r in s4), "s4_kp")
    um = 3*e*(6 + 4*e) / (6 + 3*e)
    v1m = 2 + 4*e - um
    pos(v1m, "v1m")
    s4g = (2 + e) - 2*(um/3 + (6 + 4*e)*((2*e + Q(2, 3)*um) / v1m))
    same(s4g, Q(44381, 107712), "s4g")
    pos(s4g, "s4gp")

    erks = []
    for M, sz in ((4, 5), (6, 7)):
        em = Q(2, factorial(2*M + 1))
        qs = [sum(Q(i, M)**k / factorial(k) for k in range(2*M + 1)) for i in range(M + 1)]
        mat = [[qs[i] - qs[j]*(1 + Q(i - j, M)) + 4*em for j in range(M + 1)] for i in range(M + 1)]
        erk, mn = q_rank(mat), min(min(r) for r in mat)
        same((len(mat), erk, mn / em), (sz, 3, Q(4)), "exp3")
        pos(mn - em, "exp1")
        erks.append(erk)
    same(erks, [3, 3], "erks")

    # Thm 1.1(3a-3b): 12-gon sandwich & subrect collapse
    q1 = ((Q(1), Q(0)), (Q(4, 5), Q(3, 5)), (Q(3, 5), Q(4, 5)))
    p12 = tuple((x, y) for x, y in q1) + tuple((-y, x) for x, y in q1) + tuple((-x, -y) for x, y in q1) + tuple((y, -x) for x, y in q1)
    md2 = min(((p12[i][0] * p12[(i+1)%12][1] - p12[(i+1)%12][0] * p12[i][1]) ** 2)
              / ((p12[(i+1)%12][0] - p12[i][0]) ** 2 + (p12[(i+1)%12][1] - p12[i][1]) ** 2) for i in range(12))
    check(all(x1 * x1 + y1 * y1 == 1 for x1, y1 in p12), "uc")
    same(md2, Q(9, 10), "d12r")
    pos(md2 - Q(16, 25), "d12c")

    def dec12(z1, z2):
        lam = [Q(0)] * 12
        if not z1 and not z2: lam[0] = lam[6] = Q(1, 2); return lam
        hs = [i for i in range(12) if p12[i][0]*z2 - p12[i][1]*z1 >= 0 and z1*p12[(i+1)%12][1] - z2*p12[(i+1)%12][0] > 0]
        same(len(hs), 1, "sec1")
        i = hs[0]
        x1, y1, x2, y2 = *p12[i], *p12[(i+1)%12]
        c1, c2, det = x1*z2 - y1*z1, z1*y2 - z2*x2, x1*y2 - y1*x2
        s, t = c2 / det, c1 / det
        rem = Q(1) - s - t
        check(s >= 0 and t >= 0 and rem >= 0, "d12n")
        lam[i] += s; lam[(i+1)%12] += t; lam[0] += rem/2; lam[6] += rem/2
        return lam

    grid = [(Q(i, 4), Q(j, 4)) for i in range(-4, 5) for j in range(-4, 5) if i*i + j*j <= 16]
    same(len(grid), 49, "g49")
    lams = [dec12(Q(4, 5)*y1, Q(4, 5)*y2) for y1, y2 in grid]
    for x1, x2 in grid:
        for yi, (y1, y2) in enumerate(grid):
            same(Q(5, 4) + x1*y1 + x2*y2, Q(5, 4) * sum(lams[yi][k] * (1 + x1*p12[k][0] + x2*p12[k][1]) for k in range(12)), "snd")

    tri = ((Q(1), Q(0)), (Q(-1, 2), Q(3, 4)), (Q(-1, 2), Q(-3, 4)))
    same([tx*tx + ty*ty for tx, ty in tri], [Q(1), Q(13, 16), Q(13, 16)], "tin")
    for x1, x2 in ((Q(0), Q(0)), (Q(1, 4), Q(0)), (Q(-1, 4), Q(1, 4)), (Q(-1, 4), Q(-1, 4))):
        ls = ((2*x1 + 1)/3, (1 - x1)/3 + Q(2, 3)*x2, (1 - x1)/3 - Q(2, 3)*x2)
        check(all(v >= 0 for v in ls), "tb")
        for y1, y2 in grid[:15]:
            same(1 + x1*y1 + x2*y2, sum(ls[k] * (1 + tri[k][0]*y1 + tri[k][1]*y2) for k in range(3)), "tid")
    cap = ((Q(1), Q(0)), (Q(4, 5), Q(3, 5)), (Q(4, 5), Q(-3, 5)))
    same(min(1 + a1*b1 + a2*b2 for a1, a2 in cap for b1, b2 in cap), Q(32, 25), "cap")

    # Thm 1.2(1-2): shift-1 & F113 K_4/K_6
    xs, ys = [x for x in range(64) if x & 1], [y for y in range(64) if not (y & 1)]
    same(len(xs) * len(ys), 1024, "w2r")
    check(all((x ^ y).bit_count() - 1 == sum(((x >> j) & 1) ^ ((y >> j) & 1) for j in range(1, 6)) for x in xs for y in ys), "w2i")

    def pm(rem):
        return [()] if not rem else [((rem[0], rem[i]),) + s for i in range(1, len(rem)) for s in pm(rem[1:i] + rem[i+1:])]

    pms = []
    for m in (2, 3):
        nv = 2 * m
        es = [(i, j) for i in range(nv) for j in range(i + 1, nv)]
        mvs = [[1 if e in mt else 0 for e in es] for mt in pm(list(range(nv)))]
        cuts = [[1 if ((u in U) != (v in U)) else 0 for u, v in es] for k in range(3, nv, 2) for U in combinations(range(nv), k) if 0 in U]
        slk = [[sum(c[i]*mv[i] for i in range(len(es))) - 1 for mv in mvs] for c in cuts] + [[mv[i] for mv in mvs] for i in range(len(es))]
        same(q_rank(slk), 2*m*m - 3*m + 1, "pmr")
        dp = q_rank([[1] + mv for mv in mvs]) - 1
        check(len(es) - dp <= 3*m - 2, "f113")
        if m == 3:
            tg = [mv for mv in mvs if sum(mv[i] for i, (u, v) in enumerate(es) if (u in (0, 1, 2)) != (v in (0, 1, 2))) == 1]
            sp = sum(1 for i in range(len(es)) if any(mv[i] for mv in tg))
            df = q_rank([[1] + mv for mv in tg]) - 1
            same((len(tg), sp, df, sp - df), (9, 15, 8, 7), "f113_6")
            pms.append(sp - df)
        else:
            same(len(es) - dp, 4, "f113_4")
            pms.append(len(es) - dp)
    same(pms, [4, 7], "pms")
    return (s4g, erks[1], 12, 3, 11, pms[1])


def probe_loop2():
    # Thm 2.1(1a): single-mark 66N(7) & L_0 budget
    tm, lw, hits = 8, 16, 0
    for zn in range(-lw, lw + 1):
        z = Q(zn, lw)
        js = (tm * z.numerator) // z.denominator
        for hn in range(-2*tm, 2*tm + 1):
            h = Q(hn, tm)
            if h <= Q(js - 1, tm): check(h <= z - Q(1, tm), "m0")
            elif h <= z + Q(1, tm): check(Q(-1, tm) <= z - h < Q(2, tm), "m7"); hits += 1
    same(hits, 66, "mh")

    q0, k0, h0, a0, t0 = 64, 65, 7, 16, 5
    B0 = (a0*k0*h0) ** 2
    l0m = (a0*a0*k0*h0) // (10*t0)
    same(l0m, 2329, "l0v")
    check(t0*l0m*(5*k0*h0) <= B0 // 2, "l0f")
    pos(q0**3 - 16*l0m, "dwu")
    dp, ne = Q(3, k0), Q(1, 2) - Q(9, k0)
    pos(Q(1, 2) - (dp + (4 + ne)/3) / Q(7, 2), "k3r")
    pos(Q(1, 2) - (dp + 2*ne) / Q(7, 2), "k3l")

    # Thm 2.1(1b): hubs, header & Psi_hub DP
    hh = sum(1 for c in Counter((0,0,0,0,1,1,1,2,2,2,3,3,3,4,4,5,5,6,7,8)).values() if c >= 3)
    same((hh, k0 // 32), (4, 2), "hh_r0")
    check(hh*3 <= 20, "dwc")
    pos(q0**k0 - (2*q0 + 1)**32, "hr8")

    rh, nh, dw, gh = Q(1, 2), Q(47, 100), Q(1, 100), Q(7, 2)
    cf, cl = 4 + nh, 2*nh
    hs = (cf + dw) - rh*gh
    pos(hs, "hsp")
    sh, memo = Q(10), {}

    def dph(phi, p1, p2, r1, r2, ent):
        if phi >= sh: return Q(0)
        key = (phi, p1, p2, r1, r2, ent)
        if key in memo: return memo[key]
        cs = ((0,p2,r1,r2,cf+dw) if p1 == 2 else (p1+1,p2,r1,r2,dw),
              (p1,0,r1,r2,cf+dw) if p2 == 2 else (p1,p2+1,r1,r2,dw), (p1,p2,r1,r2,cl+dw))
        best = max(ent + dph(phi + gh, *st) for st in cs)
        if r1: best = max(best, ent + dph(phi + gh, p1, p2, r1-1, r2, cf+dw))
        if r2: best = max(best, ent + dph(phi + gh, p1, p2, r1, r2-1, cf+dw))
        pos(ent + rh*(sh - phi) + Q(p1+p2, 3)*cf + (r1+r2)*hs - best + Q(1, 10000), "psi")
        memo[key] = best
        return best

    hdp = (4 + nh + dw) + rh*sh + 2*hs - dph(Q(0), 0, 0, 1, 1, 4 + nh + dw)
    same(hdp, Q(3, 2), "hdp")

    # Thm 2.1(1b,2) & 2.2(2): semi-batched, STOP & F140
    sbs = []
    for L in range(2, 21):
        b = Q(5)
        for _ in range(L - 1): b = (1 + Q(2, L)) * (b + 1)
        pos(Q(16*L, 5) + 37 - b, "sbu")
        nhl = Q(4) / b
        pos(13 - (4 + nhl + Q(129, 16)) - Q(29, 48) + Q(1, 100000), "s16")
        pos(29 - (12 + nhl + Q(257, 16)) - Q(29, 48) + Q(1, 100000), "s32")
        if L == 10: sbs.append(ceil_q(Q(129, 8) / (Q(16) / b)))
    same(len(sbs), 1, "sbs1")
    sbh, hst = sbs[0], B0 // 195 + 1
    same((sbh, B0 // 390 + 1, hst), (52, 135894, 271787), "sb_st")
    pos(195*hst - (B0 + 1), "stm"); pos((1 << 195) - t0*hst, "stv"); pos(Q(B0, q0*q0) - 12000, "f14m")
    f140 = 256*256 - t0*4*257*9
    same(f140, 19276, "f14l")
    return (l0m, hh, hdp, sbh, hst, f140)


def probe_loop3():
    # Thm 3.1(1-2): F_8 Frob MPO & sharpness
    cb = tuple(f8_mul(f8_mul(x, x), x) for x in range(8))
    same(len(set(cb)), 8, "fbij")
    wx, wy = (0, 3, 4, 7), (0, 1, 2, 4, 5, 6)
    g24 = [[sum(1 if (f8_tr(f8_mul(cb[u1], v)) ^ f8_tr(f8_mul(cb[u2], v))) == 0 else -1 for v in wy) for u2 in wx] for u1 in wx]
    mm = lambda a, b: [[sum(a[i][k]*b[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    ms = lambda a, s: [[a[i][j] - (s if i == j else 0) for j in range(4)] for i in range(4)]
    same(mm(mm(ms(g24, 8), ms(g24, 6)), ms(g24, 2)), [[0]*4 for _ in range(4)], "fmp")
    same(tuple(sum(g24[i][j]*(1, 0, -1, 0)[j] for j in range(4)) for i in range(4)), (8, 0, -8, 0), "fe8")
    f2s = Q(8, len(wx)*len(wy))
    same(f2s, Q(1, 3), "f3")

    xp = [(l1, u1, u2) for l1 in range(1, 8) for u1 in (wx if l1 == 1 else (0, 1, 2, 3)) for u2 in wx]
    yp = [(v1, v2) for v1 in range(8) for v2 in range(8)]
    mt = [[2 if (f8_tr(f8_mul(cb[u1], v1)) ^ f8_tr(f8_mul(cb[f8_mul(l1, u2)], v2))) == 0 else 1
           for v1, v2 in yp] for l1, u1, u2 in xp]
    fm2 = q_rank(mt)
    cnt = Counter((cb[u1], cb[f8_mul(l1, u2)]) for l1, u1, u2 in xp)
    same((fm2, q_rank([r[:32] for r in mt[:56]]), len(cnt), Q(max(cnt.values()), len(xp))), (40, 26, 40, Q(1, 16)), "fm2")
    pos(Q(7, 16) - Q(1, 16), "fmb")
    for y in range(8):
        v1, v2 = yp[y]
        for ypi in range(8):
            v1p, v2p = yp[ypi]
            same(sum(1 if mt[x][y] == mt[x][ypi] else -1 for x in range(112)),
                 sum(c * (1 if (f8_tr(f8_mul(w1, v1 ^ v1p)) ^ f8_tr(f8_mul(w2, v2 ^ v2p))) == 0 else -1)
                     for (w1, w2), c in cnt.items()), "fmg")
    sh = {f8_tr(f8_mul(cb[u], v)) ^ f8_tr(f8_mul(cb[u], v)) for u in range(8) for v in range(8)}
    same(sh, {0}, "fsh")

    # Thm 3.2(1-3): [10,7] split & 79-orbit (10;8,0) closure
    pts = [(b0, b1, b2, 10 - b0 - b1 - b2) for b0 in range(1, 11)
           for b1 in range(1, b0 + 1) for b2 in range(1, b1 + 1) if 0 <= 10 - b0 - b1 - b2 <= b2]
    same(len(pts), 17, "c17")
    h3 = h1 = ina = 0
    act = []
    for pt in pts:
        blks = make_blks(pt)
        cp = (1023, sum(1 << i for i in blks[1] + blks[3]), sum(1 << i for i in blks[2] + blks[3]))
        hd = f2_rank([v for mk in range(1, 8)
                      for v in [(cp[0] if mk & 1 else 0) ^ (cp[1] if mk & 2 else 0) ^ (cp[2] if mk & 4 else 0)]
                      if all((v & h).bit_count() % 2 == 0 for h in cp)])
        check(hd in (1, 3), "ho")
        h3, h1 = h3 + (hd == 3), h1 + (hd == 1)
        if not pt[3] and pt[2] == 1: ina += 1
        else: act.append(pt)
    same((h3, h1, ina, len(act)), (3, 14, 4, 13), "csp")
    res = [audit_xor_pt(pt) for pt in act]
    to, tr, tp = sum(x[0] for x in res), sum(x[1] for x in res), sum(x[2] for x in res)
    same((to, tr, tp), (79, 22314, 0), "xcl")

    w33 = [sum(1 << i for i in rw) for rw in ((3,4,8,9),(1,2,4,5),(0,1,3,4),(1,5,6,9),(2,3,6,9),(0,2,8,9),(3,4,6,7),(1,2,6,7))]
    w42 = [sum(1 << i for i in rw) for rw in ((2,4,7,9),(4,5,6,7),(4,5,8,9),(0,2,8,9),(1,5,6,9),(3,5,7,8),(0,4,6,8),(1,3,6,7))]
    w7 = [sum(1 << i for i in rw) for rw in ((1,2,3,7),(5,7,8,9),(1,2,4,5),(2,3,5,9),(0,4,8,9),(2,6,7,9),(0,5,6,7))]
    same((eval_w0(w33), eval_w0(w42), has_p2_kill(w7), has_p2_kill(w33)), ((0, 3, 3), (0, 4, 12), False, True), "wits")
    return (f2s, fm2, len(sh), to, tr, 3)


def negative_controls(w):
    ch = (("bad_s4","s4_gap",Q(0)),("bad_exp","exp_rk",4),("bad_sand","poly_sand",11),("bad_subr","subr_col",4),
          ("bad_w2","w2_gap",12),("bad_pm","pm_face",8),("bad_l0","l0_msg",2328),("bad_hdr","hub_hdr",5),
          ("bad_hdp","hub_dp",Q(0)),("bad_sbh","sb_hub",53),("bad_hst","hub_stop",100),("bad_f140","f140_sq",0),
          ("bad_f2s","frob_2s",Q(1,2)),("bad_fm2","frob_m2",32),("bad_fsh","frob_shp",2),("bad_xcd","xor_codes",78),
          ("bad_xau","xor_audit",22313),("bad_xwt","xor_wit",0))
    return {n: (k, {**w, k: v}) for n, k, v in ch}

def data_checks():
    l1, l2, l3 = probe_loop1(), probe_loop2(), probe_loop3()
    ks = ("s4_gap","exp_rk","poly_sand","subr_col","w2_gap","pm_face","l0_msg","hub_hdr","hub_dp",
          "sb_hub","hub_stop","f140_sq","frob_2s","frob_m2","frob_shp","xor_codes","xor_audit","xor_wit")
    w = dict(zip(ks, l1 + l2 + l3))
    exp = dict(zip(ks, (Q(44381,107712),3,12,3,11,7,2329,4,Q(3,2),52,271787,19276,Q(1,3),40,1,79,22314,3)))
    return w, {k: (lambda d, kk=k, vv=v: d[kk] == vv) for k, v in exp.items()}, negative_controls(w)

def main():
    same((is_pos(Q(0)), is_pos(Q(-1))), (False, False), "pos_strict")
    g, rules, dmg = data_checks()
    same(len(dmg), 18, "dmg_count")
    for n, r in rules.items(): check(r(g), n)
    for n, (k, obj) in dmg.items(): same(next((j for j, t in rules.items() if not t(obj)), None), k, n)
    print(f"L1:{(g['s4_gap'],g['exp_rk'],g['poly_sand'],g['subr_col'],g['w2_gap'],g['pm_face'])}")
    print(f"L2:{(g['l0_msg'],g['hub_hdr'],g['hub_dp'],g['sb_hub'],g['hub_stop'],g['f140_sq'])}")
    print(f"L3:{(g['frob_2s'],g['frob_m2'],g['frob_shp'],g['xor_codes'],g['xor_audit'],g['xor_wit'])} targeted:{len(dmg)}")

if __name__ == "__main__":
    main()
