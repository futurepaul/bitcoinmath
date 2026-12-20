"""Seam 73W. Exact rational probe: gated correlated shells, Shearer simplicial entropy, and STOP 72N.subrectpsd -> 73W.l2rank."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def sgn(x): return 1 if x >= 0 else -1


def check(tag, got, exp):
    if got != exp:
        raise RuntimeError(f"{tag}: got {got!r}, expected {exp!r}")


def same(a, b):
    if (type(a), a) != (type(b), b):
        raise RuntimeError(f"same: {a!r} vs {b!r}")
    return True


def record(log, tag, got, exp):
    same(got, exp)
    check("dup " + tag, tag in log, False)
    log[tag] = got


def le_chk(tag, lhs, rhs):
    d = rhs - lhs
    check(tag, abs(d), d)


def lt_chk(tag, lhs, rhs):
    d = rhs - lhs
    check((tag, 0), d == 0, False)
    check(tag, abs(d), d)


def gf2_rank(masks):
    b = []
    for m in masks:
        for v in b:
            m = min(m, m ^ v)
        if m:
            b.append(m)
            b.sort(reverse=True)
    return len(b)


def frac_rank(mat):
    a = [[F(v) for v in r] for r in mat]
    nr, nc, rk, r = len(a), len(a[0]), 0, 0
    for c in range(nc):
        piv = next((i for i in range(r, nr) if a[i][c] != 0), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        inv = F(1) / a[r][c]
        a[r] = [v * inv for v in a[r]]
        for i in range(nr):
            if i != r and a[i][c] != 0:
                fac = a[i][c]
                a[i] = [a[i][j] - fac * a[r][j] for j in range(nc)]
        rk += 1
        r += 1
        if r == nr:
            break
    return rk


def frac_det(mat):
    n, a, det = len(mat), [[F(v) for v in r] for r in mat], F(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if a[i][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            a[c], a[piv] = a[piv], a[c]
            det = -det
        pv = a[c][c]
        det *= pv
        for i in range(c + 1, n):
            if a[i][c] != 0:
                fac = a[i][c] / pv
                for j in range(c + 1, n):
                    a[i][j] -= fac * a[c][j]
    return det


def med_tree_1d(al, be, mu_x, dep):
    cur = [(tuple(range(len(al))), None, None)]
    acc = [[0] * len(be) for _ in range(len(al))]
    for _ in range(dep):
        nxt = []
        for idxs, lo, hi in cur:
            wx = sum(mu_x[i] for i in idxs)
            vals = sorted({al[i] for i in idxs})
            mv = next(v for v in vals if 2 * sum(mu_x[i] for i in idxs if al[i] <= v) >= wx)
            ax = [i for i in idxs if al[i] >= mv]
            by = [j for j, bv in enumerate(be) if -bv <= mv and (hi is None or -bv < hi) and (lo is None or -bv > lo)]
            for i in ax:
                for j in by:
                    check("disj", acc[i][j], 0)
                    acc[i][j] = 1
            li = tuple(i for i in idxs if al[i] < mv)
            ri = tuple(i for i in idxs if al[i] > mv)
            if li:
                nxt.append((li, lo, mv))
            if ri:
                nxt.append((ri, mv, hi))
        cur = nxt
    return acc


def loop1(log):
    xs0 = (0, 1, 2, 3)
    mu0 = (F(1, 4),) * 4
    p0_tr = med_tree_1d(xs0, [y - 4 for y in xs0], mu0, 2)
    fp, bad0, rm1, rm2, gm1, gm2, pt, pte, enf = 0, F(0), F(0), F(0), F(0), F(0), F(0), F(0), F(0)
    for i, x0 in enumerate(xs0):
        for j, y0 in enumerate(xs0):
            z0 = x0 + y0
            inp = 1 if z0 >= 4 else 0
            tp = p0_tr[i][j]
            if inp == 0 and tp == 1:
                fp += 1
            if inp == 1 and tp == 0:
                bad0 += F(1, 16)
            pu = F(1) if z0 <= 2 else (F(3, 4) if z0 == 3 else (F(1, 4) if z0 == 4 else F(0)))
            enf += F(1, 4) * pu
            for mf in range(5):
                wt = F(1, 16) * comb(4, mf) * (pu ** mf) * ((1 - pu) ** (4 - mf))
                it = F(1) if mf == 0 else F(0)
                pt += wt * it
                if inp == 0:
                    pte += wt * it
                b1, b2 = F(1 - mf), F(1 - mf + comb(mf, 2))
                rm1 += wt * (b1 - it) ** 2
                rm2 += wt * (b2 - it) ** 2
                gm1 += wt * (tp * b1 - it) ** 2
                gm2 += wt * (tp * b2 - it) ** 2
    check("fp0", fp, 0)
    lt_chk("g1", gm1, F(1, 8))
    lt_chk("r2", F(2), rm2)
    record(log, "thm11_global_gate", (fp, bad0, enf, pt, pte, rm1, rm2, gm1, gm2),
           (0, F(1, 16), F(39, 16), F(1015, 4096), F(1, 1024), F(19017, 4096), F(17235, 4096), F(307, 4096), F(127, 4096)))

    z_pr, p_cd = (F(1, 4), F(1, 4), F(1, 2)), (F(3, 4), F(1, 4), F(0))
    m1_raw, m1_gt, pc1, pc1_e, out_ngs = F(0), F(0), F(0), F(0), []
    for zr in range(3):
        pz, pu = z_pr[zr], p_cd[zr]
        iom = 1 if zr >= 1 else 0
        gz = (1 - pu) ** 3
        pc1 += pz * gz
        if iom == 0:
            pc1_e += pz * gz
        for mf in range(4):
            pm = comb(3, mf) * (pu ** mf) * ((1 - pu) ** (3 - mf))
            ng = 1 if iom == 0 else mf
            if iom == 0:
                out_ngs.append(ng)
            check("id_tg", ng == 0, iom == 1 and mf == 0)
            m1_raw += pz * pm * (5 ** mf)
            m1_gt += pz * pm * (5 ** ng)
    cap_out = max(out_ngs)
    lpz, lgz = (F(1, 4),) * 4, (F(1, 8), F(1, 2), F(3, 4), F(1))
    sdl = sum(pz * ((1 - gz) if sgn(2 * gz - 1) == 1 else gz) for pz, gz in zip(lpz, lgz, strict=True))
    mgl = sum(pz * min(gz, 1 - gz) for pz, gz in zip(lpz, lgz, strict=True))
    same(sdl, mgl)
    le_chk("mgf_ub", m1_gt - 1, 2 * ((F(68, 25) ** 4) - 1) * (1 - pc1))
    m2_raw, m2_gt = m1_raw ** 2, m1_gt ** 2
    lt_chk("mgf_sl", m2_gt * 15, m2_raw)
    record(log, "thm11_multicluster_mgf", (cap_out, pc1, pc1_e, m1_raw, m1_gt, m2_raw, m2_gt, sdl),
           (1, F(39, 64), F(1, 256), F(37, 2), F(15, 4), F(1369, 4), F(225, 16), F(7, 32)))

    orb2 = ((1, 0), (0, 1), (1, 1))
    al2 = tuple(F(sum(1 if (c[0] * a[0] + c[1] * a[1]) % 2 == 0 else -1 for c in orb2), 3) for a in product((0, 1), repeat=2))
    check("al2", al2, (F(1), F(-1, 3), F(-1, 3), F(-1, 3)))
    orb3 = tuple(c for c in product((0, 1, 2), repeat=2) if c != (0, 0))
    al3 = tuple(F(sum(2 if (c[0] * a[0] + c[1] * a[1]) % 3 == 0 else -1 for c in orb3), 16) for a in product((0, 1, 2), repeat=2))
    check("al3", (al3[0], set(al3[1:])), (F(1), {F(-1, 8)}))
    lt_chk("al_neg_lt", al2[1], al3[1])
    le_chk("al_neg_le", al2[1], al3[1])

    mats4 = (((1, 0), (0, 1)), ((0, 1), (1, 1)), ((1, 1), (1, 0)), ((0, 1), (1, 0)))
    def m2_inv(m): return ((m[1][1], m[0][1]), (m[1][0], m[0][0]))
    def m2_vec(m, v): return ((m[0][0] * v[0]) ^ (m[0][1] * v[1]), (m[1][0] * v[0]) ^ (m[1][1] * v[1]))

    vecs2 = tuple(product((0, 1), repeat=2))
    mu_b = {(0, 0): F(9, 16), (1, 0): F(3, 16), (0, 1): F(3, 16), (1, 1): F(1, 16)}
    mu_u = {v: F(1, 4) for v in vecs2}
    eta2 = max(sum(F(1, 4) * pu for li in mats4 for uv, pu in mu_b.items()
                   if ((psi[0] * m2_vec(m2_inv(li), uv)[0]) ^ (psi[1] * m2_vec(m2_inv(li), uv)[1])) == cb)
               for psi in orb2 for cb in (0, 1))
    same(eta2, F(23, 32))

    gg_r = [[F(0)] * 4 for _ in range(4)]
    gf_u = [[F(0)] * 4 for _ in range(4)]
    ms, efg, eas, h_cs = F(0), F(0), F(0), [F(0)] * 4
    for l1, u1, l2, u2 in product(range(4), vecs2, range(4), vecs2):
        px, px_u = F(1, 16) * mu_b[u1] * mu_b[u2], F(1, 16) * mu_u[u1] * mu_u[u2]
        v2 = m2_vec(mats4[l1], u2)
        avs = [((u1[0] * y1) ^ (v2[0] * y2), (u1[1] * y1) ^ (v2[1] * y2)) for y1, y2 in vecs2]
        gr = [F(1) if av == (0, 0) else F(-1, 3) for av in avs]
        for yi in range(4):
            sv = -1 + 2 * sum(1 if (bi == yi and avs[bi] == (0, 0)) else 0 for bi in range(4))
            check("f0s", sgn(sv), 1 if avs[yi] == (0, 0) else -1)
            eas += px * F(1, 4) * F(abs(sv), 9)
            efg += px * F(1, 4) * F(sv, 9) * gr[yi]
            if avs[yi] == (0, 0):
                h_cs[yi] += px * F(1, 4) * gr[yi]
        for s0 in (0, 1):
            fr = [(1 - 2 * s0) * (1 if av[0] == 0 else -1) for av in avs]
            ms += px * F(1, 8) * sum(fr)
            for i in range(4):
                for j in range(4):
                    gf_u[i][j] += px_u * F(1, 8) * fr[i] * fr[j]
        for i in range(4):
            for j in range(4):
                gg_r[i][j] += px * F(1, 4) * gr[i] * gr[j]
    mhd = max(abs(c) for c in h_cs)
    check("ms0", ms, F(0))
    check("gfsu", gf_u, [[F(1, 4) if i == j else F(0) for j in range(4)] for i in range(4)])
    lam = eta2 ** 2
    df = [[(lam if i == j else F(0)) - gg_r[i][j] for j in range(4)] for i in range(4)]
    mins = tuple(frac_det([[df[i][j] for j in range(k)] for i in range(k)]) for k in range(1, 5))
    for k, dm in enumerate(mins):
        lt_chk(("sylv", k), F(0), dm)
    le_chk("pt_m", eas, 3 * efg)
    le_chk("hd_u", mhd, 3 * eta2)
    le_chk("sc_u", eas, 9 * eta2)
    record(log, "thm12_mpo_duality", (al2[1], al3[1], eta2, ms, eas, efg, mhd, mins[0], mins[3]),
           (F(-1, 3), F(-1, 8), F(23, 32), F(0), F(1, 9), F(577, 6912), F(1, 4), F(273, 1024), F(263432253035, 29686813949952)))
    return (int(gm2.numerator), int(m2_gt.numerator), int(eta2.numerator))


def loop2(log):
    c2_f = {0: F(1, 4), 1: F(1, 4), 6: F(1, 4), 7: F(1, 4)}
    check("pf", sum(c2_f.values()), F(1))

    def dlog(q):
        check("n1", q.numerator, 1)
        den, k = q.denominator, 0
        for st in range(20):
            if den == (1 << st):
                k = st
                break
        check("p2", 1 << k, den)
        return F(k)

    def hd(q): return F(0) if q == 0 else q * dlog(q)

    w1 = sum(v for s, v in c2_f.items() if s.bit_count() <= 1)
    h1 = sum(hd(v) for s, v in c2_f.items() if s.bit_count() <= 1)
    rt, rl = hd(w1), hd(w1)
    for um in (3, 6, 5):
        mg = {}
        for s, v in c2_f.items():
            if s.bit_count() <= 1:
                mg[s & um] = mg.get(s & um, F(0)) + v
        rl += F(1, 2) * sum(hd(pa) for pa in mg.values())
        rt += F(1, 2) * sum(pa * (dlog(pa) - dlog(w1)) for pa in mg.values())
    same(h1, F(1))
    same(rt, F(1))
    le_chk("sh_l", h1, rl)

    hg = 4 * hd(F(1, 4))
    rne = hd(F(1)) + 3 * hd(F(1, 4))
    lt_chk("ne", rne, hg)

    pp, pm, mb, sb = F(3, 5), F(2, 5), F(1, 5), F(24, 25)
    ys4 = tuple(product((1, -1), repeat=4))
    def wv(yv):
        w = F(1)
        for b in yv:
            w *= pp if b == 1 else pm
        return w
    def fv(yv): return F(sgn(1 + yv[0] * yv[2] + yv[1] * yv[3] - yv[2] * yv[3]))

    pg = {am: F(0) for am in range(4)}
    for sm in range(16):
        num = F(0)
        for yv in ys4:
            ps = F(1)
            for idx in range(4):
                if (sm >> idx) & 1:
                    ps *= (yv[idx] - mb)
            num += wv(yv) * fv(yv) * ps
        pg[sm & 3] += (num * num) / (sb ** sm.bit_count())

    pca = {am: F(0) for am in range(4)}
    for y2, y3 in product((1, -1), repeat=2):
        w23 = (pp if y2 == 1 else pm) * (pp if y3 == 1 else pm)
        for am in range(4):
            num = F(0)
            for y0, y1 in product((1, -1), repeat=2):
                w01 = (pp if y0 == 1 else pm) * (pp if y1 == 1 else pm)
                ps = (y0 - mb if (am & 1) else F(1)) * (y1 - mb if (am & 2) else F(1))
                num += w01 * fv((y0, y1, y2, y3)) * ps
            pca[am] += w23 * (num * num) / (sb ** am.bit_count())
    same(pg, pca)
    check("ps1", sum(pg.values()), F(1))
    record(log, "lem21_shearer", (h1, rt, rl, rne, hg, pg[0], pg[3]),
           (F(1), F(1), F(7, 4), F(3, 2), F(2), F(10297, 15625), F(1872, 15625)))

    bags = [tuple(((2 * u + t) % 12) for t in range(4)) for u in range(6)]
    bsets = [set(b) for b in bags]
    c4e = [m for b in bags for m in ((1 << b[0]) | (1 << b[2]), (1 << b[0]) | (1 << b[3]),
                                     (1 << b[1]) | (1 << b[2]), (1 << b[1]) | (1 << b[3]))]
    rk_rg = gf2_rank(c4e)
    nu_rg = len(c4e) - rk_rg
    dbag = max(sum(1 for v in range(6) if v != u and (bsets[u] & bsets[v])) for u in range(6))

    def comp_br(cb):
        uv = set().union(*(bsets[u] for u in cb))
        br = sum(1 for w in range(6) if sum(1 for u in cb if bsets[w] & bsets[u]) >= 2)
        adj = {v: set() for v in uv}
        for w in range(6):
            hit = bsets[w] & uv
            for a in hit:
                adj[a] |= hit
        seen, cps = set(), []
        for v in sorted(uv):
            if v not in seen:
                cp, stk = {v}, [v]
                for idx in range(len(uv)):
                    if idx >= len(stk):
                        break
                    for nb in sorted(adj[stk[idx]]):
                        if nb not in cp:
                            cp.add(nb)
                            stk.append(nb)
                seen |= cp
                cps.append(len(cp))
        return len(uv), br, max(cps)

    oh = comp_br((0, 2, 4))
    th_cols = ((0, 3), (1, 4), (2, 5))
    th = tuple(comp_br(c) for c in th_cols)
    cov2 = len(set().union(*(bsets[u] for c in th_cols for u in c)))
    record(log, "thm22_2hop_bags", (dbag, rk_rg, nu_rg, oh, cov2, th),
           (2, 11, 13, (12, 3, 12), 12, ((8, 0, 4), (8, 0, 4), (8, 0, 4))))

    edges = tuple(combinations(range(5), 2))
    e_idx = {e: i for i, e in enumerate(edges)}
    tris = tuple(combinations(range(5), 3))
    tms = [((1 << e_idx[(t[0], t[1])]) | (1 << e_idx[(t[0], t[2])]) | (1 << e_idx[(t[1], t[2])])) for t in tris]
    rk_d1 = gf2_rank(tms)
    nu_d1 = len(tms) - rk_d1
    tx, ctris = 0, 0
    for tet in combinations(range(5), 4):
        xm = 0
        for sub in combinations(tet, 3):
            ti = tris.index(sub)
            xm ^= tms[ti]
            ctris |= (1 << ti)
        if xm != 0:
            tx += 1
    b1 = {sum((1 << i) for i, (u, v) in enumerate(edges) if ((vm >> u) ^ (vm >> v)) & 1) for vm in range(32)}
    kd1, crs = 0, []
    for f1 in range(1024):
        wd = sum(1 for tm in tms if (f1 & tm).bit_count() & 1)
        if wd == 0:
            kd1 += 1
        db = min((f1 ^ b).bit_count() for b in b1)
        if db != 0:
            crs.append(F(wd, db))
    mcr = min(crs)
    check("h1z", kd1, len(b1))
    mts = tuple(tuple(e_idx[tuple(sorted(((c + 1 + d) % 5, (c + 4 - d) % 5)))] for d in (0, 1)) for c in range(5))
    check("mp", sorted(i for m in mts for i in m), list(range(10)))
    mhit = max(sum(1 for ei in m if (tm >> ei) & 1) for m in mts for tm in tms)
    rk_lf = gf2_rank([sum((3 << (2 * ei)) for ei in range(10) if (tm >> ei) & 1) for tm in tms])
    record(log, "thm22_coboundary_177", (rk_d1, nu_d1, tx, ctris.bit_count(), len(b1), kd1, mcr, mhit, rk_lf),
           (6, 4, 0, 10, 16, 16, F(5, 3), 1, 6))
    return (nu_rg, ctris.bit_count(), int(mcr.numerator))


def loop3(log):
    c6 = ((0, 0, 0, 0, 0, 0), (0, 1, 1, 1, 1, 0), (1, 0, 1, 1, 0, 1), (1, 1, 0, 0, 1, 1))
    all6 = tuple(product((0, 1), repeat=6))
    i6 = tuple(x for x in all6 if min(sum(a != b for a, b in zip(x, y)) for y in c6) >= 2)
    m6 = [[sum(a != b for a, b in zip(x, y)) - 1 for y in c6] for x in i6]
    mm6 = min(v for r in m6 for v in r)
    rk6, rks6 = frac_rank(m6), frac_rank([[sgn(v) for v in r] for r in m6])

    all4 = tuple(product((0, 1), repeat=4))
    ce = tuple(y for y in all4 if (sum(y) & 1) == 0)
    co = tuple(x for x in all4 if (sum(x) & 1) == 1)
    m4 = [[2 * sum(a != b for a, b in zip(x, y)) - 1 for y in ce] for x in co]
    mm4, rk4, bsr = min(v for r in m4 for v in r), frac_rank(m4), frac_rank([[*y, 1] for y in ce])
    strl = [y for y in all4 if frac_rank([[*c, 1] for c in ce] + [[*y, 1]]) == bsr]
    das = min(sum(a != b for a, b in zip(x, y)) for x in co for y in strl)
    mir = min(2 * sum(a != b for a, b in zip(x, y)) - 1 for x in co for y in strl)
    tri, f2i = 10 + (-9), 10 * 10 + (-9) * (-9)
    record(log, "thm31_stop_cone", (len(i6), mm6, rk6, rks6, mm4, rk4, bsr, len(strl), das, mir, tri, f2i),
           (36, 1, 4, 1, 1, 5, 5, 16, 0, -1, 1, 181))

    all5 = tuple(product((0, 1), repeat=5))
    tm = sum(1 for x in all5 for y in all5
             if sum((1 if x[i] - y[i] >= 1 else 0) + (1 if y[i] - x[i] >= 1 else 0) for i in range(5)) == sum(a != b for a, b in zip(x, y)))
    check("hm5", tm, 1024)
    trks = []
    for tau in range(7):
        mt = [[2 * sum(a != b for a, b in zip(x, y)) - (2 * tau - 1) for y in all5] for x in all5]
        for xi, x in enumerate(all5):
            for yi, y in enumerate(all5):
                check(("st", tau), sgn(mt[xi][yi]), sgn(sum(a != b for a, b in zip(x, y)) - tau))
        trks.append(frac_rank(mt))
    mlr = max(trks)
    lw = [F(0)] * 6
    for sm in range(32):
        gh = sum(F(1, 32) * sgn(sum(z) - 3) * (-1 if ((sum((z[i] << i) for i in range(5)) & sm).bit_count() & 1) else 1) for z in all5)
        lw[sm.bit_count()] += gh * gh
    check("ph5", sum(lw), F(1))
    md1, md3 = 1 - (lw[0] + lw[1]), 1 - sum(lw[:4])
    msub = sum(F(1, 1024) * (1 - ((-1 if ((xi & yi).bit_count() & 1) else 1) if ((xi < 8) and (yi < 8)) else 1)) ** 2
               for xi in range(32) for yi in range(32))
    record(log, "thm31_ham_collapse", (tm, mlr, tuple(lw), md1, md3, msub),
           (1024, 6, (F(0), F(45, 64), F(0), F(10, 64), F(0), F(9, 64)), F(19, 64), F(9, 64), F(7, 64)))
    return (len(strl), mlr, int(md1.numerator))


def audit():
    log = {}
    return log, (loop1(log), loop2(log), loop3(log))


def mutations(good):
    def swap(k, idx, val):
        t = list(good[k])
        t[idx] = val
        return tuple(t)

    bad = {
        "thm11_global_gate": swap("thm11_global_gate", 8, F(71, 2048)),
        "thm11_multicluster_mgf": swap("thm11_multicluster_mgf", 6, F(227, 16)),
        "thm12_mpo_duality": swap("thm12_mpo_duality", 2, F(3, 4)),
        "lem21_shearer": swap("lem21_shearer", 3, F(2)),
        "thm22_2hop_bags": swap("thm22_2hop_bags", 3, (12, 0, 4)),
        "thm22_coboundary_177": swap("thm22_coboundary_177", 6, F(1, 2)),
        "thm31_stop_cone": swap("thm31_stop_cone", 7, 8),
        "thm31_ham_collapse": swap("thm31_ham_collapse", 3, F(21, 64)),
    }
    same(tuple(bad), tuple(good))
    for k, bv in bad.items():
        check("dist " + k, bv != good[k], True)
    return {k: (k, {**good, k: bv}) for k, bv in bad.items()}


def data_checks():
    log, _ = audit()
    obs = {k: (lambda item, key=k, ref=val: isinstance(item, dict) and (key in item) and (type(item[key]) is type(ref)) and (item[key] == ref))
           for k, val in log.items()}
    return log, obs, mutations(log)


def negative_controls():
    good, obs, edits = data_checks()
    same([k for k, pred in obs.items() if not pred(good)], [])
    caught = []
    for label, (want, damaged) in edits.items():
        failed = [k for k, pred in obs.items() if not pred(damaged)]
        same(failed, [want])
        caught.extend(failed)
    same(caught, list(good))
    return len(caught)


if __name__ == "__main__":
    facts, stats = audit()
    for name, vals in zip(("loop1_gated_shells_and_mpo_duality",
                           "loop2_shearer_simplicial_entropy",
                           "loop3_stop_subrectpsd_to_l2rank"), stats, strict=True):
        print(name, *vals)
    print("targeted_obligations_verified", negative_controls())
