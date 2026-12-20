"""Seam 72W. Exact rational probe: multi-register shell peeling, short-cycle motif entropy, and MPO spectral contraction."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial


def sgn(x): return 1 if x >= 0 else -1


def check(tag, actual, expected):
    if actual != expected:
        raise RuntimeError(f"{tag}: got {actual!r}, expected {expected!r}")


def record(log, tag, actual, expected):
    check(tag, actual, expected)
    check("dup " + tag, tag in log, False)
    log[tag] = actual


def le_chk(tag, lhs, rhs):
    d = rhs - lhs
    check(tag, abs(d), d)


def lt_chk(tag, lhs, rhs):
    d = rhs - lhs
    check((tag, 0), d == 0, False)
    check(tag, abs(d), d)


def poly_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_eval(cs, x):
    acc = F(0)
    for c in reversed(cs):
        acc = acc * x + c
    return acc


def cheb_p(k):
    t0, t1 = [F(1)], [F(0), F(1)]
    for _ in range(2, k + 1):
        t2 = [F(0)] + [2 * c for c in t1]
        for i, c in enumerate(t0):
            t2[i] -= c
        t0, t1 = t1, t2
    q = poly_mul(t1[1:], t1[1:])
    ik = sum(c / (i + 1) for i, c in enumerate(q))
    return [F(0)] + [c / ((i + 1) * ik) for i, c in enumerate(q)]


def gf2_rank(masks):
    b = []
    for m in masks:
        for v in b:
            m = min(m, m ^ v)
        if m:
            b.append(m)
            b.sort(reverse=True)
    return len(b)


def eval_xor(masks, sel):
    acc = 0
    for i, m in enumerate(masks):
        if (sel >> i) & 1:
            acc ^= m
    return acc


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


def med_tree(al, be, mu, dep):
    sl = [[] for _ in range(dep)]

    def rec(d, xs, ys):
        if not xs or d == dep:
            return
        wv, acc, mv = sum(mu[x] for x in xs), F(0), 0
        for v in sorted({al[x] for x in xs}):
            acc += sum(mu[x] for x in xs if al[x] == v)
            if acc * 2 >= wv:
                mv = v
                break
        av, bv = tuple(x for x in xs if al[x] >= mv), tuple(y for y in ys if -be[y] <= mv)
        if bv:
            sl[d].append((av, bv))
        rec(d + 1, [x for x in xs if al[x] < mv], [y for y in ys if -be[y] < mv])
        rec(d + 1, [x for x in xs if al[x] > mv], [y for y in ys if -be[y] > mv])

    rec(0, list(range(len(al))), list(range(len(be))))
    mat = [[0] * len(be) for _ in range(len(al))]
    for s in sl:
        sx, sy = set(), set()
        for av, bv in s:
            for x in av:
                check("dx", x in sx, False)
                sx.add(x)
            for y in bv:
                check("dy", y in sy, False)
                sy.add(y)
                for x in av:
                    check("dxy", mat[x][y], 0)
                    mat[x][y] = 1
    return mat


def loop1(log):
    xs = [(a, b) for a in range(4) for b in range(4)]
    mu, a1, a2 = [F(1, 16)] * 16, [x[0] for x in xs], [x[1] for x in xs]
    m1_3, m2_3 = med_tree(a1, [y[0] - 3 for y in xs], mu, 2), med_tree(a2, [y[1] - 3 for y in xs], mu, 2)
    m1_4, m2_4 = med_tree(a1, [y[0] - 4 for y in xs], mu, 2), med_tree(a2, [y[1] - 4 for y in xs], mu, 2)
    pv = (F(3, 4), F(-1, 2), F(1))
    bad, ok, mbad, pmse, smse = 0, 0, F(0), F(0), F(0)
    for i, j in product(range(16), repeat=2):
        t1e = int(xs[i][0] + xs[j][0] >= 3 and xs[i][1] + xs[j][1] >= 3)
        t2e = int(xs[i][0] + xs[j][0] >= 4 and xs[i][1] + xs[j][1] >= 4)
        t1t, t2t = m1_3[i][j] * m2_3[i][j], m1_4[i][j] * m2_4[i][j]
        le_chk("n1", t2e, t1e)
        le_chk("n2", t1t, t1e)
        le_chk("n3", t2t, t2e)
        reg = 2 if t2e else (1 if t1e else 0)
        fv = 1 if reg != 1 else -1
        mp = pv[0] + t1t * (pv[1] - pv[0]) + t2t * (pv[2] - pv[1])
        err = abs(mp - fv)
        pmse += F(1, 256) * err * err
        smse += F(1, 256) * (pv[reg] - fv) ** 2
        if t1t == t1e and t2t == t2e:
            check("tel", mp, pv[reg])
            ok += 1
        else:
            bad += 1
            mbad = max(mbad, err)
    pub = smse + 36 * F(bad, 256)
    le_chk("pub", pmse, pub)
    m2r, prt = F(1, 2 * (3 + 9 + 27)), F(1, 16)
    pext = (F(1, 4) + F(1, 32)) ** 2 - prt
    le_chk("eub", pext, F(1, 4))
    record(log, "thm11_peeling", (ok, bad, mbad, pmse, smse, pub, m2r, prt, pext),
           (226, 30, F(7, 4), F(1663, 4096), F(103, 1024), F(4423, 1024), F(1, 78), F(1, 16), F(17, 1024)))

    dsf, pf = 4, F(1, 4)
    bms, iubs, pubs, psc = [], [], [], 0
    for kd in (1, 2, 3):
        mk = F(0)
        for bits in product((0, 1), repeat=dsf):
            nf = sum(bits)
            wt = (pf ** nf) * ((1 - pf) ** (dsf - nf))
            pk = sum(((-1) ** r) * comb(nf, r) for r in range(kd + 1))
            it = int(nf == 0)
            df = abs(pk - it)
            check(("b", kd, nf), df, comb(nf - 1, kd) if nf > kd else 0)
            mk += wt * df * df
            po, pi = F(1), F(-1)
            check("ps", abs((po + pk * (pi - po)) - ((1 - it) * po + it * pi)), 2 * df)
            psc += 1
        iub = sum(comb(dsf, m) * (pf ** m) * (comb(m - 1, kd) ** 2) for m in range(kd + 1, dsf + 1))
        pob = sum(F(4 ** m, 4 * factorial(m)) for m in range(kd + 1, dsf + 1))
        le_chk(("u1", kd), mk, iub)
        le_chk(("u2", kd), iub, pob)
        bms.append(mk)
        iubs.append(iub)
        pubs.append(pob)
    record(log, "thm12_bonf", (tuple(bms), tuple(iubs), tuple(pubs), psc, (1 - pf) ** dsf),
           ((F(111, 256), F(21, 256), F(1, 256)), (F(169, 256), F(25, 256), F(1, 256)), (F(22, 3), F(16, 3), F(8, 3)), 48, F(81, 256)))

    b3ok = 0
    for u, v, xb, yb in product((0, 1), repeat=4):
        z = 3 * (u - v) + (xb - yb)
        check("b3", int(z >= 0) + int(-z >= 0) - 1, int(u == v and xb == yb))
        b3ok += 1
    weq = 2 * (3 ** 4 - 3)
    check("weq", weq, 4 * (3 + 9 + 27))
    pg2 = (1 - F(7, 16)) ** 2 - F(1, 4)
    le_chk("g2", pg2, F(1, 8))
    mults = tuple(comb(4, r) * (3 ** r) for r in range(5))
    check("msum", sum(mults), 256)
    lams = (1 - 2 * (F(3, 4) ** 4),) + tuple(-2 * (F(3, 4) ** (4 - r)) * (F(1, 4) ** r) for r in range(1, 5))
    wts = tuple(mults[r] * lams[r] * lams[r] for r in range(5))
    check("pars", sum(wts), F(1))
    w1l, w2l = F(73, 100), F(51, 100)
    lt_chk("wl1", w1l * w1l, wts[1])
    lt_chk("wl2", w2l * w2l, wts[2])
    kf1, kf2 = ((w1l - F(1, 4)) / (1 + F(1, 4))) ** 2 * mults[1], ((w2l - F(1, 8)) / (1 + F(1, 8))) ** 2 * mults[2]
    record(log, "thm12_svd", (b3ok, F(1, weq), pg2, mults, wts[0], wts[1], wts[2], wts[2] + wts[3] + wts[4], wts[3] + wts[4], kf1, kf2),
           (16, F(1, 156), F(17, 256), (1, 12, 54, 108, 81), F(2209, 16384), F(2187, 4096),
            F(2187, 8192), F(5427, 16384), F(1053, 16384), F(27648, 15625), F(11858, 1875)))
    return (ok, int(bms[0].numerator), int(mults[2]))


def loop2_shortcycle_motif_entropy(log):
    mu_b, sig_b = F(9, 41), F(40, 41)
    check("pyth", mu_b * mu_b + sig_b * sig_b, F(1))
    mus, sigs = (mu_b, F(0), mu_b, F(0)), (sig_b, F(1), sig_b, F(1))
    pts4 = tuple(product((1, -1), repeat=4))
    probs4 = [F(1) for _ in pts4]
    for idx, y in enumerate(pts4):
        for i in range(4):
            probs4[idx] *= (1 + mus[i]) / 2 if y[i] == 1 else (1 - mus[i]) / 2
    check("psum4", sum(probs4), F(1))
    f4 = [sgn((y[0] + 2 * y[1] + y[0] * y[1]) + (2 * y[2] - y[3] + y[2] * y[3])) for y in pts4]
    cs = {}
    for mask in range(16):
        acc = F(0)
        for pr, y, fv in zip(probs4, pts4, f4, strict=True):
            psi = F(1)
            for i in range(4):
                if (mask >> i) & 1:
                    psi *= (y[i] - mus[i]) / sigs[i]
            acc += pr * fv * psi
        cs[mask] = acc
    check("pars4", sum(v * v for v in cs.values()), F(1))
    pts2 = tuple(product((1, -1), repeat=2))
    probs2 = [((1 + mu_b) / 2 if y[0] == 1 else (1 - mu_b) / 2) * F(1, 2) for y in pts2]
    f_map = dict(zip(pts4, f4, strict=True))
    sym_e = [F(0)] * 4
    for i0, i1, j0, j1 in product(range(4), repeat=4):
        w_om = probs2[i0] * probs2[i1] * probs2[j0] * probs2[j1]
        b0, b1 = (pts2[i0], pts2[i1]), (pts2[j0], pts2[j1])
        v = [f_map[b0[a] + b1[b]] for a in (0, 1) for b in (0, 1)]
        for u_idx, hs in enumerate((v[0] + v[1] + v[2] + v[3], v[0] + v[1] - v[2] - v[3],
                                    v[0] - v[1] + v[2] - v[3], v[0] - v[1] - v[2] + v[3])):
            sym_e[u_idx] += w_om * F(hs, 4) ** 2
    for u_mask in range(4):
        rhs = sum(val * val * F(1, 1 << ((int(bool(s & 3)) | (2 * int(bool(s & 12)))).bit_count()))
                  for s, val in cs.items() if ((int(bool(s & 3)) | (2 * int(bool(s & 12)))) & u_mask) == u_mask)
        check(("sym", u_mask), sym_e[u_mask], rhs)
    core_f = [F(1 - y[0], 2) + F(1 + y[0], 2) * y[1] for y in pts2]
    core_w = tuple((sum(core_f[k] * (pts2[k][0] if m & 1 else 1) * (pts2[k][1] if m & 2 else 1) for k in range(4)) / 4) ** 2 for m in range(4))
    record(log, "lem21_sym", (mu_b, sig_b, tuple(sym_e), core_w),
           (F(9, 41), F(40, 41),
            (F(1642989, 2825761), F(337188, 2825761), F(673388, 2825761), F(172196, 2825761)),
            (F(1, 4), F(1, 4), F(1, 4), F(1, 4))))

    dist = {0: F(1)}
    for _ in range(16):
        nd = {}
        for k, pk in dist.items():
            for s, ps in ((-1, F(1, 8)), (0, F(3, 4)), (1, F(1, 8))):
                nd[k + s] = nd.get(k + s, F(0)) + pk * ps
        dist = nd
    check("dsum", sum(dist.values()), F(1))
    moms = []
    for m_exp in (2, 3, 4):
        em = sum(pr * (F(k, 2) ** (2 * m_exp)) for k, pr in dist.items())
        lt_chk(("bm", m_exp), em, (8 * m_exp) ** m_exp)
        moms.append(em)
    p3 = cheb_p(3)
    e3_ok, gt1_cnt, e3_tail = 0, 0, F(0)
    for k, pr in dist.items():
        u = F(k, 8)
        pv = poly_eval(p3, u)
        ev = (1 - pv * pv) + 4 * (u ** 6) * (1 + pv * pv)
        le_chk(("e3", k), (pv - sgn(u)) ** 2, ev)
        e3_ok += 1
        if abs(u) > 1:
            gt1_cnt += 1
            e3_tail += pr * ev
    record(log, "lem21_bern", (len(dist), tuple(moms), e3_ok, gt1_cnt, e3_tail),
           (33, (F(49, 16), F(2033, 128), F(239117, 2048)), 33, 16, F(44407440955695381475, 75557863725914323419136)))

    m1 = [sum(1 << i for i in (a, 2 + b, 4 + c)) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    m2z = [sum(1 << i for i in (a, 6 + b, 8 + c)) for a in (0, 2) for b in (0, 1) for c in (0, 1)]
    rk1, rk2z, rk_u0 = gf2_rank(m1), gf2_rank(m2z), gf2_rank(m1 + m2z)
    b8 = [m1[0], m1[1], m1[2], m1[4], m2z[0], m2z[1], m2z[2], m2z[4]]
    check("b8rk", gf2_rank(b8), 8)
    counts8 = [0] * 256
    for y_mask in range(1024):
        code = sum(((y_mask & bm).bit_count() & 1) << idx for idx, bm in enumerate(b8))
        counts8[code] += 1
    check("unif8", counts8, [4] * 256)
    m2o = [sum(1 << i for i in (a, b, 7 + c)) for a in (0, 1) for b in (2, 6) for c in (0, 1)]
    rk2o, rk_u1 = gf2_rank(m2o), gf2_rank(m1 + m2o)
    cm = [[(1 << u) | (1 << v) for u, v in cyc] for cyc in
          (((0, 3), (3, 1), (1, 4), (4, 0)), ((1, 5), (5, 2), (2, 6), (6, 1)), ((2, 7), (7, 0), (0, 8), (8, 2)))]
    spans = [{eval_xor(c, sel) for sel in range(1, 16)} - {0} for c in cm]
    for i, j in combinations(range(3), 2):
        check(("disj", i, j), len(spans[i] & spans[j]), 0)
    mot_rels = [len(idxs) for um in range(1, 8) for idxs in ([i for i in range(3) if (um >> i) & 1],)
                for tup in product(*(spans[i] for i in idxs)) if eval_xor(tup, (1 << len(idxs)) - 1) == 0]
    all_c4 = cm[0] + cm[1] + cm[2]
    rk_c4 = gf2_rank(all_c4)
    sys_c4 = min(sel.bit_count() for sel in range(1, 1 << 12) if eval_xor(all_c4, sel) == 0)
    record(log, "thm22_motif", (rk_u0, rk1 + rk2z - rk_u0, 16 - rk_u0, rk_u1, rk1 + rk2o - rk_u1, 16 - rk_u1, rk_c4, 12 - rk_c4, sys_c4, min(mot_rels), len(mot_rels)),
           (8, 0, 8, 7, 1, 9, 8, 4, 4, 3, 1))
    return (int(moms[0].numerator), 16 - rk_u0, min(mot_rels))


def mat2_mul(a, b):
    return (((a[0][0] * b[0][0] + a[0][1] * b[1][0]) & 1, (a[0][0] * b[0][1] + a[0][1] * b[1][1]) & 1),
            ((a[1][0] * b[0][0] + a[1][1] * b[1][0]) & 1, (a[1][0] * b[0][1] + a[1][1] * b[1][1]) & 1))


def mat2_vec(a, v): return ((a[0][0] * v[0] + a[0][1] * v[1]) & 1, (a[1][0] * v[0] + a[1][1] * v[1]) & 1)
def mat2_inv(a): return ((a[1][1], a[0][1]), (a[1][0], a[0][0]))
def mat2_T(a): return ((a[0][0], a[1][0]), (a[0][1], a[1][1]))
def dot2(u, v): return (u[0] * v[0] + u[1] * v[1]) & 1


def loop3_rank1adj_split_and_mpo(log):
    check("det0", frac_det([[F(1), F(1)], [F(1), F(1)]]), F(0))
    check("detsw", frac_det([[F(0), F(1)], [F(1), F(0)]]), F(-1))
    orb3 = (1, 2, 4)
    check("mzero", sum(1 if ((c & (x ^ y)).bit_count() & 1) == 0 else -1 for c in orb3 for x in range(8) for y in range(8)), 0)
    a_stop = [[F(sum(1 if ((c & ((x >> 3) ^ (x & 7) ^ (y >> 3) ^ (y & 7))).bit_count() & 1) == 0 else -1 for c in orb3), 192)
               for y in range(64)] for x in range(64)]
    frob2_stop = sum(v * v for r in a_stop for v in r)
    rk_stop = frac_rank(a_stop)
    eig_vec = [F(1 if (((y >> 3) ^ (y & 7)) & 1) == 0 else -1, 8) for y in range(64)]
    check("ev0", eig_vec[0], F(1, 8))
    check("evnorm", sum(v * v for v in eig_vec), F(1))
    av = [sum(a_stop[x][y] * eig_vec[y] for y in range(64)) for x in range(64)]
    hthv_norm2 = 3 * sum(v * v for v in av)
    ata = [[3 * sum(a_stop[x][i] * a_stop[x][j] for x in range(64)) for j in range(64)] for i in range(64)]
    tr_h = sum(ata[i][i] for i in range(64))
    tr_h2 = sum(ata[i][j] * ata[j][i] for i in range(64) for j in range(64))

    eye2, c3, s12 = ((1, 0), (0, 1)), ((0, 1), (1, 1)), ((0, 1), (1, 0))
    check("m_cs", mat2_mul(c3, s12), ((1, 0), (1, 1)))
    check("m_sc", mat2_mul(s12, c3), ((1, 1), (0, 1)))
    check("m_ci", mat2_mul(c3, mat2_inv(c3)), eye2)
    mats, orb2, vecs2 = (eye2, c3, s12), ((1, 0), (0, 1), (1, 1)), ((0, 0), (1, 0), (0, 1), (1, 1))
    off_nz, diag_s = 0, 0
    for li, uv in product(mats, vecs2):
        lit = mat2_T(mat2_inv(li))
        for p1, p2 in product(orb2, repeat=2):
            ch = mat2_vec(lit, p1)
            check("inv_chk", mat2_vec(mat2_T(li), ch), p1)
            for yb in (0, 1):
                val = int(ch == mat2_vec(lit, p2)) * (1 if (dot2(ch, uv) & yb) == 0 else -1)
                if p1 == p2:
                    diag_s += val
                elif val != 0:
                    off_nz += 1
    check("diags", diag_s, 36)
    mu_u_unif = {v: F(1, 4) for v in vecs2}
    mu_u_bias = {(0, 0): F(9, 16), (1, 0): F(3, 16), (0, 1): F(3, 16), (1, 1): F(1, 16)}
    check("bsum", sum(mu_u_bias.values()), F(1))

    def step_fiber_norm2(mu_u):
        return max(sum(F(1, 3) * pu for li in mats for u_v, pu in mu_u.items()
                       if dot2(psi, mat2_vec(mat2_inv(li), u_v)) == c_bit)
                   for psi in orb2 for c_bit in (0, 1))

    eta2_unif, eta2_bias = step_fiber_norm2(mu_u_unif), step_fiber_norm2(mu_u_bias)

    def build_2step_gram(mu_u):
        ys = tuple(product((0, 1), repeat=2))
        gg, gf1 = [[F(0)] * 4 for _ in range(4)], [[F(0)] * 4 for _ in range(4)]
        cf0, cd1 = F(0), F(0)
        for l1, u1, l2, u2 in product(range(3), vecs2, range(3), vecs2):
            px = F(1, 9) * mu_u[u1] * mu_u[u2]
            v2 = mat2_vec(mats[l1], u2)
            gr, fr = [], []
            for y1, y2 in ys:
                av2 = ((u1[0] * y1) ^ (v2[0] * y2), (u1[1] * y1) ^ (v2[1] * y2))
                gv = F(sum(1 if dot2(c, av2) == 0 else -1 for c in orb2), 3)
                gr.append(gv)
                fr.append(1 if av2[0] == 0 else -1)
                cf0 += px * F(1, 4) * (1 if av2 == (0, 0) else -1) * gv
                cd1 += px * F(1, 4) * (1 if (u1[0] * y1) == 0 else -1) * gv
            for i, j in product(range(4), repeat=2):
                gg[i][j] += px * F(1, 4) * gr[i] * gr[j]
                gf1[i][j] += px * F(1, 4) * fr[i] * fr[j]
        return gg, gf1, cf0, cd1

    gg_u, gf1_u, cf0_u, cd1_u = build_2step_gram(mu_u_unif)
    gg_b, _, _, _ = build_2step_gram(mu_u_bias)
    check("ggu", gg_u, [[F(1, 4) if i == 0 and j == 0 else (F(1, 12) if i == j else F(0)) for j in range(4)] for i in range(4)])
    check("gf1u", gf1_u, [[F(1, 4) if i == j else F(0) for j in range(4)] for i in range(4)])
    port_ub = 4 * (1 - F(3, 4) * F(3, 4)) ** 2
    le_chk("port_d1", cd1_u * cd1_u, port_ub)
    nondiag_b = sum(1 for i in range(4) for j in range(4) if i != j and gg_b[i][j] != 0)
    lam_b = eta2_bias ** 2
    diff_b = [[(lam_b if i == j else F(0)) - gg_b[i][j] for j in range(4)] for i in range(4)]
    minors_b = tuple(frac_det([[diff_b[i][j] for j in range(k)] for i in range(k)]) for k in range(1, 5))
    for k, dm in enumerate(minors_b):
        lt_chk(("sylv", k), F(0), dm)
    tr_u = sum(gg_u[i][i] for i in range(4))
    record(log, "thm31_stop", (rk_stop, frob2_stop, tr_h, tr_h2, hthv_norm2, cd1_u, port_ub),
           (3, F(1, 3), F(1), F(1, 3), F(1, 3), F(1, 3), F(49, 64)))
    record(log, "thm31_mpo", (off_nz, eta2_unif, eta2_bias, cf0_u, (cf0_u * cf0_u) / tr_u, gg_u[0][0] / tr_u, nondiag_b, minors_b[0], minors_b[3]),
           (0, F(1, 2), F(3, 4), F(5, 8), F(25, 32), F(1, 2), 12, F(5, 16), F(5733271, 339738624)))
    return (rk_stop, nondiag_b, int(cf0_u.numerator))


def audit():
    log = {}
    return log, (loop1(log), loop2_shortcycle_motif_entropy(log), loop3_rank1adj_split_and_mpo(log))


def mutations(good):
    def swap(k, idx, val):
        t = list(good[k])
        t[idx] = val
        return tuple(t)

    bad = {
        "thm11_peeling": swap("thm11_peeling", 6, F(1, 39)),
        "thm12_bonf": swap("thm12_bonf", 0, (F(111, 256), F(21, 256), F(1, 128))),
        "thm12_svd": swap("thm12_svd", 10, F(11858, 1876)),
        "lem21_sym": swap("lem21_sym", 3, (F(1, 4), F(1, 4), F(1, 4), F(1, 2))),
        "lem21_bern": swap("lem21_bern", 3, 15),
        "thm22_motif": swap("thm22_motif", 9, 4),
        "thm31_stop": swap("thm31_stop", 4, F(1, 16)),
        "thm31_mpo": swap("thm31_mpo", 5, F(1, 4)),
    }
    check("cov", tuple(bad), tuple(good))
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
    check("base", [k for k, pred in obs.items() if not pred(good)], [])
    caught = []
    for label, (want, damaged) in edits.items():
        failed = [k for k, pred in obs.items() if not pred(damaged)]
        check(("single", label), failed, [want])
        caught.extend(failed)
    check("all", caught, list(good))
    return len(caught)


if __name__ == "__main__":
    facts, stats = audit()
    for name, vals in zip(("loop1_multireg_shell_peeling", "loop2_shortcycle_motif_entropy", "loop3_rank1adj_split_and_mpo"), stats, strict=True):
        print(name, *vals)
    print("targeted_obligations_verified", negative_controls())
