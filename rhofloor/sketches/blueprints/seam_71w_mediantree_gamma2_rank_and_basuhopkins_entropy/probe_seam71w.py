"""Seam 71W. Exact rational probe: median-tree gamma2/nuclear PORT, correlated non-XOR shells, and hypergraph entropy."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def check(tag, actual, expected):
    if actual != expected:
        raise RuntimeError(f"{tag}: got {actual!r}, expected {expected!r}")


def record(log, tag, actual, expected):
    check(tag, actual, expected)
    check("dup " + tag, tag in log, False)
    log[tag] = actual


def sgn(x):
    return 1 if x >= 0 else -1


def signs_cube(k):
    return tuple(product((1, -1), repeat=k))


def poly_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_eval(coeffs, x):
    acc = F(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def cheb_sign_poly(k):
    t0, t1 = [F(1)], [F(0), F(1)]
    for _ in range(2, k + 1):
        t2 = [F(0)] + [2 * c for c in t1]
        for i, c in enumerate(t0):
            t2[i] -= c
        t0, t1 = t1, t2
    q = poly_mul(t1[1:], t1[1:])
    ik = sum(c / (i + 1) for i, c in enumerate(q))
    return t1, ik, [F(0)] + [c / ((i + 1) * ik) for i, c in enumerate(q)]


def eval_xor(masks, sel):
    acc = 0
    for idx, m in enumerate(masks):
        if (sel >> idx) & 1:
            acc ^= m
    return acc


def build_median_tree(alpha, beta, mu_x, depth):
    nx, ny = len(alpha), len(beta)
    slices, leaves = [[] for _ in range(depth)], []

    def rec(d, xs_sub, ys_sub):
        if not xs_sub:
            return
        if d == depth:
            leaves.append((tuple(xs_sub), tuple(ys_sub)))
            return
        w_v = sum(mu_x[x] for x in xs_sub)
        acc, mv = F(0), 0
        for val in sorted({alpha[x] for x in xs_sub}):
            acc += sum(mu_x[x] for x in xs_sub if alpha[x] == val)
            if acc * 2 >= w_v:
                mv = val
                break
        av = tuple(x for x in xs_sub if alpha[x] >= mv)
        bv = tuple(y for y in ys_sub if -beta[y] <= mv)
        if bv:
            slices[d].append((av, bv))
        x_lt = [x for x in xs_sub if alpha[x] < mv]
        x_gt = [x for x in xs_sub if alpha[x] > mv]
        w_eq = sum(mu_x[x] for x in xs_sub if alpha[x] == mv)
        w_lt, w_gt = sum(mu_x[x] for x in x_lt), sum(mu_x[x] for x in x_gt)
        check("mpart", w_lt + w_eq + w_gt, w_v)
        check("mge", (w_lt + w_eq) * 2 >= w_v, True)
        check("mgt", w_gt * 2 <= w_v, True)
        rec(d + 1, x_lt, [y for y in ys_sub if -beta[y] < mv])
        rec(d + 1, x_gt, [y for y in ys_sub if -beta[y] > mv])

    rec(0, list(range(nx)), list(range(ny)))
    mat = [[0] * ny for _ in range(nx)]
    for sl in slices:
        sx, sy = set(), set()
        for av, bv in sl:
            for x in av:
                check("dx", x in sx, False)
                sx.add(x)
            for y in bv:
                check("dy", y in sy, False)
                sy.add(y)
                for x in av:
                    check("dxy", mat[x][y], 0)
                    mat[x][y] = 1
    return slices, leaves, mat


def fwht(vals):
    w = [F(v) for v in vals]
    n, step, merges = len(w), 1, 0
    while step < n:
        for base in range(0, n, 2 * step):
            for idx in range(base, base + step):
                u, v = w[idx], w[idx + step]
                w[idx], w[idx + step] = u + v, u - v
                merges += 1
        step *= 2
    check("fwht", 2 * merges, n * (n.bit_length() - 1))
    return [v / n for v in w]


def gf2_rank(masks):
    basis, seen = [], 0
    for mask in masks:
        cur = mask
        for b in basis:
            if (cur >> (b.bit_length() - 1)) & 1:
                cur ^= b
        if cur != 0:
            basis.append(cur)
            basis.sort(reverse=True)
        seen += 1
    check("gf2", seen, len(masks))
    return len(basis)


def mat_rank(mat):
    rows = [[F(v) for v in row] for row in mat]
    m, n, pivs = len(rows), len(rows[0]), 0
    for col in range(n):
        piv = next((r for r in range(pivs, m) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[pivs], rows[piv] = rows[piv], rows[pivs]
        pv = rows[pivs][col]
        rows[pivs] = [v / pv for v in rows[pivs]]
        for r in range(m):
            if r != pivs and rows[r][col] != 0:
                fac = rows[r][col]
                rows[r] = [a - fac * b for a, b in zip(rows[r], rows[pivs], strict=True)]
        pivs += 1
    return pivs


def loop1_mediantree_gamma2_port(log):
    mu_x = (F(1, 32), F(1, 32), F(17, 32), F(3, 32), F(2, 32), F(3, 32), F(3, 32), F(2, 32))
    mu_y = (F(3, 32), F(5, 32), F(4, 32), F(6, 32), F(2, 32), F(4, 32), F(5, 32), F(3, 32))
    check("mux", sum(mu_x), F(1))
    check("muy", sum(mu_y), F(1))
    a1, b1 = (0, 2, 5, 6, 8, 9, 11, 14), (-1, -3, -5, -7, -8, -10, -12, -15)
    a2, b2 = (10, 4, 1, 7, 13, 2, 15, 6), (-2, -5, -6, -8, -11, -13, -14, -3)
    eq_x, eq_y = (0, 1, 0, 1, 0, 1, 0, 1), (0, 0, 1, 1, 0, 1, 0, 1)

    sl1, lf1, m1 = build_median_tree(a1, b1, mu_x, 2)
    sl2, _, m2 = build_median_tree(a2, b2, mu_x, 2)
    check("heavy0", sum(1 for xs, _ in lf1 if 2 in xs), 0)
    mb1 = max(sum(mu_x[x] for x in range(8) if (1 if a1[x] + b1[y] >= 0 else 0) != m1[x][y]) for y in range(8))
    mb2 = max(sum(mu_x[x] for x in range(8) if (1 if a2[x] + b2[y] >= 0 else 0) != m2[x][y]) for y in range(8))

    t_ex = [[1 if (a1[x] + b1[y] >= 0 and a2[x] + b2[y] >= 0 and eq_x[x] == eq_y[y]) else 0 for y in range(8)] for x in range(8)]
    t_ap = [[0] * 8 for _ in range(8)]
    rchk, scnt, nucs = 0, 0, []
    for d1 in range(2):
        for d2 in range(2):
            rects = []
            for ax1, by1 in sl1[d1]:
                for ax2, by2 in sl2[d2]:
                    sx, sy = set(ax1) & set(ax2), set(by1) & set(by2)
                    for c in (0, 1):
                        rx = tuple(sorted(x for x in sx if eq_x[x] == c))
                        ry = tuple(sorted(y for y in sy if eq_y[y] == c))
                        if len(rx) * len(ry):
                            rects.append((rx, ry))
            ux = [x for rx, _ in rects for x in rx]
            uy = [y for _, ry in rects for y in ry]
            check("sdx", len(ux), len(set(ux)))
            check("sdy", len(uy), len(set(uy)))
            nucs.append(sum(mu_x[x] for x in ux) * sum(mu_y[y] for y in uy))
            mr = len(rects)
            rsum = [[0] * 8 for _ in range(8)]
            for sig in signs_cube(mr + 2):
                fx, gy = [sig[mr]] * 8, [sig[mr + 1]] * 8
                for ti, (rx, ry) in enumerate(rects):
                    for x in rx:
                        fx[x] = sig[ti]
                    for y in ry:
                        gy[y] = sig[ti]
                for x in range(8):
                    for y in range(8):
                        rsum[x][y] += fx[x] * gy[y]
            den = 1 << (mr + 2)
            for x in range(8):
                for y in range(8):
                    ins = 1 if any((x in rx and y in ry) for rx, ry in rects) else 0
                    check("rad", F(rsum[x][y], den), F(ins))
                    t_ap[x][y] += ins
                    rchk += 1
            scnt += 1
    check("tsub", sum(1 for x in range(8) for y in range(8) if t_ap[x][y] > t_ex[x][y]), 0)
    l2_err = sum(mu_x[x] * mu_y[y] * (t_ex[x][y] - t_ap[x][y]) ** 2 for x in range(8) for y in range(8))
    record(log, "thm11 doubly disjoint rademacher and svd",
           (scnt, rchk, mb1, mb2, max(nucs), l2_err, mat_rank(t_ap)), (4, 256, F(5, 32), F(3, 16), F(3, 32), F(9, 512), 2))

    s_eq = (F(3, 8),) * 8
    l_eq = sum(s_eq)
    t_eq = sum(v * v for v in s_eq[4:])
    check("tsharp", t_eq, l_eq * l_eq / 16)
    s_nu = (F(5, 4), F(3, 4), F(1, 2), F(1, 4), F(1, 4))
    t_nu = sum(v * v for v in s_nu[2:])
    l_nu = sum(s_nu)
    check("tgap", l_nu * l_nu / 8 - t_nu, F(3, 4))

    t3, i3, p3 = cheb_sign_poly(3)
    t5, i5, p5 = cheb_sign_poly(5)
    l1_t3, l1_t5 = sum(abs(c) for c in t3), sum(abs(c) for c in t5)
    l1_p3, l1_p5 = sum(abs(c) for c in p3), sum(abs(c) for c in p5)
    wp3 = sum(abs(c) * (2 ** i) for i, c in enumerate(p3))
    grid = (F(-1), F(-3, 4), F(-1, 2), F(-1, 4), F(-1, 8), F(0), F(1, 8), F(1, 4), F(1, 2), F(3, 4), F(1))
    gok, kerrs = 0, []
    for z in grid:
        for kv, pv in ((3, p3), (5, p5)):
            val = poly_eval(pv, z)
            check("pabs", abs(val) <= 1, True)
            check("psgn", z * val >= 0, True)
            err = abs(val - sgn(z))
            check("perr", err <= 1, True)
            if z != 0:
                kerrs.append(err * kv * abs(z))
            gok += 1
    record(log, "thm11 nuclear tail sharpness and chebyshev l1",
           (t_eq, t_nu, i3, i5, l1_t3, l1_t5, l1_p3, l1_p5, wp3, gok, max(kerrs)),
           (F(9, 16), F(3, 8), F(21, 5), F(463, 63), F(7), F(41), F(101, 21), F(20383, 463), F(922, 21), 22, F(718577405, 1941962752)))

    n_pts = 16
    u16 = (F(1, n_pts),) * n_pts
    wts, w0 = (F(3, 10), F(-1, 5), F(1, 5), F(-3, 20), F(3, 20)), F(-1, 20)
    check("wl1", sum(abs(w) for w in wts), F(1))
    specs = (((1, 2, 4, 8), (1, 2, 4, 8), 0), ((8, 1, 4, 2), (2, 8, 1, 4), -1), ((4, 8, 2, 1), (4, 2, 8, 1), 2),
             ((2, 4, 8, 1), (8, 4, 1, 2), -2), ((1, 8, 2, 4), (1, 4, 8, 2), 1))
    h_ex, h_ap = [], []
    for wa, wb, sh in specs:
        ax = [sum(wa[b] * ((x >> b) & 1) for b in range(4)) for x in range(n_pts)]
        by = [-sum(wb[b] * ((y >> b) & 1) for b in range(4)) + sh for y in range(n_pts)]
        _, _, m_ap = build_median_tree(ax, by, u16, 3)
        h_ex.append([[1 if ax[x] + by[y] >= 0 else 0 for y in range(n_pts)] for x in range(n_pts)])
        h_ap.append(m_ap)
    l1d, mhits, mse, zhs = F(0), 0, F(0), []
    delta = F(1, 5)
    for x in range(n_pts):
        for y in range(n_pts):
            sx = w0 + sum(wts[i] * h_ex[i][x][y] for i in range(5))
            sa = w0 + sum(wts[i] * h_ap[i][x][y] for i in range(5))
            df = abs(sa - sx)
            l1d += df
            if df * 2 >= delta:
                mhits += 1
            zh = sa / 2
            zhs.append(abs(zh))
            mse += (poly_eval(p3, zh) - sgn(sx)) ** 2
    l1d /= 256
    mpr = F(mhits, 256)
    mse /= 256
    ratio = (512 ** 8) // (16 * (9 ** 16))
    record(log, "thm12 overlapping thr thr markov and floor",
           (max(zhs), l1d, mpr, mse, ratio, mat_rank(h_ex[0]), mat_rank(h_ap[0])),
           (F(3, 10), F(173, 5120), F(21, 128), F(324568361370666153, 513802240000000000), 159279, 16, 7))
    return (scnt, int(l1_t5), ratio)


def loop2_correlated_nonxor_shells(log):
    sp = tuple(1 - F((q - 1) * F(1, 4), 1 + (q - 2) * F(1, 2)) for q in range(1, 5))
    sn = tuple(1 - F((q - 1) * F(1, 16), 1 + (q - 2) * F(-1, 4)) for q in range(1, 5))
    dp, dn = (F(1, 2) ** 3) * (1 + F(3, 2)), (F(5, 4) ** 3) * (1 - F(3, 4))
    pp, pn = F(1), F(1)
    for vp, vn in zip(sp, sn, strict=True):
        pp *= vp
        pn *= vn
    check("detp", pp, dp)
    check("detn", pn, dn)

    f2s = tuple(F(sum(1 for xi in range(4) if abs(z0 + xi - 5) <= 1), 4) for z0 in range(8))
    mf2 = max(f2s)
    pr2 = tuple(sum(p ** ell for p in f2s) / 8 for ell in range(5))
    for ell, pr in enumerate(pr2):
        check("andd", pr <= mf2 ** ell, True)
    # P0.1 threshold-atom separation: independent fair bits with M=(1,1/9,1/72) give Pr[A_2]=1/4
    atom_a2 = F(sum(1 for b1, b2 in product((0, 1), repeat=2) if abs(F(b1) + F(b2, 9)) <= F(1, 72)), 4)
    record(log, "thm21 schur two sided shell collapse",
           (sp, sn, dp, dn, mf2, pr2[1:], atom_a2),
           ((F(1), F(3, 4), F(2, 3), F(5, 8)), (F(1), F(15, 16), F(5, 6), F(5, 8)),
            F(5, 16), F(125, 256), F(3, 4), (F(3, 8), F(7, 32), F(9, 64), F(49, 512)), F(1, 4)))

    vz = F(sum((2 * z - 7) ** 2 for z in range(8)), 32)
    vx = F(sum((2 * xi - 3) ** 2 for xi in range(4)), 16)
    cr = vz / (vz + vx)
    wt, wl = (27, 9, 3), (13, 4, 1)
    hl3, el3, nok, band_ok = 0, 0, 0, 0
    for z0 in range(8):
        for xis in product(range(4), repeat=3):
            hs = tuple(1 if z0 + xi >= 6 else 0 for xi in xis)
            spf = [-1 + sum(wt[j] * (1 - hs[j]) for j in range(q)) for q in range(1, 4)]
            ina = [abs(spf[q]) <= wl[q] for q in range(3)]
            check("sh", ina, [all(hs[:q + 1]) for q in range(3)])
            nok += 1
            if ina[2]:
                hl3 += 1
                for gb in (-1, 1):
                    check("b2", abs(spf[2] + gb) <= 2, True)
                    band_ok += 1
            if (1 if ina[2] else 0) != (1 if z0 >= 6 else 0):
                el3 += 1
    # P1.1 exact L=2 counterexample: |S_lock| <= 13/9 has mass 7/32 < 1/4 (vs |S_lock| <= 2 on A_2)
    l2_bad = F(
        sum(
            1
            for z0 in range(8)
            for x1, x2 in product(range(4), repeat=2)
            for gb in (-1, 1)
            if abs(-1 + 9 * (0 if z0 + x1 >= 6 else 1) + 3 * (0 if z0 + x2 >= 6 else 1) + gb) * 9 <= 13
        ),
        256,
    )
    mu1 = F(sum(sum(1 for xi in range(4) if z0 + xi >= 6) for z0 in range(8)), 32)
    pa3 = F(hl3, 512)
    pa8 = (2 + F(3, 4) ** 8 + F(2, 4) ** 8 + F(1, 4) ** 8) / 8
    ez3 = F(el3, 512)
    rhc = 1 - F(3, 4) ** 6
    xs0, ys0 = (0, 1, 4, 5), (0, 2)
    check("z0u", sorted(x0 + y0 for x0 in xs0 for y0 in ys0), list(range(8)))
    rkh = mat_rank([[1 if x0 + y0 >= 6 else 0 for y0 in ys0] for x0 in xs0])
    record(log, "thm21 aligned cap lock and zyskind collapse",
           (cr, mu1, nok, band_ok, pa3, pa8, ez3, l2_bad, rhc, rkh),
           (F(21, 26), F(7, 16), 512, 328, F(41, 128), F(68945, 262144), F(9, 128), F(7, 32), F(3367, 4096), 1))
    return (int(dp.denominator), nok, rkh)


def loop3_corefree_hypergraph_entropy(log):
    lines6 = ((0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7), (2, 5, 8))
    lm6 = [sum(1 << i for i in ln) for ln in lines6]
    check("exor", eval_xor(lm6[:5], 1), lm6[0])
    rk6 = gf2_rank(lm6)
    nu6 = len(lines6) - rk6
    sf = fwht([sgn(sum(z[i] * z[j] * z[k] for i, j, k in lines6)) for z in signs_cube(9)])
    sft = fwht([sgn(sum(u)) for u in signs_cube(6)])
    cok, seen = 0, set()
    for um in range(32):
        sm = eval_xor(lm6, um)
        check("cinj", sm in seen, False)
        seen.add(sm)
        sfw = sum(1 << (8 - i) for i in range(9) if (sm >> i) & 1)
        ufw = sum(1 << (5 - t) for t in range(6) if (um >> t) & 1)
        fh, fa, fb = sf[sfw], sft[ufw], sft[ufw ^ 63]
        check("cid", fh, fa + fb)
        check("ccs", fh * fh <= 2 * (fa * fa + fb * fb), True)
        cok += 1
    k5 = tuple(combinations(range(5), 3))
    rkk = gf2_rank([sum(1 << i for i in e) for e in k5])
    nuk = len(k5) - rkk
    core = set(range(5))
    for e in k5:
        core &= set(e)
    nsq = F(len(k5) ** 2) * (F(4, 3) ** 3)
    record(log, "thm31 dense and finite nullity grid",
           (rk6, nu6, cok, rkk, nuk, len(core), nsq), (5, 1, 32, 5, 5, 0, F(6400, 27)))

    _, _, p3 = cheb_sign_poly(3)
    sok, eu_sum = 0, F(0)
    for u in (F(-3), F(-2), F(-5, 4), F(-1), F(-1, 2), F(-1, 4), F(0), F(1, 4), F(1, 2), F(1), F(5, 4), F(2), F(3)):
        pv = poly_eval(p3, u)
        eu = (1 - pv * pv) + 4 * (u ** 6) * (1 + pv * pv)
        check("smaj", eu >= (pv - sgn(u)) ** 2, True)
        eu_sum += eu
        sok += 1
    pts4 = signs_cube(4)
    kok, df = 0, 1
    for m in range(1, 5):
        df *= 2 * m - 1
        check("kh", F(sum((sum(z)) ** (2 * m) for z in pts4), 16) <= df * (4 ** m), True)
        kok += 1

    h7 = [1 << i for i in range(6)] + [63]
    rk7 = gf2_rank(h7)
    nu7 = len(h7) - rk7
    sys7 = min(cm.bit_count() for cm in range(1, 128) if eval_xor(h7, cm) == 0)
    pts6, pts7 = signs_cube(6), signs_cube(7)

    def q3(tup):
        x = F(sum(tup), 7)
        return F(3, 2) * x - F(1, 2) * (x ** 3)

    vf7, eqs, mses = [], F(0), F(0)
    for y in pts6:
        pa = 1
        for b in y:
            pa *= b
        phi = y + (pa,)
        fv, qv = sgn(sum(phi)), q3(phi)
        vf7.append(fv)
        eqs += qv * qv
        mses += (fv - qv) ** 2
    eqs /= 64
    mses /= 64
    check("6w", eqs, sum(q3(u) ** 2 for u in pts7) / 128)
    sf7 = fwht(vf7)
    sft7 = fwht([sgn(sum(u)) for u in pts7])
    img3, pdiff = set(), F(0)
    for um in range(128):
        if um.bit_count() <= 3:
            sm = eval_xor(h7, um)
            img3.add(sm)
            sfw = sum(1 << (5 - i) for i in range(6) if (sm >> i) & 1)
            ufw = sum(1 << (6 - t) for t in range(7) if (um >> t) & 1)
            pdiff += (sf7[sfw] - sft7[ufw]) ** 2
    check("o64", len(img3), 64)
    record(log, "thm31 chebyshev l2 sandwich and high systole",
           (sok, kok, rk7, nu7, sys7, eqs, mses, pdiff, eu_sum),
           (13, 4, 6, 1, 7, F(4141, 16807), F(52679, 134456), F(23, 128), F(841165701847439, 7340032)))

    k222 = [(a, 2 + b, 4 + c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
    km2 = [sum(1 << i for i in e) for e in k222]
    rk2 = gf2_rank(km2)
    nu2 = len(k222) - rk2
    sy2 = min(cm.bit_count() for cm in range(1, 256) if eval_xor(km2, cm) == 0)
    m4k = F(sum((sum(y[a] * y[b] * y[c] for a, b, c in k222)) ** 4 for y in pts6), 64)
    m4r = F(sum((sum(u)) ** 4 for u in signs_cube(8)), 256)
    ld = F(sum(1 for e in k222 if 0 in e), 4)
    ad = F(len(k222), comb(6, 3))
    sm4 = fwht([sgn(2 * sum(z) - 1) for z in pts4])
    im4 = sum(i.bit_count() * (c * c) for i, c in enumerate(sm4))
    ov4 = sum(1 for e1, e2 in combinations(k5, 2) if len(set(e1) | set(e2)) == 4)
    ov5 = sum(1 for e1, e2 in combinations(k5, 2) if len(set(e1) | set(e2)) == 5)
    check("osum", ov4 + ov5, comb(10, 2))
    record(log, "prop32 basuhopkins split and 186 influence wall",
           (rk2, nu2, sy2, m4k, m4r, ld, ad, im4, ov4, ov5),
           (4, 4, 4, F(512), F(176), F(1), F(2, 5), F(3, 2), 30, 15))
    return (nuk, sys7, int(m4k))


def audit():
    log = {}
    s1 = loop1_mediantree_gamma2_port(log)
    s2 = loop2_correlated_nonxor_shells(log)
    s3 = loop3_corefree_hypergraph_entropy(log)
    return log, (s1, s2, s3)


def mutations(good):
    bad = {
        "thm11 doubly disjoint rademacher and svd": (4, 256, F(5, 32), F(3, 16), F(1), F(9, 512), 2),
        "thm11 nuclear tail sharpness and chebyshev l1": (F(9, 16), F(3, 8), F(21, 5), F(463, 63), F(7), F(41), F(101, 21), F(20383, 463), F(922, 21), 20, F(2)),
        "thm12 overlapping thr thr markov and floor": (F(3, 10), F(173, 5120), F(21, 128), F(0), 159279, 16, 7),
        "thm21 schur two sided shell collapse": ((F(1), F(3, 4), F(2, 3), F(5, 8)), (F(1), F(15, 16), F(5, 6), F(5, 8)), F(5, 16), F(125, 256), F(1), (F(3, 8), F(7, 32), F(9, 64), F(49, 512)), F(1, 4)),
        "thm21 aligned cap lock and zyskind collapse": (F(21, 26), F(7, 16), 512, 328, F(1, 4), F(68945, 262144), F(9, 128), F(7, 32), F(3367, 4096), 1),
        "thm31 dense and finite nullity grid": (5, 0, 32, 5, 5, 0, F(6400, 27)),
        "thm31 chebyshev l2 sandwich and high systole": (13, 4, 6, 1, 4, F(4141, 16807), F(52679, 134456), F(23, 128), F(841165701847439, 7340032)),
        "prop32 basuhopkins split and 186 influence wall": (4, 4, 4, F(176), F(176), F(1), F(2, 5), F(3, 2), 30, 15),
    }
    check("cov", tuple(bad), tuple(good))
    for k, bv in bad.items():
        check("dist " + k, bv != good[k], True)
    return {k: (k, {**good, k: bv}) for k, bv in bad.items()}


def data_checks():
    log, _ = audit()
    obs = {
        k: (lambda item, key=k, ref=val: isinstance(item, dict) and (key in item) and (type(item[key]) is type(ref)) and (item[key] == ref))
        for k, val in log.items()
    }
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
    labels = ("loop1_mediantree_gamma2_port", "loop2_correlated_nonxor_shells", "loop3_corefree_hypergraph_entropy")
    for name, vals in zip(labels, stats, strict=True):
        print(name, *vals)
    print("targeted_obligations_verified", negative_controls())
