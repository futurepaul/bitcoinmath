"""Seam 74W exact rational probe: bilateral skew-squared MPO margin (PORT), ellipsoidal/Peres-Sperner shells, fractional Shearer vs Paley."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb


def sgn(x): return 1 if x >= 0 else -1
def check(t, g, e):
    if g != e: raise RuntimeError(f"{t}: got {g!r}, expected {e!r}")
def same(a, b):
    if (type(a), a) != (type(b), b): raise RuntimeError(f"same: {a!r} vs {b!r}")
    return True
def record(log, t, g, e):
    same(g, e); check("dup " + t, t in log, False); log[t] = g
def le_chk(t, a, b):
    d = b - a; check(t, abs(d), d)
def lt_chk(t, a, b):
    d = b - a; check((t, 0), d == 0, False); check(t, abs(d), d)


def gf2_rank(ms):
    b = []
    for m in ms:
        for v in b: m = min(m, m ^ v)
        if m: b.append(m); b.sort(reverse=True)
    return len(b)


def frac_det(mat):
    n, a, det = len(mat), [[F(v) for v in r] for r in mat], F(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if a[i][c] != 0), None)
        if piv is None: return F(0)
        if piv != c: a[c], a[piv] = a[piv], a[c]; det = -det
        pv = a[c][c]; det *= pv
        for i in range(c + 1, n):
            if a[i][c] != 0:
                fac = a[i][c] / pv
                for j in range(c + 1, n): a[i][j] -= fac * a[c][j]
    return det


def mm2(a, b):
    n = len(a)
    return tuple(tuple(sum(a[i][k] * b[k][j] for k in range(n)) & 1 for j in range(n)) for i in range(n))
def mt(a): return tuple(tuple(a[j][i] for j in range(len(a))) for i in range(len(a)))
def psi3(m):
    c01, c02, c12 = m & 1, (m >> 1) & 1, (m >> 2) & 1
    return ((0, c01, c02), (c01, 0, c12), (c02, c12, 0))
def mask3(m): return m[0][1] + 2 * m[0][2] + 4 * m[1][2]


def med_tree_1d(al, be, mu_x, dep):
    cur, acc = [(tuple(range(len(al))), None, None)], [[0] * len(be) for _ in range(len(al))]
    for _ in range(dep):
        nxt = []
        for idxs, lo, hi in cur:
            wx, vals = sum(mu_x[i] for i in idxs), sorted({al[i] for i in idxs})
            mv = next(v for v in vals if 2 * sum(mu_x[i] for i in idxs if al[i] <= v) >= wx)
            ax = [i for i in idxs if al[i] >= mv]
            by = [j for j, bv in enumerate(be) if -bv <= mv and (hi is None or -bv < hi) and (lo is None or -bv > lo)]
            for i in ax:
                for j in by: check("disj", acc[i][j], 0); acc[i][j] = 1
            li, ri = tuple(i for i in idxs if al[i] < mv), tuple(i for i in idxs if al[i] > mv)
            if li: nxt.append((li, lo, mv))
            if ri: nxt.append((ri, mv, hi))
        cur = nxt
    return acc


def max_comp(verts, adj_fn):
    s, seen, mx = set(verts), set(), 0
    for v in sorted(s):
        if v not in seen:
            cp, stk = {v}, [v]
            for idx in range(len(s)):
                if idx >= len(stk): break
                for nb in sorted(adj_fn(stk[idx])):
                    if (nb in s) and (nb not in cp): cp.add(nb); stk.append(nb)
            seen |= cp; mx = max(mx, len(cp))
    return mx


def loop1(log):
    i2, s2 = ((1, 0), (0, 1)), ((0, 1), (1, 0))
    orbsq = (((1, 0), (0, 0)), ((0, 1), (0, 0)), ((0, 0), (1, 0)), ((0, 0), (0, 1)))
    xs_sq = tuple((L, u) for L in (i2, s2) for u in product((0, 1), repeat=2))
    ys_sq = tuple((s2 if v[0] else i2, v) for v in product((0, 1), repeat=2))
    off_sq, tr_sq, tr2_sq = 0, [], []
    def tr2(g, n): return sum(g[i][j] * g[j][i] for i in range(n) for j in range(n))
    for ai, al in enumerate(orbsq):
        blk = [[0] * 4 for _ in range(8)]
        for bi, be in enumerate(orbsq):
            for xi, (L, u) in enumerate(xs_sq):
                for yi, (R, v) in enumerate(ys_sq):
                    chi, psi = mm2(mt(L), al), mm2(be, R)
                    if mm2(mm2(mt(L), chi), R) == psi:
                        ph = sum(chi[r][c] * u[r] * v[c] for r in range(2) for c in range(2)) & 1
                        if ai != bi: off_sq += 1
                        else: blk[xi][yi] = -1 if ph else 1
        gsq = [[sum(blk[i][k] * blk[j][k] for k in range(4)) for j in range(8)] for i in range(8)]
        tr_sq.append(F(sum(gsq[i][i] for i in range(8)), 32)); tr2_sq.append(F(tr2(gsq, 8), 1024))
    check("sq_tr", tr_sq, [F(1)] * 4); check("sq_tr2", tr2_sq, [F(1, 2)] * 4)

    c3 = (((1, 0, 0), (0, 1, 0), (0, 0, 1)), ((0, 1, 0), (0, 0, 1), (1, 0, 0)), ((0, 0, 1), (1, 0, 0), (0, 1, 0)))
    pts3 = tuple(product((0, 1), repeat=3))
    bij_err = 0
    for L in c3:
        for m in range(1, 8):
            pm, pm_l = psi3(m), mm2(mm2(mt(L), psi3(m)), L)
            for u in pts3:
                lu = tuple(sum(L[r][c] * u[c] for c in range(3)) & 1 for r in range(3))
                for v in pts3:
                    lv = tuple(sum(L[r][c] * v[c] for c in range(3)) & 1 for r in range(3))
                    if (sum(lu[r] * pm[r][c] * lv[c] for r in range(3) for c in range(3)) & 1) != (sum(u[r] * pm_l[r][c] * v[c] for r in range(3) for c in range(3)) & 1):
                        bij_err += 1
    orbs3, seen = [], set()
    for m in range(1, 8):
        if m not in seen:
            o = {mask3(mm2(mm2(mt(L), psi3(m)), L)) for L in c3}
            orbs3.append(len(o)); seen |= o

    p1 = psi3(1)
    g1 = [[sum(F(1, 64) * (-1 if (sum(u[r] * p1[r][c] * (v[c] ^ vp[c]) for r in range(3) for c in range(3)) & 1) else 1) for u in pts3) for vp in pts3] for v in pts3]
    tr_a1, tr2_a1 = sum(g1[i][i] for i in range(8)), tr2(g1, 8)
    mu_q = tuple((F(1, 4) ** sum(u)) * (F(3, 4) ** (3 - sum(u))) for u in pts3)
    fp_b1 = {}
    for iu, u in enumerate(pts3):
        im = tuple(sum(p1[r][c] * u[c] for c in range(3)) & 1 for r in range(3))
        fp_b1[im] = fp_b1.get(im, F(0)) + mu_q[iu]
    bq = [[sum(mu_q[iu] * (-1 if (sum(pts3[iu][r] * p1[r][c] * (pts3[iv][c] ^ pts3[ivp][c]) for r in range(3) for c in range(3)) & 1) else 1) for iu in range(8)) for ivp in range(8)] for iv in range(8)]
    cm = [[(F(25, 36) / mu_q[i] if i == j else F(0)) - bq[i][j] for j in range(8)] for i in range(8)]
    mc = tuple(frac_det([[cm[i][j] for j in range(k)] for i in range(k)]) for k in range(1, 9))
    for k, dv in enumerate(mc, 1): lt_chk(("db_pd", k), F(0), dv)
    pts4, p4s = tuple(product((0, 1), repeat=4)), ((0, 1, 0, 0), (1, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 0))
    fp4_u, fp4_b = {}, {}
    for u in pts4:
        im = tuple(sum(p4s[r][c] * u[c] for c in range(4)) & 1 for r in range(4))
        fp4_u[im] = fp4_u.get(im, F(0)) + F(1, 16)
        fp4_b[im] = fp4_b.get(im, F(0)) + (F(1, 4) ** sum(u)) * (F(3, 4) ** (4 - sum(u)))
    record(log, "thm11_bilat_alt_contract",
           (off_sq, tr_sq[0], tr2_sq[0], bij_err, tuple(orbs3), tr_a1, tr2_a1, max(fp_b1.values()),
            mc[0], mc[-1], max(fp4_u.values()), max(fp4_b.values())),
           (0, F(1), F(1, 2), 0, (3, 3, 1), F(1), F(1, 4), F(9, 16),
            F(157, 243), F(2503483417600000000, 22876792454961), F(1, 16), F(81, 256)))

    def wedge(u, v): return (u[0] * v[1] ^ u[1] * v[0]) + 2 * (u[0] * v[2] ^ u[2] * v[0]) + 4 * (u[1] * v[2] ^ u[2] * v[1])
    gv_vals = tuple(tuple(sorted({F(sum(-1 if (a & chi).bit_count() & 1 else 1 for chi in vs if chi), len(vs) - 1) for a in range(8)})) for vs in ((0, 1), (0, 1, 2, 3), tuple(range(8))))
    l_dual = tuple(mask3(mm2(mm2(mt(L), p1), L)) for L in c3)
    p_list = tuple(psi3(m) for m in l_dual)
    def ker_i(pm, v): return 1 if all((sum(pm[r][c] * v[c] for c in range(3)) & 1) == 0 for r in range(3)) else 0
    wts_l, eigs2 = (F(1, 4), F(1, 2), F(1, 4)), []
    for w1 in pts3:
        for w2 in pts3:
            ev = F(0)
            for d1 in pts3:
                if not ker_i(p1, d1): continue
                s1 = -1 if (sum(w1[i] * d1[i] for i in range(3)) & 1) else 1
                for d2 in pts3:
                    c2 = sum(wts_l[li] * ker_i(p_list[li], d2) for li in range(3))
                    if c2 != 0: ev += F(1, 64) * s1 * (-1 if (sum(w2[i] * d2[i] for i in range(3)) & 1) else 1) * c2
            eigs2.append(ev)
    ec2 = Counter(eigs2); check("e2_frob", sum(eigs2), F(1))
    mx2, rk2 = max(eigs2), sum(1 for e in eigs2 if e > 0)
    se2 = sorted(eigs2, reverse=True)
    r2_q = next(r for r in range(1, 65) if sum(se2[:r]) >= F(3, 4))
    f0_1, gv_1, eh_1 = F(0), F(0), F(0)
    for iu, u in enumerate(pts3):
        for iv, v in enumerate(pts3):
            w = wedge(u, v); gval = F(1) if w == 0 else F(-1, 7)
            f0_1 += F(1, 64) if w == 0 else F(0); gv_1 += F(1, 64) * gval
            if iu + iv >= 7: eh_1 += F(1, 64) * gval
    le_chk("m1_du", abs(eh_1), F(3, 2)); le_chk("m2_op", mx2, F(3, 16))
    record(log, "thm11_margin_and_noninv",
           (gv_vals, rk2, mx2, ec2[F(3, 64)], r2_q, f0_1, gv_1, eh_1, l_dual),
           (((F(-1), F(1)), (F(-1, 3), F(1)), (F(-1, 7), F(1))), 28, F(1, 16), 8, 16, F(11, 32), F(1, 4), F(3, 112), (1, 4, 2)))

    rsums, csums = [F(0)] * 16, [F(0)] * 16
    for s0 in (0, 1):
        for iu, u in enumerate(pts3):
            for t0 in (0, 1):
                for iv, v in enumerate(pts3):
                    val = F((1 - 2 * s0) * (1 - 2 * t0) * (-1 if (wedge(u, v) & 1) else 1), 16)
                    rsums[(s0 << 3) | iu] += val; csums[(t0 << 3) | iv] += val
    check("orth_r", rsums, [F(0)] * 16); check("orth_c", csums, [F(0)] * 16)
    maj5_c = tuple(F(comb(2, s), comb(4, 2 * s)) * F(comb(4, 2), 16) for s in range(3))
    maj5_w = tuple(comb(5, 2 * s + 1) * (maj5_c[s] ** 2) for s in range(3))
    check("m5_sum", sum(maj5_w), F(1))
    m_vals = tuple((maj5_c[s] ** 2) * (F(3, 16) ** (2 * s + 1)) for s in range(3))
    lt_chk("m5_end", m_vals[2], m_vals[1])
    rk_fl = (maj5_w[1] + maj5_w[2] - F(1, 8)) / m_vals[1]
    record(log, "thm11_maj_alt_orthog",
           (sum(abs(x) for x in rsums), sum(abs(x) for x in csums), maj5_w, m_vals[1], m_vals[2], rk_fl),
           (F(0), F(0), (F(45, 64), F(10, 64), F(9, 64)), F(27, 262144), F(2187, 67108864), F(45056, 27)))
    return (off_sq, rk2, int(rk_fl.numerator))


def loop2(log):
    pts4 = tuple(product((-1, 1), repeat=4))
    xs0 = tuple((r, u) for r in (1, 5) for u in pts4)
    ys0 = tuple((r, v) for r in (1, 5) for v in pts4)
    mt_h = med_tree_1d([-4 * r * r for r, _ in xs0], [100 - 4 * r * r for r, _ in ys0], (F(1, 32),) * 32, 2)
    def pu(z): return F(0) if z >= 1 else (F(1, 4) if z + 3 >= 1 else F(1))
    fp_h, bad_h, bcross, pr_h, pt, pt_out, l_in, l_out = 0, F(0), F(0), F(0), F(0), F(0), F(0), F(0)
    rm1, rm2, gm1, gm2, w0 = F(0), F(0), F(0), F(0), F(1, 1024)
    for ix, (rx, u) in enumerate(xs0):
        for iy, (ry, v) in enumerate(ys0):
            n2s, dot = 4 * (rx * rx + ry * ry), sum(u[i] * v[i] for i in range(4))
            z2, in_h, mh = n2s + 2 * rx * ry * dot, n2s <= 100, mt_h[ix][iy]
            if (not in_h) and mh != 0: fp_h += 1
            if in_h and mh == 0: bad_h += w0
            if abs(2 * rx * ry * dot) > F(1, 2) * n2s: bcross += w0
            if in_h: pr_h += w0
            ps = [pu(s * (rx * u[i] + ry * v[i])) for i in range(4) for s in (1, -1)]
            lam = sum(ps)
            if in_h: l_in = max(l_in, lam)
            else: l_out += w0 * lam
            dp = [F(1)]
            for p in ps:
                ndp = [F(0)] * (len(dp) + 1)
                for m, val in enumerate(dp): ndp[m] += val * (1 - p); ndp[m + 1] += val * p
                dp = ndp
            pt += w0 * dp[0]
            if z2 > 50: pt_out += w0 * dp[0]
            e1 = sum(dp[m] * (comb(m - 1, 1) ** 2) for m in range(2, len(dp)))
            e2 = sum(dp[m] * (comb(m - 1, 2) ** 2) for m in range(3, len(dp)))
            rm1 += w0 * e1; rm2 += w0 * e2
            gm1 += w0 * (e1 if mh else dp[0]); gm2 += w0 * (e2 if mh else dp[0])
    lt_chk("ell_impr", gm2 * 30, rm2)
    record(log, "thm21_ellipsoid_gate",
           (fp_h, bad_h, bcross, pr_h, pt, pt_out, l_in, l_out / (1 - pr_h), rm1, rm2, gm1, gm2),
           (0, F(0), F(1, 16), F(1, 4), F(100521, 2097152), F(0), F(2), F(11, 3),
            F(12711767, 2097152), F(12292695, 2097152), F(82463, 262144), F(49791, 262144)))

    ghat = {}
    for sm in range(16):
        c = F(0)
        for z in pts4:
            chi = 1
            for i in range(4):
                if (sm >> i) & 1: chi *= z[i]
            c += F(1, 16) * sgn(4 * z[0] + 2 * z[1] + z[2] + z[3] - 1) * chi
        ghat[sm] = c
    wdeg = tuple(sum(v * v for sm, v in ghat.items() if sm.bit_count() == d) for d in range(5))
    check("g_parseval", sum(wdeg), F(1))
    ns_vals, sp_vals, sp_sq = [], [], []
    for k in (2, 3, 4):
        ns = F(1, 2) * sum(v * v * (1 - (F(k - 2, k) ** sm.bit_count())) for sm, v in ghat.items())
        sp = F(1, k) * sum(F(comb(j, j // 2), 2 ** j) for j in range(k))
        sq = sp * sp * k
        le_chk(("ps_ns", k), ns, sp); le_chk(("ps_sq", k), sq, F(4)); lt_chk(("ps_tl", k), (sum(wdeg[k:]) ** 2) * k, F(196, 9))
        ns_vals.append(ns); sp_vals.append(sp); sp_sq.append(sq)

    h_rows = (0b11100, 0b01110, 0b00111); check("h_rk", gf2_rank(h_rows), 3)
    a_syn = [[F(sgn(sum(-1 if ((x ^ y) & r).bit_count() & 1 else 1 for r in h_rows)), 32) for y in range(32)] for x in range(32)]
    g_syn = [[sum(a_syn[k][i] * a_syn[k][j] for k in range(32)) for j in range(32)] for i in range(32)]
    t1_syn = sum(g_syn[i][i] for i in range(32)); t2_syn = sum(g_syn[i][j] * g_syn[j][i] for i in range(32) for j in range(32))
    g2_syn = [[sum(g_syn[i][k] * g_syn[k][j] for k in range(32)) for j in range(32)] for i in range(32)]
    t3_syn = sum(g2_syn[i][j] * g_syn[j][i] for i in range(32) for j in range(32))
    mse_ind5, mse_dep5 = F(19, 64), (F(15, 8) - 1) ** 2; lt_chk("dep_jump", mse_ind5, mse_dep5)
    record(log, "thm21_peres_syndrome",
           (ghat[0], wdeg, tuple(ns_vals), tuple(sp_vals), tuple(sp_sq), t1_syn, t2_syn, t3_syn, mse_ind5, mse_dep5),
           (F(-1, 8), (F(1, 64), F(13, 16), F(3, 32), F(1, 16), F(1, 64)),
            (F(63, 128), F(227, 648), F(559, 2048)), (F(3, 4), F(2, 3), F(19, 32)),
            (F(9, 8), F(4, 3), F(361, 256)), F(1), F(1, 4), F(1, 16), F(19, 64), F(49, 64)))
    return (fp_h, int(gm2.numerator), int(mse_dep5.numerator))


def loop3(log):
    check("l2_32", F(3, 2) ** 5 < 8, True); check("e_lb", F(27, 10) ** 5 > F(2) ** 7, True)
    empty_ub, inf_lb = 3 * F(1, 2) * F(3, 5), F(7, 5) * F(3, 4)
    lt_chk("emp_bd", empty_ub, inf_lb)

    v_kn = tuple(combinations(range(6), 2))
    adj_kn = tuple(tuple(j for j in range(15) if not (set(v_kn[i]) & set(v_kn[j]))) for i in range(15))
    check("kn_reg", {len(nb) for nb in adj_kn}, {6})

    def can_col(nc):
        col = [None] * 15
        def bt(u):
            if u == 15: return True
            used = {col[w] for w in adj_kn[u] if col[w] is not None}
            for c in range(nc if u else 1):
                if c not in used:
                    col[u] = c
                    if bt(u + 1): return True
            col[u] = None
            return False
        ok = bt(0)
        if ok: check("kn_pr", (None in col) or any(col[i] == col[j] for i in range(15) for j in adj_kn[i]), False)
        return ok

    col3_ok, col4_ok = can_col(3), can_col(4)
    stars = tuple(tuple(i for i, s in enumerate(v_kn) if x in s) for x in range(6))
    st_edges = sum(1 for st in stars for i in st for j in st if j in adj_kn[i])
    cov_min = min(sum(F(1, 2) for st in stars if v in st) for v in range(15))
    record(log, "thm31_shearer_empty_and_kneser",
           (empty_ub, inf_lb, len(v_kn), 6, 37, col3_ok, col4_ok, st_edges, cov_min, sum(F(1, 2) for _ in stars)),
           (F(9, 10), F(21, 20), 15, 6, 37, False, True, 0, F(1), F(3)))

    bags = [frozenset(range(18 * r, 18 * r + 6)) for r in range(2)]
    bags.extend(frozenset((18 * r + s, 18 * r + 6 + 2 * s, 18 * r + 7 + 2 * s, 18 * r + 6 + 2 * ((s + 1) % 6)))
                for r in range(2) for s in range(6))
    nbags = len(bags)
    dbag_h = max(sum(1 for j in range(nbags) if j != i and (bags[i] & bags[j])) for i in range(nbags))
    hop2_all = sum(1 for a, b in combinations(range(nbags), 2)
                   if (bags[a] & bags[b]) or any((bags[a] & bags[w]) and (bags[w] & bags[b]) for w in range(nbags)))
    u_hub, t_all = frozenset().union(*(bags[r] for r in range(2))), frozenset().union(*bags)
    u_ls = tuple(frozenset().union(*(bags[2 + 6 * r + s] - u_hub for r in range(2) for s in (c, c + 3))) for c in range(3))
    check("cov_h", u_hub | u_ls[0] | u_ls[1] | u_ls[2], t_all)

    def bag_comp(u_set):
        adj = {v: set() for v in u_set}
        for bg in bags:
            hit = bg & u_set
            for a in hit: adj[a] |= hit
        return max_comp(u_set, lambda x: adj[x])

    mc_hub, mc_ls = bag_comp(u_hub), tuple(bag_comp(ul) for ul in u_ls)
    hub_br = sum(1 for r in range(2) for ul in u_ls if bags[r] & ul)
    record(log, "thm31_hub_stratified", (nbags, len(t_all), dbag_h, hop2_all, hub_br, mc_hub, mc_ls),
           (14, 36, 6, 42, 0, 6, (3, 3, 3)))

    q = 13; qr = {(x * x) % q for x in range(1, q)}
    adj13 = [[1 if (i != j and ((j - i) % q) in qr) else 0 for j in range(q)] for i in range(q)]
    id_err = sum(1 for i in range(q) for j in range(q)
                 if 4 * sum(adj13[i][k] * adj13[k][j] for k in range(q)) + 4 * adj13[i][j] - (q - 1 if i == j else 0) != q - 1)
    e13 = tuple((i, j) for i in range(q) for j in range(i + 1, q) if adj13[i][j])
    tris13 = sum(1 for i, j, k in combinations(range(q), 3) if adj13[i][j] and adj13[j][k] and adj13[i][k])
    rk13 = gf2_rank([(1 << i) | (1 << j) for i, j in e13]); nu13 = len(e13) - rk13
    nb13 = tuple(tuple(j for j in range(q) if adj13[i][j]) for i in range(q))
    mx_u, eml_sl = [], []
    for b in (1, 2, 3):
        best = 0
        for sz in range(1, q + 1):
            if any(max_comp(sub, lambda x: nb13[x]) <= b for sub in combinations(range(q), sz)): best = sz
            else: break
        lc, rc = best - (2 * b - 1), q - best; sl = rc * rc - lc * lc * q
        le_chk(("eml", b), 0, sl); mx_u.append(best); eml_sl.append(sl)
    record(log, "thm32_paley_blowup",
           (id_err, len(e13), tris13, rk13, nu13, tuple(mx_u), tuple(eml_sl), tuple(F(q, u) for u in mx_u), q * 4, 8),
           (0, 39, 26, 12, 27, (3, 4, 5), (48, 68, 64), (F(13, 3), F(13, 4), F(13, 5)), 52, 8))
    return (len(v_kn), dbag_h, nu13)


def audit():
    log = {}
    return log, (loop1(log), loop2(log), loop3(log))


def mutations(good):
    def swap(k, i, v): t = list(good[k]); t[i] = v; return tuple(t)
    bad = {k: swap(k, i, v) for k, i, v in (
        ("thm11_bilat_alt_contract", 7, F(3, 4)), ("thm11_margin_and_noninv", 1, 16),
        ("thm11_maj_alt_orthog", 5, F(1000, 1)), ("thm21_ellipsoid_gate", 11, F(12292695, 2097152)),
        ("thm21_peres_syndrome", 9, F(19, 64)), ("thm31_shearer_empty_and_kneser", 5, True),
        ("thm31_hub_stratified", 4, 1), ("thm32_paley_blowup", 5, (4, 4, 5)))}
    same(tuple(bad), tuple(good))
    for k, bv in bad.items(): check("dist " + k, bv != good[k], True)
    return {k: (k, {**good, k: bv}) for k, bv in bad.items()}


def data_checks():
    log, _ = audit()
    obs = {k: (lambda item, key=k, ref=val: isinstance(item, dict) and (key in item) and (type(item[key]) is type(ref)) and (item[key] == ref)) for k, val in log.items()}
    return log, obs, mutations(log)
def negative_controls():
    good, obs, edits = data_checks(); same([k for k, p in obs.items() if not p(good)], []); caught = []
    for _, (want, damaged) in edits.items():
        failed = [k for k, p in obs.items() if not p(damaged)]; same(failed, [want]); caught.extend(failed)
    same(caught, list(good)); return len(caught)


if __name__ == "__main__":
    facts, stats = audit()
    for nm, vs in zip(("loop1_bilat_mpo_margin_port", "loop2_ellipsoid_and_peres_shells",
                       "loop3_fractional_shearer_vs_paley"), stats, strict=True):
        print(nm, *vs)
    print("targeted_obligations_verified", negative_controls())
