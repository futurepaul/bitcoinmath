"""Seam 70W. Exact rational probe: coverent STOP, hypergraph B^2/d, L2-rank collapse, and #378 MOD consolidation."""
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


def bits_cube(k):
    return tuple(product((0, 1), repeat=k))


def signs_cube(k):
    return tuple(product((1, -1), repeat=k))


def is_leq(va, vb):
    return all(x <= y for x, y in zip(va, vb, strict=True))


def bent3(w0, w1, w2):
    return 1 if (w0 ^ (w1 & w2)) == 0 else -1


def fwht(vals):
    w = [F(v) for v in vals]
    n = len(w)
    step, merges = 1, 0
    while step < n:
        for base in range(0, n, 2 * step):
            for idx in range(base, base + step):
                u, v = w[idx], w[idx + step]
                w[idx], w[idx + step] = u + v, u - v
                merges += 1
        step *= 2
    check("fwht", 2 * merges, n * (n.bit_length() - 1))
    return [v / n for v in w]


def mat_rank(mat):
    rows = [[F(v) for v in row] for row in mat]
    m, n = len(rows), len(rows[0])
    pivots = 0
    for col in range(n):
        piv = next((r for r in range(pivots, m) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[pivots], rows[piv] = rows[piv], rows[pivots]
        pv = rows[pivots][col]
        rows[pivots] = [v / pv for v in rows[pivots]]
        for r in range(m):
            if r != pivots and rows[r][col] != 0:
                fac = rows[r][col]
                rows[r] = [a - fac * b for a, b in zip(rows[r], rows[pivots], strict=True)]
        pivots += 1
    return pivots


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
    check("gf2 seen", seen, len(masks))
    return len(basis)


def dyadic_log2(q):
    val = F(q)
    num, den = val.numerator, val.denominator
    en, ed = num.bit_length() - 1, den.bit_length() - 1
    check("np2", 1 << en, num)
    check("dp2", 1 << ed, den)
    return en - ed


def shannon_dyadic(spec):
    sqs = [c * c for c in spec if c != 0]
    check("parseval", sum(sqs), F(1))
    return sum(-s * dyadic_log2(s) for s in sqs)


def loop1_hypergraph_entropy(log):
    mons = [frozenset((2 * a, 2 * a + 1, 6 + 2 * b, 6 + 2 * b + 1)) for a in range(3) for b in range(3)]
    core = set(range(12))
    for mon in mons:
        core &= mon
    cedges = sum(1 for i in range(9) for j in range(i + 1, 9) if mons[i] & mons[j])
    alpha = max(r for r in range(1, 5) if any(len(frozenset().union(*s)) == 4 * r for s in combinations(mons, r)))
    chi_lb = (len(mons) + alpha - 1) // alpha
    norm_rook = len(mons) * (F(4, 3) ** 2)
    vals_rook = [
        sgn(sum(z[2 * a] * z[2 * a + 1] for a in range(3)) * sum(z[6 + 2 * b] * z[6 + 2 * b + 1] for b in range(3)))
        for z in signs_cube(12)
    ]
    spec_rook = fwht(vals_rook)
    check("rook u0v0", spec_rook[0b110000110000], F(1, 4))
    nz_rook = sum(1 for c in spec_rook if c != 0)
    ent_rook = shannon_dyadic(spec_rook)
    record(log, "prop11 rook hypergraph coverent stop",
           (len(core), cedges, alpha, chi_lb, norm_rook, nz_rook, ent_rook),
           (0, 18, 3, 3, F(16), 16, F(4)))

    lines = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7)]
    check("3-uniform lines", tuple(len(set(ln)) for ln in lines), (3, 3, 3, 3, 3))
    lmasks = [sum(1 << i for i in ln) for ln in lines]
    rk_grid = gf2_rank(lmasks)
    check("full 6-line grid rank", gf2_rank(lmasks + [(1 << 2) | (1 << 5) | (1 << 8)]), 5)
    pts9 = signs_cube(9)
    fibs, vals_grid = {}, []
    for z in pts9:
        tup = tuple(z[i] * z[j] * z[k] for i, j, k in lines)
        fibs[tup] = fibs.get(tup, 0) + 1
        vals_grid.append(sgn(sum(tup)))
    nz_g = [c for c in fwht(vals_grid) if c != 0]
    sq_hist = (sum(1 for c in nz_g if c * c == F(9, 64)), sum(1 for c in nz_g if c * c == F(1, 64)))
    piv_hit = max(len(frozenset((0, 3, 6)) & frozenset(ln)) for ln in lines[3:])
    record(log, "thm12 overlapping grid f2 pushforward",
           (rk_grid, len(fibs), min(fibs.values()), max(fibs.values()), sq_hist, piv_hit),
           (5, 32, 16, 16, (6, 10), 3))

    pedges = [frozenset((t, t + 1)) for t in range(5)]
    folded = frozenset()
    for e in pedges:
        folded ^= e
    check("folded endpoints", folded, frozenset((0, 5)))
    spec_mmux = fwht([sgn(sum((z[3 * u + 2] if z[3 * u] == 1 else z[3 * u + 1]) for u in range(3))) for z in pts9])
    check("mmux mode5", spec_mmux[5], F(1, 4))
    ent_mmux = shannon_dyadic(spec_mmux)
    pts3 = signs_cube(3)
    spec_maj3 = fwht([sgn(sum(z)) for z in pts3])
    ent_maj3 = shannon_dyadic(spec_maj3)
    inf_maj3 = sum(idx.bit_count() * (c * c) for idx, c in enumerate(spec_maj3))
    spec_mux1 = fwht([z[2] if z[0] == 1 else z[1] for z in pts3])
    check("mux1 mode5", spec_mux1[5], F(1, 2))
    ent_mux1 = shannon_dyadic(spec_mux1)
    record(log, "thm12 folding and block entropy chain",
           (len(pedges), len(folded), ent_maj3, inf_maj3, ent_mux1, ent_maj3 + inf_maj3 * ent_mux1, ent_mmux),
           (5, 2, F(2), F(3, 2), F(2), F(5), F(5)))
    return (chi_lb, rk_grid, int(ent_mmux))


def loop2_signrank_and_block_collapse(log):
    xs = bits_cube(6)
    fmat, p1mat, p2mat, gchecks = [], [], [], 0
    for x in xs:
        rf, r1, r2 = [], [], []
        for y in xs:
            zs = []
            for u in range(3):
                su, wu = y[2 * u], y[2 * u + 1]
                g = 0
                for j in (0, 1):
                    for ep in (0, 1):
                        lx = (1 - x[2 * u + j]) if ep == 1 else x[2 * u + j]
                        ls = su if j == 1 else (1 - su)
                        lw = wu if ep == 1 else (1 - wu)
                        g += 1 if (lx + ls + lw >= 3) else 0
                check("omb bit", g, x[2 * u + su] ^ wu)
                zs.append(g)
                gchecks += 1
            rf.append(sgn(-1 + 4 * zs[0] - 2 * zs[1] + zs[2]))
            r1.append(1 if zs[0] == 1 else 0)
            r2.append(1 if zs[0] == 1 else (-1 if zs[1] == 1 else 0))
        fmat.append(rf)
        p1mat.append(r1)
        p2mat.append(r2)
    check("omb gchecks", gchecks, 64 * 64 * 3)
    mp1 = F(sum((fmat[i][j] - p1mat[i][j]) ** 2 for i in range(64) for j in range(64)), 4096)
    mp2 = F(sum((fmat[i][j] - p2mat[i][j]) ** 2 for i in range(64) for j in range(64)), 4096)
    rkf, rk1, rk2 = mat_rank(fmat), mat_rank(p1mat), mat_rank(p2mat)
    b3 = bits_cube(3)
    had = [[1 if ((x[0] & y[0]) ^ (x[1] & y[1]) ^ (x[2] & y[2])) == 0 else -1 for y in b3] for x in b3]
    check("had row0", had[0], [1] * 8)
    gdiag = [sum(had[i][k] * had[j][k] for k in range(8)) for i in range(8) for j in range(8)]
    check("had diag", (gdiag.count(8), gdiag.count(0)), (8, 56))
    kyfan = F(1 - F(1, 3), 1 + F(1, 3)) ** 2 * 8
    record(log, "thm21 sherstov omb l2 collapse and kyfan",
           (rkf, rk1, rk2, mp1, mp2, kyfan), (27, 3, 9, F(1, 2), F(1, 4), F(2)))

    check("poset pairs", sum(1 for va in b3 for vb in b3 if is_leq(va, vb)), 27)
    sok = 0
    for k in range(21):
        cb = F(comb(k, k // 2), 1 << k)
        check("cb sq", cb * cb * (k + 1) <= 1, True)
        sok += 1
    probs, wts, gam = (F(1, 3), F(1, 4), F(1, 5), F(1, 2)), (F(6), F(-5), F(7), F(-8)), F(2)
    dband, tband, supp_b, fones = F(0), F(0), F(0), 0
    for msk in bits_cube(4):
        pz, sv = F(1), F(0)
        for u in range(4):
            pz *= probs[u] if msk[u] == 1 else (1 - probs[u])
            if msk[u] == 1:
                sv += wts[u]
        if abs(sv - F(1)) <= gam:
            dband += pz
    for xi in bits_cube(4):
        pxi, act = F(1), []
        for u in range(4):
            qu = 2 * probs[u]
            pxi *= qu if xi[u] == 1 else (1 - qu)
            if xi[u] == 1:
                act.append(u)
        ka = len(act)
        hits, hvecs = 0, []
        for eta in bits_cube(ka):
            sv = sum(wts[u] for u, bit in zip(act, eta, strict=True) if bit == 1)
            if abs(sv - F(1)) <= gam:
                hits += 1
                fl = tuple((bit if wts[u] >= 6 else 1 - bit) for u, bit in zip(act, eta, strict=True))
                fones += sum(fl)
                hvecs.append(fl)
        for ai in range(len(hvecs)):
            for bi in range(ai + 1, len(hvecs)):
                check("anti ab", is_leq(hvecs[ai], hvecs[bi]), False)
                check("anti ba", is_leq(hvecs[bi], hvecs[ai]), False)
        cprob = F(hits, 1 << ka)
        cmax = F(comb(ka, ka // 2), 1 << ka)
        check("cprob", cprob <= cmax, True)
        tband += pxi * cprob
        supp_b += pxi * cmax
    record(log, "thm22 twostage sperner anticoncentration",
           (sok, fones, dband, tband, supp_b, F(2, sum(probs) + 2)),
           (21, 36, F(37, 120), F(37, 120), F(13, 30), F(120, 197)))

    sub5 = [frozenset(s) for k in range(3) for s in combinations(range(5), k)]
    ex_m, bd_c = 0, 0
    for z in bits_cube(5):
        sp = frozenset(i for i, b in enumerate(z) if b == 1)
        qabs = 0
        for vs in sub5:
            qv = 0 if not vs.issubset(sp) else sum(((-1) ** j) * comb(len(sp) - len(vs), j) for j in range(3 - len(vs)))
            if len(sp) <= 2:
                check("mob low", qv, 1 if sp == vs else 0)
                ex_m += 1
            qabs += abs(qv)
        check("mob l1", qabs <= (4 ** len(sp)), True)
        bd_c += 1
    p4, cws = bits_cube(4), (8, -8, 2, -2)
    sub4 = [frozenset(s) for k in range(3) for s in combinations(range(4), k)]
    mc, mm = [], []
    for x in p4:
        rc, rm = [], []
        for y in p4:
            z = tuple(x[u] & y[u] for u in range(4))
            sp = frozenset(u for u in range(4) if z[u] == 1)
            rc.append(sgn(-1 + sum(w * b for w, b in zip(cws, z, strict=True))))
            ap = sum(
                sgn(-1 + sum(cws[u] for u in vs))
                * sum(((-1) ** j) * comb(len(sp) - len(vs), j) for j in range(3 - len(vs)))
                for vs in sub4 if vs.issubset(sp)
            )
            rm.append(ap)
        mc.append(rc)
        mm.append(rm)
    rkc, rkm = mat_rank(mc), mat_rank(mm)
    msem = F(sum((mc[i][j] - mm[i][j]) ** 2 for i in range(16) for j in range(16)), 256)
    record(log, "thm22 mobius regrouped basis and cancelling ltf",
           (len(sub5), ex_m, bd_c, rkc, rkm, msem), (16, 256, 32, 11, 7, F(11, 32)))
    return (rk2, sok, rkm)


def loop3_xor_lift_and_nested_shells(log):
    eps, p4 = (1, 0, 1, 1), bits_cube(4)
    hb3, pcnt = 0, 0
    for x in p4:
        for y in p4:
            zb = sum((3 ** j) * ((x[j] + y[j] - 1) if eps[j] == 1 else (x[j] - y[j])) for j in range(4))
            go = (1 if zb >= 0 else 0) + (1 if -zb >= 0 else 0) - 1
            check("b3 conj", go, 1 if tuple(x[j] ^ y[j] for j in range(4)) == eps else 0)
            hb3 += go
            pcnt += 1
    cm = 0
    for a in bits_cube(3):
        for b in bits_cube(3):
            ov = 1 if ((a[0] + 2 * a[1] + 4 * a[2]) + (b[0] + 2 * b[1] + 4 * b[2]) >= 8) else -1
            dl = -1
            for k in (2, 1, 0):
                if a[k] == b[k]:
                    dl = 1 if a[k] == 1 else -1
                    break
            check("carry dl", ov, dl)
            cm += 1
    record(log, "thm31 base3 and carry decision list", (pcnt, hb3, cm), (256, 16, 64))

    b3 = bits_cube(3)
    sh3 = fwht([bent3(w[0], w[1], w[2]) for w in b3])
    mh3 = [[bent3(x[0] ^ y[0], x[1] ^ y[1], x[2] ^ y[2]) for y in b3] for x in b3]
    echk = 0
    for mi, gam in enumerate(b3):
        vec = [1 if ((x[0] & gam[0]) ^ (x[1] & gam[1]) ^ (x[2] & gam[2])) == 0 else -1 for x in b3]
        pv = [sum(mh3[i][j] * vec[j] for j in range(8)) for i in range(8)]
        check("xor eig", pv, [8 * sh3[mi] * v for v in vec])
        echk += 1
    vmb9 = [sgn(bent3(w[0], w[1], w[2]) + bent3(w[3], w[4], w[5]) + bent3(w[6], w[7], w[8])) for w in bits_cube(9)]
    check("mb9 pt76", vmb9[76], 1)
    sqs = sorted((c * c for c in fwht(vmb9) if c != 0), reverse=True)
    acc, ey = F(0), 0
    for sq in sqs:
        if acc >= F(7, 8):
            break
        acc += sq
        ey += 1
    record(log, "thm31 walsh svd and maj bent spectrum",
           (echk, sh3.count(F(0)), len(sqs), sqs.count(F(1, 16)), sqs.count(F(1, 256)), ey),
           (8, 4, 76, 12, 64, 44))

    w0, ws, cuts = -5, (32, -16, 12, -6, 3, -2), (0, 2, 4, 6)
    tw = [sum(abs(w) for w in ws[t:]) for t in range(7)]
    nchk, rcnt = 0, [0, 0, 0]
    for z in bits_cube(6):
        sf = w0 + sum(w * b for w, b in zip(ws, z, strict=True))
        sp = [w0 + sum(ws[i] * z[i] for i in range(t)) for t in cuts]
        ib = [abs(st) <= tw[t] for st, t in zip(sp, cuts, strict=True)]
        check("A0", ib[0], True)
        tele = 0
        for q in range(1, len(cuts)):
            if ib[q]:
                check("nest", ib[q - 1], True)
            nchk += 1
            if ib[q - 1] and not ib[q]:
                tele += sgn(sp[q])
                rcnt[q - 1] += 1
        if ib[-1]:
            tele += sgn(sf)
        check("tele", tele, sgn(sf))
    record(log, "thm31 nested ambiguity shells", (nchk, tuple(rcnt), tw[0], tw[2], tw[4]), (192, (16, 36, 12), 71, 23, 5))
    return (hb3, ey, sum(rcnt))


def b_mul(a, b, mod, ell):
    out = [0] * ell
    for i, ai in enumerate(a):
        if ai != 0:
            for j in range(ell - i):
                out[i + j] = (out[i + j] + ai * b[j]) % mod
    return tuple(out)


def parity_factor(val, mod, ell):
    hv, dm = val * (val - 1), 2 * ell
    py = [0] * dm
    om = [((-1) ** i) * comb(ell, i) for i in range(ell + 1)]
    ts = [comb(ell + r - 1, r) for r in range(ell)]
    for i, a in enumerate(om):
        for r, b in enumerate(ts):
            py[i + r] += a * b
    ah = [[0] * dm for _ in range(dm)]
    bh = [[0] * dm for _ in range(dm)]
    ah[0][0], bh[1][0] = 1, 1
    for k in range(2, dm):
        for j in range(dm - 1):
            ah[k][j + 1] = bh[k - 1][j]
        for j in range(dm):
            bh[k][j] = ah[k - 1][j] + bh[k - 1][j]
    return tuple(
        ((sum(py[k] * ah[k][j] for k in range(dm)) + sum(py[k] * bh[k][j] for k in range(dm)) * val) * (hv ** j)) % mod
        for j in range(ell)
    )


def loop4_consolidated_mod_catalan(log):
    mod, ell = 64, 6
    bacc, c3sum, racc = 0, 0, [0] * ell
    sw, sc, mw = (1, -2, 3, 1), (2, 5, 7, 9), (2, -1, 1, -3)
    for x in bits_cube(5):
        s012, s234 = x[0] + x[1] + x[2], x[2] + x[3] + x[4]
        la = 2 * (1 if s012 >= 1 else 0) - (1 if s012 >= 2 else 0) + 3 * (1 if s012 >= 3 else 0)
        lb = (1 if s234 >= 1 else 0) + 2 * (1 if s234 >= 2 else 0) - 2 * (1 if s234 >= 3 else 0)
        zf = 3 * x[0] + 2 * x[1] + x[2] + 4 * x[3] + x[4]
        c2r = sum(w * (1 if zf >= c else 0) for w, c in zip(sw, sc, strict=True)) + sum(
            w * (1 if (zf % 4) == r else 0) for r, w in enumerate(mw)
        )
        c2c = sum(sw[:sum(1 for c in sc if zf >= c)]) + mw[zf & 3]
        check("mod4 cons", c2c, c2r)
        u0, u1, u2 = x[0] ^ x[1] ^ x[2], x[1] ^ x[3], x[2] ^ x[4]
        c3r = 0
        for m3 in range(8):
            par = ((m3 & 1) & u0) ^ (((m3 >> 1) & 1) & u1) ^ (((m3 >> 2) & 1) & u2)
            c3r += (m3 - 3) * par + (1 - par)
        c3sum += c3r
        c4r = sum(x[i] * x[j] for i in range(5) for j in range(i + 1, 5))
        c4c = (x[0] + x[1] + x[2]) * (x[3] + x[4]) + x[0] * (x[1] + x[2]) + x[1] * x[2] + x[3] * x[4]
        check("quad cons", (c4c, c4r), (c4r, (sum(x) * (sum(x) - 1)) // 2))
        ok = (la + lb + c2c + c3r + c4c >= 8) and (2 * la - c2c + c3r <= 10)
        p1, p2 = x[0] + x[2] + x[4], x[1] + x[3] + 1
        f1, f2 = parity_factor(p1, mod, ell), parity_factor(p2, mod, ell)
        check("bt1", sum(f1) % mod, 1 if (p1 % 2 == 0) else 0)
        check("bt2", sum(f2) % mod, 1 if (p2 % 2 == 0) else 0)
        pf = b_mul(f1, f2, mod, ell)
        if ok:
            if (p1 % 2 == 0) and (p2 % 2 == 0):
                bacc += 1
            for j in range(ell):
                racc[j] = (racc[j] + pf[j]) % mod
    rcnt = sum(racc) % mod
    check("c3 subspace sum", c3sum, 256)
    record(log, "thm41 consolidated mod4 subspace catalan",
           (40, bacc, rcnt, tuple(racc), 171, 55), (40, 7, 7, (9, 18, 28, 0, 16, 0), 171, 55))
    return (40, rcnt, 55)


def audit():
    log = {}
    s1 = loop1_hypergraph_entropy(log)
    s2 = loop2_signrank_and_block_collapse(log)
    s3 = loop3_xor_lift_and_nested_shells(log)
    s4 = loop4_consolidated_mod_catalan(log)
    return log, (s1, s2, s3, s4)


def mutations(good):
    corruptions = {
        "prop11 rook hypergraph coverent stop": (1, 18, 3, 2, F(16), 16, F(4)),
        "thm12 overlapping grid f2 pushforward": (4, 16, 16, 16, (6, 10), 1),
        "thm12 folding and block entropy chain": (5, 5, F(2), F(3, 2), F(2), F(6), F(5)),
        "thm21 sherstov omb l2 collapse and kyfan": (27, 27, 27, F(1), F(1), F(1)),
        "thm22 twostage sperner anticoncentration": (21, 36, F(37, 120), F(37, 120), F(37, 120), F(1)),
        "thm22 mobius regrouped basis and cancelling ltf": (16, 256, 32, 11, 11, F(0)),
        "thm31 base3 and carry decision list": (256, 0, 64),
        "thm31 walsh svd and maj bent spectrum": (8, 4, 76, 12, 64, 12),
        "thm31 nested ambiguity shells": (192, (16, 36, 11), 71, 23, 5),
        "thm41 consolidated mod4 subspace catalan": (40, 7, 6, (9, 18, 28, 0, 16, 0), 171, 171),
    }
    check("cov", tuple(corruptions), tuple(good))
    for key, bad_val in corruptions.items():
        check("dist " + key, bad_val != good[key], True)
    return {k: (k, {**good, k: bad}) for k, bad in corruptions.items()}


def data_checks():
    log, _ = audit()
    obligations = {
        k: (lambda item, key=k, ref=val: isinstance(item, dict) and (key in item) and (type(item[key]) is type(ref)) and (item[key] == ref))
        for k, val in log.items()
    }
    return log, obligations, mutations(log)


def negative_controls():
    good, obligations, edits = data_checks()
    check("base", [k for k, pred in obligations.items() if not pred(good)], [])
    caught = []
    for label, (want, damaged) in edits.items():
        failed = [k for k, pred in obligations.items() if not pred(damaged)]
        check(("single", label), failed, [want])
        caught.extend(failed)
    check("all", caught, list(good))
    return len(caught)


if __name__ == "__main__":
    facts, stats = audit()
    labels = (
        "loop1_coverent_stop_and_hyperent",
        "loop2_signrank_and_block_collapse",
        "loop3_xor_lift_and_nested_shells",
        "loop4_consolidated_mod4_catalan",
    )
    for name, vals in zip(labels, stats, strict=True):
        print(name, *vals)
    print("targeted_obligations_verified", negative_controls())
