"""Seam 71X. Exact checks: Median-Tree l1-BNS, Adelic NOF3, Non-Abelian Quantum-Channel Kernels."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb


def check(name, obs, exp):
    if obs != exp:
        raise ValueError((name, obs, exp))


def rank_mod(rows, p):
    bas = {}
    for row in rows:
        v = [x % p for x in row]
        for j in range(len(v)):
            u = v[j]
            if u:
                if j not in bas:
                    inv = pow(u, -1, p)
                    bas[j] = [(x * inv) % p for x in v]
                    break
                v = [(x - u * y) % p for x, y in zip(v, bas[j], strict=True)]
    return len(bas)


def det_exact(mat):
    n, sgn = len(mat), 1
    a = [[Q(x) for x in r] for r in mat]
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c] != 0), None)
        if piv is None:
            return Q(0)
        if piv != c:
            a[c], a[piv], sgn = a[piv], a[c], -sgn
        pv = a[c][c]
        for r in range(c + 1, n):
            if a[r][c] != 0:
                f = a[r][c] / pv
                a[r][c:] = [a[r][j] - f * a[c][j] for j in range(c, n)]
    out = Q(sgn)
    for i in range(n):
        out *= a[i][i]
    return out


def wh_mat(k):
    q = 1
    while q < k:
        q <<= 1
    return q, [[1 if ((t & j).bit_count() & 1) == 0 else -1 for j in range(k)] for t in range(q)]


def in_open(val, lo, hi):
    return (lo is None or val > lo) and (hi is None or val < hi)


def median_tree(xs, av, mux, depth):
    lvl, splits = [(None, None)], [[] for _ in range(depth)]
    for d in range(depth):
        nxt = []
        for lo, hi in lvl:
            sub = [x for x in xs if in_open(av[x], lo, hi)]
            if not sub:
                continue
            wv, acc, mv = sum((mux[x] for x in sub), Q(0)), Q(0), max(av[x] for x in sub)
            for v in sorted({av[x] for x in sub}):
                acc += sum((mux[x] for x in sub if av[x] == v), Q(0))
                if 2 * acc >= wv:
                    mv = v
                    break
            splits[d].append((lo, hi, mv))
            nxt.extend(((lo, mv), (mv, hi)))
        lvl = nxt
    return splits, lvl


def mediantree_l1_bns():
    xs = tuple(range(8))
    mux = {x: Q(1, 8) for x in xs}
    a1, b1, a2, b2 = {x: 3 ** x for x in xs}, {y: -(3 ** y) for y in xs}, {x: 5 * (7 - x) - 10 for x in xs}, {y: -4 * y + 2 for y in xs}
    p0, q0, ae, be = {x: x & 1 for x in xs}, {y: -(y & 1) for y in xs}, {x: x % 3 for x in xs}, {y: y % 3 for y in xs}
    in_t = lambda x, y: a1[x] + b1[y] >= 0 and a2[x] + b2[y] >= 0 and p0[x] + q0[y] >= 0 and ae[x] == be[y]
    out = []
    for depth in (2, 3):
        sp1, lv1 = median_tree(xs, a1, mux, depth)
        sp2, lv2 = median_tree(xs, a2, mux, depth)
        bad = {(x, y) for lo, hi in lv1 for x in xs if in_open(a1[x], lo, hi) for y in xs if in_open(-b1[y], lo, hi)}
        bad |= {(x, y) for lo, hi in lv2 for x in xs if in_open(a2[x], lo, hi) for y in xs if in_open(-b2[y], lo, hi)}
        bmu, terms, l1 = Q(len(bad), 64), [], Q(0)
        for d1, d2, cbd in product(range(depth), range(depth), (0, 1)):
            rects = []
            for lo1, hi1, m1 in sp1[d1]:
                ax1 = {x for x in xs if in_open(a1[x], lo1, hi1) and a1[x] >= m1}
                by1 = {y for y in xs if in_open(-b1[y], lo1, hi1) and -b1[y] <= m1}
                for lo2, hi2, m2 in sp2[d2]:
                    ax2 = {x for x in ax1 if in_open(a2[x], lo2, hi2) and a2[x] >= m2}
                    by2 = {y for y in by1 if in_open(-b2[y], lo2, hi2) and -b2[y] <= m2}
                    for ceq, pv in product((0, 1, 2), (0, 1)):
                        ax, by = frozenset(x for x in ax2 if ae[x] == ceq and p0[x] == pv), frozenset(y for y in by2 if be[y] == ceq and q0[y] == cbd - pv)
                        if ax and by: rects.append((ax, by))
            if not rects: continue
            sx, sy = set(), set()
            for ax, by in rects:
                check("disj", len(sx & ax) + len(sy & by), 0)
                sx |= ax; sy |= by
            qw, had = wh_mat(len(rects))
            for row in had:
                uv, vv = {x: 0 for x in xs}, {y: 0 for y in xs}
                for sgn, (ax, by) in zip(row, rects, strict=True):
                    for x in ax: uv[x] += sgn
                    for y in by: vv[y] += sgn
                check("inf", (max(abs(z) for z in uv.values()), max(abs(z) for z in vv.values())), (1, 1))
                terms.append((Q(1, qw), uv, vv)); l1 += Q(1, qw)
        hits = 0
        for x, y in product(xs, repeat=2):
            check("sl", sum((c * uv[x] * vv[y] for c, uv, vv in terms), Q(0)), Q(1) if (in_t(x, y) and (x, y) not in bad) else Q(0))
            hits += 1
        out.append((depth, hits, Q(2, 1 << depth) - bmu, bmu, l1, Q(2 * depth * depth) - l1))
    qeq, had8 = wh_mat(8)
    for x, y in product(xs, repeat=2): check("eq", sum((Q(r[x] * r[y], qeq) for r in had8), Q(0)), Q(1) if x == y else Q(0))
    ex_l1, naive_l1, hold_l2 = Q(9, 16), Q(6, 16), (1 + Q(3, 4)) ** 2 - 1
    corr = sum((Q(1 if (((x & y & z).bit_count()) & 1) == 0 else -1, 64)
                * (0 if (x ^ y) == z else 1) * (0 if (x & z) == y else 1) * (0 if (y | z) == x else 1)
                for x, y, z in product(range(4), repeat=3)), Q(0))
    return tuple(out), Q(len(had8), qeq), ex_l1 - naive_l1, hold_l2 - ex_l1, corr, (8 ** 4) * Q(9, 16) - corr ** 4


def product_formula_rigidity():
    u1, v1, u2, v2 = (1, 2, -1, 1), (1, -1, 2, 1), (0, 1, 1, -2), (2, 1, 0, -1)
    zm = [[u1[i] * v1[j] + u2[i] * v2[j] for j in range(4)] for i in range(4)]
    check("z2", det_exact([[zm[0][0], zm[0][1]], [zm[1][0], zm[1][1]]]), Q(3))
    for r3, c3 in product(((0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)), repeat=2):
        check("z3", det_exact([[zm[r][c] for c in c3] for r in r3]), Q(0))
    gm = [[((3 * i + 5 * j + 1) % 7 - 3) * 33 for j in range(4)] for i in range(4)]
    det_m = int(det_exact([[zm[i][j] + 3 * gm[i][j] for j in range(4)] for i in range(4)]))
    check("div9", det_m % 9, 0)
    h2 = [[(1 if ((x & y).bit_count() & 1) == 0 else -1) - (1 if x == 0 and y == 0 else 0) for y in range(4)] for x in range(4)]
    det_h2, bd_num = int(det_exact(h2)), Q(5, 2) ** 4
    q1s = tuple(1 if 9 > (1 << h) else -1 for h in (2, 3, 4, 6))
    q2s = tuple(1 if 81 > (1 << h) else -1 for h in (2, 3, 4, 6))
    ours_sq, atg_sq, eps_sq = Q(9, 4), Q(121, 49), Q(1, 512)
    return det_m, det_h2, Q(81) - bd_num, bd_num - Q(27), q1s, q2s, atg_sq - ours_sq, Q(1) - 144 * eps_sq, 9 * eps_sq


def one_factor_nof3():
    def gmul(a, b):
        res = 0
        for _ in range(3):
            if b & 1: res ^= a
            a <<= 1
            if a & 8: a ^= 11
            b >>= 1
        return res

    def gtr(u):
        u2 = gmul(u, u)
        return u ^ u2 ^ gmul(u2, u2)

    gram_ok = 0

    for z in range(1, 8):
        mat = [[1 if gtr(gmul(gmul(x, y), z)) == 0 else -1 for y in range(8)] for x in range(8)]
        check("trk8", (mat[0][0], rank_mod(mat, 3)), (1, 8))
        for i, j in product(range(8), repeat=2):
            check("g8", sum(mat[k][i] * mat[k][j] for k in range(8)), 8 if i == j else 0)
        gram_ok += 1

    u0, v0, u1, v1 = (1, 1, 1, 1, 0, 0, 0, 0), (1, 1, 2, 2, 1, 1, 2, 2), (1, 2, 1, 2, 1, 2, 1, 2), (1, 0, 1, 1, 0, 0, 0, 1)
    u2, v2, u3, v3 = (2, 1, 2, 1, 2, 1, 2, 1), (0, 1, 1, 0, 0, 1, 1, 0), (0, 0, 1, 1, 0, 0, 1, 1), (2, 2, 2, 1, 1, 2, 1, 1)
    alpha = ([[(u0[x] * v0[y] + u1[x] * v1[y]) % 3 for y in range(8)] for x in range(8)],
             [[(u2[x] * v2[y] + u3[x] * v3[y]) % 3 for y in range(8)] for x in range(8)])
    beta = ([[1 if ((x & z).bit_count() & 1) == 0 else 2 for z in range(8)] for x in range(8)],
            [[1 if (((x ^ 3) & (z ^ 5)).bit_count() & 1) == 0 else 2 for z in range(8)] for x in range(8)])
    gamma = ([[1 if (((y ^ 1) & (z ^ 2)).bit_count() & 1) == 0 else 2 for z in range(8)] for y in range(8)],
             [[1 if ((y & z).bit_count() & 1) == 0 else 2 for z in range(8)] for y in range(8)])
    ar, br, gr = tuple(rank_mod(m, 3) for m in alpha), tuple(rank_mod(m, 3) for m in beta), tuple(rank_mod(m, 3) for m in gamma)
    z_rks, esum = [], 0
    for z in range(8):
        sl = [[(alpha[0][x][y] * beta[0][x][z] * gamma[0][y][z] + alpha[1][x][y] * beta[1][x][z] * gamma[1][y][z]) % 3
               for y in range(8)] for x in range(8)]
        z_rks.append(rank_mod(sl, 3))
        esum += sum((x + 3 * y + 7 * z + 1) * sl[x][y] for x in range(8) for y in range(8))
    return gram_ok, ar, br, gr, tuple(z_rks), esum


def nof3_obstructions():
    for x, y, z in product((0, 1), repeat=3):
        check("grk2", -1 if (x & y & z) else 1, 1 - 2 * (x & y & z))
    qs = tuple((x, y, u) for x, y, u in product((0, 1), repeat=3)
               if sum(((-1) ** ((x & y) ^ (x & z) ^ (y & z) ^ (u & z))) for z in (0, 1)) != 0)
    check("qeven", qs, ((0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)))

    def vcuts(fn):
        out = {}
        for m in range(1, 32):
            lf, rf = [i for i in range(6) if (m >> i) & 1], [i for i in range(6) if not ((m >> i) & 1)]
            rows = []
            for lv in product((0, 1), repeat=len(lf)):
                row = []
                for rv in product((0, 1), repeat=len(rf)):
                    v = [0] * 6
                    for i, x in zip(lf, lv, strict=True): v[i] = x
                    for i, x in zip(rf, rv, strict=True): v[i] = x
                    row.append(fn(v[0], v[1], v[2]) if v[0] == v[3] and v[1] == v[4] and v[2] == v[5] else 0)
                rows.append(row)
            out[m] = rank_mod(rows, 3)
        return out

    v1, vq, vg = vcuts(lambda x, y, z: 1), vcuts(lambda x, y, z: 1 if ((x & y) ^ (x & z) ^ (y & z)) == 0 else 2), vcuts(lambda x, y, z: 1 if (x & y & z) == 0 else 2)
    qb = sum(vq[m] > vg[m] for m in range(1, 32))
    check("qdom", (qb, sum(vg[m] > vq[m] for m in range(1, 32))), (6, 0))
    for m in range(1, 32):
        check("qceil", vq[m], 1 << min(len({i % 3 for i in range(6) if (m >> i) & 1}), len({i % 3 for i in range(6) if not ((m >> i) & 1)})))

    def pcuts(fn):
        sv = lambda s, x, y, z: (x, y) if s % 3 == 0 else ((x, z) if s % 3 == 1 else (y, z))
        out = {}
        for m in range(1, 32):
            lf, rf = [i for i in range(6) if (m >> i) & 1], [i for i in range(6) if not ((m >> i) & 1)]
            lm, rm, ent = {}, {}, []
            for x, y, z in product((0, 1), repeat=3):
                lk, rk = tuple(sv(i, x, y, z) for i in lf), tuple(sv(i, x, y, z) for i in rf)
                ent.append((lm.setdefault(lk, len(lm)), rm.setdefault(rk, len(rm)), fn(x, y, z)))
            mat = [[0] * len(rm) for _ in range(len(lm))]
            for r, c, val in ent: mat[r][c] = (mat[r][c] + val) % 3
            out[m] = rank_mod(mat, 3)
        return out

    p1, pq, pg = pcuts(lambda x, y, z: 1), pcuts(lambda x, y, z: 1 if ((x & y) ^ (x & z) ^ (y & z)) == 0 else 2), pcuts(lambda x, y, z: 1 if (x & y & z) == 0 else 2)
    check("peq", (p1 == pq, pq == pg), (True, True))
    pen = lambda a, b, c, d, s: [[a, b, 0, 0], [c, d, 0, 0], [0, 0, a, b], [0, 0, c, s * d]]
    id_n = 0
    for a, b, c, d in product((-1, 0, 1), repeat=4):
        check("dmm", det_exact(pen(a, b, c, d, 1)), Q((a * d - b * c) ** 2))
        check("dtg", det_exact(pen(a, b, c, d, -1)), Q((b * c) ** 2 - (a * d) ** 2))
        id_n += 1
    d2357 = (int(det_exact(pen(2, 3, 5, 7, 1))), int(det_exact(pen(2, 3, 5, 7, -1))))
    rk1 = (rank_mod(pen(1, 1, 1, 1, 1), 3), rank_mod(pen(1, 1, 1, 1, -1), 3))
    return len(qs), qb, v1[11], vq[11], vg[11], sum(v == 4 for v in pg.values()), sum(v == 8 for v in pg.values()), id_n, d2357, rk1


def nonabel_qchannel():
    s3 = list(permutations((0, 1, 2)))
    act, comp = lambda p, u: tuple(u[p[i]] for i in range(3)), lambda p1, p2: tuple(p2[p1[i]] for i in range(3))
    add2, dot2 = lambda a, b: (a[0] ^ b[0], a[1] ^ b[1], a[2] ^ b[2]), lambda a, b: (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]) & 1
    mm = lambda a, b: [[sum((a[i][k] * b[k][j] for k in range(len(a))), Q(0)) for j in range(len(a))] for i in range(len(a))]
    trp = lambda a: [[a[j][i] for j in range(len(a))] for i in range(len(a))]
    check("nonab", comp((1, 0, 2), (1, 2, 0)) != comp((1, 2, 0), (1, 0, 2)), True)
    orbs = (((1, 0, 0), (0, 1, 0), (0, 0, 1)), ((1, 1, 0), (1, 0, 1), (0, 1, 1)), ((1, 1, 1),))

    def rho(orb, p, u):
        idx = {v: i for i, v in enumerate(orb)}
        mat = [[Q(0)] * len(orb) for _ in range(len(orb))]
        for col, chi in enumerate(orb):
            psi = act(p, chi)
            mat[idx[psi]][col] = Q(-1) if dot2(psi, u) else Q(1)
        return mat

    hom_n = 0
    for orb in orbs:
        for p1, u1 in product(s3[:3], ((0, 0, 0), (1, 0, 0), (1, 1, 0))):
            for p2, u2 in product(s3[3:], ((0, 1, 0), (1, 0, 1), (1, 1, 1))):
                check("hom", mm(rho(orb, p1, u1), rho(orb, p2, u2)), rho(orb, comp(p1, p2), add2(u1, act(p1, u2))))
                hom_n += 1
    id_48 = 0
    for p, u in product(s3, product((0, 1), repeat=3)):
        val = Q(1, 8) + sum((Q(sum(sum(r) for r in rho(orb, p, u)), 8) for orb in orbs), Q(0))
        check("oid", val, Q(1) if u == (0, 0, 0) else Q(0))
        id_48 += 1

    steps = (((Q(1, 4), (0, 1, 2), (0, 0, 0)), (Q(1, 2), (1, 0, 2), (1, 1, 0)), (Q(1, 4), (1, 2, 0), (0, 1, 1))),
             ((Q(1, 4), (0, 1, 2), (0, 0, 1)), (Q(1, 2), (0, 2, 1), (0, 1, 1)), (Q(1, 4), (2, 0, 1), (1, 1, 0))),
             ((Q(1, 4), (0, 1, 2), (0, 1, 0)), (Q(1, 2), (2, 1, 0), (1, 0, 1)), (Q(1, 4), (1, 2, 0), (1, 1, 0))))
    ms, deltas, smats, opb = [], [], [], []
    for st in steps:
        mats, prs = [rho(orbs[0], p, u) for _, p, u in st], [pr for pr, _, _ in st]
        mi = [[sum((pr * mt[r][c] for pr, mt in zip(prs, mats, strict=True)), Q(0)) for c in range(3)] for r in range(3)]
        ms.append(mi)
        smats.append(list(zip(prs, mats, strict=True)))
        deltas.append([(pr, [[mt[r][c] - mi[r][c] for c in range(3)] for r in range(3)]) for pr, mt in zip(prs, mats, strict=True)])
        opb.append(max(sum((abs(x) for x in r), Q(0)) for r in mm(trp(mi), mi)))
    check("ncm", mm(ms[0], ms[1]) != mm(ms[1], ms[0]), True)

    esn, pvecs = {}, {}
    for m in range(8):
        vecs = [(p0_ * p1_ * p2_, [sum(r, Q(0)) for r in mm(mm(deltas[0][i0][1] if (m & 1) else ms[0],
                                                               deltas[1][i1][1] if (m & 2) else ms[1]),
                                                            deltas[2][i2][1] if (m & 4) else ms[2])])
                for i0, (p0_, _) in enumerate(smats[0])
                for i1, (p1_, _) in enumerate(smats[1])
                for i2, (p2_, _) in enumerate(smats[2])]
        pvecs[m] = vecs
        esn[m] = sum((pr * sum((x * x for x in v), Q(0)) for pr, v in vecs), Q(0)) * Q(1, 3)

    on = 0
    for m1, m2 in product(range(8), repeat=2):
        ip = sum((pr * sum((a * b for a, b in zip(v1, v2, strict=True)), Q(0))
                  for (pr, v1), (_, v2) in zip(pvecs[m1], pvecs[m2], strict=True)), Q(0)) * Q(1, 3)
        check("ip", ip, esn[m1] if m1 == m2 else Q(0))
        on += 1

    def scp(idx, amat):
        mi, ep = ms[idx], [[Q(0)] * 3 for _ in range(3)]
        mp = mm(mm(mi, amat), trp(mi))
        for pr, di in deltas[idx]:
            tm = mm(mm(di, amat), trp(di))
            for r, c in product(range(3), repeat=2): ep[r][c] += pr * tm[r][c]
        return [[mp[r][c] + Q(1, 4) * ep[r][c] for c in range(3)] for r in range(3)]

    tr1 = sum((scp(0, scp(1, scp(2, [[Q(1, 3)] * 3 for _ in range(3)])))[i][i] for i in range(3)), Q(0))
    tri = sum((scp(0, scp(1, scp(2, [[Q(1 if r == c else 0) for c in range(3)] for r in range(3)])))[i][i] for i in range(3)), Q(0))
    check("qid", tr1, sum((esn[m] * Q(1, 4 ** m.bit_count()) for m in range(8)), Q(0)))
    r1b = Q(1)
    for g in opb: r1b *= (1 - Q(3, 4) * (1 - g))
    pi1, um, bm = sum((esn[m] for m in range(8) if m.bit_count() <= 1), Q(0)), Q(0), Q(0)
    for w, psi in product(((1, 0), (0, 1), (1, 1)), product((0, 1), repeat=3)):
        if psi == (0, 0, 0): continue
        eu = sum((Q(1 if ((dot2(psi, u) & ((v[0] * w[0] + v[1] * w[1]) & 1)) == 0) else -1, 32)
                  for u, v in product(product((0, 1), repeat=3), product((0, 1), repeat=2))), Q(0))
        eb = sum(((Q(1, 4) ** (sum(u) + sum(v)) * Q(3, 4) ** (5 - sum(u) - sum(v)))
                  * (1 if ((dot2(psi, u) & ((v[0] * w[0] + v[1] * w[1]) & 1)) == 0) else -1)
                  for u, v in product(product((0, 1), repeat=3), product((0, 1), repeat=2))), Q(0))
        um, bm = max(um, abs(eu)), max(bm, abs(eb))
    return hom_n, id_48, on, tr1, r1b, tri, pi1, um, bm


def regime3_boundary():
    vs = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0))
    b1, b2, b3 = set(vs), {(0, 1), (0, 2), (1, 2)}, {(0, 1), (0, 2), (1, 2)}
    check("su", b1 | b2 | b3, set(vs))
    mov = max(int(p in b1) + int(p in b2) + int(p in b3) for p in vs)
    dec = 0
    for bits in product((-1, 1), repeat=4):
        fg = sum((Q(bits[x1] * bits[x2], 12) for x1, x2 in vs), Q(0))
        avg = sum((sum((Q(bits[x1] * bits[x2], 12) for x1, x2 in vs if col[x1] == 0 and col[x2] == 1), Q(0)) * Q(1, 16)
                   for col in product((0, 1), repeat=4)), Q(0))
        check("dec4", fg, 4 * avg)
        dec += 1
    blks = ({0, 1, 2, 3}, {2, 3, 4, 5}, {4, 5, 6, 7}, {6, 7, 0, 1}, {0, 2, 4, 6}, {1, 3, 5, 7})
    nc = [sum(1 for b in blks if x in b) for x in range(16)]
    muv, smu = Q(sum(1 for n in nc if n >= 1), 16), sum((Q(len(b), 16) for b in blks), Q(0))
    b1e = sum((Q(comb(n - 1, 1), 16) for n in nc if n >= 1), Q(0))
    dp = min(u.bit_count() for u in range(1, 16) if all(((u & c).bit_count() & 1) == 0 for c in (0, 3, 12, 15)))
    return dec, mov, muv, smu, b1e, dp


def compute():
    return {"mt": mediantree_l1_bns(), "pf": product_formula_rigidity(), "f1": one_factor_nof3(),
            "ob": nof3_obstructions(), "qc": nonabel_qchannel(), "r3": regime3_boundary()}


EXPECTED = {
    "mt": (((2, 64, Q(7, 32), Q(9, 32), Q(2, 1), Q(6, 1)), (3, 64, Q(13, 64), Q(3, 64), Q(5, 1), Q(13, 1))),
           Q(1, 1), Q(3, 16), Q(3, 2), Q(21, 64), Q(38654511183, 16777216)),
    "pf": (4752955746, 12, Q(671, 16), Q(193, 16), (1, 1, -1, -1), (1, 1, 1, 1), Q(43, 196), Q(23, 32), Q(9, 512)),
    "f1": (7, (2, 2), (8, 8), (8, 8), (4, 4, 4, 4, 4, 4, 4, 4), 21520),
    "ob": (4, 6, 2, 4, 3, 9, 22, 81, (1, 29), (2, 3)),
    "qc": (243, 48, 64, Q(3133, 32768), Q(3887, 8192), Q(45939, 131072), Q(115, 768), Q(1, 2), Q(7, 8)),
    "r3": (16, 3, Q(1, 2), Q(3, 2), Q(1, 1), 2),
}


def changes(rec, path=()):
    if isinstance(rec, tuple):
        for i, v in enumerate(rec):
            for loc, oth in changes(v, path + (i,)): yield loc, rec[:i] + (oth,) + rec[i + 1:]
    else:
        yield path, rec + 1


def data_checks():
    w = compute()
    obs = {k: (lambda x, key=k: x[key] == EXPECTED[key]) for k in EXPECTED}
    muts = {k + "." + ".".join(map(str, loc)): (k, {**w, k: dmg}) for k, r in w.items() for loc, dmg in changes(r)}
    return w, obs, muts


def main():
    w, tests, muts = data_checks()
    check("names", tuple(w), tuple(tests))
    for k, t in tests.items(): check(k, t(w), True)
    for lb, (nm, cd) in muts.items(): check(lb, tests[nm](cd), False)
    print("71X | exact checks |", len(tests), "records |", len(muts), "coords")
    print("1 mt", w["mt"][0], "eq", w["mt"][1], "bonf", w["mt"][2:5])
    print("2 pf det", w["pf"][1], "cuts", w["pf"][4:6], "gaps", w["pf"][6:])
    print("2 f1 gram", w["f1"][0], "sl", w["f1"][4], "h", w["f1"][5])
    print("2 ob vtx", w["ob"][1:5], "pr", w["ob"][5:7], "pen", w["ob"][8:])
    print("3 qc id48", w["qc"][1], "tr", w["qc"][3:6], "st", w["qc"][7:])
    print("3 r3 dec", w["r3"][0], "stop", w["r3"][2:])


if __name__ == "__main__":
    main()
