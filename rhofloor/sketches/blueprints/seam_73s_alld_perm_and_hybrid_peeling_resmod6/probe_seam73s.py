"""Exact finite diagnostics for Seam 73S. Zero floats, zero asserts."""
from collections import deque
from fractions import Fraction
from itertools import combinations, product


def check(cond, name):
    if not cond:
        raise ValueError(name)


def same(a, b, name):
    if a != b:
        raise ValueError(f"{name}: {a!r} != {b!r}")


def rank3(rows):
    pivs = {}
    for raw in rows:
        r = [v % 3 for v in raw]
        for i in range(len(r)):
            a = r[i]
            if not a:
                continue
            if i not in pivs:
                pivs[i] = r if a == 1 else [(2 * x) % 3 for x in r]
                break
            r[:] = [(x - a * y) % 3 for x, y in zip(r, pivs[i], strict=True)]
    return len(pivs)


def inv3(mat):
    n = len(mat)
    a = [[v % 3 for v in r] + [int(i == j) for j in range(n)] for i, r in enumerate(mat)]
    for c in range(n):
        piv = next((r for r in range(c, n) if a[r][c]), None)
        if piv is None:
            return None
        a[c], a[piv] = a[piv], a[c]
        if a[c][c] == 2:
            a[c] = [(2 * x) % 3 for x in a[c]]
        mc = a[c]
        for r in range(n):
            if r != c and a[r][c]:
                f = a[r][c]
                a[r] = [(x - f * y) % 3 for x, y in zip(a[r], mc, strict=True)]
    return tuple(tuple(a[i][n + j] for j in range(n)) for i in range(n))


def prod_ext(cols):
    poly = {0: 1}
    for c in cols:
        nxt = {}
        for m, v in poly.items():
            for i, ci in enumerate(c):
                if ci and not (m & (1 << i)):
                    nm = m + (1 << i)
                    nxt[nm] = (nxt.get(nm, 0) + v * ci) % 3
        poly = {k: v for k, v in nxt.items() if v}
    return poly


def pk_basis(mat, k):
    d = len(mat)
    cols = [[mat[i][j] for i in range(d)] for j in range(d)]
    mons = [m for m in range(1 << d) if m.bit_count() == k]
    idx = {m: t for t, m in enumerate(mons)}
    rows = []
    for sub in combinations(range(d), k):
        p = prod_ext([cols[j] for j in sub])
        if p:
            r = [0] * len(mons)
            for m, v in p.items():
                r[idx[m]] = v
            rows.append(r)
    return mons, idx, rows


def dim_pk(mat, k):
    return 1 if k == 0 else (0 if k < 0 or k > len(mat) else rank3(pk_basis(mat, k)[2]))


def kron3(a, b):
    return tuple(tuple((x * y) % 3 for x in ra for y in rb) for ra in a for rb in b)


def bdiag3(mats):
    n = sum(len(m) for m in mats)
    out, off = [[0] * n for _ in range(n)], 0
    for m in mats:
        for i, r in enumerate(m):
            for j, v in enumerate(r):
                out[off + i][off + j] = v % 3
        off += len(m)
    return tuple(tuple(r) for r in out)


def dim_p3_perp(bm):
    d = len(bm)
    ps = [(m, n) for m in range(d) for n in range(d) if m != n]
    pidx, eqs = {p: i for i, p in enumerate(ps)}, []
    for a in range(d):
        for k in range(d):
            row = [0] * len(ps)
            for m in range(d):
                if m != k:
                    row[pidx[(m, k)]] = (row[pidx[(m, k)]] + bm[m][a] * bm[m][a]) % 3
                    row[pidx[(k, m)]] = (row[pidx[(k, m)]] - bm[k][a] * bm[m][a]) % 3
            eqs.append(row)
    return len(ps) - rank3(eqs)


def perm_alld():
    h2 = ((1, 1), (1, 2))
    h4 = kron3(h2, h2)
    h8 = kron3(h4, h2)

    # Thm 1.1: Zero-locus |P({w: D_w^2 F_S = 0})| = 2k on H_2^{\oplus k} (k=2,3)
    zl = []
    for k in (2, 3):
        d, fp = 2 * k, {(0,) * (2 * k): 1}
        for r in range(k):
            nxt = {}
            for e, c in fp.items():
                for pos, sgn in ((2 * r, 1), (2 * r + 1, -1)):
                    ek = e[:pos] + (2,) + e[pos + 1:]
                    nxt[ek] = (nxt.get(ek, 0) + sgn * c) % 3
            fp = {ek: cv for ek, cv in nxt.items() if cv}
        same(fp[(2, 0) * k], 1, "F_S lead")
        sols = [
            w for w in product((0, 1, 2), repeat=d)
            if next((x for x in w if x), 0) == 1
            and not any(sum(1 for i in range(d) if e[i] == 2 and w[i]) > 1 for e in fp)
            and all(sum(fp.get(tuple(2 if (t in js or t == i) else 0 for t in range(d)), 0)
                        for i in range(d) if i not in js and w[i]) % 3 == 0
                    for js in combinations(range(d), k - 1))
        ]
        check(all(sum(1 for x in w if x) == 2 for w in sols), "wt-2 sols")
        zl.append(len(sols))
    mm = min((1 << (s - 1)) - s for s in range(3, 9))
    same((tuple(zl), mm), ((4, 6), 1), "Thm 1.1")

    # Thm 1.2: GL_3 perm=0, Bidegree Filtration, clean M_3 P_4 lift
    v3 = [v for v in product((0, 1, 2), repeat=3) if any(v) and next(x for x in v if x) == 1]
    gz = gp = gnh = 0
    for c1, c2, c3 in combinations(v3, 3):
        m3 = tuple(tuple(c[i] for c in (c1, c2, c3)) for i in range(3))
        if inv3(m3) is None or prod_ext((c1, c2, c3)):
            continue
        gz += 1
        hh = any(not prod_ext((a, b)) for a, b in combinations((c1, c2, c3), 2))
        _, idx2, rows2 = pk_basis(m3, 2)
        r2 = rank3(rows2)
        check(r2 >= 2, "GL_3 P_2")
        hp = any(rank3(rows2 + [[int(t == idx2[m]) for t in range(3)]]) == r2 for m in (3, 5, 6))
        gp += int(hp)
        gnh += int((not hh) and hp)
    same((gz, gp, gnh), (69, 57, 42), "GL_3 perm=0")

    m3s, j3i, bsum = ((0, 1, 1), (1, 0, 1), (1, 1, 1)), ((0, 2, 2), (2, 0, 2), (2, 2, 0)), 0
    for r1, r2 in ((h2, bdiag3((h2, m3s))), (j3i, h4), (h4, m3s)):
        k = len(r1)
        mat = [[r1[i][j] if i < k and j < k else (r2[i - k][j - k] if i >= k and j >= k
                else ((i + j) % 3 if i >= k else 0)) for j in range(7)] for i in range(7)]
        d1, d2 = [dim_pk(r1, a) for a in range(k + 1)], [dim_pk(r2, b) for b in range(8 - k)]
        for s in (4, 5, 6):
            lhs = dim_pk(mat, s)
            check(lhs >= sum(d1[a] * d2[s - a] for a in range(max(0, s - (7 - k)), min(k, s) + 1)), "bideg")
            bsum += lhs
    m3c = tuple(tuple(c[i] for c in ((0, 1, 1), (1, 1, 2), (1, 2, 1))) for i in range(3))
    _, idx4, rows4 = pk_basis(bdiag3((h2, h2, m3c)), 4)
    r4c = rank3(rows4)
    pblk = [[int(t == idx4[(1 << i) | (1 << j) | 96]) for t in range(35)] for i in (0, 1) for j in (2, 3)]
    same((r4c, rank3(pblk), rank3(rows4 + pblk)), (8, 4, 8), "clean M_3 P_4")

    # Thm 1.3: P_3(R)^perp Gamma-iso, A_3(J_2) <= P_3(R), H_8 profile
    bts = (
        h4,
        ((1, 1, 0, 0), (1, 2, 0, 0), (1, 0, 1, 1), (0, 1, 1, 2)),
        ((0, 1, 1, 1, 1), (0, 1, 2, 1, 2), (1, 1, 1, 2, 2), (1, 1, 2, 2, 1), (1, 2, 1, 1, 2)),
        ((1, 0, 0, 0, 0, 0), (0, 1, 1, 1, 1, 1), (0, 1, 2, 1, 2, 1),
         (1, 1, 1, 2, 2, 1), (1, 1, 2, 2, 1, 2), (1, 2, 1, 1, 2, 2)),
        ((0, 1, 1, 1, 1, 1, 1), (0, 1, 2, 1, 2, 1, 2), (0, 1, 1, 2, 2, 1, 1),
         (1, 1, 2, 2, 1, 2, 1), (1, 2, 1, 1, 2, 2, 1), (1, 2, 2, 1, 1, 1, 2), (1, 2, 1, 2, 1, 2, 1)),
    )
    for bm in bts:
        rm = inv3(bm)
        check(rm is not None, "inv B")
        d = len(bm)
        same(d * (d - 1) * (d - 2) // 6 - dim_pk(rm, 3), dim_p3_perp(bm), "Gamma iso")
    for bm in (bts[3], bts[4]):
        m3s_l, idx3, r3 = pk_basis(inv3(bm), 3)
        ext = [[int(t == idx3[m]) for t in range(len(m3s_l))] for m in m3s_l if not (m & 1)]
        same(rank3(r3 + ext), rank3(r3), "A_3(J_2)")
    same(dim_p3_perp(h8), 0, "H_8 P_3^perp")
    h8p = tuple(dim_pk(h8, k) for k in range(1, 9))
    same(h8p, (8, 21, 56, 49, 48, 21, 0, 0), "H_8 profile")

    # Thm 1.4: d=5 nowhere-zero B_2 audit & (3,4) k1=3 P_6 != 0
    r5s = [(1,) + r for r in product((1, 2), repeat=4) if r != (1, 1, 1, 1)]
    i5 = z5 = zl3 = d44 = d45 = 0
    for cb in combinations(r5s, 4):
        r5 = inv3(((1, 1, 1, 1, 1),) + cb)
        if r5 is None:
            continue
        i5 += 1
        if not prod_ext([[r5[i][j] for i in range(5)] for j in range(5)]):
            z5 += 1
            d4 = dim_pk(r5, 4)
            zl3, d44, d45 = zl3 + int(d4 <= 3), d44 + int(d4 == 4), d45 + int(d4 == 5)
    same((i5, z5, zl3, d44, d45), (935, 425, 0, 300, 125), "d=5 nw0")

    b3 = ((1, 1, 2), (1, 2, 1), (2, 1, 1))
    b34 = [[b3[i][j] if i < 3 and j < 3 else (h4[i - 3][j - 3] if i >= 3 and j >= 3
            else (1 if (i + j) % 2 == 0 else 2) if i >= 3 else 0) for j in range(7)] for i in range(7)]
    r34 = inv3(b34)
    p6 = dim_pk(r34, 6)
    check(r34 is not None and p6 > 0, "(3,4) P_6")
    return ((tuple(zl), mm), (gz, gp, gnh, bsum, r4c), (len(bts), 2, h8p[2], h8p[5], h8p[6]),
            (i5, z5, zl3, d44, d45, p6))


def bfs_layers(adj, start, ok):
    dist, q, lays = {start: 0}, deque([start]), {}
    while q:
        u = q.popleft()
        lays.setdefault(dist[u], []).append(u)
        for v in adj[u]:
            if v in ok and v not in dist:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist, lays


def comp_edges(adj, terms):
    tot = 0
    for t in terms:
        seen, q = set(), deque(adj[t])
        while q:
            u = q.popleft()
            if u not in seen:
                seen.add(u)
                if u in terms:
                    tot += 1
                else:
                    q.extend(adj[u])
    return tot


def new_graph():
    adj, nxt = {}, [0]

    def add(k=1):
        vs = list(range(nxt[0], nxt[0] + k))
        nxt[0] += k
        for v in vs:
            adj[v] = []
        return vs[0] if k == 1 else vs

    def chain(ln, head=None):
        p = ([head] if head is not None else []) + add(ln)
        for i in range(len(p) - 1):
            adj[p[i]].append(p[i + 1])
        return p

    def fan(root, w):
        cur = [root]
        while len(cur) < w:
            nl = []
            for p in cur:
                ab = add(2)
                adj[p].extend(ab)
                nl.extend(ab)
            cur = nl
        return cur

    def merge(ls):
        cur = list(ls)
        while len(cur) > 1:
            nc = []
            for i in range(0, len(cur), 2):
                m = add()
                adj[cur[i]].append(m)
                adj[cur[i + 1]].append(m)
                nc.append(m)
            cur = nc
        return cur[0]

    return adj, add, chain, fan, merge


def anc_wts(adj, tops, d_set):
    w = {u: 0 for u in d_set}
    for t in tops:
        seen, q = set(), deque(adj[t])
        while q:
            u = q.popleft()
            if u in d_set and u not in seen:
                seen.add(u)
                w[u] += 1
                q.extend(adj[u])
    return w


def hybrid_peeling():
    # Thm 2.1(a): C_hyb on W_antichain (f=2, a0=3)
    f, a0 = 2, 3
    adj, add, chain, fan, merge = new_graph()
    tops = add(4)
    us = merge(tops)
    leaves, bot, fgn = fan(us, 4), add(), []
    for _ in range(2):
        adj[chain(a0, merge(leaves))[-1]].append(bot)
    for lf in leaves:
        cp = chain(a0 + 1)
        adj[cp[-1]].append(lf)
        fgn.append(cp[0])
    ts = set(tops) | {bot}
    ds = set(adj) - ts
    wa = anc_wts(adj, tops, ds)
    d0, d1 = {u for u in ds if wa[u] <= f}, {u for u in ds if wa[u] > f}
    ur, c71, c0, u0 = set(ds), set(), set(), set(d0)
    for c in fgn:
        _, lays = bfs_layers(adj, c, ur)
        _, bd = min((len(lays.get(d, ())), d) for d in range(a0 + 1, 2 * a0 + 1) if lays.get(d))
        c71 |= set(lays[bd])
        ur -= set(lays[bd])
        _, l0 = bfs_layers(adj, c, u0)
        if max(l0) >= a0:
            c0 |= set(l0[a0])
            u0 -= set(l0[a0])
    _, l1 = bfs_layers(adj, us, d1)
    ch = c0 | set(l1[min(l1, key=lambda d: (sum(wa[v] for v in l1[d]), d))])
    i71, ih = sum(wa[v] for v in c71), sum(wa[v] for v in ch)
    t71, th = comp_edges(adj, ts | c71), comp_edges(adj, ts | ch)
    same((len(c71), i71, ih, t71, th), (4, 16, 4, 20, 9), "W_antichain")

    # Thm 2.1(b): C_hyb on W_ladder (f=3, s0=2, r=4)
    lad, ladd, lch, _, lm = new_graph()
    ltp, rails, lbt, taps = [], [], [], []
    for _ in range(3):
        blk = ladd(2)
        ltp.extend(blk)
        rails.append(lch(12, lm(blk)))
    for m in (1, 2, 3):
        rt = [rails[p][4 * m] for p in range(3)]
        taps.append(rt)
        m1, m2 = ladd(2)
        lad[rt[0]].append(m1)
        lad[rt[1]].append(m1)
        lad[m1].append(m2)
        lad[rt[2]].append(m2)
        bs = ladd(2)
        lad[m2].extend(bs)
        lbt.extend(bs)
    lt, ld = set(ltp) | set(lbt), set(lad) - (set(ltp) | set(lbt))
    lw = anc_wts(lad, ltp, ld)
    ld0, ld1 = {u for u in ld if lw[u] <= 2}, {u for u in ld if lw[u] > 2}
    dp1 = {}
    for u in sorted(ld1, reverse=True):
        dp1[u] = max((1 + dp1[v] for v in lad[u] if v in ld1), default=0)
    md1, c0l = max(dp1.values()), {v for rt in taps for v in rt}
    check(md1 < 4 and c0l <= ld0, "W_ladder")
    rl, cl = comp_edges(lad, lt), comp_edges(lad, lt | c0l)
    same((md1, max(lw[v] for v in c0l), rl, cl), (1, 2, 36, 30), "W_ladder")

    # Thm 2.2: Labeled W_bypass defeating C, C_hyb, and partial_in D_y^+
    br, bl = 5, 8
    ba, badd, bch, bfan, bm = new_graph()
    btp, fcols, bdg, bbt, scs = [], [], [], [], []
    for _ in range(2):
        hr = [bm(t2) for _ in range(2) for t2 in (badd(2),) if not btp.extend(t2)]
        gs = []
        for a, b in zip(bfan(hr[0], 4), bfan(hr[1], 4), strict=True):
            g = badd()
            ba[a].append(g)
            ba[b].append(g)
            gs.append(g)
        bdg.extend(gs)
        fcols.append(bm(gs))
    bus, but = badd(2)
    for col in fcols:
        ba[col].extend((bus, but))
    for _ in range(2):
        path = bch(bl, bus)[1:]
        bs = badd(2)
        ba[path[-1]].extend(bs)
        bbt.extend(bs)
        cm = bch(bl + 1, but)[-1]
        scs.append(cm)
        for sv, pv in zip(bfan(cm, bl), path, strict=True):
            ba[sv].append(pv)
        bfan(cm, 16)
    indeg = {v: 0 for v in ba}
    for vs in ba.values():
        for v in vs:
            indeg[v] += 1
    check(max(indeg.values()) <= 2, "indeg <= 2")
    bt, bd = set(btp) | set(bbt), set(ba) - (set(btp) | set(bbt))
    bw = anc_wts(ba, btp, bd)
    pars = {v: [] for v in ba}
    for u, vs in ba.items():
        if u in bd:
            for v in vs:
                pars[v].append(u)
    bdi = {v for v in bd if bw[v] > 2 and all(bw[p] <= 2 for p in pars[v])}
    same(bdi, set(bdg), "8 gates")
    urt = sum(1 for v, d in bfs_layers(ba, bus, set(ba))[0].items() if d <= br and v in bt)
    crt = tuple(sum(1 for v, d in bfs_layers(ba, cm, set(ba))[0].items() if d <= br and v in bt) for cm in scs)
    same((urt, crt), (0, (2, 2)), "Cap 3")
    uwt = sum(bw[v] for v, d in bfs_layers(ba, bus, bd)[0].items() if d <= 6)
    cwts = [sum(bw[v] for v, d in bfs_layers(ba, cm, bd)[0].items() if d <= 6) for cm in scs]
    cann = tuple(sum(len(bfs_layers(ba, cm, bd)[1].get(d, ())) for d in (7, 8)) for cm in scs)
    check(all(cw > uwt for cw in cwts), "scale order")
    same(cann, (0, 0), "empty annulus")
    direct = comp_edges(ba, bt)
    same(direct, 32, "32 bypass")
    return ((len(c71), i71, ih, t71, th), (md1, max(lw[v] for v in c0l), rl, cl),
            (len(bdi), urt, crt, uwt, cwts[0], direct))


def rm2_frege_stop():
    def erm2(x, y, z, m):
        return sum((x[2 * r] & x[2 * r + 1]) & (y[2 * r] & y[2 * r + 1]) & (z[2 * r] & z[2 * r + 1])
                   for r in range(m)) & 1

    lk = 0
    for a in product((0, 1), repeat=4):
        if not any(a):
            continue
        r = next(k for k in range(2) if a[2 * k] or a[2 * k + 1])
        xb, y1, par = 2 * r + (1 if a[2 * r] else 0), [int(k in (2 * r, 2 * r + 1)) for k in range(4)], 0
        for dx, dy, dz in product((0, 1), repeat=3):
            xv = [dx if k == xb else 0 for k in range(4)]
            xa = [u ^ v for u, v in zip(xv, a, strict=True)]
            yv, zv = (y1 if dy else [0] * 4), (y1 if dz else [0] * 4)
            par ^= erm2(xa, yv, zv, 2) ^ erm2(xv, yv, zv, 2)
        lk += par
    w6 = {tuple(1 if (sum(u * v for u, v in zip(a, x, strict=True)) & 1) == 0 else 2
                for x in product((0, 1), repeat=6)) for a in product((0, 1), repeat=6)}
    cm3 = {tuple(1 if (sum((x[2 * r] & x[2 * r + 1]) for r in range(3) if (sm >> r) & 1) & 1) == 0 else 2
                 for x in product((0, 1), repeat=6)) for sm in range(8)}
    nw, rk3 = len(cm3 - w6), rank3(list(cm3))
    same((lk, len(cm3), nw, rk3), (15, 8, 7, 8), "E_rm2 cols")

    for n in (0, 1, 2):
        same((1 + n + n * (n - 1) // 2) % 3, 1 if n % 2 == 0 else 2, "CV P(n)")
    e3 = sum(1 for x in product((0, 1), repeat=6)
             if ((1 + sum(u := (x[0] & x[1], x[2] & x[3], x[4] & x[5])) +
                  sum(u[i] * u[j] for i, j in combinations(range(3), 2))) % 3) != (1 if sum(u) % 2 == 0 else 2))
    e4 = sum(1 for x in product((0, 1), repeat=8)
             if ((1 + sum(u := (x[0] & x[1], x[2] & x[3], x[4] & x[5], x[6] & x[7])) +
                  sum(u[i] * u[j] for i, j in combinations(range(4), 2))) % 3) != (1 if sum(u) % 2 == 0 else 2))
    er3, er4 = Fraction(e3, 64), Fraction(e4, 256)
    g4 = Fraction(60, 16 ** 4) * er3 + Fraction(1, 16 ** 4) * er4
    same((er3, er4, g4), (Fraction(1, 64), Fraction(13, 256), Fraction(253, 16777216)), "pair CV")

    w8 = [[1 if (sum(u * v for u, v in zip(a, b, strict=True)) & 1) == 0 else 2
           for b in product((0, 1), repeat=3)] for a in product((0, 1), repeat=3)]
    w8r = rank3(w8)
    mrec = max(len(rs) * max(sum(1 for j in range(8) if all(w8[i][j] == s for i in rs)) for s in (1, 2))
               for rm in range(1, 256) for rs in ([i for i in range(8) if (rm >> i) & 1],))
    aff = sum(1 for f0, f1 in product(range(6), repeat=2)
              if (f0 + (f1 - f0) * 0) % 6 == f0 and (f0 + (f1 - f0) * 1) % 6 == f1)
    same((w8r, mrec, aff), (8, 8, 36), "Loop-4 Walsh")

    vrk = rank3([[x[i] for i in range(4)] + [x[i] & x[j] for i, j in combinations(range(4), 2)]
                 for x in product((0, 1), repeat=4)])
    np, lp = 1024, 10
    hc = max(k for k in range(1, np) if k * (k - 1) // 2 <= np)
    t1s = Fraction(np ** 3, lp)
    same((vrk, hc, 3 * hc, t1s), (10, 45, 135, Fraction(536870912, 5)), "Veronese")
    return ((lk, len(cm3), nw, rk3), (er3, er4, g4), (w8r, mrec, aff), (vrk, hc, 3 * hc, t1s))


def evidence():
    return dict(perm_alld=perm_alld(), hybrid=hybrid_peeling(), rm2_stop=rm2_frege_stop())


EXPECTED = {
    "perm_alld": (((4, 6), 1), (69, 57, 42, 105, 8), (5, 2, 56, 21, 0), (935, 425, 0, 300, 125, 5)),
    "hybrid": ((4, 16, 4, 20, 9), (1, 2, 36, 30), (8, 0, (2, 2), 104, 424, 32)),
    "rm2_stop": ((15, 8, 7, 8), (Fraction(1, 64), Fraction(13, 256), Fraction(253, 16777216)),
                 (8, 8, 36), (10, 45, 135, Fraction(536870912, 5))),
}


def data_checks():
    w = evidence()
    tests = {k: (lambda z, k=k: z[k] == EXPECTED[k]) for k in EXPECTED}
    corrupt = {}
    for lbl, key, pos, val in (
        ("zero-locus", "perm_alld", 0, ((4, 7), 1)),
        ("GL_3 pure", "perm_alld", 1, (69, 56, 42, 105, 8)),
        ("H_8 P_3", "perm_alld", 2, (5, 2, 55, 21, 0)),
        ("d=5 nw0", "perm_alld", 3, (935, 425, 1, 300, 125, 5)),
        ("W_antichain", "hybrid", 0, (4, 16, 16, 20, 20)),
        ("W_ladder", "hybrid", 1, (4, 2, 36, 30)),
        ("W_bypass", "hybrid", 2, (8, 0, (2, 2), 104, 424, 16)),
        ("E_rm2 leak", "rm2_stop", 0, (14, 8, 7, 8)),
        ("pair CV", "rm2_stop", 1, (Fraction(1, 64), Fraction(1, 16), Fraction(253, 16777216))),
        ("Loop-4 rect", "rm2_stop", 2, (8, 16, 36)),
        ("Veronese", "rm2_stop", 3, (9, 45, 135, Fraction(536870912, 5))),
    ):
        part = list(w[key])
        part[pos] = val
        corrupt[lbl] = key, {**w, key: tuple(part)}
    same(len(corrupt), 11, "corruptions")
    return w, tests, corrupt


def main():
    w, tests, corrupt = data_checks()
    for k, fn in tests.items():
        check(fn(w), k)
    for exp, cand in corrupt.values():
        same(next((k for k, fn in tests.items() if not fn(cand)), None), exp, "first failing")
    for k, v in w.items():
        print(k, v)
    print("targeted", len(corrupt))


if __name__ == "__main__":
    main()
