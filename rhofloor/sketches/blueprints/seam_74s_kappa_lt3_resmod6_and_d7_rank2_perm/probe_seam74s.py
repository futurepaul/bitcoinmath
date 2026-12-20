"""Exact finite diagnostics for Seam 74S. Zero floats, zero asserts."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations as comb, combinations_with_replacement as cwr, permutations as perms, product as prod


def check(c, msg):
    if not c:
        raise ValueError(msg)


def same(a, b, msg):
    if a != b:
        raise ValueError(f"{msg}: {a!r} != {b!r}")


def rank3(rows):
    pv = {}
    for raw in rows:
        r = [v % 3 for v in raw]
        for i, a in enumerate(r):
            if a:
                if i not in pv:
                    pv[i] = r if a == 1 else [(2 * x) % 3 for x in r]
                    break
                r[:] = [(x - a * y) % 3 for x, y in zip(r, pv[i])]
    return len(pv)


def inv3(mat):
    n = len(mat)
    a = [list(r) + [int(i == j) for j in range(n)] for i, r in enumerate(mat)]
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c]), None)
        if p is None:
            return None
        a[c], a[p] = a[p], a[c]
        if a[c][c] == 2:
            a[c] = [(2 * x) % 3 for x in a[c]]
        ac = a[c]
        for r in range(n):
            if r != c and a[r][c]:
                a[r] = [(x - y) % 3 for x, y in zip(a[r], ac)] if a[r][c] == 1 else [(x + y) % 3 for x, y in zip(a[r], ac)]
    return tuple(tuple(a[i][n + j] for j in range(n)) for i in range(n))


def mul_ext(poly, c):
    nx = {}
    for m, v in poly.items():
        for i, ci in enumerate(c):
            if ci and not (m & (1 << i)):
                nx[m + (1 << i)] = (nx.get(m + (1 << i), 0) + v * ci) % 3
    return {k: v for k, v in nx.items() if v}


def prod_ext(cols):
    p = {0: 1}
    for c in cols:
        p = mul_ext(p, c)
    return p


def pk_rows(cols, k):
    ms = [m for m in range(1 << len(cols[0])) if m.bit_count() == k]
    return ms, [[p.get(m, 0) for m in ms] for sub in comb(cols, k) for p in (prod_ext(sub),) if p]


def dim_p3_perp(bm):
    d = len(bm)
    ps = [(m, n) for m in range(d) for n in range(d) if m != n]
    pi, eqs = {p: i for i, p in enumerate(ps)}, []
    for a in range(d):
        for k in range(d):
            rw = [0] * len(ps)
            for m in range(d):
                if m != k:
                    rw[pi[(m, k)]] = (rw[pi[(m, k)]] + bm[m][a] * bm[m][a]) % 3
                    rw[pi[(k, m)]] = (rw[pi[(k, m)]] - bm[k][a] * bm[m][a]) % 3
            eqs.append(rw)
    return len(ps) - rank3(eqs)


GRAY6, _p = [], 0
for _i in range(1, 64):
    _g = _i ^ (_i >> 1)
    _d = _p ^ _g
    GRAY6.append((_d.bit_length() - 1, 1 if (_g & _d) else 2, 1 if (6 - _g.bit_count()) % 2 == 0 else 2))
    _p = _g


def has_nz_6minor(rm):
    for k0, k1, k2, k3, k4, k5 in comb(zip(*rm), 6):
        cs = (k0, k1, k2, k3, k4, k5)
        s0 = s1 = s2 = s3 = s4 = s5 = s6 = a0 = a1 = a2 = a3 = a4 = a5 = a6 = 0
        for c, m, sg in GRAY6:
            c0, c1, c2, c3, c4, c5, c6 = cs[c]
            s0, s1, s2, s3, s4, s5, s6 = (s0 + m * c0) % 3, (s1 + m * c1) % 3, (s2 + m * c2) % 3, (s3 + m * c3) % 3, (s4 + m * c4) % 3, (s5 + m * c5) % 3, (s6 + m * c6) % 3
            p1, q5 = s0 * s1, s6 * s5
            p2, q4 = p1 * s2, q5 * s4
            p3, q3 = p2 * s3, q4 * s3
            p4, q2 = p3 * s4, q3 * s2
            a0, a1, a2, a3, a4, a5, a6 = a0 + sg * q2 * s1, a1 + sg * s0 * q2, a2 + sg * p1 * q3, a3 + sg * p2 * q4, a4 + sg * p3 * q5, a5 + sg * p4 * s6, a6 + sg * p4 * s5
        if any(x % 3 for x in (a0, a1, a2, a3, a4, a5, a6)):
            return True
    return False


def bfs(adj, st, ok):
    dt, q, ly = {st: 0}, deque([st]), {}
    while q:
        u = q.popleft()
        ly.setdefault(dt[u], []).append(u)
        for v in adj[u]:
            if v in ok and v not in dt:
                dt[v] = dt[u] + 1
                q.append(v)
    return dt, ly


def cedges(adj, ts):
    out = []
    for t in ts:
        sn, q = set(), deque(adj[t])
        while q:
            u = q.popleft()
            if u not in sn:
                sn.add(u)
                if u in ts:
                    out.append((t, u))
                else:
                    q.extend(adj[u])
    return out


def mk_dag():
    adj, nx = {}, [0]

    def add(k=1):
        vs = [*range(nx[0], nx[0] + k)]
        nx[0] += k
        adj.update((v, []) for v in vs)
        return vs[0] if k == 1 else vs

    def chn(ln, hd):
        p = [hd, *add(ln)]
        for i in range(ln):
            adj[p[i]].append(p[i + 1])
        return p

    def fan(rt, w):
        cur = [rt]
        while len(cur) < w:
            nl = []
            for p in cur:
                ab = add(2)
                adj[p].extend(ab)
                nl.extend(ab)
            cur = nl
        return cur

    return adj, add, chn, fan


def peb_price(n, pars, tgs):
    pm = [sum(1 << p for p in ps) for ps in pars]

    def one(tg):
        bk, sn = [deque() for _ in range(n + 1)], {0}
        bk[0].append(0)
        for m in range(n + 1):
            while bk[m]:
                st = bk[m].popleft()
                if (st >> tg) & 1:
                    return m
                for v in range(n):
                    b = 1 << v
                    if (st & b) or (st & pm[v]) == pm[v]:
                        ns = st ^ b
                        if ns not in sn:
                            sn.add(ns)
                            bk[max(m, ns.bit_count())].append(ns)

    return max(one(t) for t in tgs)


def resmod6_cap5():
    ms, p, eg, ok = ((0, 1), (1, 2), (2, 3), (4,), ()), F(1, 4), F(0), 0
    for sm in range(64):
        ps = {i for i in range(6) if (sm >> i) & 1}
        ta = {v for v, mv in enumerate(ms) if set(mv) & ps}
        tg = {v for v, mv in enumerate(ms) if len(set(mv) & ps) >= 2}
        eg += (p ** len(ps)) * ((1 - p) ** (6 - len(ps))) * len(tg)
        tp = ta - tg
        cl = [{v for v in tp if y in ms[v]} for y in ps]
        ok += int(sum(len(c) for c in cl) == len(tp) and set().union(*cl) == tp)
    same((eg, ok), (F(3, 16), 64), "T_ge2")

    da, dadd, _, _ = mk_dag()
    tt, cs, l1, l2a, l2b = dadd(5)
    bh, bl0 = dadd(8), dadd(2)
    da[l1].extend(bh + [l2a, l2b])
    for u, v in ((cs, l1), (tt, l2a), (tt, l2b), (l2a, bl0[0]), (l2b, bl0[1])):
        da[u].append(v)
    dts = {tt, *bh, *bl0}
    dds = set(da) - dts
    t0 = bfs(da, tt, dds)[0]
    wa = {u: int(u in t0) for u in dds}
    mu = {u: wa[u] + len({w for s, w in cedges(da, {*dts, u}) if s == u and w in dts}) + 2 for u in dds}
    _, dly = bfs(da, cs, dds)
    ch = set(dly[min((1, 2), key=lambda d: (len(dly[d]), sum(wa[v] for v in dly[d]), d))])
    cm = set(dly[min((1, 2), key=lambda d: (sum(mu[v] for v in dly[d]), d))])
    th, tm = len(cedges(da, {*dts, *ch})), len(cedges(da, {*dts, *cm}))
    same((th, tm), (12, 4), "C_mu")

    pc = [()] * 3 + [(0, 1, 2)] * 3 + [(3, 4, 5)] * 3
    ph = [()] * 3 + [(0, 1, 2)] + [(3,)] * 3 + [(4, 5, 6)] + [(7,)] * 3
    hst = (sum(map(len, pc)), sum(map(len, ph)), peb_price(9, pc, (6, 7, 8)), peb_price(11, ph, (8, 9, 10)))
    same(hst, (18, 12, 6, 4), "hub peb")

    ua, uadd, uch, ufan = mk_dag()
    utp, ubt, mgs, urs, c1s, c2s, ends = [], [], [], [], [], [], [[], [], [], []]

    def brn(src, fl, dw, out):
        sp, c = uch(8, src)[1:], uch(8, fl)[-1]
        out.append(c)
        for sv, pv in zip(ufan(c, 8), sp):
            ua[sv].append(pv)
        ufan(c, dw)
        uch(8, c)
        return sp[-1]

    for _ in range(2):
        tp, (ur, ufd) = uadd(2), uadd(2)
        utp.extend(tp)
        for t in tp:
            ua[t].extend((ur, ufd))
        urs.append(ur)
        fls = iter(ufan(ufd, 8))
        for a in range(2):
            e1 = brn(ur, next(fls), 32, c1s)
            for b in range(2):
                ends[2 * a + b].append(brn(e1, next(fls), 128, c2s))
    for e0, e1 in ends:
        mg, bs = uadd(), uadd(2)
        ua[e0].append(mg)
        ua[e1].append(mg)
        ua[mg].extend(bs)
        mgs.append(mg)
        ubt.extend(bs)
    ind = {v: 0 for v in ua}
    for vs in ua.values():
        for v in vs:
            ind[v] += 1
    same(max(ind.values()), 2, "indeg")
    uts = {*utp, *ubt}
    uds = set(ua) - uts
    rts = [bfs(ua, t, uds)[0] for t in utp]
    c3u = max(sum(d <= 6 and v in uts for v, d in bfs(ua, u, set(ua))[0].items()) for u in urs + c1s)
    c32 = tuple(sorted({sum(d <= 6 and v in uts for v, d in bfs(ua, c, set(ua))[0].items()) for c in c2s}))
    d1z = {u for u in uds if sum(u in rt for rt in rts) > 2}
    same((c3u, c32, d1z), (0, (2,), set(mgs)), "Cap 3 & D1")
    b7 = [tuple(sorted({sum(d <= 7 for d in bfs(ua, v, uds)[0].values()) for v in g})) for g in (urs, c1s, c2s)]
    same(b7, [(15,), (98,), (285,)], "scales")
    rem, cut = set(uds) - d1z, set()
    for c in c2s + c1s:
        ann = set(bfs(ua, c, rem)[1].get(8, ()))
        same(len(ann), 1, "tail")
        cut.update(ann)
        rem -= ann
        rem -= set(bfs(ua, c, rem)[0])
    dbp = sum(t in utp and w in ubt for t, w in cedges(ua, {*uts, *cut}))
    same((len(cut), len(d1z), dbp), (12, 4, 32), "bypass")
    return ((eg, ok, th, tm, hst), (c3u, c32[0], (b7[0][0], b7[1][0], b7[2][0]), len(cut), dbp))


def norm_row(r):
    for x in r:
        if x:
            return r if x == 1 else tuple((2 * v) % 3 for v in r)
    return r


def fast_rank2_slice(d1, d2, k1, k2):
    k12 = 7 - k1 - k2
    mkg = lambda d, k: [(p, s) for p in perms(range(d)) for s in (prod((1, 2), repeat=d) if k == 0 else [(1,) * d, (2,) * d])]
    act = lambda g, r, n: norm_row(tuple((r[g[0][i]] * g[1][i]) % 3 for i in range(n)))

    def orbs(d, k, gp):
        if k == 0:
            return [()]
        pl = [(1,) + r for r in prod((1, 2), repeat=d - 1) if r != (1,) * (d - 1)]
        return sorted({min(tuple(sorted(act(g, r, d) for r in (((1,) * d,) + ck))) for g in gp) for ck in comb(pl, k - 1)})

    def gen(mk, st, ck):
        if ck == 0:
            yield ()
            return
        rm, obs = mk, []
        while rm:
            rp, om = (rm & -rm).bit_length() - 1, 0
            for mp in st:
                om |= 1 << mp[rp]
            obs.append((rp, om & mk))
            rm &= ~(om & mk)
        for i, (rp, om) in enumerate(obs):
            al = om & ~((1 << (rp + 1)) - 1)
            for _, o2 in obs[i + 1:]:
                al += o2
            if al.bit_count() >= ck - 1:
                if ck == 1:
                    yield (rp,)
                else:
                    for sb in gen(al, [mp for mp in st if mp[rp] == rp], ck - 1):
                        yield (rp,) + sb

    g1, g2, kv = mkg(d1, k1), mkg(d2, k2), [(1,) + r for r in prod((1, 2), repeat=6)]
    vi, ic, pz = {v: i for i, v in enumerate(kv)}, 0, 0
    for c1 in orbs(d1, k1, g1):
        s1, f1 = [g for g in g1 if tuple(sorted(act(g, r, d1) for r in c1)) == c1], tuple(r + (0,) * d2 for r in c1)
        for c2 in orbs(d2, k2, g2):
            s2, bs = [g for g in g2 if tuple(sorted(act(g, r, d2) for r in c2)) == c2], f1 + tuple((0,) * d1 + r for r in c2)
            atb = list({tuple(vi[tuple(((r[p1[i]] * u1[i]) * fl) % 3 for i in range(d1)) + tuple(((r[d1 + p2[j]] * u2[j]) * fl) % 3 for j in range(d2))]
                              for r in kv for fl in ((1 if (r[p1[0]] * u1[0]) % 3 == 1 else 2),)) for p1, u1 in s1 for p2, u2 in s2})
            for ix in gen((1 << 64) - 1, atb, k12):
                rm = inv3(bs + tuple(kv[i] for i in ix))
                if rm is not None:
                    ic += 1
                    pz += int(not has_nz_6minor(rm))
    return ic, pz


def perm7_rank2():
    dec = lambda s: tuple(tuple(int(c) for c in w) for w in s.split())
    bts = (
        (2, 5, 0, 2, dec("0011111 0012121 1111111 1111112 1111121 1111211 1211111")),
        (2, 5, 1, 3, dec("1100000 0011111 0012121 0011221 1212212 1121122 1222111")),
        (2, 5, 0, 4, dec("0012111 0011211 0011121 0011112 1111111 1211111 1122222")),
        (3, 4, 0, 2, dec("0001111 0001212 1111111 1111112 1111121 1121111 1211111")),
        (3, 4, 1, 2, dec("1110000 0001111 0001212 1111112 1111121 1121111 1211111")),
        (3, 4, 2, 3, dec("1110000 1120000 0001111 0001212 0001122 1211221 1222121")),
    )
    p3v, uv = [], lambda i: [int(t == i) for t in range(35)]
    for d1, d2, k1, k2, bm in bts:
        rm, ap, kj2 = inv3(bm), dim_p3_perp(bm), [r[d1:] for r in bm[k1 + k2:]]
        check(rm is not None, "inv B")
        same(ap, k1 * (d2 - 1) + k2 * (d1 - 1) if (k1 and k2) else (k2 - 1) * d1 + len(kj2) - rank3(kj2), "P_3^perp")
        p3v.append(ap)
        m3s, r3 = pk_rows([*zip(*rm)], 3)
        rk3 = rank3(r3)
        same(rank3(r3 + [uv(i) for i, m in enumerate(m3s) if not (m & ((1 << d1) - 1))]), rk3, "A3_J2")
        if d1 >= 3:
            same(rank3(r3 + [uv(i) for i, m in enumerate(m3s) if (m & 7) == 7]), rk3, "A3_J1")
    k12_1 = dec("1111111 1211111 1122222")
    r1i = r1z = 0
    for ck2 in comb([(0, 0, 1) + r for r in prod((1, 2), repeat=4)], 4):
        rm = inv3(ck2 + k12_1)
        if rm is not None:
            r1i += 1
            r1z += int(not has_nz_6minor(rm))
    same((tuple(p3v), r1i, r1z), ((3, 7, 8, 5, 7, 12), 935, 0), "Thm 2.1")

    v5 = [v for v in prod((0, 1, 2), repeat=5) if any(v) and next(x for x in v if x) == 1]
    d3h = {4: 0, 5: 0, 6: 0}
    for w0 in range(1, 6):
        c0 = (1,) * w0 + (0,) * (5 - w0)
        cd1 = [v for v in v5 if sum(map(bool, v)) >= w0 and v != c0]
        pa, pb, sb = [*perms(range(w0))], [*perms(range(w0, 5))], [*prod((1, 2), repeat=5 - w0)]
        sn, rps = set(), []
        for v in cd1:
            bt = min(norm_row(tuple([v[i] for i in a] + [(v[b[j]] * s[j]) % 3 for j in range(5 - w0)])) for a in pa for b in pb for s in sb)
            if bt not in sn:
                sn.add(bt)
                rps.append(v)
        for c1 in rps:
            p01 = prod_ext((c0, c1))
            for i2, c2 in enumerate(cd1):
                if rank3((c0, c1, c2)) == 3:
                    p012 = mul_ext(p01, c2)
                    v3 = [c3 for c3 in cd1[i2 + 1:] if not mul_ext(p012, c3) and rank3((c0, c1, c2, c3)) == 4]
                    for ai, c3 in enumerate(v3):
                        p13, p23, q23 = mul_ext(p01, c3), prod_ext((c0, c2, c3)), prod_ext((c1, c2, c3))
                        for c4 in v3[ai + 1:]:
                            if not (mul_ext(p13, c4) or mul_ext(p23, c4) or mul_ext(q23, c4)) and rank3((c0, c1, c2, c3, c4)) == 5:
                                d3h[rank3(pk_rows((c0, c1, c2, c3, c4), 3)[1])] += 1
    d3t = (0, d3h[4], d3h[5], d3h[6])
    same(d3t, (0, 412, 408, 34), "GL_5")

    pl3 = [(0, 0, 0)] + [v for v in prod((0, 1, 2), repeat=3) if any(v) and next(x for x in v if x) == 1]
    ct = c25 = c34 = c4 = 0
    for ms in cwr(range(14), 7):
        cs = [pl3[i] for i in ms]
        if rank3([*zip(*cs)]) == 3 and not any(prod_ext((cs[a], cs[b], cs[c])) for a, b, c in comb(range(7), 3)):
            ct += 1
            if any(sum(not c[r1] and not c[r2] for c in cs) >= 5 for r1, r2 in comb(range(3), 2)):
                c25 += 1
            elif sum(c == (0, 0, 0) for c in cs) == 4:
                c34 += 1
            else:
                c4 += 1
                check(sum(c != (0, 0, 0) for c in cs) == 4 and any(sum(bool(c[r]) for c in cs) == 2 for r in range(3)), "nz4")
    q02, q12 = prod_ext(((1, 1, 1), (0, 1, 1))), prod_ext(((1, 2, 2), (0, 1, 1)))
    rkq = rank3([[q02.get(m, 0) for m in (3, 5, 6)], [q12.get(m, 0) for m in (3, 5, 6)]])
    v4n = [v for v in prod((0, 1, 2), repeat=4) if sum(map(bool, v)) >= 2 and next(x for x in v if x) == 1]
    v4a, t4t, t4e = [*prod((0, 1, 2), repeat=4)], 0, 0
    for c4a, c5, c6 in comb(v4n, 3):
        p01 = prod_ext((c4a, c5))
        if not mul_ext(p01, c6) and rank3((c4a, c5, c6)) == 3:
            t4t += 1
            p2s = (p01, prod_ext((c4a, c6)), prod_ext((c5, c6)))
            ann = [u for u in v4a if all(not mul_ext(p, u) for p in p2s)]
            if rank3([c4a, c5, c6] + ann) == 4:
                t4e += 1
                same((len(ann), sum(all(u[r] == 0 for u in ann) for r in range(4))), (3, 2), "ann")
    same((ct, c25, c34, c4, rkq, t4t, t4e), (186, 135, 42, 9, 2, 348, 12), "(3,4) S")

    slr = tuple(fast_rank2_slice(*sl) for sl in ((2, 5, 1, 4), (3, 4, 2, 3), (3, 4, 2, 2), (3, 4, 1, 3), (3, 4, 2, 1), (3, 4, 0, 3)))
    invs, p6s = tuple(r[0] for r in slr), sum(r[1] for r in slr)
    same((invs, p6s), ((1316, 240, 1491, 1676, 3939, 9008), 0), "6 slices")
    return ((tuple(p3v), r1i, r1z), (d3t, (ct, c25, c34, c4, rkq, t4t, t4e)), (invs, p6s))


def readonce_frege_stop():
    def i01(fn, qs):
        n, p1, inf = len(qs), F(0), F(0)
        for x in prod((0, 1), repeat=n):
            wx = F(1)
            for xi, qi in zip(x, qs):
                wx *= qi if xi else (1 - qi)
            if fn(x):
                p1 += wx
                for i in range(n):
                    if not fn(x[:i] + (1 - x[i],) + x[i + 1:]):
                        inf += wx * ((1 - qs[i]) if x[i] else qs[i])
        return p1, inf

    pe, ie = i01(lambda z: (sum(z[2 * r] & z[2 * r + 1] for r in range(4)) & 1), [F(1, 2)] * 8)
    exe = 4 * (ie ** 3) - 8 * ((pe * (1 - pe)) ** 2)
    rk16 = rank3([[1 if (sum(u * v for u, v in zip(a, b)) & 1) == 0 else 2 for b in prod((0, 1), repeat=4)] for a in prod((0, 1), repeat=4)])
    same((pe, ie, exe, rk16), (F(15, 32), F(1), F(459263, 131072), 16), "RO Walsh")

    infs, slks = [], []
    for q in (F(1, 2), F(3, 4)):
        pg, ig = i01(lambda z: int(any(z[2 * r] & z[2 * r + 1] for r in range(4))), [q] * 8)
        infs.append(ig)
        slks.append(8 * ((pg * (1 - pg)) ** 2) - 4 * (ig ** 3))
    same(tuple(slks), (F(39687489, 536870912), F(15266965107473793, 2305843009213693952)), "RO slack")
    mc0 = min(len(sb) for k in range(1, 9) for sb in comb(range(8), k)
              if all(not any(z[2 * r] & z[2 * r + 1] for r in range(4)) for z in prod((0, 1), repeat=8) if all(z[i] == 0 for i in sb)))
    _, ior2 = i01(lambda z: z[0] | z[1], [F(1, 2), F(1, 2)])
    same((infs[0], infs[1], mc0, ior2), (F(27, 64), F(3087, 32768), 4, F(1, 4)), "RO DNF")

    pp3, ip3 = i01(lambda z: (z[0] ^ z[1] ^ z[2]), [F(1, 2)] * 3)
    exp3 = 4 * (ip3 ** 3) - 12 * ((pp3 * (1 - pp3)) ** 2)
    same((pp3, ip3, exp3), (F(1, 2), F(3, 4), F(15, 16)), "PAR_3")
    return ((pe, ie, exe, rk16), (infs[0], infs[1], mc0, ior2), (pp3, ip3, exp3))


def evidence():
    return dict(resmod6=resmod6_cap5(), perm7=perm7_rank2(), ro_stop=readonce_frege_stop())


EXPECTED = {
    "resmod6": ((F(3, 16), 64, 12, 4, (18, 12, 6, 4)), (0, 2, (15, 98, 285), 12, 32)),
    "perm7": (((3, 7, 8, 5, 7, 12), 935, 0), ((0, 412, 408, 34), (186, 135, 42, 9, 2, 348, 12)), ((1316, 240, 1491, 1676, 3939, 9008), 0)),
    "ro_stop": ((F(15, 32), F(1), F(459263, 131072), 16), (F(27, 64), F(3087, 32768), 4, F(1, 4)), (F(1, 2), F(3, 4), F(15, 16))),
}


def data_checks():
    w = evidence()
    tests = {k: (lambda z, k=k: z[k] == EXPECTED[k]) for k in EXPECTED}
    corrupt = {}
    for lbl, key, pos, sb, val in (
        ("C_mu bidir", "resmod6", 0, 3, 12),
        ("W_unif bypass", "resmod6", 1, 4, 16),
        ("rank2 P_3^perp", "perm7", 0, 2, 1),
        ("GL_5 & (3,4) S", "perm7", 1, 0, (1, 412, 408, 34)),
        ("6 slices P_6", "perm7", 2, 1, 1),
        ("RO Walsh I_01", "ro_stop", 0, 1, F(1, 2)),
        ("RO 0-cert", "ro_stop", 1, 2, 2),
        ("PAR_3 excess", "ro_stop", 2, 2, F(0)),
    ):
        pt, sp = list(w[key]), list(w[key][pos])
        sp[sb] = val
        pt[pos] = tuple(sp)
        corrupt[lbl] = key, {**w, key: tuple(pt)}
    same(len(corrupt), 8, "corruptions")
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
