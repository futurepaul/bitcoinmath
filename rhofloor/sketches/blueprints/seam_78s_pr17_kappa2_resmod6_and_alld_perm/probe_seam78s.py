"""Exact finite diagnostics for Seam 78S v2 (zero floats, zero asserts)."""
from collections import deque
from fractions import Fraction as F
from itertools import combinations as cb, product as pr
from math import comb

def check(c, m):
  if not c:
    raise RuntimeError(m)

def same(a, b, m):
  if a != b:
    raise RuntimeError(f"{m}:{a!r}!={b!r}")

def rk(rows, p=0):
  pv = {}
  for raw in rows:
    r = [v % p for v in raw] if p else [F(v) for v in raw]
    for i, a in enumerate(r):
      if a:
        if i not in pv:
          iv = pow(a, p - 2, p) if p else F(1, 1) / a
          pv[i] = [(iv * x) % p if p else x * iv for x in r]
          break
        r[:] = [(x - a * y) % p if p else x - a * y for x, y in zip(r, pv[i])]
  return len(pv)

def inv3(m):
  d = len(m)
  g = [[v % 3 for v in m[i]] + [int(i == j) for j in range(d)] for i in range(d)]
  for c in range(d):
    p = next(r for r in range(c, d) if g[r][c])
    g[c], g[p] = g[p], g[c]
    iv = g[c][c]
    g[c] = [(x * iv) % 3 for x in g[c]]
    for r in range(d):
      if r != c and g[r][c]:
        f = g[r][c]
        g[r] = [(g[r][j] - f * g[c][j]) % 3 for j in range(2 * d)]
  return [r[d:] for r in g]

def perm_z(m):
  d, dp = len(m), {0: 1}
  for c in range(d):
    nx = {}
    for ms, v in dp.items():
      for r in range(d):
        b = 1 << r
        if not (ms & b):
          w = v * m[r][c]
          if w:
            nm = ms + b
            nx[nm] = nx.get(nm, 0) + w
    dp = nx
  return dp.get((1 << d) - 1, 0)

def mk_mod(m, k, p=0):
  s = list(cb(range(len(m)), k))
  f = lambda u, i: perm_z([[m[a][b] for b in i] for a in u])
  return [[f(u, i) % p if p else f(u, i) for i in s] for u in s]

def bmat(r, s, k):
  d = len(r)
  si, sj = list(cb(range(d), k)), list(cb(range(d), d - k))
  return [[perm_z([[r[a][m] for m in ii] + [s[a][n] for n in jj] for a in range(d)]) % 3 for jj in sj] for ii in si]

def prds(adj, nds=None):
  ns = adj if nds is None else nds
  return {v: [u for u in ns if v in adj[u]] for v in ns}

def comp_edges(adj, alw, tms):
  out = set()
  for s in sorted(tms.intersection(alw)):
    sn, q = set(), deque(adj[s])
    while q:
      u = q.popleft()
      if u in alw and u not in sn:
        sn.add(u)
        if u in tms:
          out.add((s, u))
        else:
          q.extend(adj[u])
  return out

def dfs_sched(ps, tgt):
  ops = []
  def rec(u, hd):
    if u in hd:
      return
    lc = set(hd)
    for p in ps[u]:
      rec(p, lc)
      lc.add(p)
    ops.append(("P", u))
    for p in ps[u]:
      if p not in hd:
        ops.append(("E", p))
  rec(tgt, set())
  return ops

def replay_peb(ps, ops, pm=()):
  pb, pk = set(pm), len(pm)
  for k, v in ops:
    if k == "P":
      for p in ps[v]:
        check(p in pb, "par")
      pb.add(v)
      pk = max(pk, len(pb))
    elif v not in pm:
      pb.discard(v)
  return pk, pb

def opt_peb(ps, tgt):
  ns = sorted(ps)
  ix = {v: i for i, v in enumerate(ns)}
  pm = [sum(1 << ix[p] for p in ps[v]) for v in ns]
  ti, n = ix[tgt], len(ns)
  for cap in range(1, n + 1):
    sn, q = {0}, deque([0])
    while q:
      m = q.popleft()
      if (m >> ti) & 1:
        return cap
      nx = [m - (1 << i) for i in range(n) if m & (1 << i)]
      if m.bit_count() < cap:
        nx.extend(m + (1 << i) for i in range(n) if not (m & (1 << i)) and (m & pm[i]) == pm[i])
      for nm in nx:
        if nm not in sn:
          sn.add(nm)
          q.append(nm)
  raise RuntimeError("peb")

def audit_pr17():
  l0 = set(range(1, 16))
  dd = {0: {*range(1, 8), 16}, 1: {*range(1, 6), 8, 9, 17}, 2: {*range(1, 6), 10, 11}, 3: {*range(2, 7), 8, 12, 14}, 4: {*range(2, 7), 9, 13, 15}, 5: {2, 6, 7, 8, 9, 14, 15}, 6: {16}}
  af0 = {v: ds & l0 for v, ds in dd.items()}
  w0 = {v for v in dd if len(af0[v]) > 5}
  same((tuple(len(af0[v]) for v in range(7)), w0), ((7, 7, 7, 8, 8, 7, 0), {*range(6)}), "b1_w0")
  bt, l1 = {1}, l0 - {1, 14, 15}
  w1 = {v for v in dd if not (dd[v] & bt) and len(dd[v] & l1) > 5}
  same((l1.issubset(l0), w1.issubset(w0), w1, len(dd[6] & l1)), (True, True, {3, 4}, 0), "b1_w1")
  lv1 = {t: af0[t] & l1 for t in w1}
  for t in w1:
    same(dd[t] & l1, lv1[t], "b1_inv")
  mhit = max(sum(y in lv1[z] for z in w1) for y in lv1[3])
  same((len(lv1[3]), len(lv1[4]), len(lv1[3] - lv1[4]), mhit), (7, 7, 2, 2), "b1_w")
  b1 = (len(w1), len(lv1[3]), len(lv1[3] - lv1[4]), mhit)

  adj = {0: [1, 3], 1: [2, 3], 2: [4, 5], 3: [4, 6], 4: [5, 7], 5: [6, 8], 6: [7, 9], 7: [8, 10], 8: [9], 9: [10], 10: []}
  nds, ps = set(adj), prds(adj)
  tset, gmc = {0, 4, 9}, nds - {3, 6}
  sp = prds(adj, gmc)
  p0 = max(replay_peb(sp, dfs_sched(sp, v))[0] for v in gmc)
  op0, opg = max(opt_peb(sp, v) for v in gmc), max(opt_peb(ps, v) for v in nds)
  pm, spk = set(), 0
  for ci in (3, 6):
    hd = set(pm)
    for p in ps[ci]:
      if p not in pm:
        spk = max(spk, replay_peb(ps, dfs_sched(sp, p), hd)[0])
        hd.add(p)
    for p in ps[ci]:
      check(p in hd, "b2_rdy")
    spk = max(spk, len(hd) + 1)
    pm.add(ci)
  pkf, pebf = replay_peb(ps, dfs_sched(sp, 10), pm)
  spk = max(spk, pkf)
  ech, echp = comp_edges(adj, gmc, tset), comp_edges(adj, gmc - {9}, tset - {9})
  same((max(len(x) for x in ps.values()), 10 in pebf, p0, spk, op0, opg, echp.issubset(ech), len(ech), len(echp)), (2, True, 4, 6, 3, 4, True, 3, 1), "b2")
  same((tuple(int((2 + a) ** b > (2 + b) ** a) for a, b in ((1, 2), (2, 5), (5, 16), (16, 32))), 16 // 16, 65536 // 4096), ((1, 1, 1, 1), 1, 16), "b2_xl")
  b2 = ((p0, spk), (op0, opg), len(ech), len(echp))

  tau = 3 * 512 * 144
  sqa = 8 * tau
  av, k0 = sqa * sqa, 3 * 512 * 64 * 144 * 18432 // 16
  same((int(F(11, 10) ** 10), k0 // (10000 * 117 ** 3), k0 // (10000 * 118 ** 3)), (2, 1, 0), "b3_th")
  kms = []
  for c0, ke in ((1, 34), (100, 41)):
    ep, lv = F(1, 100 * c0 * sqa), 1 << (2 * ke)
    same((100 * c0 * sqa * ep, av * ep * ep, int(1 / (300 * c0 * ep)), int(1 / (100 * c0 * av * ep * ep))), (F(1, 1), F(1, 10000 * c0 * c0), sqa // 3, 100 * c0), "b3_cp")
    same(((1 << ke) // ((2 * ke + 1) * 100 * c0 * sqa), (1 << (ke - 1)) // ((2 * ke - 1) * 100 * c0 * sqa), lv // (118 * 100 * c0) > 0, (192 * (1 << ke) * 16384) // (4096 * lv ** 12)), (1, 0, True, 0), "b3_ht")
    kms.append(ke)
  for b, e in ((32768, (3356, 4096, 2, 2730)), (65536, (7224, 8192, 4, 5461))):
    same((2 * (b // 36 + (b // 9216) * 256), b // 8, b // 16384, b // 12), e, "b3_sc")
  return (b1, b2, (tau, k0, tuple(kms)))

def audit_k2():
  adj, al, nx = {}, {}, 0
  for ci in range(4):
    cr, sv, tv = {ci * 10 + j for j in range(6)}, ci * 10 + 6, ci * 10 + 7
    s, u0, u1, u2, m, h, sp, d0, d1, d2 = range(nx, nx + 10)
    nx += 10
    adj.update({s: [u0, u1, u2], u0: [m], u1: [m], u2: [h], m: [h], h: [sp, d2], sp: [d0, d1], d0: [], d1: [], d2: []})
    for v in (s, m, h, sp):
      al[v] = {*cr, sv}
    for v in (u0, u1, u2, d0, d1, d2):
      al[v] = {*cr, tv}
  cpr = prds(adj)
  cm = {v: set().union(*(al[u] - al[v] for u in p)) for v, p in cpr.items()}
  psmp, palt = {ci * 10 + o for ci in range(4) for o in (0, 6)}, {ci * 10 for ci in range(4)}
  tms = {v for v in adj if cm[v] & psmp}
  far0 = sum(len(al[x] - al[z]) > 1 for x in tms for z in adj if x // 10 == z // 10)
  tfreq = max(sum(y in al[t] for t in tms) for y in set().union(*al.values()))
  ec = comp_edges(adj, set(adj), tms)
  c0p, c9p = prds(adj, range(10)), prds(adj, range(1, 10))
  c0o, c9o = max(opt_peb(c0p, v) for v in range(10)), tuple(opt_peb(c9p, v) for v in range(1, 10))
  c9d = max(replay_peb(c9p, dfs_sched(c9p, v))[0] for v in range(1, 10))
  same((max(len(p) for p in cpr.values()), min(len(s) for s in al.values()), max(len(al[u] - al[v]) for u, vs in adj.items() for v in vs)), (2, 7, 1), "cl_i")
  same((len(tms), sum(not (al[v] & psmp) for v in adj), sum(bool(cm[v] & palt) for v in adj), sum(not (al[v] & palt) for v in adj), c9o, c9d), (24, 0, 0, 0, (1, 1, 1, 3, 3, 3, 3, 3, 3), 4), "cl_m")
  same((len(ec), tfreq, far0, c0o), (36, 6, 0, 3), "cl_s")

  ia = {v: [] for v in range(20)}
  for u in range(1, 8):
    ia[2 * (u - 1)].append(2 * (u - 1) + 1)
    if u >= 2:
      ia[2 * (u - 1) + 1].append(2 * ((u >> 1) - 1))
  ia[1].append(18)
  for i, lf in enumerate(range(4, 8)):
    ia[14 + i].append(2 * (lf - 1))
  ia[19] = [14, 15, 16, 17]
  dep, fr = {19: -1}, [19]
  for d in range(8):
    fr = [v for u in fr for v in ia[u]]
    for v in fr:
      dep[v] = d
  il = {v: set(range(dep[v], dep[v] + 9)) for v in ia}
  im = {v: set().union(*(il[u] - il[v] for u in p)) for v, p in prds(ia).items()}
  pinv = {-1, 6, 7}
  itms = {v for v in ia if im[v] & pinv}
  same((itms, sum(not (il[v] & pinv) for v in ia), min(len(s) for s in il.values()), max(len(il[u] - il[v]) for u, vs in ia.items() for v in vs)), ({14, 15, 16, 17, 18}, 0, 9, 1), "inv_i")
  cdel, ftot = set(), 0
  for x in range(14, 18):
    rch, fr = {x}, [x]
    for _ in range(7):
      fr = [v for u in fr for v in ia[u] if v not in itms]
      rch.update(fr)
    mid = [z for z in rch if 1 < len(il[x] - il[z]) <= 4]
    ftot += len(mid)
    ann = [[z for z in mid if len(il[x] - il[z]) == 2 + j] for j in range(3)]
    best = min(ann, key=len)
    same((len(rch), sum(len(a) for a in ann), 3 * len(best)), (7, len(mid), len(mid)), "inv_a")
    cdel.update(best)
  eci = comp_edges(ia, set(ia) - cdel, itms)
  fari = sum(len(il[u] - il[v]) > 4 for u, v in eci)
  same((ftot, len(cdel), len(eci), fari), (12, 4, 0, 0), "inv_c")
  return ((len(ec), tfreq, far0, c0o), (ftot, len(cdel), len(eci), fari))

def prof_f3_q(mat):
  d = len(mat)
  pf, dq, dr = [1], [1], [0]
  sb = [list(cb(range(d), k)) for k in range(d + 1)]
  ix = [{t: i for i, t in enumerate(sb[k])} for k in range(d + 1)]
  ql = [{(a, b): (2 * mat[a][m] * mat[b][m]) % 3 for a, b in sb[2] if (mat[a][m] * mat[b][m]) % 3} for m in range(d)]
  for k in range(1, d + 1):
    pf.append(rk(mk_mod(mat, k, 3), 3))
    if k == 1:
      dr.append(0)
      dq.append(d)
    else:
      rw = []
      for q in ql:
        for t in sb[k - 2]:
          ts, r, nz = set(t), [0] * len(sb[k]), False
          for (a, b), v in q.items():
            if a not in ts and b not in ts:
              ii = ix[k][tuple(sorted(t + (a, b)))]
              r[ii] = (r[ii] + v) % 3
              nz = True
          if nz:
            rw.append(r)
      rv = rk(rw, 3)
      dr.append(rv)
      dq.append(len(sb[k]) - rv)
  return tuple(pf), tuple(dq), tuple(dr)

def blk_diag(blks):
  tot, out, off = sum(len(b) for b in blks), [], 0
  for b in blks:
    m = len(b)
    for r in b:
      out.append([0] * off + list(r) + [0] * (tot - off - m))
    off += m
  return out

def cs_poly(s):
  rm = [comb(s, j) - int(s // 2 <= j <= (s + 1) // 2) for j in range(s + 1)]
  q = []
  for i in range(s - 1):
    c = rm[i]
    q.append(c)
    for o in (0, 1, 2):
      rm[i + o] -= c
  same((rm[-2], rm[-1]), (0, 0), "cs_x")
  return tuple(q)

def audit_perm():
  h2, m3s = [[1, 1], [1, 2]], [[0, 1, 1], [1, 0, 1], [1, 1, 1]]
  h2i1, h22 = blk_diag((h2, [[1]])), blk_diag((h2, h2))
  h4 = [[1, 1, 1, 1], [1, 1, 2, 2], [1, 2, 1, 2], [1, 2, 2, 1]]
  m6s, h23 = blk_diag((m3s, m3s)), blk_diag((h2, h2, h2))

  i2 = []
  for mt in (h22, h4, h2i1, m3s):
    d, bm = len(mt), inv3(mt)
    pf, dq, dr = prof_f3_q(mt)
    r2, rb2 = dr[2], rk([[(x * x) % 3 for x in r] for r in bm], 3)
    same((pf[0], dq[0], pf[2] + r2 - comb(d, 2)), (1, 1, rb2 - (d - r2)), "p2r2")
    i2.append(rb2 - (d - r2))
    m2r, m2b = mk_mod(mt, 2, 3), mk_mod(bm, 2, 3)
    nc = len(m2r)
    e2 = [[((1 if i == j else 0) - sum(m2r[i][t] * m2b[t][j] for t in range(nc))) % 3 for j in range(nc)] for i in range(nc)]
    r2b = [[(2 * mt[a][m] * mt[b][m]) % 3 for a, b in cb(range(d), 2)] for m in range(d)]
    same(rk(r2b + [[e2[i][j] for i in range(nc)] for j in range(nc)], 3), r2, "e2r2")
    for t in (F(1, 2), F(1, 1), F(2, 1)):
      lp, lq = sum(pf[k] * t ** k for k in range(d + 1)), sum(dq[k] * t ** k for k in range(d + 1))
      check(lp >= lq, "t3_pq")
      check(lq >= (1 + t) ** d * ((1 + t) / (1 + t + t * t)) ** r2, "t3_fl")
  same((F(4, 3) ** 2 * F(3, 2), 49 - 45, rk([[0, 1]], 2), tuple(i2)), (F(8, 3), 4, 1, (0, 0, 0, 3)), "gtphi")
  same((1618034 ** 2 // (1618034 * 10 ** 6 + 10 ** 12), 1618033 ** 2 // (1618033 * 10 ** 6 + 10 ** 12), (10 ** 6) ** 400 * 2 ** 609 // (1618034 ** 400 * 3 ** 209), (10 ** 6) ** 1000 * 2 ** 1523 // (1618033 ** 1000 * 3 ** 523), 2 ** 1354 // 3 ** 854, 2 ** 6774 // 3 ** 4274), (1, 0, 1, 0, 1, 0), "thr")

  csums, cs8 = [], None
  for s in range(2, 9):
    pl, sj = cs_poly(s), [list(cb(range(s), j)) for j in range(s + 1)]
    ij = [{t: i for i, t in enumerate(sj[j])} for j in range(s + 1)]
    rks = []
    for j in range(2, s + 1):
      rw = []
      for t in sj[j - 2]:
        ts, r = set(t), [0] * len(sj[j])
        for a, b in cb([u for u in range(s) if u not in ts], 2):
          r[ij[j][tuple(sorted(t + (a, b)))]] = 2
        rw.append(r)
      rks.append(rk(rw, 3))
    rg = range(s + 1)
    ex = [comb(s, k) - int(s // 2 <= k <= (s + 1) // 2) for k in rg]
    same((tuple(rks), sum(pl), [sum(pl[k - o] for o in (0, 1, 2) if 0 <= k - o < len(pl)) for k in rg]), (pl, ((1 << s) - 1) // 3, ex), "css")
    csums.append(sum(pl))
    if s == 8:
      cs8 = pl

  pfm6, pfh23 = prof_f3_q(m6s)[0], prof_f3_q(h23)[0]
  mkp = (max(k for k, v in enumerate(pfm6) if v), max(k for k, v in enumerate(pfh23) if v))
  same(mkp, (4, 3), "phtr")
  fb = [0, 1]
  for _ in range(45):
    fb.append(fb[-1] + fb[-2])
  bsz = []
  for db in (10, 11, 20, 40):
    cp, nk, cr = fb[db + 1] + fb[db - 1], [db] * (db + 1), db
    for k in range(1, db + 1):
      cr = max(c for c in range(cr + 1) if comb(c, k) <= cp)
      nk[k] = cr
    rg = range(db + 1)
    fv = [comb(nk[k], k) for k in rg]
    ud = [(db * comb(db - k, k)) // (db - k) if 2 * k <= db else 0 for k in rg]
    same((sum(fv[k] >= ud[k] for k in rg), sum(sum(comb(m - p, p) * ud[m - p] for p in range(m // 2 + 1)) == comb(db, m) + ((-1) ** db if m == db else 0) for m in rg), sum(sum(comb(m - p, p) * fv[m - p] for p in range(m // 2 + 1)) >= comb(db, m) for m in rg)), (db + 1, db + 1, db + 1), "lud")
    bsz.append(sum(fv))
  v3 = [(1, a, b) for a in (0, 1, 2) for b in (0, 1, 2)] + [(0, 1, a) for a in (0, 1, 2)] + [(0, 0, 1)]
  g3 = lambda c: [[c[j][i] for j in range(3)] for i in range(3)]
  md3 = min(4 + rk(mk_mod(g3(c), 2, 3), 3) + int(perm_z(g3(c)) % 3 != 0) for c in cb(v3, 3) if rk(g3(c), 3) == 3)
  same((len(v3), md3), (13, 6), "min3")

  p5 = lambda t: t + t ** 2 + t ** 3 + t ** 4
  qm6 = sum(rk(mk_mod(m6s, k)) for k in range(7))
  s5 = blk_diag((h2, [[1]], [[1]], [[1]]))
  r5 = [[1, 1, 1, 0, 1], [1, 2, 0, 1, 1], [1, 0, 2, 1, 2], [0, 1, 1, 2, 1], [1, 1, 2, 1, 0]]
  drr5, drs5 = prof_f3_q(r5)[2], prof_f3_q(s5)[2]
  same((int(p5(F(518, 1000))), int(p5(F(519, 1000))), qm6, rk(r5, 3), rk(s5, 3), drs5[2], drr5[2]), (0, 1, 64, 5, 5, 1, 5), "r215")
  br5 = tuple((rk(bmat(r5, s5, k), 3), comb(5, k) - drr5[k] - drs5[5 - k]) for k in (1, 2))
  s4l = [list(r) for r in h22]
  s4l[1][2] = 1
  rkb24 = rk(bmat(h22, s4l, 2), 3)
  same((br5, rkb24, prof_f3_q(s4l)[2][2]), (((2, 2), (7, 2)), 4, 3), "def_ex")
  return (tuple(i2), (cs8, tuple(csums)), (*mkp, tuple(bsz), md3), (qm6, br5, rkb24))

def grid_mats(ls):
  rg = range(ls)
  ev = [(r, c) for r in rg for c in rg if ((r ^ c) & 1) == 0]
  od = [(r, c) for r in rg for c in rg if ((r ^ c) & 1) == 1]
  oi = {v: i for i, v in enumerate(od)}
  bm = [[0] * len(od) for _ in range(len(ev))]
  for ei, (r, c) in enumerate(ev):
    for dr, dc in ((-1, 0), (1, 0), (0, -1), (0, 1)):
      if 0 <= r + dr < ls and 0 <= c + dc < ls:
        bm[ei][oi[(r + dr, c + dc)]] = 1
  return ev, od, bm

def audit_grid():
  rks = []
  for ls in range(2, 7):
    ev, od, bm = grid_mats(ls)
    es, os, tr = [i for i, (r, _) in enumerate(ev) if r >= 1], [j for j, (r, _) in enumerate(od) if r <= ls - 2], comb(ls, 2)
    same((len(es), len(os), len(ev) - tr, min(len(ev), len(od)) - tr, sum(bm[es[i]][os[i]] for i in range(tr)), sum(bm[es[i]][os[j]] for i in range(tr) for j in range(i))), (tr, tr, (ls + 1) // 2, ls // 2, tr, 0), "gsz")
    rg = range(ls)
    ap = [[int(abs(i - j) == 1) for j in rg] for i in rg]
    p0, p1 = [[int(i == j) for j in rg] for i in rg], ap
    for _ in range(2, ls + 1):
      p0, p1 = p1, [[sum(ap[i][t] * p1[t][j] for t in rg) - p0[i][j] for j in rg] for i in rg]
    same(sum(abs(p1[i][j]) for i in rg for j in rg), 0, "gch")
    for c0 in range(0, ls, 2):
      xr = [[int(c == c0) for c in rg]]
      for r in range(1, ls):
        a, b = xr[r - 1], xr[r - 2] if r >= 2 else [0] * ls
        xr.append([-(a[c - 1] if c > 0 else 0) - (a[c + 1] if c + 1 < ls else 0) - b[c] for c in rg])
      vc = [xr[r][c] for r, c in ev]
      same(sum(abs(sum(vc[i] * bm[i][j] for i in range(len(ev)))) for j in range(len(od))), 0, "gzk")
    same((rk(bm, 2), rk(bm, 3), rk(bm)), (tr, tr, tr), "grk")
    rks.append(tr)

  _, _, b3 = grid_mats(3)
  hv = [1 - 2 * (sum(b[i] * b3[i][j] * b[5 + j] for i in range(5) for j in range(4)) % 2) for b in pr((0, 1), repeat=9)]
  for sh in range(9):
    st = 1 << sh
    for i in range(0, 512, st * 2):
      for j in range(i, i + st):
        hv[j], hv[j + st] = hv[j] + hv[j + st], hv[j] - hv[j + st]
  l1g = F(sum(abs(v) for v in hv), 512)
  fc = lambda vs: len({tuple(sum(x[i] * b3[i][j] for i in range(5)) % 3 for j in range(4)) for x in pr(vs, repeat=5)})
  f3r, f3b = fc((0, 1, 2)), fc((0, 1))
  ms = [[((r, c), (r, c + 1)) for r in range(4) for c in range(3) if c % 2 == p] for p in (0, 1)] + [[((r, c), (r + 1, c)) for r in range(3) for c in range(4) if r % 2 == p] for p in (0, 1)]
  ed4 = [e for m in ms for e in m]
  for m in ms:
    vs = [v for e in m for v in e]
    same(len(vs), len(set(vs)), "gm4")
  msz, cuts = tuple(len(m) for m in ms), tuple((l * l, (l // 2) * l, l) for l in (4, 6, 8))
  same((l1g, f3r, f3b, msz), (F(8, 1), 27, 23, (8, 4, 8, 4)), "gs4")
  r4 = [(r, c) for r in range(4) for c in range(4)]
  for q in (2, 3, 6):
    same(sum(sum((1 if u == v else (-1 if w == v else 0)) for v in r4) % q for u, w in ed4), 0, "gts")
  return (tuple(rks), (l1g, (f3r, f3b), msz), (cuts, len(ed4)))

def evidence():
  return {"pr17": audit_pr17(), "k2sh": audit_k2(), "perm": audit_perm(), "grid": audit_grid()}

EXP = {
    "pr17": ((2, 7, 2, 2), ((4, 6), (3, 4), 3, 1), (221184, 16307453952, (34, 41))),
    "k2sh": ((36, 6, 0, 3), (12, 4, 0, 0)),
    "perm": ((0, 0, 0, 3), ((1, 7, 20, 29, 20, 7, 1), (1, 2, 5, 10, 21, 42, 85)), (4, 3, (339, 614, 80843, 1881076234), 6), (64, ((2, 2), (7, 2)), 4)),
    "grid": ((1, 3, 6, 10, 15), (F(8, 1), (27, 23), (8, 4, 8, 4)), (((16, 8, 4), (36, 18, 6), (64, 32, 8)), 24)),
}
ROWS = (
    ("b1_live", "pr17", 0), ("b2_peb", "pr17", 1), ("b3_par", "pr17", 2), ("cl_sat", "k2sh", 0),
    ("ann_inv", "k2sh", 1), ("t3_grd", "perm", 0), ("jrd_cs", "perm", 1), ("psq_bar", "perm", 2),
    ("def_rk", "perm", 3), ("g_snf", "grid", 0), ("g_ip", "grid", 1), ("g_stop", "grid", 2),
)

def negative_controls(w):
  vs = (
      (2, 5, 2, 1), ((4, 9), (3, 4), 3, 2), (221184, 16307453952, (33, 41)), (12, 6, 0, 4), (12, 4, 4, 4), (0, 0, 0, 0),
      ((1, 7, 20, 28, 20, 7, 1), (1, 2, 5, 10, 21, 42, 85)), (3, 3, (339, 614, 80843, 1881076234), 6),
      (64, ((0, 2), (7, 2)), 0), (1, 3, 6, 9, 15), (F(4, 1), (27, 23), (8, 4, 8, 4)), (((16, 8, 8), (36, 18, 6), (64, 32, 8)), 24),
  )
  return {f"b_{o}": (o, {**w, k: tuple(v if j == i else x for j, x in enumerate(w[k]))}) for (o, k, i), v in zip(ROWS, vs)}

def data_checks():
  w = evidence()
  obs = {o: (lambda z, k=k, i=i: z[k][i] == EXP[k][i]) for o, k, i in ROWS}
  cor = negative_controls(w)
  same(len(cor), 12, "cnt")
  return w, obs, cor

def main():
  w, obs, cor = data_checks()
  for nm, fn in obs.items():
    check(fn(w), nm)
  for ex, cd in cor.values():
    same(next((nm for nm, fn in obs.items() if not fn(cd)), None), ex, "dmg")
  for k in ("pr17", "k2sh", "perm", "grid"):
    print(k, w[k])
  print("targeted", len(cor))

if __name__ == "__main__":
  main()
