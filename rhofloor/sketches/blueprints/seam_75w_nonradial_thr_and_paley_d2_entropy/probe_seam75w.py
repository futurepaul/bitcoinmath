"""Seam 75W exact rational probe: hyperbolic shells, asym/deg-3 MPOs, arity-2 Paley crack vs AG(3,4), SPLIT PORT 74F->75W."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

def sgn(x): return 1 if x >= 0 else -1
def chk(t, g, e):
  if g != e: raise RuntimeError(f"{t}: {g!r} != {e!r}")
def same(a, b):
  if (type(a), a) != (type(b), b): raise RuntimeError(f"same: {a!r} vs {b!r}")
  return True
def rec(log, t, g, e):
  same(g, e); chk("dup " + t, t in log, False); log[t] = g
def le(t, a, b):
  d = b - a; chk(t, abs(d), d)
def lt(t, a, b):
  d = b - a; chk((t, 0), d == 0, False); chk(t, abs(d), d)
def pb(k): return tuple(product((0, 1), repeat=k))
def pm1(k): return tuple(product((-1, 1), repeat=k))
def ip2(a, b): return sum(x * y for x, y in zip(a, b)) & 1
def s1(b): return -1 if b else 1
def xv(a, b): return tuple(x ^ y for x, y in zip(a, b))
def wh(vs, u): return sum(s1((z & u).bit_count() & 1) * v for z, v in enumerate(vs))

def gf2_rk(ms):
  b = []
  for m in ms:
    for v in b: m = min(m, m ^ v)
    if m: b.append(m); b.sort(reverse=True)
  return len(b)

def fdet(mat):
  n, a, det = len(mat), [[F(v) for v in r] for r in mat], F(1)
  for c in range(n):
    piv = next((i for i in range(c, n) if a[i][c]), None)
    if piv is None: return F(0)
    if piv != c: a[c], a[piv] = a[piv], a[c]; det = -det
    pv = a[c][c]; det *= pv
    for i in range(c + 1, n):
      if a[i][c]:
        fc = a[i][c] / pv
        for j in range(c + 1, n): a[i][j] -= fc * a[c][j]
  return det

def mm2(a, b): return tuple(tuple(ip2(r, c) for c in zip(*b)) for r in a)
def mt(a): return tuple(zip(*a))
def mv2(m, v): return tuple(ip2(r, v) for r in m)
def tr2(g): return sum(v * w for r, c in zip(g, zip(*g)) for v, w in zip(r, c))
def f8m(a, b):
  p = [0] * 5
  for i in range(3):
    for j in range(3): p[i + j] ^= a[i] & b[j]
  return (p[0] ^ p[3], p[1] ^ p[3] ^ p[4], p[2] ^ p[4])
def f8p(a, e):
  r = (1, 0, 0)
  for _ in range(e): r = f8m(r, a)
  return r
def dtr8(c): return tuple(f8m(c, tuple(1 if i == j else 0 for i in range(3)))[0] for j in range(3))
def p3c(v): return F(16, 21) * (v ** 5) - F(40, 21) * (v ** 3) + F(15, 7) * v
def q3a(z): return 3 * z * z - 2 * z * z * z

def mtree(al, be, mu, dep):
  cur, acc = [(tuple(range(len(al))), None, None)], [[0] * len(be) for _ in range(len(al))]
  for _ in range(dep):
    nxt = []
    for ids, lo, hi in cur:
      wx, vs = sum(mu[i] for i in ids), sorted({al[i] for i in ids})
      mv = next(v for v in vs if 2 * sum(mu[i] for i in ids if al[i] <= v) >= wx)
      by = [j for j, bv in enumerate(be) if -bv <= mv and (hi is None or -bv < hi) and (lo is None or -bv > lo)]
      for i in [i for i in ids if al[i] >= mv]:
        for j in by: chk("dj", acc[i][j], 0); acc[i][j] = 1
      li, ri = tuple(i for i in ids if al[i] < mv), tuple(i for i in ids if al[i] > mv)
      if li: nxt.append((li, lo, mv))
      if ri: nxt.append((ri, mv, hi))
    cur = nxt
  return acc

def pbin(ps):
  dp = [F(1)]
  for p in ps:
    nd = [F(0)] * (len(dp) + 1)
    for m, v in enumerate(dp): nd[m] += v * (1 - p); nd[m + 1] += v * p
    dp = nd
  return dp

def pwt(x, ps):
  w = F(1)
  for b, p in zip(x, ps): w *= p if b else (1 - p)
  return w

def es_lv(hv, ps, pts):
  n = len(ps); wts, vs = tuple(pwt(x, ps) for x in pts), tuple(p * (1 - p) for p in ps); lv = [F(0)] * (n + 1)
  for um in range(1 << n):
    c, dn = F(0), F(1)
    for i in range(n):
      if (um >> i) & 1: dn *= vs[i]
    for idx, x in enumerate(pts):
      pr = F(1)
      for i in range(n):
        if (um >> i) & 1: pr *= x[i] - ps[i]
      c += wts[idx] * hv[idx] * pr
    lv[um.bit_count()] += (c * c) / dn
  return tuple(lv)

def loop1(log):
  p2 = pm1(2); xs = tuple((rp, rm, up, um) for rp, rm in ((1, 1), (3, 1), (1, 3)) for up in p2 for um in p2)
  nx = len(xs); mu = (F(1, nx),) * nx
  mt1 = mtree([-2 * (a * a + b * b) for a, b, _, _ in xs], [24 - 2 * (a * a + b * b) for a, b, _, _ in xs], mu, 2)
  mt2 = mtree([-2 * (a * a - b * b) for a, b, _, _ in xs], [8 - 2 * (a * a - b * b) for a, b, _, _ in xs], mu, 2)
  def pu(z): return F(0) if z <= 0 else (F(1, 4) if z <= 2 else F(1))
  fp = 0; bad = bcr = ph1 = ph2 = pbo = pt = lin = lout = rm1 = rm2 = gm1 = gm2 = F(0); w0 = F(1, nx * nx)
  for ix, (xp, xm, up, um) in enumerate(xs):
    for iy, (yp, ym, vp, vm) in enumerate(xs):
      es, ab = 2 * (xp * xp + xm * xm + yp * yp + ym * ym), 2 * (xp * xp - xm * xm + yp * yp - ym * ym)
      d1, d2 = up[0] * vp[0] + up[1] * vp[1], um[0] * vm[0] + um[1] * vm[1]
      qv = ab + 2 * (xp * yp * d1 - xm * ym * d2); h1, h2 = es <= 24, ab <= 8; bo, mg = h1 and h2, mt1[ix][iy] * mt2[ix][iy]
      fp += 1 if (not bo) and mg else 0; bad += w0 if bo and not mg else 0
      bcr += w0 if (abs(xp * yp * d1) > F(1, 2) * (xp * xp + yp * yp)) or (abs(xm * ym * d2) > F(1, 2) * (xm * xm + ym * ym)) else 0
      ph1 += w0 if h1 else 0; ph2 += w0 if h2 else 0; pbo += w0 if bo else 0
      pf = [pu(abs(xp * up[i] + yp * vp[i])) for i in range(2)] + [pu(abs(xm * um[i] + ym * vm[i]) - 2) for i in range(2)] + [F(0) if qv <= 12 else F(1)] * 2
      lam = sum(pf); lin = max(lin, lam) if bo else lin; lout += 0 if bo else w0 * lam
      dp = pbin(pf); pt += w0 * dp[0]
      e1, e2 = sum(dp[m] * ((m - 1) ** 2) for m in range(2, len(dp))), sum(dp[m] * (comb(m - 1, 2) ** 2) for m in range(3, len(dp)))
      rm1 += w0 * e1; rm2 += w0 * e2; gm1 += w0 * (e1 if mg else dp[0]); gm2 += w0 * (e2 if mg else dp[0])
  lt("h1", pbo, ph1); lt("h2", pbo, ph2); lt("hi", gm2 * 10, rm2)
  rec(log, "thm11_hyperbolic_bounded_gate", (fp, bad, bcr, ph1, ph2, pbo, pt, lin, lout / (1 - pbo), rm1, rm2, gm1, gm2),
    (0, F(0), F(3, 4), F(5, 9), F(2, 3), F(1, 3), F(2945, 9216), F(1), F(2), F(16639, 9216), F(3767, 3072), F(37, 288), F(979, 9216)))

  mab, qe, le0, pos, m4, m6, rr, rg = 0, 0, 0, 0, F(0), F(0), F(0), F(0)
  for a in pm1(6):
    ap, am = a[:3], a[3:]; mab = max(mab, abs(sum(x * x for x in ap) - sum(x * x for x in am)))
    dot, qd = sum(a), sum((ap[i] + 1) ** 2 - (am[i] - 1) ** 2 for i in range(3))
    qe += 1 if qd != 2 * dot else 0; le0 += 1 if qd <= 0 else 0; pos += 1 if qd > 0 else 0
    u2 = F(dot * dot, 6); m4 += F(1, 64) * u2 * u2; m6 += F(1, 64) * u2 * u2 * u2
    pf = F(1, 4) if dot <= 0 else (F(1, 2) if dot == 2 else F(1))
    dp, phi = pbin((pf,) * 6), q3a((1 + p3c(F(1 - dot, 7))) / 2)
    for m, pm in enumerate(dp):
      ti, pk = 1 if m == 0 else 0, 1 - m + comb(m, 2)
      rr += F(1, 64) * pm * ((pk - ti) ** 2); rg += F(1, 64) * pm * ((phi * pk - ti) ** 2)
  le("k4", m4, F(3)); le("k6", m6, F(15)); chk("p3", p3c(F(1)), F(1)); chk("q3s", q3a(F(1, 4)) + q3a(F(3, 4)), F(1))
  q1, q2 = q3a(F(1, 4)), q3a(q3a(F(1, 4))); le("q1", q1, F(3, 16)); le("q2", q2, F(27, 256)); lt("ri", rg * 25, rr)
  rec(log, "thm11_cancelling_ramp_gate", (mab, qe, F(le0, 64), F(pos, 64), m4, m6, q1, q2, rr, rg),
    (0, 0, F(21, 32), F(11, 32), F(8, 3), F(94, 9), F(5, 32), F(1075, 16384), F(1712243, 131072),
    F(157343880408072658309224012134356953, 347567665428516499853020152673206272)))

  i2, s2 = ((1, 0), (0, 1)), ((0, 1), (1, 0)); o2, p2b = (i2, s2), pb(2)
  x2, y2 = tuple((L, u) for L in o2 for u in p2b), tuple((s2 if v[0] else i2, v) for v in p2b)
  off2, t1s, t2s = 0, [], []
  for ai, al in enumerate(o2):
    blk = [[0] * 4 for _ in range(8)]
    for bi, be in enumerate(o2):
      for xi, (L, u) in enumerate(x2):
        for yi, (R, v) in enumerate(y2):
          chi, psi = mm2(mt(L), al), mm2(be, R)
          if mm2(mm2(mt(L), chi), R) == psi:
            if ai != bi: off2 += 1
            else: blk[xi][yi] = s1(ip2(mv2(chi, v), u))
    g = [[sum(blk[i][k] * blk[j][k] for k in range(4)) for j in range(8)] for i in range(8)]
    t1s.append(F(sum(g[i][i] for i in range(8)), 32)); t2s.append(F(tr2(g), 1024))
  chk("a2t", t1s, [F(1), F(1)]); chk("a2t2", t2s, [F(1, 4), F(1, 4)])
  m2q = tuple(pwt(u, (F(1, 4),) * 2) for u in p2b)
  bq = [[sum(m2q[iu] * s1(ip2(p2b[iu], xv(v, vp))) for iu in range(4)) for vp in p2b] for v in p2b]
  cm = [[(F(25, 36) / m2q[i] if i == j else F(0)) - bq[i][j] for j in range(4)] for i in range(4)]
  mc = tuple(fdet([[cm[i][j] for j in range(k)] for i in range(k)]) for k in range(1, 5))
  for k, dv in enumerate(mc, 1): lt(("pd", k), F(0), dv)
  p3b = pb(3); m3q = tuple(pwt(u, (F(1, 4),) * 3) for u in p3b)
  g3 = [[sum(F(1, 64) * s1(ip2(u, xv(v, vp))) for u in p3b) for vp in p3b] for v in p3b]
  rec(log, "thm12_asym_sq_mpo", (off2, t1s[0], t2s[0], max(m2q), mc[0], mc[-1], tr2(g3), max(m3q)),
    (0, F(1), F(1, 4), F(9, 16), F(19, 81), F(97792321, 136048896), F(1, 8), F(27, 64)))

  alp = (0, 1, 0); lms = tuple(f8p(alp, k) for k in range(7))
  eqe = sum(1 for lm in lms for u in p3b if f8p(f8m(lm, u), 3) != f8m(f8p(lm, 3), f8p(u, 3)))
  dc = len({f8p(u, 3) for u in p3b})
  d2 = xv(xv(f8p((0, 0, 0), 3), f8p((1, 0, 0), 3)), xv(f8p((0, 1, 0), 3), f8p((1, 1, 0), 3)))
  wnp, p1a = ((0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 1, 1)), ((0, 1, 0), (1, 0, 0), (0, 0, 0))
  anp, tnp, imul = Counter(mv2(p1a, u) for u in wnp), Counter(f8p(u, 3) for u in wnp), Counter(f8m(u1, u2) for u1 in p3b for u2 in p3b)
  def tg(uw):
    g = [[sum(wu * s1(ip2(dtr8(f8p(u, 3)), xv(v, vp))) for u, wu in uw) * F(1, 8) for vp in p3b] for v in p3b]
    return sum(g[i][i] for i in range(8)), tr2(g)
  t1u, t2u = tg([(u, F(1, 8)) for u in p3b]); t1n, t2n = tg([(u, F(1, 4)) for u in wnp])
  lt("nps", F(max(tnp.values()), 4), F(max(anp.values()), 4))
  te, rs, cs, wtab = 0, [F(0)] * 32, [F(0)] * 16, tuple(dtr8(f8p(f8m(alp if lb else (1, 0, 0), u), 3)) for lb in (0, 1) for u in p3b)
  ng = 2 * len(wtab) * sum(1 if r == 0 else 2 for r in range(5))
  for s0 in (0, 1):
    for xi in range(16):
      lb, u = xi >> 3, p3b[xi & 7]; wt, xvec = wtab[xi], (s0, lb, u[0], u[1], u[2])
      for t0 in (0, 1):
        for iv, v in enumerate(p3b):
          tv = (1 - 2 * s0) * (1 - 2 * t0) * s1(ip2(wt, v))
          rs[(s0 << 4) | xi] += F(tv, 16); cs[(t0 << 3) | iv] += F(tv, 32); acc = 0
          for s0s in (0, 1):
            for xj in range(16):
              lbs, us = xj >> 3, p3b[xj & 7]; x_ = (s0s, lbs, us[0], us[1], us[2])
              lx = 5 * sum((2 * x_[i] - 1) * xvec[i] for i in range(5)) - 5 * sum(x_)
              ly = t0 + sum(wtab[xj][j] * v[j] for j in range(3))
              for r in range(5):
                if lx + ly >= r: acc += (1 - 2 * s0s) * (1 if r == 0 else (2 if (r & 1) == 0 else -2))
          if acc != tv: te += 1
  chk("tr0", rs, [F(0)] * 32); chk("tc0", cs, [F(0)] * 16)
  rec(log, "thm12_tri_frob_mpo_and_onesided_thr",
    (eqe, dc, d2, F(max(anp.values()), 4), F(max(tnp.values()), 4), F(max(imul.values()), 64), t1u, t2u, t1n, t2n, te, ng, wtab[9]),
    (0, 8, (0, 1, 1), F(1, 2), F(1, 4), F(15, 64), F(1), F(1, 8), F(1), F(1, 4), 0, 288, (0, 1, 0)))
  return (fp, mab, off2, te)

def loop2(log):
  mu, sig = F(9, 41), F(40, 41); pp, pm = (1 + mu) / 2, (1 - mu) / 2
  p6 = pm1(6); yid = {y: i for i, y in enumerate(p6)}; ed3 = ((0, 1), (1, 2), (0, 2))
  def pk3(y): return 1 + sum(y[2 * u] * y[2 * u + 1] * y[2 * v] * y[2 * v + 1] + y[2 * u] * y[2 * v + 1] + 2 * y[2 * u + 1] * y[2 * v] for u, v in ed3)
  pvs, fvs = tuple(pk3(y) for y in p6), tuple(sgn(pk3(y)) for y in p6)
  w6, psi1, c2 = tuple(pwt(tuple(1 if b == 1 else 0 for b in y), (pp,) * 6) for y in p6), {1: (1 - mu) / sig, -1: (-1 - mu) / sig}, {}
  for sm in range(64):
    c = F(0)
    for idx, y in enumerate(p6):
      pr = F(1)
      for i in range(6):
        if (sm >> i) & 1: pr *= psi1[y[i]]
      c += w6[idx] * fvs[idx] * pr
    c2[sm] = c * c
  chk("k3p", sum(c2.values()), F(1))
  def vs(sm): return (1 if (sm & 3) else 0) | (2 if (sm & 12) else 0) | (4 if (sm & 48) else 0)
  bvs = pm1(2); bws = tuple((pp if b[0] == 1 else pm) * (pp if b[1] == 1 else pm) for b in bvs)
  eom, d3 = [F(0)] * 8, 0
  for a0, a1, b0, b1, c0, c1 in product(range(4), repeat=6):
    w = bws[a0] * bws[a1] * bws[b0] * bws[b1] * bws[c0] * bws[c1]; fv, pv = [0] * 8, [0] * 8
    for z in range(8):
      idx = yid[bvs[a1 if (z & 1) else a0] + bvs[b1 if (z & 2) else b0] + bvs[c1 if (z & 4) else c0]]
      fv[z], pv[z] = fvs[idx], pvs[idx]
    if wh(pv, 7) != 0: d3 += 1
    for u in range(8): eom[u] += w * F(wh(fv, u) ** 2, 64)
  chk("k3s", eom, [sum(val * F(1, 1 << vs(sm).bit_count()) for sm, val in c2.items() if (vs(sm) & u) == u) for u in range(8)])
  p5h = p5s = 0
  for sp in range(16):
    b0, b1 = [bvs[(sp + r) & 3] for r in range(5)], [bvs[(sp + 2 * r + 1) & 3] for r in range(5)]
    pv5 = []
    for z in range(32):
      ys = [b1[r] if (z >> r) & 1 else b0[r] for r in range(5)]
      pv5.append(1 + sum(ys[r][0] * (ys[r][1] * ys[(r + 1) % 5][0] + 1) * ys[(r + 1) % 5][1] for r in range(5)))
    p5s += (sp + 1) * pv5[sp]; p5h += sum(1 for u in range(32) if u.bit_count() >= 3 and wh(pv5, u))
  p13, ar = tuple(F(13, u) for u in (3, 4, 5)), max(len(e) for e in ed3)
  for v in p13: lt("p13", F(ar), v)
  rec(log, "thm21_paley_arity2_crack", (d3, p5h, p5s, eom[0], eom[7], p13, ar),
    (0, 0, 168, F(6660124907761706081, 22563490300366186081), F(673280235968000000, 22563490300366186081), (F(13, 3), F(13, 4), F(13, 5)), 2))

  f4m = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
  p64 = tuple(product(range(4), repeat=3)); id6 = {p: i for i, p in enumerate(p64)}
  lns = sorted({frozenset(id6[(p[0] ^ f4m[t][v[0]], p[1] ^ f4m[t][v[1]], p[2] ^ f4m[t][v[2]])] for t in range(4)) for p in p64 for v in p64 if v != (0, 0, 0)}, key=lambda s: tuple(sorted(s)))
  dset = {sum(1 for l in lns if i in l) for i in range(64)}; chk("agr", dset, {21}); dv = next(iter(dset))
  mcd = max(sum(1 for l in lns if i in l and j in l) for i, j in combinations(range(64), 2))
  ms = tuple(sum(1 << i for i in l) for l in lns); rk = gf2_rk(ms); nu = len(lns) - rk; cyc = 0
  for m in tuple(sum(1 << id6[(t, y, 0)] for t in range(4)) for y in range(4)) + tuple(sum(1 << id6[(x, t, 0)] for t in range(4)) for x in range(4)):
    chk("inl", m in set(ms), True); cyc ^= m
  fls = tuple(F(4) / (1 + F(b - 1, dv)) for b in (1, 4, 7))
  bks = tuple(frozenset(id6[(t, y, z)] for t in range(4)) for z in range(4) for y in range(4))
  us = frozenset().union(*bks); so = max(sum(1 for bk in bks if l & bk) for l in lns)
  lhs, rhs = sum(comb(len(l & bk), 2) for l in lns for bk in bks), sum(F(len(l & us) ** 2, 2 * so) - F(len(l & us), 2) for l in lns)
  le("cs", rhs, F(lhs)); chk("csu", F(lhs), F(3 * len(us), 2))
  cov = [({0, 1}, F(2, 3)), ({1, 2}, F(2, 3)), ({0, 2}, F(2, 3))]
  for v in range(3):
    ex = sum(a for u, a in cov if v in u) - 1
    while ex > 0:
      i = next(ix for ix, (u, a) in enumerate(cov) if v in u and a > 0)
      u, a = cov[i]; dl = min(a, ex); cov[i] = (u, a - dl); cov.append((u - {v}, dl)); ex -= dl
  chk("tl", tuple(sum(a for u, a in cov if v in u) for v in range(3)), (F(1), F(1), F(1)))
  rec(log, "thm22_ag3_codegree_barrier", (len(lns), dv, mcd, rk, nu, cyc, fls, so, lhs, rhs, sum(a for _, a in cov)),
    (336, 21, 1, 51, 285, 0, (F(4), F(7, 2), F(28, 9)), 4, 96, F(0), F(2)))
  return (d3, nu, int(fls[1].numerator))

def loop3(log):
  ps = (F(1, 3), F(2, 5), F(3, 4), F(1, 2), F(2, 3)); p5 = pb(5); w5 = tuple(pwt(x, ps) for x in p5)
  f1 = tuple(1 if ((x[0] and (x[1] or (1 - x[2]))) or (x[3] and x[4])) else 0 for x in p5)
  f2 = tuple(1 if ((x[1] and x[3]) or ((1 - x[0]) and x[4])) else 0 for x in p5)
  f3 = tuple(1 if (x[2] and (x[0] or x[4])) else 0 for x in p5)
  l1, l2, l3 = es_lv(f1, ps, p5), es_lv(f2, ps, p5), es_lv(f3, ps, p5)
  pf1, inf1 = sum(w5[i] * f1[i] for i in range(32)), sum(j * l1[j] for j in range(1, 6))
  le("i74", inf1 ** 12, (5 ** 4) * ((pf1 * (1 - pf1)) ** 9)); lt("c94", F(2), (F(41, 65) * F(9, 4)) ** 2); lt("c28", 280 * 280, 80000)
  sv = tuple(-5 + 8 * f1[i] + 3 * f2[i] + 3 * f3[i] for i in range(32)); lf = es_lv(tuple(sgn(s) for s in sv), ps, p5); chk("fp", sum(lf), F(1))
  dlt, eb, g10, g4 = F(1, 7), sum(w5[i] for i in range(32) if abs(sv[i]) <= 2), F(1, 10), F(1, 4)
  def ns(lv, g, sc): return sc * sum((1 - (1 - g) ** j) * lv[j] for j in range(1, len(lv)))
  n10, nfs = ns(lf, g10, F(1, 2)), tuple(ns(lv, g10, 2) for lv in (l1, l2, l3))
  mk = eb + (F(8, 14) * nfs[0] + F(3, 14) * nfs[1] + F(3, 14) * nfs[2]) / dlt; lt("mkl", n10, mk); lt("mk1", mk, F(1))
  wg4, tl4 = sum(lf[4:]), 2 * ns(lf, g4, F(1, 2)) / (1 - (1 - g4) ** 4); lt("tl4", wg4, tl4); lt("t41", tl4, F(1))
  p6, pts6 = (F(2, 3), F(3, 4)) * 3, pb(6)
  lm = es_lv(tuple(sgn(sum(2 * (x[2 * i] & x[2 * i + 1]) - 1 for i in range(3))) for x in pts6), p6, pts6)
  lb = es_lv(tuple(2 * (a & b) - 1 for a, b in pb(2)), (F(2, 3), F(3, 4)), pb(2))
  def cv(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, va in enumerate(a):
      for j, vb in enumerate(b): r[i + j] += va * vb
    return tuple(r)
  lb3 = cv(cv(lb, lb), lb); chk("db", lm, tuple(F(3, 4) * (lb[j] if j < len(lb) else F(0)) + F(1, 4) * lb3[j] for j in range(7)))
  rec(log, "thm31_port_thr_ro_collapse", (pf1, inf1, eb, n10, mk, wg4, tl4, lb, lm[3], lm[6]),
    (F(41, 90), F(28, 75), F(11, 30), F(61055839, 810000000), F(171723259, 202500000),
    F(109, 2700), F(287963, 567000), (F(0), F(5, 6), F(1, 6)), F(125, 864), F(1, 864)))

  def pand0(n, d):
    pn = pb(n); wn, acc = tuple(pwt(x, (F(3, 4),) * n) for x in pn), F(0)
    for um in range(1 << n):
      k = um.bit_count()
      if k <= d: acc += (sum(wn[i] * (F(1, 4) ** k) for i, x in enumerate(pn) if all(x)) / (F(3, 16) ** k)) * (F(-3, 4) ** k)
    return acc
  pj0, pj3 = pand0(5, 2), pand0(3, 1); chk("ovc", pj0, (F(3, 4) ** 5) * comb(4, 2)); lt("ov1", F(1), pj0); lt("ov0", pj3, F(0))
  p3b = pb(3); ipm = [[F(s1(ip2(x, y)), 8) for y in p3b] for x in p3b]
  ipg = [[sum(ipm[k][i] * ipm[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
  chk("ipg", ipg, [[F(1, 8) if i == j else F(0) for j in range(8)] for i in range(8)])
  ipe = sum(1 for x in p3b for y in p3b if sgn(sum(s1(ip2(a, b)) for a in p3b for b in p3b if a == x and b == y)) != s1(ip2(x, y)))
  spl = tuple(sum(comb(3, j) for j in range((D - 1) // 2 + 1)) + sum(comb(3, j) for j in range(D // 2)) for D in (1, 2, 3, 4))
  rec(log, "thm31_stop_overshoot_and_marginfree", (pj0, pj3, ipe, ipg[0][0], sum(ipg[i][i] for i in range(8)), tr2(ipg), spl),
    (F(729, 512), F(-27, 32), 0, F(1, 8), F(1), F(1, 8), (1, 2, 5, 8)))
  return (int(inf1.numerator), int(pj0.numerator), spl[-1])

def audit():
  log = {}; return log, (loop1(log), loop2(log), loop3(log))

def mutations(good):
  def sw(k, i, v): t = list(good[k]); t[i] = v; return tuple(t)
  bad = {k: sw(k, i, v) for k, i, v in (
    ("thm11_hyperbolic_bounded_gate", 5, F(5, 9)), ("thm11_cancelling_ramp_gate", 0, 1),
    ("thm12_asym_sq_mpo", 2, F(1, 2)), ("thm12_tri_frob_mpo_and_onesided_thr", 4, F(1, 2)),
    ("thm21_paley_arity2_crack", 6, 3), ("thm22_ag3_codegree_barrier", 4, 272),
    ("thm31_port_thr_ro_collapse", 1, F(1, 2)), ("thm31_stop_overshoot_and_marginfree", 0, F(1)))}
  same(tuple(bad), tuple(good))
  for k, bv in bad.items(): chk("d " + k, bv != good[k], True)
  return {k: (k, {**good, k: bv}) for k, bv in bad.items()}

def data_checks():
  log, _ = audit()
  obs = {k: (lambda x, key=k, ref=v: isinstance(x, dict) and (key in x) and (type(x[key]) is type(ref)) and (x[key] == ref)) for k, v in log.items()}
  return log, obs, mutations(log)
def negative_controls():
  g, obs, eds = data_checks(); same([k for k, p in obs.items() if not p(g)], []); ct = []
  for _, (w, d) in eds.items():
    fl = [k for k, p in obs.items() if not p(d)]; same(fl, [w]); ct.extend(fl)
  same(ct, list(g)); return len(ct)

if __name__ == "__main__":
  _, st = audit()
  for nm, vs in zip(("loop1_hyperbolic_and_asym_tri_mpo", "loop2_paley_arity2_vs_ag3_codegree", "loop3_split_port_74f_thr_ro"), st, strict=True): print(nm, *vs)
  print("targeted_obligations_verified", negative_controls())
