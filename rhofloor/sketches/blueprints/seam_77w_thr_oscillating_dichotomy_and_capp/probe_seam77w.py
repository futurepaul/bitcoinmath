"""Seam 77W v2 exact rational probe: THR o THR dichotomy, scale-norm CAPP, SPLIT PORT 76N->77W."""
from collections import Counter as Ct
from fractions import Fraction as F
from itertools import combinations as cb, product as pr
from math import comb as C, factorial as fc, isqrt as iq

R, Z = range, F(0)
def sgn(x): return 1 if x >= 0 else -1
def chk(t, g, e):
  if g != e: raise RuntimeError(f"{t}: {g!r} != {e!r}")
def same(a, b):
  if (type(a), a) != (type(b), b): raise RuntimeError(f"same: {a!r} vs {b!r}")
  return True
def rec(log, t, g, e):
  same(g, e); chk("dup " + t, t in log, False); log[t] = g
def le(t, a, b): d = b - a; chk(t, abs(d), d)
def lt(t, a, b): d = b - a; chk((t, 0), d == 0, False); chk(t, abs(d), d)
def pb(k): return tuple(pr((0, 1), repeat=k))
def dot(a, b): return sum(x * y for x, y in zip(a, b))
def hd(a, b): return sum(x ^ y for x, y in zip(a, b))
def alt(d, L=2): return 1 - 2 * ((d // L) & 1)
def th(c, b, i, j): return sum(c[d][i] == b[d][j] != 0 for d in R(len(c)))
P4 = pb(4)

def gf2_rk(ms):
  b = []
  for m in ms:
    for v in b: m = min(m, m ^ v)
    if m: b.append(m); b.sort(reverse=True)
  return len(b)

def q_rk(mat):
  rows, rk, nc = [list(r) for r in mat], 0, len(mat[0])
  for c in R(nc):
    piv = next((r for r in R(rk, len(rows)) if rows[r][c] != 0), -1)
    if piv == -1: continue
    rows[rk], rows[piv] = rows[piv], rows[rk]
    inv = F(1, rows[rk][c]); rows[rk] = [v * inv for v in rows[rk]]
    for r in R(rk + 1, len(rows)):
      f = rows[r][c]
      if f != 0: rows[r] = [rows[r][j] - f * rows[rk][j] for j in R(nc)]
    rk += 1
  return rk

def pd_minors(mat):
  n, a, ps = len(mat), [list(r) for r in mat], []
  for k in R(n):
    p = a[k][k]; lt(("pd", k), Z, p); ps.append(p)
    for i in R(k + 1, n):
      f = a[i][k] / p
      for j in R(k, n): a[i][j] -= f * a[k][j]
  return tuple(ps)

def krawt(k0, j, d):
  return sum(((-1) ** r) * C(d, r) * C(k0 - d, j - r) for r in R(min(j, d) + 1) if j - r <= k0 - d)
def p3(v): return F(16, 21) * (v ** 5) - F(40, 21) * (v ** 3) + F(15, 7) * v
def e3_1(v): p2 = p3(v) ** 2; return (1 - p2) + 2 * (v ** 6) * (2 + p2)
def e3_2(v): p2 = p3(v) ** 2; return (1 - p2) + 4 * (v ** 6) * (1 + p2)

def med_tree(al, be, D):
  c, b, nd = [[0] * len(al) for _ in R(D)], [[0] * len(be) for _ in R(D)], [(list(R(len(al))), list(R(len(be))))]
  for d in R(D):
    nx, nid = [], 1
    for xs, ys in nd:
      mv = sorted(al[x] for x in xs)[(len(xs) - 1) // 2]
      xlt, xge, xgt = [x for x in xs if al[x] < mv], [x for x in xs if al[x] >= mv], [x for x in xs if al[x] > mv]
      yle, ylt, ygt = [y for y in ys if -be[y] <= mv], [y for y in ys if -be[y] < mv], [y for y in ys if -be[y] > mv]
      if yle:
        for x in xge: c[d][x] = nid
        for y in yle: b[d][y] = nid
        nid += 1
      if xlt: nx.append((xlt, ylt))
      if xgt: nx.append((xgt, ygt))
    nd = nx
  return tuple(map(tuple, c)), tuple(map(tuple, b)), sum(len(xs) * len(ys) for xs, ys in nd)

def full_tree(al, be, D):
  fs, nd = [], [(list(R(len(al))), list(R(len(be))))]
  for _ in R(D):
    nx, r1, r0 = [], [], []
    for xs, ys in nd:
      if not ys: continue
      mv = sorted(al[x] for x in xs)[(len(xs) - 1) // 2]
      xlt, xle, xge, xgt = [x for x in xs if al[x] < mv], [x for x in xs if al[x] <= mv], [x for x in xs if al[x] >= mv], [x for x in xs if al[x] > mv]
      yle, ygt = [y for y in ys if -be[y] <= mv], [y for y in ys if -be[y] > mv]
      if yle: r1.append((xge, yle))
      if ygt: r0.append((xle, ygt))
      if xlt: nx.append((xlt, yle))
      if xgt: nx.append((xgt, ygt))
    fs.append((1, r1)); fs.append((0, r0)); nd = nx
  return tuple(fs), tuple(nd)

def f8m(a, b):
  p = [0] * 5
  for i in R(3):
    for j in R(3): p[i + j] ^= a[i] & b[j]
  return (p[0] ^ p[3], p[1] ^ p[3] ^ p[4], p[2] ^ p[4])
def f8p(a, e):
  r = (1, 0, 0)
  for _ in R(e): r = f8m(r, a)
  return r

def s_exp(M):
  ts = [F(i, M) for i in R(M + 1)]
  qs, eps = [sum((t ** k) / fc(k) for k in R(2 * M + 1)) for t in ts], F(2, fc(2 * M + 1))
  return tuple(tuple(qs[i] - qs[j] * (1 + ts[i] - ts[j]) + 4 * eps for j in R(M + 1)) for i in R(M + 1))

def loop1(log):
  rk_par = q_rk([[alt(hd(x, y), 1) for y in P4] for x in P4])
  m4 = [[alt(hd(x, y)) for y in P4] for x in P4]
  chk("fl4", [[sum(m4[k][i] * m4[k][j] for k in R(16)) for j in R(16)] for i in R(16)], [[16 * (i == j) for j in R(16)] for i in R(16)])

  k0, ds, rl = 10, (2, 6, 8), 2
  wl = [F(1, abs(ds[i] - ds[(i + 1) % 3]) * abs(ds[i] - ds[(i + 2) % 3])) for i in R(3)]
  sw = sum(wl); pl = tuple(w / sw for w in wl); chk("pil", sum(pl), F(1))
  hl = tuple(F(1, C(k0, j)) * sum(pl[i] * ((1, -1, 1)[i]) * krawt(k0, j, ds[i]) for i in R(3)) for j in R(k0 + 1))
  chk("lag0", hl[:rl] + hl[k0 - rl + 1:], (Z,) * 4)
  l2l = sum((pl[i] ** 2) / F(C(k0, ds[i]), 1 << k0) for i in R(3))
  chk("lagp", sum(C(k0, j) * (h * h) for j, h in enumerate(hl)), l2l)
  mhl = max(abs(h) for h in hl); lt("lop", mhl * mhl, l2l / C(k0, rl))

  k24, L2, r24 = 24, 2, 2
  h24, ctr = iq(k24) // 2, (k24 - r24 * L2) // 2
  d0s = [d0 for d0 in R(ctr - h24, ctr + h24 + 1) if (d0 & 1) == 0]
  pa, ps = {}, {}
  for d0 in d0s:
    for c in R(r24 + 1):
      d = d0 + c * L2; w = F(C(r24, c), len(d0s) * (1 << r24))
      pa[d] = pa.get(d, Z) + w; ps[d] = ps.get(d, Z) + w * alt(d, L2)
  for d in pa: chk(("sa", d), ps[d] * alt(d, L2), pa[d])
  h24v = tuple(F(1, C(k24, j)) * sum(v * krawt(k24, j, d) for d, v in ps.items()) for j in R(k24 + 1))
  chk("s24", h24v[:r24] + h24v[k24 - r24 + 1:], (Z,) * 4)
  md24 = max(v / F(C(k24, d), 1 << k24) for d, v in pa.items())
  chk("p24", sum(C(k24, j) * (h * h) for j, h in enumerate(h24v)), sum((v * v) / F(C(k24, d), 1 << k24) for d, v in pa.items()))
  c0s = (F(64)-F(60,7)*(F(272,100)**2), 15*15-4*48, F(2*113*5,355*6)-F(49,100))
  for i, sl in enumerate(c0s): lt(("c0", i), Z, sl)
  szd = F(1,32); drk = (((1-8*szd)**2)/(64*((1+szd)**2)))*C(k24, r24)
  ho3 = sum(alt(d,3)*((-1)**d)*C(6,d) for d in R(7))*F(1,64)
  he2 = sum(alt(d,2)*((-1)**d)*C(6,d) for d in R(7))*F(1,64)
  chk("eo", (ho3, he2), (F(11,32), F(1,8)))
  rec(log, "thm11_osc_lagrange_and_shifted_dual",
    (rk_par, pl, l2l, mhl, len(d0s), md24, max(abs(h) for h in h24v), drk, ho3, c0s),
    (1, (F(1,6), F(1,2), F(1,3)), F(12416,2835), F(8,45), 3, F(524288,245157), F(1,207), F(276,121), F(11,32),
     (F(512,875), 33, F(863,21300))))

  ws6 = [(x, sum(x) & 1, alt(sum(x))) for x in pb(6)]; eid = ecv = 0
  for x, px, sx in ws6:
    for y, py, sy in ws6:
      z = tuple(a ^ b for a, b in zip(x, y)); dh = sum(z)
      eid += alt(dh) != sx * sy * (1 - 2 * ((dot(x, y) ^ (px & py)) & 1))
      ecv += ((dh // 2) & 1) != (sum(z[i] & z[j] for i in R(6) for j in R(i + 1, 6)) & 1)
  epr = sum(alt(hd(x + tuple(1 - b for b in x) + (0,) * 4, y + (0,) * 4 + tuple(1 - b for b in y))) != (1 - 2 * (dot(x, y) & 1)) for x in P4 for y in P4)
  p2a, p2b = [dot((1, 2, 3, 4), x) for x in P4], [dot((1, 2, 3, 4), y) - 10 for y in P4]
  cor = F(sum((p2a[i] + p2b[j] >= 0) * m4[i][j] for i in R(16) for j in R(16)), 256)
  lt("cor", abs(cor), F(3, 4))
  rec(log, "thm11_fosc_ip_equiv_and_proj", (eid, ecv, epr, cor), (0, 0, 0, F(-19, 256)))

  grks, che = [], 0
  for L in R(2, 11):
    ev = [(i, j) for i in R(L) for j in R(L) if ((i + j) & 1) == 0]
    oid = {p: k for k, p in enumerate((i, j) for i in R(L) for j in R(L) if ((i + j) & 1) == 1)}
    rk = gf2_rk([sum(1 << oid[(i + di, j + dj)] for di, dj in ((-1, 0), (1, 0), (0, -1), (0, 1)) if 0 <= i + di < L and 0 <= j + dj < L) for i, j in ev])
    chk(("g", L), rk, L * (L - 1) // 2); grks.append(rk)
    u0, u1 = [[int(i == j) for j in R(L)] for i in R(L)], [[int(abs(i - j) == 1) for j in R(L)] for i in R(L)]
    ap = u1
    for _ in R(2, L + 1): u0, u1 = u1, [[(sum(ap[i][k] * u1[k][j] for k in R(L)) ^ u0[i][j]) & 1 for j in R(L)] for i in R(L)]
    che += sum(sum(r) for r in u1)
  im6 = [((2 * i, 3 * j), (2 * i, 3 * j + 1)) for i in R(3) for j in R(2)]
  cim = sum((abs(u[0] - v[0]) + abs(u[1] - v[1]) == 1) != (ai == bi) for ai, (u, _) in enumerate(im6) for bi, (_, v) in enumerate(im6))
  axc, byc = [dot((3, -2, 5, 1), x) for x in P4], [dot((2, 4, -3, 1), y) for y in P4]
  al1, be1 = [dot((2, 1, -1, 3), x) - 3 for x in P4], [dot((1, -2, 2, 1), y) for y in P4]
  al2, be2 = [dot((-1, 3, 2, -1), x) - 2 for x in P4], [dot((3, -1, 1, 2), y) for y in P4]
  f1, u1t = full_tree(al1, be1, 2); f2, u2t = full_tree(al2, be2, 2)
  for al, be, fs, us in ((al1, be1, f1, u1t), (al2, be2, f2, u2t)):
    seen = set()
    for sg, rl in fs:
      rx, ry = set(), set()
      for xs, ys in rl:
        chk("dd", (bool(rx & set(xs)), bool(ry & set(ys))), (False, False)); rx |= set(xs); ry |= set(ys)
        for p in pr(xs, ys): chk("sp", (p in seen, int(al[p[0]] + be[p[1]] >= 0)), (False, sg)); seen.add(p)
    for xs, ys in us:
      for p in pr(xs, ys): chk("su", p in seen, False); seen.add(p)
    chk("s256", len(seen), 256)
  wcc, fap, unres = (100, -37), [[0] * 16 for _ in R(16)], 256
  for z1, rl1 in f1:
    for xs1, ys1 in rl1:
      for z2, rl2 in f2:
        for xs2, ys2 in rl2:
          xs, ys = [x for x in xs2 if x in xs1], [y for y in ys2 if y in ys1]
          if not xs or not ys: continue
          fl, _ = full_tree([axc[x] + wcc[0] * z1 + wcc[1] * z2 for x in xs], [byc[y] for y in ys], 2)
          for sg, rll in fl:
            for lxs, lys in rll:
              for lx, ly in pr(lxs, lys): fap[xs[lx]][ys[ly]] = 2 * sg - 1; unres -= 1
  fcc = [[sgn(axc[i] + byc[j] + wcc[0] * (al1[i] + be1[j] >= 0) + wcc[1] * (al2[i] + be2[j] >= 0)) for j in R(16)] for i in R(16)]
  cmse = F(sum((fcc[i][j] - fap[i][j]) ** 2 for i in R(16) for j in R(16)), 256)
  chk("uz", cmse, F(unres, 256)); lt("ccm", cmse, F(3, 4))
  rec(log, "thm12_crosscut_collapse_and_grid_rk",
    (tuple(grks), che, len(im6), cim, unres, cmse), ((1,3,6,10,15,21,28,36,45), 0, 6, 0, 73, F(73,256)))
  return (rk_par, grks[-1], cmse)

def loop2(log):
  al = (0, 1, 0); chk("f8c", (f8p(al, 3), f8p(al, 7)), ((1, 1, 0), (1, 0, 0)))
  chk("f8b", len({f8p(u, 3) for u in pb(3) if u != (0, 0, 0)}), 7)
  lams, us = ((1, 0, 0), al, (1, 0, 0), al), ((1, 0, 0), al, (1, 1, 0), (0, 0, 1))
  ww = tuple((f8p(us[j], 3), f8p(f8m(lams[j], us[j + 1]), 3)) for j in R(3))
  csw = Ct(tuple(1 - 2 * (f8m(ww[j][0], vs[j])[0] ^ f8m(ww[j][1], vs[j + 1])[0]) for j in R(3)) for vs in pr(pb(3), repeat=4))
  chk("swu", (len(csw), set(csw.values())), (8, {512}))

  chk("e12", (e3_1(F(1)), e3_2(F(1))), (F(6), F(8)))
  sdf2 = Z
  for u in (Z, F(1,4), F(1,2), F(3,4), F(1), F(3,2), F(2), F(3), F(-1,2), F(-2)):
    df = abs(p3(u) - sgn(u)); df2 = df * df; le(("e1", u), df, e3_1(u)); le(("e2", u), df2, e3_2(u)); sdf2 += df2
  gs6 = (((2,1,-1,1),(1,-1,2,1),3),((1,-2,2,1),(-1,2,1,-1),2),((-1,2,1,2),(2,1,-1,1),3),
         ((1,1,2,-1),(1,2,-1,1),3),((2,-1,1,1),(2,1,1,-2),2),((-1,1,2,1),(-1,1,2,2),3))
  sgs = (1,1,1,-1,-1,-1)
  so = tuple(F(2*sum(sgs[k]*(2*(dot(ax,x)+dot(by,y)>=tv)-1) for k,(ax,by,tv) in enumerate(gs6))+1,2) for x in P4 for y in P4)
  sig2, gt1 = sum(s*s for s in so)/256, sum(abs(s)>4 for s in so)
  mw, ms = sum((p3(s/F(7))-sgn(s))**2 for s in so)/256, sum((p3(s/F(4))-sgn(s))**2 for s in so)/256
  lt("scb", ms, mw)
  ep = F(1,100); m4s = ep*(F(11)**4+F(9)**4)/2+(1-ep)
  p3p = ep*(p3(F(11,2))**2+p3(F(9,2))**2)/2; p3f = p3p+(1-ep)*(p3(F(1,2))**2)
  rec(log, "thm21_sliding_mpo_and_scale_norm",
    (len(csw), sdf2, sig2, gt1, mw, ms, m4s, p3p, p3f),
    (8, F(1974267773,100352), F(193,64), 4, F(26544349037,63274455776), F(833510877,3288334336), F(107,1), F(85746509,1225), F(3429896,49)))

  gs3 = (((3,2,-1,1),(2,-1,3,1),4),((1,-2,3,2),(-1,3,2,-1),3),((-2,3,1,2),(3,1,-2,2),4))
  ws, w0, D = (F(1, 3),) * 3, F(-1, 2), 3
  csg, bsg, fp, fn, bt = [], [], 0, 0, 0
  for ax, by, tv in gs3:
    av, bv = [dot(ax, x) - tv for x in P4], [dot(by, y) for y in P4]
    c, b, bc = med_tree(av, bv, D); csg.append(c); bsg.append(b); bt += bc
    for ix, iy in pr(R(16), repeat=2):
      ht, hm = int(av[ix] + bv[iy] >= 0), th(c, b, ix, iy)
      chk("hm", hm in (0, 1), True); fp += hm > ht; fn += hm < ht
  le("fnb", fn, bt); le("bb", bt, 3 * (256 // (1 << D)))
  def bj(gd):
    if not gd: return 256
    kx = Ct(tuple(csg[g][d][ix] for g, d in gd) for ix in R(16) if all(csg[g][d][ix] != 0 for g, d in gd))
    ky = Ct(tuple(bsg[g][d][iy] for g, d in gd) for iy in R(16) if all(bsg[g][d][iy] != 0 for g, d in gd))
    return sum(cx * ky[k] for k, cx in kx.items())
  ng, joins = {}, 0
  for rg in R(4):
    for G in cb(R(3), rg):
      ng[G] = sum(bj(tuple(zip(G, dg))) for dg in pr(R(D), repeat=rg)); joins += D ** rg
  def evm(sc, deg):
    co, out = {(): F(1)}, [F(1)]
    for _ in R(deg):
      nc = {}
      for G, val in co.items():
        nc[G] = nc.get(G, Z) + val * (w0 * sc)
        for g in R(3):
          G2 = G if g in G else tuple(sorted(G + (g,)))
          nc[G2] = nc.get(G2, Z) + val * (ws[g] * sc)
      co = nc; out.append(sum(val * F(ng[G], 256) for G, val in co.items()))
    return tuple(out)
  mm, msc = evm(F(1, 2), 10), evm(F(3, 2), 16)
  sbf, zbf, fbf = [], [], []
  for ix, x in enumerate(P4):
    for iy, y in enumerate(P4):
      sv = w0 + sum(ws[g] * (dot(gs3[g][0], x) + dot(gs3[g][1], y) >= gs3[g][2]) for g in R(3))
      sbf.append(sv); zbf.append(w0 + sum(ws[g] * th(csg[g], bsg[g], ix, iy) for g in R(3))); fbf.append(sgn(sv))
  for r in R(11): chk(("mm", r), mm[r], sum((z / 2) ** r for z in zbf) / 256)
  for r in R(17): chk(("ms", r), msc[r], sum((F(3, 2) * z) ** r for z in zbf) / 256)
  p3c, mt = ((1,F(15,7)), (3,F(-40,21)), (5,F(16,21))), F(sum(fbf), 256)
  def sq(m, s=0): return sum(c1*c2*m[s+r1+r2] for r1,c1 in p3c for r2,c2 in p3c)
  mum, etm = sum(c*mm[r] for r,c in p3c), (1-sq(mm))+F(2*bt,256)
  mus, ets = sum(c*msc[r] for r,c in p3c), (1-sq(msc))+4*msc[6]+2*sq(msc,6)+F(2*bt,256)
  e31t, q31 = sum(e3_1(F(3,2)*s) for s in sbf)/256, 5+4*(36**3)
  for z in zbf: le("qb", e3_1(F(3,2)*z), F(q31))
  le("qb3", e3_1(F(3)), F(q31)*(3**16)); le("qcm", ets, e31t+F((q31+2)*bt,256))
  le("cm", abs(mum-mt), etm); lt("em1", etm, F(1))
  le("cs", abs(mus-mt), ets); lt("esm", ets, etm); lt("sct", abs(mus-mt), abs(mum-mt))
  rec(log, "thm22_det_selfcert_pair_capp",
    (fp, fn, bt, joins, mt, mum, mus, etm, ets, q31),
    (0, 4, 4, 64, F(51,128), F(5416417,41803776), F(16139,57344), F(118931228179,126414618624), F(203290863,234881024), 186629))

  p6 = pb(6); fi = tuple((x[2]^x[3]) if (x[0]&x[1]) else (x[4]|x[5]) for x in p6)
  ifl = F(sum(fi[idx] != fi[idx^(1<<(5-i))] for idx in R(64) for i in R(6)), 64); ies = ifl/4; bvs = Z
  for blk in ((0,1), (2,3), (4,5)):
    grp = {}
    for x, v in zip(p6, fi): grp.setdefault(tuple(x[i] for i in R(6) if i not in blk), []).append(v)
    for vs in grp.values(): p1 = F(sum(vs), len(vs)); bvs += F(2,16)*p1*(1-p1)
  le("bvs", bvs, 2*ies); pws = F(1024)-(F(11,4)**5)*6; lt("pw", Z, pws)
  ofl, oes = F(6,32), F(6,128); chk("or4", ofl, 4*oes)
  rec(log, "thm22_thrite_blockvar_and_walls", (ifl, ies, bvs, ofl, oes, F(63,64), pws), (F(7,4), F(7,16), F(19,32), F(3,16), F(3,64), F(63,64), F(41135,512)))
  return (sig2, joins, bvs)

def loop3(log):
  esl = (F(256,27)-8, F(19683,64)-256, (8**14)-2*(7**14), F(4)-F(272,100))
  for i, sl in enumerate(esl): lt(("es", i), Z, sl)
  p216 = 1+16+C(16,2); lt("md2", p216, 1<<8)

  m12 = s_exp(12); chk("s00", m12[0][0], F(8, fc(25)))
  f12 = tuple(tuple(int(m12[i][j] >= F(1,8)) for j in R(13)) for i in R(13))
  sh2 = sum(len({(f12[i][c1], f12[i][c2]) for i in R(13)}) == 4 for c1, c2 in cb(R(13), 2))
  sh3 = sum(len({tuple(f12[i][c] for c in cs) for i in R(13)}) == 8 for cs in cb(R(13), 3))
  pats = {}
  for i in R(13): pats.setdefault(tuple(f12[i][c] for c in (1,4,8,11)), []).append(i)
  mvc = [[Z]*13 for _ in R(13)]
  for idxs in pats.values():
    for j in R(13):
      avg = F(sum(f12[i][j] for i in idxs), len(idxs))
      for i in idxs: mvc[i][j] = avg
  rkv = q_rk(mvc); le("phi", len(pats), 1+4+C(4,2)); le("rkv", rkv, len(pats))
  msev = F(sum((F(f12[i][j])-mvc[i][j])**2 for i in R(13) for j in R(13)), 169)
  rec(log, "thm31_vc_entropy_collapse",
    (sh2, sh3, len(pats), rkv, msev, p216, esl), (23, 0, 4, 4, F(29,676), 137, (F(40,27), F(3299,64), 3041600365406, F(32,25))))

  gts, esz2, ab12 = [], 0, None
  for M in (8, 12, 20):
    mat = s_exp(M)
    if M == 8: chk("rk3", q_rk(mat), 3)
    for rho in (F(1, 20), F(1, 8), F(1, 4)):
      neg = [[j for j in R(M + 1) if mat[i][j] < rho] for i in R(M + 1)]
      for s in neg: chk("int", (not s) or s == list(R(s[0], s[-1] + 1)), True)
      a, b = [s[0] if s else M + 1 for s in neg], [s[-1] if s else -1 for s in neg]
      for i in R(M): le(("am", M, i), a[i], a[i + 1]); le(("bm", M, i), b[i], b[i + 1])
      esz2 += sum((1 if mat[i][j] >= rho else -1) != sgn(3 - 2 * (j >= a[i]) - 2 * (j <= b[i])) for i in R(M + 1) for j in R(M + 1))
      if rho == F(1, 8):
        if M == 12: ab12 = (a, b)
        rs, cs = [], []
        for i in R(M + 1):
          if 0 <= b[i] <= M and a[i] <= b[i] and (not cs or b[i] > cs[-1]): rs.append(i); cs.append(b[i])
        gts.append(max(e - s for s in R(len(rs)) for e in R(s + 1, len(rs) + 1)
                       if all((mat[rs[u]][cs[v]] < rho) == (u >= v) for u in R(s, e) for v in R(s, e))))

  hsums = tuple(sum(F(1, abs(2 * (i - j) + 1)) for i in R(m) for j in R(m)) / m for m in (4, 8, 16))
  lt("hs1", hsums[0], hsums[1]); lt("hs2", hsums[1], hsums[2])
  a6 = [[F(1, 2 * (i - j) + 1) for j in R(6)] for i in R(6)]
  for i, j in pr(R(6), repeat=2): chk(("hsa", i, j), a6[i][j] * (1 if i >= j else -1), abs(a6[i][j]))
  piv6 = pd_minors([[(F(5, 2) if i == j else Z) - sum(a6[k][i] * a6[k][j] for k in R(6)) for j in R(6)] for i in R(6)])
  a12, b12 = ab12
  cz1, bz1, bc1 = med_tree([-a for a in a12], list(R(13)), 5)
  cz2, bz2, bc2 = med_tree(b12, [-j for j in R(13)], 5); chk("bc0", (bc1, bc2), (0, 0))
  badz = sum((g1 != th(cz1, bz1, i, j)) or (g2 != th(cz2, bz2, i, j)) or (3 - 2 * g1 - 2 * g2 != 2 * (1 - g1 - F(1, 4)) + 2 * (1 - g2 - F(1, 4)))
             for i in R(13) for j in R(13) for g1, g2 in ((j >= a12[i], j <= b12[i]),))
  rec(log, "thm31_sexp_split_port_and_hilbert_gt",
    (esz2, tuple(gts), hsums[0], hsums[1], len(piv6), badz), (0, (6, 8, 13), F(247, 105), F(137099, 45045), 6, 0))
  return (rkv, tuple(gts), badz)

def audit(): log = {}; return log, (loop1(log), loop2(log), loop3(log))

def mutations(good):
  def sw(k, i, v): t = list(good[k]); t[i] = v; return tuple(t)
  bad = {k: sw(k, i, v) for k, i, v in (
    ("thm11_osc_lagrange_and_shifted_dual", 4, 2), ("thm11_fosc_ip_equiv_and_proj", 3, F(1, 32)),
    ("thm12_crosscut_collapse_and_grid_rk", 2, 5), ("thm21_sliding_mpo_and_scale_norm", 0, 7),
    ("thm22_det_selfcert_pair_capp", 3, 63), ("thm22_thrite_blockvar_and_walls", 2, F(21, 32)),
    ("thm31_vc_entropy_collapse", 0, 22), ("thm31_sexp_split_port_and_hilbert_gt", 1, (6, 8, 12)))}
  same(tuple(bad), tuple(good))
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
  for nm, vs in zip(("loop1_osc_dichotomy_and_crosscut", "loop2_scalenorm_and_selfcert_capp", "loop3_split_port_76n_to_77w"), st, strict=True):
    print(nm, *vs)
  print("targeted_obligations_verified", negative_controls())
