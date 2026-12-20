"""Seam 75F v2."""
from bisect import bisect_left
from fractions import Fraction as F
from itertools import combinations, product
from math import comb

def eq(a, b, w):
 if a != b:
  raise RuntimeError((w, a, b))

def req(t, w):
 if not t:
  raise RuntimeError(w)

def slt(a, b):
 return a < b

def cdiv(a, b):
 return (a + b - 1) // b

def pos(sl):
 eq(sum(1 for s in (F(-1), F(0), F(1), F(2)) + sl if s <= 0), 2, "pos")

def bit(x, j):
 return (x >> j) & 1


def es_tf(ps, fn):
 n, tv = len(ps), []
 for m in range(1 << n):
  pr = F(1)
  for i in range(n):
   pr *= ps[i] if bit(m, i) else (F(1) - ps[i])
  tv.append(pr * F(fn(m)))
 for i in range(n):
  st, pi, qi = 1 << i, ps[i], F(1) - ps[i]
  nx = [F(0)] * (1 << n)
  for b in range(1 << n):
   if not (b & st):
    a0, a1 = tv[b], tv[b + st]
    nx[b], nx[b + st] = a0 + a1, (-pi) * a0 + qi * a1
  tv = nx
 es = [F(0)] * (n + 1)
 for sm in range(1 << n):
  dn = F(1)
  for i in range(n):
   if bit(sm, i):
    dn *= ps[i] * (F(1) - ps[i])
  es[sm.bit_count()] += (tv[sm] * tv[sm]) / dn
 return es, tv


def mtch(xs):
 if not xs:
  return [()]
 u, out = xs[0], []
 for i in range(1, len(xs)):
  for sub in mtch(xs[1:i] + xs[i + 1:]):
   out.append(((u, xs[i]),) + sub)
 return out


def eq_inf(n, blks, fn):
 b, sts = n // len(blks), (0,)
 for blk in blks:
  ch = tuple(combinations(blk, b // 2))
  sts = tuple(s + sum(1 << i for i in sub) for s in sts for sub in ch)
 fl = tot = 0
 for p in sts:
  vp = fn(p)
  for blk in blks:
   for i in blk:
    if bit(p, i):
     for j in blk:
      if not bit(p, j):
       tot += 1
       if vp != fn(p ^ (1 << i) ^ (1 << j)):
        fl += 1
 return F(n, 2) * F(fl, tot)


def j_band(n, blks, fn):
 ts, tot = 1 << n, F(0)
 for blk in blks:
  bq = len(blk)
  if slt(bq, 2):
   continue
  lo, hi = cdiv(bq, 4), (3 * bq) // 4
  bm, qs = sum(1 << i for i in blk), F(0)
  for p in range(ts):
   wq = (p & bm).bit_count()
   if not slt(wq, lo) and not slt(hi, wq):
    vp, fl = fn(p), 0
    for i in blk:
     if bit(p, i):
      for j in blk:
       if not bit(p, j) and vp != fn(p ^ (1 << i) ^ (1 << j)):
        fl += 1
    qs += F(fl, ts * wq * (bq - wq))
  tot += F(bq, 2) * qs
 return tot


def c_inf(n, fn):
 fl = 0
 for p in range(1 << n):
  vp = fn(p)
  for i in range(n):
   if bit(p, i) and vp != fn(p ^ (1 << i)):
    fl += 1
 return F(fl, 1 << (n - 1))


def ite_exp_tail(w):
 eq((slt(0, 1), slt(1, 1), slt(2, 1)), (True, False, False), "slt")
 eq((cdiv(0, 4), cdiv(4, 4), cdiv(5, 4)), (0, 1, 2), "cdiv")
 slks = []
 for p1 in (F(0), F(1, 5), F(1, 2), F(3, 4), F(1)):
  for p2 in (F(0), F(1, 3), F(1, 2), F(4, 5), F(1)):
   dl, v1, v2 = (p1 - p2) ** 2, p1 * (1 - p1), p2 * (1 - p2)
   eq(p1 * (1 - p2) + (1 - p1) * p2, dl + v1 + v2, "c0")
   lhs = dl + 2 * v1 + 2 * v2
   eq(lhs, 1 - ((1 - p1 - p2) ** 2), "q1")
   slks.append(1 - lhs)
 eq(min(slks), F(0), "qmin")
 eq((16 * (397 ** 3) - (1000 ** 3), 2 * (7072 ** 2) - (10000 ** 2), 2 * (5633 ** 3) - (7097 ** 3)), (1132368, 26368, 20440601), "kap")
 g6 = 16 * (600 ** 2)
 eq((g6, 2 * ((3 * 599) ** 2) - g6), (5760000, 698418), "gad")
 sw0 = F(1, 6) * (F(397, 1000) + 54 * (F(5633, 10000) ** 4))
 eq(sw0, F(29169588859197467, 30000000000000000), "sw0")
 mg = 8192
 m2 = mg * mg
 m3 = m2 * mg
 m9 = m3 * m3 * m3
 p3 = [i * i * i for i in range(mg + 1)]
 p9m = [p * p * p * mg for p in p3]
 rt, wb = bisect_left(p3, cdiv(m3, 2)), bisect_left(p3, m3 // 6) - 1
 eq((rt, wb), (6502, 4508), "grid")
 pos((F(2 * (rt ** 3) - m3), F(m3 - 2 * ((rt - 1) ** 3)), F(m3 - 6 * (wb ** 3)), F(6 * ((wb + 1) ** 3) - m3), 1 - sw0))
 g4n, one_s, mu_s = 5633 ** 4, (10000 ** 4) * m3 * m3, 397 * (10000 ** 4 // 1000) * m3
 bxs = mx = rsm = 0
 stk = [(0, rt, wb, mg, 0, mg)]
 while stk:
  rl, rh, wl, wh, fl, fh = stk.pop()
  rem = m9 - p3[wl] ** 3
  w1h, w2h = bisect_left(p9m, rem * fh), bisect_left(p9m, rem * (mg - fl))
  r3h, s3h = p3[rh], m3 - p3[rl]
  sh = bisect_left(p3, s3h)
  d1 = m2 - rh * w1h
  q1 = min(mg + rh + cdiv(rh * rh, mg), cdiv(s3h, d1))
  q2b = mg + sh + cdiv(sh * sh, mg)
  d2 = m2 - sh * w2h
  q2 = q2b if d2 == 0 else min(q2b, cdiv(r3h, d2))
  ln = p3[wh] * (mu_s + g4n * (q1 * q1 * q1 + q2 * q2 * q2))
  if slt(ln, one_s):
   bxs += 1
   rsm += rl + wl + fl
   if slt(mx, ln):
    mx = ln
   continue
  dr, dw, df = (rh - rl) * 6, (wh - wl) * 4, fh - fl
  if slt(dw, dr) and slt(df, dr):
   md = (rl + rh) // 2
   stk.extend(((rl, md, wl, wh, fl, fh), (md, rh, wl, wh, fl, fh)))
  elif slt(df, dw):
   md = (wl + wh) // 2
   stk.extend(((rl, rh, wl, md, fl, fh), (rl, rh, md, wh, fl, fh)))
  else:
   md = (fl + fh) // 2
   stk.extend(((rl, rh, wl, wh, fl, md), (rl, rh, wl, wh, md, fh)))
 eq((bxs, rsm, one_s - mx), (75278, 1033461444, 100485791763244827969187243648000), "bxs")
 ps7 = (F(2, 5), F(1, 3), F(3, 4), F(1, 5), F(2, 3), F(3, 5), F(1, 4))
 ib = lambda h, a, b: a if h else b
 ev7 = lambda m: ib(ib(bit(m, 0), 1 - bit(m, 1), bit(m, 2)), bit(m, 3) & (1 - bit(m, 4)), bit(m, 5) | (1 - bit(m, 6)))
 es7, _ = es_tf(ps7, ev7)
 ep = F(1, 1200)
 p7, d7 = sum(es7), sum((((1 + ep) ** j) - 1) * es7[j] for j in range(1, 8))
 lf = [(1, p, ep * p * (1 - p)) for p in ps7]
 gn = lambda c: (c[0], 1 - c[1], c[2])
 ga = lambda a, b: (a[0] + b[0], a[1] * b[1], b[1] * a[2] + a[1] * b[2] + a[2] * b[2])
 go = lambda a, b: (a[0] + b[0], 1 - (1 - a[1]) * (1 - b[1]), (1 - b[1]) * a[2] + (1 - a[1]) * b[2] + a[2] * b[2])
 gi = lambda h, a, b: (2 * h[0] + a[0] + b[0], h[1] * a[1] + (1 - h[1]) * b[1], (a[1] * (1 - b[1]) + (1 - a[1]) * b[1]) * h[2] + h[1] * a[2] + (1 - h[1]) * b[2] + h[2] * (a[2] + b[2]))
 na, nb, nc = gi(lf[0], gn(lf[1]), lf[2]), ga(lf[3], gn(lf[4])), go(lf[5], gn(lf[6]))
 nd = gi(na, nb, nc)
 nds = (na, nb, nc, nd)
 eq((nd, tuple(v[0] for v in nds)), ((12, p7, d7), (4, 2, 2, 12)), "ite7")
 islk = tuple((ep ** 12) * (F(sv) ** 4) * ((pv * (1 - pv)) ** 9) - (dv ** 12) for sv, pv, dv in nds)
 ps6 = (F(1, 3), F(2, 5), F(1, 4), F(3, 5), F(1, 5), F(2, 3))
 fg = lambda m: (1 if bit(m, 0) + bit(m, 1) + bit(m, 2) >= 2 else 0) & (1 - (1 if bit(m, 3) + bit(m, 4) + bit(m, 5) == 1 else 0))
 esg, _ = es_tf(ps6, fg)
 epg = F(1, 1800)
 pg, dg = sum(esg), sum((((1 + epg) ** j) - 1) * esg[j] for j in range(1, 7))
 eq((pg, dg), (F(3, 20), F(5490858127574000053, 33215062500000000000000)), "fgad")
 ps5 = (F(1, 5), F(2, 3), F(1, 4), F(3, 5), F(1, 3))
 ov1 = lambda m: (bit(m, 1) & bit(m, 2)) if bit(m, 0) else (bit(m, 3) | bit(m, 4))
 ov2 = lambda m: (bit(m, 0) | bit(m, 1)) & (bit(m, 2) | bit(m, 3))
 eso, _ = es_tf(ps5, lambda m: ov1(m) & ov2(m))
 wt3, d2o = eso[4] + eso[5], 2 * 4 * 4
 d1o = 2 * 4 * (4 + 6 * 4 * d2o)
 eq((sum(eso), wt3, d2o, d1o), (F(167, 450), F(17, 5625), 32, 6176), "ov")
 vc = tuple(F(9) / (F(13) + al) for al in (F(0), F(1, 4), F(1, 3)))
 eq((vc, F(9) / (F(12) + F(5, 4))), ((F(9, 13), F(36, 53), F(27, 40)), F(36, 53)), "vc")
 pos(islk + (((F(9, 4) * epg) ** 12) * (F(2) ** 4) * ((pg * (1 - pg)) ** 9) - (dg ** 12), vc[2] - F(2, 3), F(d1o - 6 * 4 * d2o)))
 w["ite_exp_tail"] = (F(bxs), p7, d7, dg, wt3, vc[1])


def read_obstructions(w):
 fp = lambda m: (bit(m, 0) ^ bit(m, 1)) | (bit(m, 2) & bit(m, 3) & bit(m, 4) & bit(m, 5))
 esp, tvp = es_tf((F(1, 2),) * 6, fp)
 ac = sum(1 for i in range(6) if any(fp(m) != fp(m ^ (1 << i)) for m in range(64)))
 wx = (tvp[3] * tvp[3]) / F(1, 16)
 eq((ac, F(8, ac), wx, esp[2]), (6, F(4, 3), F(225, 1024), F(231, 1024)), "pad")
 i9 = F(1, 4) * (F(3, 2) ** 9)
 eq((i9, 3 ** 12 - 2 ** 19, 8 * (i9 ** 2) - F(729), F(512) - (i9 ** 2)), (F(19683, 2048), 7153, F(5214537, 524288), F(1760063159, 4194304)), "ite9")
 u2, ep = (F(1, 2), F(1, 2)), F(1, 10)
 g1 = lambda m: bit(m, 0) | bit(m, 1)
 g2 = lambda m: (1 - bit(m, 0)) | (1 - bit(m, 1))
 e1, _ = es_tf(u2, g1)
 e2, _ = es_tf(u2, g2)
 ex, _ = es_tf(u2, lambda m: g1(m) & g2(m))
 d1 = ep * e1[1] + (((1 + ep) ** 2) - 1) * e1[2]
 d2 = ep * e2[1] + (((1 + ep) ** 2) - 1) * e2[2]
 dx = ep * ex[1] + (((1 + ep) ** 2) - 1) * ex[2]
 ir = sum(e2) * d1 + sum(e1) * d2 + d1 * d2
 eq((sum(e1), sum(e2), sum(ex), dx, ir, dx - ir), (F(3, 4), F(3, 4), F(1, 2), F(21, 400), F(100081, 2560000), F(34319, 2560000)), "xor2")
 m1, m2 = (2, 2, 1, 0, 0), (0, 0, 1, 2, 2)
 mp = tuple(a + b for a, b in zip(m1, m2))
 sh = sum(1 for a, b in zip(m1, m2) if slt(0, a) and slt(0, b))
 eq((max(m1), max(m2), max(mp), sh), (2, 2, 2, 1), "plat")
 ts = lambda m: (bit(m, 0) | (1 - bit(m, 3))) & (bit(m, 1) | (1 - bit(m, 4))) & (bit(m, 2) | (1 - bit(m, 5))) & bit(m, 6)
 ps = F(sum(ts(m) for m in range(128)), 128)
 vs = ps * (1 - ps)
 td = lambda m: ts((m & 7) | ((m & 7) << 3) | ((m & 8) << 3))
 pd = F(sum(td(m) for m in range(16)), 16)
 vd = pd * (1 - pd)
 eq((ps, vs, vd), (F(27, 128), F(2727, 16384), F(1, 4)), "split")
 p16 = F(1, 2) * (F(3, 4) ** 16)
 sr12 = (4 ** 12) * (33 ** 4) * ((p16 * (1 - p16)) ** 9)
 qadd = lambda x, y: (x[0] + y[0], x[1] + y[1])
 qmul = lambda x, y: (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

 def qlt(x, y):
  da, db = x[0] - y[0], x[1] - y[1]
  u = 2 * da - db
  if db == 0:
   return slt(u, 0)
  if slt(0, db):
   return slt(u, 0) and slt(5 * db * db, u * u)
  return True if not slt(0, u) else slt(u * u, 5 * db * db)

 zq = (F(0), F(0))
 eq((qlt((F(1), F(0)), zq), qlt((F(-1), F(0)), zq), qlt((F(-1), F(1)), zq), qlt((F(-1), F(2)), zq), qlt((F(1), F(-2)), zq), qlt((F(2), F(-2)), zq), qlt((F(-1), F(-1)), zq)), (False, True, True, False, True, False, True), "qlt")
 pv, qv = (F(0), F(1)), (F(1), F(-1))
 v1 = lambda m: (bit(m, 0) & bit(m, 1)) | (bit(m, 2) & bit(m, 3))
 mv1, pivs = zq, [zq for _ in range(4)]
 for m in range(16):
  wt = (F(1), F(0))
  for i in range(4):
   wt = qmul(wt, pv if bit(m, i) else qv)
  if v1(m):
   mv1 = qadd(mv1, wt)
  for i in range(4):
   if v1(m) != v1(m ^ (1 << i)):
    pivs[i] = qadd(pivs[i], wt)
 mem = {}

 def odt(st):
  if st in mem:
   return mem[st]
  vls = {v1(m) for m in range(16) if all(st[i] == 2 or bit(m, i) == st[i] for i in range(4))}
  if len(vls) == 1:
   mem[st] = zq
   return zq
  bst = None
  for i in range(4):
   if st[i] == 2:
    c0, c1 = odt(st[:i] + (0,) + st[i + 1:]), odt(st[:i] + (1,) + st[i + 1:])
    cd = qadd((F(1), F(0)), qadd(qmul(qv, c0), qmul(pv, c1)))
    if bst is None or qlt(cd, bst):
     bst = cd
  mem[st] = bst
  return bst

 opt1 = odt((2, 2, 2, 2))
 opt2 = qmul(opt1, opt1)
 dv2a = opt2[0] - F(1, 2) * opt2[1]
 eq((mv1, tuple(pivs), opt1, opt2, dv2a), (pv, (qv,) * 4, (F(2), F(1)), (F(5), F(3)), F(7, 2)), "val")
 pos((F(1) - sr12, F(5) * ((opt2[1] * F(1, 2)) ** 2) - ((F(4) - dv2a) ** 2), vd - vs))
 w["read_obstructions"] = (esp[2], i9, dx - ir, vs, dv2a)


def nullspace_vc_b2(w):
 bs = (170, 204, 240)
 eq(len({tuple(1 if (bm & (1 << j)) else 0 for bm in bs) for j in range(8)}), 8, "v8")
 pb = (1 << 0) | (1 << 3) | (1 << 4) | (1 << 7)
 pts = tuple(pb ^ (15 if (xi & 1) else 0) ^ (240 if (xi & 2) else 0) for xi in range(4))
 eq({tuple((p & bm).bit_count() for bm in bs) for p in pts}, {(2, 2, 2)}, "ns3")
 ins = lambda fn: F(sum(1 for x in range(4) if fn(pts[x]) != fn(pts[x ^ 1])) + sum(1 for x in range(4) if fn(pts[x]) != fn(pts[x ^ 2])))
 d0 = ins(lambda p: bit(p, 0))
 sx = lambda p: ((p & 170).bit_count() & 1) ^ ((p & 204).bit_count() & 1) ^ ((p & 240).bit_count() & 1)
 eq((d0, c_inf(8, sx), ins(sx)), (F(4), F(4), F(0)), "nscr")
 pm4 = tuple(sum(((xi >> q) & 1) * (3 << (2 * q)) for q in range(4)) for xi in range(16))
 rp4 = lambda p: bit(p, 0) ^ bit(p, 2) ^ bit(p, 4) ^ bit(p, 6)
 ip4 = F(2) * sum(F(sum(1 for x in range(16) if rp4(pm4[x]) != rp4(pm4[x ^ (1 << q)])), 16) for q in range(4))
 eq((ip4, F(9, 4) - 2 * F(1, 16), F(9, 4) - 2 * F(1, 4)), (F(8), F(17, 8), F(7, 4)), "pcex")
 gn = lambda p: ((bit(p, 0) | bit(p, 4)) & (1 - bit(p, 1))) | (bit(p, 2) & bit(p, 5))
 al, ig = F(sum(gn(p) for p in pts), 4), ins(gn)
 slk = 4 * al * (1 - al) * (16 * 3 + 16 * 2) - ig * ig
 eq((al, ig, slk), (F(3, 4), F(4), F(44)), "nsjk")
 bl, at = (3, 15, 63), {}
 for j in range(8):
  at.setdefault(tuple(1 if (bm & (1 << j)) else 0 for bm in bl), []).append(j)
 lp = tuple(tuple(v) for v in at.values())
 eq((len(lp), comb(3, 0) + comb(3, 1)), (4, 4), "sau")
 ly = lambda p: ((p & 3).bit_count() & 1) ^ ((1 if (p & 15).bit_count() >= 2 else 0) & ((p & 63).bit_count() & 1))
 lsl, lvn = eq_inf(8, (tuple(range(8)),), ly), eq_inf(8, lp, ly)
 eq((lsl, lvn), (F(76, 35), F(0)), "saucr")
 pos((ip4 - F(4), F(17, 8) - F(2), F(2) - F(7, 4)))
 w["nullspace_vc_b2"] = (d0, ig, slk, lsl, ip4)


def banded_crt_b2(w):
 bps = tuple(F(sum(comb(b, q) for q in range(cdiv(b, 4), (3 * b) // 4 + 1)), 1 << b) - F(1, 2) for b in range(2, 9))
 eq(bps, (F(0), F(1, 4), F(3, 8), F(1, 8), F(9, 32), F(3, 8), F(55, 128)), "bps")
 jb10 = j_band(10, (tuple(range(10)),), lambda p: (p & 15).bit_count() & 1)
 cf10 = F(sum(comb(10, q) for q in range(3, 8)), 1024) * F(4 * 6, 9)
 eq((jb10, cf10, 3 * (jb10 ** 2) - F(16)), (F(19, 8), F(19, 8), F(59, 64)), "p10")
 up = ((0, 1, 2, 3, 4), (5, 6), (7,))

 def mk_gm(pr, qrs):
  def fn(p):
   wt = p.bit_count()
   if slt(4, wt):
    return 1
   if slt(wt, 4):
    return 0
   return 1 if (sum(j for j in range(8) if bit(p, j)) % pr) in qrs else 0
  return fn

 gm3 = mk_gm(3, {1})
 px = lambda p: (sum(bit(p, i) for i in up[0]) & 1) ^ (sum(bit(p, i) for i in up[1]) & 1) ^ bit(p, 7)
 hb = lambda p: px(p) ^ gm3(p)
 jg, cg = j_band(8, up, gm3), c_inf(8, gm3)
 jx, cx = j_band(8, up, px), c_inf(8, px)
 jh, ch = j_band(8, up, hb), c_inf(8, hb)
 eq((sum(gm3(p) for p in range(256)), jg, 2 * cg, jx, cx, jh, ch), (117, F(53, 128), F(35, 8), F(0), F(8), F(53, 128), F(93, 16)), "hyb")

 def mk_em(pr, qrs):
  def ly(p, ar):
   wt = p.bit_count()
   if not slt(wt, ar + 1):
    return 1
   if slt(wt, ar):
    return 0
   return 1 if (sum(j for j in range(8) if bit(p, j)) % pr) in qrs else 0
  bad = sum(1 for ar in range(2, 7) for p in range(256) for i in range(8) if not bit(p, i) and slt(ly(p + (1 << i), ar), ly(p, ar)))
  eq(bad, 0, "mon")
  return lambda p: sum(ly(p, ar) ^ (0 if slt(p.bit_count(), ar + 1) else 1) for ar in range(2, 7)) & 1

 em3, em7 = mk_em(3, {1}), mk_em(7, {1, 2, 4})
 je = j_band(8, up, em3)
 macs = (((0, 1, 2, 3), (4, 5, 6, 7)), ((0, 1, 2, 3, 4, 5), (6, 7)), (tuple(range(8)),))
 mmc = tuple(max(j_band(8, mp, em3), j_band(8, mp, em7)) for mp in macs)
 mm = min(max(j_band(8, m, em3), j_band(8, m, em7)) for m in mtch(tuple(range(8))))
 qr71 = {(x * x) % 71 for x in range(1, 71)}
 e71 = lambda p: (1 if (sum(j for j in range(4) if bit(p, j)) % 71) in qr71 else 0) if p.bit_count() == 2 else 0
 jb71 = j_band(4, ((0, 1), (2, 3)), e71)
 eq((je, mmc, mm, jb71), (F(449, 384), (F(23, 12), F(157, 96), F(2653, 1280)), F(53, 64), F(0)), "ev")
 pos((F(1, 2) - F(4, 9), 2 * cg - jg, mm - jg, min(mmc) - mm))
 w["banded_crt_b2"] = (jg, jh, jb10, je, mm)


def gmul(a, b, d, pl):
 r, tp = 0, 1 << d
 for _ in range(d):
  if b & 1:
   r ^= a
  a <<= 1
  if a & tp:
   a ^= pl
  b >>= 1
 return r

def gtr(u, d, pl):
 c, ac = u, 0
 for _ in range(d):
  ac ^= c
  c = gmul(c, c, d, pl)
 return ac & 1

def nu2(x, h):
 out = idx = 0
 for i in range(h):
  if bit(x, i):
   out |= 1 << idx
  idx += 1
 for i in range(h):
  for j in range(i + 1, h):
   if bit(x, i) and bit(x, j):
    out |= 1 << idx
   idx += 1
 return out

def b2e(nd, p):
 op = nd[0]
 if op == "v":
  return bit(p, nd[1])
 return (b2e(nd[1], p) & b2e(nd[2], p)) if op == "a" else (b2e(nd[1], p) ^ b2e(nd[2], p))

def b2l(nd):
 return 1 if nd[0] == "v" else b2l(nd[1]) + b2l(nd[2])


def split_kurtosis_b2(w):
 nv = [nu2(x, 4) for x in range(16)]
 ms4 = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))
 ie = le = av = 0
 mem, mjb = F(100), F(100)
 for z in range(1, 16):
  for m in ms4:
   (u0, v0), (u1, v1) = m
   pb = (1 << u0) | (1 << u1)
   d0, d1 = (1 << u0) | (1 << v0), (1 << u1) | (1 << v1)
   sm = sj = F(0)
   for y in range(16):
    wv = gmul(nv[y], nv[z], 10, 1033)
    qf = lambda p, wv=wv: gtr(gmul(nv[p], wv, 10, 1033), 10, 1033)
    im, ij = eq_inf(4, m, qf), j_band(4, m, qf)
    sm += im
    sj += ij
    q0, q1, q2, q3 = qf(pb), qf(pb ^ d0), qf(pb ^ d1), qf(pb ^ d0 ^ d1)
    b01 = q0 ^ q1 ^ q2 ^ q3
    ex = (F(1, 2) if b01 else F(q0 ^ q1)) + (F(1, 2) if b01 else F(q0 ^ q2))
    if im != ex:
     ie += 1
    if slt(im, F(b01)):
     le += 1
   av += 1
   mem, mjb = min(mem, sm / 16), min(mjb, sj / 16)
 eq((av, ie, le, mem, mjb), (45, 0, 0, F(1, 2), F(21, 64)), "ver")
 ra = ("a", ("x", ("v", 0), ("v", 1)), ("x", ("v", 2), ("v", 3)))
 rl = lambda u, v: (bit(u, 0) + bit(u, 1)) * (bit(v, 0) + bit(v, 1))
 s2 = s4 = so = sd = 0
 for u0, u1, v0, v1 in product(range(4), repeat=4):
  dl = rl(u0, v0) - rl(u0, v1) - rl(u1, v0) + rl(u1, v1)
  s2 += dl * dl
  s4 += dl ** 4
  do = (bit(u0, 0) | bit(v0, 0)) - (bit(u0, 0) | bit(v1, 0)) - (bit(u1, 0) | bit(v0, 0)) + (bit(u1, 0) | bit(v1, 0))
  so += do * do
  dd = bit(u0, 0) - bit(u0, 0) - bit(u1, 0) + bit(u1, 0)
  sd += dd * dd
 kr, vo, rlvs = F(s4, 256) / (F(s2, 256) ** 2), F(so, 256), b2l(ra)
 eq((sum(b2e(ra, p) for p in range(16)), rlvs, kr, vo, sd), (4, 4, F(25, 4), F(1, 4), 0), "rk1")
 prs = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
 dc = ml = 0
 for mk in range(64):
  rt = [sum(bit(p, prs[e][0]) & bit(p, prs[e][1]) for e in range(6) if bit(mk, e)) & 1 for p in range(16)]
  ot, tms = tuple(rt), []
  for _ in range(2):
   bm = [[(rt[0] ^ rt[1 << i] ^ rt[1 << j] ^ rt[(1 << i) | (1 << j)]) if i != j else 0 for j in range(4)] for i in range(4)]
   pv = next(((i, j) for i in range(4) for j in range(i + 1, 4) if bm[i][j]), None)
   if pv is None:
    break
   i0, j0 = pv
   la = sum(1 << k for k in range(4) if bm[k][j0])
   lb = sum(1 << k for k in range(4) if bm[i0][k])
   tms.append((la, lb))
   for p in range(16):
    rt[p] ^= ((p & la).bit_count() & 1) & ((p & lb).bit_count() & 1)
  c0 = rt[0]
  l0 = sum(1 << i for i in range(4) if (rt[1 << i] ^ c0))
  rc = tuple(c0 ^ ((p & l0).bit_count() & 1) ^ (sum(((p & la).bit_count() & 1) & ((p & lb).bit_count() & 1) for la, lb in tms) & 1) for p in range(16))
  eq(rc, ot, "drec")
  dc += 1
  ml = max(ml, l0.bit_count() + sum(la.bit_count() + lb.bit_count() for la, lb in tms))
 eq((dc, ml), (64, 10), "d64")
 w["split_kurtosis_b2"] = (mem, mjb, kr, vo, F(ml))


REFERENCE = {
 "ite_exp_tail": (F(75278), F(109, 360), F(45245089691917, 149299200000000000), F(5490858127574000053, 33215062500000000000000), F(17, 5625), F(36, 53)),
 "read_obstructions": (F(231, 1024), F(19683, 2048), F(34319, 2560000), F(2727, 16384), F(7, 2)),
 "nullspace_vc_b2": (F(4), F(4), F(44), F(76, 35), F(8)),
 "banded_crt_b2": (F(53, 128), F(53, 128), F(19, 8), F(449, 384), F(53, 64)),
 "split_kurtosis_b2": (F(1, 2), F(21, 64), F(25, 4), F(1, 4), F(10)),
}


def witness():
 r = {}
 for fn in (ite_exp_tail, read_obstructions, nullspace_vc_b2, banded_crt_b2, split_kurtosis_b2):
  fn(r)
 return r


def data_checks():
 rec = witness()
 tests = {k: (lambda obj, key=k: obj[key] == REFERENCE[key]) for k in REFERENCE}
 damages = {}
 for k, orig in rec.items():
  for i, val in enumerate(orig):
   alt = orig[:i] + (val + 1,) + orig[i + 1:]
   eq((type(alt), len(alt)), (tuple, len(orig)), "shape")
   damages[f"{k}-{i}"] = k, {**rec, k: alt}
 return rec, tests, damages


def main():
 rec, tests, damages = data_checks()
 eq(rec.keys(), REFERENCE.keys(), "obligations")
 for k, fn in tests.items():
  req(fn(rec), k)
 for lab, (k, damage) in damages.items():
  req(not tests[k](damage), lab)
 print("75F v2 exact replay")
 print("1  ITE-DM & feedback-gadget exp-tail: 75278-box dual<1 (c*=1/400), ITE7 & Gad6<=Psi, rev-deg v(1/4)=36/53")
 print("2  Bounded-read obstructions: avg-read 4/3 W2=231/1024, ITE9 3^12>2^19, Valiant DP E[Q]=(7+3sqrt5)/2")
 print("3  DM-Nullspace-JK & Sauer-VC: shatter-3 (2,2,2)->0, RO-par4 cex 8>4, Sauer d*=1 r=3 (76/35->0)")
 print("4  Banded Venn-swap & CRT-Paley: XOR^gm3=53/128<=35/8, N=10 par4 cex=19/8, multislice min=53/64 (p=71->0)")
 print("5  SPLIT PORT 74X->75F: 720/720 contr & 45 Y-avgs>=1/2 (21/64), lift-kurt=25/4 RO-4, 64 sqfree Dickson<=10")
 print("named damages", len(damages))


if __name__ == "__main__":
 main()
