"""Seam 77F."""
from fractions import Fraction as F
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
 eq(sum(1 for s in (F(-1), F(0), F(1), F(2)) + sl if not slt(F(0), s)), 2, "pos")


def bit(x, j):
 return (x >> j) & 1


def fw_l1(n, fn):
 f = [F(1 - 2 * fn(m)) for m in range(1 << n)]
 for s in range(n):
  h = 1 << s
  for i in range(0, 1 << n, 2 * h):
   for j in range(i, i + h):
    x, y = f[j], f[j + h]
    f[j], f[j + h] = x + y, x - y
 return sum(abs(v) for v in f) / F(1 << n)


def es_tf(ps, fn):
 n, tv, prv = len(ps), [], []
 for m in range(1 << n):
  pr = F(1)
  for i in range(n):
   pr *= ps[i] if bit(m, i) else (F(1) - ps[i])
  prv.append(pr)
  tv.append(pr * F(fn(m)))
 for i in range(n):
  st, pi, qi = 1 << i, ps[i], F(1) - ps[i]
  nx = [None] * (1 << n)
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
 return es, tv, prv


def itr(ps, tv, d):
 n = len(ps)
 cur = [tv[sm] if not slt(d, sm.bit_count()) else F(0) for sm in range(1 << n)]
 for i in range(n):
  st, pi, qi = 1 << i, ps[i], F(1) - ps[i]
  iv = F(1) / (pi * qi)
  nx = [None] * (1 << n)
  for b in range(1 << n):
   if not (b & st):
    c0, c1 = cur[b], cur[b + st] * iv
    nx[b], nx[b + st] = c0 - pi * c1, c0 + qi * c1
  cur = nx
 return cur


def blk_j(n, fv, bm):
 bq = bm.bit_count()
 if slt(bq, 2):
  return F(0)
 lo, hi, ts = cdiv(bq, 4), (3 * bq) // 4, 1 << n
 el = [i for i in range(n) if bit(bm, i)]
 qs = F(0)
 for p in range(ts):
  wq = (p & bm).bit_count()
  if not slt(wq, lo) and not slt(hi, wq):
   vp, fl = fv[p], 0
   for i in el:
    if bit(p, i):
     for j in el:
      if not bit(p, j) and vp != fv[p ^ (1 << i) ^ (1 << j)]:
       fl += 1
   qs += F(fl, ts * wq * (bq - wq))
 return F(bq, 2) * qs


def bs_vec(n, fn):
 fv = [fn(p) for p in range(1 << n)]
 return [blk_j(n, fv, bm) for bm in range(1 << n)]


def xor_annih_pack(w):
 def ker_fl(n, rows):
  fl = [sum(r[p ^ d] ^ r[p] for r in rows for p in range(1 << n)) for d in range(1 << n)]
  return tuple(d for d, v in enumerate(fl) if v == 0), sum(fl)

 def f_mix(xv, pv, yv):
  x0, x1, y1, y2 = bit(xv, 0), bit(xv, 1), bit(yv, 0), bit(yv, 1)
  return (x0 & y1) ^ y2 ^ (bit(pv, 0) ^ bit(pv, 3) ^ bit(pv, 7)) ^ ((x0 | x1) & (bit(pv, 1) ^ bit(pv, 4))) ^ ((bit(pv, 2) ^ bit(pv, 5)) & (bit(pv, 4) ^ bit(pv, 6)))

 kmx, smx = ker_fl(8, [[f_mix(x, p, y) for p in range(256)] for x in range(4) for y in range(4)])
 ksh, ssh = ker_fl(8, [[bit(p, 0) ^ (bit(p, 1) & bit(p, 2)) ^ (bit(p, 3) & bit(p, 4)) for p in range(256)]])
 m2w = fw_l1(6, lambda m: bit(m >> 2, m & 3))
 km2, sm2 = ker_fl(4, [[bit(p, c) for p in range(16)] for c in range(4)])
 eq((len(kmx), smx, f_mix(0, 0, 1), f_mix(1, 0, 1), f_mix(1, 0, 3), len(ksh), ssh, m2w, km2, sm2), (16, 524288, 0, 1, 0, 8, 32768, F(4), (0,), 512), "ak")

 def f_top(c1, p, y):
  b0 = bit(p, 0) ^ (bit(y, 0) & (bit(p, 0) ^ bit(p, 1)))
  b1 = bit(p, 2) ^ bit(p, 0) ^ (bit(y, 1) & (bit(p, 0) ^ bit(p, 1) ^ bit(p, 2) ^ bit(p, 3)))
  return b0 ^ (c1 & b1)

 shv = [sum(F(sum(1 for c in range(4) if f_top(bit(c, 1), p, y) != f_top(bit(c, 1), p ^ d, y)), 4) for y in range(4)) for p in range(16) for d in range(1, 16)]
 eq((min(shv), max(shv)), (F(1), F(4)), "shc")

 l1m, l2m = 0b1011010111001010, 0b0110110010110101
 blks = []
 for atom in (list(range(8)), list(range(8, 16))):
  rem = list(atom)
  for _ in range(4):
   if slt(len(rem), 4):
    break
   sub, fnd = rem[:4], 0
   for sm in range(1, 16):
    dm = sum(1 << sub[idx] for idx in range(4) if bit(sm, idx))
    if (((dm & l1m).bit_count() & 1) | ((dm & l2m).bit_count() & 1) | (dm.bit_count() & 1)) == 0:
     fnd = dm
     break
   req(fnd != 0, "gf")
   blks.append(fnd)
   rem = [u for u in rem if not bit(fnd, u)]
 bsz = tuple(b.bit_count() for b in blks)
 p0 = 0
 for bm in blks:
  els = [i for i in range(16) if bit(bm, i)]
  for i in els[:len(els) >> 1]:
   p0 |= 1 << i
 sg = lambda p: ((p & 0x00FF).bit_count(), (p & 0xFF00).bit_count(), (p & l1m).bit_count() & 1, (p & l2m).bit_count() & 1)
 sig0 = sg(p0)
 for xi in range(1 << len(blks)):
  px = p0
  for q, bm in enumerate(blks):
   if bit(xi, q):
    px ^= bm
  eq(sg(px), sig0, "frz")
 eq((bsz, sum(bsz), sig0), ((2, 2, 2, 4, 2), 12, (3, 3, 1, 0)), "gpk")

 g6 = lambda p: ((bit(p, 0) & bit(p, 1)) | ((1 - bit(p, 2)) & bit(p, 4))) | bit(p, 5)
 dm6, ds6, ls6 = (5, 18, 32), (2, 2, 1), (2, 2, 1)
 ones, fls = 0, [0, 0, 0]
 for xi in range(8):
  px = 2 ^ (dm6[0] if bit(xi, 0) else 0) ^ (dm6[1] if bit(xi, 1) else 0) ^ (dm6[2] if bit(xi, 2) else 0)
  eq((bit(px, 0), bit(px, 4), bit(px, 5)), (bit(xi, 0), bit(xi, 1), bit(xi, 2)), "pxc")
  vx = g6(px)
  ones += vx
  for q in range(3):
   if vx != g6(px ^ dm6[q]):
    fls[q] += 1
 al6 = F(ones, 8)
 id6 = sum(F(ds6[q] * fls[q], 8) for q in range(3))
 jk6 = 4 * al6 * (F(1) - al6) * F(sum(ds6[q] * ds6[q] * ls6[q] for q in range(3)))
 sj1, sj2 = jk6 - id6 * id6, F(20) - jk6
 eq((id6, jk6, sj1, sj2), (F(5, 2), F(51, 4), F(13, 2), F(29, 4)), "jk1")

 r12 = [sum(j for j in range(12) if bit(p, j)) % 3 for p in range(4096)]
 fv12 = [1 if (p.bit_count() in (4, 6, 7, 9) and r12[p] == 1) else 0 for p in range(4096)]
 jm3 = sum(blk_j(12, fv12, sum(1 << (3 * a + r) for a in range(4))) for r in range(3))
 jpr = sum(blk_j(12, fv12, (1 << (2 * r)) | (1 << (2 * r + 1))) for r in range(6))

 def crt_p(s):
  p00 = min(s)
  ks = tuple(sorted(p00 ^ q for q in s if all((p ^ p00 ^ q) in s for p in s)))
  return len(s), ks, sum(1 for q in s for p in s if (p ^ p00 ^ q) not in s)

 c1 = crt_p({p for p in range(4096) if p.bit_count() == 6 and r12[p] == 1})
 cz = crt_p({p for p in range(4096) if p.bit_count() == 6 and r12[p] != 0})
 eq1, esh = F(9, 4) - F(1, 6), F(17, 8)
 eq((jm3, jpr, c1, cz, eq1, esh), (F(0), F(627, 512), (306, (0,), 75686), (612, (0, 4095), 259040), F(25, 12), F(17, 8)), "crtw")
 pos((sj1, sj2, eq1 - F(2), esh - F(2), jpr - F(1)))
 w["xor_annih_pack"] = (F(len(kmx)), m2w, F(sum(bsz)), id6, jpr)


def ham_cycle_b2(w):
 def cx(ts):
  nd = ts[0]
  for t in ts[1:]:
   nd = ("x", nd, t)
  return nd

 def st(nd, c):
  if nd[0] == "p":
   c[nd[1]] += 1
   return 1, 0, 0
  l1, a1, x1 = st(nd[1], c)
  l2, a2, x2 = st(nd[2], c)
  return l1 + l2, a1 + a2 + (1 if nd[0] == "a" else 0), x1 + x2 + (1 if nd[0] == "x" else 0)

 def ev(nd, p):
  return bit(p, nd[1]) if nd[0] == "p" else ((ev(nd[1], p) & ev(nd[2], p)) if nd[0] == "a" else (ev(nd[1], p) ^ ev(nd[2], p)))

 pres = []
 for n in (6, 7):
  ast = cx([("a", ("p", j), ("p", (j + 1) % n)) for j in range(n)])
  fts = [("a", ("p", i), ("x", ("p", i - 1), ("p", (i + 1) % n))) for i in range(1, n - (n & 1), 2)]
  fast = cx(fts + ([("a", ("p", n - 1), ("p", 0))] if (n & 1) else []))
  c1, c2 = [0] * n, [0] * n
  eq((st(ast, c1), tuple(c1)), ((2 * n, n, n - 1), (2,) * n), "ast")
  efc = tuple(2 if (j == n - 1 and (n & 1)) else (2 - (j & 1)) for j in range(n))
  eq((st(fast, c2), tuple(c2)), (((3 * n + 1) // 2, (n + 1) // 2, n - 1), efc), "fast")
  qfn = lambda p, n=n: sum(bit(p, j) & bit(p, (j + 1) % n) for j in range(n)) & 1
  for pv in range(1 << n):
   eq((ev(ast, pv), ev(fast, pv)), (qfn(pv), qfn(pv)), "evq")
  bsc = bs_vec(n, qfn)

  def walk(rem):
   if rem == 0:
    yield F(0), 0
    return
   lsb = rem & -rem
   rest = rem ^ lsb
   rb = [i for i in range(n) if bit(rest, i)]
   for sm in range(1 << len(rb)):
    bm = lsb
    for ki, bi in enumerate(rb):
     if bit(sm, ki):
      bm |= 1 << bi
    bq = bm.bit_count()
    aa = bq if not slt(bq, 2) else 0
    sa = bsc[bm]
    for ss, asb in walk(rest ^ (bm ^ lsb)):
     yield sa + ss, aa + asb

  pcnt, mn, mx = 0, F(100), F(0)
  for sc, ac in walk((1 << n) - 1):
   if ac == 0:
    continue
   pcnt += 1
   rt = sc / F(ac)
   if slt(rt, mn):
    mn = rt
   if slt(mx, rt):
    mx = rt
  pres.append((pcnt, mn, mx, bsc[(1 << n) - 1]))
 eq(tuple(pres), ((202, F(1, 8), F(43, 192), F(43, 32)), (876, F(1, 8), F(7, 30), F(49, 30))), "prt")

 def ho(m, wt, s):
  return sum(F(comb(s, j) * comb(m - s, wt - j), comb(m, wt)) for j in range(1, s + 1, 2) if not slt(wt, j) and not slt(m - s, wt - j))

 pf = min(sum(F(comb(b, wt), 1 << b) * ho(b - 2, wt - 1, s) for wt in range(cdiv(b, 4), (3 * b) // 4 + 1)) for b in range(4, 16) for s in (2, 4) if not slt(b - 2, s))
 ch = F(15, 16) * (F(1, 2) - F(4 * 14, 16 * 16))
 q6 = lambda p: sum(bit(p, j) & bit(p, (j + 1) % 6) for j in range(6)) & 1
 b6 = bs_vec(6, q6)
 isl = inl = F(0)
 for m in range(8):
  ps = sum((1 << r) if bit(m, r) else (1 << (r + 3)) for r in range(3))
  pn = sum(((1 << r) | (1 << (r + 3))) for r in range(3) if bit(m, r))
  for r in range(3):
   dm = (1 << r) | (1 << (r + 3))
   if q6(ps) != q6(ps ^ dm):
    isl += F(1, 8)
   if q6(pn) != q6(pn ^ dm):
    inl += F(2, 8)
 j6 = sum(b6[(1 << r) | (1 << (r + 3))] for r in range(3))
 qp = lambda p: (bit(p, 0) & bit(p, 1)) ^ (bit(p, 2) & bit(p, 3)) ^ (bit(p, 4) & bit(p, 5))
 eq((pf, ch, isl, inl, j6, sum(qp(p) for p in range(64)), q6(0) ^ q6(5), qp(0) ^ qp(5)), (F(3, 8), F(135, 512), F(0), F(0), F(3, 4), 28, 0, 0), "ant")
 pos((pf - F(1, 4), ch - F(1, 4), j6 - F(1, 2)))
 w["ham_cycle_b2"] = (F(pres[0][0]), pres[0][1], pres[1][3], pf, j6)


def lw_read2_tree(w):
 def chk_t(ps, etv, ts, gbf, gtf, d):
  r, n, pr = len(ts), len(ps), etv[0][2]
  ptr = [itr(ps, tv, d) for _, tv, _ in etv]
  ws = [sum(e[d + 1:]) for e, _, _ in etv]
  gl1, ems = F(0), []
  for m in range(1 << n):
   yb = [ts[a](m) for a in range(r)]
   pm = [ptr[a][m] for a in range(r)]
   em = [abs(F(yb[a]) - pm[a]) for a in range(r)]
   ems.append(em)
   ub = F(1)
   for ea in em:
    ub *= F(1) + ea
   dg = abs(F(gbf(yb)) - gtf(pm))
   req(not slt(ub - F(1), dg), "pwt")
   gl1 += pr[m] * dg
  tub, lw, pw = F(0), F(0), F(1)
  for a in range(r):
   pw *= ws[a]
  for jm in range(1, 1 << r):
   jl1, jw = F(0), F(1)
   for a in range(r):
    if bit(jm, a):
     jw *= ws[a]
   for m in range(1 << n):
    ep = pr[m]
    for a in range(r):
     if bit(jm, a):
      ep *= ems[m][a]
    jl1 += ep
   req(not slt(jw, jl1 * jl1), "tcs")
   tub += jl1
   if jm == (1 << r) - 1:
    lw = jl1
  req(not slt(tub, gl1), "gub")
  return lw, sum(ws), pw - lw * lw, gl1

 ps6 = (F(1, 5), F(3, 4), F(9, 10), F(1, 3), F(7, 8), F(2, 5))
 ts = (
  lambda m: (bit(m, 0) & bit(m, 2)) | (bit(m, 1) & (1 - bit(m, 3))),
  lambda m: ((1 - bit(m, 0)) | bit(m, 4)) & (bit(m, 1) | bit(m, 5)),
  lambda m: (bit(m, 2) | (1 - bit(m, 4))) & (bit(m, 3) | bit(m, 5)),
 )
 etv = [es_tf(ps6, fn) for fn in ts]
 pr6 = etv[0][2]
 k3 = [chk_t(ps6, etv, ts, lambda y: (1 - y[2]) | (y[0] & y[1]), lambda y: F(1) - (F(1) - y[0] * y[1]) * y[2], d) for d in (1, 2)]

 ps4 = (F(1, 4), F(3, 5), F(2, 3), F(4, 5))
 cfns = (
  lambda m: bit(m, 0) & bit(m, 1),
  lambda m: (1 - bit(m, 1)) | bit(m, 2),
  lambda m: bit(m, 2) & (1 - bit(m, 3)),
  lambda m: (1 - bit(m, 3)) | (1 - bit(m, 0)),
 )
 ces = [es_tf(ps4, fn) for fn in cfns]
 lw4, sw4, sl4, g4_l1 = chk_t(ps4, ces, cfns, lambda y: (y[0] | y[1]) & (y[2] | y[3]), lambda y: (F(1) - (F(1) - y[0]) * (F(1) - y[1])) * (F(1) - (F(1) - y[2]) * (F(1) - y[3])), 1)

 bs = [[itr(ps6, tv, d) for d in (1, 2, 3, 4)] for _, tv, _ in etv]
 bd = [[b[0]] + [[b[j][m] - b[j - 1][m] for m in range(64)] for j in (1, 2, 3)] for b in bs]
 ns = [[sum(e[:2]), e[2], e[3], sum(e[4:])] for e, _, _ in etv]
 eq(tuple(sum(u) for u in ns), tuple(sum(e) for e, _, _ in etv), "nsu")
 be = sum(pr6[m] * abs(F(1 - (1 - ts[0](m) * ts[1](m)) * ts[2](m)) - (F(1) - bs[2][2][m] + sum(bd[0][a][m] * bd[1][b][m] * bd[2][c][m] for a in range(3) for b in range(3 - a) for c in range(3 - a - b)))) for m in range(64))
 bs1 = sum(pr6[m] * abs(bd[2][3][m]) for m in range(64))
 req(not slt(ns[2][3], bs1 * bs1), "bn3")
 for a in range(4):
  for b in range(4):
   for c in range(4):
    if slt(2, a + b + c):
     tl = sum(pr6[m] * abs(bd[0][a][m] * bd[1][b][m] * bd[2][c][m]) for m in range(64))
     req(not slt(ns[0][a] * ns[1][b] * ns[2][c], tl * tl), "bnj")
     bs1 += tl
 vf = lambda x, y: F(2, 3) if x == y else F(-1, 3)
 tl3 = sum(F(1, 27) * abs(vf(a, b) * vf(b, c) * vf(c, a)) for a in range(3) for b in range(3) for c in range(3))
 tn3 = sum(F(1, 9) * (vf(a, b) ** 2) for a in range(3) for b in range(3))
 sl3 = (tn3 ** 3) - (tl3 ** 2)
 eq(
  (k3[0][0], k3[0][1], k3[0][3], k3[1][0], k3[1][1], k3[1][3], g4_l1, lw4, sw4, sl4, be, bs1, tl3, tn3, sl3),
  (F(83811549, 6400000000), F(124263, 640000), F(35034570139, 192000000000), F(4441269, 32000000000), F(683, 38400), F(377016149, 7680000000), F(2078, 9375), F(1, 625), F(59, 360), F(0), F(3908582011, 128000000000), F(2305583213, 24000000000), F(22, 243), F(2, 9), F(164, 59049)),
  "lwt",
 )
 pos((k3[0][2], k3[1][2], bs1 - be, sl3))
 w["lw_read2_tree"] = (k3[0][0], k3[0][3], k3[1][3], g4_l1, lw4)


def gadget_slope_r2(w):
 ps4 = (F(2, 3), F(3, 4), F(4, 5), F(3, 5))
 et, _, _ = es_tf(ps4, lambda m: 1 if (m == 0 or m == 15) else 0)
 ep = F(1, 16)
 dg = sum((((F(1) + ep) ** j) - F(1)) * et[j] for j in range(1, 5))
 ig = sum(j * et[j] for j in range(1, 5))
 vg = sum(et[1:])
 rsl = ((((F(1) + ep) ** 4) - F(1)) / F(4)) * ig
 il, ir = ig ** 29, (4 ** 21) * (2 ** 8) * (vg ** 21)
 gn = F(319, 840)
 eo, en = F(1, 3) + F(2, 3) * F(9, 29), F(9, 29) + F(1, 3) * F(21, 29) * F(20, 29)
 vg3 = F(3) / (F(4) + en)
 v3b = F(3) / (F(4) + F(9, 29) * (F(1) + F(1, 4) + F(1, 4)))
 eq((dg, rsl, gn, eo, en, vg3, v3b), (F(99789, 5120000), F(130691, 6291456), F(319, 840), F(47, 87), F(401, 841), F(841, 1255), F(174, 259)), "gsl")

 n = 4
 am = (1 << (1 << n)) - 1
 lit = [(m, am ^ m) for m in (sum(1 << x for x in range(1 << n) if bit(x, i)) for i in range(n))]
 p3 = (1, 3, 9, 27)
 dp = {1: {(lit[i][0], p3[i]): 1 for i in range(n)} | {(lit[i][1], p3[i]): 1 for i in range(n)}}
 prof = [F(1, 4)]
 for sz in range(2, 9):
  bt = {}
  for s1 in range(1, (sz >> 1) + 1):
   for tt1, u1 in dp[s1]:
    d0, d1, d2, d3 = u1 % 3, (u1 // 3) % 3, (u1 // 9) % 3, u1 // 27
    for tt2, u2 in dp[sz - s1]:
     if slt(2, d0 + (u2 % 3)) or slt(2, d1 + ((u2 // 3) % 3)) or slt(2, d2 + ((u2 // 9) % 3)) or slt(2, d3 + (u2 // 27)):
      continue
     bt.setdefault(tt1 & tt2, []).append(u1 + u2)
     bt.setdefault(tt1 | tt2, []).append(u1 + u2)
  prn, mi = {}, F(0)
  for tt, us in bt.items():
   kp = []
   for u in sorted(set(us)):
    u0, u1d, u2d, u3d = u % 3, (u // 3) % 3, (u // 9) % 3, u // 27
    if not any(not slt(u0, k % 3) and not slt(u1d, (k // 3) % 3) and not slt(u2d, (k // 9) % 3) and not slt(u3d, k // 27) for k in kp):
     kp.append(u)
     prn[(tt, u)] = 1
   iu = F(sum(((tt & lit[i][1]) ^ ((tt >> (1 << i)) & lit[i][1])).bit_count() for i in range(n)), 1 << (n + 1))
   if slt(mi, iu):
    mi = iu
  dp[sz] = prn
  prof.append(mi)
 szc = tuple(len(dp[s]) for s in range(1, 9))
 eq((szc, sum(szc), tuple(prof)), ((8, 64, 424, 2176, 8232, 19828, 32256, 26622), 89610, (F(1, 4), F(1, 4), F(5, 16), F(1, 2), F(7, 16), F(1, 2), F(1, 2), F(9, 16))), "r2p")

 def t_real(m):
  z = F(1) - F(2 * (m.bit_count() - 1), 5)
  v = 2 * z * z - F(1)
  return F(1) if slt(F(1), v) else v

 pc = (F(9, 10),) * 6
 es1, _, _ = es_tf(pc, t_real)
 es2, _, _ = es_tf(pc, lambda m: t_real(m) * t_real(m))
 wr1, wr2 = sum(es1[3:]), sum(es2[5:])
 eq((t_real(0), F(1) - F(2 * (-1), 5), wr1, wr2), (F(1), F(7, 5), F(898857, 244140625000), F(3827969523, 76293945312500)), "chb")
 pos((rsl - dg, ir - il, gn - F(1, 3), F(1, 2) - en, eo - F(1, 2), vg3 - F(2, 3), wr2 - 13 * wr1, 14 * wr1 - wr2))
 w["gadget_slope_r2"] = (vg3, F(len(dp[8])), prof[7], wr1, wr2)


def leftshift_split_port(w):
 def pa(S, d, a, k):
  tot, rat = F(0), a / (F(1) - a)
  for j in range(d + 1):
   for r in range(max(0, j - (S - k)), min(k, j) + 1):
    tot += comb(k, r) * comb(S - k, j - r) * ((-1) ** r) * (rat ** (j - r))
  return ((F(1) - a) ** S) * tot

 def ra(S, d, a):
  l2 = ql1 = q2 = q3 = q3s = cl2 = th2 = p3 = F(0)
  for k in range(S + 1):
   pk = comb(S, k) * (a ** k) * ((F(1) - a) ** (S - k))
   tk = F(1 if k == 0 else 0)
   p1 = pa(S, d, a, k)
   p12, p13, zs = p1 * p1, p1 * p1 * p1, 2 * p1 - F(1)
   l2 += pk * ((tk - p1) ** 2)
   ql1 += pk * abs(tk - p12)
   q2 += pk * ((tk - p12) ** 2)
   q3 += pk * ((tk - (3 * p12 - 2 * p13)) ** 2)
   q3s += pk * ((tk - (3 * zs * zs - 2 * zs * zs * zs)) ** 2)
   cv = F(0) if slt(p12, F(0)) else (F(1) if slt(F(1), p12) else p12)
   cl2 += pk * ((tk - cv) ** 2)
   th2 += pk * ((tk - (F(0) if slt(p12, F(1, 2)) else F(1))) ** 2)
   p3 += pk * abs(tk - p13)
  return l2, ql1, q2, q3, q3s, cl2, th2, p3

 s8, s16, s48 = ra(8, 2, F(1, 4)), ra(16, 3, F(1, 8)), ra(48, 12, F(1, 16))
 s10, s22 = ra(30, 10, F(1, 15)), ra(30, 22, F(1, 15))
 r3 = [ra(5 * d, d, F(d // 3, 5 * d)) for d in (9, 15, 21, 27)]

 def hsb(c, a, m, t):
  p, z = F(1) - a, t ** (m - 1)
  b, x, y = p + a * z, a * (z - F(1)), p + a * (t ** m)
  return F(c - 1) * x / b, (((p ** c) * (F(c) ** c) * x * (b ** (c - 1)) / (F(c - 1) ** (c - 1))) ** m) / (y ** (c * (m - 1)))

 rc0, rc = hsb(5, F(1, 15), 3, F(7, 3))
 rs0, rs = hsb(4, F(1, 16), 4, F(2))
 u15 = F(1, 2400)
 eq((s8[0], s8[6], rc0, rs0), (F(138220587, 4294967296), F(3293, 32768), F(32, 35), F(21, 23)), "s8e")
 pos((
  s16[3] - F(6117, 1000), F(6118, 1000) - s16[3], s16[3] - 398 * s16[0], 399 * s16[0] - s16[3],
  s16[4] - F(507), F(508) - s16[4], s48[2] - F(189, 10), F(190, 10) - s48[2],
  F(1, 1000000) - s48[0], F(1, 1000000) - s48[1], s48[1] - s48[5], 2 * s48[1] - s48[6],
  F(5, 1000000000) - s48[5], s48[6] - F(1, 100000000), F(16, 1000000000) - s48[6],
  s10[2] - F(1, 8), F(1, 10000000000000) - s22[2], r3[0][0] - r3[3][0],
  r3[1][7] - r3[0][7], r3[2][7] - r3[1][7], r3[3][7] - r3[2][7],
  F(1, 5760000) - r3[1][0], r3[1][0] - F(1, 7000000), r3[1][7] - ((F(1) + u15) ** 3 - F(1)),
  rc - F(118, 100), F(119, 100) - rc, rs - F(293, 100), F(294, 100) - rs,
 ))
 w["leftshift_split_port"] = (s8[0], s8[6], F(int(s16[3])), F(int(s48[2])), F(int(s16[4])))


REFERENCE = {
 "xor_annih_pack": (F(16), F(4), F(12), F(5, 2), F(627, 512)),
 "ham_cycle_b2": (F(202), F(1, 8), F(49, 30), F(3, 8), F(3, 4)),
 "lw_read2_tree": (F(83811549, 6400000000), F(35034570139, 192000000000), F(377016149, 7680000000), F(2078, 9375), F(1, 625)),
 "gadget_slope_r2": (F(841, 1255), F(26622), F(9, 16), F(898857, 244140625000), F(3827969523, 76293945312500)),
 "leftshift_split_port": (F(138220587, 4294967296), F(3293, 32768), F(6), F(18), F(507)),
}


def witness():
 r = {}
 for fn in (xor_annih_pack, ham_cycle_b2, lw_read2_tree, gadget_slope_r2, leftshift_split_port):
  fn(r)
 return r


def data_checks():
 rec = witness()
 ts = {k: (lambda o, key=k: o[key] == REFERENCE[key]) for k in REFERENCE}
 dm = {}
 for k, og in rec.items():
  for i, v in enumerate(og):
   al = og[:i] + (v + 1,) + og[i + 1:]
   eq((type(al), len(al)), (tuple, len(og)), "sh")
   dm[f"{k}-{i}"] = k, {**rec, k: al}
 return rec, ts, dm


def main():
 rec, ts, dm = data_checks()
 eq(rec.keys(), REFERENCE.keys(), "ob")
 for k, fn in ts.items():
  req(fn(rec), k)
 for lb, (k, d) in dm.items():
  req(not ts[k](d), lb)
 print("77F v2 exact replay")
 print("1  Free-XOR AND-rank & shortening pack: codim<=2qPP+qXP+1, MUX_2 L1=4 vs q=3, N=16 pack=12, CRT12 codim>=11")
 print("2  Read-2 Q_{C_N} (2N & factored ceil(3N/2)): 202(N=6) & 876(N=7) parts min J_Pi/act=1/8, anti6=(0,0,3/4)")
 print("3  Read-2 Loomis-Whitney tree & bands: K3(n=6,d=1..2,bands) & C4(n=4) eq=0, ternary C3 22/243<(sqrt2/3)^3")
 print("4  Binomial-slope gadget & n=4 read-2 DP: gamma<319/840 (v(1/3)=841/1255>2/3), S=8 layer 26622/89610, Cheb>13x")
 print("5  SPLIT PORT 76W.leftshift->77F.read2: clip squared L2<5/10^9 & thresh<16/10^9 vs raw>189/10, q3>6117/1000, R>118/100")
 print("named damages", len(dm))


if __name__ == "__main__":
 main()
