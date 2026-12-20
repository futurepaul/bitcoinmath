"""Seam 76F."""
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
 eq(sum(1 for s in (F(-1), F(0), F(1), F(2)) + sl if s <= 0), 2, "pos")

def bit(x, j):
 return (x >> j) & 1


def irt_fl(n, k):
 if n == 0:
  return 0
 t = (n.bit_length() - 1) // k
 r = 1 << t
 for s in range(t - 1, -1, -1):
  c = r ^ (1 << s)
  if not slt(n, c ** k):
   r = c
 return r


def irt_cl(n, k):
 r = irt_fl(n, k)
 return r if r ** k == n else r + 1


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


def fwht_l1(n, fn):
 f = [F(1 - 2 * fn(m)) for m in range(1 << n)]
 for s in range(n):
  h = 1 << s
  for i in range(0, 1 << n, 2 * h):
   for j in range(i, i + h):
    x, y = f[j], f[j + h]
    f[j], f[j + h] = x + y, x - y
 return sum(abs(v) for v in f) / F(1 << n)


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


def cert_ite(A, B, D, mb, csi, kmb, tp, eb):
 M, sb, s2b = 1 << mb, 32, 64
 S, S2a = 1 << sb, (1 << s2b) - 1
 c2h = irt_cl(1 << (D * sb - (A - D)), D)
 pqh = [0] + [irt_cl((((i ** A) << (D * sb)) + (1 << (mb * A)) - 1) >> (mb * A), D) for i in range(1, M + 1)]
 vi = [i * (M - i) for i in range(M + 1)]
 vqh, veh = [0] * (M + 1), [0] * (M + 1)
 svq, sve = D * sb - 2 * mb * B, A * sb - 2 * mb * B
 for i in range(1, (M >> 1) + 1):
  vb = vi[i] ** B
  vqh[i] = vqh[M - i] = irt_cl(vb << svq, D)
  veh[i] = veh[M - i] = irt_cl(vb << sve, A)
 km = 1 << kmb
 mlc, mqc = {}, {}
 sdl = [irt_fl(1 << (2 * D * sb + B * (sh - 3 * mb)), D) for sh in range(3 * mb - kmb + 1)]
 sch = [irt_cl(1 << (2 * D * sb + A * (sh - sb)), D) for sh in range(sb - kmb + 2)]
 req(slt(0, sdl[-1]) and slt(0, sch[-1]), "stbl")

 def dlo(dn):
  bl = dn.bit_length()
  sh = 0 if not slt(kmb, bl) else bl - kmb
  m = dn >> sh
  v = mlc.get(m)
  if v is None:
   v = mlc[m] = irt_fl((m ** B) << (D * sb), D)
  return (v * sdl[sh]) >> s2b

 def chi(cs):
  bl = cs.bit_length()
  sh = 0 if not slt(kmb, bl) else bl - kmb
  m = ((cs + (1 << sh) - 1) >> sh) if sh else cs
  if slt(km, m):
   sh += 1
   m = (cs + (1 << sh) - 1) >> sh
  v = mqc.get(m)
  if v is None:
   v = mqc[m] = irt_cl((m ** A) << (D * sb), D)
  return (v * sch[sh] + S2a) >> s2b

 hi, ri, m2b = M >> 1, M >> 6, 2 * mb
 m2m = (1 << m2b) - 1
 stk = [(M >> k, M >> (k - 1), 0, M, 0, M) for k in range(tp, 5, -1)] + [(M >> 5, hi, 0, M, 0, M)]
 bxs = rsm = 0
 msl = None
 for _ in range(2 * eb - tp + 4):
  a0, b0, a1, b1, a2, b2 = stk.pop()
  if not slt(a1 + a2, M) or (not slt(ri, b1) and not slt(ri, b2)) or (not slt(a1, M - ri) and not slt(a2, M - ri)):
   bxs += 1
   rsm += a0 + a1 + a2
   continue
  v0l = vi[a0]
  v1l = a1 if not slt(vi[b1], vi[a1]) else b1
  v2l = a2 if not slt(vi[b2], vi[a2]) else b2
  v1h = hi if (not slt(hi, a1) and not slt(b1, hi)) else (a1 if not slt(vi[a1], vi[b1]) else b1)
  v2h = hi if (not slt(hi, a2) and not slt(b2, hi)) else (a2 if not slt(vi[a2], vi[b2]) else b2)
  dll = 0 if (not slt(b2, a1) and not slt(b1, a2)) else (min(abs(a1 - b2), abs(a2 - b1)) ** 2)
  dlh = max(abs(b1 - a2), abs(b2 - a1)) ** 2
  d0m = (dll * v0l) >> mb
  cs = (((dlh + vi[v1h] + vi[v2h]) << sb) + m2m) >> m2b
  cs += cdiv(veh[v1h] + veh[v2h], csi)
  ct = (c2h * chi(cs) * vqh[b0] + S2a) >> s2b
  ok, bmn = True, None
  for i1 in (v1l, v1h):
   vv1, u1 = vi[i1], vqh[i1]
   for i2 in (v2l, v2h):
    vv2, u2 = vi[i2], vqh[i2]
    da, db = d0m + a0 * vv1 + (M - a0) * vv2, d0m + b0 * vv1 + (M - b0) * vv2
    dla, dlb = dlo(da), dlo(db)
    dlm = dla if not slt(db, da) else dlb
    na = (pqh[a0] * u1 + pqh[M - a0] * u2 + S - 1) >> sb
    nb = (pqh[b0] * u1 + pqh[M - b0] * u2 + S - 1) >> sb
    slk = (dlm * dla - (ct * dla + na * dlm)) if not slt(na * dlb, nb * dla) else (dlm * dlb - (ct * dlb + nb * dlm))
    if not slt(0, slk):
     ok = False
     break
    if bmn is None or slt(slk, bmn):
     bmn = slk
   if not ok:
    break
  if ok:
   bxs += 1
   rsm += a0 + a1 + a2
   if msl is None or slt(bmn, msl):
    msl = bmn
   continue
  d0, d1, d2 = b0 - a0, b1 - a1, b2 - a2
  s0 = d0 * (hi // a0)
  if (not slt(s0, d1) and not slt(s0, d2) and slt(1, d0)) or (not slt(1, d1) and not slt(1, d2)):
   m = (a0 + b0) >> 1
   req(slt(a0, m), "sp0")
   stk.extend(((a0, m, a1, b1, a2, b2), (m, b0, a1, b1, a2, b2)))
  elif (not slt(d1, d2) and slt(1, d1)) or not slt(1, d2):
   m = (a1 + b1) >> 1
   req(slt(a1, m), "sp1")
   stk.extend(((a0, b0, a1, m, a2, b2), (a0, b0, m, b1, a2, b2)))
  else:
   m = (a2 + b2) >> 1
   req(slt(a2, m), "sp2")
   stk.extend(((a0, b0, a1, b1, a2, m), (a0, b0, a1, b1, m, b2)))
 req(not stk, "eb")
 return bxs, rsm + sdl[-1] + sch[-1], msl


def sharp_ro_tail(w):
 eq((slt(0, 1), slt(1, 1), slt(2, 1), cdiv(0, 4), cdiv(4, 4), cdiv(5, 4)), (True, False, False, 0, 1, 2), "sc")
 eq((irt_fl(0, 2), irt_cl(0, 2), irt_fl(4, 3), irt_fl(8, 3), irt_cl(8, 3), irt_fl(9, 3), irt_cl(9, 3), irt_fl(216, 3), irt_fl(80, 4), irt_cl(82, 4)), (0, 0, 1, 2, 2, 2, 3, 6, 2, 4), "ir")
 qa = lambda x, y: (x[0] + y[0], x[1] + y[1])
 qm = lambda x, y: (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])
 pv, ts = (F(-1), F(1)), (F(2), F(-1))
 eq((qm(pv, pv), qm((F(3), F(-1)), qm((F(3), F(-1)), (F(1), F(1))))), (ts, (F(5), F(0))), "ph")
 fb = [0, 1]
 for _ in range(133):
  fb.append(fb[-1] + fb[-2])
 eq(len(fb), 135, "fl")
 s36 = ((1 << 26) - (2 * fb[35] + fb[36])) ** 2 - 5 * (fb[36] ** 2)
 s134 = 5 * (fb[134] ** 2) - ((1 << 94) - (2 * fb[133] + fb[134])) ** 2
 s13 = 5 * (fb[13] ** 2) - ((1 << 10) - (2 * fb[12] + fb[13])) ** 2
 eq((s36, s13), (22702928691204, 18436), "fb")
 qrs = F(0)
 for rv, vv in ((F(16, 25), F(2, 5)), (F(2, 3), F(2, 5)), (F(20, 31), F(37, 93))):
  c0 = (rv + vv - 1) * rv * vv
  c1 = (rv + vv) * (4 * rv * vv - rv - vv) - 2 * c0
  for wv in (F(1), F(2), F(5)):
   gp = (rv + vv - 1) + F(wv, 1 + wv) - (rv * rv * wv) / (vv + rv * wv) - (vv * vv * wv) / (rv + vv * wv)
   rh = c0 + c1 * wv + c0 * wv * wv
   eq(gp * (1 + wv) * (vv + rv * wv) * (rv + vv * wv), rh, "qr")
   qrs += rh
 sd7 = (8 ** 16) - (1 << 15) * (5 ** 10) * (3 ** 6)
 sd4 = (97 ** 97) - (1 << 93) * (60 ** 60) * (37 ** 37)
 eq((qrs, 4 * F(2, 3) * F(2, 5) - (F(2, 3) + F(2, 5)), sd7), (F(330817732, 837871875), F(0), 48194976710656), "d7")
 pm = qm(pv, ts)
 iv1 = qm(pm, (F(4) * ts[0], F(4) * ts[1]))
 iv2 = qm(iv1, (F(4) * ts[0], F(4) * ts[1]))
 v1f = lambda m: (bit(m, 0) & bit(m, 1)) | (bit(m, 2) & bit(m, 3))
 iv1d = (F(0), F(0))
 for i in range(4):
  piv = (F(0), F(0))
  for m in range(16):
   if v1f(m) != v1f(m ^ (1 << i)):
    wt = (F(1), F(0))
    for j in range(4):
     wt = qm(wt, pv if bit(m, j) else ts)
    piv = qa(piv, wt)
  iv1d = qa(iv1d, qm(pm, piv))
 eq((pm, iv1, iv2, iv1d), ((F(-3), F(2)), (F(-32), F(20)), (F(-336), F(208)), (F(-32), F(20))), "val")
 ps7 = (F(2, 5), F(1, 3), F(3, 4), F(1, 5), F(2, 3), F(3, 5), F(1, 4))
 ro7 = lambda m: ((bit(m, 0) & (1 - bit(m, 1))) | bit(m, 2)) & ((bit(m, 3) | (1 - bit(m, 4))) | (bit(m, 5) & bit(m, 6)))
 es7, _ = es_tf(ps7, ro7)
 ep7 = F(1, 800)
 p7, d7 = sum(es7), sum((((1 + ep7) ** j) - 1) * es7[j] for j in range(1, 8))
 st7 = (ep7 ** 22) * (F(7) ** 7) * ((p7 * (1 - p7)) ** 16) - (d7 ** 22)
 vr7, vp7 = F(3) / (F(4) + F(7, 22)), F(3) / (F(4) + F(7, 44))
 vr4, vp4 = F(3) / (F(4) + F(41, 134)), F(3) / (F(4) + F(41, 268))
 eq((vr7, vp7, vr4, vp4), (F(66, 95), F(132, 183), F(402, 577), F(804, 1113)), "vro")
 pos((F(s36), F(s134), F(s13), F(sd7), F(sd4), st7, vr4 - vr7, vp4 - vp7))
 w["ro_tail"] = (F(s13), F(sd7), p7, vr4, vp4)


def sharp_ite_sep(w):
 def s3p(n):
  u, v = 1, 0
  for _ in range(n):
   u, v = u + 3 * v, u + v
  return u, v
 u9, v9 = s3p(9)
 u20, v20 = s3p(20)
 s39 = 3 * v9 * v9 - (8192 - u9) ** 2
 s32 = ((1 << 29) - u20) ** 2 - 3 * v20 * v20
 eq(((u9, v9, s39), (u20, v20, s32)), ((4240, 2448, 2359808), (268377088, 154947584, 62672163831808)), "s3")
 ss = F(0)
 for qv, rv in ((F(22, 15), F(16, 15)), (F(29, 20), F(21, 20))):
  for a1, a2 in ((F(1, 5), F(1, 2)), (F(1, 3), F(2, 7))):
   al, bt, gm, dl = (qv - rv) * a1 + rv * a2, qv * a2, qv * a1, (qv - rv) * a2 + rv * a1
   sr = qv * rv * (qv - rv) * ((a1 - a2) ** 2) + 2 * (qv - 1) * qv * qv * a1 * a2
   eq(qv * al * dl + (qv - 2) * bt * gm, sr, "sos")
   ss += sr
 eq(ss, F(231617473, 264600000), "soss")
 psl = []
 for A, B, D, csi, tp, ln in ((22, 16, 15, 400, 10, F(29, 50)), (29, 21, 20, 100000, 12, F(11, 20))):
  tau, r0, cs, vn = F(1, 1 << tp), F(1, 64), F(1, csi), A - B
  r1 = 1 - F(vn, D) * tau - F(irt_cl(1 << (D * 10 - tp * vn), D), 1 << 10)
  si1 = (r1 ** D) * ((2 * ln) ** (A - D)) - ((1 + cs) ** A)
  c4 = F(irt_cl(1 << (A * 10 - 2 * vn), A), 1 << 10) + cs
  si2 = (F(vn, D) ** D) * ((2 * (1 - ln)) ** (A - D)) - (c4 ** A) * (tau ** (B - D))
  mu0 = F(irt_cl(1 << (A * 10 - 6 * vn), A), 1 << 10) / (1 - r0) + cs
  hv = F(irt_cl(1 << (D * 10 - vn), D), 1 << 10)
  psl.extend((si1, si2, ((1 - hv) ** D) - (mu0 ** A), (F(vn, D) ** D) - (mu0 ** A)))
 sps = sum(psl)
 eq((sps.numerator << 40) // sps.denominator, 150830114424, "psl")
 b7 = cert_ite(22, 16, 15, 13, 400, 14, 10, 26336)
 b9 = cert_ite(29, 21, 20, 15, 100000, 18, 12, 96227)
 eq((b7, b9), ((26336, 623169832214672, 152058513), (96227, 38413864928501, 15477068)), "ibx")
 ib = lambda h, a, b: a if h else b
 t3f = lambda m: ib(bit(m, 0), ib(bit(m, 1), bit(m, 2), bit(m, 3)), ib(bit(m, 4), bit(m, 5), bit(m, 6)))
 et3, _ = es_tf((F(1, 2),) * 7, t3f)
 it3 = sum(j * et3[j] for j in range(1, 8))
 sk, ik = [1, 1], [F(1, 4), F(1, 4)]
 for _ in range(9):
  sk.append(2 * sk[-1] + 2 * sk[-2])
  ik.append(ik[-1] + F(1, 2) * ik[-2])
 eq((et3[:4], it3, sk[3], ik[3], sk[10]), ([F(1, 4), F(1, 16), F(1, 8), F(1, 16)], F(1, 2), 10, F(1, 2), 11584), "sit")
 vi, vpi = F(3) / (F(4) + F(9, 29)), F(3) / (F(4) + F(9, 58))
 eq((vi, vpi), (F(87, 125), F(174, 241)), "vit")
 pos(tuple(psl) + (F(s39), F(s32), F(b7[2]), F(b9[2]), ((4 * ik[10]) ** 13) - F(sk[10] ** 4), vi - F(66, 95)))
 w["ite_sep"] = (F(b7[0]), F(b9[0]), it3, vi, vpi)


def entangled_read2(w):
 vh, ac = F(3) / (F(4) + F(3, 2) * F(9, 29)), F(29, 18) - 1
 eq((vh, ac), (F(174, 259), F(11, 18)), "ovl")
 ps6 = (F(1, 3), F(2, 5), F(1, 4), F(3, 5), F(1, 5), F(2, 3))
 t1 = lambda m: (bit(m, 0) | bit(m, 1)) & (bit(m, 2) | bit(m, 3)) & (bit(m, 4) | bit(m, 5))
 t2 = lambda m: (bit(m, 0) | (1 - bit(m, 2))) & (bit(m, 1) | (1 - bit(m, 4))) & (bit(m, 3) | (1 - bit(m, 5)))
 es1, tv1 = es_tf(ps6, t1)
 es2, tv2 = es_tf(ps6, t2)
 def evt(tv):
  out = []
  for m in range(64):
   s = F(0)
   for sm in range(64):
    if not slt(2, sm.bit_count()) and tv[sm] != 0:
     tm = tv[sm]
     for i in range(6):
      if bit(sm, i):
       tm *= (F(bit(m, i)) - ps6[i]) / (ps6[i] * (F(1) - ps6[i]))
     s += tm
   out.append(s)
  return out
 p1v, p2v = evt(tv1), evt(tv2)
 pr6 = []
 for m in range(64):
  pr = F(1)
  for i in range(6):
   pr *= ps6[i] if bit(m, i) else (F(1) - ps6[i])
  pr6.append(pr)
 l1e = sum(pr6[m] * abs(F(t1(m) & t2(m)) - p1v[m] * p2v[m]) for m in range(64))
 e11 = sum(pr6[m] * abs(F(t1(m)) - p1v[m]) for m in range(64))
 e21 = sum(pr6[m] * abs(F(t2(m)) - p2v[m]) for m in range(64))
 e12 = sum(pr6[m] * abs((F(t1(m)) - p1v[m]) * (F(t2(m)) - p2v[m])) for m in range(64))
 q1, q2 = sum(es1[3:]), sum(es2[3:])
 eq((l1e, q1, q2), (F(2764739, 25312500), F(19147, 562500), F(2843, 112500)), "r2l")
 pd = tuple(2 * m - m * m for m in range(1, 5))
 mr2 = sum(1 for v in pd if not slt(v, 0))
 etw, _ = es_tf((F(1, 2),) * 4, lambda m: 1 if (m == 0 or m == 15) else 0)
 eo8, _ = es_tf((F(1, 2),) * 8, lambda m: 1 if ((m & 15) == 15 or (m >> 4) == 15) else 0)
 dw4 = eo8[4]
 eq((pd, mr2, etw[4], dw4), ((1, 0, -3, -8), 2, F(1, 64), F(259, 32768)), "r2o")
 pos((vh - F(2, 3), ac - F(1, 2), e11 + e21 + e12 - l1e, q1 * q2 - (e12 ** 2), etw[4] - dw4))
 w["ent_r2"] = (vh, ac, l1e, F(mr2), etw[4] - dw4)


def free_xor_marked_and(w):
 rk = {(0, 0): (F(1, 2), F(1, 2), F(0)), (0, 1): (F(1, 2), F(0), F(1, 2)), (1, 0): (F(0), F(1), F(0)), (1, 1): (F(0), F(0), F(1))}
 pa = {(0, 0): (F(1, 2), F(1, 4), F(1, 4)), (1, 0): (F(0), F(1), F(0)), (1, 1): (F(0), F(0), F(1))}
 pb = {0: (F(1, 3), F(2, 3), F(0)), 1: (F(1, 3), F(0), F(2, 3))}
 for v in tuple(rk.values()) + tuple(pa.values()) + tuple(pb.values()):
  eq(sum(v), F(1), "st")
 for a in (0, 1):
  for b in (0, 1):
   for mu in (0, 1, 2):
    eq(pa[(a, a & b)][mu] * pb[b][mu], F(2, 3) * (rk[(a, b)][mu] ** 2), "zid")
 iok = ibd = F(0)
 for x in (0, 1):
  for z in (0, 1):
   if x == 0 and z == 1:
    continue
   for y in (0, 1):
    ip = sum(pa[(x, z)][mu] * pb[y][mu] for mu in (0, 1, 2))
    if z == (x & y):
     iok += ip
    else:
     ibd += ip
 zt = tuple(2 * (F(3, 2) ** q) - F((1 << m) + 1) for m, q in ((1, 1), (2, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)))
 eq((iok, ibd, zt), (F(2), F(0), (F(0), F(-1, 2), F(7, 4), F(-9, 4), F(9, 8), F(-29, 16), F(185, 32))), "zip")
 e3 = lambda p: 1 if (not slt(p.bit_count(), 3) and not slt(5, p.bit_count()) and (sum(j for j in range(8) if bit(p, j)) % 3) == 1) else 0
 e7 = lambda p: 1 if (not slt(p.bit_count(), 3) and not slt(5, p.bit_count()) and (sum(j for j in range(8) if bit(p, j)) % 7) in (1, 2, 4)) else 0
 l3, l7 = fwht_l1(8, e3), fwht_l1(8, e7)
 lh = tuple(fwht_l1(t, lambda m: 1 if (m.bit_count() % 3) == 1 else 0) for t in (4, 6, 8, 10))
 anfp = lambda fn, ms: sum(fn(x) for x in range(256) if (x & ms) == x) & 1
 e3w4 = lambda p: 1 if (p.bit_count() == 4 and (sum(j for j in range(8) if bit(p, j)) % 3) == 1) else 0
 e7w4 = lambda p: 1 if (p.bit_count() == 4 and (sum(j for j in range(8) if bit(p, j)) % 7) in (1, 2, 4)) else 0
 a3 = anfp(e3w4, 248) ^ anfp(e3w4, 242) ^ anfp(e3w4, 182)
 a7 = anfp(e7w4, 118) ^ anfp(e7w4, 248)
 eq((l3, l7, lh, a3, a7), (F(267, 32), F(163, 16), (F(7, 2), F(25, 4), F(269, 32), F(335, 16)), 1, 1), "cl1")
 sm, pr = (1 << 0) | (1 << 2) | (1 << 4) | (1 << 6), ((0, 2, 4, 6), (1, 3, 5, 7))
 gc = lambda p: (bit(p, 0) & bit(p, 1)) | (bit(p, 2) & (1 - bit(p, 3)))
 lt = lambda p: (p & sm).bit_count() & 1
 jc, jf, jl = j_band(8, pr, gc), j_band(8, pr, lambda p: lt(p) ^ gc(p)), j_band(8, pr, lt)
 eq((jc, jf, jl), (F(119, 96), F(119, 96), F(0)), "ts")
 def mm(k, ci, p):
  if ci == k:
   return p[0]
  h = len(p) >> 1
  return ("x", mm(k, ci + 1, p[:h]), ("a", ("c", k - 1 - ci), mm(k, ci + 1, [("x", p[i], p[i + h]) for i in range(h)])))
 def em(nd, cv, pv):
  op = nd[0]
  if op == "c":
   return bit(cv, nd[1])
  if op == "p":
   return bit(pv, nd[1])
  l, r = em(nd[1], cv, pv), em(nd[2], cv, pv)
  return (l & r) if op == "a" else (l ^ r)
 def stm(nd, sh):
  op = nd[0]
  if op == "c":
   return (0, 1, 0, 0, 0, 0, False)
  if op == "p":
   return (0, 0, 1, 1 if sh else 0, 0, 0, True)
  s2 = sh or (op == "a")
  q1, c1, p1, l1, x1, xp1, po1 = stm(nd[1], s2)
  q2, c2, p2, l2, x2, xp2, po2 = stm(nd[2], s2)
  po = po1 and po2
  ix = 1 if op == "x" else 0
  return ((1 if op == "a" else 0) + q1 + q2, c1 + c2, p1 + p2, l1 + l2, ix + x1 + x2, (ix if po else 0) + xp1 + xp2, po)
 mst = []
 for k in (1, 2, 3):
  np = 1 << k
  ak = mm(k, 0, [("p", j) for j in range(np)])
  for cv in range(np):
   for pv in range(1 << np):
    eq(em(ak, cv, pv), bit(pv, cv), "mt")
  mst.append(stm(ak, False)[:6])
 qrk = lambda p: (bit(p, 0) ^ bit(p, 1)) & (bit(p, 2) ^ bit(p, 3))
 js = F(16, 3) - (jf ** 2)
 eq((tuple(mst), sum(qrk(p) for p in range(16)), fwht_l1(4, qrk), js), (((1, 1, 3, 2, 2, 1), (3, 3, 9, 8, 8, 5), (7, 7, 27, 26, 26, 19)), 4, F(2), F(34991, 9216)), "mc")
 pos((l3 - F(8), l7 - F(8), lh[3] - F(16), js))
 w["free_xor"] = (iok, l3, lh[3], jf, F(mst[2][5]))


def f2_pivots(mons, pts):
 bas, pivs = [], []
 for u in mons:
  col = 0
  for idx, x in enumerate(pts):
   if (x & u) == u:
    col |= 1 << idx
  c = col
  for bp, bv in bas:
   if bit(c, bp):
    c ^= bv
  if c:
   bas.append((c.bit_length() - 1, c))
   pivs.append(u)
 return pivs


def f2_grobner_kk_port(w):
 m6 = sorted(range(64), key=lambda u: (u.bit_count(), tuple(i for i in range(6) if bit(u, i))))
 ag = [x for x in range(64) if (bit(x, 0) ^ bit(x, 2) ^ bit(x, 4)) == 0]
 aq = [x for x in range(64) if ((bit(x, 0) & bit(x, 1)) ^ (bit(x, 2) & bit(x, 3)) ^ (bit(x, 4) & bit(x, 5))) == 0]
 aa = [x for x in range(64) if x != 63]
 a4 = [x for x in range(64) if not slt(3, x.bit_count())][:40]
 b4 = [x for x in range(64) if not slt(x.bit_count(), 2)][:40]
 pg, pq, pa, p4, q4 = (f2_pivots(m6, s) for s in (ag, aq, aa, a4, b4))
 for pv, pt in ((pg, ag), (pq, aq), (pa, aa), (p4, a4), (q4, b4)):
  eq(len(pv), len(pt), "psz")
  ps = set(pv)
  for t in pv:
   for i in range(6):
    if bit(t, i):
     req((t ^ (1 << i)) in ps, "smp")
 dg = tuple(sum(1 for u in pg if u.bit_count() == j) for j in range(3))
 dq = tuple(sum(1 for u in pq if u.bit_count() == j) for j in range(3))
 da = tuple(sum(1 for u in pa if u.bit_count() == j) for j in range(6))
 ig, qg = 6 - dg[1], 15 - dg[2] - (6 - dg[1]) * 5
 iq, qq = 6 - dq[1], 15 - dq[2] - (6 - dq[1]) * 5
 eq((dg, dq, (ig, qg), (iq, qq), da), ((1, 5, 10), (1, 6, 14), (1, 0), (0, 1), (1, 6, 15, 20, 15, 6)), "xva")
 m2, bm = [u for u in m6 if not slt(2, u.bit_count())], []
 for x in a4:
  rw = 0
  for j, y in enumerate(b4):
   v = 0
   for u in m2:
    if (x & u) == u and (y & u) == u:
     v ^= 1
   if v:
    rw |= 1 << j
  c = rw
  for bp, bv in bm:
   if bit(c, bp):
    c ^= bv
  if c:
   bm.append((c.bit_length() - 1, c))
 rkm, bw, wo, ws = len(bm), [], 0, 0
 for x in range(64):
  rw = 0
  for y in range(64):
   mv = 23 + sum(1 - 2 * (((x ^ y) & u).bit_count() & 1) for u in m2)
   ws += mv * mv
   if mv & 1:
    rw |= 1 << y
    wo += 1
  c = rw
  for bp, bv in bw:
   if bit(c, bp):
    c ^= bv
  if c:
   bw.append((c.bit_length() - 1, c))
 ks = F(comb(55, 4), comb(60, 4))
 kd = 2 * ks - 1
 di1 = 6 - sum(1 for u in f2_pivots(m6, [63]) if u.bit_count() == 1)
 eq((rkm, len(bw), wo, ws, kd, di1), (21, 1, 4096, 2445312, F(12965, 32509), 6), "f2s")
 pos((F(rkm - 10), ks - F(17, 27), kd - F(7, 27)))
 w["f2_gkk"] = (F(ig), F(qq), F(rkm), kd, F(len(bw)))


REFERENCE = {
 "ro_tail": (F(18436), F(48194976710656), F(2009, 4500), F(402, 577), F(268, 371)),
 "ite_sep": (F(26336), F(96227), F(1, 2), F(87, 125), F(174, 241)),
 "ent_r2": (F(174, 259), F(11, 18), F(2764739, 25312500), F(2), F(253, 32768)),
 "free_xor": (F(2), F(267, 32), F(335, 16), F(119, 96), F(19)),
 "f2_gkk": (F(1), F(1), F(21), F(12965, 32509), F(1)),
}


def witness():
 r = {}
 for fn in (sharp_ro_tail, sharp_ite_sep, entangled_read2, free_xor_marked_and, f2_grobner_kk_port):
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
 print("76F exact replay")
 print("1  RO beta*=1-log2(phi): qcvx F_crit, 41/134<4/13, Valiant Q(phi), v=402/577 & 268/371")
 print("2  ITE beta1<=beta_opt<=9/29 (>4/13): 26336-box(7/22) & 96227-box(9/29, v=87/125), T_10>RO")
 print("3  Entangled read-2: al2=1/2->174/259>2/3 (cut 11/18), L1 deg-4 CS, PAR<=2, F_tw4 W4=1/64>259/32768")
 print("4  Free-XOR 3-mark AND: pA*pB=(2/3)r^2, CRT E_{3,3} L1=267/32>8 & ANF-5, top-XOR strip, MUX_3=(26,19)")
 print("5  SPLIT PORT 75N->76F F2-Grobner-KK: XOR(1,0) vs AND(0,1), M_le2 rk=21, Walsh-mod2 rk=1")
 print("named damages", len(dm))


if __name__ == "__main__":
 main()
