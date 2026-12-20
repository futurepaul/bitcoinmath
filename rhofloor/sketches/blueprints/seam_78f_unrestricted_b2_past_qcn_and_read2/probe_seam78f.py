"""Seam 78F."""
from fractions import Fraction as F
from itertools import combinations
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
bc = int.bit_count

def anf2(d, vl):
 af = list(vl)
 for i in range(d):
  st = 1 << i
  for m in range(1 << d):
   if m & st:
    af[m] ^= af[m ^ st]
 return af

def altm(n, qf):
 q0 = qf(0)
 qe = [qf(1 << i) ^ q0 for i in range(n)]
 return [sum((1 << j) for j in range(n) if i != j and (qf((1 << i) | (1 << j)) ^ q0 ^ qe[i] ^ qe[j])) for i in range(n)]

def rref(n, ri):
 r, pv, rw = list(ri), [], 0
 for c in range(n):
  fn = -1
  for i in range(rw, len(r)):
   if bit(r[i], c):
    fn = i
    break
  if not slt(fn, 0):
   r[rw], r[fn] = r[fn], r[rw]
   for i in range(len(r)):
    if i != rw and bit(r[i], c):
     r[i] ^= r[rw]
   pv.append(c)
   rw += 1
 return tuple(r[:rw]), tuple(pv)

def es_tf(ps, fn):
 n = len(ps)
 pv = [F(1) for _ in range(1 << n)]
 for m in range(1 << n):
  for i in range(n):
   pv[m] *= ps[i] if bit(m, i) else (F(1) - ps[i])
 tv = [pv[m] * F(fn(m)) for m in range(1 << n)]
 for i in range(n):
  st, pi, qi, nx = 1 << i, ps[i], F(1) - ps[i], [None] * (1 << n)
  for b in range(1 << n):
   if not (b & st):
    nx[b], nx[b + st] = tv[b] + tv[b + st], (-pi) * tv[b] + qi * tv[b + st]
  tv = nx
 es = [F(0)] * (n + 1)
 for sm in range(1 << n):
  dn = F(1)
  for i in range(n):
   if bit(sm, i):
    dn *= ps[i] * (F(1) - ps[i])
  es[bc(sm)] += (tv[sm] * tv[sm]) / dn
 return es, tv, pv

def itr(ps, tv, d):
 n = len(ps)
 cr = [tv[sm] if not slt(d, bc(sm)) else F(0) for sm in range(1 << n)]
 for i in range(n):
  st, pi, qi, iv = 1 << i, ps[i], F(1) - ps[i], F(1) / (ps[i] * (F(1) - ps[i]))
  nx = [None] * (1 << n)
  for b in range(1 << n):
   if not (b & st):
    c0, c1 = cr[b], cr[b + st] * iv
    nx[b], nx[b + st] = c0 - pi * c1, c0 + qi * c1
  cr = nx
 return cr

def blk_j(n, fv, bm):
 bq = bc(bm)
 if slt(bq, 2):
  return F(0)
 lo, hi, ts, qs = cdiv(bq, 4), (3 * bq) // 4, 1 << n, F(0)
 el = [i for i in range(n) if bit(bm, i)]
 for p in range(ts):
  wq = bc(p & bm)
  if not slt(wq, lo) and not slt(hi, wq):
   fl = sum(1 for i in el if bit(p, i) for j in el if not bit(p, j) and fv[p] != fv[p ^ (1 << i) ^ (1 << j)])
   qs += F(fl, ts * wq * (bq - wq))
 return F(bq, 2) * qs

def iso_rm2(w):
 q1 = lambda p: (bc(p & (p >> 1) & 0x7F) & 1) ^ (bit(p, 0) & bit(p, 5)) ^ (bit(p, 2) & bit(p, 7)) ^ bit(p, 0) ^ bit(p, 6)
 q2 = lambda p: (bc(p & (p >> 1) & 0x2A) & 1) ^ (bit(p, 7) & bit(p, 0)) ^ bit(p, 2)
 a1, a2 = altm(8, q1), altm(8, q2)
 k1 = tuple(d for d in range(256) if all(q1(p ^ d) == q1(p) for p in range(256)))
 k2 = tuple(d for d in range(256) if all(q2(p ^ d) == q2(p) for p in range(256)))
 eq((len(rref(8, a1)[1]), len(rref(8, a2)[1]), k1, k2), (8, 8, (0,), (0,)), "rk8")
 def gi(hr, mt, p0, qs):
  bs, sp = [], {0}
  for _ in range(8):
   es = list(hr) + [sum((1 << j) for j in range(8) if (bc(v & am[j]) & 1)) for am in mt for v in bs]
   fn = next((cd for cd in range(1, 256) if cd not in sp and all((bc(cd & er) & 1) == 0 for er in es)), 0)
   if fn == 0:
    break
   bs.append(fn)
   sp |= {u ^ fn for u in list(sp)}
  t0 = len(bs)
  lq = [sum((1 << q) for q in range(t0) if (qf(p0 ^ bs[q]) ^ qf(p0))) for qf in qs]
  vb, vs = [], {0}
  for cx in range(1, 1 << t0):
   if cx not in vs and all((bc(cx & lm) & 1) == 0 for lm in lq):
    vc = 0
    for q in range(t0):
     if bit(cx, q):
      vc ^= bs[q]
    vb.append(vc)
    vs |= {u ^ cx for u in list(vs)}
  return tuple(bs), tuple(vb)
 p0 = 0b01011010
 b1, v1 = gi((), (a1,), p0, (q1,))
 b2, v2 = gi((0xFF,), (a1, a2), p0, (q1, q2))
 r1, p1 = rref(8, v1)
 eq((len(b1), len(v1), len(b2), len(v2), r1, p1), (4, 3, 3, 1, (1, 58, 4), (0, 1, 2)), "iso8")
 for x in range(8):
  px = p0 ^ (r1[0] if bit(x, 0) else 0) ^ (r1[1] if bit(x, 1) else 0) ^ (r1[2] if bit(x, 2) else 0)
  eq((q1(px), tuple(bit(px, v) for v in p1)), (q1(p0), tuple(bit(p0, p1[q]) ^ bit(x, q) for q in range(3))), "c1f")
 px = p0 ^ v2[0]
 eq((q1(px), q2(px), bc(px) & 1), (q1(p0), q2(p0), bc(p0) & 1), "c2f")
 g8 = lambda p: ((bit(p, 0) & bit(p, 1)) | ((1 - bit(p, 4)) & bit(p, 6))) | bit(p, 7)
 dm, pj, on, fp = (0x0F, 0x30, 0xC0), 0b01010011, 0, [0, 0, 0]
 for x in range(8):
  px = pj ^ (dm[0] if bit(x, 0) else 0) ^ (dm[1] if bit(x, 1) else 0) ^ (dm[2] if bit(x, 2) else 0)
  eq((bit(px, 0), bit(px, 4), bit(px, 6)), (1 ^ bit(x, 0), 1 ^ bit(x, 1), 1 ^ bit(x, 2)), "px8")
  vx = g8(px)
  on += vx
  for q in range(3):
   if vx != g8(px ^ dm[q]):
    fp[q] += 1
 al, ix = F(on, 8), sum(F(fp[q], 8) for q in range(3))
 uk = 4 * al * (F(1) - al) * F(5)
 s1, s2 = uk - ix * ix, F(5) - uk
 qr = lambda p: (bit(p, 0) & bit(p, 1) & bit(p, 2)) ^ (bit(p, 3) & bit(p, 4) & bit(p, 5)) ^ bit(p, 6)
 zs = tuple(p for p in range(256) if (qr(p), q1(p), q2(p)) == (qr(p0), q1(p0), q2(p0)))
 zf = tuple(p for p in range(256) if all(bit(p, j) == bit(p0, j) for j in range(8)))
 eq((al, ix, uk, s1, s2, len(zs), len(zf)), (F(7, 8), F(3, 4), F(35, 16), F(13, 8), F(45, 16), 38, 1), "rmw")
 pos((s1, s2))
 w["iso_rm2"] = (F(len(b1)), F(len(v1)), ix, uk, F(len(zs)))

def hyper_pair(w):
 sh1 = lambda p: (p >> 1) | ((p & 1) << 23)
 q2 = lambda p: bc(p & sh1(p)) & 1
 q3 = lambda p: bc(p & sh1(p) & sh1(sh1(p))) & 1
 hr, ur, bl, bat = 0xAAAAAA, (1 << 24) - 1, [], []
 nb = [sum(1 << ((i + d) % 24) for d in (-2, -1, 1, 2)) for i in range(24)]
 for _ in range(24):
  pr = next(((dm, ui) for ui, am in enumerate((0x000FFF, 0xFFF000)) for av in ([i for i in range(24) if bit(ur & am, i)],) if not slt(len(av), 3) for sm in (3, 5, 6) for dm in (sum(1 << av[k] for k in range(3) if bit(sm, k)),) if (bc(dm & hr) & 1) == 0), None)
  if pr is None:
   break
  fb, fu = pr
  bl.append(fb)
  bat.append(fu)
  for i in range(24):
   if bit(fb, i):
    ur &= ~nb[i]
  ur &= ~fb
 p4 = sum(1 << [i for i in range(24) if bit(bm, i)][0] for bm in bl)
 bk = {}
 for q, bm in enumerate(bl):
  bk.setdefault((bat[q], q2(p4 ^ bm) ^ q2(p4), q3(p4 ^ bm) ^ q3(p4)), []).append(bm)
 m4 = tuple(ls[k] ^ ls[k + 1] for cl in sorted(bk) for ls in (bk[cl],) for k in range(0, len(ls) - 1, 2))
 sg = lambda p: (bc(p & 0x000FFF), bc(p & 0xFFF000), bc(p & hr) & 1, q2(p), q3(p))
 s0 = sg(p4)
 for dm in (m4[0], m4[1], m4[0] ^ m4[1]):
  eq(sg(p4 ^ dm), s0, "s24")
 eq((tuple(bl), len(m4), tuple(bc(b) for b in m4), s0), ((5, 160, 20480, 655360), 2, (4, 4), (2, 2, 0, 0, 0)), "hp24")
 q6 = lambda p: (bc(p & (p >> 1) & 0x7FFF) & 1) ^ (bit(p, 0) & bit(p, 9)) ^ (bit(p, 4) & bit(p, 13)) ^ bit(p, 1)
 a6 = altm(16, q6)
 eq(len(rref(16, a6)[1]), 16, "rk16")
 ua, db = list(range(16)), []
 for _ in range(16):
  es = [sum((1 << j) for j in range(16) if (bc(v & a6[j]) & 1)) for v in db]
  nd = len(es) + 2
  if slt(len(ua), nd):
   break
  fn = next((dm for sm in range(1, 1 << nd) if not (bc(sm) & 1) for dm in (sum(1 << ua[k] for k in range(nd) if bit(sm, k)),) if all((bc(dm & er) & 1) == 0 for er in es)), 0)
  req(fn != 0, "d16")
  db.append(fn)
  ua = [i for i in ua if not bit(fn, i)]
 p6 = sum(1 << i for bm in db for el in ([j for j in range(16) if bit(bm, j)],) for i in el[:len(el) >> 1])
 b6 = {0: [], 1: []}
 for bm in db:
  b6[q6(p6 ^ bm) ^ q6(p6)].append(bm)
 m6 = [ls[k] ^ ls[k + 1] for c in (0, 1) for ls in (b6[c],) for k in range(0, len(ls) - 1, 2)]
 for dm in (m6[0], m6[1], m6[0] ^ m6[1]):
  eq((q6(p6 ^ dm), bc(p6 ^ dm)), (q6(p6), bc(p6)), "m16")
 r3 = []
 for n in (6, 7):
  qc = [sum(bit(p, j) & bit(p, (j + 1) % n) & bit(p, (j + 2) % n) for j in range(n)) & 1 for p in range(1 << n)]
  bs = [blk_j(n, qc, bm) for bm in range(1 << n)]
  def wk(rm):
   if rm == 0:
    yield F(0), 0
    return
   lb = rm & -rm
   rs = rm ^ lb
   rb = [i for i in range(n) if bit(rs, i)]
   for sm in range(1 << len(rb)):
    bm = lb | sum(1 << rb[k] for k in range(len(rb)) if bit(sm, k))
    bq = bc(bm)
    for ss, ab in wk(rs ^ (bm ^ lb)):
     yield bs[bm] + ss, (bq if not slt(bq, 2) else 0) + ab
  rt = [sc / F(ac) for sc, ac in wk((1 << n) - 1) if ac != 0]
  r3.append((len(rt), min(rt), bs[(1 << n) - 1]))
 eq((tuple(bc(b) for b in db), tuple(bc(b) for b in m6), tuple(r3)), ((2, 2, 2, 4, 2), (4, 6), ((202, F(1, 16), F(55, 64)), (876, F(3, 32), F(2303, 1920)))), "qc3p")
 pos((r3[0][1], r3[1][1]))
 w["hyper_pair"] = (F(len(bl)), F(len(m4)), F(sum(bc(b) for b in m6)), r3[0][1], r3[1][1])

def cubic_evas(w):
 def m7(a, b):
  rs = 0
  for i in range(7):
   if bit(b, i):
    rs ^= a << i
  for i in range(12, 6, -1):
   if bit(rs, i):
    rs ^= 0b10000011 << (i - 7)
  return rs
 def t7(a):
  x, s = a, 0
  for _ in range(7):
   s ^= x & 1
   x = m7(x, x)
  return s
 f7 = [t7(m7(x, m7(m7(x, x), m7(m7(x, x), m7(x, x))))) for x in range(128)]
 a7 = anf2(7, f7)
 d7 = max(bc(m) for m in range(128) if a7[m])
 k7 = tuple(d for d in range(128) if all(f7[p ^ d] == f7[p] for p in range(128)))
 cs = cf = df = ac = 0
 for pv in combinations(range(7), 4):
  fl = [[j for j in range(p + 1, 7) if j not in pv] for p in pv]
  np = [j for j in range(7) if j not in pv]
  for mk in range(1 << sum(len(f) for f in fl)):
   rm, pts = mk, [0]
   for r, f in enumerate(fl):
    mr = rm & ((1 << len(f)) - 1)
    rm >>= len(f)
    v = (1 << pv[r]) | sum(1 << f[i] for i in range(len(f)) if bit(mr, i))
    pts = pts + [u ^ v for u in pts]
   cs += 1
   cd = 0
   for cm in range(8):
    p0 = sum(1 << np[i] for i in range(3) if bit(cm, i))
    vl = [f7[p0 ^ u] for u in pts]
    cf += 1 if all(v == vl[0] for v in vl) else 0
    af = anf2(4, vl)
    if all(af[m] == 0 for m in range(16) if not slt(bc(m), 2)):
     df += 1
     cd += 1
   ac += 1 if cd == 8 else 0
 eq((d7, k7, cs, cf, df, ac), (3, (0,), 11811, 0, 119, 0), "g7f")
 p1, p2, p3 = ((0, 1, 2), (3, 4, 5), (6, 7, 8), (9, 10, 11)), ((4, 8, 9), (7, 11, 0), (10, 2, 3), (1, 5, 6)), ((6, 7, 11), (10, 1, 2), (4, 5, 9), (0, 3, 8))
 us = [0] * 12
 for r in range(4):
  st = set(p1[r]) | set(p2[r]) | set(p3[r])
  eq(len(st), 9, "g9")
  for i in st:
   us[i] += 1
 eq(tuple(us), (3,) * 12, "u12")
 fv = [sum((sum(bit(p, i) for i in p1[r]) & 1) & (sum(bit(p, i) for i in p2[r]) & 1) & (sum(bit(p, i) for i in p3[r]) & 1) for r in range(4)) & 1 for p in range(4096)]
 nf = sum(F(sum(fv[p] ^ fv[p ^ (1 << i)] for p in range(4096)), 4096) for i in range(12))
 k2 = tuple(d for d in range(4096) if all(fv[p ^ d] == fv[p] for p in range(4096)))
 cg, l8 = comb(19, 3) - 19 * (50 - 18), []
 for a in range(8):
  for b in range(8):
   sb = 2 if b == 7 else 1
   g = (sum(1 << (64 * a + 8 * b + t) for t in range(8)), sum(1 << (64 * t + 8 * ((b + 1) & 7) + a) for t in range(8)), sum(1 << (64 * ((a + sb) & 7) + 8 * t + ((a + sb + b) & 7)) for t in range(8)))
   eq(bc(g[0] | g[1] | g[2]), 24, "d8")
   l8.extend(g)
 r8 = len(rref(512, l8)[1])
 b8 = [sum(1 << (64 * (2 * i + dx) + 8 * (2 * j + dy) + (2 * k + dz)) for dx in (0, 1) for dy in (0, 1) for dz in (0, 1)) for i in range(4) for j in range(4) for k in range(4)]
 u8 = 0
 for bx in b8:
  u8 |= bx
 c0 = sum(1 for bx in b8 for ln in l8 if (bx & ln) == 0)
 c2 = sum(1 for bx in b8 for ln in l8 if bc(bx & ln) == 2)
 si = nf - F(5)
 eq((nf, si, len(k2), cg, r8, len(b8), bc(u8), c0, c2), (F(21, 4), F(1, 4), 4, 361, 169, 64, 512, 11520, 768), "fe12")
 pos((si, F(cg)))
 w["cubic_evas"] = (F(cs), F(df), nf, F(r8), F(len(b8)))

def spine_read2(w):
 p6 = (F(1, 4), F(3, 5), F(2, 3), F(4, 5), F(1, 3), F(7, 10))
 a3 = lambda m: (bit(m, 0) & bit(m, 1)) | bit(m, 2)
 a2 = lambda m: (1 - bit(m, 0)) & bit(m, 3)
 d2 = lambda m: (1 - a2(m)) & (bit(m, 4) | (1 - bit(m, 5)))
 a1 = lambda m: bit(m, 1) & (1 - bit(m, 4))
 d1 = lambda m: (1 - a1(m)) & ((1 - bit(m, 2)) | (bit(m, 3) & bit(m, 5)))
 fs = lambda m: a1(m) | (((1 - bit(m, 2)) | (bit(m, 3) & bit(m, 5))) & (a2(m) | ((bit(m, 4) | (1 - bit(m, 5))) & a3(m))))
 for m in range(64):
  eq(fs(m), a1(m) + d1(m) * (a2(m) + d2(m) * a3(m)), "spid")
 fn = (a1, d1, a2, d2, a3)
 ev = [es_tf(p6, f) for f in fn]
 r6, ct = ev[0][2], (2, 2, 1, 1, 1)
 pt = [itr(p6, ev[i][1], ct[i]) for i in range(5)]
 wt = [sum(ev[i][0][ct[i] + 1:]) for i in range(5)]
 l1 = c2 = t2 = eb = F(0)
 em = []
 for m in range(64):
  qm, fm = pt[0][m] + pt[1][m] * (pt[2][m] + pt[3][m] * pt[4][m]), F(fs(m))
  dg = abs(fm - qm)
  rm = tuple(abs(F(fn[i](m)) - pt[i][m]) for i in range(5))
  em.append(rm)
  ub = (F(1) + rm[0] + rm[1]) * (F(1) + rm[2] + rm[3]) * (F(1) + rm[4]) - F(1)
  req(not slt(ub, dg), "pwsp")
  l1 += r6[m] * dg
  eb += r6[m] * ub
  cv = F(0) if slt(qm, F(0)) else (F(1) if slt(F(1), qm) else qm)
  c2 += r6[m] * ((fm - cv) ** 2)
  t2 += r6[m] * ((fm - (F(0) if slt(qm, F(1, 2)) else F(1))) ** 2)
 ts = F(0)
 for x1 in (0, 1, 2):
  for x2 in (0, 1, 2):
   for x3 in (0, 1):
    if x1 or x2 or x3:
     tl = sum(r6[m] * (F(1) if x1 == 0 else em[m][x1 - 1]) * (F(1) if x2 == 0 else em[m][x2 + 1]) * (F(1) if x3 == 0 else em[m][4]) for m in range(64))
     nw = (F(1) if x1 == 0 else wt[x1 - 1]) * (F(1) if x2 == 0 else wt[x2 + 1]) * (F(1) if x3 == 0 else wt[4])
     req(not slt(nw, tl * tl), "lwsp")
     ts += tl
 eq(ts, eb, "lws")
 p4 = lambda n, r: sum(F(comb(n, j)) * (F(1, 4) ** j) * (F(3, 4) ** (n - j)) for j in range(r + 1))
 fw = [F((1 if all(bit(m, i) | (1 - bit(m, 3 + i)) for i in range(3)) else 0) & bit(m, 6)) for m in range(128)]
 for i in range(7):
  st = 1 << i
  for b in range(128):
   if not (b & st):
    u, v = fw[b], fw[b + st]
    fw[b], fw[b + st] = (u + v) / F(2), (u - v) / F(2)
 drs = []
 for d in range(8):
  pe, po = p4(3, min(3, d // 2)), (p4(3, min(3, (d - 1) // 2)) if not slt(d, 1) else F(0))
  e2 = F(0)
  for xm in range(8):
   for yv in (0, 1):
    fm = xm | (xm << 3) | (yv << 6)
    vl = sum(fw[sm] * (F(-1) if (bc(fm & sm) & 1) else F(1)) for sm in range(128) if not slt(d, bc(sm)))
    eq(vl, F(1, 2) * pe + (F(yv) - F(1, 2)) * po, "dcl")
    e2 += F(1, 16) * ((F(yv) - vl) ** 2)
  drs.append(e2)
 def sp_w(k):
  cf = [1, 1]
  for _ in range(k):
   nx = [0] * (len(cf) + 2)
   for i, c in enumerate(cf):
    nx[i] += 9 * c
    nx[i + 1] += 2 * c
    nx[i + 2] += c
   cf = nx
  return [F(c, 4 * (16 ** k)) for c in cf]
 eq(sp_w(3), [sum(fw[sm] * fw[sm] for sm in range(128) if bc(sm) == j) for j in range(8)], "sw3")
 d0, y0, a0 = F(1, 4) * ((F(1) - p4(40, 5)) ** 2 + (F(1) - p4(40, 4)) ** 2), sum(sp_w(40)[11:]), F(3, 4) ** 40
 sw = (a0 / F(2) - (a0 * a0) / F(4)) - y0
 eg = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
 ic = [[8 + i for i, e in enumerate(eg) if a in e] for a in range(4)]
 ba = [("o", ("a", ("v", 2 * a), ("v", 2 * a + 1)), ("a", ("o", ("v", ic[a][0]), ("o", ("v", ic[a][1]), ("v", ic[a][2]))), ("o", ("v", 2 * a), ("v", 2 * a + 1)))) for a in range(4)]
 ra = ("a", ("o", ba[0], ba[1]), ("o", ba[2], ba[3]))
 tc, sc = [0] * 14, []
 def wk(nd):
  if nd[0] == "v":
   tc[nd[1]] += 1
   return 1, 1 << nd[1], 0, {nd[1]: 1}
  q1, m1, k1, u1 = wk(nd[1])
  q2, m2, k2, u2 = wk(nd[2])
  cm = dict(u1)
  for ky, vl in u2.items():
   cm[ky] = cm.get(ky, 0) + vl
  lv = q1 + q2
  if slt(lv, 28) and all(vl == 2 for vl in cm.values()):
   sc.append(lv)
  return lv, m1 | m2, k1 + k2 + (1 if (m1 & m2) else 0), cm
 lk, _, ck, _ = wk(ra)
 p3 = (F(1, 2),) * 3
 m3, _, _ = es_tf(p3, lambda m: 1 if slt(bc(m), 2) else 0)
 o3, _, _ = es_tf(p3, lambda m: 1 if not slt(bc(m), 1) else 0)
 e3, _, _ = es_tf(p3, lambda m: 1 if bc(m) == 1 else 0)
 bj = e3[3] / (sum(m3[2:]) + sum(o3[2:]))
 su, sl, sh, sj = eb - l1, l1 - c2, 2 * l1 - t2, bj - F(1)
 eq((l1, eb, c2, t2, int(100 * su), int(100 * sl), int(100 * sh), int(1000 * d0), int(d0 / y0), int(10000000 * sw), drs[0], drs[3], drs[7], lk, tuple(tc), ck, tuple(sc), e3[0], bj, sj), (F(96694697, 632812500), F(6166487, 8437500), F(229506958468409, 6407226562500000), F(1, 60), 57, 11, 28, 470, 117807, 10, F(5465, 16384), F(25, 2048), F(0), 28, (2,) * 14, 7, (), F(9, 64), F(9, 8), F(1, 8)), "r2sp")
 pos((su, sl, sh, sj, sw))
 w["spine_read2"] = (l1, t2, drs[0], F(lk), bj)

def f3_split_port(w):
 l3 = ((0b00101, 0b01010, 0b10001), (0b01100, 0b10010, 0b00111), (0b11001, 0b00110, 0b01011))
 ev = lambda mk, p: bc(mk & p) & 1
 mc, ow = [0] * 32, 0
 for abc in range(512):
  a, b, c = abc & 7, (abc >> 3) & 7, (abc >> 6) & 7
  fv = []
  for p in range(32):
   og = f3 = f0 = f1 = f2 = fl = zc = 0
   for m, (m0, m1, m2) in enumerate(l3):
    al, be, ga = ev(m0, p), ev(m1, p), ev(m2, p)
    am, bm, cm = bit(a, m), bit(b, m), bit(c, m)
    ap, bp, cp = al ^ am, be ^ bm, ga ^ cm
    og ^= al & be & ga
    f3 ^= ap & bp & cp
    zc += ap & bp & cp
    f0 ^= am & bp & cp
    f1 ^= bm & ap & cp
    f2 ^= cm & ap & bp
    fl ^= (bm & cm & ap) ^ (am & cm & bp) ^ (am & bm & cp) ^ (am & bm & cm)
   eq(og, f3 ^ f0 ^ f1 ^ f2 ^ fl, "f4x")
   mc[p] += zc
   ow += og
   fv.append(fl)
  af = anf2(5, fv)
  req(all(af[pm] == 0 for pm in range(32) if not slt(bc(pm), 2)), "fld1")
 eq((tuple(mc), ow), ((192,) * 32, 6144), "mu3")
 se, bh, dl = F(0), F(1), 0
 for ab in range(256):
  a, b = ab & 15, ab >> 4
  dl += bc(a) + bc(b)
  ct, cb = [0, 0], [0, 0]
  for p in range(256):
   z = fl = 0
   for r in range(4):
    al, be = bit(p, 2 * r + 1), bit(p, 2 * r) ^ bit(p, (2 * r + 2) & 7)
    ar, br = bit(a, r), bit(b, r)
    z += (al ^ ar) & (be ^ br)
    fl ^= (br & al) ^ (ar & be) ^ (ar & br)
   cv = (1 + z + (z * (z - 1)) // 2) % 3
   cv = -1 if cv == 2 else cv
   ts = -1 if (z & 1) else 1
   ct[fl] += 1
   if cv != ts:
    cb[fl] += 1
  se += F(cb[0] + cb[1], 256)
  for sb in (0, 1):
   if not slt(ct[sb], 128):
    he = F(cb[sb], ct[sb])
    if slt(he, bh):
     bh = he
 aq, ad = se / F(256), F(dl, 256)
 w0, dc = 1, 6
 def bn(n, r):
  nm = dn = 1
  for i in range(r):
   nm *= n - i
   dn *= i + 1
  return nm // dn
 pr = lambda z: ((-1) ** w0) * sum(((-2) ** r) * bn(z - w0, r) for r in range(dc + 1))
 for z in range(w0, w0 + dc + 1):
  ts = -1 if (z & 1) else 1
  v3 = pr(z) % 3
  eq((pr(z), -1 if v3 == 2 else v3), (ts, ts), "cvz")
 fe = r2 = F(0)
 for z in range(17):
  pz = F(comb(16, z)) * (F(1, 4) ** z) * (F(3, 4) ** (16 - z))
  ts = -1 if (z & 1) else 1
  v3 = pr(z) % 3
  if (-1 if v3 == 2 else v3) != ts:
   fe += pz
  r2 += pz * F((ts - pr(z)) ** 2)
 sg = tuple(s * cdiv(36, s) for s in (1, 2, 3, 4))
 sc = tuple(s * s * cdiv(36, s) for s in (1, 2, 3, 4))
 sf, sd = F(1, 31) - fe, F(sc[1] - sc[0])
 eq((aq, bh, ad, pr(0), pr(9), fe, int(1000 * sf), int(10 * r2), sg, sc), (F(13, 256), F(0), F(4), -127, -769, F(33637429, 1073741824), 0, 500406, (36, 36, 36, 36), (36, 72, 108, 144)), "nbf3")
 pos((sf, r2, sd))
 w["f3_split_port"] = (aq, ad, F(abs(pr(0))), fe, F(int(r2)))


REF = {
 "iso_rm2": (F(4), F(3), F(3, 4), F(35, 16), F(38)),
 "hyper_pair": (F(4), F(2), F(10), F(1, 16), F(3, 32)),
 "cubic_evas": (F(11811), F(119), F(21, 4), F(169), F(64)),
 "spine_read2": (F(96694697, 632812500), F(1, 60), F(5465, 16384), F(28), F(9, 8)),
 "f3_split_port": (F(13, 256), F(4), F(127), F(33637429, 1073741824), F(50040)),
}

def wit():
 r = {}
 for fn in (iso_rm2, hyper_pair, cubic_evas, spine_read2, f3_split_port):
  fn(r)
 return r

def data_checks():
 rc = wit()
 ts = {k: (lambda o, ky=k: o[ky] == REF[ky]) for k in REF}
 dm = {}
 for k, og in rc.items():
  for i, v in enumerate(og):
   al = og[:i] + (v + 1,) + og[i + 1:]
   eq((type(al), len(al)), (tuple, len(og)), "sh")
   dm[f"{k}-{i}"] = k, {**rc, k: al}
 return rc, ts, dm

def main():
 rc, ts, dm = data_checks()
 eq(rc.keys(), REF.keys(), "ob")
 for k, fn in ts.items():
  req(fn(rc), k)
 for lb, (k, d) in dm.items():
  req(not ts[k](d), lb)
 print("78F replay")
 print("1 RM2+fiber: rk8->3, m2->1, JK 3/4, |Z|=38")
 print("2 Hyper+pair: QC24+QC24^3->2, rk16->(4,6), J=(1/16,3/32)")
 print("3 Cubic: F2^7 tr(x^7) 0/94488, Fexp12 I=21/4, m8:169/64bx")
 print("4 Spine R2: L1=96694697/632812500, >117807x, K4 0, 9/8")
 print("5 SPLIT PORT 77X->78F: QC8 13/256->0, |PR(0)|=127, >50040")
 print("damages", len(dm))


if __name__ == "__main__":
 main()
