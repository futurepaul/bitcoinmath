"""Seam 78X exact checks (v2)."""
from fractions import Fraction as Q
from itertools import combinations as C, permutations as PM, product as P
from math import comb, prod

bc = int.bit_count

def cb(n, r=3):
 return P(range(n), repeat=r)

def check(n, o, e):
 if o != e:
  raise RuntimeError((n, o, e))

def rk2(rows, bits):
 bas = {}
 for v in rows:
  for b in range(bits - 1, -1, -1):
   if (v >> b) & 1:
    if b in bas:
     v ^= bas[b]
    else:
     bas[b] = v
     break
 return len(bas)

def rk_mod(rows, p):
 bas = {}
 for rw in rows:
  v = [x % p for x in rw]
  for j, u in enumerate(v):
   if u:
    if j not in bas:
     iv = pow(u, -1, p)
     bas[j] = [(x * iv) % p for x in v]
     break
    v = [(x - u * y) % p for x, y in zip(v, bas[j], strict=True)]
 return len(bas)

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
 return ac

def fwht(vec, bits):
 a, n = list(vec), 1 << bits
 for s in range(bits):
  st = 1 << s
  for i in range(0, n, 2 * st):
   for j in range(i, i + st):
    u, v = a[j], a[j + st]
    a[j], a[j + st] = u + v, u - v
 return a

def anf_deg(bits, h):
 a = list(bits)
 for i in range(h):
  bt = 1 << i
  for m in range(1 << h):
   if m & bt:
    a[m] ^= a[m ^ bt]
 return max((bc(m) for m in range(1 << h) if a[m]), default=0)

def qsum(ps):
 return (sum(p[0] for p in ps), sum(p[1] for p in ps))

def qsc(c, x):
 return (c * x[0], c * x[1])

def qmul(x, y):
 return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])

def qpow(x, e):
 r = (Q(1), Q(0))
 for _ in range(e):
  r = qmul(r, x)
 return r

def ce(u, n):
 return bc(u & ((u >> 1) | ((u & 1) << (n - 1))))

def j_pi(n, pt):
 qc = [ce(u, n) & 1 for u in range(1 << n)]
 return sum(Q(sum(qc[p] != qc[p ^ (1 << u) ^ (1 << v)] for u, v in C(aq, 2) for p in range(1 << n) if ((p >> u) ^ (p >> v)) & 1), (len(aq) - 1) << n) for aq in pt if len(aq) >= 2)

def thm11_norms():
 br = 0
 for a, b, c in cb(2):
  ta, tb, tc = 1 - 2 * a, 1 - 2 * b, 1 - 2 * c
  if Q(3 + ta + tb + tc - ta * tb - ta * tc - tb * tc + ta * tb * tc, 4) != Q(1 - 2 * (a & b & c)):
   br += 1
 wr = [1 - 4 * int(m == 7) for m in range(8)]
 tg = [1 - 2 * int(m == 7) for m in range(8)]
 ipr = sum(x * y for x, y in zip(wr, tg, strict=True))
 sg = ((-1, -1), (-1, 1), (1, -1), (1, 1))
 dr = [abs(sum(wr[4 * a + 2 * b + c] * u[a] * v[b] * z[c] for a, b, c in cb(2))) for u, v, z in P(sg, repeat=3)]
 zt, cz, bc0 = (Q(1), Q(1)), (Q(0), Q(-1)), 0
 for a, b, c in cb(2):
  s = a + b + c
  t3 = (Q(1, 3) if (s & 1) == 0 else Q(-1, 3), Q(0))
  if qsum((qsc(Q(2, 3), qmul(cz, qpow(zt, s))), qsc(Q(2, 3), qmul(zt, qpow(cz, s))), t3)) != (Q(1 - 2 * (a & b & c)), Q(0)):
   bc0 += 1
 wc = (2, 1, 2, -4)
 ipc = sum(wc[a + b + c] * (1 - 2 * (a & b & c)) for a, b, c in cb(2))
 sb, s1, s2 = 0, Q(0), Q(0)
 for xv in (Q(-1), Q(-3, 4), Q(-1, 2), Q(0), Q(1, 2), Q(1)):
  qr = 41 - 24 * xv - 16 * xv * xv
  d1, r1 = (7 - 4 * xv) ** 2 - qr, 8 * ((2 * xv - 1) ** 2)
  d2, r2 = (11 + 4 * xv) ** 2 - qr, 16 * (xv + 1) * (2 * xv + 5)
  if d1 != r1:
   sb += 1
  if d2 != r2:
   sb += 2
  s1 += d1
  s2 += d2
 is3, sig, bo = (Q(1, 2), Q(1)), (0, 1, -1), 0
 for a, b, c in cb(3):
  s = int(a != 0) + int(b != 0) + int(c != 0)
  val = qsum(((Q(1, 4), Q(0)), qsc(Q(1, 2), qmul(cz, qpow(zt, s))), qsc(Q(1, 2), qmul(zt, qpow(cz, s))), (Q(1, 4) if (s & 1) == 0 else Q(-1, 4), Q(0)), qsc(Q(sig[a] * sig[b] * sig[c]), is3)))
  e = (a * b * c) % 3
  if val != ((Q(1), Q(0)) if e == 0 else ((Q(0), Q(1)) if e == 1 else (Q(-1), Q(-1)))):
   bo += 1
 byw, gl = {}, 0
 for q0, q1, q2 in cb(2):
  r0, r1, r2 = 1 - 2 * q0, 1 - 2 * q1, 1 - 2 * q2
  v3 = [1, r0, r1, r2, r0 * r1, r0 * r2, r1 * r2]
  rw = [(x % 3) for x in (v3 + [(-r0 * r2) * x for x in v3])]
  gl = len(rw)
  byw[(1 + q0 + 2 * q1 + 3 * q2) % 6] = rw
 rk6 = rk_mod([byw[w] for w in range(6)], 3)
 uf = lambda a, b, c, d: 1 - 2 * (d ^ (a & b & c))
 u2b = sum(((1 - a) * (1 - 2 * d) + a * (1 - 2 * d) * (1 - 2 * (b & c))) != uf(a, b, c, d) for a, b, c, d in cb(2, 4))
 sg3 = Q(sum((1 - 2 * int(sum(z) >= 2)) * (1 - 2 * (z[0] ^ z[1] ^ z[2])) for z in cb(2)), 8)
 bnu = Q(sum(uf(a, b0, c0, d) * uf(a, b0, c1, d) * uf(a, b1, c0, d) * uf(a, b1, c1, d) for a, d, b0, b1, c0, c1 in cb(2, 6)), 64)
 fb = [[[gtr(gmul(x, gmul(y, z, 4, 19), 4, 19), 4, 19) ^ ((x == y) ^ (x == z) ^ (y == z)) for z in range(16)] for y in range(16)] for x in range(16)]
 fo = sum(fb[x][y][z] for x, y, z in cb(16))
 bns = Q(sum(abs(sum(1 - 2 * (fb[x][y0][z0] ^ fb[x][y0][z1] ^ fb[x][y1][z0] ^ fb[x][y1][z1]) for x in range(16))) for y0, y1, z0, z1 in cb(16, 4)), 16 ** 5)
 rx = [rk2([sum(fb[x][y][z] << z for z in range(16)) for y in range(16)], 16) for x in range(16)]
 return (br, (min(dr), max(dr), sum(dr)), Q(ipr, max(dr)), bc0, (sb, s1, s2), Q(ipc, 9), bo, (gl, rk6), (u2b, sg3, bnu), (fo, bns, min(rx), max(rx)))

def thm12a_halfsplit():
 cnts, hb = [], 0
 for h in (1, 2, 3):
  ml, mr, n = h // 2, (h + 1) // 2, 1 << h
  mk = (1 << ml) - 1
  cnts.append(1 << mr)
  for x, y, z in cb(n):
   xl, xr, yl, yr, zl, zr = x & mk, x >> ml, y & mk, y >> ml, z & mk, z >> ml
   b = xl ^ yr
   if ((bc((yr ^ b) & mk & yl & zl) ^ bc(xr & (xl ^ b) & zr)) & 1) != (bc(x & y & z) & 1):
    hb += 1
 fl = lambda u, v, w: ((u | v) & 1) & (((v >> 1) ^ w) & 1) & ((w >> 1) & 1)
 fr = lambda u, v, w: ((u & (v >> 1) & w) & 1) ^ (((u >> 1) & v & (w >> 1)) & 1)
 nb, nf, no, nr = 0, 0, 0, []
 for x in range(16):
  xl, xr, rw = x & 3, x >> 2, []
  for y in range(16):
   yl, yr, mk = y & 3, y >> 2, 0
   b = xl ^ yr
   for z in range(16):
    zl, zr = z & 3, z >> 2
    tr = fl(xl, yl, zl) ^ fr(xr, yr, zr)
    no += tr
    if ((1 - 2 * fr(xr, xl ^ b, zr)) * (1 - 2 * fl(yr ^ b, yl, zl))) != (1 - 2 * tr):
     nb += 1
    if (sum(((xl ^ yr) == bv) * (fl(yr ^ bv, yl, zl) ^ fr(xr, xl ^ bv, zr)) for bv in range(4)) & 1) != tr:
     nf += 1
    mk |= tr << z
   rw.append(mk)
  nr.append(rk2(rw, 16))
 rk1 = sum(all((((1 - 2 * ((a >> (2 * x + y)) & 1)) * (1 - 2 * ((b >> (2 * x + z)) & 1)) * (1 - 2 * ((c >> (2 * y + z)) & 1))) == (1 - 2 * (x & y & z))) for x, y, z in cb(2)) for a, b, c in cb(16))
 gv = [[(m == 7) ^ (m == v) for m in range(8)] for v in range(8)]
 gm = [1 - 2 * int(m == 7) for m in range(8)]
 dg = [anf_deg(gv[v], 3) for v in range(8)]
 nug = (max(dg), sum(dg), dg[7], sum(sum(1 - 2 * gv[v][m] for v in range(8)) != 6 * gm[m] for m in range(8)), max(sum(gm[m] * (1 - 2 * ((tt >> m) & 1)) for m in range(8)) for tt in range(256) if anf_deg([(tt >> m) & 1 for m in range(8)], 3) <= 2))
 pe = sum((1 - 2 * (bc(x & y & z) & 1)) != sum(int(((x & 1) ^ (y >> 1)) == b) * (1 - 2 * (((x >> 1) & ((x & 1) ^ b) & (z >> 1)) & 1)) * (1 - 2 * ((((y >> 1) ^ b) & (y & 1) & (z & 1)) & 1)) for b in (0, 1)) for x, y, z in cb(4))
 f3s = lambda fw: (sum((v % 3) != 0 for v in fw), next(v % 3 for v in fw if v % 3))
 dk = tuple(f3s(fwht([1 - 2 * (sum(((m >> (2 * i)) & (m >> (2 * i + 1)) & 1) for i in range(r)) & 1) for m in range(64)], 6)) for r in range(4))
 gp = tuple(f3s(fwht([1 - 2 * (sum(((m >> i) & (m >> (h + i)) & (m >> (2 * h + i)) & 1) for i in range(h)) & 1) for m in range(1 << (3 * h))], 3 * h)) for h in (1, 2))
 fwa = tuple(f3s(fwht([1 - 2 * int(m == (1 << (3 * h)) - 1) for m in range(1 << (3 * h))], 3 * h)) for h in (1, 2))
 fwm = f3s(fwht([-1 if ((((m & (m >> 2) & 1) ^ ((m >> 4) & 1)) + 2 * ((((m >> 1) & (m >> 3) & 1)) ^ ((m >> 5) & 1))) % 3) == 0 else 1 for m in range(64)], 6))
 sbs = [(x, y, z) for x, y, z in cb(16) if ((x & 7) == 0) and ((y & 7) == 0) and ((z & 7) == 0)]
 p1 = sum(((x >> 3) & (y >> 3) & (z >> 3)) == 1 for x, y, z in sbs)
 return (tuple(cnts), hb, (nb, nf, no, min(nr), max(nr)), (rk1, pe, nug), (dk, gp, fwa, fwm, (7 ** 3) - 64), (Q(p1, 4096), Q(len(sbs), 4096)))

def r2_lat(lat):
 n = len(lat)
 check("lsq", [len(r) for r in lat], [n] * n)
 fl = (1 << n) - 1
 prs = [(u, v) for u, v in cb(1 << n, 2) if (u | v) == fl]
 mp = len(prs)
 cp, cs = [[0] * mp for _ in range(n)], 0
 for x in range(n):
  eb = 1 << x
  for i1, (u, v) in enumerate(prs):
   m = 0
   for i2, (p, q) in enumerate(prs):
    up, vq = u & p, v & q
    if up == eb or vq == eb or (up ^ vq) == eb:
     m |= 1 << i2
   cp[x][i1] = m
   cs += bc(m)
 def bt(y, av):
  if y == n:
   return 1
  ly = lat[y]
  for i1 in range(mp):
   nx = []
   for z in range(n):
    mm = av[z] & cp[ly[z]][i1]
    if mm == 0:
     break
    nx.append(mm)
   else:
    if bt(y + 1, nx):
     return 1
  return 0
 return (mp, cs, bt(0, [(1 << mp) - 1] * n))

def ap_chk(m, col):
 ap = sum(((u + w - 2 * v) % m) == 0 for s in col for u, v, w in P(s, repeat=3))
 bz = sum(sum((((2 * x + y) % m) in s) and (((x - z) % m) in s) and (((-y - 2 * z) % m) in s) for s in col) != int(((x + y + z) % m) == 0) for x, y, z in cb(m))
 mx = max(k for k in range(1, m + 1) if any(sum(((u + w - 2 * v) % m) == 0 for u, v, w in P(s, repeat=3)) == k for s in C(range(m), k)))
 return (ap, bz, mx)

def thm12b_border():
 ec, eb = [], 0
 for h in (1, 2, 3, 4):
  ml, mr, n = h // 2, (h + 1) // 2, 1 << h
  mk = (1 << ml) - 1
  ec.append(1 << mr)
  for x, y, z in cb(n):
   xl, xr, yl, yr, zl, zr = x & mk, x >> ml, y & mk, y >> ml, z & mk, z >> ml
   if sum(((yl ^ zr) == b) and ((xr ^ yr ^ yl) == b) and ((xl ^ zl ^ ((zr ^ b) & mk)) == 0) for b in range(1 << mr)) != int((x ^ y ^ z) == 0):
    eb += 1
 s0p = [(x, y) for x, y in cb(16, 2) if ((x >> 2) ^ (y >> 2) ^ (y & 3)) == 0]
 s0s = set(s0p)
 cfb = sum(((x ^ d, y) in s0s) and ((x, y ^ d) in s0s) for x, y in s0p for d in range(1, 16))
 e2b = sum(((-1 if (((x ^ y ^ z) & 1) | (((x ^ y ^ z) >> 1) & 1)) == 0 else 1) != (1 - 2 * int((x ^ y ^ z) == 0))) for x, y, z in cb(4))
 apw = (ap_chk(5, ({0, 1}, {2, 3}, {4})), ap_chk(9, ({0, 1, 3, 4}, {2, 5, 6}, {7, 8})))
 cl = lambda n: [[(-y - z) % n for z in range(n)] for y in range(n)]
 r2c = (r2_lat(cl(3)), r2_lat([[y ^ z for z in range(4)] for y in range(4)]), r2_lat(cl(5)))
 knl, db, es, ex1 = [], 0, 0, []
 for n in range(1, 7):
  s0, trs = (3 * (n - 1)) // 2, []
  for i, j, k in cb(n):
   al = i * i + 2 * i * j - 2 * s0 * i + 3 * s0 * s0
   be = j * j + 2 * j * k - 2 * s0 * j + 2 * s0 * s0
   ga = k * k + 2 * k * i - 2 * s0 * k + 2 * s0 * s0
   ex1.append((al, be, ga))
   if (al + be + ga - 6 * s0 * s0) != ((i + j + k - s0) ** 2):
    db += 1
   es += al + be + ga
   if i + j + k == s0:
    trs.append((i, j, k))
  kn = len(trs)
  check("kn_f", (kn, len({(i, j) for i, j, _ in trs}), len({(j, k) for _, j, k in trs}), len({(k, i) for i, _, k in trs})), ((3 * n * n + 3) // 4, kn, kn, kn))
  knl.append(kn)
 cb0, ex2, ces = 0, [], 0
 for n in (3, 5):
  sh = 8 * n * n
  for x in range(1, n + 1):
   for y, z in cb(n, 2):
    ld = 0
    for s in (n, 2 * n):
     e1 = (x - s) ** 2 + 2 * x * y + sh - 2 * s * s
     e2, e3 = (y - s) ** 2 + 2 * y * z, (z - s) ** 2 + 2 * z * x
     ex2.append((e1, e2, e3))
     ces += e1 + 2 * e2 + 3 * e3
     et = e1 + e2 + e3
     if (et - sh) != ((x + y + z - s) ** 2):
      cb0 += 1
     if et == sh:
      ld += 1
    if ld != int(((x + y + z) % n) == 0):
     cb0 += 2
 fa = lambda x, y, z: (2 + 3 * x + y) * (1 + 2 * x + 3 * z) * (2 + y + 2 * z)
 fp = lambda g, p: prod(g(p[(-y - z) % 3], y, z) for y, z in cb(3, 2))
 drs = [p for p in PM(range(3)) if all(p[x] != x for x in range(3))]
 p0 = fp(fa, (0, 1, 2))
 b1w = (len(drs), p0, sum(fp(fa, p) != p0 for p in drs), tuple(fp(lambda x, y, z: int(((x + y + z) % 3) == 0), p) for p in [(0, 1, 2)] + drs))
 return (tuple(ec), eb, (len(s0p), cfb), e2b, apw, r2c, (db, tuple(min(v) for v in zip(*ex1)), es, tuple(knl), 2 * knl[4] - 25), (cb0, tuple(min(v) for v in zip(*ex2)), ces, b1w))

def sum_or(tms, ex):
 u = 0
 for tm in tms:
  if (tm & ex) == 0:
   u |= tm
 return u

def gds(w):
 return [sum(1 << x for x in range(16) if all(((x >> c) & 1) == v for c, v in zip(cs, vs, strict=True))) for cs in C(range(4), w) for vs in cb(2, w)]

def thm21_nonsurj():
 ac = [0b00010001, 0b00100010, 0b01000100, 0b10001000, 0b00110011, 0b01100110]
 du = rk2(ac, 8)
 b1 = [1 << 0, 1 << 1, 1 << 2, 1 << 3]
 b2 = [(1 << 0) ^ (1 << 1) ^ (1 << 4), (1 << 1) ^ (1 << 2) ^ (1 << 5)]
 check("b_inv", rk2(b1 + b2, 6), 6)
 def zrf(xi, ze):
  zr = (b2[0] if (ze & 1) else 0) ^ (b2[1] if (ze & 2) else 0)
  for i in range(4):
   if (xi >> i) & 1:
    zr ^= b1[i]
  return zr
 ic = {}
 for xi, ze in P(range(16), range(4)):
  zr, out = zrf(xi, ze), 0
  for c in range(6):
   if (zr >> c) & 1:
    out ^= ac[c]
  ic[out] = ic.get(out, 0) + 1
 dh = [0, 0, 0]
 for ze in range(4):
  for c1, c2 in C(range(6), 2):
   dh[anf_deg([((zrf(xi, ze) >> c1) & 1) & ((zrf(xi, ze) >> c2) & 1) for xi in range(16)], 4)] += 1
 mv, rv, gv, av, dv = 2048, 256, 256, 32, 256
 rmd = rk2(gds(0) + gds(1) + gds(2), 16)
 mm = []
 for k in (3, 4):
  n, mk = 1 << (2 * k), (1 << k) - 1
  bv = [1 - 2 * ((bc((x & mk) & (x >> k)) ^ int((x >> k) == 0)) & 1) for x in range(n)]
  mm.append((Q(max(abs(v) for v in fwht(bv, 2 * k)), n), Q(sum(bv[x] * (1 - 2 * int((x & mk) != 0)) for x in range(n)), n)))
 ip2 = [1 if (bc((z & 3) & (z >> 2)) & 1) == 0 else -1 for z in range(16)]
 sip = sum(ip2)
 npt, ppt, dc = [z for z in range(16) if ip2[z] == -1], [z for z in range(16) if ip2[z] == 1], []
 bor = lambda tms, pts, sgn: max(sum(sgn * ip2[z] for z in range(16) if (u >> z) & 1) for mk in range(1 << len(pts)) for u in (sum_or(tms, sum(1 << pts[i] for i in range(len(pts)) if (mk >> i) & 1)),))
 for aw in (1, 2, 3):
  tms = gds(aw)
  dc.append((Q(abs(sip - 2 * bor(tms, npt, 1)), 16), Q(abs(-sip - 2 * bor(tms, ppt, -1)), 16)))
 return ((du, len(ic), min(ic.values()), max(ic.values()), tuple(dh)), (Q(dv, av * av), Q(mv * mv, rv * gv * gv)), rmd, tuple(mm), tuple(dc))

def thm22_coupled():
 pm5 = lambda w: (1 ^ w ^ comb(w, 2)) & 1
 we = lambda ws, nb: sum((sum(int(sum((w >> i) & 1 for i in s) >= 3) for s in ws) & 1) != (sum(pm5(sum((w >> i) & 1 for i in s)) for s in ws) & 1) for w in range(1 << nb))
 e3 = we(((0, 1, 2, 3, 4), (1, 2, 3, 4, 5), (2, 3, 4, 5, 6)), 7)
 c3 = Q(128 - 2 * e3, 128)
 e4 = we(((0, 1, 2, 3, 4), (1, 2, 3, 4, 5), (2, 3, 4, 5, 0), (3, 4, 5, 0, 1)), 6)
 c5 = [sum((int(bc(x) >= 3) == mv) and (pm5(bc(x)) == pv) for x in range(32)) for mv, pv in cb(2, 2)]
 em = sum(c5[2 * m0 + p0] * c5[2 * m1 + p1] * c5[2 * m2 + p2] for m0, p0, m1, p1, m2, p2 in cb(2, 6) if int((m0 + m1 + m2) >= 2) != ((p0 & p1) ^ (p0 & p2) ^ (p1 & p2)))
 pd, ed = [], 0
 for w in range(512):
  w0, sl = w & 31, bc(w >> 5)
  fv = int((int(bc(w0) >= 3) + sl) >= 3)
  pv = ((1 ^ sl ^ comb(sl, 2)) ^ (pm5(bc(w0)) & (1 ^ sl))) & 1
  pd.append(pv)
  if fv != pv:
   ed += 1
 pa = [Q(1, 2)]
 for _ in range(2):
  pr = pa[-1]
  pa.append((1 - (1 - pr) ** 2) ** 2)
 return ((Q(e3, 128), c3, c3 - (Q(7, 8) ** 3)), (Q(e4, 64), Q(64 - 2 * e4, 64)), (Q(em, 32768), Q(32768 - 2 * em, 32768)), (anf_deg(pd, 9), Q(ed, 512), Q(512 - 2 * ed, 512)), (tuple(pa), 2 * pa[2] - 1))

def thm31_xorannih():
 al1 = lambda x, y: ((((y >> 1) ^ (y >> 3)) & 1) & (x & 1))
 ga1 = lambda y, z: ((((y >> 2) ^ (y >> 4)) & 1) & (z & 1))
 be1 = lambda x, z: 1 + gtr(gmul(x, z, 7, 131), 7, 131)
 be2 = lambda x, z: 2 - (bc(x & z) & 1)
 tn3 = lambda x, y, z: (al1(x, y) * be1(x, z) + ga1(y, z) * be2(x, z)) % 3
 tn2 = lambda x, y, z: (al1(x, y) & (be1(x, z) & 1)) ^ (ga1(y, z) & (be2(x, z) & 1))
 ky = [d for d in range(128) if all((al1(1, y) == al1(1, y ^ d)) and (ga1(y, 1) == ga1(y ^ d, 1)) for y in range(128))]
 ks, bl, rm = set(ky), [], list(range(7))
 for _ in range(2):
  sb, fn = rm[:4], 0
  for sm in range(1, 16):
   dm = sum(1 << sb[i] for i in range(4) if (sm >> i) & 1)
   if (dm in ks) and ((bc(dm) & 1) == 0):
    fn = dm
    break
  check("sh_fn", fn != 0, True)
  bl.append(fn)
  rm = [u for u in rm if not ((fn >> u) & 1)]
 km = [[Q(0) for _ in range(128)] for _ in range(128)]
 jn, gfl = 0, Q(0)
 for y in range(128):
  ba = [bm for bm in bl if bc(y & bm) * 2 == bc(bm)]
  if ba:
   jn += 1
   wt = Q(1, len(ba))
   for bm in ba:
    km[y][y ^ bm] += wt
    d = bc(bm)
    gfl += Q(wt, 128) * Q((1 << d) - 1, 1 << (d + 1))
  else:
   km[y][y] = Q(1)
 syb = sum(km[y][yp] != km[yp][y] for y, yp in cb(128, 2))
 rwb = sum(sum(km[y]) != Q(1) for y in range(128))
 ivb, tsum = 0, 0
 for x, z in P((0, 7, 19, 127), (0, 11, 29, 127)):
  for y in range(128):
   b3, b2v = (tn3(x, y, z) + bc(y)) % 3, tn2(x, y, z) ^ (bc(y) & 1)
   tsum += b3 + 3 * b2v
   for yp in range(128):
    if km[y][yp] > 0:
     if ((tn3(x, yp, z) + bc(yp)) % 3) != b3:
      ivb += 1
     if (tn2(x, yp, z) ^ (bc(yp) & 1)) != b2v:
      ivb += 2
 ft = lambda x, y, z: (x == y) ^ (x == z) ^ (y == z)
 fo = sum(ft(x, y, z) for x, y, z in cb(16))
 kxyz = tuple(sum(all(ft(x ^ (d if i == 0 else 0), y ^ (d if i == 1 else 0), z ^ (d if i == 2 else 0)) == ft(x, y, z) for x, y, z in cb(16)) for d in range(16)) for i in range(3))
 fks = []
 for n in (5, 6):
  qcn = [ce(u, n) & 1 for u in range(1 << n)]
  fk = {sum(all(qcn[x ^ y] == qcn[x ^ y ^ d] for y in range(1 << n)) for d in range(1 << n)) for x in range(1 << n)}
  check("fib_eq", len(fk), 1)
  fks.append((ce(3, n), sum(qcn), next(iter(fk))))
 jps = (j_pi(4, ((0, 2), (1, 3))), j_pi(5, ((0, 2), (1, 3, 4))), j_pi(5, ((0,), (1, 2), (3, 4))), j_pi(6, ((0, 3), (1, 4), (2, 5))))
 zr = [bc(a) * bc(b) for a in range(1, 9) for b in range(1, 9) if all(x == y for x in range(4) if (a >> x) & 1 for y in range(4) if (b >> y) & 1)]
 qb5, sh5 = 0, lambda w: (w >> 1) | ((w & 1) << 4)
 for x in range(32):
  sx = sh5(x)
  for y in range(32):
   al, sy = (-1) ** (ce(x ^ y, 5) & 1), sh5(y)
   for z in range(32):
    sz = sh5(z)
    be = (-1) ** (bc((x & sz) ^ (z & sx)) & 1)
    ga = (-1) ** ((bc((y & sz) ^ (z & sy)) ^ ce(z, 5)) & 1)
    if (al * be * ga) != ((-1) ** (ce(x ^ y ^ z, 5) & 1)):
     qb5 += 1
 return ((len(ky), tuple(bc(b) for b in bl), len(rm), syb, rwb, ivb, tsum, Q(jn, 128), gfl), ((fo, kxyz), tuple(fks), jps, (len(zr), max(zr)), qb5))

def compute():
 return {"pn": thm11_norms(), "hs": thm12a_halfsplit(), "br": thm12b_border(), "ns": thm21_nonsurj(), "ov": thm22_coupled(), "xa": thm31_xorannih()}

EXPECTED = {
 "pn": (0, (4, 4, 256), Q(5, 2), 0, (0, Q(170), Q(494)), Q(5, 3), 0, (14, 6), (0, Q(-1, 2), Q(3, 4)), (1864, Q(31, 256), 14, 15)),
 "hs": ((2, 2, 4), 0, (0, 0, 1328, 2, 4), (0, 0, (2, 14, 0, 0, 6)), (((1, 1), (4, 2), (16, 1), (64, 2)), ((7, 2), (49, 1)), ((7, 2), (64, 2)), (16, 2), 279), (Q(1, 4096), Q(1, 512))),
 "br": ((2, 2, 4, 4), 0, (64, 0), 0, ((5, 0, 2), (9, 0, 4)), ((27, 678, 1), (81, 4424, 1), (243, 26870, 0)), (0, (0, 0, 0), 101166, (1, 3, 7, 12, 19, 27), 13), (0, (9, 1, 5), 97128, (2, 7008426456514560000, 0, (1, 0, 0)))),
 "ns": ((4, 16, 4, 4, (20, 16, 24)), (Q(1, 4), Q(1, 4)), 11, ((Q(1, 8), Q(5, 16)), (Q(1, 16), Q(11, 64))), ((Q(1, 2), Q(1, 4)), (Q(7, 8), Q(7, 8)), (Q(7, 8), Q(1, 1)))),
 "ov": ((Q(3, 32), Q(13, 16), Q(73, 512)), (Q(1, 8), Q(3, 4)), (Q(361, 4096), Q(1687, 2048)), (3, Q(11, 128), Q(53, 64)), ((Q(1, 2), Q(9, 16), Q(42849, 65536)), Q(10081, 32768))),
 "xa": ((32, (2, 2), 3, 0, 0, 0, 5088, Q(3, 4), Q(9, 32)), ((736, (1, 1, 1)), ((1, 16, 1), (1, 24, 4)), (Q(0), Q(5, 8), Q(1, 2), Q(3, 4)), (4, 1), 0)),
}

def changes(rec, path=()):
 if isinstance(rec, tuple):
  for i, v in enumerate(rec):
   for loc, oth in changes(v, path + (i,)):
    yield loc, rec[:i] + (oth,) + rec[i + 1:]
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
 for k, t in tests.items():
  check(k, t(w), True)
 for lb, (nm, cd) in muts.items():
  check(lb, tests[nm](cd), False)
 print("78X v2 | exact checks |", len(tests), "records |", len(muts), "coords")
 for i, k in enumerate(w, 1):
  print(i, k, w[k])

if __name__ == "__main__":
 main()
